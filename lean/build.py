"""Compile the packaged F729 sources with local Lean and prebuilt libraries."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "src"
PINS = ROOT / "pins"
COMMIT = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
MODULES = """
Field729 Orbit Outer Reduction Prefix Patterns Criterion Polynomials Normal
Density Counting Bounds Sizes Main729 Consequences
LexProgram LexBasis LexImages LexProgress LexCount LexFinish LexMain LexTrace
TraceCheck TraceData TraceStart TraceRounds TraceExact TraceField TraceFormat
TraceResult TracePaper
""".split()
INSPECTORS = ("Audit", "LexAudit", "Inspect")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_queries(source, output):
    names = re.findall(r"^#print axioms (.+)$", source.read_text(encoding="utf-8"), re.M)
    if not names:
        raise SystemExit(f"No axiom queries in {source.name}")
    for name in names:
        match = re.search(
            "'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|"
            r"does not depend on any axioms)", output
        )
        if not match or (match[1] and set(match[1].split(", ")) - ALLOWED):
            raise SystemExit(f"Missing or unexpected axiom report for {name}")
    print(f"{source.name}: {len(names)} axiom reports checked", flush=True)


def build(toolchain, mathlib, work, verbose):
    lean = toolchain / "bin/lean"
    if not lean.is_file() or not (toolchain / "lib/lean/Init.olean").is_file():
        raise SystemExit("Supply the unpacked Lean distribution with bin/lean and lib/lean.")
    for name in ("lean-toolchain", "lake-manifest.json"):
        if (mathlib / name).read_bytes() != (PINS / name).read_bytes():
            raise SystemExit(f"Mathlib pin mismatch in {name}")
    manifest = json.loads((PINS / "lake-manifest.json").read_bytes())
    packages = mathlib / manifest["packagesDir"]
    roots = [mathlib] + [packages / n for n in sorted(p["name"] for p in manifest["packages"])]
    libraries = [r / ".lake/build/lib/lean" for r in roots]
    if not libraries[0].is_dir():
        raise SystemExit("Mathlib needs prebuilt objects in .lake/build/lib/lean.")
    env = dict(HOME=str(work), TMPDIR=str(work) + "/", LANG="en_US.UTF-8",
               PATH=str(lean.parent) + ":/usr/bin:/bin",
               LEAN_PATH=os.pathsep.join(map(str, [work, *libraries])))

    def run(*args):
        result = subprocess.run([str(lean), *args], cwd=SRC, env=env, capture_output=True)
        if result.returncode or result.stderr or b"PANIC" in result.stdout:
            raise SystemExit(f"Lean failed on {args} (exit {result.returncode})\n"
                             + (result.stdout + result.stderr).decode(errors="replace"))
        return result.stdout

    version = run("--version").decode().strip()
    print(version, flush=True)
    if "version 4.24.0," not in version or COMMIT not in version:
        raise SystemExit("Expected Lean 4.24.0 at " + COMMIT)
    flags = ("-t0", "-j2", "-DwarningAsError=true")
    for module in MODULES:
        print(f"Building {module}", flush=True)
        run(*flags, "-o", str(work / (module + ".olean")), module + ".lean")
    for module in INSPECTORS:
        source = SRC / (module + ".lean")
        output = run(*flags, source.name).decode()
        if verbose:
            print(output)
        check_queries(source, output)
    if run(*flags, "--run", "LexTrace.lean") != (ROOT / "trace.txt").read_bytes():
        raise SystemExit("Selector output differs from trace.txt")
    print(f"OK: {len(MODULES)} modules, three inspectors and exact trace.txt match.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("toolchain", type=Path, help="unpacked Lean 4.24.0 root")
    parser.add_argument("mathlib", type=Path, help="pinned Mathlib root with compiled imports")
    parser.add_argument("--verbose", action="store_true", help="print the inspector transcripts")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix=".build-", dir=ROOT) as tmp:
        build(args.toolchain.resolve(), args.mathlib.resolve(), Path(tmp), args.verbose)
