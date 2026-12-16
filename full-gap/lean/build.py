"""Clean offline build for the full degree problem. No Lake or fetches."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SRC = HERE / "src"
PINS = HERE.parents[1] / "lean/pins"
GROUPS = json.loads((HERE / "modules.json").read_bytes())


def build(toolchain, mathlib, work, revision, extra=None):
    src = SRC
    lean = toolchain / "bin/lean"
    if not lean.is_file() or not (toolchain / "lib/lean/Init.olean").is_file():
        raise SystemExit("Supply an unpacked Lean distribution")
    for name in ("lean-toolchain", "lake-manifest.json"):
        if (mathlib / name).read_bytes() != (PINS / name).read_bytes():
            raise SystemExit(f"Mathlib pin mismatch: {name}")
    manifest = json.loads((PINS / "lake-manifest.json").read_bytes())
    packages = mathlib / manifest["packagesDir"]
    roots = [mathlib] + [packages / p for p in sorted(m["name"] for m in manifest["packages"])]
    paths = [work] + [r / ".lake/build/lib/lean" for r in roots]
    env = dict(HOME=str(work), TMPDIR=str(work) + "/", LANG="en_US.UTF-8",
               PATH=str(lean.parent) + ":/usr/bin:/bin",
               LEAN_PATH=os.pathsep.join(map(str, paths)))

    def run(*args):
        result = subprocess.run([str(lean), *args], cwd=src, env=env, capture_output=True)
        if result.returncode or result.stderr or b"PANIC" in result.stdout:
            raise SystemExit(f"Lean failed on {args[0]} (exit {result.returncode})\n"
                             + (result.stdout + result.stderr).decode(errors="replace")[-4000:])
        return result.stdout.decode()

    version = run("--version").strip()
    if "version 4.24.0," not in version or "797c613eb9b6d4ec95db23e3e00af9ac6657f24b" not in version:
        raise SystemExit("Unexpected Lean release: " + version)
    print(version, flush=True)
    flags = ("-j", "2", "-DwarningAsError=true")
    ordered = list(dict.fromkeys(m for group in GROUPS.values() for m in group))
    if set(ordered) != {p.stem for p in SRC.glob("*.lean")}:
        raise SystemExit("Mismatch between sources and module inventory")
    selected = GROUPS[revision] if revision else ordered
    if extra:
        # Historical audit modules can have the same name as later project modules.
        profile = json.loads((HERE / "extra/profiles.json").read_bytes())[extra]
        files = {m: SRC / (m + ".lean") for m in GROUPS[profile["base"]]}
        files.update({m: HERE / p for m, p in profile["files"].items()})
        selected = list(files)
        src = work / "inputs"
        src.mkdir()
        for m, path in files.items():
            (src / (m + ".lean")).write_bytes(path.read_bytes())
    for module in selected:
        obj = work / (module + ".olean")
        run(*flags, "-o", str(obj), module + ".lean")
        print(module, hashlib.sha256(obj.read_bytes()).hexdigest(), flush=True)
    print("Compiled", len(selected), "modules", flush=True)
    if len(selected) >= 17:
        # The replay helper starts with the 17 modules through ActualLow.
        if selected[:17] != GROUPS["r2-low"]:
            raise SystemExit("Unexpected base modules")
        output = run(*flags, "--run", str(HERE / "ReviewReplay.lean"), *selected[17:])
        last = output.strip().splitlines()[-1]
        if not last.startswith("PASS kernel replay") or "excluded 0," not in last:
            raise SystemExit("Missing complete replay: " + last)
        print(last)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("toolchain", type=Path)
    parser.add_argument("mathlib", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--revision", choices=[k for k in GROUPS if k[1].isdigit()])
    mode.add_argument("--extra", choices=["low", "mesh"])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=HERE, prefix=".build-") as folder:
        build(args.toolchain.resolve(), args.mathlib.resolve(), Path(folder), args.revision, args.extra)
