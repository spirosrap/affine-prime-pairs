"""Run finite diagnostics in a disposable directory and compare their stdout."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
CASES = json.loads((ROOT / "cases.json").read_bytes())
INPUTS = {"research/negative_tests.py": "negative_tests.txt",
          "research/check_paired.py": "checks.txt"}


def run(directory, show, skip_cpp):
    for sub in ("early", "late", "research", "caps"):
        shutil.copytree(ROOT / sub, directory / sub)
    feed = directory / "late/reruns"
    feed.mkdir()
    failed = []
    passed = 0
    for name, expected in CASES.items():
        script = directory / name
        if script.suffix == ".cpp":
            if skip_cpp:
                print("SKIP", name)
                continue
            compiler = shutil.which("clang++") or shutil.which("g++")
            if not compiler:
                raise SystemExit("C++17 compiler unavailable. Use --skip-cpp for Python only.")
            cmd = [str(directory / "probe")]
            subprocess.run([compiler, "-std=c++17", "-O2", "-Wall", "-Wextra",
                            str(script), "-o", *cmd], check=True)
        else:
            # Sibling imports and run_path use the script directory.
            cmd = [sys.executable, "-E", "-S", "-B", script.name]
        result = subprocess.run(cmd, cwd=script.parent, stdout=subprocess.PIPE, check=True)
        if name in INPUTS:
            (feed / INPUTS[name]).write_bytes(result.stdout)
        actual = hashlib.sha256(result.stdout).hexdigest()
        if show:
            print(result.stdout.decode("utf-8"), end="")
        if actual == expected:
            print("OK", name, flush=True)
            passed += 1
        else:
            print("STDOUT DIFFERS", name, actual, flush=True)
            failed.append(name)
    print(passed, "matching finite checks")
    if failed:
        raise SystemExit("Review differing output: " + ", ".join(failed))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show", action="store_true", help="also print finite results")
    parser.add_argument("--skip-cpp", action="store_true", help="omit the C++ probe")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix=".build-", dir=ROOT) as tmp:
        run(Path(tmp), args.show, args.skip_cpp)
