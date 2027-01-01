"""Run synthetic tests, verify the deterministic transcript for the two tables and the extra checks."""
from pathlib import Path
import difflib
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def run():
    runs = []
    for name in ("exact", "layouts", "packing"):
        path = ROOT / "experiments" / (name + ".py")
        print("Running", path.name, flush=True)
        process = subprocess.run([sys.executable, "-B", "-E", "-X", "utf8", str(path)],
                                 cwd=ROOT, text=True, encoding="utf8", stdout=subprocess.PIPE,
                                 check=True)
        runs.append("== " + name + " ==\n" + process.stdout)
    actual = "\n".join(runs)
    expected = (ROOT / "records/experiments.txt").read_text(encoding="utf8")
    if expected != actual:
        print("".join(difflib.unified_diff(expected.splitlines(True), actual.splitlines(True),
                                           fromfile="recorded", tofile="observed")))
        raise SystemExit("The experimental record differs.")
    print(actual, end="")
    print("PASS: all three experimental outputs agree with the record")


if __name__ == "__main__":
    run()
