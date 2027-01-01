"""Check one frozen statement, one proof file, and five expected failures."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
STATEMENT = "92297862729db254244fb233bbf42034406a9341f0c8276610a733c8e084cdee"
SOURCE = "f05ce61492a6d7250d3aeb945f44e035b25d811e9e5c7c862b26f9fd63f6a7a8"
TRUST = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_reports(text, names):
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text)
    require([a for a,_ in reports] == names, "Missing or unexpected axiom reports")
    for name, values in reports:
        require(set(values.split(", ")) == TRUST, "Unexpected axiom list for " + name)


def check():
    source = (ROOT/"PrefixOrders.lean").read_bytes()
    control = (HERE/"Control.lean").read_bytes()
    rejected = (HERE/"Reject.lean.in").read_bytes()
    statement = source.split(b"/- Basic -/")[0]
    require(digest(statement)==STATEMENT, "Statement checksum differs. Check LF endings.")
    require(digest(source)==SOURCE, "This checker is pinned to the release proof.")
    names = re.findall(r"^#print axioms ([.\w]+)$",source.decode("utf8"),re.M)
    require(len(names)==37, "Unexpected number of axiom queries")
    print("statement", STATEMENT, "proof", SOURCE, flush=True)
    scratch = Path(tempfile.mkdtemp(prefix="order-menus-")).resolve()
    print("fresh directory",scratch,flush=True)
    inputs = {"PrefixOrders.lean":source,"Control.lean":control,"Reject.lean":rejected}
    for filename,data in inputs.items():
        (scratch/filename).write_bytes(data)
    paths = [str(scratch)]
    paths.extend(str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths), LEAN_NUM_THREADS="1")

    def command(args, code=0):
        print("+", *args, flush=True)
        start = time.monotonic()
        run = subprocess.run(args,cwd=scratch,env=env,stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT,text=True,encoding="utf8")
        print(run.stdout,end="")
        print("exit",run.returncode,"seconds",round(time.monotonic()-start,3),flush=True)
        require(run.returncode == code, "Unexpected exit status")
        require("warning:" not in run.stdout and "sorryAx" not in run.stdout,
                "Unexpected warning or placeholder")
        return run.stdout

    version = command(["lean","--version"])
    require("version 4.33.1," in version, "Use the tested Lean 4.33.1 toolchain")
    flags = ["lean","-j1","-DautoImplicit=false"]
    log = command(flags+["-o","PrefixOrders.olean","PrefixOrders.lean"])
    check_reports(log,names)
    print("object",digest((scratch/"PrefixOrders.olean").read_bytes()))
    log = command(["leanchecker","-v","PrefixOrders"])
    require("replaying PrefixOrders" in log,"Module replay missing")
    log = command(flags+["-o","Control.olean","Control.lean"])
    check_reports(log,["Control.shared","Control.direct"])
    log = command(flags+["Reject.lean"],code=1)
    expected = [i for i,s in enumerate(rejected.decode("utf8").splitlines(),1)
                if s.startswith("example ")]
    actual = [int(i) for i in re.findall(r"Reject\.lean:(\d+):\d+: error: Type mismatch",log)]
    require(len(expected)==5 and expected==actual and log.count("error")==5,
            "The negative controls failed for an unexpected reason")
    for item in ("OnlyUpper","SinglePriority","InstanceAfterOrder","= 13","= 14","RatioClaim"):
        require(item in log, "Missing diagnostic for "+item)

    # Only files produced in this fresh directory can be released.
    expected_files = set(inputs) | {"PrefixOrders.olean","Control.olean"}
    require({p.name for p in scratch.iterdir()}==expected_files,"Unexpected scratch entry")
    for p in scratch.iterdir():
        require(p.is_file() and not p.is_symlink() and p.resolve().parent==scratch,
                "Unexpected file type")
        if p.name in inputs:
            require(p.read_bytes()==inputs[p.name],"Scratch input changed")
    for filename in sorted(expected_files):
        (scratch/filename).unlink()
    scratch.rmdir()
    require(not scratch.exists(),"Scratch directory still present")
    print("PASS: 37 reports, named module replay, positive checks, 5 targeted rejections")


if __name__=="__main__":
    check()
