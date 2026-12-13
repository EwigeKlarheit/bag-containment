"""Replay this source release, using a prepared Mathlib checkout, no downloads by this script."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LEAN = "d024af099ca4bf2c86f649261ebf59565dc8c622"
MATHLIB = "c5ea00351c28e24afc9f0f84379aa41082b1188f"
LOCK = "1ffeaefb8feffb4ea9c4826b952882bfc54df39fd8c9952acb066eccb841b1a8"
SOURCE = "e00a6ef5ca154a2e555cf7f9db16d336a5f520778795b51461b8e3fd8f888f42"

def require(test, reason):
    if not test:
        raise SystemExit(reason)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def files():
    entries = {}
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        require(name not in entries and sha(ROOT / name) == digest, "Changed or duplicate: " + name)
        entries[name] = digest
    expected = {x for x in entries if x.startswith("Bag/") and x.endswith(".lean")}
    found = {f.relative_to(ROOT).as_posix() for f in (ROOT / "Bag").glob("*.lean")}
    require(len(expected) == 242 and expected == found, "Bag sources differ from this release.")
    print("Validated", len(entries), "files", flush=True)

def git(path, rev):
    got = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
    require(got == rev, "Check revision: " + path.name)
    print(path.name, got, flush=True)

def environment(path):
    git(path, MATHLIB)
    lock = path / "lake-manifest.json"
    require(sha(lock) == LOCK, "Unexpected Mathlib lockfile")
    packages = json.loads(lock.read_bytes())["packages"]
    search = []
    for item in reversed(packages):
        directory = path / ".lake" / "packages" / item["name"]
        git(directory, item["rev"])
        search.append(directory / ".lake" / "build" / "lib" / "lean")
    search.append(path / ".lake" / "build" / "lib" / "lean")
    env = dict(os.environ)
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip())
    env["PATH"] = str(prefix / "bin") + os.pathsep + env["PATH"]
    env["LEAN_PATH"] = os.pathsep.join(map(str, search + [prefix / "lib" / "lean"]))
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, env=env, text=True)
    require("4.30.0," in version and LEAN in version, "Use the pinned Lean release")
    print(version.strip(), flush=True)
    return env

def statements(out, env):
    env = dict(env, LEAN_PATH=str(out) + os.pathsep + env["LEAN_PATH"])
    result = subprocess.check_output(["lean", "-j", "1", "Statements.lean"], cwd=ROOT,
                                     env=env, encoding="utf-8")
    print(result, end="", flush=True)
    reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", result)
    require(len(reports) == 22, "Missing statement probe")
    for group in reports:
        extra = set(map(str.strip, group.split(","))) - {"propext", "Classical.choice", "Quot.sound"}
        require(not extra, f"Unexpected dependency {extra}")
    print("Statement probe: 22/22", flush=True)

def descriptions(out, env):
    with tempfile.TemporaryDirectory() as extra:
        env = dict(env, LEAN_PATH=os.pathsep.join([extra, str(out), env["LEAN_PATH"]]))
        src = ROOT / "Descriptions.lean"
        snapshot = sha(src)
        dest = Path(extra) / "Descriptions.olean"
        result = subprocess.check_output(["lean", "-j", "1", "-o", str(dest), src.name],
                                         cwd=ROOT, env=env, encoding="utf-8")
        print(result, end="", flush=True)
        reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", result)
        require(len(reports) == 3, "Missing description lemma")
        for group in reports:
            extra_deps = set(map(str.strip, group.split(","))) - {"propext", "Classical.choice", "Quot.sound"}
            require(not extra_deps, f"Unexpected dependency {extra_deps}")
        result = subprocess.check_output(["leanchecker", "-v", "Descriptions"],
                                          cwd=ROOT, env=env, encoding="utf-8", stderr=subprocess.STDOUT)
        require("replaying Descriptions" in result.splitlines() and sha(src) == snapshot,
                "Missing supplement replay or changed supplement")
        print("Supplement: 3/3, replay=True, source_sha256=" + snapshot, flush=True)

def main():
    require(len(sys.argv) == 2, "Usage: python3 -B replay.py /path/to/mathlib4")
    files()
    env = environment(Path(sys.argv[1]).resolve())
    with tempfile.TemporaryDirectory() as out:
        args = [sys.executable, "-B", str(ROOT / "check.py"), "--out", out, "--replay"]
        with subprocess.Popen(args, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                              encoding="utf-8", stderr=subprocess.STDOUT) as proc:
            last = ""
            for last in proc.stdout:
                print(last, end="", flush=True)
        require(proc.returncode == 0 and last.startswith("OK modules=242 ") and
                "replay=True" in last and last.rstrip().endswith("source_sha256=" + SOURCE),
                "Clean build or replay did not match the release.")
        statements(out, env)
        descriptions(out, env)
    print("Verified sharp CQ formalization", flush=True)

if __name__ == "__main__":
    main()

