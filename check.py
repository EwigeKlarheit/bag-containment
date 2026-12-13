"""Clean, deterministic build of the local Lean proof over an installed mathlib.

Run from 'lake env' in a mathlib v4.30.0 project, or supply LEAN_PATH.
One Lean process at a time. Kernel replay is also sequential to bound memory.
"""
from __future__ import annotations

import argparse
import hashlib
import os
import re
import subprocess
import tempfile
import time
from contextlib import nullcontext
from pathlib import Path

ROOT = Path(__file__).resolve().parent
IMPORT = re.compile(r"^import\s+(Bag\.[A-Za-z0-9_]+)\s*$", re.M)
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|native_decide|implemented_by)\b")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def order(names):
    sources = {"Bag." + f.stem: f for f in (ROOT / "Bag").glob("*.lean")}
    seen, active, jobs = set(), set(), []

    def visit(m):
        if m in seen:
            return
        if m in active or m not in sources:
            raise ValueError("cycle or missing module " + m)
        active.add(m)
        src = sources[m].read_text(encoding="utf-8")
        for dep in IMPORT.findall(src):
            visit(dep)
        active.remove(m)
        seen.add(m)
        if FORBIDDEN.search(src):
            raise ValueError("review proof shortcut in " + m)
        jobs.append((m, sources[m], src))

    for name in names or sorted(sources):
        visit(name)
    return jobs


def run(args, env):
    p = subprocess.run(args, cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       encoding="utf-8")
    if p.returncode or "sorryAx" in p.stdout:
        print(p.stdout, flush=True)
        raise RuntimeError("command failed: " + " ".join(args))
    return p.stdout


def check(jobs, out, replay):
    if (out / "Bag").exists() and any((out / "Bag").iterdir()):
        raise ValueError("Use an empty output directory. No previous Bag artifacts are read.")
    (out / "Bag").mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(out), env.get("LEAN_PATH", "")]).rstrip(os.pathsep)
    print(run(["lean", "--version"], env).strip(), flush=True)
    t = time.monotonic()
    digest = hashlib.sha256()
    count = 0
    for i, (m, src, snapshot) in enumerate(jobs, start=1):
        data = src.read_text(encoding="utf-8")
        if data != snapshot:
            raise RuntimeError("file changed during verification: " + m)
        digest.update((m + "\0" + data + "\0").encode())
        obj = out / "Bag" / (src.stem + ".olean")
        res = run(["lean", "-j", "1", "-o", str(obj), str(src.relative_to(ROOT))], env)
        if not obj.exists():
            raise RuntimeError("no output for " + m)
        matches = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", res)
        for group in matches:
            extra = set(map(str.strip, group.split(","))) - ALLOWED
            if extra:
                raise ValueError(f"unexpected axioms in {m}: {extra}")
        count += len(matches)
        print(f"[{i}/{len(jobs)}] {m}  {len(matches)} axiom reports", flush=True)
        if "warning:" in res or "error:" in res:
            print(res, flush=True)
    if replay:
        for i, (m, src, _) in enumerate(jobs, start=1):
            # leanchecker treats its argument as a module namespace prefix.
            # A single exact module per process avoids a highly parallel replay.
            res = run(["leanchecker", "-v", m], env)
            if "replaying " + m not in res.splitlines():
                raise RuntimeError(f"missing kernel replay for {m}: {res}")
            print(f"[{i}/{len(jobs)}] replay {m}", flush=True)
    for m, src, snapshot in jobs:
        if src.read_text(encoding="utf-8") != snapshot:
            raise RuntimeError("file changed during verification: " + m)
    print(f"OK modules={len(jobs)} axiom_reports={count} replay={replay} "
          f"time={time.monotonic()-t:.1f}s source_sha256={digest.hexdigest()}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, help="keep compiled files in this fresh directory")
    p.add_argument("--replay", action="store_true", help="invoke leanchecker on every module")
    p.add_argument("modules", nargs="*", help="optional roots, e.g. Bag.Pure")
    opts = p.parse_args()
    jobs = order(opts.modules)
    context = nullcontext(opts.out.resolve()) if opts.out else tempfile.TemporaryDirectory()
    with context as output:
        check(jobs, Path(output), opts.replay)


if __name__ == "__main__":
    main()
