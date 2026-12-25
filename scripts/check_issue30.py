#!/usr/bin/env python3
"""Replay the verified Issue #30 mixed-source closure without modifying a branch.

Default: hash-check pinned Git source paths, cold-build the exact dependency
closure using Lean 4.36.0 and the separately built pinned YesMetaZFC package,
then execute both strict axiom audits. No project's prebuilt oleans are used.
"""
from argparse import ArgumentParser
from collections import Counter, deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha1
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import tempfile

PINS = {
    "main": "440606c09e73d0a3408f85933baaeb50603e1e02",
    "topic": "50cd8fe88d7aa700987ff3c4eade117d0453baf5",
}
YESMETA_PIN = "fdf328e5e071457225cbe981b98f7091b7e341b5"
ROOTS = {
    "UltimateL_Woodin49",
    "UltimateL_WoodinIssue30Downstream",
    "UltimateL_WoodinGHSteelTrangRealHull",
    "UltimateL_WoodinGHMartinTwoSuslin",
}
DATA = Path(__file__).resolve().parent / "issue30"
IMPORT_RE = re.compile(r"(?m)^import (UltimateL\w+)[ \t]*$")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def load_manifest():
    manifest = {}
    for p in sorted((DATA / "manifest").glob("*.jsonl")):
        for line in p.read_text(encoding="utf-8").splitlines():
            module, entry = json.loads(line)
            if module in manifest:
                raise RuntimeError(f"Duplicate module {module}")
            manifest[module] = entry
    counts = Counter(v["source"] for v in manifest.values())
    if counts != {"main": 466, "topic": 1079}:
        raise RuntimeError(f"Unexpected manifest counts: {counts}")
    if not ROOTS <= manifest.keys():
        raise RuntimeError("Missing exact requested audit roots")
    for m, v in manifest.items():
        if Path(v["path"]).name != m + ".lean":
            raise RuntimeError(f"Path/Lean module mismatch: {m}")
        if not re.fullmatch(r"[0-9a-f]{40}", v["sha"]):
            raise RuntimeError(f"Invalid Git blob pin {m}")
        if not set(v["deps"]) <= manifest.keys():
            raise RuntimeError(f"Unclosed imports for {m}")
    # Assert that the manifest is exactly the reachable dependency graph.
    reachable = set()
    queue = list(ROOTS)
    while queue:
        m = queue.pop()
        if m in reachable:
            continue
        reachable.add(m)
        queue.extend(manifest[m]["deps"])
    if reachable != set(manifest):
        raise RuntimeError("Manifest contains non-closure modules")
    return manifest


def pinned_trees(repo):
    trees = {}
    for source, pin in PINS.items():
        raw = git(repo, "ls-tree", "-rz", pin)
        tree = {}
        for item in raw.split(b"\0"):
            if not item:
                continue
            meta, path = item.split(b"\t", 1)
            mode, kind, sha = meta.decode("ascii").split()
            if kind == "blob":
                tree[path.decode("utf-8")] = sha
        trees[source] = tree
    return trees


def stage(manifest, repo, src, local_source):
    trees = None if local_source else pinned_trees(repo)
    for m, v in sorted(manifest.items()):
        if trees is not None:
            if trees[v["source"]].get(v["path"]) != v["sha"]:
                raise RuntimeError(f"Pinned Git commit/path changed for {m}")
            raw = git(repo, "cat-file", "blob", v["sha"])
        else:
            raw = (local_source / (m + ".lean")).read_bytes()
        actual = sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        if actual != v["sha"]:
            raise RuntimeError(f"SHA mismatch for {m}: {actual}")
        imports = set(IMPORT_RE.findall(raw.decode("utf-8")))
        if imports != set(v["deps"]):
            raise RuntimeError(f"Import graph mismatch for {m}")
        (src / (m + ".lean")).write_bytes(raw)
    print(f"Exact blob-audited closure {len(manifest)}", flush=True)


def build(manifest, args, src, out, logs, env):
    deps = {m: set(v["deps"]) for m, v in manifest.items()}
    done = set()
    pending = set(deps)
    heavy = deque()
    active = {}

    def compile_one(m, big):
        mem = args.heavy_memory if big else args.memory
        target = out / (m + ".partial.olean")
        cp = subprocess.run(
            [args.lean, "-DwarningAsError=true", "-j", "1", "-M", str(mem),
             "-R", str(src), "-o", str(target), str(src / (m + ".lean"))],
            cwd=src, env=env, text=True, stderr=subprocess.STDOUT,
            stdout=subprocess.PIPE,
        )
        (logs / (m + ".log")).write_text(cp.stdout, encoding="utf-8")
        if cp.returncode == 0:
            target.replace(out / (m + ".olean"))
        return cp.returncode, cp.stdout

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or active or heavy:
            if heavy:
                if not active:
                    m = heavy.popleft()
                    active[pool.submit(compile_one, m, True)] = (m, True)
            elif not any(big for _, big in active.values()):
                ready = sorted((m for m in pending if deps[m] <= done),
                               key=lambda m: (-len(deps[m]), m))
                for m in ready[:args.jobs-len(active)]:
                    pending.remove(m)
                    active[pool.submit(compile_one, m, False)] = (m, False)
            if not active:
                raise RuntimeError("Dependency deadlock")
            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for f in finished:
                m, big = active.pop(f)
                code, log = f.result()
                if code:
                    if not big and ("excessive memory consumption" in log
                                    or code in (-9, 137)):
                        print(f"Retry heavy module alone: {m}", flush=True)
                        heavy.append(m)
                        continue
                    raise RuntimeError(f"Strict Lean failure in {m}\n{log}")
                done.add(m)
                if len(done) % 10 == 0 or m in ROOTS:
                    print(len(done), len(deps), m, flush=True)
    if done != set(manifest):
        raise RuntimeError("Incomplete build")
    print("Union closure compiled strict", len(done), flush=True)


def run_audits(args, output, logs, env):
    for checker in ("Issue30CombinedAudit.lean", "CheckExternalIssue30.lean"):
        name = Path(checker).stem
        path = output / checker
        shutil.copyfile(DATA / checker, path)
        cp = subprocess.run(
            [args.lean, "-DwarningAsError=true", "-j", "1", "-M",
             str(args.heavy_memory), str(path)],
            cwd=output, env=env, text=True, stderr=subprocess.STDOUT,
            stdout=subprocess.PIPE,
        )
        (logs / (name + ".log")).write_text(cp.stdout, encoding="utf-8")
        print(cp.stdout, end="", flush=True)
        if cp.returncode:
            raise RuntimeError(f"Audit failed: {checker}")
        print(f"{checker}: exit 0", flush=True)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    p.add_argument("--lean", default="lean", help="Lean 4.36.0 executable")
    p.add_argument("--deps", type=Path, help="Pinned YesMetaZFC lib/lean (explicit cache)")
    p.add_argument("--output", type=Path, help="New, non-existing work directory")
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--memory", type=int, default=2000, help="Lean memory limit in MiB")
    p.add_argument("--heavy-memory", type=int, default=6900)
    p.add_argument("--source-dir", type=Path, help="Optional flat, previously pinned source export")
    p.add_argument("--stage-only", action="store_true", help="Check source hashes; no Lean proof check")
    p.add_argument("--existing-oleans", type=Path,
                   help="Audit an existing exact closure; NOT a cold build")
    args = p.parse_args()
    if args.jobs < 1 or args.memory < 1 or args.heavy_memory < args.memory:
        p.error("Invalid jobs/memory limits")
    if args.existing_oleans and not args.source_dir:
        p.error("--existing-oleans needs a pinned --source-dir")
    repo = args.repo.resolve()
    if args.output:
        output = args.output.resolve()
        output.mkdir(parents=True, exist_ok=False)
    else:
        output = Path(tempfile.mkdtemp(prefix="ultimate-l-issue30-"))
    print(f"Replay directory: {output}", flush=True)
    src, logs = output / "src", output / "logs"
    src.mkdir()
    logs.mkdir()
    manifest = load_manifest()
    stage(manifest, repo, src, args.source_dir.resolve() if args.source_dir else None)
    if args.stage_only:
        print("Staging only: no Lean verification was run.", flush=True)
        return
    if args.deps:
        dep = args.deps.resolve()
        print("Explicit YesMetaZFC cache supplied; caller must use pin "
              + YESMETA_PIN, flush=True)
    else:
        package = repo / ".lake" / "packages" / "YesMetaZFC"
        actual = git(package, "rev-parse", "HEAD").decode().strip()
        if actual != YESMETA_PIN:
            raise RuntimeError(f"YesMetaZFC pin mismatch: {actual}")
        dep = package / ".lake" / "build" / "lib" / "lean"
    if not (dep / "YesMetaZFC.olean").is_file():
        raise RuntimeError("Build/download the pinned YesMetaZFC library first.")
    if args.lean != "lean" and ("/" in args.lean or "\\" in args.lean):
        args.lean = str(Path(args.lean).resolve())
    # Keep the same installed elan-selected toolchain after changing cwd to
    # the isolated build directory (explicit Lean binaries ignore this).
    env_tool = dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0")
    version = subprocess.check_output([args.lean, "--version"], text=True, env=env_tool)
    if not re.search(r"\bversion 4\.36\.0(?:,|\s)", version):
        raise RuntimeError(f"Wrong Lean version: {version}")
    print(version.strip(), flush=True)
    if args.existing_oleans:
        out = args.existing_oleans.resolve()
        missing = [m for m in manifest if not (out / (m + ".olean")).is_file()]
        if missing:
            raise RuntimeError(f"Existing closure is incomplete: {missing[:10]}")
        print("Existing-olean leaf audit only; not a cold compilation.", flush=True)
    else:
        out = output / "oleans"
        out.mkdir()
    env = dict(env_tool, LEAN_PATH=os.pathsep.join((str(out), str(dep))))
    if not args.existing_oleans:
        build(manifest, args, src, out, logs, env)
    run_audits(args, output, logs, env)
    print("Issue #30 conditional downstream audit passed. Fixed basis remains an input.",
          flush=True)


if __name__ == "__main__":
    main()
