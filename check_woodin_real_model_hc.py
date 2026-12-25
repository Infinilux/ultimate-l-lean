#!/usr/bin/env python3
"""Strict flat-module replay of the bounded Hom and fixed-test comparison.

Uses the project's own .lean sources, a separately built YesMetaZFC and
Lean 4.36.0. Neither an existing UltimateL .olean nor a user LEAN_PATH
is required. No network access, source modifications or Lake edits.
"""
import argparse
import concurrent.futures as cf
import hashlib
import os
from pathlib import Path
import re
import subprocess
import time

TARGETS = (
    "UltimateL_WoodinRealModelHCStar",
)
FOCUS = {
    "UltimateL_Woodin" + s for s in (
        "ProductLevySquare", "ProductLevyStages", "ProductLevyRStar",
        "ProductLevyCells", "ProductLevyBlocks", "RStarProjection",
        "RStarSigns", "OrdinaryIntervals", "OrdinaryCharts",
        "OrdinaryMap", "OrdinaryCompatibility", "OrdinaryDensity",
        "OrdinaryRStar", "OrdinaryRealization", "OrdinarySignedRealization",
        "OrdinaryBackground", "BoundedRealReturn", "BoundedFilterReturn",
        "BoundedSubsetReturn", "BoundedProjectionReturn", "BoundedHomReturn", "RStarHartogs",
        "FixedHCSentence", "SingletonHomBirth", "RealModelHCStar",
    )
}
PIN = "fdf328e5e071457225cbe981b98f7091b7e341b5"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=Path, default=Path("src"),
                        help="repository src containing the unmodified prerequisites")
    parser.add_argument("--work", type=Path, default=Path("src/References/Woodin"),
                        help="folder containing the 25 modules")
    parser.add_argument("--yesmeta", type=Path,
                        default=Path(".lake/packages/YesMetaZFC/.lake/build/lib/lean"))
    parser.add_argument("--out", type=Path, default=Path("replay-real-model-hc"))
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    if not (args.yesmeta / "YesMetaZFC").is_dir():
        parser.error("Pass --yesmeta the lib/lean directory for YesMetaZFC@" + PIN)
    ver = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.36.0," not in ver:
        parser.error("Lean 4.36.0 expected, got " + ver)
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    sources = {}
    for f in sorted(args.base.rglob("*.lean")):
        if f.stem in sources:
            parser.error("Ambiguous flat module " + f.stem)
        sources[f.stem] = f.resolve()
    for m in sorted(FOCUS):
        f = args.work / (m + ".lean")
        if not f.is_file():
            parser.error("Missing " + str(f))
        sources[m] = f.resolve()
    deps = {}
    def visit(m):
        if m in deps:
            return
        if m not in sources:
            raise RuntimeError("Missing source: " + m)
        names = re.findall(r"^(?:public )?import\s+(\S+)", sources[m].read_text(), re.M)
        deps[m] = {x for x in names if x in sources or x.startswith("UltimateL")}
        for dep in deps[m]:
            visit(dep)
    for m in TARGETS:
        visit(m)
    if not FOCUS <= set(deps):
        raise RuntimeError("Unexpected disconnected modules: " + repr(FOCUS - set(deps)))
    if args.out.exists():
        parser.error("Output already exists. Give a fresh --out to ensure a cold build.")
    out = args.out.resolve()
    lib, logs = out / "lib", out / "logs"
    lib.mkdir(parents=True)
    logs.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(lib), str(args.yesmeta.resolve()))))
    digests = {m:hashlib.sha256(sources[m].read_bytes()).hexdigest() for m in deps}
    def build(m):
        f = sources[m]
        res = subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-R", str(f.parent),
                              "-o", str(lib / (m + ".olean")), str(f)],
                             cwd=out, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (logs / (m + ".log")).write_text(res.stdout)
        if res.returncode != 0:
            raise RuntimeError("Lean rejected " + m + "\n" + res.stdout[-6000:])
        if m in FOCUS:
            audited = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", res.stdout)
            if not audited:
                raise RuntimeError("No #print axioms output in " + m)
            for decl, raw in audited:
                bad = {x.strip() for x in raw.split(",") if x.strip()} - AXIOMS
                if bad:
                    raise RuntimeError(decl + " has extra axioms: " + repr(bad))
            return audited
        return []
    ready, running, waiting, audits = set(), {}, set(deps), {}
    start = time.monotonic()
    print(f"Cold replay: {len(deps)} modules, {len(FOCUS)} audited modules; {ver}", flush=True)
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as ex:
        while waiting or running:
            for m in sorted(waiting):
                if len(running) >= args.jobs:
                    break
                if deps[m] <= ready:
                    waiting.remove(m)
                    running[ex.submit(build, m)] = m
            if not running:
                raise RuntimeError("Cycle in local import graph: " + repr(waiting))
            done = cf.wait(running, return_when=cf.FIRST_COMPLETED).done
            for fut in done:
                m = running.pop(fut)
                audits[m] = fut.result()
                ready.add(m)
                if m in FOCUS or len(ready) % 40 == 0:
                    print(f"[{len(ready)}/{len(deps)}] {m}", flush=True)
    for m in deps:
        if hashlib.sha256(sources[m].read_bytes()).hexdigest() != digests[m]:
            raise RuntimeError("Source changed during build: " + m)
    lines = [ver, "Expected YesMetaZFC pin: " + PIN,
             "Cold project modules: " + str(len(ready)),
             "Audited modules: " + str(len(FOCUS)),
             "Command per module: lean -j1 -DwarningAsError=true -R MODULE_DIR -o MODULE.olean MODULE.lean",
             "No prebuilt project modules used; precompiled YesMetaZFC dependencies only.",
             "Axioms audited on " + str(sum(map(len, audits.values()))) + " declarations."]
    for m in sorted(FOCUS):
        lines += ["", m + ".lean SHA256 " + digests[m]]
        for name, raw in audits[m]:
            lines += [name + " : [" + " ".join(raw.split()) + "]"]
    (out / "WOODIN_BOUNDED_HOM.log").write_text("\n".join(lines) + "\n")
    hashes = [digests[m] + "  " + m + ".lean" for m in sorted(deps)]
    (out / "WOODIN_BOUNDED_HOM_SHA256.txt").write_text("\n".join(hashes) + "\n")
    print(f"PASS: {len(ready)} modules in {time.monotonic() - start:.1f}s", flush=True)

if __name__ == "__main__":
    main()

