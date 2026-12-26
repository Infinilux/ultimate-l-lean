#!/usr/bin/env python3
"""Audit every declaration originating in every registered project Lean module.

The import check is deliberately based on lakefile.toml, not theorem names or
namespace prefixes. Imported dependency axioms are checked transitively.
Run after building UltimateL and ExternalProofs with the pinned toolchain.
"""
import json
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]


def audit_source(manifest: Path) -> str:
    name = json.dumps(str(manifest), ensure_ascii=False)
    return r'''import UltimateL
import ExternalProofs
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let text ← IO.FS.readFile MANIFEST_STRING
  let names := (text.splitOn "\n").filter (fun n => !n.isEmpty)
  let mut modules : Std.HashSet Nat := {}
  for s in names do
    let some idx := env.getModuleIdx? (Name.mkSimple s)
      | throwError "Registered project module not imported: {s}"
    modules := modules.insert idx.toNat
  let decls : Array Name := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some idx => if modules.contains idx.toNat then acc.push n else acc
    | none => acc) #[]
  if decls.isEmpty then
    throwError "No project declarations selected; this is not an audit pass"
  for n in decls do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in project declaration {n}"
  logInfo m!"Audited {decls.size} project declarations across {modules.size} registered modules; all transitive axioms satisfy the whitelist."
'''.replace('MANIFEST_STRING', name)


def main() -> None:
    subprocess.run(['python3', str(ROOT / 'scripts' / 'check_layout.py')], cwd=ROOT, check=True)
    libraries = tomllib.loads((ROOT / 'lakefile.toml').read_text('utf-8'))['lean_lib']
    modules = [name for lib in libraries for name in lib['globs']]
    if len(set(modules)) != len(modules) or not all(re.fullmatch(r'[A-Za-z_]\w*', m) for m in modules):
        raise SystemExit('Duplicate or unsupported nonliteral module name in lakefile.toml')
    with tempfile.TemporaryDirectory(prefix='ultimate-l-axioms-') as tmp:
        manifest = Path(tmp) / 'project-modules.txt'
        manifest.write_text('\n'.join(sorted(modules)) + '\n', encoding='utf-8')
        file = Path(tmp) / 'CheckAllProjectAxioms.lean'
        file.write_text(audit_source(manifest), encoding='utf-8')
        subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', str(file)], cwd=ROOT, check=True)


if __name__ == '__main__':
    main()
