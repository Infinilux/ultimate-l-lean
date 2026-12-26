"""Check the Lean module registry, entry points and internal documentation links."""
from collections import Counter
from pathlib import Path
import re
import tomllib

ROOT = Path(__file__).resolve().parents[1]
errors = []
libraries = tomllib.loads((ROOT / "lakefile.toml").read_text("utf-8"))["lean_lib"]
registered = [
    (lib.get("srcDir", "."), name)
    for lib in libraries
    for name in lib["globs"]
]
sources = set((ROOT / "src").rglob("*.lean"))
entries = [ROOT / "UltimateL.lean", ROOT / "ExternalProofs.lean"]
expected = {ROOT / path / (name + ".lean") for path, name in registered}

for path in sorted((sources | set(entries)) - expected):
    errors.append(f"Missing in lakefile.toml: {path.relative_to(ROOT)}")
for path in sorted(expected - (sources | set(entries))):
    errors.append(f"Missing source or wrong srcDir: {path.relative_to(ROOT)}")
for name, count in Counter(name for _, name in registered).items():
    if count > 1:
        errors.append(f"Duplicate module in lakefile.toml: {name}")

# Keep the two build targets disjoint at the level of their explicit imports.
imports = Counter(
    name
    for path in entries
    for name in re.findall(r"^import[ \t]+([A-Za-z_]\w*)[ \t]*(?:--[^\n]*)?$", path.read_text("utf-8"), re.M)
)
names = {path.stem for path in sources}
for name in sorted(names | set(imports)):
    if imports[name] != 1:
        errors.append(f"Expected one entry point import for {name}, found {imports[name]}")
    elif name not in names:
        errors.append(f"Unknown module in entry point: {name}")
for path in ROOT.glob("UltimateL_*.lean"):
    errors.append(f"Source outside src/: {path.name}")

links = 0
for path in [*ROOT.glob("*.md"), *(ROOT / "docs").rglob("*.md"), *(ROOT / ".github").rglob("*.md")]:
    for target in re.findall(r"\]\(([^)]+)\)", path.read_text("utf-8")):
        if "://" in target or target.startswith(("#", "mailto:")):
            continue
        links += 1
        if not (path.parent / target.split("#")[0]).exists():
            errors.append(f"{path.relative_to(ROOT)}: broken link to {target}")

if errors:
    raise SystemExit("\n".join(errors))
print(f"Checked {len(sources)} Lean modules and {links} local links.")
