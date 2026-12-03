#!/usr/bin/env python3
"""List modules in the import closure of the project that have no .olean on disk.

Usage: python3 -B missing_oleans.py <formal-dir> [extra-source-dir ...]

Roots are every .lean file under <formal-dir>/Arithmetic, <formal-dir>/Arithmetic.lean,
<formal-dir>/Audit.lean and any extra source directories (scratch experiments).
Read-only: it parses `import` lines and checks for the compiled file.
"""
import re
import sys
from pathlib import Path

formal = Path(sys.argv[1]).resolve()
extra = [Path(p).resolve() for p in sys.argv[2:]]
pkgs = formal / ".lake" / "packages"

# package source roots and where their oleans live
roots = [(formal, formal / ".lake" / "build" / "lib" / "lean")]
for p in sorted(pkgs.iterdir()):
    if p.is_dir():
        roots.append((p, p / ".lake" / "build" / "lib" / "lean"))

IMPORT = re.compile(r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.«»']+)")


def locate(mod):
    rel = Path(*mod.split("."))
    for src, out in roots:
        f = src / rel.with_suffix(".lean")
        if f.exists():
            return f, out / rel.with_suffix(".olean")
    for d in extra:
        f = d / (mod + ".lean")
        if f.exists():
            return f, None
    return None, None


def imports(path):
    text = path.read_text(encoding="utf-8")
    # drop block comments (the copyright header precedes the imports in mathlib)
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    found = []
    for line in text.splitlines():
        s = line.strip()
        if not s or s.startswith("--") or s in ("module", "prelude"):
            continue
        m = IMPORT.match(line)
        if m:
            found.append(m.group(1))
        else:
            break  # imports precede every other command
    return found


start = [formal / "Arithmetic.lean", formal / "Audit.lean"]
start += sorted((formal / "Arithmetic").glob("*.lean"))
for d in extra:
    start += sorted(d.glob("*.lean"))

seen = {}
stack = []
for f in start:
    for m in imports(f):
        stack.append(m)
unresolved = set()
while stack:
    m = stack.pop()
    if m in seen:
        continue
    src, olean = locate(m)
    if src is None:
        if not m.startswith(("Init", "Lean", "Std", "Lake")):
            unresolved.add(m)
        seen[m] = None
        continue
    seen[m] = (src, olean)
    stack.extend(imports(src))

by_pkg = {}
missing = []
for m, v in sorted(seen.items()):
    if v is None:
        continue
    src, olean = v
    top = m.split(".")[0]
    by_pkg[top] = by_pkg.get(top, 0) + 1
    if olean is not None and not olean.exists():
        missing.append(m)

print("modules in closure by top-level name:", dict(sorted(by_pkg.items())))
print("unresolved non-core imports:", sorted(unresolved))
print(f"missing .olean count: {len(missing)}")
for m in missing:
    print("  missing:", m)
