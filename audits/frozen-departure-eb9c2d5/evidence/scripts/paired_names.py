#!/usr/bin/env python3
"""README paired-name check, verbatim logic, plus a summary of the axiom reports.

Usage: python3 -B paired_names.py <formal-dir> <audit-inventory-log>

Part 1 is the README script (run against <formal-dir>/Audit.lean).
Part 2 parses the output of `lake env lean Audit.lean` and tabulates which axiom
sets were reported, and for how many declarations.
"""
import re
import sys
from collections import Counter
from pathlib import Path

formal = Path(sys.argv[1])
log = Path(sys.argv[2])

# ---- Part 1: README script, unchanged apart from the path prefix ----
lines = (formal / "Audit.lean").read_text().splitlines()


def names(directive):
    return [line.split()[-1] for line in lines if line.startswith(directive + " ")]


checks = names("#check")
reports = names("#print axioms")
assert len(checks) == len(set(checks))
assert len(reports) == len(set(reports))
assert set(checks) == set(reports)
print(f"{len(checks)} paired declarations")

# ---- Part 2: axiom reports actually printed by Lean ----
text = log.read_text()
# join continuation lines: an axiom report may wrap
flat = re.sub(r"\n\s+", " ", text)
depends = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", flat)
none = re.findall(r"'([^']+)' does not depend on any axioms", flat)
sets = Counter()
allax = Counter()
for name, axs in depends:
    ax = tuple(sorted(a.strip() for a in axs.split(",") if a.strip()))
    sets[ax] += 1
    for a in ax:
        allax[a] += 1
print(f"axiom reports with a dependency list: {len(depends)}")
print(f"axiom reports with no axioms: {len(none)}")
print(f"total axiom reports: {len(depends) + len(none)}")
print("distinct axioms reported:", dict(allax))
for ax, n in sorted(sets.items(), key=lambda kv: -kv[1]):
    print(f"  {n:4d} x {list(ax)}")
# Audit.lean uses `open Landfall` and further `open` commands, so a name written in
# the file may be shorter than the fully qualified name Lean prints. Match each
# written name to the printed names that equal it or end with ".<written>", in file
# order (Lean prints the reports in file order), and require a one-to-one pairing.
printed = re.findall(r"'([^']+)' (?:depends on axioms|does not depend on any axioms)", flat)
print("no-axiom declarations:", sorted(none))
ok = len(printed) == len(reports)
mismatch = []
for written, full in zip(reports, printed):
    if not (full == written or full.endswith("." + written)):
        ok = False
        mismatch.append((written, full))
print(f"printed reports in file order match written names: {ok} ({len(printed)} printed, {len(reports)} written)")
print("order mismatches:", mismatch[:10], len(mismatch))
print("distinct fully qualified names printed:", len(set(printed)))
bad = [l for l in text.splitlines() if re.search(r"\b(error|sorryAx|warning)\b", l)]
print(f"lines mentioning error/warning/sorryAx: {len(bad)}")
for l in bad[:10]:
    print("   ", l[:200])
