#!/usr/bin/env python3
"""Do the repository's Python tests fail when the code they exercise is altered?

Usage: python3 -B mutation_check.py <landfall-checkout> <empty-work-dir>

The checkout is only read. The scripts of experiments/benford-extract are copied
to <empty-work-dir>, one line is altered in the copy, the named test file is run
there, and the copy is restored. A mutation that the tests do not notice is
reported as SURVIVED.
"""
import shutil
import subprocess
import sys
from pathlib import Path

checkout = Path(sys.argv[1]).resolve()
work = Path(sys.argv[2]).resolve()
source = checkout / "experiments" / "benford-extract"
if work.exists() and any(work.iterdir()):
    sys.exit(f"{work} is not empty")
work.mkdir(parents=True, exist_ok=True)
for f in source.glob("*.py"):
    shutil.copy2(f, work / f.name)

MUTATIONS = [
    ("sweep ignores a contact at the first instant", "contact_interfaces.py",
     "crosses = peg.minus(arrival).power >= 1 and",
     "crosses = peg.minus(arrival).power > 1 and", "test_contact_interfaces.py"),
    ("controller advances twice the reported address", "pulse_feedback.py",
     "return Reading(Q(1 << j), 1 << len(report))",
     "return Reading(Q(1 << (j + 1)), 1 << len(report))", "test_pulse_feedback.py"),
    ("half-cell correction stored at the wrong scale", "refinement.py",
     "delta = Reading(factor**2, 4)",
     "delta = Reading(factor**2, 2)", "test_refinement.py"),
    ("gate armed at layer 0 only", "rational_fit.py",
     "tied = cursor if layer < 2 else None",
     "tied = cursor if layer < 1 else None", "test_refinement.py"),
    ("peg is one copy of the piece instead of two", "pulse_feedback.py",
     "peg = add_lengths(piece.length, piece.length)",
     "peg = piece.length", "test_pulse_feedback.py"),
]


def run(test):
    result = subprocess.run([sys.executable, "-B", test], cwd=work, capture_output=True, text=True)
    tail = (result.stderr.strip().splitlines() or [""])[-1]
    return result.returncode, tail


for test in sorted({m[4] for m in MUTATIONS}):
    code, tail = run(test)
    print(f"baseline {test}: exit {code} ({tail})")
    assert code == 0

survived = 0
for label, name, old, new, test in MUTATIONS:
    path = work / name
    original = path.read_text(encoding="utf-8")
    if original.count(old) != 1:
        print(f"NOT APPLIED {label}: expected exactly one occurrence in {name}")
        survived += 1
        continue
    path.write_text(original.replace(old, new), encoding="utf-8")
    code, tail = run(test)
    path.write_text(original, encoding="utf-8")
    verdict = "detected" if code != 0 else "SURVIVED"
    survived += code == 0
    print(f"{verdict}: {label} [{name}] -> {test} exit {code} ({tail})")
print(f"{len(MUTATIONS) - survived} of {len(MUTATIONS)} mutations detected")
