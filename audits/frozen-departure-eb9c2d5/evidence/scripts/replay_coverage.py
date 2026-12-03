#!/usr/bin/env python3
"""Compare the modules named in the build log and the kernel replay log with the source tree.

Usage: python3 -B replay_coverage.py <formal-dir> <build-log> <replay-log>
"""
import re
import sys
from pathlib import Path

formal = Path(sys.argv[1])
build = Path(sys.argv[2]).read_text().splitlines()
replay = Path(sys.argv[3]).read_text().splitlines()

expected = {"Arithmetic"} | {"Arithmetic." + p.stem for p in (formal / "Arithmetic").glob("*.lean")}
replayed = [l[len("replaying "):].strip() for l in replay if l.startswith("replaying ")]
other = [l for l in replay if l.strip() and not l.startswith("replaying ")]
built = [m.group(1) for l in build if (m := re.search(r"Built (\S+) \(", l))]
built_project = [b for b in built if b == "Arithmetic" or b.startswith("Arithmetic.")]
built_other = [b for b in built if b not in built_project]

direct = set()
for line in (formal / "Arithmetic.lean").read_text().splitlines():
    m = re.match(r"import (\S+)", line)
    if m:
        direct.add(m.group(1))

print(f"source modules (import root + formal/Arithmetic/*.lean): {len(expected)}")
print(f"replayed modules: {len(replayed)} (distinct {len(set(replayed))})")
print(f"replayed == expected: {set(replayed) == expected}")
print(f"other lines in replay log: {len(other)} {other[:5]}")
print(f"project modules built: {len(built_project)}; built == expected: {set(built_project) == expected}")
print(f"non-project modules compiled locally by `lake build`: {built_other}")
print(f"modules imported directly by Arithmetic.lean: {len(direct)}")
print(f"project modules reached only transitively: {sorted(expected - direct - {'Arithmetic'})}")
print(f"last build line: {build[-1]}")
