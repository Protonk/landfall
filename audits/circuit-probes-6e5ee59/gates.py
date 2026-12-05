"""Measure the two emitted netlists against the stated size and depth bounds.

Run from the repository root with Python 3.9+ (no Lean needed):

    python3 -B audits/circuit-probes-6e5ee59/gates.py
"""

import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "experiments/circuit-interface"))
from circuit import circuit as ripple  # noqa: E402
from prefix_parity import parity_circuit  # noqa: E402


def depth(inputs, gates, output):
    d = [0] * len(inputs)
    for op, *pins in gates:
        d.append(1 + max((d[p] for p in pins), default=-1))
    return d[output]


print("   S | ripple gates  stated<=  exact formula | ripple depth  stated<=  7S+q-ish | "
      "shared gates | shared depth  stated<=")
for s in (1, 2, 3, 4, 5, 8, 16, 32, 64, 128, 200):
    w, n = s + 2, s - 1
    q = (w - 1).bit_length()
    h = (max(n, 1) - 1).bit_length()
    ri, rg, ro = ripple(s)
    pi, pg, po = parity_circuit(s)
    rd, pd = depth(ri, rg, ro), depth(pi, pg, po)
    stated_size = 2 + 9 * w * (s - 1) + 4 * ((1 << q) - 1)
    exact_size = 2 + (8 * w + 1) * (s - 1) + 4 * ((1 << q) - 1)
    stated_depth = 1 + 9 * w * (s - 1) + 3 * q
    print(f"{s:4} | {len(rg):12} {stated_size:9} {exact_size:14} | {rd:12} {stated_depth:9} "
          f"{rd / s:8.2f}/S | {len(pg):12} | {pd:12} {6 * h + 3 + 3 * q:9}")
    assert len(rg) == exact_size
