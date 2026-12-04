"""Generate the bounded-fan-in circuit or compare all its outputs for S = 1..8."""

import argparse
import itertools
from pathlib import Path
import subprocess
import sys


def circuit(s):
    """Return input names, gates in topological order, and the output wire ID."""
    if s < 1:
        raise ValueError("the digit sum must be positive")
    width = s + 2
    k = (width - 1).bit_length()
    inputs = [f"x{i}" for i in range(s - 1)] + ["e"] + [f"j{i}" for i in range(k)]
    gates = []

    def gate(op, *pins):
        wire = len(inputs) + len(gates)
        gates.append((op, *pins))
        return wire

    def mux(select, low, high):
        return gate("OR", gate("AND", gate("NOT", select), low), gate("AND", select, high))

    e = s - 1
    zero = gate("ZERO")
    word = [e, e, gate("NOT", e)] + [zero] * (width - 3)
    for gap in reversed(range(s - 1)):
        # Constant 2**(s+1-gap) minus the old word, from its low bit upward.
        borrow = zero
        updated = []
        for i, bit in enumerate(word):
            either = gate("OR", bit, borrow)
            both = gate("AND", bit, borrow)
            difference = gate("AND", either, gate("NOT", both))
            if i == s + 1 - gap:
                difference = gate("NOT", difference)
                borrow = both
            else:
                borrow = either
            updated.append(mux(gap, bit, difference))
        word = updated

    word.extend([zero] * ((1 << k) - width))
    for i in range(k):
        index_bit = s + i
        word = [mux(index_bit, low, high) for low, high in zip(word[::2], word[1::2])]
    return inputs, gates, word[0]


def evaluate(gates, output, bits):
    values = list(bits)
    for op, *pins in gates:
        if op == "ZERO":
            value = 0
        elif op == "NOT":
            value = 1 - values[pins[0]]
        elif op == "AND":
            value = values[pins[0]] & values[pins[1]]
        elif op == "OR":
            value = values[pins[0]] | values[pins[1]]
        else:
            raise ValueError(op)
        values.append(value)
    return values[output]


def check():
    here = Path(__file__).resolve().parent
    sys.path.insert(0, str(here.parent / "gauss-minkowski"))
    from farey_dyadic import minkowski_from

    run = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", str(here / "Queries.lean")],
        cwd=here.parents[1] / "formal", stdout=subprocess.PIPE, text=True, check=True,
    )
    rows = iter(run.stdout.splitlines())
    queries = 0
    for s in range(1, 9):
        inputs, gates, output = circuit(s)
        width = s + 2
        k = (width - 1).bit_length()
        depths = [0] * len(inputs)
        for op, *pins in gates:
            depths.append(1 + max((depths[p] for p in pins), default=-1))
        assert depths[output] <= 1 + 9 * width * (s - 1) + 3 * k
        assert len(gates) <= 2 + 9 * width * (s - 1) + 4 * ((1 << k) - 1)
        for mask, gaps in enumerate(itertools.product((0, 1), repeat=s - 1)):
            ends = [0] + [i for i, cut in enumerate(gaps, start=1) if cut] + [s]
            digits = [b - a for a, b in zip(ends, ends[1:])]
            for e in (0, 1):
                expected = (1 << (s + 1)) * minkowski_from(digits + ([2] if e else []))
                assert expected.denominator == 1 and 0 <= expected <= 1 << (s + 1)
                lean_row = tuple(map(int, next(rows).split()))
                assert lean_row == (s, mask, e, expected.numerator), (lean_row, digits, expected)
                for j in range(1 << k):
                    index = tuple((j >> i) & 1 for i in range(k))
                    bit = evaluate(gates, output, gaps + (e,) + index)
                    assert bit == ((expected.numerator >> j) & 1), (s, gaps, e, j, bit)
                    queries += 1
    assert next(rows, None) is None
    print(f"{queries} queries agree for S = 1..8 (Lean, gates, exact digit sum)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--netlist", type=int, metavar="S", help="print the circuit for digit sum S")
    args = parser.parse_args()
    if args.netlist is None:
        check()
    else:
        if args.netlist < 1:
            parser.error("S must be positive")
        inputs, gates, output = circuit(args.netlist)
        for wire, name in enumerate(inputs):
            print(wire, "INPUT", name)
        for wire, node in enumerate(gates, start=len(inputs)):
            print(wire, *node)
        print("OUTPUT", output)
