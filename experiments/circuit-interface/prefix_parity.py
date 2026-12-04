"""Generate the shared prefix-parity circuit and cross-check the two netlists."""

import argparse
import itertools

from circuit import check as check_ripple
from circuit import circuit as ripple_circuit
from circuit import evaluate


def parity_circuit(s):
    """Return inputs, binary-basis gates in topological order, and the output ID."""
    if s < 1:
        raise ValueError("the digit sum must be positive")
    n = s - 1
    width = s + 2
    q = (width - 1).bit_length()
    inputs = [f"x{i}" for i in range(n)] + ["e"] + [f"j{i}" for i in range(q)]
    gates = []

    def gate(op, *pins):
        wire = len(inputs) + len(gates)
        gates.append((op, *pins))
        return wire

    def xor(a, b):
        return gate("AND", gate("OR", a, b), gate("NOT", gate("AND", a, b)))

    def mux(select, low, high):
        return gate("OR", gate("AND", gate("NOT", select), low), gate("AND", select, high))

    zero = gate("ZERO")

    def prefixes(wires):
        """All inclusive prefixes, with the empty prefix in slot zero."""
        if len(wires) <= 1:
            return [zero] + wires
        # Each pair contributes one shared subtree total on the way up.
        totals = [xor(a, b) for a, b in zip(wires[::2], wires[1::2])]
        if len(wires) % 2:
            totals.append(wires[-1])
        coarse = prefixes(totals)
        # The coarse prefixes are the left boundaries. Recover each pair's midpoint.
        result = []
        for i, left in enumerate(wires[::2]):
            result.append(coarse[i])
            if 2 * i + 1 < len(wires):
                result.append(xor(coarse[i], left))
        return result + [coarse[-1]]

    parity = prefixes(list(range(n)))
    e = n
    bit_one = gate("AND", e, gate("NOT", parity[-1]))
    word = [e, bit_one, gate("NOT", bit_one)] + list(reversed(parity[:-1]))
    word.extend([zero] * ((1 << q) - width))
    for i in range(q):
        word = [mux(s + i, low, high) for low, high in zip(word[::2], word[1::2])]
    return inputs, gates, word[0]


def check():
    # The baseline checks the ripple output and the Lean answer against the exact
    # rational digit sum on all these same assignments, including padded indices.
    check_ripple()
    queries = 0
    for s in range(1, 9):
        inputs, gates, output = parity_circuit(s)
        ripple_inputs, ripple_gates, ripple_output = ripple_circuit(s)
        assert inputs == ripple_inputs
        n = s - 1
        q = (s + 1).bit_length()
        height = (max(n, 1) - 1).bit_length()
        assert len(gates) == 8 * max(n - 1, 0) + 4 * ((1 << q) - 1) + 4
        depths = [0] * len(inputs)
        for op, *pins in gates:
            depths.append(1 + max((depths[p] for p in pins), default=-1))
        assert depths[output] <= 6 * height + 3 + 3 * q
        for bits in itertools.product((0, 1), repeat=len(inputs)):
            actual = evaluate(gates, output, bits)
            expected = evaluate(ripple_gates, ripple_output, bits)
            assert actual == expected, (s, bits, actual, expected)
            queries += 1
    print(f"{queries} shared-prefix and ripple outputs agree for S = 1..8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--netlist", type=int, metavar="S", help="print the circuit for digit sum S")
    args = parser.parse_args()
    if args.netlist is None:
        check()
    else:
        if args.netlist < 1:
            parser.error("S must be positive")
        inputs, gates, output = parity_circuit(args.netlist)
        for wire, name in enumerate(inputs):
            print(wire, "INPUT", name)
        for wire, node in enumerate(gates, start=len(inputs)):
            print(wire, *node)
        print("OUTPUT", output)
