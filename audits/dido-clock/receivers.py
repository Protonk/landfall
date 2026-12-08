"""Run all three handoffs on the same Lean answer table, including padded indices."""

from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
CIRCUITS = ROOT / "experiments" / "circuit-interface"
sys.path.insert(0, str(CIRCUITS))
from circuit import circuit, evaluate


def read_stopped(stopped, odd, selector, index):
    word = stopped + selector * (1 - 2 * odd)
    return (word >> index) & 1


def check(s, words):
    gaps_count = s - 1
    index_width = (s + 1).bit_length()
    _, gates, output = circuit(s)
    groups = [Counter() for _ in range(4)]
    answers = set()
    queries = 0
    for mask, gaps in enumerate(product((0, 1), repeat=gaps_count)):
        stopped, appended = words[mask, 0], words[mask, 1]
        answers.add((stopped, appended))
        divisions = 1 + sum(gaps)
        odd = divisions % 2
        for group, held in zip(groups, [(), stopped, (stopped, odd), min(divisions, 2)]):
            group[held] += 1

        # The first message is the fixed-width tuple of gaps. The second is
        # empty on the singleton frame. The third receiver gets no message.
        message = (odd,) if s >= 2 else ()
        for e, j in product(range(2), range(1 << index_width)):
            owed = (words[mask, e] >> j) & 1
            wires = tuple((j >> i) & 1 for i in range(index_width))
            assert evaluate(gates, output, gaps + (e,) + wires) == owed
            assert read_stopped(stopped, message[0] if message else 1, e, j) == owed
            assert read_stopped(stopped, odd, e, j) == owed
            queries += 1

    assert len(answers) == 1 << gaps_count
    widths = [(max(group.values()) - 1).bit_length() for group in groups]
    assert widths[:3] == [gaps_count, min(gaps_count, 1), 0]
    if s >= 2:
        assert (words[0, 0], words[1, 0], words[0, 1], words[1, 1]) == (4, 4, 3, 5)
    print(s, *widths, queries)
    return queries


def main():
    run = subprocess.run(
        ["lake", "env", "lean", "--run", str(CIRCUITS / "Queries.lean")],
        cwd=ROOT / "formal", text=True, stdout=subprocess.PIPE, check=True,
    )
    frames = defaultdict(dict)
    for line in run.stdout.splitlines():
        s, mask, selector, word = map(int, line.split())
        frames[s][mask, selector] = word
    print("S  frame  +value  +value/parity  capped-divisions-alone  queries/receiver")
    total = sum(check(s, frames[s]) for s in range(1, 9))
    print(f"{total} queries per receiver")


if __name__ == "__main__":
    main()
