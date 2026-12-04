"""Compare what the Lean definitions compute with the Python receiver.

Run from the repository root after the maintained build:

    (cd formal && lake env lean ../audits/gauss-minkowski-reuse/Differential.lean) \
        | python3 -B audits/gauss-minkowski-reuse/compare_with_lean.py

Lean prints `CarryCells.read` on every binary tape through tick 12 and
`ChangeEvaluation.encode` on every digit list of sum at most 8 with up to three further
letters. Python's `CarryReceiver.observe` rejects a tape no slope in [0,1) produces. Lean's
`read` returns a word for every tape. The comparison is on the tapes Python accepts.
"""

from pathlib import Path
import sys

HERE = Path(__file__).resolve()
sys.path.insert(0, str(HERE.parents[2] / "experiments" / "gauss-minkowski"))

from carry_bracket import CarryReceiver, open_repeats  # noqa: E402
from farey_dyadic import blocks  # noqa: E402


def main():
    accepted = rejected = encoded = reports = 0
    rejected_examples = []
    for line in sys.stdin:
        parts = line.split()
        if not parts:
            continue
        if parts[0] == "R":
            n, tape, word = int(parts[1]), parts[2] if len(parts) == 8 else "", parts[-5][1:-1]
            lean_cell = tuple(int(x) for x in parts[-4:])
            receiver = CarryReceiver()
            try:
                for bit in tape:
                    receiver = receiver.observe(int(bit))
            except ValueError:
                rejected += 1
                if len(rejected_examples) < 3 and n == 3:
                    rejected_examples.append((tape, word, lean_cell))
                continue
            c = receiver.rate_cell
            assert receiver.ticks == n
            assert receiver.word == word, (tape, receiver.word, word)
            assert (c.a, c.b, c.c, c.d) == lean_cell, (tape, lean_cell)
            # The complete report Python reads off the word restores the same word,
            # and Lean's quotient (N - v) / s agrees with the open run it reports.
            record = blocks(word)
            restored = CarryReceiver.from_completed(n, record.completed)
            assert restored.word == word, (tape, record)
            assert open_repeats(n, record.completed) == record.run - 1, (tape, record)
            accepted += 1
        elif parts[0] == "E":
            ds = tuple(int(x) for x in parts[1][1:-1].split(",") if x)
            h, word = int(parts[2]), parts[3][1:-1]
            b, d = int(parts[4]), int(parts[5])
            record = blocks(word)
            assert record.completed == ds and record.run == h + 1, (ds, h, word, record)
            encoded += 1
            # evaluate_report: s, v are chosen by the parity of the digit count.
            s, v = (d, b) if len(ds) % 2 else (b, d)
            for n in range(0, 4 * (b + d) + 2):
                try:
                    extra = open_repeats(n, ds)
                except ValueError:
                    continue
                assert extra == max(0, n - v) // s, (ds, n, extra, s, v)
                reports += 1
    print(f"{accepted} accepted tapes agree with Lean's read and cell")
    print(f"{rejected} tapes Python rejects; Lean's read returns a word for each, e.g. "
          + "; ".join(f"tape {t} -> word '{w}' cell {c}" for t, w, c in rejected_examples))
    print(f"{encoded} encodings agree with the Python block decoder")
    print(f"{reports} (digit list, tick) pairs agree on the open-run quotient")


if __name__ == "__main__":
    main()
