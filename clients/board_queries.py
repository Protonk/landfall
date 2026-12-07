"""Turn one reviewer's table into propositions for two independent kernels."""

import argparse
from fractions import Fraction
from pathlib import Path


def numeral(token):
    value = Fraction(token)
    return f"({value})"


def write_queries(table, destination):
    lean = ["import Arithmetic.ThreeMoveReplay", "open Landfall.ThreeMoveReplay Landfall.CarryClock", ""]
    rocq = ["From Stdlib Require Import Reals Lra.", "From Dense Require Import Game.",
            "From Board Require Import ThreeMoves.", "Local Open Scope R_scope.", ""]
    rows = 0
    for n, line in enumerate(table.read_text().splitlines(), 1):
        fields = line.partition("#")[0].split()
        if not fields:
            continue
        if len(fields) != 3 or fields[2] not in {"yes", "no"}:
            raise ValueError(f"{table}:{n}: expected HALVING SILENT yes|no")
        try:
            a, b = map(numeral, fields[:2])
        except (ValueError, ZeroDivisionError) as error:
            raise ValueError(f"{table}:{n}: invalid notch coordinate") from error
        possible = fields[2] == "yes"
        lean.extend([f"theorem drawing_{n} :",
                     f"    {'' if possible else '¬ '}(∃ f, Fits f ∧ f (orbit (3/2) 7) = {a} ∧ f (orbit (3/2) 8) = {b}) := by",
                     "  rw [possible_hidden_marks_iff]", "  norm_num", ""])
        rocq.extend([f"Example drawing_{n} :",
                     f"  {'' if possible else '~ '}(exists f, fits f /\\ f (orbit (3/2) 7) = {a} /\\ f (orbit (3/2) 8) = {b}).",
                     "Proof. rewrite possible_hidden_marks_iff; intuition lra. Qed.", ""])
        rows += 1
    if not rows:
        raise ValueError(f"{table}: expected at least one drawing")
    (destination / "BoardQueries.lean").write_text("\n".join(lean))
    (destination / "BoardQueries.v").write_text("\n".join(rocq))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    try:
        write_queries(args.table, args.destination)
    except (ValueError, OSError) as error:
        parser.exit(1, f"{error}\n")
