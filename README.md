# Landfall

Can a finite machine trying to approximate the logarithm be forced, by the information it has to carry, to trace the exponential curve? This repository is a companion to the [published *Landfall*](https://adampunk.com/documents/landfall.pdf).

Start with the **[audit handoff](AUDIT-HANDOFF.md)**. It opens with Dido reversing a piece of rope, then gives a short route through the proofs, the information each navigator receives, and the controls that change the answer. The mathematical research pass closed at [`042b9b62d5af5fcdc65f3825f8f511c00e71c1b9`](https://github.com/Protonk/landfall/commit/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9).

The Landfall permalinks open with repository access on GitHub. In a clone, the same proof is at the path after the SHA, at the indicated line under `formal/Arithmetic/`.

The [research plan](LANDFALL-LEAN-PLAN.md) holds the literary motivation, paper arguments, recorded experiments and historical build order. [Open questions](OPEN-QUESTIONS.md) collects the decisions still owed by the chase. [AGENTS.md](AGENTS.md) is the contributor guide.

## Reproduce the Lean passes

Use a fresh checkout of the revision being audited, with Git and Elan on the path. Run these commands in order from the repository root. Let the build finish successfully before inspecting or replaying its output. The project pins Lean `4.33.1` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Lake reads the committed dependency manifest. [Toolchain](formal/lean-toolchain) · [Manifest](formal/lake-manifest.json)

```sh
cd formal
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Base Mathlib.Tactic.Positivity Mathlib.NumberTheory.Real.Irrational Mathlib.Order.PiLex Mathlib.SetTheory.Ordinal.Arithmetic
lake build
lake env lean Audit.lean
lake env leanchecker -v Arithmetic
```

At the research checkpoint the two inventory lists each had 339 names, with four names missing their counterpart. The closeout audit has **341 distinct declarations**, each with a statement and an axiom report. The union of the reported axioms is `propext`, `Classical.choice`, and `Quot.sound`. The separate kernel command replays **33 project modules**, including the import root. [Audit inventory](formal/Audit.lean) · [Import root](formal/Arithmetic.lean)

To compare the two name sets yourself, run this from `formal/` with Python 3.

```sh
python3 - <<'PY'
from pathlib import Path

lines = Path("Audit.lean").read_text().splitlines()

def names(directive):
    return [line.split()[-1] for line in lines if line.startswith(directive + " ")]

checks = names("#check")
reports = names("#print axioms")
assert len(checks) == len(set(checks))
assert len(reports) == len(set(reports))
assert set(checks) == set(reports)
print(f"{len(checks)} paired declarations")
PY
```
