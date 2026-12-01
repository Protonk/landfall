# Landfall

Can a finite machine trying to approximate the logarithm be forced, by the information it has to carry, to trace the exponential curve? This repository is a companion to the [published *Landfall*](https://adampunk.com/documents/landfall.pdf).

The first research pass follows Dido’s reversed piece of rope through the machines and observers that can certify its use. [First-pass audit handoff](AUDIT-HANDOFF.md#dido-reverses-voyage-b) · [First mathematical checkpoint](https://github.com/Protonk/landfall/commit/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9)

The second pass prices a receipt for equal first and sixth child bits. A change of preferred end preserves its payout on each marked voyage. Matching the weighted tickets preserves its price, while two fair wire reports alone admit prices one and zero. [Six-bit experiment and checked declarations](AUDIT-HANDOFF.md#one-receipt-on-four-histories) · [The geometric handoff](LANDFALL-LEAN-PLAN.md#6-bring-the-rooted-chase-back-to-the-tiling)

Two voyages, one from each of two translated departure tiles, can produce identical ordered mark pairs and earn opposite payouts. Observing the departure tile supplies the one bit needed to redeem in either chart. [Collision and fresh sampling laws](AUDIT-HANDOFF.md#exact-marks-with-a-private-departure) · [Reading the departure endpoint](LANDFALL-LEAN-PLAN.md#which-parent-names-the-first-child)

At every real horizontal departure offset and every known depth $n\ge2$, the two marks determine the last $n-1$ child choices. Exactly the tickets depending only on those choices can be redeemed from the marks. The sharp uniform error for quoting the logarithmic residual is $\tfrac14\log_2(9/8)$. Keeping one parity bit from the departure endpoint restores the first choice. [Ticket and price theorems](AUDIT-HANDOFF.md#which-tickets-survive-a-forgotten-root) · [Geometric derivation](LANDFALL-LEAN-PLAN.md#what-the-two-depths-determine-at-every-translation)

For a finite phase law, prices for every single registered peg determine the mass difference between each cell and its antipode. Asking for yes at one peg and no at the adjacent peg on the same released phase isolates one cell. Dido can settle the cell-four ticket with two earned pegs and one eight-pulse word. [Price criterion and controls](AUDIT-HANDOFF.md#which-phase-tickets-recover-the-cell-law) · [Named settlement](LANDFALL-LEAN-PLAN.md#how-dido-settles-cell-four)

Before a fresh draw at the turned root, four conditional child probabilities price the ticket on folded cell one. The fair rule gives $1/16$. A copy-or-fresh rule gives $3/32$ under identical pre-departure geometry and marginal odds. After the draw, the two paired marks settle the ticket under either rule. [Fresh-draw handoff](AUDIT-HANDOFF.md#what-licenses-a-price-before-the-fresh-draw) · [Clock fold and physical voyage](LANDFALL-LEAN-PLAN.md#the-same-fold-on-the-clock-and-on-a-voyage)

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

At the research checkpoint the two inventory lists each had 339 names, with four names missing their counterpart. Fable independently reproduced the first-pass closeout at `84f3432` from a fresh clone. That revision’s selected inventory had **341 paired declarations**. The reported axioms across them were `propext`, `Classical.choice`, and `Quot.sound`. The kernel replay covered all 33 project modules including the import root, using mathlib’s compiled artifacts from the pinned cache. The inventory includes selected public results and controls. [Audited inventory](https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Audit.lean) · [Independent reproduction and appendices](https://github.com/Protonk/landfall/blob/6f5ffc8dfb0d8b630261f77c92d752621b2a1a34/audits/FABLE-FIRST-PASS.md#1-reproduction) · [Current inventory](formal/Audit.lean)

The first receipt installment had 365 paired entries and 35 project modules. The two-departure installment had 388 and 36, and the arbitrary-offset result had 424 and 38. The peg-price installment had 455 and 40. The fresh-draw installment has **506 paired entries and 43 project modules**, including the import root. Use the script below from `formal/` to compare the two name sets. [First receipt at 9ca632d](https://github.com/Protonk/landfall/commit/9ca632ddf662fb6c374dc2a5280e59242d86ba0d) · [Two departures at 2d15613](https://github.com/Protonk/landfall/commit/2d1561321f3ae461f6f96826757bf282d3707918) · [Arbitrary offsets at f2861af](https://github.com/Protonk/landfall/commit/f2861af1857fd51a1a5600cf25dd11453eef1081) · [Peg prices at 2289eca](https://github.com/Protonk/landfall/commit/2289ecaec4583658ac572093d9ead753df6e9ea7) · [Current inventory](formal/Audit.lean) · [Project imports](formal/Arithmetic.lean)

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
