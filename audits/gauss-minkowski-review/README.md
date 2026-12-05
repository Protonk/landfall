# Review of the Gauss–Minkowski branch at `aed82f7`

This review records findings against `aed82f7`. The merged implementation includes the streaming-bound repair and the qualifications on digits and clocks. The original line references resolve in the pinned review. [Review at its original revision](https://github.com/Protonk/landfall/blob/5faea9c68cea6fe939bb2e979aaf63a1d33cc55a/audits/gauss-minkowski-review/README.md) · [Integration handoff](../GAUSS-MINKOWSKI-HANDOFF.md)

**Request changes before merging.** The maintained Lean module establishes the mediant reading and the counted Farey identities. The published integral bracket also survives an independent computation. One accepted input makes the reusable streaming routine certify a false interval, and several statements about what a scorer can infer exceed the hypotheses in Lean. These corrections can be made while the four game rules remain open. [Reviewed revision](https://github.com/Protonk/landfall/commit/aed82f720ed3e92daf91290f92228ee547f55ff6) · [Game rules at the reviewed revision](https://github.com/Protonk/landfall/blob/aed82f720ed3e92daf91290f92228ee547f55ff6/OPEN-QUESTIONS.md#eves-word-read-through-mediants)

## Findings before merge

### 1. The streaming routine can exclude the integral

At depth 7, `streaming_certificate(7, precision=1, fraction_bits=4)` returns a lower bound of $1247/2048$. At the same depth, `exact_certificate(7)` proves $I<37/64=1184/2048$. The failure also occurs at depth 16 with precision 8 and 16 fractional bits. [Cutting the product](../../experiments/gauss-minkowski/stieltjes.py#L144) · [Converting it to a logarithm](../../experiments/gauss-minkowski/stieltjes.py#L155)

The upper mantissa sets the common shift. Rounding down can turn the lower mantissa into zero. Its bit length is then zero, so `_mantissa` supplies exponent $-1$ and `_log2_below` returns $-1$ for that zero. For the depth-7 row above the retained lower mantissa is zero and the shift count is 550. The routine reports $549$ as a lower bound for $\log_2 D_7$, whose integer part is $496$. Preserve a positive lower bound, or reject the enclosure and retry at greater precision before issuing a certificate. Add this disjoint pair as a regression. The existing small-depth tests compare intersecting brackets, which allows a narrow but misplaced bracket to pass some checks. [Logarithm extraction](../../experiments/gauss-minkowski/stieltjes.py#L161) · [Existing comparison](../../experiments/gauss-minkowski/test_gauss_minkowski.py#L633)

### 2. A completed run can give the wrong numerical digit for a completion

For `01`, the half-open completion cell contains $1/3$ and $2/5$. Their fractional-part digits are respectively 3 and 2. The greatest common prefix of the numerical digit lists is empty. The run decoder returns `(2,)`, which every extension of the **address record** retains. In particular `01000…` codes $1/3$ using $[2,1]$. Lean proves digit 3 at the left endpoint and digit 2 on $(1/3,1/2]$. The test for the continuation guarantee compares `blocks(word + tail)` with `blocks(word)`. Issue a uniform numerical digit only after fixing its convention and checking the entire permitted cell. Changing to the other published convention also requires care. On `0110` the completed runs are $(2,2)$, but its left endpoint $2/5$ has successive source digits 2 and 1. [Account of every completion](../../GAUSS-MINKOWSKI.md#with-the-whole-word-and-one-letter-at-a-time) · [Lean statement](../../formal/Arithmetic/SternBrocot.lean#L455) · [Decoder](../../experiments/gauss-minkowski/clocks.py#L149) · [Review proof](Counterexamples.lean#L8)

The Gray-code example needs the same distinction. With R at $1/2$, an interior point of `11` such as $3/4$ goes to $1/3$ and has itinerary RL. Its named left endpoint $2/3$ goes to $1/2$ and has itinerary RR. The implementation of `itinerary` specifies an interior point. Keep RL as the address-to-cell counterexample and state what happens to the named point alongside it. The different-depth collision between `01` and `011` is valid for an observer who receives only completed digits. Supplying the depth recovers the open run and distinguishes the histories. [Gray-code test](../../experiments/gauss-minkowski/test_gauss_minkowski.py#L158) · [Collision and depth control](../../experiments/gauss-minkowski/test_gauss_minkowski.py#L374) · [Endpoint and interior in Lean](Counterexamples.lean#L22)

### 3. Identifying the whole carry clock requires a dense orbit

`CarryClock.equal_strides` takes a rooted, range-bounded reading and equal lifted strides at every tick. Its conclusion identifies the stride and the reading **at visited positions**. For the whole binade, `clock_identified` also requires monotonicity and an irrational $\log_2 m$. Every rational figure $1<m<2$ meets the latter condition. The table currently allows an arbitrary fixed figure. For $m=\sqrt{2}$ the walk alternates between $1$ and $\sqrt{2}$. A reading that is zero below $\sqrt{2}$ and $1/2$ from there up is rooted and monotone, advances by $1/2$ every tick, and disagrees with the logarithm at $5/4$. The accompanying Lean example checks all four assertions. [Clock table](../../GAUSS-MINKOWSKI.md#which-marks-get-equal-arcs) · [Orbit theorem](../../formal/Arithmetic/CarryClock.lean#L230) · [Binade theorem](../../formal/Arithmetic/CarryClock.lean#L351) · [Counterexample](Counterexamples.lean#L29)

The README assigns the second stride $65/128$ to a reading it has just called $x-1$. On the same $3/2$ walk, $x-1$ gives second stride $5/8$ and $Q(x-1)$ gives $65/128$. Both start with $1/2$. The native endpoint correspondence uses $u=1+Q(s)$ for a Stern–Brocot endpoint $s$. Moving the Stern–Brocot interval to the binade by translation uses $x=1+s$. A statement about applying $Q$ to the translated point must specify that choice. [README passage](../../README.md#landfall) · [Native mark](../../formal/Arithmetic/SternBrocot.lean#L226) · [Affine strides](../../formal/Arithmetic/CarryClock.lean#L378) · [Translated $Q$ strides](../../formal/Arithmetic/SternBrocot.lean#L1050)

### 4. The return and invariant-law statements need their domains

For a starting mantissa $0<y<1$, the half-open sections give the two advertised return conventions. At $y=1$ on $(1,2]$, the starting Farey point $1/2$ visits $1$, then $0$, then stays at $0$. There is no positive return to the section $[1/2,1)$. The Python test equates the no-return sentinel `(None, 0)` with the source's assigned terminal value. At $y=0$ on $[1,2)$ the starting Farey point $1$ likewise never returns. Give the first-return statement on its domain and state the terminal assignments separately. In the common interior the map values differ in one step precisely at $1/k$ for $k\ge2$. Other rationals can encounter a difference at a later step. [Return routine](../../experiments/gauss-minkowski/measures.py#L143) · [Sentinel comparison](../../experiments/gauss-minkowski/test_gauss_minkowski.py#L495) · [Bettin, Drappeau and Spiegelhofer, §2.2](https://arxiv.org/pdf/1704.05253#page=6)

The selection premise is **Gauss stationarity and absolute continuity**. The owner-facing summary drops stationarity. Uniform length already has a density and gives `01` mass $1/6$, whereas the Gauss law gives it $\log_2(9/8)$. The cumulative-function test in the account also needs atomless laws or explicit endpoint terms. For example $r=(\sqrt5-1)/2$ is a fixed point. Its stationary point mass has $\phi(r)=1$ for the right-continuous distribution function, while the displayed sum at $t=r$ is zero since $1/(1+r)=r$. The two continuous laws considered in the report satisfy the displayed equation. [Stated selection premise](../../GAUSS-MINKOWSKI.md#premises-that-would-select-the-logarithm) · [Owner-facing wording at the reviewed revision](https://github.com/Protonk/landfall/blob/aed82f720ed3e92daf91290f92228ee547f55ff6/OPEN-QUESTIONS.md#eves-word-read-through-mediants) · [Cumulative-function test](../../GAUSS-MINKOWSKI.md#three-weights-on-one-cell)

## What the Lean proofs support

| Intended use | Support at the reviewed revision |
| --- | --- |
| Construct a cell from any finite word | `Cell.child` and `cell` use natural-number addition. `unimodular`, `width`, `mediant_mem`, `child_ends`, nesting and `cover` establish the finite geometry. Cover uses closed cells, so a shared endpoint can belong to two cells. [Construction](../../formal/Arithmetic/SternBrocot.lean#L23) · [Cover](../../formal/Arithmetic/SternBrocot.lean#L232) |
| Identify the normalized mediant reading | `questionMark` is a supremum of dyadic values constructed from the words. Lean proves the endpoint values, monotonicity, existence and uniqueness on $[0,1]$. `EqualChildren` fixes both roots and asks for the midpoint equation at every cut. `timed_equality_iff` compares the two sibling arcs. A string of incoming zeros keeps naming the same left endpoint while the cell arc halves. A rule scoring equality at every cut is a further game premise. [Definition](../../formal/Arithmetic/SternBrocot.lean#L168) · [Construction and uniqueness](../../formal/Arithmetic/SternBrocot.lean#L354) |
| Advance the Farey dynamics | `questionMark_farey` proves the intertwining identity at every point of $[0,1]$. `questionMark_gauss` takes the positive integer $k$ and both closed-branch inequalities as inputs. At $1/k$, the adjacent counts land at 1 and 0. A global single-valued digit map needs its endpoint convention. The homeomorphism that makes the intertwining a topological conjugacy is sourced to Panti. [Global identity](../../formal/Arithmetic/SternBrocot.lean#L934) · [Counted identity](../../formal/Arithmetic/SternBrocot.lean#L995) · [Panti, §1](https://arxiv.org/pdf/0705.0584#page=1) |
| Read the laws and weights | `three_weights` proves all four values reported for `01`. `two_branches` verifies the two inverse formulas for targets $u>1$, and `haar_preimages` is an identity of logarithms of endpoint ratios. Measure preservation on Borel sets, inducing, ergodicity, singularity and the dimension interpretation use derivations or sources. The digit means follow from the three digit laws. The distance $4087/22880$ is the maximum over **unions** of depth-5 cells for the level-4 approximant. [Four values](../../formal/Arithmetic/SternBrocot.lean#L607) · [Endpoint-ratio theorem](../../formal/Arithmetic/SternBrocot.lean#L1098) · [Finite partition distance](../../experiments/gauss-minkowski/measures.py#L242) |

## Independent numerical check

I reproduced $E=1{,}198{,}761$ at depth 20 and the depth-26 streaming interval. With the recorded precision of 192, the two final lower mantissas have 337 and 260 bits, respectively. A lower mantissa rounded to zero stays zero, so both rows avoided the failure above.

A second computation visits all $2^{26}$ leaves by mediant insertion and counts how often each integer occurs in $\log_2(a+b)-\log_2 b$ for the left endpoint $a/b$. It encloses each logarithm by the positive-term series for $\ln((1+z)/(1-z))$ with $0\le z\le1/3$, directed integer rounding and a geometric tail bound. The right-endpoint sum exceeds the left-endpoint sum by one before division by $2^{26}$. This independently gives **$0.571613894029\le I\le0.571613908931$**. Kinney's identity and Mantica's quadrature enter only the comparison with published results. The decimal printed in Remark 4.3 lies outside even the depth-20 bracket. [Independent calculation](cell_integral.py) · [Kesseböhmer and Stratmann, Corollary 4.2 and Remark 4.3](https://arxiv.org/pdf/0706.0453#page=9) · [Mantica, Table 2](https://arxiv.org/pdf/1603.05815#page=19)

In the streaming cost table, $201{,}326{,}592$ counts **row factors**. Each factor multiplies the lower and upper bound separately, for $402{,}653{,}184$ bound multiplications before logarithm extraction. The largest observed product register is 403 bits. One more tree level doubles the number of factors for this algorithm. The stated $0.69n$ endpoint size likewise describes the largest individual endpoint integer. The orientation flag stays one bit and can be read from the side of the open run when both tasks share state. [Multiplications](../../experiments/gauss-minkowski/stieltjes.py#L144) · [Factor count](../../experiments/gauss-minkowski/stieltjes.py#L224) · [Endpoint storage](../../experiments/gauss-minkowski/farey_dyadic.py#L76)

## Verification and integration

| Source tested | Build jobs | Distinct paired declarations | Kernel replay including import root |
| --- | ---: | ---: | ---: |
| `aed82f7` | 2,253 | 884 | 63 of 63 |
| Scratch source tree with both `aed82f7` and `main` at `b0d14e9` | 2,254 | 896 | 64 of 64 |

Both builds started with empty project build directories and copies of the nine pinned dependencies and their compiled artifacts. The cold network cache path remains untested. I ran the README's single `lake env leanchecker -v Arithmetic` invocation on each tree with `LEAN_NUM_THREADS=3` and an open-file limit of 16384. The report's three lists describe Fable's run. The README still contains the single invocation. Each project source was reachable from the import root and appeared in its replay log. Both inventories paired every printed signature with its axiom report. The axiom names across the audits were `propext`, `Classical.choice` and `Quot.sound`. The branch audit reproduced SHA-256 `5bf9fa9b932d621e38e8bf00d9fadc327882dbfa028369de47eacd98cd3b9d13`. [Project procedure](../../README.md#reproduce-the-lean-passes) · [Original audit record](../../AUDIT-HANDOFF.md#the-mediant-reading-of-eves-word)

I combined the two source snapshots in a scratch directory. Four files had overlapping additions, in the two Lean import/audit files, the README and the audit handoff. Keeping both sets of additions gave exactly the union of the published inventories. The 54 Gauss–Minkowski tests passed on each tree. On the combined tree the 15 counting and 21 Benford tests, the 12,480 retained-reading comparisons, and the rendezvous and stride-report scratch replays also passed. A future merge still needs the prose reconciled. [Retained-reading work at the tested main revision](https://github.com/Protonk/landfall/blob/b0d14e9b0c80cb9fb7d7173d1c6a6261fc31a397/RETAINED-MARKS.md)

The counterexamples and the independent integral check run from the repository root after the maintained build.

```sh
(cd formal && lake env lean -DwarningAsError=true ../audits/gauss-minkowski-review/Counterexamples.lean)
python3 -B audits/gauss-minkowski-review/cell_integral.py 26
```

The following assertion reproduces the old streaming failure at `5faea9c`. On current main the regression checks both bounds against the exact product. [Maintained regression](../../experiments/gauss-minkowski/test_gauss_minkowski.py#L674)

```sh
PYTHONPATH=experiments/gauss-minkowski python3 -B - <<'PY'
from stieltjes import exact_certificate, streaming_certificate
stream = streaming_certificate(7, precision=1, fraction_bits=4)
exact = exact_certificate(7)
print(stream["low"], exact["high"])
assert stream["low"] > exact["high"]
PY
```
