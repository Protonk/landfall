# Landfall — what Alice must carry

## The result we are trying to assess

*Landfall* was a human-readable bridge from the affine coordinate in a floating-point number to the cost of correcting its logarithm. This project asks whether a second bridge can be made formal. Start from Dido’s isoperimetric equality on the circle and Day’s coarse approximation and refinement. Lift the equality to the log-circle with its defect. Among the finite ways Alice might approximate the logarithm while trying to catch Eve, could even a succession of lucky wrong inputs succeed along only one curve? Does the equality condition force that curve to be the exponential? [Published Landfall](https://adampunk.com/documents/landfall.pdf) · [Day’s paper](https://arxiv.org/abs/2307.15600)

The deliverable is an intermediate artifact for the owner. For each part of the bridge, give the statement that survives, the hypotheses that make it work, and what it can be applied to. A counterexample or an identified missing construction can settle how much further to proceed. The owner will use that assessment to choose the scope of Lean formalization. For the assessment, put the strongest defensible statement beside a worked example and the first implication still owed. In the four-address example, show what changes when Alice retains the prefix tag. In the geometric example, show what changes when the observer forgets the clock. The original finite Lean experiment below gives concrete tests to choose from.

## Start with what the three repos give us

This is an independent local repo in `~/Desktop/Math/landfall/`. The source checkouts are siblings. These revisions identify what was read and provide stable starting points for a fresh checkout.

| Local source | Starting revision | Material to read first |
| --- | --- | --- |
| `../SlideRule/` | [`f484071d8f1e3323ba36beec2e19222b0e84bef8`](https://github.com/Protonk/SlideRule/tree/f484071d8f1e3323ba36beec2e19222b0e84bef8) | [Earlier manuscript and reader guidance](../SlideRule/landfall/), [Day’s coarse and fine stages](../SlideRule/reckoning/DEPARTURE-POINT.md), [the objection to supplying the log grid for free](../SlideRule/reckoning/ABYSSAL-DOUBT.md) |
| `../benford/` | [`d01812ad2e36d0c5cd6ec07fcdd8e171423e2f94`](https://github.com/Protonk/benford/tree/d01812ad2e36d0c5cd6ec07fcdd8e171423e2f94) | [What descends to the log-circle](../benford/memos/uplifts/CIRCLES-UPLIFT.md), [what a law of observed histories measures](../benford/memos/synthesis/substrate/THE-ENSEMBLE.md) |
| `../wedoincircles/` | [`6a215d98692fc066fc6683216d93f06f3f2a497a`](https://github.com/Protonk/wedoincircles/tree/6a215d98692fc066fc6683216d93f06f3f2a497a) | [Dido’s equality](../wedoincircles/iso/DIDOS-PREROGATIVE.md), [strip-to-circle calculation](../wedoincircles/memos/STRIP-H1-HURWITZ-CLOSURE.md), [the two quotient clocks and their phase defect](../wedoincircles/fft/PHASE-DEFECT.md) |

**Shape and clock.** For a positively oriented simple closed plane curve parametrized by arclength, the Hurwitz formula writes the isoperimetric deficit $L^2-4\pi A$ as a sum of nonnegative Fourier terms. At equality only the constant and first modes survive. Changing the speed along the same circle leaves its perimeter and area unchanged. A lift meant to determine Alice’s clock therefore has to say which additional information its parametrization carries. The strip memo supplies a worked precedent. For the radial lift of its particular strip profile, the squared-derivative integral and the polygon’s deficit have the same leading term of order $n^{-2}$ and a computed difference of order $n^{-4}$. [Hurwitz gap](../wedoincircles/corners/HURWITZ-GAP.md) · [Strip lift](../wedoincircles/memos/STRIP-H1-HURWITZ-CLOSURE.md)

**The machine and its observer.** Write a positive normalized binary input as $2^E(1+m)$. Give Alice the affine coordinate $E+m$ and charge her for the correction $F(m)=\epsilon(m)=\log_2(1+m)-m$. In Day’s power-law construction the coarse stage hands the refinement stage a range of $z=x^a y^b$. The coarse coordinate satisfies $L(2x)=L(x)+1$ while its mantissa residual repeats. For the finite reader below use $F_n(j)=F(j/2^n)$, $0\le j<2^n$, the left endpoints on the additive mantissa grid. A cell midpoint, interval envelope, and a law of observations each answer a different question. Multiplication by a fixed positive number descends to the quotient by powers of two. Addition can distinguish $1$ and $2$ after projection has identified them, since adding $1$ gives $2$ and $3$. [Binade coordinates](../SlideRule/reckoning/BINADE-WHITECAPS.md) · [Corrected circle comparison](../benford/memos/uplifts/CIRCLES-UPLIFT.md)

**A counterexample to carry forward.** In the recorded reciprocal-square-root sweep at width five and depth four, the geometric and uniform partitions give optimized errors $0.01025$ and $0.01206$ with layer-dependent charges. Sharing the charges across layers reverses their ordering to $0.02308$ and $0.02200$. Use the recorded results when reading the broad Keystone summary. A uniqueness claim about Alice must say what she may share and which error she is minimizing. [Sweep data](../SlideRule/experiments/wall/results/joined_layer_modes.csv) · [Experiment register, K1](../SlideRule/experiments/EXPERIMENTS.md)

## A finite test that actually selects the exponential grid

This elementary derivation gives the assessment a positive control. On one binade choose a partition $1=x_0<x_1<\cdots<x_N=2$, $N\ge 1$. Score each cell using only its endpoints,

$$
C(a,b)=\frac{(a+b)^2}{4ab}.
$$

The score is invariant under common scaling of $a,b$. Its logarithm measures the midpoint error of the endpoint chord exactly,

$$
\log_2\!\left(\frac{a+b}{2}\right)-\frac{\log_2 a+\log_2 b}{2}
=\frac12\log_2 C(a,b).
$$

Subtracting the affine coordinate $x-1$ from the target cancels from this difference, so the identity also holds for the residual $F(x-1)$, extended continuously to $x=2$. In terms of the ratio $r=b/a$, $C=(r+2+1/r)/4$ increases strictly for $r>1$. The product of the $N$ successive ratios is $2$. Their maximum is at least $2^{1/N}$, with equality precisely when every ratio equals $2^{1/N}$. Thus the unique partition minimizing the largest midpoint error has vertices $x_k=2^{k/N}$. For two cells the split is $\sqrt 2$. Doubling $N$ retains every old vertex. This argument uses no transcendence theorem.

What would transport this result to the chase? Specify Eve’s action, Alice’s legal transitions and observations, and the success criterion. Construct from a successful history a curve with a clock and a deficit. Derive from those rules why equality singles out the exponential clock, or exhibit two successful clocks that the proposed deficit cannot distinguish. The midpoint score supplies an equality case to compare against. Supplying the geometric grid as a primitive would grant Alice the object we wanted the computation to recover. Existence of a compatible history, its probability under random inputs, and a machine’s ability to signal success need separate quantifiers.

The four-address test below asks what information a particular machine loses when it exchanges continuations. The rooted chase asks what can be recovered when a logarithmic address is supplied. Neither experiment currently derives Dido’s equality from the chase. The arithmetic extension would additionally need to turn a hypothesized algebraic relation into a specific forbidden identification of histories. SlideRule asks this for $P(e,\ln 2)=0$. The circle repo discusses $(e,\pi)$. Full Schanuel concerns the transcendence degree of arbitrary rationally linearly independent complex inputs together with their exponentials. [SlideRule’s arithmetic question](../SlideRule/reckoning/ETAK.md) · [Circle project’s arithmetic target](../wedoincircles/memos/LINDEMANN-BRIEF.md)

## Standing guidance to discuss with the owner

Use the owner’s assessment to decide what deserves a standing instruction in [AGENTS.md](AGENTS.md). Discuss what a reusable result should record about its observer and allowed operations, how to identify dependence on transcendence theorems, what to preserve when a candidate fails, and where corrections to earlier work should live. Keep questions awaiting the owner in [OPEN-QUESTIONS.md](OPEN-QUESTIONS.md). The source repos have their own contributor guidance.

## 1. Prepare the evidence for a finite experiment

The Schatte PDFs live outside the remote by design. The corrected 1986 and 1988 memos give the hypotheses, theorem or equation numbers, and expected local files `../benford/sources/schatte/SCHATTE-1986.pdf` and `../benford/sources/schatte/SCHATTE-1988.pdf`. Cite the memo when that is the evidence used. If a disputed step needs the original, put the paper and passage in the questions file. Review of the finite calculations can proceed independently. Day’s paper already ships in the SlideRule checkout. [Source policy](../benford/sources/AGENTS.md) · [Day’s local PDF](../SlideRule/sources/day_generalize_frsr.pdf)

- **benford.** In the 1986 result, Riesz weights $1/j$ apply to the marginal mantissa laws of sums of length $j$ under the theorem’s hypotheses. The 1988 result concerns averages along a realized path under an almost-sure growth hypothesis. Keep sum length, Hölder averaging order, and mantissa coordinate distinct. [1986 memo](../benford/memos/uplifts/schatte/SCHATTE-1986-UPLIFT.md) · [1988 memo](../benford/memos/uplifts/schatte/SCHATTE-1988-UPLIFT.md) · [Repair notes](../benford/memos/FOURIERS-STAR-REPAIR-NOTES.md)
- **SlideRule and wedoincircles.** Reweighting sum lengths changes which marginal laws enter the average. In Fourier’s Star, retain the hypothesis that the machine is confined to the specified averaging depth and average the zero-mass error under those same weights. Distinguish Schatte’s logarithmically winding phase from a constant-step irrational rotation, whose nonzero Fourier modes have ordinary Cesàro mean zero by the finite geometric-sum formula. Record the qualifications when using these arguments here. [Fourier’s Star](../SlideRule/reckoning/FOURIERS-STAR.md) · [Rotation memo](../wedoincircles/measure/IRRATIONAL-ROTATION-NONCLOSURE.md)
- **Landfall.** The pointwise transcendence result concerns interior dyadic machine mantissas. At the first logarithmic split $F(\sqrt2-1)=3/2-\sqrt2$ is algebraic and positive. Specify the hyperbolic binary tiling space and the $\mathrm{PSL}_2(\mathbb R)$ action whenever using Bowen’s obstruction. Keep the published paper as a source and give corrections in this companion.

## 2. Three independent experiments for a candidate Lean pass

| Project | Statement to check | What the integrated experiment can reuse |
| --- | --- | --- |
| SlideRule | Read the six address bits with $r\gets(2r+b)\bmod3$, initially $0$. Each transition adds a freely chosen charge indexed by layer, state, and bit. Future transitions depend on the state and next bit. Prove that two prefixes reaching the same state can exchange suffixes while preserving the sum of the two path scores. | Exact path-incidence counts computed from addresses, an additive score, and a way to tell when a change of order breaks a witness. |
| Benford | Preserve the normalized regular-gap calibration $\int_0^1(c+u-\tfrac12)^2\,du=c^2+1/12$. At $c=0$ the midpoint sample is zero. Also prove $F(b)-F(a)=\mu([a,b])-(b-a)$, where $\mu([a,b])=\log_2((1+b)/(1+a))$ on $0\le a\le b\le1$. | An observer with an explicit sampling law and an exact way to turn a residual increment into a difference of masses. |
| wedoincircles | Compare multiplication in $A=\mathbb Q[X]/(X^4+1)$ with $A_r=\mathbb Q[X]/((X^2+rX+1)(X^2-rX+1))$. Count bilinear products, with rational linear maps free. Give a seven-product exact construction and lower bound for $A$, and a six-product construction for rational $r\ne0$. In the common monomial basis the latter maps tend to multiplication in $A$ as $r\to\sqrt2$ through rationals. | Exact multiplication, approximation in the real coefficient topology, and the concrete element $v=X^2$ in each quotient. At $r=17/12$, $v^2=-1+v/144$. |

The six-product claim is an upper bound for the stated family. For example, at $r=5/2$ the two quadratics split into four distinct rational linear factors, so evaluation permits four products. For the exact seven, interpolate a degree-six product at seven rational points. For the lower bound, $A$ is a four-dimensional field. If six bilinear terms sufficed, choose a nonzero input annihilating the first three left linear forms. Multiplication by that input has rank four, while the three surviving terms have rank at most three. For $A_r$, split the two coprime quadratics and use three products in each. These small arguments keep the formal Laurent-series and larger spectral comparisons available as follow-ups.

## 3. Price one forgotten pairing

Use one input table throughout. Read bits most significant first. Prefixes `00` and `11` reach the same state. Follow either by `0000` or `1111`.

| Prefix | `0000` | `1111` |
| --- | ---: | ---: |
| `00` | 0 | 15 |
| `11` | 48 | 63 |

Entries are integers $j$ with mantissa $j/64$. Put half the mass on each address on one diagonal, then do the same on the other. Both laws have the same prefix and suffix marginals. Prove

$$
D=F_6(15)+F_6(48)-F_6(0)-F_6(63)
=\log_2(553/508)
=\mu([0,15/64])-\mu([48/64,63/64])>0.
$$

Prove the matching upper and lower bounds on **these four addresses**. After a merge, Alice’s scores have the form $a_u+b_v$. Such a table has zero alternating sum, giving worst-case absolute error at least $D/4$. Distribute the discrepancy with alternating signs to attain $D/4$ over $\mathbb R$. The demon knows the fair marginals and must report a real mean. The two extreme means are $D/2$ apart, and their midpoint attains the same worst error. As a control, retain a tag distinguishing the two prefixes. With real charges Alice can now fit all four entries exactly.

Use the same two laws for the circle experiment. Score a history by $s=b_1+b_3$, numbering bits from the most significant. Read $v^s$ in the exact conductor-eight algebra. The means are $0$ and $v$. In the $r=17/12$ quotient the same power readout gives $v/288$ and $v$. Only the exact quotient supplies the order-four character used here. This gives all three projects a part in one experiment on the same four histories.

## 4. Distinguish merging, halting, and approaching a threshold

For a prefix $u$, let $a(u)$ be what Alice has already emitted. To merge several prefixes she must exhibit one **legal continuation** $g(v)$ satisfying $\lvert F_n(uv)-a(u)-g(v)\rvert\le\tau$ for every allowed prefix and suffix in the merge. To halt, the final correction must be a **single admissible constant** $h$ for every such completion. A machine that signals completion must be able to choose the signal from its available state.

Prove the interval test for halting. Intersect the closed intervals of radius $\tau$ around $F_n(uv)-a(u)$ over the completions still possible. A real final charge works exactly when the intersection is nonempty. A rational final charge works exactly when the intersection contains a rational. Use two boundary cases from the table.

- At $\tau=D/4$, a real continuation permits the merge. Alice still cannot halt after `00` even with just the two displayed suffixes, since $F_6(15)/2>D/4$. That strict comparison reduces to $10033^{32}>2^{15}7168^{32}$.
- With **all** charges and the initial offset rational, the four-address infimum is still $D/4$. Every larger tolerance is attainable by density. At equality the four errors are forced to alternate at the bound, forcing the fitted value at address zero to be $D/4$. This is irrational. If $D/4=p/q>0$ were rational, $553^q=2^{4p}508^q$ would equate an odd integer with an even one.

## 5. Move the cut before broadening the machine

Keep the target on the same six-bit addresses and change only the order in which the reader sees their bits. Compare `123456`, `135246`, and the sum of one independent score in each order.

| Equality of total scores for every edge weighting | Forward | Odd positions first | Sum of both readers |
| --- | --- | --- | --- |
| $C(0)+C(63)=C(15)+C(48)$ | Yes | No | No |
| $C(0)+C(53)=C(5)+C(48)$ | Yes | Yes | Yes |

For the failed equality, put unit weight on the second transition when leaving state zero on bit zero, and zero elsewhere in the odd-first reader. For the joint witness, balance the actual path-incidence vectors in both orders. Its residual discrepancy is $\log_2(161/156)>0$. One quarter of this is a certified lower bound on the worst error of the summed reader over all 64 inputs. Its global optimum requires an upper certificate as well.

Now state the general finite problem. For a specified collection $S$ of readers let $\Phi_S(j)$ list their transition counts. Allow an intercept. Over real coefficients define

$$
E(S)=\inf_{b,\theta}\max_j \lvert F_n(j)-b-\theta\cdot\Phi_S(j)\rvert .
$$

Give the demon the expected counts $\mathbb E\Phi_S$. Two probability laws $P,Q$ with equal expected counts certify $E(S)\ge\lvert\mathbb E_PF_n-\mathbb E_QF_n\rvert/2$. Prove this direction first. The full finite duality says the maximum of these certificates equals $E(S)$, by sup-norm duality. The elementary four-address proof is sufficient to check the first integration.

For a single fixed bit order, generalize the exact result using the strict decrease of Benford density. Two distinct prefix offsets assign different Benford mass to equal positive suffix increments. Consequently an exact deterministic reader with purely additive real edge output needs $2^k$ distinct states after $k<n$ bits in any fixed order. The open extension lets Alice choose up to $s$ readers of width $q$, their orders and transition tables, and sum their scores. Fix $n,q,s,\tau$ before asking whether some such collection attains error $\le\tau$. To rule them all out it is enough that **each allowed collection has a witness**, which may differ across collections. The family 379 tagged-permutation construction is a useful comparison for what an exact reassembly has to remember. [Family 379 on reassembling a sum](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex)

## 6. Bring the rooted chase back to the tiling

On $1\le x<2$, let $T(x)=x^2/2^b$, with $b=1$ if $x^2\ge2$, zero otherwise. After emitting $n$ logarithmic address bits, let Alice use the coarse coordinate on $T^n(x)$. Prove that the remaining error is $2^{-n}F(T^n(x)-1)$. Each logarithmic cell, with endpoints $2^{j/2^n}$ and $2^{(j+1)/2^n}$, carries one bump of height $2^{-n}M$, $M=\max F$. Its unsigned variation is $2^{1-n}M$. The normalized cell masses $2^{-n}$ agree under refinement and determine $dx/(x\ln2)$ on the binade. Use one-sided endpoint values where a cell is half-open.

This is an affirmative control for the demon. A chosen root and logarithmic address supply enough geometry to aggregate. To invoke Bowen one would need to **derive** from an allowed computation a single probability measure on the specified tiling space that every element of the symmetry group preserves. An equivariant rule assigning a different measure to each root still leaves a root to choose. State what changing a computational cut does to the proposed construction and why its dependence on the root would disappear. A missing map is a specific open mathematical question.

For positive operands $x\ge y$, logarithmic addition satisfies $\log_2(x+y)-\log_2 x=y/x+F(y/x)$. This gives the chase an explicit point of contact with scientific notation. To transfer a cost bound, say who supplies the ratio, in what representation, and which operations Alice pays for.

The quantitative arithmetic question can likewise stand on its own. The one-binade height $M=1-\log_2(e\ln 2)$ is unconditional. Schanuel would give $P(e,\ln2)\ne0$ for every nonzero integer polynomial $P$. A precision claim requires identifying an expression Alice is obliged to resolve and bounding its separation from zero in terms of the allowed description size. A GRH or circuit-theoretic input belongs at the first such precisely stated dependency. [Zhang’s discussion of the bound at (5.5)](https://hexagonmath.org/pdf/2611.00809v2)

## If the owner selects the original finite Lean pass

Use one CLI-driven Lake project under `landfall/formal/`, with independent modules `Arithmetic/SlideRule.lean`, `Arithmetic/Benford.lean`, and `Arithmetic/WeDoInCircles.lean`. The capital in the Lean module name is independent of the lowercase source directory. Let `Arithmetic/Crossings.lean` import the three modules and let the default target build them through `Arithmetic.lean`.

The selected mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` specifies `leanprover/lean4:v4.33.1`. Pin both. On macOS, `brew install elan-init` supplies Elan if needed. From `formal/`, run `lake update` when generating the initial manifest, then `lake exe cache get` and `lake build`. Commit the manifest and use it for the fresh-checkout build. Sage can discover candidate witnesses. Lean should reconstruct them from the defined transitions. [Pinned toolchain](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/lean-toolchain) · [Lake](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)

### Acceptance criteria for that pass

A clean checkout builds the three independent modules and the shared four-address and two-reader witnesses. Lean checks both inequalities at the first optimum, the rational boundary case, the changed-order counterexample, and the surviving lower bound. Inspect the exported statements and their `#print axioms` output for accidental assumptions or placeholder proofs. Keep the general duality, uniform moving-cut estimates, and tiling transport individually identifiable as checked results or explicitly quantified open questions. The first pass succeeds when a reader can change one resource or observer and tell exactly which conclusion has to be reconsidered.

