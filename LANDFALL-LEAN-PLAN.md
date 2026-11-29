# Landfall — what Alice must carry

Build a Lean experiment that can answer three questions. When may two histories share the same continuation? When may Alice announce that this turn was her last? When she changes the cut through the computation, which information about the pairing of histories and continuations still matters?

Start with Day’s coarse/fine separation. Write a positive normalized binary input as $2^E(1+m)$. Give Alice the affine coordinate $E+m$ and charge her for the correction $F(m)=\log_2(1+m)-m$. On a finite input use $F_n(j)=F(j/2^n)$, $0\le j<2^n$. These are left endpoints on the additive mantissa grid. Older experiments using cell centers, interval envelopes, or another observer keep their own targets. [Mike Day’s paper](https://arxiv.org/abs/2307.15600) · [Landfall](https://adampunk.com/documents/landfall.pdf)

## 1. Establish the checkout and repair the statements

Work in the local monorepo containing SlideRule, Benford, and wedoincircles. If the import is underway, finish bringing the three source directories together and record which upstream commit each came from. Use one CLI-driven Lake project under `formal/`. Keep independent modules `Arithmetic/SlideRule.lean`, `Arithmetic/Benford.lean`, and `Arithmetic/WeDoInCircles.lean`. Let `Arithmetic/Crossings.lean` import them for the shared experiment. The default Lake target should build the modules through `Arithmetic.lean`.

The previously selected mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` specifies `leanprover/lean4:v4.33.1`. Use that pair for a new package or retain a compatible pair already established in the combined checkout. On macOS, `brew install elan-init` supplies Elan if needed. Pin mathlib in the Lake file and Lean in `lean-toolchain`. From `formal/`, run `lake update` when first generating the manifest, then `lake exe cache get` and `lake build`. Commit the manifest. A fresh checkout should reproduce the build using that manifest. Use Sage to discover candidate witnesses and Lean to reconstruct them from the defined transitions. [Pinned toolchain](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/lean-toolchain) · [Lake](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)

- **Benford.** Carry the corrected Schatte memos forward. In the 1986 result used here, the Riesz weights $1/j$ apply to the marginal mantissa laws of partial sums of length $j$, under the theorem’s hypotheses. The 1988 result concerns averages along a realized path under an almost-sure growth hypothesis. Preserve the distinction between sum length, Hölder averaging order, and mantissa coordinate at each use. [1986 memo](https://github.com/Protonk/benford/blob/main/memos/uplifts/schatte/SCHATTE-1986-UPLIFT.md) · [1988 memo](https://github.com/Protonk/benford/blob/main/memos/uplifts/schatte/SCHATTE-1988-UPLIFT.md)
- **SlideRule and wedoincircles.** Repair the inference from changing weights on sum lengths to changing the mantissa coordinate. In Fourier’s Star, retain the hypothesis that a given machine is confined to a specified averaging depth. In the irrational-rotation memo, distinguish Schatte’s logarithmically winding phase from a constant-step irrational rotation. A nonzero Fourier mode of the latter already has ordinary Cesàro mean zero, by the finite geometric-sum formula. [Fourier’s Star](https://github.com/Protonk/SlideRule/blob/main/reckoning/FOURIERS-STAR.md) · [Irrational-rotation memo](https://github.com/Protonk/wedoincircles/blob/main/measure/IRRATIONAL-ROTATION-NONCLOSURE.md)
- **Landfall.** Scope claims to the specified input grid, machine operations, and observer. The transcendence statement applies to interior dyadic machine mantissas. At the first logarithmic split $F(\sqrt2-1)=3/2-\sqrt2$ is algebraic and positive. Name the particular space of hyperbolic binary tilings and the $\mathrm{PSL}_2(\mathbb R)$ action wherever Bowen’s obstruction is used. Preserve the published text as a source and make corrections in the maintained project material.

## 2. Build three independent experiments

| Project | Statement to check | What the integrated experiment can reuse |
| --- | --- | --- |
| SlideRule | Read the six address bits with $r\gets(2r+b)\bmod3$, initially $0$. Each transition adds a freely chosen charge indexed by layer, state, and bit. Future transitions depend on the state and next bit. Prove that two prefixes reaching the same state can exchange suffixes while preserving the sum of the two path scores. | Exact path-incidence counts computed from addresses, an additive score, and a way to tell when a change of order breaks a witness. |
| Benford | Preserve the normalized regular-gap calibration $\int_0^1(c+u-\tfrac12)^2\,du=c^2+1/12$. At $c=0$ the midpoint sample is zero. Also prove $F(b)-F(a)=\mu([a,b])-(b-a)$, where $\mu([a,b])=\log_2((1+b)/(1+a))$ on $0\le a\le b\le1$. | An observer with an explicit sampling law and an exact way to turn a residual increment into a difference of masses. |
| wedoincircles | Compare multiplication in $A=\mathbb Q[X]/(X^4+1)$ with $A_r=\mathbb Q[X]/((X^2+rX+1)(X^2-rX+1))$. Count bilinear products, with rational linear maps free. Give a seven-product exact construction and lower bound for $A$, and a six-product construction for rational $r\ne0$. In the common monomial basis the latter maps tend to multiplication in $A$ as $r\to\sqrt2$ through rationals. | Exact multiplication, approximation in the real coefficient topology, and the concrete element $v=X^2$ in each quotient. At $r=17/12$, $v^2=-1+v/144$. |

For the exact seven, interpolate a degree-six product at seven rational points. For the lower bound, $A$ is a four-dimensional field. If six bilinear terms sufficed, choose a nonzero input annihilating the first three left linear forms. Multiplication by that input has rank four, while the three surviving terms have rank at most three. For $A_r$, split the two coprime quadratics and use three products in each. These small arguments keep the formal Laurent-series and larger spectral comparisons available as follow-ups.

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

## What counts as a completed first pass

A clean checkout builds the three independent modules and the shared four-address and two-reader witnesses. Lean checks both inequalities at the first optimum, the rational boundary case, the changed-order counterexample, and the surviving lower bound. Inspect the exported statements and their `#print axioms` output for accidental assumptions or placeholder proofs. Keep the general duality, uniform moving-cut estimates, and tiling transport individually identifiable as checked results or explicitly quantified open questions. The first pass succeeds when a reader can change one resource or observer and tell exactly which conclusion has to be reconsidered.

