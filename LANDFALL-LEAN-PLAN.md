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

## Recommended first Lean result

**For the four-probe reader below, forgetting the prefix bit makes the exponential grid the unique partition minimizing worst correction error. Keeping that bit gives zero error on every partition.** Both statements allow independent real charges in each cell. The midpoint example and the six-bit example can use the same first proof in Lean.

### What one merge costs

Fix $\alpha,\beta>0$ with $\alpha+\beta\le1$, the same in every cell. The designer chooses an ordered partition of $[1,2]$ into $N\ge1$ nondegenerate cells with real boundaries. On cell $[a,b]$ an examiner can test any labelled history $(u,v)\in\{0,1\}^2$ at

$$
x_{uv}=a+(\alpha u+\beta v)(b-a),\qquad T_{uv}=F(x_{uv}-1).
$$

Alice reads $u$, emits a charge, and enters a common state for both prefixes in the cell. She then reads $v$ and emits a second charge. The cell index is supplied at both steps, the charges can be chosen offline, and her accumulated output is write-only. The examiner scores absolute error against $T$ on any of the four histories in any cell. Day's Algorithm 2 gives a precedent for choosing a coarse stage by what refinement can achieve. His downstream objective is relative error of a polynomial correction on the range of $z=x^a y^b$. The absolute error and the four probes here are choices for this experiment. [Day, Algorithm 2, Eq. (10) and §4.4](https://arxiv.org/html/2307.15600v1#S4.SS4)

Let $D=T_{10}+T_{01}-T_{00}-T_{11}$. Every attainable score has the form $A_u+B_v$ and has alternating sum zero. Thus some error has magnitude at least $D/4$. Raise the two diagonal targets by $D/4$ and lower the other two by $D/4$. The resulting table $H$ has alternating sum zero, so $H_{uv}=H_{u0}+H_{0v}-H_{00}$ gives legal charges attaining the bound. The affine part of $F$ cancels. With $h=(b-a)/a$ the remaining logarithms give

$$
D=\log_2\frac{x_{10}x_{01}}{x_{00}x_{11}}
  =\log_2\!\left(1+\frac{\alpha\beta h^2}{1+(\alpha+\beta)h}\right)>0.
$$

In binade coordinates $D$ is the excess of $dx/(x\ln2)$ mass on $[x_{00},x_{01}]$ over the mass on $[x_{10},x_{11}]$. These intervals have equal length. This supplies the Benford observable in §3 directly.

- With $\alpha=\beta=1/2$ the two middle histories visit the same midpoint and $D=\log_2 C(a,b)$. The machine's optimal error is half the midpoint chord error in the opening example.
- With $[a,b]=[1,2]$, $\alpha=48/64$ and $\beta=15/64$, the four mantissas have numerators $0,15,48,63$. In the mod-three reader, `00` and `11` both reach zero. The first bit distinguishes the rows before the merge and the third distinguishes the columns afterwards, so the attaining charges are realizable. Its optimum on those words is $\tfrac14\log_2(553/508)$. An observer given only the fair prefix and suffix marginals sees the same data for the two laws supported on opposite diagonals. Their target means differ by $D/2$. Every compatible coupling is a mixture of these two, so reporting the midpoint of their means has sharp worst error $D/4$.
- Carry the prefix bit through the suffix decision and Alice can emit $T_{uv}$ on the second decision. The loss is zero on every cell. Even with the merge, Alice can fit any three entries exactly by solving for a row and a column charge. The fourth then misses by $D$. Under independent fair bits the best probability of an exact hit in one trial is therefore $3/4$ on **every** partition. This answers the finite version of the luck question.

### Which clock this selects

The optimal cell loss $D/4$ increases strictly with $b/a$. Comparing $h^2/(1+sh)$ at $0\le h<k$, with $s=\alpha+\beta$, leaves the positive difference $(k-h)(k+h+skh)$ after cross-multiplication. Independent charges let every cell attain its optimum simultaneously. The largest ratio therefore determines the worst loss. The ratios multiply to two, so the unique optimum has $x_k=2^{k/N}$. Further restrictions on the charges preserve the lower bound for the same merge and probes. Grid selection also needs attainment under those restrictions, as the width-five sweep illustrates.

To compare equality cases, mark $e^{2\pi i\log_2 x_k}$ at time $k/N$ and join successive marks by chords. The polygon is rooted at $1$ and traversed counterclockwise. Its successive arcs subtend angles $2\pi\log_2(x_{k+1}/x_k)$. For $N\ge3$ the optimum is exactly the regular inscribed polygon, the equality case of polygonal Dido, $L_N^2=4N\tan(\pi/N)A_N$. At four cells the marks form a square. Forget the marks and follow the whole unit circle. The clocks $x(t)=2^t$ and $x(t)=1+t$ both give $L=2\pi$, $A=\pi$ and zero Dido deficit, although at half time one gives $\sqrt2$ and the other $3/2$. The equality of the **marked** cases is a deduction here using the upstream polygonal equality theorem. [Dido’s prerogative](../wedoincircles/iso/DIDOS-PREROGATIVE.md)

**Limit criterion.** Write $R_N=\max_k(x_{k+1}/x_k)$ and compare $R_N^N$ to its sharp lower bound $2$. If each old cell is split in two and its endpoints persist, $R_{2N}^2\ge R_N$ because the two child ratios multiply to the parent ratio. Thus $R_{2^n}^{2^n}\to2$ forces equality at every depth. The dyadic marks then determine $x(t)=2^t$ for a continuous clock. A first split at $3/2$ already gives $R_2^2=9/4$, a gap all subsequent refinements retain.

The examiner can state the same criterion in units of correction error. Let $E_N$ be the best worst error for the given partition and $E_N^\star$ the best over all partitions. The formula for $D/4$ is asymptotic to $\alpha\beta h^2/(4\ln 2)$ as $h\downarrow0$. The largest cell has $h=R_N-1$, and the optimal one has $h=2^{1/N}-1\sim(\ln2)/N$. Hence $E_N/E_N^\star\to1$ is equivalent to $R_N^N\to2$. Merely requiring $E_N\to0$ also accepts the uniform additive grid, where $h\le1/N$.

### Build order and the first implication owed

1. **Lean-checked finite result.** `canFit_iff` proves both the lower bound and attainment over real row and column charges. `sixBit_optimum` instantiates it from the six transitions per word, and `Reader.tagged_sixBits_exact` realizes arbitrary targets by retaining the first bit. `three_hit_control` checks the three exact hits and the obstruction to a fourth when the discrepancy is nonzero. For the actual log residual, `Probes.canFit_cell_iff` and `Probes.loss_strictMono` give the cell cost and its strict increase. `Partition.minimax` and `Partition.admits_optimum_iff` prove attainment and uniqueness over all positive cell counts, with $\sqrt2$ recovered in `Partition.two_cell_split`. The polygonal Dido comparison and the limiting relative-error criterion above are paper arguments. [Build instructions](README.md#reproduce-the-lean-passes) · [Theorem audit](formal/Audit.lean)
2. Test the **first split** against Eve's actual response. With integer arithmetic a dyadic guess $s=d/2^n$ can be placed relative to $\sqrt2$ by comparing $d^2$ with $2^{2n+1}$. Bisection with that feedback converges although every dyadic guess misses. It uses revisable bounds and growing integer registers. On the native six-bit grid, $90^2<2\cdot64^2<91^2$. Lean checks that the distinct cuts $181/128$ and $\sqrt2$ give identical routing on every one of the 64 inputs. To transfer the theorem, extract nested marks from a legal successful history and derive the sharp all-cells loss, or the relative limit above, from what Eve can observe. Cell labels, freely chosen real charges and worst-case testing are resources supplied in the finite theorem. [Routing witness](formal/Arithmetic/Crossings.lean)
3. For a memory bound that already applies to native bits, take two distinct prefix offsets and vary one unread bit. The same strict four-entry inequality rules out their merge in an exact additive reader. This gives the $2^k$ state bound after $k<n$ bits in any fixed order (§5). For approximate or signalled answers, §§4–5 give the rational threshold and change-of-order tests. If a logarithmic address is supplied, §6 instead gives the rooted error and cylinder masses.

The conductor-eight and strip calculations remain independent comparisons. Applying Bowen requires a root-independent invariant probability on the stated tiling space. Applying the arithmetic program requires a construction taking $P(e,\ln2)=0$ to two equal **legal machine states** with separated required continuations. The modulo-three collision supplies a model of that last step once an identification is known. [Open decisions](OPEN-QUESTIONS.md)

## When Eve returns one bit

For $x=a/2^m$ in the binade, Eve's physical response is the upper-branch bit $[a^2\ge 2^{2m+1}]$. On the four words $u,u,v,v,v,v$ it equals $u$. Eve can certify it after two bits. Every completion of `00` lies in $[1,5/4)$ and every completion of `11` in $[7/4,2)$. The proof covers every finite suffix length and the entire half-open real cylinder. Delivering the certified bit to Alice is an explicit resource.

| Delivery and legal charge | Sharp consequence on the four words |
| --- | --- |
| On the third transition, charge indexed by residue, carry and current bit | The charge can emit $T(u,v)$. Zero error for every real target table. |
| After transition six, final charge indexed by terminal residue and carry | The six transitions give terminal residue zero for all four words. Adding $h(0,u)$ changes only the row charge. Every tolerance is feasible exactly when it was feasible before delivery, giving $\tfrac14\log_2(553/508)$ on the residual. |
| After transition six, with the last input bit explicitly replayed | The final charge sees $(u,v)$ and fits every real table. |

At $3/2$ the threshold response equals the carry throughout the two tested prefix cylinders. Even trying every suffix there permits the wrong mark. The native probe $91/64$ carries on squaring and falls below $3/2$. The better impostor $181/128$ agrees on all 64 six-bit inputs. Querying it at seven bits gives $181^2=32761<32768$, so the carry is zero while equality at the rival cut sends the input up. [Lean delivery and probe tests](formal/Arithmetic/Carry.lean)

For a depth-$m$ prefix with mantissa index $j$, set $L=2^m+j$, $U=L+1$ and $K=2^{2m+1}$. Signal upper if $L^2\ge K$, lower if $U^2<K$, and otherwise remain undecided. Both endpoints are dyadic, so neither can equal $\sqrt2$ after normalization. This rule signals a side exactly when all completions agree. Lean checks this equivalence for real completions and separately for finite native probes. Precisely one prefix stays undecided, the cylinder containing $\sqrt2-1$ in mantissa coordinates. Its midpoint is a wrong cut at depth $m+1$ that reproduces every depth-$m$ answer. In the other quantifier order, the native probes are dense, so a single fixed **real** cut agreeing at every precision equals $\sqrt2$. For a two-cell partition, agreement on **all** native inputs is equivalent to attaining the marked optimum of the first pass. [Lean stopping and partition theorems](formal/Arithmetic/Stopping.lean)

With rational charges and the same timely bit, the feasible tolerances are exactly $\tau>0$. Four rational table entries can approximate the four real targets to any positive tolerance. At address 48 the target is $\log_2(7/4)-3/4$. A rational logarithm $p/q$ would give $7^q=2^p4^q$ with $p,q>0$, equating an odd integer with an even one. Thus zero is the infimum and exact output fails. [Lean rational-charge proof](formal/Arithmetic/RationalCharges.lean)

The results in this section are Lean-checked. The third pass below realizes the required response on the tested prefixes using Alice's own arithmetic.

## The quotient digit at the merge

Alice reads one native bit $b_i$ and forms $z_i=2r_{i-1}+b_i$. Integer division gives a quotient bit $q_i$ and the same residue $r_i$ as the original mod-three transition. In the first timing model the charge reads $i,r_{i-1},b_i,q_i$. Substituting $q_i=\lfloor z_i/3\rfloor$ gives one ordinary weighting that works for every start state and every input word. Conversely, any ordinary weighting can ignore $q_i$. The sharp four-word error is therefore still $\tfrac14\log_2(553/508)$.

In the second model Alice initializes one bit to zero. She reads the old register for the charge, then stores the new quotient. After `00` or `11`, $r_2=0$ and $q_2=u$. On transition three Alice still has $q_2$ and sees $v$, while the division she performs on that transition gives $q_3=0$. A single charge $T(q_2,v)$ there fits any **real** target table exactly. The total stays write-only. The bit comes from Alice's second division and the register carries it across the merge. The table entries are still offline real constants, as priced in pass two. [Lean timing proofs](formal/Arithmetic/Division.lean)

| Native prefix | $q_2$ | $r_2$ | Squaring certificate for all completions |
| --- | ---: | ---: | --- |
| `00` | 0 | 0 | Lower |
| `01` | 0 | 1 | Undecided |
| `10` | 0 | 2 | Upper |
| `11` | 1 | 0 | Upper |

The raw bit routes the binade at $7/4$. It equals the physical squaring response on every continuation of the two tested prefixes. Its disagreement set on the binade is exactly $[\sqrt2,7/4)$, including every completion of `10`. At the native input $3/2$, Alice's quotient is zero and the squaring response is upper. Thus exact fitting here supports the four-word information result. Identifying the optimal geometric split still requires the all-native routing hypothesis from pass two.

For the observer who needs both the residue and the three-way certificate, the four rows have distinct observation pairs. Every encoding that supports this observer is injective on the four prefixes. The four reachable $(r_2,q_2)$ pairs suffice. At residue zero the decoder reads the saved bit to distinguish lower from upper. Residues one and two decode to undecided and upper respectively.

At arbitrary depth, let $Q_i$ encode the quotient digits seen through step $i$. Appending $q_{i+1}$ gives $Q_{i+1}=2Q_i+q_{i+1}$. Substituting the step identity into $j_{i+1}=2j_i+b_{i+1}$ proves $j_m=3Q_m+r_m$ for every finite word. For example, `101011` has address 43, quotient word `001110` and final residue 1. The full quotient transcript retains its length and, together with the final residue, distinguishes even words with leading zeros. This is a proof-side reconstruction. The delayed reader retains one quotient digit at a time. All results in this section are Lean-checked. [Division and reassembly proofs](formal/Arithmetic/Division.lean) · [Next cut](#what-the-last-native-bit-costs)

## What the last native bit costs

On the four words `00uu0v`, Eve has already certified lower after `00` for every continuation. Alice reads the native bits in order, charges against her incoming residue and one saved quotient digit, and writes to a total she cannot read. The cut is just before $v$. Lean derives these addresses and states from the same division step as the third pass.

| Prefix at the cut | Address for $v=0$ | Address for $v=1$ | $q_4$ | $(r_5,q_5)$ after overwrite |
| --- | ---: | ---: | ---: | --- |
| `00000` | 0 | 1 | 0 | $(0,0)$ |
| `00110` | 12 | 13 | 1 | $(0,0)$ |

Tick four produces $q_4=u$. Tick five reads zero in both histories and overwrites the register. The final charge sees the same state in both rows, so every score has the form $A_u+B_v$. Conversely, charges on ticks three and six realize any such table. The two possible final advances have equal native width $1/64$. Their logarithmic lengths are $\log_2(65/64)$ and $\log_2(77/76)$. Subtracting the affine advance from each leaves the same difference. By the four-entry theorem, the **minimum worst-case error**, attained by real charges, is

$$
\frac{1}{4}\log_2\frac{65\cdot76}{64\cdot77}
=\frac{1}{4}\log_2\frac{1235}{1232}.
$$

If tick five updates the residue and holds the register, tick six can charge $T(q_4,v)$ and fit any real table on the four words. This uses the same one-bit register for one more tick. Both native intervals lie below $\sqrt2$. [Word addresses, register traces, and sharp fitting theorems](formal/Arithmetic/LastBit.lean)

At depth $m$ put $x_j=1+j/2^m$ and $h=2^{-(m+1)}$. Switching the last bit from zero to one changes the required residual by $I_j=\log_2(1+h/x_j)-h$. The increment strictly decreases with $j$. In any deterministic additive reader the prefix total cancels when subtracting the two final scores. Two prefixes reaching the same state have the same score increment. If Alice prices both endings of both prefixes within $\tau$, the four errors give $|I_j-I_k|\le4\tau$. This test uses only those four continuations. Exact pricing on **every** word of length $m+1$ therefore forces all $2^m$ prefixes to reach distinct states. Given the residue, the state must also determine the quotient integer $Q_m$ in $j=3Q_m+r_m$, however Alice chooses to encode it. [Increment, merge bound, and quotient recovery](formal/Arithmetic/LastBit.lean)

Across all 32 five-bit prefixes, each of the three residues occurs with a lower certificate and with an upper certificate. Only prefix index 13 (`01101`) is undecided, with residue one. Those seven pairs suffice to report the residue and Eve’s certificate, and every encoding that reports both needs seven distinguishable cases. Pricing the next bit of residual exactly requires 32 distinguishable prefixes at that same cut. These counts and the four-word comparison are Lean-checked. [Five-bit observations and state bounds](formal/Arithmetic/LastBit.lean)

## The price of getting the origin right

With holds on ticks three and five, **every uniform minimizer reports a positive correction at address zero**, where the affine coordinate already gives $\log_2(1)=0$. This is the unique exact affine address on the six-bit grid. At every $j>0$, the integer comparison $(64+j)^{64}>64^{64}2^j$ makes the residual strictly positive. Put $D=\log_2(781/760)$. The best uniform error is $D/4$. Requiring the correct answer at zero raises it to $D/3$.

The examiner now scores **one weighting on all 64 native addresses**. At tick $i$ Alice charges against the layer, incoming residue, saved quotient digit, and native bit. She then updates the residue and either holds the digit or overwrites it with the new quotient. Her total is write-only. Each row allows offline real charges and gives an attained minimum.

| Register holds | Addresses required exact | Minimum worst-case error |
| --- | --- | --- |
| None, or tick 5 only | None | $\tfrac14\log_2(71/68)$ |
| Tick 3 only, or ticks 3 and 5 | None | $D/4$ |
| Ticks 3 and 5 | $0$ | $D/3$ |
| Ticks 3 and 5 | $0,1,12,13$ | $\tfrac13\log_2(5005/4864)$ |

After tick three, `000` and `011` both have readable state $(0,0)$. Appending `000` or `111` forces $S_7+S_{24}=S_0+S_{31}$ for every weighting. The true residuals have discrepancy $\log_2[(71\cdot88)/(64\cdot95)]=D$. With signed error $e_j=S_j-F_6(j)$, this gives $e_0+e_{31}-e_7-e_{24}=D$. At the uniform optimum, $e_0=e_{31}=+D/4$ and $e_7=e_{24}=-D/4$. With $e_0=0$ the other three errors have the same respective signs and magnitude $D/3$ at the constrained optimum. Lean checks $D/4<1/100<D/3$. The four marked addresses admit any real table, but a weighting within $1/100$ on all words must give up exactness even at zero.

The four-mark lower bound already follows from requiring exactness at **0 and 1**. The paths give $S_1+S_6+S_{24}=2S_0+S_{31}$, whose residual discrepancy is $\log_2[(65\cdot70\cdot88)/(64^2\cdot95)]$. With those two addresses fixed, three error terms remain. A weighting attaining this bound also gets 12 and 13 exactly right. [Register prices and forced signs](formal/Arithmetic/SixBit.lean)

The seven-label observers use the same final pair of residue and squaring certificate. Keeping the full prefix through four bits, then reducing to the pair after tick five, gives sharp error $\tfrac14\log_2(715/712)$. Keeping the pair at every cut gives $\tfrac14\log_2(515/508)$. The layer is readable in both machines. A decided side persists, and from an undecided side the layer identifies the unique cylinder whose children need testing. Lean checks both state traces against Eve’s signal. Earlier charges can still depend on distinctions available when they were emitted.

For each lower bound the kernel checks equality of the two multisets of charged transitions. Each upper certificate supplies one table of positive rational factors $g$ indexed by layer, readable state and bit. For a claimed price $\log_2(C)/n$, tick $i$ emits $\log_2(g)/n-b_i/2^i$, with ticks numbered from one. The six charges sum to $\log_2(P_j)/n-j/64$, where $P_j$ is the path product. At every $x_j=1+j/64$ the checker verifies $x_j^n\le C P_j$ and $P_j\le C x_j^n$ by rational arithmetic, with $P_j=x_j^n$ at each required exact address. An independent offline linear solve identified tight paths. Rounding the free factors to rationals and solving the tight path products exactly produced the committed tables. Lean checks the resulting prices. [Certificate tables](formal/Arithmetic/SixBitFactors.lean) · [Soundness and full-grid checks](formal/Arithmetic/SixBit.lean)

## Two readings on one voyage

Dido ties the rope at Alice’s quoted mark after a prefix $p$. Eve supplies a 1. Dido records the second mark after that transition. At the known native position $x$, the affine part $x-1$ is known too, so scoring a logarithmic quote is equivalent to scoring its accumulated correction $S(p)$ against $F(p)=\log_2 x-(x-1)$. The logbook holds $S(p)$ and $S(p1)$. Alice reads the layer, her incoming state and the 1. Only Dido can read back the first quote. Its being binding is an experimental condition. What event in the intended chase makes it binding is still open. [Voyage runner and observations](formal/Arithmetic/Voyage.lean) · [Question for the owner](OPEN-QUESTIONS.md#the-next-decision-about-alice-and-eve)

Suppose prefixes at addresses $j,k$ merge after $m$ ticks. Their next charges must agree, say at $c$. Appending a zero would preserve the numerical mark, so the actual target advance $F(p1)-F(p)$ is the increment $I_j$ from the last-bit experiment. If the earlier and later errors are at most $\alpha$ and $\beta$, then $|I_j-c|\le\alpha+\beta$ on the first voyage and $|I_k-c|\le\alpha+\beta$ on the second. Thus $|I_j-I_k|\le2(\alpha+\beta)$. Since $I_j$ strictly decreases with $j$, exactness on all such voyages forces $2^m$ distinguishable states. Each logbook contains only its actual 1 continuation. The state bound compares separate voyages under one weighting. [Chronological merge and state count](formal/Arithmetic/Voyage.lean)

| Five-bit prefix | Native mark at the first quote | Native mark after the 1 |
| --- | ---: | ---: |
| `00000` | $1$ | $65/64$ |
| `00110` | $19/16$ | $77/64$ |

With tick five overwriting the register, tick six reads $(r,q)=(0,0)$ on both voyages. If Dido scores only the final marks, Alice can prepay the two entire targets on tick three, when she reads $u$. Binding the earlier quotes changes the price. Write $\delta=I_0-I_6=\log_2(1235/1232)$ and $c=(I_0+I_6)/2$. All charges below are real and the other ticks emit zero.

| What Dido scores | Tick three, reading $u$ | Tick six, reading 1 | Sharp tolerance |
| --- | --- | --- | ---: |
| Both readings, common tolerance | Earlier residual plus $\delta/4$ for `00000`, minus $\delta/4$ for `00110` | $c$ | $\delta/4$ |
| Earlier readings exact | Earlier residual | $c$ | $\delta/2$ on the later readings |
| Both readings, tick five holds $q_4$ | Earlier residual | $I_0$ or $I_6$ selected by the saved $q_4=u$ | $0$ |

For the first row the shared final charge falls short on the voyage starting at $1$ and overshoots on the one starting at $19/16$. The opposite shifts in the earlier quotes share each error between that voyage’s two readings. Holding $q_4$ lets one weighting fit any four specified real readings by charging the desired difference on tick six. [Attaining weights and sharp bounds](formal/Arithmetic/Voyage.lean)

### A budget for the origin

On the full 64-address grid with holds on ticks three and five, give the terminal zero an absolute error budget $b\ge0$. The **attained** uniform minimum is $\max(D/4,(D-b)/3)$ for $D=\log_2(781/760)$. The four-address balance implies $S_0\ge D-3\tau$ at any uniform tolerance $\tau$. For $0\le b\le D/4$, take the convex combination of the two certified transition tables with fraction $4b/D$ of the unrestricted one. The terminal origin score is exactly $b$. Each path score is the same convex combination of its endpoint scores. Above $D/4$ the unrestricted table already fits the budget. At $\tau=1/100$ the least correction Alice can report at zero is $D-3/100\approx0.00932313$, strictly positive and attainable. [Budget optimum and least signed correction](formal/Arithmetic/OriginBudget.lean)

If the terminal zero is exact, Dido can also require every earlier quote on **that all-zero voyage** to be exact at the same uniform price $D/3$. At layer $i$, subtract the charge on the all-zero transition from every charge in that layer. The six subtractions sum to zero along every full path. Each charge on the all-zero path becomes zero individually. The guarantee covers the empty prefix and $0^n$ for $1\le n\le6$. Intermediate quotes on other voyages can move. [Normalization and sharp tolerance](formal/Arithmetic/OriginBudget.lean)

## Finite names and a fixed wrong figure

The walk starts with $[1,2]$. After a word of length $m$ and address $j$, its bracket is $[1+j/2^m,1+(j+1)/2^m]$. The name at the current mark is the left endpoint’s completed sign name. From $[a,b]$, a 0 keeps that mark and a 1 names the arithmetic midpoint. Lean evaluates the finite signs, proves that the midpoint is the simplest name strictly between $a$ and $b$, and exhibits both proper initial segments. If $a$ has name $A$ and $b$ has name $B$, the midpoint’s name extends both $A+$ and $B-$. For example the initial names are `+`, `++`, and `++-` at $1,2,3/2$. Thus the siblings `0` and `1` name an ancestor and a descendant. At `0` the walk can continue from the mark whose finite sign name is already complete. [Finite genealogy](formal/Arithmetic/SignName.lean) · [SlideRule’s walker, Surreal §§1 and 5](../SlideRule/landfall/LANDFALL.md)

To name $r=\sqrt2$, compare each native midpoint’s integer square with the binade boundary. Turn right if the square is below the boundary and left if it is above. The resulting $\omega$ signs begin `++-` and continue with those turns. Append a plus at position $\omega$. The longer name is strictly larger, and every comparison with a finite sign name has exactly the same order outcome. Conversely, the native tie-to-upper bits alone force every one of the first $\omega$ signs. At an upper bracket endpoint the proof uses a native probe strictly between $r$ and that endpoint, which rules out a candidate tying the endpoint. Hence the length-$\omega$ name is the simplest name giving all the answers. The earlier uniqueness theorem quantifies over a **real** cut. [Square-generated path, fixed witness, and simplicity](formal/Arithmetic/SurrealCut.lean) · [Real-cut uniqueness](formal/Arithmetic/Stopping.lean) · [Sign order and simplicity, Bagayoko and van der Hoeven §2.1](https://www.texmacs.org/joris/sss/sss.html)

There is a separate Lean theorem for any ordered field extending $\mathbb R$. If $0<\eta<t$ for every positive embedded real $t$, then $r+\eta$ gives the same native routing bits as $r$. Every native dyadic differs from $r$ by a nonzero real amount. An examiner permitted to square the candidate and test equality sees $(r+\eta)^2>2=r^2$. Dido’s native routing observations alone admit both candidates. For the surreal field, taking $\eta=1/\omega$ is a **paper consequence**. The ordinal $\omega$ exceeds every positive real, so its reciprocal satisfies the field theorem’s hypothesis. The pinned Lean development implements sign order and proves the general field implication. [Ordered-field theorem](formal/Arithmetic/SurrealCut.lean) · [The surreal field and its embedded reals and ordinals](https://www.texmacs.org/joris/sss/sss.html)

## When Dido hands over the measured segment

Dido fixes the first end at Alice’s corrected log quote $a-1+S(p)$, where $a=1+j/2^m$. Eve supplies 1. Dido fixes the other end at $a+h-1+S(p1)$, with $h=2^{-(m+1)}$. A receiver takes the oriented length $\widehat\ell=h+S(p1)-S(p)$ and a pulse clock. Dido keeps both readings. Alice reads the layer, her incoming state, and the native bit, and her accumulated correction is write-only. On this voyage the delivered length is exactly $h+w(m,\mathrm{state}(p),1)$. Prefixes that merge at the same depth therefore hand over the same length, however different their earlier quotes. Once the receiver has used the segment, revising the first quote changes the length Dido would have had to supply. At a finite horizon some revisions still give the same carry word. [Quote, segment, and merge theorems](formal/Arithmetic/Pulse.lean)

The native reference starts at $r=(a+h)/a$. Each pulse squares its current significand, emits 1 if the square is at least 2, and divides the square by two on that branch. The receiver can double the phase $z=\{\widehat\ell\}$ on the log-circle, emitting 1 and subtracting one whenever the double reaches 1. This phase runner gives exactly the carry word of a squarer initialized at $2^z$. Its operations are doubling, threshold comparison, and subtraction. Lean proves the two transitions correspond under $\log_2$, including equality, and the first $k$ pulses form a word of length $k$ with binary address $\lfloor 2^kz\rfloor$. This makes the word’s phase interval closed on the left and open on the right. Leading zeros count as pulses. [Squaring, doubling, and word encoding](formal/Arithmetic/Pulse.lean)

| Five-bit prefix | Native marks | Native ratio | First eight carries | Length with $q_4$ held | First missed pulse |
| --- | --- | ---: | --- | ---: | ---: |
| `00000` | $1\to65/64$ | $65/64$ | `00000101` | $11/512$ | 11 |
| `00110` | $19/16\to77/64$ | $77/76$ | `00000100` | $9/512$ | 10 |

With tick five overwriting the register, zero correction delivers $1/64$ on both voyages and gets the common first seven bits `0000010` right. For every overwrite weighting, at least one of the two voyages fails by pulse eight. Either voyage can be made the successful one by fixing its tick-six charge in advance. With $q_4$ held, one weighting charges $3/512$ on the final 1 after `00000` and $1/512$ after `00110`. Adding the affine $1/64$ gives the table’s two lengths. Both are wrong and both give the eight requested answers. The kernel checks the longer native traces by the integer inequalities

$$
2^{45}64^{2048}\le65^{2048}<2^{46}64^{2048},\qquad
2^{19}76^{1024}\le77^{1024}<2^{20}76^{1024}.
$$

At pulse 11 the first native word ends in 1 with address 45, while the dyadic word has address 44. At pulse 10 the second native word ends in 1 with address 19, while the dyadic word has address 18. Each shorter prefix agrees on its own voyage. [Integer certificates, attaining weights, and first disagreements](formal/Arithmetic/PulseVoyages.lean)

### How many pulses distinguish the prefixes

Write $M=2^m$, $n=M+j$, $r_n=(2n+1)/(2n)$, and $B_{m,k}(j)=\lfloor2^k\log_2 r_n\rfloor$. A single weighting gives every correct $k$-pulse word at depth $m$ exactly when $B_{m,k}$ is constant on the prefixes reaching each readable state. Necessity follows from identical handed-over lengths. For sufficiency, let $d$ be that state’s common code and choose the dyadic midpoint $(2d+1)/2^{k+1}$. On the actual 1 at layer $m$, charge the midpoint minus $h$. This uses the existing permission to choose layer-dependent weights in advance. The runtime charge looks up the incoming state and the bit. [Weighting criterion and construction](formal/Arithmetic/PulseHorizon.lean)

Let $K(m)$ be the first horizon whose native words distinguish all $2^m$ prefixes. Lean proves $K(0)=0$ and $2m\le K(m)\le 2m+3$ for $m\ge1$. For the lower bound, $\ln(1+x)<x$ for $x>0$ and $\ln2>1/2$ give $\log_2 r_n<1/M$. At horizon $2m-1$ the codes are therefore among $0,\ldots,M/2-1$. For the upper bound, adjacent ratios satisfy $r_n/r_{n+1}=1+1/[n(2n+3)]$. For adjacent valid addresses $n(2n+3)<8M^2$. Bernoulli’s inequality gives $(r_n/r_{n+1})^{8M^2}>2$, so scaling the adjacent log lengths by $2^{2m+3}$ separates them by more than one. At any horizon $k\ge K(m)$, one weighting correct on every voyage requires at least $2^m$ readable states. Dido asks only for carry bits. The state count compares voyages, each with the single taken continuation. [Bounds on the first distinguishing horizon and state count](formal/Arithmetic/PulseHorizon.lean)

### Absolute position and an infinitesimal

On the full six-bit grid with holds on ticks three and five, hand over the **absolute quote at the origin** once. Every weighting within $1/100$ gives a quote $c$ with $1/128<c<1/64$. The previous balance gives $c\ge\log_2(781/760)-3/100$. The new lower-end comparison is $781^{3200}>2^{121}760^{3200}$, and the tolerance at zero already gives $c\le1/100$. Every admissible weighting therefore gives `0000001` on this **one fixed voyage**. Native squaring at 1 gives `0000000`. For a detached segment a common translation of both endpoints cancels exactly. Reading the absolute mark exposes an error that such a translation of the rope cannot expose. [Origin bound and words](formal/Arithmetic/PulseControls.lean) · [Translation of the endpoints](formal/Arithmetic/Pulse.lean)

Fix one positive infinitesimal $\eta$ in an ordered field extending $\mathbb R$. At $r=\sqrt2$ and $r+\eta$ the first carry is 1. The former normalizes to 1 and the latter to $1+e$ with $e>0$ infinitesimal. Squaring $1+e$ leaves $1+(2e+e^2)$, whose excess is again a positive infinitesimal. At **every standard finite horizon** the two words agree, with only the first bit set. The exact square test at the initial mark distinguishes $r^2=2$ from $(r+\eta)^2>2$. The specialization $\eta=1/\omega$ in the surreal field is a paper consequence of the checked ordered-field theorem. [First normalization, finite pulse words, and strict square comparison](formal/Arithmetic/PulseControls.lean) · [Ordered-field hypotheses](formal/Arithmetic/SurrealCut.lean)

## When Alice calls the handoff

At a live prefix $p$ Alice can arm a release from her layer $m$ and readable state $s$, before Eve supplies a bit. The gate states the horizon $k$ at the same time. Dido ties Alice’s current quote. A 0 updates the reader and lets the voyage continue. An actual 1 under an armed gate ends the voyage. Dido records the second quote and delivers their difference with $k$. The quote and accumulated correction never enter Alice’s gate, charge or state transition. Lean checks both recorded quotes against the original reader and proves that the first-release words are prefix-free. [Runner, logbook, and prefix-free theorem](formal/Arithmetic/Release.lean)

To certify $k$ with an installed weighting, test its **one** delivered word against the native words of every live $p$ reaching $(m,s)$ for which the source permits the continuation $p1$. This uniformity compares separate voyages. Dido needs only the two quotes on the voyage in her logbook. If the weights are still being designed, the longest common prefix of the capped native words gives the greatest attainable horizon through that cap. A single layer-dependent table can serve all the gate’s offers whenever this test holds in every armed state. Its existence proof chooses representatives offline. The gates in the examples below are executable lookups or state tests. [Installed and design criteria](formal/Arithmetic/Release.lean)

### The price of a source promise

At depth five the first five carries are zero for all 32 prefixes. Carry six is 1 at addresses 0 through 13 and 0 at 14 through 31. Lean checks the integer powers and finds witnesses on opposite sides in each of the six readable $(r,q)$ states for both register schedules. For instance, state $(0,0)$ contains 0 and 18 under overwrite, and 0 and 15 with tick five held. Every state has sharp horizon five when the full population is eligible. Zero correction delivers $1/64$ and attains it. [Integer boundary](formal/Arithmetic/Rising.lean) · [Population and gate proofs](formal/Arithmetic/ReleaseRegister.lean)

| Eligible depth-five prefixes | Register on tick five | What the installed gate can promise |
| --- | --- | --- |
| All 32 | Overwrite or hold | Five pulses in every state. At six every state contains a conflicting pair. |
| Only `00000` and `00110` | Overwrite | Seven on both with zero correction. Pulse eight separates their native words. |
| Only `00000` and `00110` | Hold | The installed $11/512$ and $9/512$ give ten and nine respectively. A different single real table can deliver both native lengths and serve every finite horizon. |

The same prefix reaches the same register whether the source promise is present or absent. The promise changes which other voyages must agree. Waiting until $m\ge k$ makes a fixed $k$-pulse request trivial because the next native segment at that depth gives $k$ zeros. That wait changes the segment on offer. A contract of $m+1$ pulses always asks for the first bit that can vary. Writing $h=2^{-(m+1)}$ and $a=1+j/2^m$, the last bit is 1 precisely when the residual increment is nonnegative,

$$
\log_2(1+h/a)\ge h \quad\Longleftrightarrow\quad a\le h/(2^h-1).
$$

At depth five that bit complements Eve’s binade carry at $a$. At depth six, $a=91/64$ gives 1 on both tests. This coincidence at five cannot identify the two observations. [Depth-dependent contracts and probe](formal/Arithmetic/Rising.lean) · [Restricted-source theorems](formal/Arithmetic/ReleaseRegister.lean)

### Two accounts of the navigator’s completed voyages

One extra three-valued memory records `00`, `11` or mixed alongside the existing residue and quotient register. On either outer opening Alice arms at every subsequent layer and releases on the first 1. One installed weighting serves every waiting time. It charges zero in `00`, giving length $h$ and the native word $0^m1$. On the releasing 1 in `11` it charges $-h/2$, giving $h/2$ and $m+1$ zeros. The depth-dependent threshold puts the two cylinders on the claimed sides at every eligible depth. The first-release words are precisely $00\,0^n1$ and $11\,0^n1$ for $n\ge0$. Streams starting mixed and outer streams with an all-zero tail never deliver. [Navigator, coverage, and sound release](formal/Arithmetic/Navigator.lean)

Let $a$ be 1 or $7/4$ and $w_N=2^{-(N+2)}$. The completed cylinder for waiting time $n$ is $[a+w_{n+1},a+w_n)$. Through $0\le n<N$, its fair weights telescope on the two sides to $1/2-2w_N$. The rooted weights are $\log_2((a+w_n)/(a+w_{n+1}))$. In each outer cylinder the remaining mass is $\log_2((a+w_N)/a)$, which tends to zero. Thus the fair-bit Kraft sum is $1/2$, while the rooted mass is $\log_2(5/4)+\log_2(8/7)=\log_2(10/7)$. Both sums count exactly the same first releases. The choice of a law changes their measured coverage. [Cylinder endpoints, finite sums, and both limits](formal/Arithmetic/ReleaseMass.lean)

### Registering the delivered length against a peg

After release the receiver may be given a public log-phase peg $t=j/2^d$ and add it to the segment before starting the clock. The peg and its precision are an additional input. Commonly translating Dido’s two endpoints still cancels in their difference. For $k\ge1$, two arbitrary real phases give identical $k$-pulse words at **every** depth-$d$ peg exactly when their ordinary words agree through $\max(k,d)$ pulses. The proof takes fractional parts, counts half-open cells, and rotates their indices modulo the grid size. If two fine cells in the same half differ, a peg can move one to zero across the wrap while leaving the other in the upper half. Equality at the halfway mark emits 1. [Registered-receiver theorem](formal/Arithmetic/Registered.lean) · [Endpoint translation](formal/Arithmetic/Pulse.lean)

The named voyages occupy depth-eight cells 5 and 4. The peg $123/256$ puts their native lengths in cells 128 and 127, producing 1 and 0 on the first pulse. Any overwrite weighting delivers one length and must fail on at least one voyage at this peg. Every depth-seven peg gives the same first pulse on the two native lengths. The two installed held substitutes pass **every** depth-eight peg on their own voyages for one pulse. The receiver can spend a registered mark in place of waiting. In this experiment the examiner supplies the mark. The calibration below obtains the same mark from an earlier release. [Peg witnesses](formal/Arithmetic/Registered.lean) · [Owner’s questions](OPEN-QUESTIONS.md#the-next-decision-about-alice-and-eve)

## Calibrating the peg and splicing the rope

Let $A$ be the held-quotient voyage from $1$ to $65/64$ and $B$ the one from $19/16$ to $77/64$. On a separate run of $A$, Dido delivers $11/512$ with ten permitted pulses. The receiver spends eight, reads `00000101`, and counts back five of the 256 phase cells from the half-turn. It retains the index $128-5=123$ across voyages. A later $A$ gives 1 and a later $B$ gives 0 on the first pulse at that peg. The same calibration rule on $B$ spends eight of its nine pulses, reads `00000100`, and retains $128-4=124$. Both later voyages then give 1. In each case the held lengths and the native references give the stated answers. The receiver gets the half-turn, the cell counter and permission to carry the mark forward. Alice’s state resets for each voyage. The named-source promise licenses the eight reads. With all 32 five-bit prefixes eligible, every held-register state has a ceiling of five. [Calibration, both controls, and source condition](formal/Arithmetic/Splice.lean) · [Full-population bound](formal/Arithmetic/ReleaseRegister.lean)

For the splice, run the outer-cylinder navigator on $C=0^{10}1$. Its actual 1 delivers $1/2048$ with eleven promised pulses. The receiver may keep this segment and add the next one, from a separate held release on $A$ or $B$. On the native side the ratios multiply, so their log phases add. Both products lie in the original binade. The last two columns give the integer addresses of the full eight-pulse words. [Both release procedures and the splice table](formal/Arithmetic/Splice.lean)

| Piece | Native ratio | Delivered length | Native address | Delivered address |
| --- | --- | ---: | ---: | ---: |
| $A$ | $65/64$ | $11/512$ | 5 | 5 |
| $B$ | $77/76$ | $9/512$ | 4 | 4 |
| $C$ | $2049/2048$ | $1/2048$ | 0 | 0 |
| $A+C$ | $(65/64)(2049/2048)$ | $45/2048$ | 5 | 5 |
| $B+C$ | $(77/76)(2049/2048)$ | $37/2048$ | **5** | **4** |

At the peg earned from $A$, adding 123 moves native $B+C$ to cell 128 and the delivered splice to 127. Their first pulses are **1 and 0**. The nine-pulse promise on $B$ and the eleven-pulse promise on $C$ both hold. The discrepancy comes from the carry into the depth-eight address when the pieces are added. The native remainders contribute one and the delivered remainders contribute zero. The registered-receiver theorem also gives a statement over every depth-eight peg. Both native products have address 5, so they give the same first pulse at every peg. The two delivered splices give different first pulses at the earned peg. [Registered splice and individual promises](formal/Arithmetic/Splice.lean) · [The carry on each side](formal/Arithmetic/SplicePrecision.lean)

### What the two words authorize at the join

Suppose the later navigator receives only the two native pulse words, with every independent real completion eligible. A word of length $m$ and address $i$ permits the half-open phase interval $[i/2^m,(i+1)/2^m)$. Add the lower endpoints and the upper endpoints of the two input intervals. Their possible sums fill that whole half-open interval, even for unequal input precisions. An output word is sound exactly when reducing these sums modulo one puts all of them in its cell. At a common depth $m$, write $f_x=\{2^m x\}$ and $f_y=\{2^m y\}$. The sum address is the two addresses plus $\mathbf 1[f_x+f_y\ge1]$, reduced modulo $2^m$. The diagonal itself carries. [Independent completions, output criterion, and diagonal](formal/Arithmetic/Join.lean)

| Pulses observed on each of $B,C$ | Native addresses | Possible sums before reduction | Possible depth-eight addresses |
| ---: | --- | --- | --- |
| 14 | 308, 11 | $[319,321)/2^{14}$ | 4 and 5 |
| 15 | 617, 23 | $[640,642)/2^{15}$ | 5 |

At fourteen, completions realizing $319/2^{14}$ and $320/2^{14}$ give different outputs from the same two words. At fifteen, $640/2^{15}=5/256$ belongs to cell 5 and the entire remaining interval stays in it. Refining observations only removes completions. Thus **fifteen is the first common precision** that certifies the native depth-eight word. Nine native bits from $B$ and eleven from $C$ also admit conflicting completions. Obtaining fifteen correct native pulses from each piece is additional evidence. The measured $37/2048$ continues to give address 4. [Finite words, attained intervals, and sharp precision](formal/Arithmetic/SplicePrecision.lean)

A navigator given the exact ratios can test the joined word directly. For $B+C$, Lean checks $2^5(76\cdot2048)^{256}\le(77\cdot2049)^{256}<2^6(76\cdot2048)^{256}$ against native squaring. This procedure uses the exact operands. The fifteen-pulse lower bound applies to a navigator receiving words with independent completions. [Native product certificate](formal/Arithmetic/Splice.lean) · [Scope of the word-only bound](formal/Arithmetic/SplicePrecision.lean)

## Turning one piece around

After reading the first $d\ge1$ bits on each wire, the navigator needs one carry to obtain the joined depth-$d$ address. It keeps a pending verdict. Each mixed pair leaves it pending, `00` sets it to zero, and `11` sets it to one. The first equal pair settles the verdict permanently. While all $t$ extra pairs are mixed, their two suffix addresses sum to $2^t-1$. Completing both at their lower endpoints gives carry zero. Completing both at their midpoints gives carry one, exactly on the included diagonal. At positive output depth these give different cells even across the wrap. Thus a words-only navigator can certify an output exactly when this rule stops, assuming all independent real completions are eligible. [Stopping rule, soundness and earliest decision](formal/Arithmetic/CarryStop.lean)

On native $B+C$, pulses 9 through 15 read `1101001` and `0010111`. The first six pairs are mixed. Pulse fifteen brings `11` and supplies the carry that moves the depth-eight sum into cell 5. With just the installed nine-pulse receipt on $B$ and eleven-pulse receipt on $C$, the navigator can read one warranted extra pair, `10`. The verdict is still pending. [Native transcripts and receipt limits](formal/Arithmetic/CarryStop.lean)

Dido can also turn a directed piece $x$ around after delivery, giving it phase $\{-x\}$. Take $B$ alone and ask for the ordinary eight-pulse word of the sum at the binade origin. Alice makes her usual held release. Dido performs the reversal. What the later navigator can certify depends on what Dido passes on. [Reversal operation and the three observations](formal/Arithmetic/Reversal.lean)

| Evidence at the join | First sound verdict |
| --- | --- |
| Two native pulse words, independently completable | Every finite observation still admits different cells |
| Two delivered pulse words, independently completable | Pulse nine certifies `00000000` |
| Dido’s record that she turned this very piece around | `00000000` before any pulses |

For native $x=\log_2(77/76)$, equality $2^m x=a$ would give $77^{2^m}=2^a76^{2^m}$, an odd integer equal to an even one. At every finite depth the words for $x$ and $1-x$ are bitwise complements. At common precision $m$ their separate observations admit the whole sum interval $[1-2^{-m},1+2^{-m})$. The actual pair sums to a turn. A navigator receiving only the words must also answer for completions on either side, however far it runs either wire. [Native complement, attainable interval and unbounded wait](formal/Arithmetic/Reversal.lean)

The delivered phases are $9/512$ and $503/512$. Both experiments yield addresses $(4,251)$ at pulse eight. At nine the native addresses are $(9,502)$ and the delivered addresses are $(9,503)$. The latter observations admit $[512,514)/512$, which wraps exactly onto $[0,1/256)$. The pulse that certifies the delivered output is also the first wrong pulse of the **reversed** delivery. The original forward nine-pulse receipt still holds. Dido’s operation provides a different way to certify the sum on one voyage. Its record identifies the input and its reverse, so every eligible pair sums to zero modulo one before the navigator reads either stream. [Ninth-pulse equivalences and recorded sum](formal/Arithmetic/Reversal.lean) · [Forward receipt](formal/Arithmetic/Splice.lean)

### What the joint law changes

After $t$ extra paired pulses there are $4^t$ independently possible transcripts. For each first word, exactly one second word leaves every pair mixed. The undecided count is $2^t$, with fair-bit probability $2^{-t}$. Now draw one fair $t$-bit word and give the other wire its complement. Every transcript keeps the same reader waiting. Each specified word on either wire has probability $2^{-t}$ under both laws. For $t>0$ the waiting probabilities differ, even though the entire finite law on each individual wire agrees. The reader in this count sees only the pulses. Giving it a record of reversal changes the evidence it may use. [Exact counts, waiting fractions and both whole-word marginals](formal/Arithmetic/WaitingLaw.lean)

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

Alice can initiate a release with the outer-cylinder tag and promise $m+1$ pulses at the depth reached. A previous release now supplies a peg. When the receiver joins two later releases, §5 must specify which evidence crosses the join. Fifteen native pulses per input certify the example from words alone, and exact ratios provide a separate arithmetic test. [Release contracts and coverage](#when-alice-calls-the-handoff) · [Sharp splice precision](#what-the-two-words-authorize-at-the-join) · [Open handoff question](OPEN-QUESTIONS.md#the-next-decision-about-alice-and-eve)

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

The last-bit theorem above proves the native-order case at $k=n-1$. For a single fixed bit order, generalize the exact result using the strict decrease of Benford density. Two distinct prefix offsets assign different Benford mass to equal positive suffix increments. Consequently an exact deterministic reader with purely additive real edge output needs $2^k$ distinct states after $k<n$ bits in any fixed order. The open extension lets Alice choose up to $s$ readers of width $q$, their orders and transition tables, and sum their scores. Fix $n,q,s,\tau$ before asking whether some such collection attains error $\le\tau$. To rule them all out it is enough that **each allowed collection has a witness**, which may differ across collections. The family 379 tagged-permutation construction is a useful comparison for what an exact reassembly has to remember. [Family 379 on reassembling a sum](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex)

## 6. Bring the rooted chase back to the tiling

The first-release language already gives two explicit laws on one rooted experiment, with masses $1/2$ and $\log_2(10/7)$. A transport to another preferred direction would have to specify how both the completed set and its law move. The splice gives an observation to transport as well. A proposed change of frame must explain where the retained peg and permitted operand completions go, and whether adding there and reading the registered carry recovers the transported answer. Reversal adds a joint observation to transport. Preserving the law on each wire separately allows the probability of still waiting after $t$ pairs to change from $2^{-t}$ to one. Which joint law or record the chase entitles the later navigator to inherit remains open. [Two cylinder sums](#two-accounts-of-the-navigators-completed-voyages) · [What the joint law changes](#what-the-joint-law-changes)

On $1\le x<2$, let $T(x)=x^2/2^b$, with $b=1$ if $x^2\ge2$, zero otherwise. After emitting $n$ logarithmic address bits, let Alice use the coarse coordinate on $T^n(x)$. Prove that the remaining error is $2^{-n}F(T^n(x)-1)$. Each logarithmic cell, with endpoints $2^{j/2^n}$ and $2^{(j+1)/2^n}$, carries one bump of height $2^{-n}M$, $M=\max F$. Its unsigned variation is $2^{1-n}M$. The normalized cell masses $2^{-n}$ agree under refinement and determine $dx/(x\ln2)$ on the binade. Use one-sided endpoint values where a cell is half-open.

This is an affirmative control for the demon. A chosen root and logarithmic address supply enough geometry to aggregate. To invoke Bowen one would need to **derive** from an allowed computation a single probability measure on the specified tiling space that every element of the symmetry group preserves. An equivariant rule assigning a different measure to each root still leaves a root to choose. State what changing a computational cut does to the proposed construction and why its dependence on the root would disappear. A missing map is a specific open mathematical question.

For positive operands $x\ge y$, logarithmic addition satisfies $\log_2(x+y)-\log_2 x=y/x+F(y/x)$. This gives the chase an explicit point of contact with scientific notation. To transfer a cost bound, say who supplies the ratio, in what representation, and which operations Alice pays for.

The quantitative arithmetic question can likewise stand on its own. The one-binade height $M=1-\log_2(e\ln 2)$ is unconditional. Schanuel would give $P(e,\ln2)\ne0$ for every nonzero integer polynomial $P$. A precision claim requires identifying an expression Alice is obliged to resolve and bounding its separation from zero in terms of the allowed description size. A GRH or circuit-theoretic input belongs at the first such precisely stated dependency. [Zhang’s discussion of the bound at (5.5)](https://hexagonmath.org/pdf/2611.00809v2)

## If the owner selects the original finite Lean pass

Use one CLI-driven Lake project under `landfall/formal/`, with independent modules `Arithmetic/SlideRule.lean`, `Arithmetic/Benford.lean`, and `Arithmetic/WeDoInCircles.lean`. The capital in the Lean module name is independent of the lowercase source directory. Let `Arithmetic/Crossings.lean` import the three modules and let the default target build them through `Arithmetic.lean`.

The selected mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` specifies `leanprover/lean4:v4.33.1`. Pin both. On macOS, `brew install elan-init` supplies Elan if needed. From `formal/`, run `lake update` when generating the initial manifest, then `lake exe cache get` and `lake build`. Commit the manifest and use it for the fresh-checkout build. Sage can discover candidate witnesses. Lean should reconstruct them from the defined transitions. [Pinned toolchain](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/lean-toolchain) · [Lake](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)

### Acceptance criteria for that pass

A clean checkout builds the three independent modules and the shared four-address and two-reader witnesses. Lean checks both inequalities at the first optimum, the rational boundary case, the changed-order counterexample, and the surviving lower bound. Inspect the exported statements and their `#print axioms` output for accidental assumptions or placeholder proofs. Keep the general duality, uniform moving-cut estimates, and tiling transport individually identifiable as checked results or explicitly quantified open questions. The first pass succeeds when a reader can change one resource or observer and tell exactly which conclusion has to be reconsidered.

