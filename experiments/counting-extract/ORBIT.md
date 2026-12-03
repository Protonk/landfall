# Replaying the issued displacement

The step is the actual `01` length $\alpha=d_0$, retained unchanged. First the inserted right motion runs from $5/4$ to $3/2$ starting at the frozen reading. Hold the peg and the resulting arrival fixed while choosing a replay count. A command for $k$ forward copies then adds $k\alpha$. This experiment grants copying or repeated traversal, time for all $k$ actions, and terminal scoring modulo one. Storing the scale-four power does not itself grant these actions. Subtract the arrival from both sides when scoring. The relative target is $\delta$, although two copies applied at the *origin* do construct the absolute peg $T$. [Issued value and doubled peg](../benford-extract/FeedbackRegisters.lean#L97) · [Inserted arrival](../benford-extract/ReportDeadline.lean#L39) · [Executable run](issued_orbit.py#L15)

## Exact membership and density

**Lean-checked.** Suppose $m$ signed copies and a rational extra rotation $q$ give terminal contact. Some winding $w\in\mathbb Z$ would give $\delta=m\alpha+q+w$. Write $2(q+w)=C/D$ with $D>0$. Exponentiating the doubled equation and clearing the denominator gives

$$
(25/24)^D=(3/2)^{mD}\,2^C .
$$

On positive rationals, $v_5$ of the left side is $2D$ and $v_5$ of the right side is zero, including for negative exponents. This also covers a rational $q$ whose denominator contains 5. Here the valuation applies *after exponentiation*. The denominator budgets for rational angular grids concern a different quantity. Every finite sequence of copies, reversals and rational rotations sums to this form. The proof uses the original `Meets` predicate on the actual right motion. [Valuation proof](IssuedRotation.lean#L19) · [Contact theorem](IssuedRotation.lean#L62)

The prime 3 gives the corresponding irrationality proof for $\alpha$. The pinned library identifies the dense integer rotations of the unit circle by irrationality. Compactness gives the same closure for nonnegative multiples. Thus forward copies approach *every* prescribed circle point arbitrarily closely. Translating the orbit by the actual arrival preserves density. The receiver needs only positive replay for this result. Since $3/2>25/24>1$, already $\alpha>\delta$ on the lift. [Forward density](IssuedRotation.lean#L55)

## Certifying a bounded orbit

**Paper derivation and exact Python implementation.** For $N\ge2$ count the origin and the first $N-1$ forward endpoints. Enclose $\alpha$ between $a/b$ and $c/d$, starting with $0/1$ and $1/1$. While $b+d<N$, compare $\alpha$ with the mediant. A mediant below $\alpha$ becomes the new lower bound, and one above it becomes the upper bound. Each comparison with $p/q$ uses $(9/4)^q$ versus $16^p$. Irrationality excludes a tie. The update preserves $bc-ad=1$, the denominator sum strictly increases, and the final bounds have $b,d<N\le b+d$. Define the two positive lengths

$$
A=b\alpha-a,\qquad B=c-d\alpha .
$$

| Indices $k$ | Proposed next index in circular order | Forward arc | Count |
| --- | --- | --- | --- |
| $0\le k<N-b$ | $k+b$ | $A$ | $N-b$ |
| $d\le k<N$ | $k-d$ | $B$ | $N-d$ |
| $N-b\le k<d$ | $k+b-d$ | $A+B$ | $b+d-N$ |

The three images partition the indices into $[b,N)$, $[0,N-d)$ and $[N-d,b)$. The arrows form a permutation. Each cycle traverses a positive integer number of turns since it returns to its starting point. Summing the proposed lengths over **all** indices gives $dA+bB=bc-ad=1$. There is exactly one cycle winding once. Its positive arcs therefore visit the distinct endpoints in circular order, including the wrap. Zero counts drop out. This proves the gap certificate without assuming a numerical ordering of the logarithms. [Certificate and successor rule](issued_orbit.py#L24)

For $N=100$ the program records nine mediant comparisons. Its bounds $19/65<\alpha<12/41$ have determinant $65\cdot12-19\cdot41=1$ and satisfy $\max(65,41)<100\le65+41=106$. The exact power witnesses are $(9/4)^{65}>16^{19}$ and $(9/4)^{41}<16^{12}$. There are 35 arcs of length $A$, 59 of length $B$ and six of length $A+B$. At scale four the largest has power $M=(9/4)^{24}/16^7$, with $M^{32}<16<M^{64}$. Every circle target is within half the largest gap, hence strictly within $1/64$ turn of an endpoint. The certificate keeps the issued power $9/4$ and scale four, the endpoint count, the bounding fractions, comparison count and both encoded arc lengths. It computes multiplicities and each successor from that record. Mediant comparisons have growing integer operands. The independent calculation multiplies by the step, removes whole turns and sorts all $N$ endpoints. Actually traversing to a selected endpoint takes its copy count. Finer uniform bounds can be certified by increasing $N$. Density and compactness put a finite net in some prefix for every positive tolerance. [Exact arithmetic and independent endpoint replay](issued_orbit.py#L78)

Scoring the *specified* peg also uses its offset, supplied to the verifier. Independently sort the replayed powers $2^{4\{k\alpha\}}$. Immediately below $V=2^{4\delta}=625/576$ is copy 24 with power $M$. Immediately above is copy 89 with power $H=(9/4)^{89}/16^{26}$. The exact comparisons $1<H/V<V/M$ and $(H/V)^{512}<16<(H/V)^{1024}$ select copy 89 and certify its nonzero error. These are integer tests after clearing denominators. For example, for $H/V=u/v$ the error test reads $u^{512}<16v^{512}$ and $16v^{1024}<u^{1024}$. This computation starts at zero **additional** copies after the actual right motion. The identity $(9/4)^{89}=16^{26}H$ accounts for the 26 complete turns in those 89 actions. [Target-specific controls](test_counting.py#L36)

A rational step can repeat within a requested window. At one third of a turn the windows of three and four endpoints distinguish the cases. The first gives the successor cycle $0,1,2,0$. Both positive gap labels then have length $1/3$. In the second, replay records the third copy at the origin and the mediant comparison detects equality with $1/3$. The certificate rejects that window. For the issued step the tests compare every successor, including the wrap, with independent replay for all $2\le N\le100$. [Rational repeat control](test_counting.py#L77) · [Successor-by-successor check](test_counting.py#L14)

## Which part of 3DT transfers

Berthé and Reutenauer's finite word records ordered arc lengths. Their example uses seven endpoints of a single $5/22$ rotation. Marklof and Strömbergsson express the next arc as a minimum positive lattice height subject to an index window. Reindexing their $1,\ldots,N$ as $0,\ldots,N-1$ rotates the whole configuration. In our indices the permitted integer jumps satisfy $-k\le m<N-k$. The determinant-one pair above gives an elementary way to evaluate the neighbour rule. A nearest approach to a prescribed target needs the target's offset as well. [Finite word, pp. 1–2][word] · [Lattice window, eqs. (4)–(7)][lattice]

The frozen brief records full readings of those two papers and a contextual reading of Lefèvre–Muller–Tisserand §2.2.1. It explicitly distinguishes reading from independent verification. It reports a Euclidean-style lower-bound filter for near grid encounters in the Table Maker's Dilemma and refers the detailed algorithmic derivation elsewhere. The cited Ferenczi–Zamboni result about words was also outside its directed reads. We checked the first two primary passages above and derived our mediant certificate separately. We use neither the Table Maker runtime nor its lower bound as a target minimizer. The polygon update adds a whole half-step-aligned level whose projected values must be merged. Its proposed complete count still depends on an open collision classification. [Scope of the source readings][status] · [Filter and limits of the derivation][filter] · [Polygon update and open obligation][merge]

[word]: https://www.irif.fr/~berthe/Articles/Intelligencer.pdf#page=2
[lattice]: https://arxiv.org/pdf/1612.04906#page=2
[status]: https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/rotations/3DT-BRIEF.md#L3-L9
[filter]: https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/rotations/3DT-BRIEF.md#L223-L300
[merge]: https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/n-gons/counting/COUNTING-AND-3DT.md#L35-L64
