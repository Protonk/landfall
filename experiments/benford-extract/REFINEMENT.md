# After Dido issues `010`

The original piece can be kept through the entire experiment. Its fourth pulse stays zero. Two later computations earn a one for the same physical endpoints. One extends a certificate about the native displacement. The other adds a computed correction to the measured displacement and reads the resulting sum.

## What was issued

Use $L(x)=\log_2 x$, $P_0=(1,3/2,2)$ and $P_1=(1,5/4,3/2,7/4,2)$. A register $(R,D)$ represents the lifted reading $L(R)/D$. All powers below use $D=4$ unless stated otherwise. Alice installs $P_0$ once. The gate offers three pulses before either of the first two bits. The first `0` advances neither coordinate nor reading. Before the next bit Dido ties $(1,25/24)$. Eve's `1` advances $1/4$ along the physical cell, half its width, so the register multiplies by $(3/2)^2$. Dido records $(5/4,75/32)$. The quotient $9/4$ represents $d_0=\tfrac12 L(3/2)$ and issues `010`. The run ends here. Zero-padding within a fixed partition preserves its reading. Changing the partition is a separate request after issuance. [Issuance](refinement.py#L79) · [Original transition and release](rational_fit.py#L48)

The ordinary Lean output gives the receiver $(d_0,3)$. The Python `Release` also keeps two cursors, each with a physical position and an encoded reading. The experiment exposes distinct views of that record. `Piece` holds the represented length and horizon. `NativeCertificate` uses the ordered physical endpoints as the target identifier at this fixed departure. The producer can retain the knots and the installed partition for a later refinement. All these records are immutable. [Lean output](../../formal/Arithmetic/Release.lean#L28) · [Python cursors](rational_fit.py#L98) · [Receiver records](refinement.py#L21)

There is a direct check against the streaming runner for this event. On the two offered layers, use the decoded register increment minus the native physical step as the charge. Starting from any reading $z$, `tied_01` computes the actual tied pair $(z,z+d_0)$. `issued_01` obtains `some (d0,3)` from the ordinary zero-origin `Release.run`. `decoded_old` identifies that length with the stored quotient. These lemmas discharge the concrete correspondence used here. The earlier `SameReadings` theorem covers the separate question about all matching installations. [Decoding](AfterRelease.lean#L49) · [Tied endpoints and output](AfterRelease.lean#L80) · [Original correspondence hypothesis](MidpointRelease.lean#L115)

## Three continuations from that issue

| Receiver and later request | What the receiver uses | What can bind |
| --- | --- | --- |
| Reread the frozen piece at four pulses | The original represented length | `0100` is an actual observation of $d_0$. Only the original three pulses were promised to agree with native. |
| Extend the native description to four pulses | Identified endpoints, old word and a checked rational remainder | `0101` is a stronger assertion about the same native displacement $d_1=L(5/4)$. The fitted piece remains available. |
| Refine the tied interval before placing a later mark | Old piece, provenance of the left half-cell, its insertion and a way to compute and add a correction | A new represented segment $d_0+\delta=d_1$ reads `0101`. The original, correction and sum can each be inspected. |

**Native description.** Dido must first have permission to retain or recover the physical endpoints and to use the native ratio rule. For their ratio $q=v/u\in[1,2)$, let $w$ be the word actually issued, $h$ its length and $j$ its binary address. Check

$$q^{2^h}=2^j s,\qquad 1\le s<2.$$

This locates $L(q)$ in exactly the pulse cell of $w$. For $q=5/4$, $w=010$ and $j=2$, the saved $s$ is $390625/262144$. On the later request, square that remainder. It crosses two, so append a one and divide by two. The new $s$ is $152587890625/137438953472$ and the address is five. The update verifies both certificates and the ordered endpoints. The old and new certificates coexist. The receiver can answer before $P_1$ is supplied. It needs no raw bias and can recompute the remainder from the endpoints and word. Further exact pulses use growing integers. [Certificate and update](refinement.py#L30) · [Soundness of the rational test and its square step](AfterRelease.lean#L97)

A prefix check by itself accepts the wrong target. Starting at $1$ and ending at $6/5$ also certifies `010`, then extends to `0100`. The pair $(6/5,3/2)$ even gives the same ratio, remainder and four bits as $(1,5/4)$. The update rejects both as evidence about the original ordered endpoints. Trying to certify the *frozen* four-pulse reading against the original endpoints also fails. The native observer uses exact rational arithmetic on supplied coordinates. An analytic logarithm never enters Alice's transition. [Executable target and tamper controls](test_refinement.py)

**Correction.** In the retained cell $[a,b]$ let $r=b/a$ and $m=(a+b)/2$. The old left-half displacement has power $r^2$. Inserting $m$ makes its root-relative power $(m/a)^4$. The local correction has power

$$K=\left(\frac{m^2}{ab}\right)^2
  =\left(\frac{((1+r)/2)^2}{r}\right)^2,\qquad
  r^2 K=(m/a)^4.$$

Here $K=625/576$ encodes $\delta=\tfrac12 L(25/24)$. Multiplying the saved $9/4$ by $K$ gives $625/256$. The update computes $K$ from the retained old cell after checking where the release occurred and that its endpoint was inserted. The relative operation needs only the old encoded piece and $r$ once that provenance is known. Even the extra numeric register for $r$ is dispensable if the scale-four power is readable and exact integer square roots are allowed. Recover $r=3/2$ from $9/4$ and check its square. A receiver already permitted the named native ratio $q$ can independently compute $K=q^4/(9/4)$. A bare length and horizon carry no left-half or insertion tag. An identified installation and history could also supply that provenance. Physically composing a correction requires an opportunity before the later mark binds. [Relative and raw updates](refinement.py#L107) · [Rational transport identity](AfterRelease.lean#L37)

## Which root was subtracted?

Let $C_0=25/24$, $C_1=81/80$. Changing to the sharp refined bias multiplies the old root by $\kappa=C_1/C_0=243/250$. At the endpoint the factor is $K\kappa$. The continuation computes $C_1$ from all the supplied new cells and transports both old raw readings. It rejects a mixed pair offered as the original knots if their quotient disagrees with the issued piece. The tests independently traverse the refined register rule to check the result. The request handler never runs `01` again. [Transport](refinement.py#L138) · [Exact register identities](AfterRelease.lean#L29)

| Raw endpoint used | Raw root used | Relative power | Three pulses | Four pulses |
| ---: | ---: | ---: | --- | --- |
| $75/32$ (issued) | $25/24$ | $9/4$ | `010` | `0100` |
| $10125/4096$ (sharp refined) | $81/80$ | $625/256$ | `010` | `0101` |
| $10125/4096$ (sharp refined) | $25/24$ (issued) | $1215/512$ | `010` | `0100` |
| $15625/6144$ (refined with old bias) | $25/24$ | $625/256$ | `010` | `0101` |

Keeping the old bias throughout the refined table is a viable choice if the older tolerance suffices. Write $C_i=m_i^2/(a_i b_i)$ for a refined cell. The scale-four error factor $R/x^4$ is $C_0$ at vertices and $C_0/C_i^2$ at midpoints. Since $1\le C_i\le C_1<C_0$, every factor is in $[1/C_0,C_0]$, and a vertex attains $C_0$. The worst absolute error on the four labelled probes per cell is therefore **exactly** $\tau_0=L(C_0)/4$. It exceeds the refined sharp tolerance $\tau_1=L(C_1)/4$. The test traverses all 16 labels under each bias. Producing the corrected relative segment alone needs neither new sharpness nor a changed raw root. Retaining a sharp raw fit as well requires the new bias or enough partition information to compute it. [Four-probe derivation](EXPERIMENT.md#four-probes-on-one-computation) · [Bias comparison](AfterRelease.lean#L43) · [Executable probe checks](test_refinement.py)

## Which later observations are certified?

The four-pulse cells are $d_0\in[4/16,5/16)$ and $d_1\in[5/16,6/16)$. Integer power comparisons suffice for both. They give three tests with distinct resource requirements. [Checked cells and words](AfterRelease.lean#L146)

| Test Eve is granted | On the frozen piece | On the corrected piece |
| --- | --- | --- |
| Another ordinary pulse | `0100` | `0101` |
| Two copies, added and read to three pulses | `100` | `101` |
| One pulse with the supplied peg $3/16$ | `0` | `1` |

The second row grants duplication or requires two executions producing the corresponding pieces. The third uses `Registered.read 1 4` at peg 3. Shifting by $3/16$ puts the readings on opposite sides of $1/2$. Eve's ability to distinguish actual pieces does not enlarge Alice's native promise at issuance. Substituting a new piece in a later operation would require a rule identifying which object that operation takes. [Registered reader](../../formal/Arithmetic/Registered.lean#L12) · [Checked sum and peg controls](AfterRelease.lean#L186)

Two input words `010` place both fractional parts in $[1/4,3/8)$. All their sums have fractional part in $[1/2,3/4)$ and certify `10`. Both displayed sums respect it. They disagree on their third bit, ruling out any three-pulse sum certificate from these wires alone. `extensions_certify_two` applies `Join.refine_certificate` to the original certificate, so extending either input retains that certified two-pulse observation. [Certificate and counterexample](AfterRelease.lean#L203) · [Refinement of certificates](../../formal/Arithmetic/Join.lean#L115)

## Why the extension is stable at this endpoint

Let $B_P$ be the linear interpolant of $L$ at a finite partition's vertices. The register invariant on each traversed cell gives $A_P(x)=\tau_P+B_P(x)$. Since $B_P(1)=0$, subtracting that version's actual root gives $B_P(x)$. For $P\subseteq Q$ and $1\le x\le2$,

$$ B_P(x)\le B_Q(x)\le L(x). $$

Concavity puts each log chord below $L$. The finer cell containing $x$ lies inside a coarse cell, whose chord is affine. At both fine endpoints the coarse chord lies below the true vertex values. Interpolating those inequalities proves the first bound. At a retained vertex every interpolant equals $L$. The scratch proof chooses the bracketing knots from the finite partition, handles equality at a knot and proves both endpoint identities. [Register invariant](EXPERIMENT.md#four-probes-on-one-computation) · [Nested interpolation](AfterRelease.lean#L306)

At $x=5/4$ the coarse chord gives $d_0$ and the upper bound is $d_1$. That entire interval reads `010`. Once $5/4$ is inserted, every subsequent vertex-preserving refinement gives exactly $d_1$. The executable control inserts $9/8$ first, then $5/4$, then another vertex. The displacement over the right half $[5/4,3/2]$ decreases from $d_0$ to $L(6/5)<d_0$. A claim about another release needs its own endpoints. [Stability and right-half control](AfterRelease.lean#L344)

The original obstruction requires a single additive midpoint table on $[1,3/2]$. Its fitted endpoint displacement must be twice its fitted midpoint displacement. After insertion the signed discrepancy is $2d_1-L(3/2)=L(25/24)>0$. Each refined cell still has its own additive table. A rule binding the original table across that entire coarse cell retains the four-pulse obstruction. A later use of the refined table requires the new partition and a commitment that admits it. [Original obstruction](MidpointRelease.lean#L134) · [Positive discrepancy](AfterRelease.lean#L58)

## Where the chase must decide

The first-pass chronology fixes the pre-bit tie, the armed `1` and delivery of the measured difference with the offered horizon. Its proposed later binding is explicitly experimental. The existing splice adds the delivered lengths. The registered reader shifts the actual segment supplied to it by a peg chosen after release. Dido's equality specifies the figure at equality and leaves the handling of a later correction open. The present three-pulse gate takes this chronology from Landfall. The older layer-one example in the handoff delivered $(3/8,2)$ on `01` under its own installation. [Original tie and commitment](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/LANDFALL-LEAN-PLAN.md?plain=1#L171-L175) · [Original gate and logbook](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/LANDFALL-LEAN-PLAN.md?plain=1#L238-L242) · [Splice](../../formal/Arithmetic/Splice.lean#L102) · [Registered read](../../formal/Arithmetic/Registered.lean#L5) · [Handoff and equality source](../../CHASE-HANDOFF.md#where-dido-needs-a-timed-mark)

The executable deliverables are a represented length, an identified certificate, and an explicitly combined represented length. The Lean results interpret their arithmetic and observations. Which of these a receiver may retain, test or turn into a physical mark at the required time remains a chase premise. [Use of the original piece](../../OPEN-QUESTIONS.md#after-alice-refines-may-eve-demand-a-second-copy-of-the-original-piece) · [Reproduction commands](../../BENFORD-EXTRACT.md#reproduce)
