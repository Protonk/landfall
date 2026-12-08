# When the reports decide

**After `GHHGHHH`, every compatible rooted opening gives the first bookmark the larger Day error. The implemented receiver still returns `undecided`.** Dido joins Eve’s three-halves walk at a witnessed halving. She names that opening and the third closing, at `GHH`. The final four reports concern the same two bookmarks. Her inputs are the successive letters and the two occurrence names. The Lean client exhibits a real play with this word and proves the comparison for every rooted opening that could have produced it. [Seven-report witness](../../clients/return/TagAgreement.lean#L45)

## What the seventh report rules out

Write $x$ for the unknown opening. A G means one multiplication and a halving, a factor of $3/4$. An H means two multiplications and a halving, a factor of $9/8$. If the running product is $a$, the current arrival is $ax$. It must lie in $[1,3/2)$, so Dido intersects her interval for the original $x$ with $[1/a,3/(2a))$. This test captures the letter exactly. From a post-halving position $y$, the G update lands in the band precisely for $y\ge4/3$, the H update precisely for $y<4/3$. [Opening update](../../formal/Arithmetic/Bookmarks/Receiver.lean#L20)

| Word heard | Running $a$ | Remaining interval for $x$ |
| --- | ---: | --- |
| G | $3/4$ | $[4/3,3/2)$ |
| GH | $27/32$ | $[4/3,3/2)$ |
| GHH | $243/256$ | $[4/3,3/2)$ |
| GHHG | $729/1024$ | $[1024/729,3/2)$ |
| GHHGH | $6561/8192$ | $[1024/729,3/2)$ |
| GHHGHH | $59049/65536$ | $[1024/729,3/2)$ |
| GHHGHHH | $531441/524288$ | $[1024/729,262144/177147)$ |

Freeze $b=243/256$ on the third row. The named positions are $x$ and $bx$. With Day’s error $D(z)=\log_2 z-(z-1)$ their difference is

$$
D(x)-D(bx)=\lambda-d,\qquad
\lambda=\log_2(256/243),\qquad d=13x/256.
$$

The H in position seven cuts the upper edge of the native span to $13312/177147$. Now

$$
d<13312/177147<23/306<\lambda.
$$

The middle comparison is cross-multiplication and the last is the integer test $2^{23}243^{306}<256^{306}$. Dido can perform both with the word in hand. The upper bound already falls short, which rules out a win for the third closing.

## What the receiver is waiting for

The receiver bisects $[0,1)$ for $\lambda$ eight times at selection and once after each further report. At depth twelve it knows $307/4096\le\lambda<308/4096$. One can reproduce the bounds by comparing $256^{4096}$ with $2^{307}243^{4096}$ and $2^{308}243^{4096}$. On the seventh row the two enclosures overlap. Their edges occur in the order

$$
52/729 < 307/4096 < 13312/177147 < 308/4096.
$$

To announce the opening, the receiver needs the native upper edge at or below its certified log lower edge. To announce the closing it needs the log upper edge at or below the native lower edge. Both tests fail. The rational cut $23/306$ settles the comparison inside the overlap. It lies off the receiver’s current dyadic grid. [Selection and bisection](../../formal/Arithmetic/Bookmarks/Receiver.lean#L50) · [Verdict test](../../formal/Arithmetic/Bookmarks/Receiver.lean#L57)

At six reports the native span still ranged from $52/729$ up to $39/512$, enclosing the entire depth-twelve log cell in its interior. Rooted halving arrivals are dense in the permitted opening interval, so actual plays with those six reports put the span on either side of $\lambda$. For this play the tags first determine the winner four reports after selection. [Density of halving arrivals](../there-and-back-again/THERE-AND-BACK-AGAIN.md#124-wait-for-the-two-spans-to-separate)

## What the declarations promise

- **Finite-prefix soundness.** For an actual opening and a later selected closing, Lean’s `verdict_sound` proves the strict Day order named by either definite answer. In Rocq, `compatible` ties the public record to a witnessed opening and its two tag lists. `verdict_sound` justifies a returned handle, and `named_order` gives the corresponding inequalities when the handles are distinct. The Rocq client applies them to all compatible plays with a definite result. [Lean soundness](../../formal/Arithmetic/HalvingBookmarks.lean#L317) · [Rocq compatibility](../../rocq/Soundness.v#L10) · [Rocq soundness](../../rocq/Soundness.v#L147) · [Rocq named order](../../rocq/Soundness.v#L157) · [Rocq client](../../clients/return/TagAgreement.v#L6)
- **Pointwise termination.** For each witnessed opening and positive selection offset, Lean’s `verdict_eventually` gives a bound after which every verdict is definite. The same word and selection produce the same state. Applying soundness to each compatible play then gives a finite word that forces a common strict winner. The general termination theorem here is Lean’s. [Eventual verdict](../../formal/Arithmetic/HalvingBookmarks.lean#L357) · [Same record](../../clients/return/TagAgreement.lean#L17) · [Word forcing an order](../../clients/return/TagAgreement.lean#L25)

On GHH the two compatible rooted plays give opposite winners, so every sound receiver must withhold a name. The Lean client derives that conclusion for any proposed verdict. On GHHGHHH the two roles have a common winner throughout the cell, and it is this particular receiver that continues to wait. [Three-tag obstruction](../../clients/return/TagAgreement.lean#L78) · [Seven-tag witness](../../clients/return/TagAgreement.lean#L45)

Soundness and pointwise termination leave the first decisive prefix open. The divergent mean in the two papers counts one vote per actual GHH opening, in occurrence order. Its wait ends at the first word for which all compatible rooted openings agree. The divergence is a paper proof using the convergents of the one-report rotation. [Original tally and proof](../there-and-back-again/THERE-AND-BACK-AGAIN.md#bookmark-tally) · [Return paper, §6](../return-remembers/WHAT-A-RETURN-REMEMBERS.md#6-two-earlier-marks-and-the-next-report)

From the repository root, run `sh clients/check.sh` to compile and kernel-check the witnesses. Keep the seven-report result in the client. It tests this receiver’s precision schedule against this choice of bookmarks. A future author changing the selection rule can reuse the soundness declarations and, in Lean, the characterization of overlap for an arbitrary receiver state. [Return clients](../../clients/return/README.md) · [Overlap characterization](../../formal/Arithmetic/Bookmarks/Receiver.lean#L82)
