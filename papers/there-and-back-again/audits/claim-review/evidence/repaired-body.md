# Reading the repaired body

Two fresh agent readers independently worked from printed pp. 1–25. Each received just the body and its text, with links to the answers removed. They had no handouts, keys, appendices, prover files or earlier review. These are the calculations they returned.

| Question | First reader | Second reader |
| --- | --- | --- |
| Can Eve open at $4/3$? (§12.5, pp. 22–23) | The free return map gives $4/3\to1\to9/8\to81/64$. A rooted arrival has the form $3^n/2^{n+C_n}$. Arrival 11 is a legal rooted opening at $177147/131072$. | Rooted arrivals 11 and 42 lie on opposite sides of the tie, about $1.48062$. For a proposed deadline $N$, first avoid its finite cuts about the tie, then take one rooted arrival on each side by density. The witnesses may change with $N$. |
| Who can compare the two masks? (§8.3, pp. 12–13) | At $S=3$ the four masks give scaled integers $3,5,13,11$. Their answers at bits $(3,2)$ are $00,01,11,10$. One publicly announced length needs one bit. Both possible late questions need two. | At $S=4$ the challenger compares gap masks $101$ and $110$. Appending 2 gives $27/32$ and $19/32$. The first differing gap is 2, so the challenger sends the same query for bit 3. Dido would get the same record and owe answers 1 and 0. |
| What makes the lap ruler converge? (§6.4, pp. 9–10) | The seven ranks are $0,4,1,5,2,6,3$. On move four $20/16$ is below $81/64$, giving $5/7$ on the exact walk and $4/7$ on the rounded one. For the general proof the two arc ends cost at most $4/q$ and polygon counting costs $1/q$. Each visit occurs once per offset. | On the seven-visit lap, 12-position blocks started at every visit contain respectively $4,3,3,3,3,4,4$ visits below $20/16$. The pooled fraction is $24/84=2/7$. This checks multiplicity even when a block wraps twice. For the limit, every block on a sufficiently fine grid approximates a regular polygon. Take $q$ large first. |
| Why does only one observer reject at 49,005? (§7.3, p. 11) | The changed floor needs a point in $(\theta,\rho]$. The candidate itself qualifies. Residual $12{,}791-12{,}790=1$ passes the closed test. A strict separator first occurs at the mediant with denominator $q_9+q_{10}$. | Both counts are 12,790 on the preceding tick. The candidate next predicts a carry of 1 and Eve produces 0. At the mediant denominator $D$, writing $J=p_9+p_{10}$ gives $J-1<D\theta<J$ and $D\rho=J+1/49005$. The first rejecting residual is $1+1/49005$. |

The first reader paused at the complete-quotient update in §6.3, p. 9. Substituting $v=a+1/v'$ and multiplying through by $v'$ gave the next endpoint pair. The second paused at the possible seam crossing in §6.4, p. 10. Unrolling $[a,b)$ and keeping the left end included settled the count. Both readers completed all four arguments from the body.

## Checking the published packet

The standalone and extracted PDFs have the same printed pages. Their 246 Lean link annotations reach the same 87 declarations in 31 modules. In the packet the links open local line-numbered views. All 110 extracted proof and project files match the pinned Git tree. A second build reproduced the distributed ZIP and PDF byte for byte.

From the repository root, with the nine pinned dependencies populated as in the [build instructions](../../../../../README.md#reproduce-the-lean-passes), run the following. Only the dependency cache is shared with the checkout. The extracted library builds into an empty project output directory.

```sh
set -eu
repo=$(pwd)
packet=$(mktemp -d)
python3 papers/there-and-back-again/build_referee.py
unzip -q papers/there-and-back-again/there-and-back-again-referee.zip -d "$packet"
python3 papers/there-and-back-again/audits/claim-review/finite_checks.py
sh clients/check.sh
cd "$packet/formal"
mkdir .lake
ln -s "$repo/formal/.lake/packages" .lake/packages
ulimit -n 16384
export LEAN_NUM_THREADS=3
lake build
lake env lean Audit.lean
lake env lean ../CheckPaper.lean
lake env leanchecker -v Arithmetic
lake env lean "$repo/papers/there-and-back-again/audits/claim-review/RootedCylinder.lean"
```

The extracted build completed 2,296 jobs. The assumption audit covered 1,372 declarations, and kernel replay covered all 105 project modules. The audit and all 87 printed signatures match the claim-review revision byte for byte. The three Lean and three Rocq client files compiled and passed their respective kernel checks. The finite calculations reproduced both deadlines, the free opening at $4/3$ and the 179-start record. The separate Lean witness excludes $4/3$ at every rooted arrival. Appendix B’s rational gap calculation gives covering radius below $3/800$ of a turn for that record.
