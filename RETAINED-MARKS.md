# Measuring from retained marks at fixed precision

At an announced precision, Alice can extend the numerical mark Dido holds. Once Dido records the arrival, she can choose any identified earlier mark she actually retained on the same run. One affine construction gives the correct word for every such difference, even with marks strictly below the logarithm.

## The digit at `011`

From a known root, a word $w$ of length $n$ and binary address $j$ names $x_w=1+j/2^n$. Its possible completions fill $[x_w,x_w+2^{-n})$, using terminating expansions at dyadic endpoints. At `011` the named point is $11/8$. Its first fractional logarithmic digit is `0`, since $(11/8)^2<2$. The cell $[11/8,3/2)$ straddles $\sqrt2$, so neither digit is certified for **all continuations**. The continuation reply is `?`. Dido keeps the `0` with its subject $11/8$. Eve can supply the next bit after either reply.

Two zeros preserve the point but narrow the cell to $[11/8,45/32)$, now entirely below $\sqrt2$. The next `1` adds $1/16$ after `011` and $1/64$ after `01100`, giving $23/16$ (first digit `1`) and $89/64$ (first digit `0`). Alice retains the depth as well as the address, so she knows which advance the bit requests. The maintained point-name theorem identifies equal names up to trailing zeros. [Coordinate consistency](formal/Arithmetic/CoordinateReading.lean#L41) · [Boundary and finite point queries](experiments/retained-reading/BACKGROUND.md#finite-requests)

## What Dido measures

Announce $p\ge1$ **before** placing the marks. Put $M=2^p$ and write $D_p(z)=\lfloor Mz\rfloor$, encoded in $p$ bits for $0\le z<1$. The reference $\log_2$ is stipulated for this diagnostic.

1. On run $R$, Dido starts at the known root with $x=1$ and $q=0$, then holds the current dyadic reading $q_w$. An earlier record $(R,u,x_u,q_u)$ identifies the occurrence by run and prefix, its native point by $x_u$, and the actual numerical reading by $q_u$. A zero can give a new occurrence of the same held mark.
2. Eve supplies one bit $b$. Alice updates $(j,n)$ to $(2j+b,n+1)$ and issues one exact dyadic advance $s$. Dido applies it to $q_w$ and records the committed arrival $q'=q_w+s$ at $y=x_{wb}$.
3. **Only then** may Dido choose any identified earlier occurrence she actually retained on this run. She measures $q'-q_u$. The verifier follows the input from the known root and computes the native words by rational arithmetic. The point test requires $D_p(q')=D_p(\log_2 y)$. For whichever eligible $u$ Dido chooses, the same $q'$ must give $D_p(q'-q_u)=D_p(\log_2(y/x_u))$. [Rational squaring reader](formal/Arithmetic/RatioRecord.lean#L96)

For each announced $p$, one fixed procedure must serve every successive bit choice, at every finite prefix, without knowing a final move count. Its registers, running time per move, and dyadic resolution may grow. Dido witnesses the additions, so her difference measures the sum of the advances since the chosen tie. The maintained release supplies the precedent of a pre-bit tie and a post-bit measurement. The permission to retain and choose across moves belongs to this diagnostic. [Release chronology](CHASE-HANDOFF.md#follow-one-release-on-input-01)

## A carry across two moves

Start a five-bit run. At `011` Dido holds $59/128$ for $11/8$. Eve writes `1`, Alice advances by $17/256$, and Dido holds $135/256$ for $23/16$. Eve writes `1` again, giving $47/32$. The table compares two possible replies **on that last move**.

| Choice at `01111` | New mark and point word | Advance from `0111` | Total from `011` |
| --- | --- | --- | --- |
| Midpoint for the preceding mark | $279/512$ · `10001` | $9/512$ · `00000` | $43/512$ · `00010` |
| Midpoint with the earlier tie | $285/512$ · `10001` | $15/512$ · `00000` | $49/512$ · `00011` |

The first procedure succeeds on its one-step obligation. Its two advances read `00010` and `00000`, matching $\log_2(23/22)$ and $\log_2(47/46)$. The native total $\log_2(47/44)$ reads **`00011`**, since $8\cdot44^{32}<47^{32}<16\cdot44^{32}$. The earlier tie detects the carry. The point and immediate-step tests allow $[272/512,286/512)$. The tie at `011` narrows this to $[284/512,286/512)$. Choosing its midpoint preserves both earlier placements. [Checked failure and repair](experiments/retained-reading/Examples.lean#L41) · [One-step argument](experiments/retained-reading/BACKGROUND.md#the-preceding-mark)

## Dido chooses after the arrival

Continue the repaired run. Eve writes `1`, Alice issues $7/512$, and Dido records $73/128$ at `011111`. Eve writes another `1`. Alice issues $3/256$ and Dido commits $149/256$ at `0111111`, whose native point is $191/128$.

In this play Dido sees the point word `10010` repeat and chooses `01`, where the mark first moved. From its held $21/64$ she measures $65/256$, which reads **`01000`**, matching $\log_2(191/160)$. Choosing `011` would instead measure $31/256$ from its $59/128$ and read `00011`. Both choices use the same arrival. The finite Lean encounter checks the illustrative choice and all seven eligible occurrences, including the distinct root and `0` records. [Checked late choice](experiments/retained-reading/Examples.lean#L79)

## Continuing from marks already issued

In cell units write $M\log_2 x_i=k_i+\theta_i$ and $Mq_i=k_i+t_i$ for each retained point-correct mark, with $\theta_i,t_i\in[0,1)$. Write $\theta,t$ for the new offsets. Subtraction borrows one cell exactly when the new offset is smaller. The **exact test for this arrival**, against each eligible $i$, is therefore

$$
t<t_i\quad\Longleftrightarrow\quad\theta<\theta_i.
$$

A past comparison can allow two distinct native offsets to share a placed offset $c$. A later native offset strictly between them would require both $t\ge c$ and $t<c$. Passing the comparisons made so far can therefore leave an empty interval for a later placement. [Borrow criterion](formal/Arithmetic/AffinePower.lean#L18)

For the repaired marks, a stronger invariant already holds. In increasing order of the normalized powers $r_i=x_i^M/2^{k_i}=2^{\theta_i}$, the distinct ties are the root, `01`, `011`, `01111` and `0111`. Their placed offsets are $0,1/2,3/4,13/16,7/8$. Alice can reuse the offset of an equal key or insert a dyadic midpoint between the neighbours of a new key. This extends these very marks after every further finite sequence of bits. Lean checks the seed ordering. The induction is a paper argument. [Checked seed](experiments/retained-reading/Examples.lean#L69) · [Insertion proof](experiments/retained-reading/BACKGROUND.md#insertion-from-a-finite-record)

## A separately initialized affine construction

From its own root, set $A_p(x)=L(x^M)/M$, where Landfall’s affine logarithm reads $L(2^k r)=k+r-1$ for $1\le r<2$. For $x=a/2^n$, Alice computes $N=a^M$, its top-bit index $e$, $k=e-nM$ and $r=N/2^e$. Thus $A_p(x)=(k+r-1)/M$ is dyadic. She sends $A_p(x_{wb})-A_p(x_w)$ on each bit. A zero gives advance zero. The additions telescope from any retained occurrence. At `011` with $p=5$ it places a dyadic strictly below the earlier run’s $59/128$, in the same cell. [Dyadic program and update](formal/Arithmetic/AffinePower.lean#L67) · [Checked tie at `011`](experiments/retained-reading/Examples.lean#L110) · [Affine logarithm in the pinned manuscript](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md?plain=1#L35-L48)

Here the placed offset is $r-1=2^\theta-1$, strictly increasing in the native offset and lying in $[0,1)$. It preserves every borrow. Lean proves the general identity and its realization by the integer program.

$$
\left\lfloor M(A_p(y)-A_p(x))\right\rfloor
=\left\lfloor M\log_2(y/x)\right\rfloor \qquad (1\le x\le y<2).
$$

Since $A_p(1)=0$, this also gives the point words. **These observations allow strictly inexact logarithmic placement.** Already $A_1(3/2)=9/16<\log_2(3/2)$, a checked inequality. More generally the placement residual is $(\log_2 r-(r-1))/M$. At $x=3/2$, $x^M$ is never a power of two, so $1<r<2$ and strict concavity makes this residual positive at every announced precision. This last observation follows on paper. [All-pairs theorem](formal/Arithmetic/AffinePower.lean#L55) · [Executable correspondence](formal/Arithmetic/AffinePower.lean#L117) · [Strict example](formal/Arithmetic/AffinePower.lean#L150)

The earlier tie and the arrival are the endpoints of a sequence of additions Dido witnessed. Their measured difference is what gives “the same construction” a numerical meaning at this precision. A finer measurement of the old placements, unrelated reuse of a piece, physical movement and a success condition on a completed history remain outside that account. [Verification and disposition](AUDIT-HANDOFF.md#fixed-precision-retained-marks) · [Historical readings](experiments/retained-reading/BACKGROUND.md#borel-and-further-reading)
