# Supporting arguments for retained marks

The [fixed-precision account](../../RETAINED-MARKS.md) gives the working permission and the plays. The derivations here explain the finite point reader, what the original midpoint can guarantee, and why the repaired marks can be extended one move at a time for any number of moves.

## Finite requests

For $x=a/2^n\in[1,2)$ and a fresh request for $p\ge1$ fractional digits, put $M=2^p$. The top-bit index of $a^M$, less $nM$, gives the unique integer $0\le k<M$ satisfying $2^{nM+k}\le a^M<2^{nM+k+1}$. Taking logarithms gives $k=\lfloor M\log_2 x\rfloor$. One integer program answers each such request at the named point. The precision of a new point request can vary even though a particular run of placed marks has one announced test precision. [Power comparisons](../../formal/Arithmetic/Pulse.lean#L181)

The first-digit play is a paper calculation using the squares of the two endpoints of each completion cell. Along the four histories below the applicable comparisons are $121/64<2$, $529/256>2$ and $2025/1024<2$. The right endpoint is excluded.

| History | Completion cell | Point digit | Uniform digit |
| --- | --- | --- | --- |
| `011` | $[11/8,3/2)$ | 0 | ? |
| `0111` | $[23/16,3/2)$ | 1 | 1 |
| `0110` | $[11/8,23/16)$ | 0 | ? |
| `01100` | $[11/8,45/32)$ | 0 | 0 |

On the input for $\sqrt2-1$, each finite cell straddles $\sqrt2$ and its named left endpoint reads 0. At the limit $\log_2\sqrt2=1/2$ has terminating first digit 1. Admitting the other expansion at equality still leaves opposite digits on either side. Numerical enclosures nevertheless converge. The derivative of $\log_2$ on $[1,2)$ is less than 2, so every reading in the depth-$n$ cell is within $2^{1-n}$ of $1/2$. This boundary calculation is a paper argument.

With cell width $h=2^{-n}$, the native state $(x,h)$ updates to $(x+bh/2,h/2)$. Zeros at `011` keep the residual $\log_2 x-(x-1)$ fixed. A subsequent 1 needs correction $\log_2(23/22)-1/16$ at `011` and $\log_2(89/88)-1/64$ at `01100`. Alice has the depth in this diagnostic. The maintained coordinate criteria characterize point consistency by zero padding. Removing charges on incoming zeros preserves the gate's releases, even though intermediate readings can differ. [Coordinate and release theorems](../../formal/Arithmetic/CoordinateReading.lean) · [Earlier account of who has the scale](https://github.com/Protonk/landfall/blob/ff9841f148698ebdc68d3a2c39417025dbb17bac/EXTENDING-THE-READING.md#who-has-the-scale)

## The preceding mark

The original procedure takes the midpoint of the intersection of the new point cell and the displacement cell translated by the held mark. In units of $1/M$, let $i,j,k$ be the native cell indices for the old point, new point and step. The native readings add, so $j=i+k$ or $j=i+k+1$. With actual held reading $i+t$, the first case gives the interval $[j+t,j+1)$ and the second gives $[j,j+t)$. Both have positive width for $0<t<1$. At the root $t=0$ and the first moving step has $j=k$. Each moving step chooses an interior dyadic mark and each zero holds the mark. Induction on the bits proves the preceding-mark guarantee on paper.

The interior matters. Suppose Dido ties the lower endpoint $14/32$ at input `01100`. After a 1, the five-bit point word `01111` requires an arrival at least $15/32$, while the displacement word `00000` requires it to be strictly below $15/32$. The actual midpoint run tied $59/128$ and can add $5/256$ to reach $123/256$, satisfying both. The original gate comparison and checks of these two tapes are preserved at the reviewed revision. [Endpoints, release and scratch checks](https://github.com/Protonk/landfall/blob/ff9841f148698ebdc68d3a2c39417025dbb17bac/EXTENDING-THE-READING.md#measure-from-the-mark-dido-tied)

## Insertion from a finite record

Fix $M=2^p$ and keep a table of native keys and actual placed offsets. For native $x_i$, find $k_i=\lfloor M\log_2 x_i\rfloor$ by integers and form the normalized power $r_i=x_i^M/2^{k_i}\in[1,2)$. The issued dyadic $q_i$ has offset $t_i=Mq_i-k_i\in[0,1)$. For the new point with key $r$ and index $k$, the exact borrow criterion requires its offset $t$ to satisfy

$$
\max(\{0\}\cup\{t_i:r_i\le r\})\ \le t <
\min(\{1\}\cup\{t_i:r_i>r\}).
$$

For continuation, use one offset for each equal key and require strict growth between distinct keys. The root supplies $r=1,t=0$. At a repeated key, reuse its offset. At a new key, choose the dyadic midpoint between the offsets immediately below and above it, using 1 above the largest key. At each finite stage the strict order leaves a positive gap. This choice passes the displayed test and preserves the strict order for the next insertion. Alice issues $(k+t)/M-q_{\rm held}$, which Dido adds to the current mark. A zero reuses both the key and the cell index, hence issues zero. Alice can keep the table of all issued marks, so the advance works for any subset Dido retains.

The repaired five-bit seed satisfies this stronger invariant. Induction gives a continuation after every further finite sequence from that seed, with the past readings as issued. The seed and the borrow criterion have Lean proofs. The general insertion induction here is a paper proof. [Checked seed](Examples.lean#L69) · [Exact criterion](../../formal/Arithmetic/AffinePower.lean#L18)

## Borel and further reading

The original discussion checked two passages on page images. The owner read that account, and this consolidation carries its verification status forward. Borel’s 1921 code prescribes an action in each of finitely many possible circumstances. His 1912 definition of a calculable number asks, given an integer $n>0$, for a rational within $1/n$ of it. Footnote 1 calls for operations executable in finite time by an unambiguous method. The growing register belongs to this diagnostic. Broader interpretations of the 1905 and 1909 probability papers remain provisional. [1921 note, p. 1304, facsimile on Mazliak’s slide 3](https://edmsa.sciencesconf.org/data/pages/presentationMazliak.pdf#page=3) · [Borel, *Le calcul des intégrales définies*, §II, p. 162](https://www.numdam.org/item/JMPA_1912_6_8__159_0.pdf#page=5)

**Secondary readings**

- Tinne Hoff Kjeldsen follows Borel from the finite list of methods to the win probability for the pair the players choose. [Kjeldsen (2001), §6.1, p. 62](https://web.math.ucsb.edu/~crandall/math201b/vnminimax.pdf#page=24)
- Chris and Thomas Ferguson reconstruct Borel’s *la relance*. Player II knows her own hand and gets a choice to call or fold only after Player I bets. Figure 1 shows exactly where that opportunity occurs. [*On the Borel and von Neumann Poker Models*, §§1–2, fig. 1](https://www.math.ucla.edu/~tom/papers/poker1.pdf#page=4)
- Looking back on the 1909 paper, Paul Lévy distinguishes limits of probabilities of finite-stage events from the probability of an event depending on the whole sequence. [Lévy (1936), ch. I, §1, p. 153](https://www.numdam.org/article/AIHP_1936__6_2_153_0.pdf#page=2)
