# Measuring again from an older mark

**Working permission for this diagnostic.** Dido applies Alice’s issued advance to the current mark and records the arrival. She may then choose any identified earlier mark she kept on the same run. She measures from that mark to the committed arrival at the precision announced for the construction. Subtracting these endpoints measures the total of the intervening advances. The point digit `0` she kept about $11/8$ retains its original subject. [Choice after the arrival](#dido-chooses-after-the-arrival) · [Point-answer baseline](POINT-VS-CONTINUATION.md) · [Pre-bit tie in the maintained release](CHASE-HANDOFF.md#follow-one-release-on-input-01)

## Two moves from the same tie

Use five fractional bits, with the lower endpoint included in each cell. Alice keeps the address and depth from the known root, with growing finite integer arithmetic and no additional deadline. Dido keeps the actual dyadic marks and their native point identities. After **each** bit Alice issues an advance, Dido adds it to the preceding mark, and Eve may choose again. The verifier follows the bits and computes reference words from the native ratios. The maintained release stops on the first accepted offer. Here the retained ties remain available across further moves.

| History | Native point | Placed mark | Arrival word | Word from preceding mark | Word from `011` |
| --- | --- | --- | --- | --- | --- |
| `011` | $11/8$ | $59/128$ | `01110` | — | tie |
| `0111` | $23/16$ | $135/256$ | `10000` | `00010` | `00010` |
| `01111`, original midpoint | $47/32$ | $279/512$ | `10001` | `00000` | `00010` |
| `01111`, repaired choice | $47/32$ | $285/512$ | `10001` | `00000` | `00011` |

The original advances $17/256$ and $9/512$ pass the immediate tests against $\log_2(23/22)$ and $\log_2(47/46)$. Their executed sum is $43/512$, with five-bit index $2$. The native total $\log_2((47/32)/(11/8))=\log_2(47/44)$ has index $3$ because $8\cdot44^{32}<47^{32}<16\cdot44^{32}$. A step reading `00000` can contribute to a carry. The original midpoint procedure still meets its one-step obligation at every finite prefix. [One-step induction](EXTENDING-THE-READING.md#measure-from-the-mark-dido-tied)

At the final bit the arrival and immediate-step tests allow $[272/512,286/512)$. Measuring from $59/128$ adds $59/128+[3/32,4/32)=[284/512,300/512)$. The intersection $[284/512,286/512)$ has midpoint $285/512$. Choosing it **when issuing that last advance** gives $15/512$ from `0111` and $49/512$ from `011`. Both earlier marks are the ones already placed. The two rows for `01111` are alternative responses to the same incoming bit.

## Continue from the repaired marks

Suppose Dido retained every arrival as it was placed, including $21/64$ at `01`. For $M=2^p$ write $C(z)=[\lfloor Mz\rfloor/M,(\lfloor Mz\rfloor+1)/M)$. Given a new point $y$ and the retained pairs $(x_i,q_i)$, the complete set of allowable arrivals is

$$
C(\log_2 y)\ \cap\ \bigcap_i\bigl(q_i+C(\log_2(y/x_i))\bigr).
$$

For a moving step in this play Alice chooses its midpoint and sends the difference from her current mark. She can keep her issued readings or reproduce them from her history. A zero holds the mark. Starting with the repaired $285/512$, these are intersections against **all** the ties.

| Next history | Native point | Allowable arrival | Issued mark | Ties setting the lower and upper bounds |
| --- | --- | --- | --- | --- |
| `011111` | $95/64$ | $[9/16,37/64)$ | $73/128$ | root, `01` |
| `0111111` | $191/128$ | $[37/64,75/128)$ | $149/256$ | `01`, `011` |
| `0111101` | $189/128$ | $[143/256,9/16)$ | $287/512$ | `0111`, root |

The first two rows are successive moves. In the third, Eve instead writes `0` at `01111`, Alice holds $285/512$, then Eve writes `1`. At `0111111` the displacement from `01` must reach $8/32$, and the displacement from `011` must stay below $4/32$. Applying those bounds at the two actual ties gives $21/64+8/32=37/64$ and $59/128+4/32=75/128$. Neither bound comes from the most recent mark.

**What must the next placement preserve?** In cell units write $M\log_2 x_i=k_i+\theta_i$ and $Mq_i=k_i+t_i$, with both offsets in $[0,1)$. Write $\theta$ and $t$ for the corresponding offsets of the new reference and placed arrival. Subtraction borrows one cell precisely when the new offset is smaller than the old offset. For every retained tie this requires

$$
t<t_i \quad\Longleftrightarrow\quad \theta<\theta_i .
$$

Equivalently the lower bound on $t$ is the maximum of $0$ and the $t_i$ with $\theta_i\le\theta$. The strict upper bound is the minimum of $1$ and the $t_i$ with $\theta_i>\theta$. A new placement is possible exactly when these bounds leave a positive gap. A past comparison can allow two distinct native offsets to share a placed offset $c$. A later native offset strictly between them would impose both $t\ge c$ and $t<c$. Alice can compare the normalized powers $r_i=x_i^M/2^{k_i}=2^{\theta_i}$ by integer arithmetic.

The repaired ties, in increasing $r_i$ order, are the root, `01`, `011`, `01111`, `0111`. Their placed offsets are $0,1/2,3/4,13/16,7/8$. This gives a continuation **from the issued marks** for every finite sequence of further bits. Reuse the assigned offset for a repeated $r$. For a new $r$, insert a dyadic midpoint between the neighbouring assigned offsets, using $1$ as the upper limit above the largest key. The root supplies the least key and offset. Each insertion keeps the strict ordering, so by induction every later comparison passes. [Checked order of the repaired ties](experiments/retained-reading/Extension.lean)

## A construction from Landfall’s affine logarithm

In a separately initialized run, use $A_p(x)=L(x^M)/M$ from the root, with $p$ fixed. Write $x^M=2^k r$, $1\le r<2$. Landfall’s affine logarithm gives $L(x^M)=k+r-1$. The program for $x=a/2^n$ computes $N=a^M$, its top-bit index $e$, $k=e-nM$ and $r=N/2^e$. The placed mark is the dyadic

$$
A_p(x)=\frac{(k-1)2^e+N}{2^{e+p}}.
$$

After bit $b$ Alice uses the name $(2a+b,n+1)$, so $x'=x+b\,2^{-(n+1)}$. She sends $A_p(x')-A_p(x)$. Adding it to the held $A_p(x)$ gives exactly the next mark. An incoming zero gives advance zero. Consecutive advances telescope from any retained endpoint. At `011` this procedure already places its own mark strictly below $59/128$ in the same five-bit cell. [Affine logarithm and residual in the pinned manuscript](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md?plain=1#L35-L48)

Here the placed offset is $r-1=2^\theta-1$. This strictly increasing function maps $[0,1)$ into $[0,1)$, so every pair has the correct borrow, including equal offsets. Restoring the integer indices gives

$$
\left\lfloor M\bigl(A_p(y)-A_p(x)\bigr)\right\rfloor
=\left\lfloor M\log_2(y/x)\right\rfloor
\qquad(1\le x\le y<2).
$$

Since $A_p(1)=0$, taking $x=1$ also gives every point word at this precision. The placement error is $\log_2 x-A_p(x)=\varepsilon(r-1)/M$. For example $A_1(3/2)=9/16<\log_2(3/2)$ since $3^{16}>2^{25}$. The construction uses potentially very fine dyadic advances. A later, finer native point query can be answered independently. Measuring the placed dyadic at finer precision can expose its residual. Copying a piece into an unrelated join and moving a physical marker each require their own operation. [Finite native queries](EXTENDING-THE-READING.md#what-alice-can-compute-on-request) · [Owner’s working permission](OPEN-QUESTIONS.md#what-may-consume-the-digit-kept-at-011)

## Dido chooses after the arrival

Let $R$ identify the repaired run. When Dido retains a mark, she records $(R,w,x_w,q_w)$. The run and prefix identify the **occurrence**, $x_w$ names its native point, and $q_w$ is the actual placed dyadic from which she can later subtract. At the root and after `0` she records two occurrences of the same held mark. The separately initialized affine run has its own records.

1. At `01111` Dido holds $285/512$. Eve writes `1`, Alice issues $7/512$, and Dido records $73/128$ at `011111`. It reads `10010`. At this point Dido has kept every occurrence from the root through `011111`.
2. Eve writes the next `1`, giving $y=191/128$. Alice takes the midpoint of the allowable arrival interval $[37/64,75/128)$ and issues **one advance**, $149/256-73/128=3/256$. Dido adds it to $73/128$ and records $q'=149/256$ at `0111111`. The arrival again reads `10010`. Alice’s update is complete before Dido names a reference.
3. Seeing the repeated word, Dido chooses `01`, where the marker first moved. Her retained $21/64$ gives $149/256-21/64=65/256$, which reads **`01000`**. The verifier gets the same word for $\log_2(191/160)$ by checking $2^8\,160^{32}\le191^{32}<2^9\,160^{32}$. The measured $65/256$ is also the sum of the five issued advances since `01`, namely $17/128+17/256+15/512+7/512+3/256$.

The measured word belongs to the ordered pair of occurrences `01` to `0111111` on $R$. Dido measures that one displacement. To cover any choice she could make at step 3, Alice’s single advance must work for every row below at the same committed $149/256$. The last column gives both the measured word and the independently computed native word.

| Earlier occurrence on $R$ | Native $x_w$ | Held $q_w$ | Measured $q'-q_w$ | Native ratio $y/x_w$ | Five bits |
| --- | --- | --- | --- | --- | --- |
| root | $1$ | $0$ | $149/256$ | $191/128$ | `10010` |
| `0` | $1$ | $0$ | $149/256$ | $191/128$ | `10010` |
| **`01` (chosen)** | $5/4$ | $21/64$ | $65/256$ | $191/160$ | `01000` |
| `011` | $11/8$ | $59/128$ | $31/256$ | $191/176$ | `00011` |
| `0111` | $23/16$ | $135/256$ | $7/128$ | $191/184$ | `00001` |
| `01111` | $47/32$ | $285/512$ | $13/512$ | $191/188$ | `00000` |
| `011111` | $95/64$ | $73/128$ | $3/256$ | $191/190$ | `00000` |

**This gives a satisfactory local account of extending the same numerical construction.** Dido witnesses the addition to the preceding mark. Her later choice identifies the start of a particular sequence of those additions, and the committed arrival fixes its end. An isolated correct point word leaves that history undetermined. The repaired procedure chooses an arrival compatible with *every* saved tie, so its insertion argument covers a choice based on what Dido sees. The affine-power procedure has the same guarantee from its own marks by the all-pairs theorem, even with a nonzero placement error. The working permission and this conclusion concern measurement on one run at its fixed precision.

## Verification

The two-step repair and affine-power investigation started at `d47ec88ff5ccc1bf2568d9dab39c5c219f109adc` on the discussion branch. Its verified `main` base is `ee703a7e57e7767ccd567e2ee9df40e9552ac655`. The owner supplied the two-step witness, its repair, and the affine-power argument. The maintained rational squaring reader supplies an independent reference. [Maintained ratio theorem](formal/Arithmetic/RatioRecord.lean#L96)

The scratch theorems `older_tie_trace`, `retained_windows` and `repaired_order` check the midpoint, its repair, the further histories and the ordering of the repaired ties. `matching_difference_iff` and `all_pairs` prove the comparison criterion and affine-power identity. `mark_eq_reading` and `mark_displacement` connect the executable dyadic program to that proof. `native_step`, `apply_advance` and `advance_zero` check its bit update. The insertion induction from the repaired ties is a paper argument. [Trace source](experiments/retained-reading/Extension.lean) · [Affine-power proof and executable](experiments/retained-reading/AffinePower.lean)

For the play with a choice after commitment, the branch was read at `c1e2a9406a1780e8a03aac778bdc5c6c59376f65`, with the same verified `main` base. The new scratch theorem `choice_after_arrival` computes the issued advance, applies it, and then selects the old occurrence from the observed word comparison. It checks the chosen result and the native comparison for every earlier depth on this tape. [Checked late choice](experiments/retained-reading/Extension.lean#L185)

Both scratch modules compiled with warnings treated as errors against the base’s built imports and passed kernel replay. The executable matched the squaring reader on all 2,080 pairs $x\le y$ at depth six for each $p=1,\ldots,6$, including the diagonal, for 12,480 comparisons. To check the proofs and run the grid after the maintained build, use the following commands from `formal/`. [Build instructions](README.md#reproduce-the-lean-passes)

```sh
lake env lean ../experiments/retained-reading/Extension.lean
lake env lean --run ../experiments/retained-reading/AffinePower.lean
```
