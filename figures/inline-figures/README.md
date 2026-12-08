# Five proposed inline figures for *There and Back Again*

These are standalone proposals for the December 7, 51-page manuscript. I would give the first available space to the missed-interval construction in §10.3, the second to the 24 columns in §12.6, and the third to the handoff in §8.3. Each makes a mechanism visible that the reader otherwise has to reconstruct from a sum or a sequence of cuts. The other two connect those later mechanisms to early encounters with a rotation and a carry bracket. The gallery follows the paper's order. [Manuscript PDF](../../paper/THERE-AND-BACK-AGAIN.pdf)

## §2.3 · A near return becomes a small stride

![Two phase circles show the visits at consecutive ticks and at every twelfth tick. A magnified seam separates ticks 612, zero and twelve.](twelfth-tick-orbit.svg)

**Caption.** Each circle uses the same logarithmic phase and the same shaded arc. No visit through tick 12 enters the arc. Following every twelfth tick gives a much smaller clockwise step and puts tick 240 inside. At tick 612 a positive gap still separates the last dot from home.

**Placement.** Page 4, after the unanswered ruler question that closes §2.3. This keeps the pitch prediction, the listening result and the question about Alice’s last mark together. The two scales of motion then fit in one glance. The small gap beside home on the left sets the spacing of every pair of consecutive twelve-tick samples on the right. [§2.3](../../paper/THERE-AND-BACK-AGAIN.md#23-visiting-an-arc)

**Construction.** Eve starts at 1 and multiplies by 3/2, halving products of at least 2. The illustrator places each exact rational result by its logarithm. With $r=3^{12}/2^{19}$, the successive twelve-tick phases on this first circuit are $k\log_2 r$ for $0\le k\le51$. The strict integer-power checks $r^{51}<2<r^{52}$ give 51 gaps of $\log_2r$ and one shorter gap in the *set* of visits. The next sampled arrival, tick 624, lies just beyond home. The arc $[3/8,13/32)$ was chosen for this drawing. Membership uses $2^{12}\le x^{32}<2^{13}$. This is a finite instance of the small-step construction in the checked density argument. [Orbit density](../../formal/Arithmetic/CarryClock.lean#L305)

## §6.2 · The first circle that fits

![Ford circles at one half and two thirds touch the interior circle at three fifths. Adjacent brackets on ticks three, four and five show exactly when a new cut enters.](ford-carry-cut.svg)

**Caption.** A reduced rate $p/q$ has a circle of radius $1/(2q^2)$ resting at $p/q$. Between $1/2$ and $2/3$ the largest circle rests at $3/5$ and touches both neighbors. Its denominator gives the next informative tick. The fifth carry on this tape is zero, so the receiver keeps $[1/2,3/5)$.

**Placement.** Page 9, after §6.2's first paragraph, which ends with the reconstruction rule. The circles turn a minimum-denominator question into a largest-circle question. The timelines beside them show why a real halving at tick four can leave both endpoints exactly in place. [§6.2](../../paper/THERE-AND-BACK-AGAIN.md#62-the-next-informative-question)

**Construction.** The drawing includes all reduced interior fractions with denominator at most 12. Horizontal and vertical distances use the same scale. Squared center distance minus squared sum of radii for $a/b,c/d$ equals $((bc-ad)^2-1)/(b^2d^2)$. Thus the three tangencies can be checked with integers. The paper's denominator bound gives $q\ge2+3$ for *every* interior fraction. On the right the receiver knows the root and tick and accumulates incoming carry bits. It intersects the restrictions $C_n/n\le\theta<(C_n+1)/n$. Open and filled endpoints record its promise of reproducing all the bits heard. The circles illustrate its arithmetic. [Ford, *Fractions*, pp. 587–588](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/ford.pdf#page=3) · [Carry-cell denominator bound and direction](../../formal/Arithmetic/CarryCells.lean)

## §8.3 · A terminal report shared by two heads

![Eight pairs of digit lists agree at termination. Appending the same digit to the original lists gives sixteen distinct four-bit query signatures.](sixteen-continuations.svg)

**Caption.** At public sum $S=5$, the heads $(5)$ and $(4,1)$ both report $4/64$ at termination. Appending 2 to each original head gives $3/64$ and $5/64$. Each of the other seven pairs also separates. Reading down the columns reveals all sixteen possible patterns of answers to the four prefix queries.

**Placement.** Page 14, after the first proof paragraph of Theorem 8.3, before the discussion of a menu of prefix lengths. The shared top dot and its two named branches keep the original heads in view. Reading across the bottom shows how a single collision grows into a four-bit memory requirement. [§8.3](../../paper/THERE-AND-BACK-AGAIN.md#83-find-the-exact-cost-of-the-handoff)

**Construction.** Alice receives one composition of 5. Each of the four gaps may be cut. The program reconstructs the head from each mask and composes $H_a(t)=(2-t)/2^a$ at $t=0$ and at $t=H_2(0)=1/2$. The top and bottom integers scale the resulting readings by $2^{S+1}=64$. Only a fixed-length message survives the handoff. Dido asks for one bit, so equality of two messages must imply equality in every available query row. For $k=1,2,3,4$ the integer bit is $j=6-k$, indexed from zero at the units place. Every bit is independently checked against the parity of the first $k$ gaps. Sixteen distinct columns require four bits even with digit 2 fixed. Sending the four gap choices suffices for both allowed continuations. [First differing gap](../../formal/Arithmetic/Continuation/FirstGap.lean#L180) · [Mask sufficiency](../../formal/Arithmetic/Continuation/Frame.lean#L99)

## §10.3 · Twelve tents on the ruler, two in the payment

![Two rows each have twelve peaks scattered around the turn. Subtracting the first row from the second leaves two signed peaks inside the one shaded gap.](tents-on-a-missed-interval.svg)

**Caption.** Read straight down at any departure phase. Eleven peaks match exactly between the first two rows. The two unmatched peaks leave a gain and a loss inside the missed interval. Alice can change her ruler around the turn and still pay the original piece from every start outside the shading.

**Placement.** Page 18, just below the telescoping equation in the proof of Lemma 10.3, before the paragraph locating the two remaining tents. A reader can see in one subtraction how broadly the *reading* changes and how narrowly Dido could detect that change in a *payment*. [§10.3](../../paper/THERE-AND-BACK-AGAIN.md#103-a-scale-that-dido-can-miss)

**Construction.** Use $\theta=\log_2(3/2)$, $k=12$, $w=12\theta-7$, missed phase interval $(1/5,3/10)$, center $c=1/5+w$, and tent radius $w/2$. The rows are $e(s)$, $e(s+\theta)$ and their difference, all enlarged vertically by the same factor. Here $E(0)=0$. In the first row the peak centers are $c+j\theta$ for $1\le j\le12$ modulo one. In the second, $0\le j\le11$. Index subtraction leaves $+1$ at $j=0$ and $-1$ at $j=12$. Integer powers certify $0.58496<\theta<0.58497$. Rational bounds then certify the order, supports and missed interval. A tent has slope magnitude $1/24$, so the perturbed reading increases at least half as fast as phase. Dido receives two marks and a carry only at a called move, and compares the lifted advance with her saved first piece. [Tented reading and its stride](../../formal/Arithmetic/Recognition/DenseStarts.lean#L201) · [General gap witness](../../formal/Arithmetic/Recognition/DenseStarts.lean#L234)

## §12.6 · Twenty-four columns from one surviving interval

![Inverse seam cuts continue all over the halving circle as the tie interval keeps its edges. The same horizontal span below contains 24 bars of equal limiting height.](twenty-four-columns.svg)

**Caption.** Each dot or diamond is a new inverse cut on the whole halving circle. Eligible G–H–H openings occupy its upper strip, and the pale green part still admits both winners. A diamond changes an edge of that part. Between the cuts at reports 7 and 31, the same openings fill columns 5 through 28, each with limiting share about 11.5%.

**Placement.** Page 27, after the paragraph beginning “Run the backward rule to 31”, before “Can the columns run out of strokes fast enough?” The upper panel shows what keeps changing throughout the plateau. The lower panel turns unchanged membership into an area contributing to the mean. These are limiting shares over eligible rooted openings, so the 11.5% and the seventh row of the seven-row sheet have different denominators. [§12.6](../../paper/THERE-AND-BACK-AGAIN.md#bookmark-tally)

**Construction.** Dido hears one tag per post-halving return. After the third closing, her public word still allows opposite winners exactly while the opening remains in the cell containing the tie. Start the inverse cuts at $v_0=1$ and take $v\mapsto 4v/3$ below $9/8$, otherwise $v\mapsto8v/9$. Cut the native eligible interval $J=[4/3,3/2)$ at each new interior edge and keep the side containing $x_*=(256/13)\log_2(256/243)$. Integer comparisons put the tie strictly between $37/25$ and $149/100$ and classify every edge that moves in this plot. The upper panel plots $\log_2 v_j/\log_2(3/2)$ at depths 3 through 34. The lower bar for additional report $j$ uses the surviving native interval $[l,h)$ **before** that report, at depth $j+2$. Its height is $\log(h/l)/\log((3/2)/(4/3))$. At depths 7–30 the edges are $262144/177147$ and $3/2$. At depth 31 the upper edge drops to $2^{83}/3^{52}$. This exact finite plateau illustrates one contribution to the written proof of the unbounded limiting means. [Finite certificates and paper argument](../../paper/THERE-AND-BACK-AGAIN.md#tally-key)

## Reproduce the figures

Run from the repository root with Python 3.9 or later. The first command writes the five SVGs beside the generator. The second reruns the arithmetic checks and compares the generated bytes with the saved files.

```sh
python3 -B figures/inline-figures/draw.py
python3 -B figures/inline-figures/draw.py --check
```

The generator uses rational data for the walk, cells, head operations and inverse cuts. Ordinary floating point maps these quantities to page coordinates and prints the rounded percentage. Declarations linked above establish the general results indicated in each entry. The illustrative choices of shaded arc, frame size and missed interval belong to this gallery. [Generator](draw.py)
