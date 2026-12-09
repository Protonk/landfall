# What a Return Remembers: Continued Fractions and Logarithmic Rigidity on the Circle

**Abstract.** Listen to Eve’s $3/2$ walk only when she halves. In logarithmic coordinates the walk from one halving to the next is itself a rotation. Reversing its orientation gives the stride left after removing the first continued-fraction digit. Suppose Alice sees a head of positive digits of known sum $S$. Before erasing them she must leave enough information for Dido to ask for any bit of the stopped value on Minkowski’s question-mark scale, or of its value after appending the digit 2. The minimum fixed message length is $S-1$ bits. If Dido already knows the stopped value, the parity of the number of digits suffices. Back on the circle, a peg reset at each arrival lets Dido certify the individual payments on alternate returns. Their dense departures force any rooted nondecreasing ruler that passes every check to be logarithmic. Later halving reports also decide at which of two earlier halving marks the affine and logarithmic readings differ more.

> “It’s a poor sort of memory that only works backwards,” the Queen remarked.\
> — Lewis Carroll, [*Through the Looking-Glass*, chapter V](https://www.gutenberg.org/files/12/12-h/12-h.htm#chap05)

## 1. Perform one Gauss step by listening

Start Eve at 1. Multiply by $3/2$ on every tick and halve the product whenever it reaches or exceeds 2. Join at the first halving and listen only at subsequent halving arrivals. At each closing Eve reports **G** if one multiplication has elapsed since the opening halving, **H** if one silent multiplication intervened before the closing one. Let $\theta=\log_2(3/2)$. You know the rotation $s\mapsto\{s+\theta\}$ in phase $s=\log_2 x$. What angle do you hear?

A halving lands in $[1,3/2)$, so the opening phase belongs to $[0,\theta)$. From $x\ge4/3$ one multiplication and a halving give $3x/4$. From $x<4/3$ the first multiplication stays below 2 and the second returns to $9x/8$. In units $u=s/\theta$, H adds $2-1/\theta$ and G adds $1-1/\theta$. They are the same rotation modulo one. Since $1/2<\theta<1$,

$$
u'=\{u+\alpha\},\qquad \alpha=2-1/\theta=1-\mathcal G(\theta),
\qquad \mathcal G(t)=\{1/t\}.
$$

G crosses the seam at $u=\log_2(4/3)/\theta=1-\alpha$. The Gauss step removes a digit from the **stride**. The return advances the **opening phase** by the negative of that new stride modulo one. Reversing the orientation of the opening circle gives the positive Gauss tail. Eve makes exactly this tape with rational products, comparisons and halvings.

Alice marks the labels in increasing order on a rim of one turn. Lower one of her marks. On $9/8\to27/16\to81/64$, keep the endpoints fixed and read the middle low by $d$. The payments in turns become $\theta-d,\theta+d$, counting one wrap on the second. One installation does this throughout the experiment. Read $f(x)=\log_2 h(x)$ with $h(x)=x$ through $3/2$ and $h(x)=3/2+2(x-3/2)^2$ above. The substitution $h$ increases strictly from 1 to 2 and sends $27/16$ to $201/128$. Here $d=\log_2(72/67)$. Every halving lands below the bend. In a sum of lifted payments, the interior readings cancel and Eve supplies the same wrap count to either ruler. Hence **every** comparison between halving endpoints gives the logarithmic total. Lean checks this counterexample.

**Recognition theorem.** Fix $1<m<2$ with irrational $\log_2 m$. Alice fixes a nondecreasing $f:[1,2)\to[0,1]$ with $f(1)=0$. Dido saves its first payment $f(m)$. On a checked move she gets both marks and one turn of credit if Eve halved. The logarithm is the unique such ruler paying its saved piece on every checked move if and only if the departures of those moves are dense in $[1,2)$. The endpoint comparison above added two payments before testing either. (§4, Lean and Rocq.)

### Dramatis personae

**Eve**, the walker heard at halvings. A G or an H tells how many multiplications she took to return. When she calls alternate returns, she flips her toggle at the opening.

**Alice**, the maker of the marked rim. She keeps one scale throughout a play. In the continued-fraction game she sees the whole head and writes a record before giving up the digits.

**Dido**, a listener who can name two halvings and keep listening to compare their errors. At the handoff she chooses a continuation and a bit to ask for after Alice has written. On a called return she gets the endpoint marks and one bit saying whether every move reached its peg.

## 2. Undo the Gauss step

Given the first quotient $a$ and the remaining tail $v$, the original stride was $F_a(v)=1/(a+v)$. A head $h=(a_1,\ldots,a_k)$ is thus a function $F_h=F_{a_1}\circ\cdots\circ F_{a_k}$. At $v=0$ the heads $(2)$ and $(1,1)$ both give $1/2$. Putting back the same tail $1/2$ gives two answers.

$$
F_2(1/2)=\frac1{2+1/2}=\frac25,\qquad
F_1(F_1(1/2))=\frac1{1+1/(1+1/2)}=\frac35 .
$$

In Hermann Minkowski's question-mark coordinate $Q$, the two functions are straight lines. To see their slopes, pair the Stern–Brocot subdivision of $[0/1,1/1]$ by mediants with the subdivision of $[0,1]$ by midpoints, matching the children in increasing order. After $n$ splits along any path, neighboring denominators $b,d$ have $b+d\ge n+2$ since each split replaces one by their sum. Their determinant stays one. Hence the cell width $1/(bd)\le1/(n+1)$ tends to zero, as does its partner's width $2^{-n}$. The nested intervals specify $Q$ everywhere, with both paths at a shared endpoint giving the same value.

On numerator-denominator pairs, $M(v)=v/(1+v)$ and $F_1(v)$ send $(p,q)$ respectively to $(p,p+q)$ and $(q,p+q)$. Both preserve addition of pairs. Hence they carry every subsequent mediant split into the left and right subtrees respectively. The right subtree is read backwards, since $F_1$ interchanges the order of the endpoints. Their dyadic actions are $t/2$ and $1-t/2$. From $F_a=M^{a-1}\circ F_1$ we get, with $t=Q(v)$,

$$
H_a(t)=\frac{2-t}{2^a},\qquad
H_2(t)=\frac12-\frac t4,\qquad
H_1(H_1(t))=\frac12+\frac t4 .
$$

In particular $Q(1/2)=1/2$ and the new readings are $3/8$ and $5/8$. Lean checks the conjugacy with the tail free throughout $[0,1]$. Given the branch value $y=H_a(t)$, inversion recovers $t=2-2^a y$, the accelerated binary map described alongside the Gauss map by Bettin, Drappeau and Spiegelhofer. [Minkowski, plate, fig. 7](https://jordanbell.info/gs/Minkowski/Doppeltafel.pdf#page=3) · [Panti, §1](https://arxiv.org/pdf/0705.0584#page=1) · [Bettin, Drappeau and Spiegelhofer, §2.2](https://arxiv.org/pdf/1704.05253#page=6)

Try a tail of $v=1/3$ with a pencil. Split the left Stern–Brocot cell $[0/1,1/2]$ at its mediant and its partner $[0,1/2]$ at its midpoint. What goes into each pair of head functions? The mediant gives $v=1/3$ for the ordinary divisions, so the two heads give $3/7$ and $4/7$. The midpoint gives $t=Q(1/3)=1/4$ for the straight lines, so the same two answers read $7/16$ and $9/16$ on the question-mark scale.

Why keep both spellings of $1/2$? A canonical expansion identifies the rational perfectly. Choosing that expansion after the fact cannot tell us which divisions have already taken place. Lay out a $5\times2$ rectangle and strip off two squares of side 2. Beside it lay a $5\times3$ rectangle and strip off one square of side 3, then one of side 2. Cover what remains in each. The recorded quotients are $(2)$ and $(1,1)$. Uncover the strips. Both measure $2\times1$. Reconstructing the first rectangle from that remainder ratio takes one inversion. Reconstructing the second takes two. Increasing the ratio decreases the first answer and increases the second. The common value at zero has forgotten which way the next interval faces.

## 3. Stop before hearing the question

Give Alice the multiplication ticks for a moment. From the root the cumulative halving count is $C_n=\lfloor n\theta\rfloor$, since $x_n=2^{n\theta-C_n}$ lies in $[1,2)$. Hide the stride, retaining the promise of irrationality. On Eve's first five ticks the carries read **01010**. Here are the constraints on a candidate stride $z$ obtained by intersecting $C_n\le nz<C_n+1$.

| Tick | Carry | Count | Surviving interval | Refinement |
| ---: | :---: | ---: | :---: | :---: |
| 1 | 0 | 0 | $[0,1)$ | |
| 2 | 1 | 1 | $[1/2,1)$ | 1 |
| 3 | 0 | 1 | $[1/2,2/3)$ | 0 |
| 4 | 1 | 2 | $[1/2,2/3)$ | |
| 5 | 0 | 2 | $[1/2,3/5)$ | 0 |

Each new edge is the mediant of the preceding endpoints. In a determinant-one cell $a/b<c/d$, an interior fraction $p/q$ has $q=d(bp-aq)+b(cq-dp)\ge b+d$, with equality first at the mediant. No earlier grid can cut this cell. At tick $b+d$ the new count selects its left or right child. Thus **100** records the three informative cuts, equivalently the first three binary places of $Q(\theta)$. Tick four made a sound and wrote no letter.

A digit $a$ prefixes $a-1$ zeros, then a one, and complements the unread binary tail. This follows by writing $H_a(t)=2^{-a}(1+(1-t))$ for the irrational input. Prepend a single implicit zero to the whole word. Its successive runs now have lengths $a_1,a_2,a_3,\ldots$ in the ordinary continued fraction. Watch **0** turn into **01** at tick two. Only when the 1 arrives is the initial zero-run closed, giving $a_1=1$. Tick three makes **010**, closing the one-run at $a_2=1$. Tick five makes **0100**. The third run could continue. Indeed its complete quotient is $(1-z)/(2z-1)$, which crosses 3 at $4/7$ inside the cell. Irrational candidates on either side near that point still fit the five ticks. The three letters certify exactly two digits. (Lean checks the carry receiver and its digit-closing tick.)

**The late question.** Now give Alice a completed *head*, with its future input still to be chosen. Use a public sum $S\ge1$. Every ordered list $h$ of positive digits of sum $S$ is legal, including lists ending in 1. Alice sees the list and writes a record of exactly $b$ bits. Remove the list. Dido can now specify $e=0$ for an empty continuation or $e=1$ for appending the single digit 2, and a bit index $j$. The receiver has the public frame, the record and that query. Write $H_h$ for the composition in head order. The required answer is bit $j$, counted from the least significant end, of

$$
K_e(h)=2^{S+1}H_h(e/2).
$$

Indeed the two terminal tail readings are $0$ and $H_2(0)=1/2$. The slope of $H_h$ is $\pm2^{-S}$ and its intercept is a multiple of $2^{-S}$, so the scale makes both outputs integers. The index has $\lfloor\log_2(S+1)\rfloor+1$ binary wires, sufficient to name bits $0$ through $S+1$. Higher represented indices read zero.

**Exact cost (Lean and Rocq).** There are $S-1$ gaps in a row of $S$ counters. Put a cut after each digit except the last. The cut mask and the list determine each other, so $S-1$ bits suffice. To see why every bit can matter, fix the continuation to digit 2. In the binary expansion of $H_h(1/2)$ place $k$, for $1\le k<S$, is the parity of the cuts in gaps 1 through $k$. Indeed the prefix-and-complement rule begins in state zero and switches before writing the place at each cumulative digit sum. The final digit 2 puts a switch at $S+2$, beyond every place we use. Either spelling of this dyadic number agrees through the queried prefix (its scaled integer $K_1$ is odd). Place $k$ becomes integer bit $j=S+1-k$.

Suppose two different masks get the same record. Find the first differing gap $k$. The preceding parities agree, so the two answers at $j=S+1-k$ are opposite. The challenger who found this query could see both lists. The receiver gets the *same* query in each trial. For $(2)$ and $(1,1)$ it is bit 2 of 3 and 5. Some such query separates every pair, forcing $2^b\ge2^{S-1}$. The price is exactly $S-1$.

If Dido fixes the appended digit 2 and announces a menu of $t$ distinct lengths in $\{1,\ldots,S-1\}$ before commitment, the price is exactly $t$ bits (Lean). She chooses the actual length afterwards. Send the parities at the menu lengths. To realize any of the $2^t$ patterns, extend it arbitrarily to the other prefix lengths, put zero at length zero, and take successive XORs to get the cuts. Two distinct patterns sharing a record disagree on one allowed question. These prices measure memory across the loss of access to a head, with unrestricted calculation on either side. The lower bound ranges over the specified input lists. Eve's one fixed irrational stride supplies a particular digit stream. The distinguishing query plays the part of a common suffix in Myhill and Nerode's distinguishability test. [Rabin and Scott, Theorem 2](https://www.cs.cmu.edu/~cdm/resources/RabinScott1959.pdf#page=5)

Now give Dido the exact stopped integer $K_0$ before Alice sends her message, and restore both selectors. If $h$ has $m$ completed divisions, its slope is $(-1)^m2^{-S}$. Moving the tail from 0 to $1/2$ therefore gives $K_1-K_0=2^{S+1}(-1)^m2^{-S}/2=(-1)^m$. For every $S\ge2$, the heads $(S)$ and $(S-1,1)$ both have $K_0=4$. Appending 2 gives 3 and 5 respectively, so asking for bit 2 forces Alice to distinguish the two heads. Sending division parity suffices for every bit of either integer. The exact additional price is one bit, falling to zero if Dido already witnessed that parity. At $S=1$ the sole head $(1)$ costs zero even with the frame alone. For a fixed encoder, a decoder exists exactly when any heads sharing both Dido’s prior observation and Alice’s message agree on every late query. Lean and Rocq check the criterion and the prices. [Lean](https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/Continuation/CompleteRecord.lean#L113) · [Rocq](https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/rocq/continuation/CompleteRecord.v#L93)

Sometimes one number is enough. After twelve ticks of this walk the cell is $[7/12,3/5)$. Its exact midpoint is $71/120$. Changing the numerator by one in each direction and reducing gives $70/120=7/12$ and $72/120=3/5$. In general the midpoint of determinant-one neighbors is $(ad+bc)/(2bd)$. Its odd numerator $2ad+1=2bc-1$ is coprime to $b$ and $d$, so the displayed denominator survives reduction. Subtracting or adding one recovers the endpoints by the same rule. With tick 12 also public the receiver can resume at the mediant tick $12+5=17$. (Lean checks decoding and resumption.)

Take the test back to the circle. Can two histories give the receiver the same record while requiring opposite answers? On the H return from $9/8$ to $81/64$, give Dido the saved piece, both endpoint readings and the tag. These agree for the logarithm and the bend of §1, down to the one wrap credited by H. Now ask whether the move into the silent $27/16$ paid the saved piece. The logarithm says yes and the bend says no. Which sets of individual comparisons would rule out *every* rival?

## 4. Where must a checked move start?

Alice commits once to a reading $f:[1,2)\to[0,1]$ in native increasing order, allowing equal readings, with $f(1)=0$. Eve starts at $x_0=1$ and uses a fixed multiplier $1<m<2$. Let $c_n$ be 1 if $mx_n\ge2$ and 0 otherwise, and put $x_{n+1}=mx_n/2^{c_n}$. Dido saves the length of the first piece $\rho=f(m)-f(1)$. On a checked multiplication she sees the departure and arrival marks and gets the true wrap credit. Success at $n$ means

$$
f(x_{n+1})-f(x_n)+c_n=\rho .
$$

The wrap follows Eve's crossing even when equal readings make it invisible on Alice's scale. Fix any set $A$ of checked indices and write $\theta=\log_2 m$. The logarithm passes for every $A$. We prove the recognition theorem of §1 for irrational $\theta$. Lean and Rocq check the equivalence. The following forcing argument uses the right limits of a committed scale, as in the Rocq proof.

**Dense departures.** Lift the reading to the real line by

$$
F(t)=\lfloor t\rfloor+f(2^{\{t\}}).
$$

The range restriction orders the values across each seam. Thus $F$ is nondecreasing, $F(t+1)=F(t)+1$, and $F(t)-t$ is bounded. At each checked departure phase $s=\log_2 x_n$ the wrap credit is precisely the integer part gained by $s+\theta$. Consequently $F(s+\theta)=F(s)+\rho$, also at all integer translates of $s$. Dense departures give a dense set of these lifts.

Approach any $t$ *from above* by checked lifts. Their translates by $\theta$ approach $t+\theta$ from above too. The right limit $F_+(t)=\inf_{v>t}F(v)$ therefore satisfies

$$
F_+(t+\theta)=F_+(t)+\rho
$$

everywhere. Iterate $n$ times. The bounded difference $F_+(t+n\theta)-(t+n\theta)$ equals $F_+(t)-t+n(\rho-\theta)$, forcing $\rho=\theta$. Now $E(t)=F_+(t)-t$ is periodic with period one and invariant under translation by $\theta$. It is right-continuous, since right limits of a monotone function are right-continuous. Every orbit of $\theta$ approaches any target from the right modulo one. Hence $E$ takes one constant value $C$.

There is still an assigned mark to recover. At any $t$, even one where Alice might have placed a jump, order gives $F_+(t-\varepsilon)\le F(t)\le F_+(t)$ for every $\varepsilon>0$. Both bounds tend to $t+C$. Thus the assigned value is $t+C$. The assigned root gives $C=0$. This proves $f(x)=\log_2 x$ throughout the binade, including labels which Eve never visits.

**A gap in the departures.** Choose an open interval $(a,b)$ strictly inside $(0,1)$ missed by the checked phases, shrinking a missed arc if necessary. Try changing the reading only inside this interval. A checked departure outside could *land* inside. Its change of reading would then show up in the payment. What must be confined to the gap is the error of a move. For a periodic perturbation $e$ of the lifted reading that error is $e(s+\theta)-e(s)$.

Use an almost-return of the stride. Choose $k\ge1$ with $0<w=\{k\theta\}<(b-a)/4$ and set $c=a+w$, $r=w/2$. Put a triangular tent $\tau$ on the unit circle, supported within distance $r$ of $c$, of height $r/(2k)$ at $c$ and linear on both sides down to zero. Sum the copies of the tent carried to the next $k$ positions and normalize at the root.

$$
B(s)=\sum_{j=1}^k\tau(s-j\theta),\qquad e(s)=B(s)-B(0).
$$

At a departure where the reading is changed, the arrival can now inherit the very same change. Write the two sums side by side. The copy numbered $j$ in $B(s)$ cancels copy $j+1$ in $B(s+\theta)$ through $j=k-1$. The entire change in payment is

$$
e(s+\theta)-e(s)=\tau(s)-\tau(s-k\theta).
$$

![Eleven of twelve peaks cancel when one row of tents is shifted a stride. The two remaining peaks point in opposite directions inside the shaded gap.](figures/tents-on-a-missed-interval.svg)

Adam's drawing takes $k=12$ on the $3/2$ walk. In general the surviving centers $c,c+w$ lie in the gap with both supports inside it. At $c$ the difference is positive. Outside the gap it vanishes, in particular at the root, so the first piece is still $\theta$.

Finally, adding these tents could in principle wreck the order. Each has Lipschitz constant $1/(2k)$, so their sum has constant at most $1/2$ even where they overlap. Thus $s+e(s)$ gains at least $(v-s)/2$ between $s<v$. It takes 0 and 1 at the seams. Reading $f(x)=\log_2 x+e(\log_2 x)$ installs one strictly increasing, nonlogarithmic rival that passes *all* checked moves. This proves necessity.

## 5. Reopen the return

Go back to $m=3/2$. At a witnessed halving Eve calls or skips the return *about to begin*, then flips a toggle. Start the toggle either way. In the opening coordinate of §1 the called points take steps of $2\alpha$. The stride $\theta$ is irrational because $(3/2)^q=2^p$ for integers $q>0,p>0$ would equate a power of 3 to a power of 2. Hence $2\alpha=4-2/\theta$ is irrational too. The called openings are dense in $[1,3/2)$ in native coordinates. Those in $[1,4/3)$ open H returns. At the silent arrival the next move departs from $3x/2$, so these *second* departures are dense in $[3/2,2)$. Together the two sets meet every open subinterval of the binade. One scheduling bit has covered enough ground. The call selects a return for Dido. Even with its endpoint readings and tag at closure she still faces the two rulers of §3.

Take a rim of 24 notches. Open at 4 with a saved piece of 14. On the first move the marker strikes the peg at 18 and continues to 19. There is a second move, finishing at lifted 32. From where would you measure a second piece? Reset at the strike and the second peg stands at 32. Both pegs have been reached, and the total is $32-4=28$. Yet the moves paid 15 and 13. Hold the first arrival at 19 and measure from there. The second peg is now at 33. This time the short move falls one notch shy.

Give a controller a **private arrival signal** after every multiplication on a called return. The marker sweeps forward on the lift and the sender holds the arrival until the controller acknowledges it. This timing follows Jens Sparsø's account of holding data until acknowledgement. Here the held datum is the marker and endpoint contact counts. [Sparsø, §2.1.1](https://backend.orbit.dtu.dk/ws/files/424861944/JSPA-async-book-2020-PDF.pdf#page=27)

For each move the controller arms a peg one saved piece ahead of the actual departure, registers a strike strictly after departure up to and including arrival, and folds the result into a running conjunction. At a silent arrival it clears the strike latch and rearms from the held mark before releasing it. At the closing halving it sends one public bit, **all reached**. Dido gets the saved piece, the two endpoint readings, the G/H tag and this bit. Alice's scale stays fixed throughout.

For $0<\rho<1$, the first lifted copy of that peg strictly after a departure $z$ is $z+\rho$. Reaching it on a forward sweep gives a constituent payment at least $\rho$, with equality credited at the endpoint. For the admissible boundary pieces $\rho=0,1$ a strike still implies the lower bound (at 1 the first eligible copy is a full turn away). Dido counts one wrap per return. She compares closing minus opening reading plus one with $\ell\rho$, where $\ell=1$ on G and $\ell=2$ on H. Call the return **settled** when the comparison is exact and the bit is true. Write the payments as $p_i$. Each $p_i-\rho$ is nonnegative and their sum is zero. Every constituent has therefore paid exactly $\rho$.

If every alternate call settles, §4 now applies to the covered individual moves. The first piece is $\log_2(3/2)$ and the installed reading is logarithmic everywhere. Conversely, the logarithmic reading reaches each peg exactly and settles every call. Lean checks the settlement implication and recognition on this schedule. The caller needs a halving signal and the toggle. Only the controller needs the silent multiplication tick to rearm. Setting a peg at exactly the saved distance and detecting contact are the controller's measurement primitives. Dido needs exact comparison of lengths and the credited wrap. Eve can generate the walk rationally, and the caller, controller and Dido can perform their tests without evaluating a logarithm. For a simple closed plane curve of perimeter $L$, Dido's isoperimetric inequality bounds the enclosed area by $L^2/(4\pi)$, with equality only on a circle. Traversing that rim by a different schedule preserves both quantities. Equal pace per multiplication took a measurement at an arrival.

## 6. Two earlier marks and the next report

Remove the controller. Dido joins the rooted $3/2$ walk at a witnessed halving. She knows the rule and hears successive G/H tags from there. She keeps a name for the opening and gives a distinct name to a later halving when it occurs. The names point back into her own record. Neither a coordinate nor an elapsed tick from the root comes with them.

There is another ruler on this same binade. For a positive normal binary floating-point number $2^e x$, $1\le x<2$, the fraction field on $p$ fraction bits is the integer $2^p(x-1)$. With exponent bias $B$, the unsigned word is $I=2^p(e+B)+2^p(x-1)$. It therefore reads $(I-2^pB)/2^p=e+(x-1)$. The fraction field thus lays down equally spaced native marks. Interpolating them affinely gives the reading $x-1$. Mike Day uses this pseudolog as the coarse logarithm for reciprocal square root. Following Day and Jerome Coonen's account of the word, compare the rulers at Dido's two marks by their one-binade error

$$
D(x)=\log_2 x-(x-1).
$$

Concavity makes this nonnegative. Which occurrence has the larger error? [Day, §3](https://arxiv.org/pdf/2307.15600v1#page=3) · [Coonen, pp. 2–3](https://0x5f37642f.com/documents/CoonenFunParts.pdf#page=2)

Listen for H followed by G. Let $x$ be the opening of H. When G closes, Dido knows that H landed at $9x/8\ge4/3$, so $x/2\ge16/27$. On H's silent multiplication the native reading gained $x/2$ and the logarithmic reading gained $\theta$. Since $3^{17}<2^{27}$ gives $\theta<10/17<16/27$, Day's error fell on that silent move. Dido can sign this inequality from the two tags alone. [Lean proof for every HG](https://github.com/Protonk/landfall/blob/fade4bcff39cc64532df28ab687ce765f6151389/formal/Arithmetic/DayComparison.lean#L126)

Give two listeners the receipt for that same H: Alice's saved piece $\rho$, both endpoint readings and the tag. One listener must total the payments. The other must say whether each paid exactly $\rho$. For the verifier, take ticks 4 through 6, $81/64\to243/128\to729/512$, with G closing at tick 7. Try both rulers of §1. Their receipts agree and the first listener writes $2\rho$, including the closing wrap. The logarithm paid $(\rho,\rho)$. The bend sent the silent label to $14889/8192$ inside the logarithm, so it paid $(\rho-d,\rho+d)$ for $d=\log_2(5184/4963)>0$. Dido hears HG on both rulers. Every later tag comes from that same walk. The verifier uses the silent mark at tick 5 to exhibit the unequal payments. [Lean check of the two receipts and four payments](https://github.com/Protonk/landfall/blob/fade4bcff39cc64532df28ab687ce765f6151389/clients/optimal-recovery/DidosNumber.lean#L106)

Replay that occurrence with the controller from §5. This time Eve calls the return at its opening, before either payment. At each actual arrival the controller counts endpoint contact before clearing the latch and rearming from the held mark. On the logarithmic ruler both pegs were reached. Together with the exact total, those two lower bounds force both payments to equal $\rho$. On the bent ruler the first peg was missed, so its bit is false. The listeners get the conjunction at H's closing. The later G settles the question about Day's error on either installation.

**Freeze the pair.** Give the first position the unknown value $x$. Dido can carry the rational factor $a$ such that the current position is $ax$. Start at $a=1$ and multiply by $3/4$ on G and $9/8$ on H. Each tag restricts the original opening by $1\le ax<3/2$. This restriction captures the tag exactly because only the update prescribed in §1 lands in the band from the preceding position. When she selects the second mark, freeze $b=a$. The pair is now $x,bx$, however much further she listens. Its distance in native labels is $d=|1-b|x$. Its distance in logarithmic phase is the fixed $\lambda=\log_2(\max(b,1/b))$. The error at the larger coordinate minus the error at the smaller is $\lambda-d$. Which name denotes the larger coordinate is known from $b$.

Work with **G–H–H**, selecting at the third closing. A G narrows the original $x$ to $[4/3,3/2)$ and lands in $[1,9/8)$. H must follow, sending the marker into $[9/8,81/64)$, still below $4/3$. Hence the third tag is also H. Now $b=(3/4)(9/8)^2=243/256$. The first bookmark wins just when

$$
D(x)-D(bx)=\log_2(256/243)-13x/256>0 .
$$

Dido saves a bound on the first term. For a rational $r>1$ she can compare $\log_2 r$ to $p/q$ by testing $r^q$ against $2^p$ with integers after clearing denominators. Eight bisections, or the single certificate $2^{19}243^{256}<256^{256}<2^{20}243^{256}$, give

$$
19/256 < \lambda < 20/256 .
$$

Does the overlapping native interval $[13/192,39/512)$ really leave her a choice? An overlap of estimates alone would prove little. Give a verifier the root clock and try these two openings, counting the first multiplication as tick 1.

| Tick $n$ | Halvings | Opening $x_n$ | Reports | Native span $13x_n/256$ |
| ---: | ---: | :---: | :---: | :---: |
| 11 | 6 | $3^{11}/2^{17}$ | G–H–H | $<1/14$ |
| 42 | 24 | $3^{42}/2^{66}$ | G–H–H | $>7/93$ |

For reproduction, divide $(3/2)^n$ by the power of two bringing it into $[1,2)$. Both entries are in $[4/3,3/2)$, and their preceding normalized positions are $4x_n/3$, verifying halving arrivals. The last column is integer cross-multiplication. Now $2\cdot243^{14}<256^{14}$ and $256^{93}<2^7\,243^{93}$ put $\lambda$ strictly between $1/14$ and $7/93$. The opening wins at tick 11 and the third closing wins at tick 42. Dido receives the same three tags and the same two names, “opening” and “third closing,” on both trials. The tick labels belong to the verifier. (Lean and Rocq check both rooted histories.)

Suppose Dido next hears H, as at tick 11's opening. The running factor becomes $a=2187/2048$ and $ax<3/2$ forces $x<1024/729$. Keep the *old* factor $b$ for the selected pair. Its native span now satisfies

$$
13x/256<52/729<19/256<\lambda .
$$

The first name wins. The saved lower edge alone answered the question. Lean and Rocq check the fourth report with the saved bound, and both prove finite-prefix soundness for their receivers.

**Every actual pair finishes.** The normalized opening phase follows the irrational rotation by $\alpha$. Future arrivals $ax$ therefore approach 1 from above and $3/2$ from below in native coordinates. Intersect the intervals $[1/a,3/(2a))$ from all tags so far. The visits near 1 push the retained lower bound up to $x$, and visits near $3/2$ push the upper bound down to $x$. The two selected coordinates are distinct, since revisiting a position after positive time would make an integer multiple of $\theta$ integral. They are rational, so $d$ is rational. Their ordered ratio is a rational strictly between 1 and 2, say $r$. A rational logarithm would give $r^q=2^p$ for integers $p,q>0$. All prime valuations of $r$ except that of 2 would vanish, making $r$ an integral power of 2. Thus $d\ne\lambda$. One more power bisection per new tag, starting with eight at selection, makes the log enclosure shrink too. These bounds eventually separate the spans. Every compatible rooted trial sharing that word and selection has to give the same winner. Lean proves pointwise termination. Its finite bound on the number of reports can depend on the actual pair.

**The first report at which the tags decide.** Fix selection at the G–H–H closing from now on. Each eligible opening gets one vote, in its order of occurrence among actual halvings from the root. Let $T$ be the least number of *additional* reports after selection for which all rooted openings with the observed word agree on the winner. This can be earlier than the report where a receiver following a fixed bisection schedule announces a result.

**No common deadline (paper corollary).** On the eligible interval there is one tie in native coordinates,

$$
x_*=(256/13)\log_2(256/243).
$$

It is strictly interior by the two rooted trials and irrational by the ratio argument. After a common prefix the next tag tests $ax$ against $4/3$ with a known positive rational $a$. Each cut is therefore rational in native coordinates. Intersecting the successive constraints gives a half-open interval for each observed word. Follow the tags of the hypothetical tie for as many steps as you please. The tie remains strictly inside its interval. Density puts *actual* rooted openings on both sides in that very interval. They meet the proposed deadline with identical words and opposite winners. As soon as an opening's word departs from the tie's word, the separating cut puts its entire interval on one winning side. Dido can recognize this first decisive word herself. For either rational edge $r/s$ of the retained interval, $r/s<x_*$ exactly when $2^{13r}243^{256s}<256^{256s}$. As soon as both edges lie on the same side she can name the winner.

Keep the bookmarks fixed at the opening and the third closing. With **GHH**, the two rooted trials above force every sound receiver to wait. With **GHHGHHH**, Dido can already name the opening. The seven tags alone give the native opening interval $[1024/729,262144/177147)$ by the factor updates above. Every opening in it satisfies

$$
d < \frac{13}{256}\frac{262144}{177147} < \frac{23}{306} < \lambda ,
$$

where the last comparison is $2^{23}243^{306}<256^{306}$. On the very same word the receiver’s depth-twelve log cell begins at $307/4096$, strictly inside its native span enclosure. It still returns *undecided*. Soundness permits that wait. The sharper power comparison already excludes a closing win for every compatible rooted opening. For the verifier, the halving into tick 6 realizes the word. Dido used only the tags and the names of the marks. Lean checks both waits and the seven-report winner. We stop charging an opening as soon as its tags settle the question. [Three-report obstruction](https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/clients/return/TagAgreement.lean#L78) · [Seven-report witness](https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/clients/return/TagAgreement.lean#L45)

**Mean wait (paper theorem).** Long waits could have such small frequencies that their mean stays finite. To compute the frequencies, return to $u=\log_2 x/\theta$ and the angle $\alpha$ of §1. G crosses the seam of this rotation, and G alone already entails the next two H's. The eligible interval is $J=[1-\alpha,1)$. Through report $j$ the total number of G's is $\lfloor u+j\alpha\rfloor$. A word of length $m$ fixes all these counts for $1\le j\le m$, and successive differences recover the word. Thus its cells are the gaps between the cuts $0,-\alpha,\ldots,-m\alpha$ modulo one, including each left edge. Indeed each count imposes an interval and changes across its own cut. Let $I_m$ be the gap containing the tie phase, for $m\ge3$. Then

$$
T>n\quad\Longleftrightarrow\quad u\in I_{3+n}.
$$

By equidistribution of an irrational rotation, the frequency of either interval among **all** openings is its length in $u$. Indeed in a block of $q$ reports, a convergent $p/q$ of $\alpha$ pairs each point to a vertex of a regular $q$-gon within $1/q$. Enlarging and shrinking the interval by this amount at each end bounds the frequency error by $3/q$, including the one-point polygon counting error. For a long run the last incomplete block has vanishing weight, and $q$ can be arbitrarily large. Stop at the $R$th eligible occurrence and divide the count in $I_{3+n}$ by the count in $J$. As $R\to\infty$ this gives $|I_{3+n}|/|J|$. Consequently the limiting mean of $\min(T,W)$ on the first $R$ eligible occurrences, for each fixed width $W$, is

$$
\frac1{|J|}\sum_{n=0}^{W-1}|I_{3+n}|.
$$

Counting by columns charges an opening one unit for every $n<W$ with $T>n$.

Take a convergent $p/q$ of $\alpha$ with $q\ge16$. Through depth $m\le q/2$, any two distinct cuts have indices differing by $1\le d\le q/2$. Their polygon partners differ by $dp/q$, at circle distance at least $1/q$ from zero. The error in their *relative* displacement is $d|\alpha-p/q|<1/(2q)$. Thus every gap at those depths, in particular the one still containing the tie, has length at least $1/(2q)$. Take all depths from $\lceil q/4\rceil$ through $\lfloor q/2\rfloor$. There are at least $q/8$, contributing at least $1/16$ to the sum of lengths. Select the next convergent denominator greater than $2q$ to get disjoint groups. For any proposed mean $M$, finitely many groups already give a sum greater than $M|J|$. Fix a width including those groups. The truncated occurrence average eventually exceeds $M$, and the full average dominates it for every $R$. Every rooted comparison ends, yet the mean additional report count over the first $R$ eligible openings tends to infinity.
