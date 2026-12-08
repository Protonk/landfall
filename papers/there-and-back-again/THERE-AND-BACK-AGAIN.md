# There and Back Again: Arithmetic Memory and Logarithmic Rigidity in a Game on the Circle

Adam (adam@adampunk.com)

## Abstract

Start at 1, repeatedly multiply by $3/2$, and halve whenever the product reaches or exceeds 2. Consider the two successive moves $9/8\to27/16\to81/64$. A strictly increasing scale can measure their combined advance correctly while measuring both individual advances incorrectly. Indeed, a nonlogarithmic scale can survive every comparison between successive halving endpoints.

We construct a game in which the logarithm is recognized without the referee evaluating a logarithm. For a multiplier with irrational logarithmic stride, we prove that the logarithm is the unique rooted nondecreasing scale assigning its first advance to every checked move if and only if the starting positions of those moves are dense. On the $3/2$ walk, one bit of scheduling memory suffices to select returns that force this conclusion, provided the referee can certify that each constituent move paid its due.

Following the arithmetic into continued fractions and Minkowski’s question-mark function, we distinguish the value of a computation from the information needed to continue it, establishing exact memory bounds for finite continuation problems. Back on the $3/2$ walk, the referee marks two halving arrivals and keeps listening. The reports eventually tell her at which of the two marks the affine scale of binary floating point differs more from the logarithm. With the second mark fixed at the third closing of G–H–H, the average number of further reports needed over successive such openings grows beyond every bound.

> "On two occasions I have been asked, – 'Pray, Mr. Babbage, if
> you put into the machine wrong figures, will the right answers
> come out?' ... I am not able rightly to apprehend the kind of
> confusion of ideas that could provoke such a question."
> — Charles Babbage

## Dramatis personae

**Alice**, a maker of scales. She sets the numbers in order around the rim and tries to keep pace with Eve, one equal arc for each multiplication.

**Eve**, a walker. She starts at 1 and multiplies by the same number between 1 and 2 at every step. Whenever the product reaches or passes 2, she halves it.

**Dido**, a queen with a length of string. She keeps the measure of Alice's first advance. As referee she judges from the marks and reports she receives whether Alice has paid that length again.

## I. The circle

### 1. A perimeter, a ruler, and a question

Why is addition hard in scientific notation? In school we are generally shown three things, in this order.

1. *Scale is easy*. Avogadro's number and the Planck length in metres fit on the same line, $6.02\times10^{23}$ and $1.616\times10^{-35}$.
2. *Multiplication is easy*. Take just the two numbers on the page. Multiply $6.02$ by $1.616$ and add $23$ to $-35$.
3. *Addition is hard*. Try adding those same two numbers. Where, under $6.02$, do you write the first $1$ of $1.616$?

Students who ask why this must be are given a hoary allegation that the situation is "opposite" in a positional number system. Those who question such an assertion are told this is just how it is. For many, this is first contact with the beautiful inquisitiveness of the Sciences. We ask, if that is just how it is, why must it be *just* like that?

Suppose we let the student lay out the ruler herself.

#### 1.1. Dido buys an island

In the legend of Carthage’s founding, Dido bargains for as much land as one oxhide can surround. Once she has made a cord of the hide, its length is fixed. How should she lay it in a loop on level ground to claim the most land? That is Dido’s isoperimetric problem. [Virgil, *Aeneid* 1.365–368](https://dcc.dickinson.edu/vergil-aeneid/vergil-aeneid-i-335-371)

Catherine Bandle presents a merchant offering Dido an island. He knows the length of its shore. How much land can he promise her? If the shore is a simple closed plane curve of length $L$, the isoperimetric inequality gives $4\pi A\le L^2$. She can dismiss any offer above $L^2/(4\pi)$ on the strength of the merchant's own measurement. Even at that price he owes her evidence about shape. A circle alone attains the bound. [Bandle, “Dido’s Problem and Its Impact on Modern Mathematics,” p. 980](https://web.archive.org/web/20260617075726id_/https://www.ams.org/journals/notices/201709/rnoti-p980.pdf#page=1) A long thin island with the same perimeter can have very little area. [Osserman, “The Isoperimetric Inequality,” eq. (1), p. 1182](https://www.math.stonybrook.edu/~bishop/classes/math638.F20/Osserman-Isoperimetric.pdf#page=1)

I first met Dido in Ivan Niven's *Maxima and Minima Without Calculus*. In the story she cuts a hide into strips to enclose land. Let Dido keep the loop after she has drawn it tight around a circle. She can measure an arc against another arc. What should she write on the rim? 

#### 1.2. Put 1 and 2 at the same mark

Set out from 1 and return to the same point at 2. Before numbering the rest, put a finger halfway around. Dividing the difference gives $3/2$, since $3/2-1=2-3/2$. Dividing the ratio gives $\sqrt2$, since $\sqrt2/1=2/\sqrt2$. Dido can measure the half turn with her loop either way.

Sound the endpoints at 440 and 880 Hz. Half the frequency difference puts the finger at 660 Hz, a pure fifth above 440. Half the pitch interval puts it at $440\sqrt2$ Hz, six equal-tempered semitones up, a tritone. Both constructions use the same octave. Which one lets a calculation advance the finger by equal arcs?

#### 1.3. Try the proposed halfway

Give Eve the multiplier $3/2$. Each time her product reaches 2, she divides it by 2 to return to the octave. Two moves give $1\to3/2\to9/8$. Give her $\sqrt2$ and the two moves give $1\to\sqrt2\to1$. With the first multiplier Eve has passed home. With the second she has landed there. If Alice must match each multiplication by laying down a copy of the same piece of rim, these endings tell different stories. We shall ask what evidence of each move Dido can carry to the next one.

## II. The log-circle

### 2. A walk that needs no logarithm table

#### 2.1. Give Eve the arithmetic

Choose $1<m<2$. At position $x_n$, multiply by $m$. If the product is at least 2, record $c_n=1$ and halve it. Otherwise record $c_n=0$. The result is $x_{n+1}$ in the *binade* $[1,2)$, the interval from one power of two up to the next. Start with $x_0=1$ and let $C_n$ count the halvings in the first $n$ moves. One halving suffices because $1\le x_n<2$ and $mx_n<4$. Here are the first five moves with $m=3/2$.

| Arrival $n$ | Position $x_n$ | Halving on the way in, $c_{n-1}$ | Total $C_n$ |
| ---: | ---: | ---: | ---: |
| 0 | $1$ | — | 0 |
| 1 | $3/2$ | 0 | 0 |
| 2 | $9/8$ | 1 | 1 |
| 3 | $27/16$ | 0 | 1 |
| 4 | $81/64$ | 1 | 2 |
| 5 | $243/128$ | 0 | 2 |

**Proposition 2.1 (counting from the root).** Write $\theta=\log_2 m$. Then
$$
x_n2^{C_n}=m^n,\qquad C_n=\lfloor n\theta\rfloor,\qquad \log_2 x_n=\{n\theta\}.
$$
Indeed, $x_{n+1}2^{c_n}=mx_n$. Multiplication cancels the intermediate positions, and $0\le\log_2 x_n<1$ identifies the integer and fractional parts. The fractional part $\{t\}=t-\lfloor t\rfloor$ is the position in a single turn, which we call the phase. The logarithm describes a walk Eve has already carried out using multiplication, comparison and halving. (*Lean* · [recovering the power from the position and turn count][lean-CarryClock-orbit_pow] · [the turn count as a floor][lean-CarryClock-turns_floor])

The count also gives a rotation number. After $n$ moves, $C_n/n$ differs from the angular rate $\theta$ by less than $1/n$. Henri Poincaré located a common limiting rate by trapping the normalized count of orbit points on a lifted arc in intervals whose widths tend to zero. Here the carry identity gives those bounds directly. [Poincaré, ch. XV, p. 233](https://henripoincarepapers.univ-nantes.fr/chp/hp-pdf/hp1885jm.pdf#page=67)

#### 2.2. Rational multipliers and irrational strides

Suppose $\sqrt2=a/b$ in lowest terms. From $a^2=2b^2$, $a$ is even, and substitution makes $b$ even too. Yet the walk by this irrational multiplier returns home in two moves. What controls return is its stride, $\log_2\sqrt2=1/2$. If $\theta=p/q$ with $q>0$, then $m^q=2^p$. Conversely, a return at time $q>0$ gives that very equation with $p=C_q$. For $m=3/2$ it would give $3^q=2^{p+q}$, impossible by parity.

<a id="rational-multiplier"></a>

**Proposition 2.2 (rational multipliers have irrational stride).** For every rational $1<m<2$, the stride $\log_2m$ is irrational. Write $m=a/b$ in lowest terms with $a,b>0$. A rational stride $p/q$ with $q>0$ would have $p>0$ and give $a^q=2^p b^q$. Every prime divisor of $b$ would divide $a$, so $b=1$. This leaves an integer strictly between 1 and 2. (*Lean* · [irrational stride for a rational multiplier][lean-CarryClock-rational_factor])

#### 2.3. Visiting an arc

The twelfth arrival on the $3/2$ walk is $3^{12}/2^{19}$, a little above 1. Arrival 41, at $3^{41}/2^{64}$, is a little below 2. At arrival 53, $3^{53}/2^{84}$ is back above 1, closer than at arrival 12. On the rim the two sides of the seam are neighbors.

**Proposition 2.3 (visiting an arc).** At irrational stride the forward walk enters every open phase interval, even if one discards a finite beginning. Divide one turn into $N$ equal cells and inspect the $N+1$ phases of the first arrivals including zero. Two lie in the same cell and are distinct. Their positive index difference $q$ advances by $h$ or $-h$ modulo one, where $0<h<1/N$. Starting anywhere, the phases at intervals of $q$ moves make a grid of gaps at most $h$ on the first circuit. Take the phases at steps numbered $0$ through $\lfloor1/h\rfloor$. Choose $1/N$ smaller than the desired arc. The argument works from any later departure as well. (*Lean* · [visits to every open arc][lean-CarryClock-dense_orbit])

**Which fifth comes home?** Hold a reference tone of 440 Hz. Play twelve keyboard fifths, seven equal-tempered semitones each, dropping an octave at 880 Hz. Then try twelve pure fifths, beginning $440\to660\to495$ Hz. Predict the two endings before listening. The keyboard goes up 84 semitones, exactly seven octaves. Eve comes home sharp by the ratio $r=531441/524288$, the Pythagorean comma. Against the reference her final tone beats about six times a second, since the frequency difference is $440(r-1)$ Hz. Counting keys and comparing the two integers suffice to check the ear.

Twelve pure fifths finish a little sharp. Could Alice put that last note at home on her ruler? What would she have to get wrong along the way?

#### 2.4. What did we leave on the line?

On the positive line, doubling after adding one gives $2x+2$. It is also what we get by adding one twice after doubling. On the whole real line the invertible maps $T(x)=x+1$ and $D(x)=2x$ therefore satisfy $DTD^{-1}=T^2$, the defining relation of the Baumslag–Solitar group $BS(1,2)$. Try to apply $T$ directly to a point on the rim. The labels 1 and 2 stand for the same point there, but their translates 2 and 3 occupy different points. A person who saves the representative can perform the addition. A person who receives the rim position alone cannot tell which translate was owed. We will meet the same difficulty when a computation stops halfway.

### 3. Dido keeps the first piece

#### 3.1. How Dido checks a move

Alice installs one nondecreasing scale $f:[1,2)\to[0,1]$ with $f(1)=0$. A reading is measured in turns. Dido saves the first piece $\rho=f(m)-f(1)$. On a checked move she receives the two issued readings and the halving bit and measures
$$
s_n=f(x_{n+1})-f(x_n)+c_n.
$$
She passes that move if $s_n=\rho$. Adding the bit credits the turn across the seam. For the logarithm the product rule gives $s_n=\log_2m$. Adding successive advances cancels all intervening marks. That gives a referee a convenient total and gives Alice room to make a mistake. (*Lean* · [equal logarithmic advances][lean-CarryClock-log_stride] · [the sum of successive advances][lean-CarryClock-sum_stride])

**Example 3.1 (the middle mark).** Put the logarithmic marks on $1,9/8,81/64,3/2$ and read low at $27/16$. Decreasing that middle reading by $d>0$ shortens $9/8\to27/16$ by $d$ and lengthens $27/16\to81/64$ by $d$. Dido still measures $2\rho$ over the two moves, including the halving on the way to $81/64$. Section 10.3 constructs one increasing scale that does this and pays the right total between *every* pair of post-halving arrivals. (*Lean* · [the three arrivals][lean-ConsecutiveCopies-three_arrivals] · [two errors with the right total][lean-ConsecutiveCopies-halving_endpoint_counterexample])

#### 3.2. Eight and ten, or nine and nine

Try it on a sixteen-notch hoop. Put 1 at notch 0 and $9/8$ at notch 2. Set a finger at 9. In the first trial put $3/2$ at notch 8, in the second at notch 9. Both placements respect native order. Start the marker at 0 and stop at $3/2$ for the first tick. Has it reached your finger? Count a touch at arrival. Write down your answer for each trial before you take the second step.

Now finish both runs at notch 2 after one wrap. Eight and ten spaces in the first trial, nine and nine in the second. The watcher counted one passage each time. Only the second marker had reached her by the first tick.

For a forward motion from $a$ to $b$ on the lift, a peg at phase $u$ reports the number of integers $j$ for which $a<u+j\le b$. This counts a contact at arrival and excludes the departure. Integrating the tally over $0\le u<1$ counts each part of $(a,b]$ once and gives $b-a$. It is the one-dimensional version of counting by level sets. Even the final tally from every peg would give the same answers in the two trials. Keeping the first-tick tally at one suitable peg would distinguish them. [Bandle, co-area formula, p. 983](https://web.archive.org/web/20260617075726id_/https://www.ams.org/journals/notices/201709/rnoti-p980.pdf#page=4)

Give Alice the keyboard. At each pure-fifth arrival she takes the highest equal-tempered key at or below it, thus $f(x)=\lfloor12\log_2x\rfloor/12$. On a 24-notch hoop the keys occupy the even notches. To find a key by arithmetic, take the largest $j$ with $2^j\le x^{12}$. Cover the sounding notes and reconstruct the initial mark and the next four arrivals from the table in §2.1. Give a partner just “two moves, one wrap” between notches 4 and 8. Have them write down what Dido can certify before you uncover the notes.

The five marks are $0,14,4,18,8$. Dido can certify $24+8-4=28$ spaces. Who saw the middle notch? Keep that question for the last board exercise.

#### 3.3. The same perimeter, a different pace

**Proposition 3.3 (timed equality).** Give each multiplication one unit of time and move uniformly along its lifted arc during that tick. For $n>0$ and total advance $S=\sum_{k<n}s_k$,
$$
n\sum_{k<n}s_k^2-S^2=n\sum_{k<n}(s_k-S/n)^2\ge0.
$$
Equality holds precisely when each advance is $S/n$. On the unit circle the path has phase $F$ in turns and velocity of magnitude $2\pi|F'|$, so its energy is $4\pi^2\sum s_k^2$. The rim itself has perimeter $2\pi$ and encloses area $\pi$, whatever labels Alice installs. Choosing multiplication ticks supplies the additional comparison of speeds. The notch-9 trial attains timed equality on its first two moves. (*Lean* · [the energy bound][lean-CarryClock-energy] · [equality for equal arcs][lean-CarryClock-energy_eq_iff])

#### 3.4. What would recognize a scale?

At irrational stride the checked moves force $f(x)=\log_2x$ throughout the octave exactly when their **starting positions** are dense there. Inverting that reading gives the curve $x=2^t$ on the binade, with $t$ measured in Alice's turns. The proof in §10 can be read from here. Keep the root, the common piece and the order of the marks. Put the marks for $9/8$ and $3/2$ in native order, then add one turn to the first. Its native label is still smaller, but its lifted reading records a later arrival. Now put $\sqrt2$ between two visited labels. Once their readings are fixed and the labels can approach $\sqrt2$ on both sides, how far can Alice move the stranger’s mark? [Theorem 10.1](#recognition-theorem)

The theorem takes a checked payment as given. What can Dido check if she hears only “two moves, one wrap”? On the descent two unfinished divisions can both report $1/2$, yet appending the same digit takes their answers to opposite sides of $1/2$. Back on the rim, this test of what survives a handoff lets us try the controller in §11.2 twice, resetting its peg at the first strike and then at the silent arrival. In §12 Dido saves a bound that lets a later halving report decide which of two earlier readings on the binary scale had the greater error. That same scale supplies the machine’s first guess in §13.

#### 3.5. Give a partner two bookmarks

Have one player walk from 1 and another listen with the tape covered. Join the walk just after a halving. Tell the listener G if it takes one multiplication to get to the next halving, H if it takes two. Give her one slip marked *opening* and a second marked *third closing*. She gets no tick number. Let her hear G–H–H. If the opening was $x$, where are her slips now?

All post-halving labels lie in $[1,3/2)$. A G requires $x\ge4/3$ and takes us to $3x/4$. An H takes an opening below $4/3$ to $9x/8$. Try these rules on the whole strip $[4/3,3/2)$. After G, the next two reports have to be H. The slips now mark $x$ and $243x/256$. Leave them there while the walk goes on.

At which slip does the octave reading $\log_2 x$ rise further above the straight reading $x-1$? To get back from the second label to the first, the straight ruler adds $13x/256$, while the octave ruler takes a factor $256/243$. If its turn $\lambda=\log_2(256/243)$ exceeds the straight span, the opening wins. Give the listener a fourth H. Ask her to decide before uncovering either label.

H tells her $243x/256<4/3$. The straight span is now less than $52/729$. Can fourteen such spans fill a turn? $14\cdot52=728$. Can fourteen copies of the factor fill an octave? Expand $(1+13/243)^{14}$. The first two terms after 1 already add to more than 1, since $14\cdot13\cdot243+91\cdot13^2=59{,}605>243^2$. So the straight span falls short of $1/14$ of a turn and the octave span exceeds it. Hand the opening slip back as the winner.

Try a fourth G instead. Now $1024/729\le x<3/2$. Could the listener give the same answer? At rooted arrivals 6 and 42 she hears just these four tags. The player holding the tape gets a straight span below $3/40$ at 6 and above $7/93$ at 42. The octave span lies between those two fractions, as $(256/243)^{40}>2^3$ and $(256/243)^{93}<2^7$. The listener must answer *wait*. [The two comparisons](#tally-key)

One more job for the listener. Did *both* moves of the first H pay the same piece? Its opening and closing labels lie below $3/2$. On either play the silent middle label lies above $3/2$. That label, $9x/8$, could coincide with $3/2$ only at $x=4/3$, while every rooted label has a power of two for its denominator. Keep the other marks in this return fixed. Lower the middle reading a little, then join the marks in native order to make one increasing ruler. One payment shortens by exactly what the other gains. Which arrival would you ask to see? In §11.2 Dido gets to put a peg there. In §12 she will have only the reports to spend on her two slips.

## III. The descent

> "The semisecret arts of navigation were usually handed down from father to son, but in default of a male offspring, a daughter was often trained. Such a one was Paintapu, the woman navigator of a war fleet that was returning from Tawara to Abemama sometimes around 1780. The incidents of the expedition partly hinge upon Paintapu's navigational methods, which were unfamiliar and strange to her uninitiated companions. She lay in the bottom of the canoe for hours gazing up at the heavens, giving orders when to tack, for the wind was contrary. The chief of the expedition, becoming convinced that she was conducting sorcery to frustrate their landfall, had her unceremoniously thrown overboard. The last canoe in the flotilla picked up the furious lady, who, not unnaturally, sulked for some days. In the end Paintapu relented and guided this one canoe to Abemama; none of the others were ever heard of again."
> — Lewis (1994), p. 285

### 4. A number, its address, and its possible continuations

#### 4.1. Descend by binary choices

Start with $[1,2)$ and take the left half on 0, the right half on 1. A word $w$ of length $n$ and binary address $j$ names the left endpoint $x_w=1+j/2^n$. The numbers that still have that address fill $I_w=[x_w,x_w+2^{-n})$. A dyadic endpoint takes its expansion ending in zeros. Appending a zero leaves $x_w$ where it was and halves $I_w$. Conversely, two finite words naming the same point agree once the shorter is padded with zeros. An operation on the address can still need its length. (*Lean* · [when two addresses name one mark][d-padding])

Extend the rooted reading to the closed binade by setting its value at 2 equal to one. Suppose the reading is nondecreasing and places each depth-$n$ mark at $j/2^n$, in turns. At every dyadic point that reading is $x-1$. Bracketing any other point by dyadics as closely as we please forces the reading there as well. Equal arcs at every binary subdivision therefore select the affine ruler. (*Lean* · [equal dyadic spacing forces the affine scale][d-affine])

#### 4.2. A correct answer that is not a promise

What is the first binary digit after the point in $\log_2 x$ when the address is $011$? At the named point $x=11/8$, the answer is $0$ since $121<128$. If the question concerns every continuation, the interval $[11/8,3/2)$ straddles $\sqrt2$ and either answer is possible. Keep the $0$ with its subject, the point $11/8$. Now append $00$. The point still reads $0$ and the new interval $[11/8,45/32)$ lies below $\sqrt2$ since $2025<2048$. This time Alice can promise $0$ for every continuation.

#### 4.3. The machine has already laid out a scale

Write a positive normal binary floating-point number as $x=2^ku$ with $1\le u<2$. If there are $p$ stored fraction bits and the exponent bias is $\beta$, the bit pattern viewed as a nonnegative integer is $2^p(k+\beta)+2^p(u-1)$. Subtract the bias in its place and divide by $2^p$. The bits already give the reading $A(x)=k+u-1$. It joins the values of $\log_2x$ at successive powers of two by straight chords. On a single binade the gap is
$$
D(u)=\log_2u-(u-1).
$$
Day calls $A$ the pseudolog and uses it for the coarse stage of reciprocal square root. [Day, §3 and Algorithm 1][d-day-coarse] · [Coonen, pp. 2–3][d-coonen-coarse]

William Kahan recalled that a shift, an addition or subtraction, and a logical OR gave him three significant bits of the square root on the IBM 7090. Newton's iteration began with those three bits already in hand. The Quake routine asks for the reciprocal square root. What could a shift do for the first guess in either problem? Keep the question until we return to the scale laid out by the bits. [Kahan interviewed by Thomas Haigh, p. 79][d-kahan] · [Coonen, pp. 1–3 and 5][d-coonen-history]

### 5. The same scrap, read twice

#### 5.1. Cover the remainder

From a $5\times2$ rectangle cut two $2\times2$ squares. From a $5\times3$ rectangle cut one $3\times3$ square and then one $2\times2$ square from what remains. Cover the two leftover $2\times1$ strips. The counts exposed so far are $(2)$ and $(1,1)$. Imagine that each division ended exactly where we stopped. The two readings would be $1/2$ and $1/(1+1/1)=1/2$. Uncover the strips and use their common short-to-long ratio $1/2$. The two calculations now give $1/(2+1/2)=2/5$ and $1/(1+1/(1+1/2))=3/5$.

#### 5.2. A head is an operation

If $a$ squares fit and the remainder has short-to-long ratio $u$, the old ratio was $F_a(u)=1/(a+u)$. Thus the continued-fraction head $(a_1,\ldots,a_k)$ acts by $F_{a_1}\circ\cdots\circ F_{a_k}$. When the final division has zero remainder, use $u=0$. If the division is still to come, keep the interval of possible $u$'s. Each $F_a$ takes an interval to one with the two endpoint images in reverse order.

There is another way to find those counts. In the fraction tree named for Moritz Stern and Achille Brocot, keep two neighboring fractions $a/b<c/d$ around the unknown ratio. Compare it with the mediant $(a+c)/(b+d)$ and keep the left or right child. Start with $0/1,1/1$. The initial cuts on the left branch are $1/2,1/3,\ldots$. A number strictly between $1/(a+1)$ and $1/a$ takes $a-1$ left choices before its first right choice. The rest of the descent repeats the division on the tail, in reverse order. The two maps in §5.4 give the reversal and tell us why a run of like choices counts squares.

#### 5.3. Decode the counts into binary states

Finish both strips. Their two squares give the full lists $(2,2)$ and $(1,1,2)$. Start in state zero and switch before writing the binary place at each cumulative count. Once the list is declared complete, hold the last state. Switching at 2 and 4 in the first case, and at 1, 2 and 4 in the second, gives the following values.
$$
(2,2)\longmapsto 0.011000\ldots_2=3/8,
\qquad
(1,1,2)\longmapsto 0.100111\ldots_2=5/8.
$$
These are the values of Minkowski's question-mark function $Q$ at $2/5$ and $3/5$. The state rule gives a new coordinate for those points. The arithmetic of the old fractions still lives in their rectangle divisions.

#### 5.4. Descend in one coordinate and evaluate in another

Hermann Minkowski put two subdivisions side by side. Giovanni Panti uses that pairing to construct the function on the closed unit interval. Pair the mediant cells of $[0,1]$ with the dyadic cells of the same left-right address, matching endpoints and sending a mediant to the dyadic midpoint. The resulting reading is $Q$. Indeed, each mediant split preserves $bc-ad=1$. After $n$ splits, $b+d\ge n+2$ and $bd\ge b+d-1$, so slope cells have width $1/(bd)\le 1/(n+1)$. Dyadic cells shrink as $2^{-n}$. The matching endpoint rules agree on shared endpoints, and nested cells determine the pairing everywhere. (*Lean* · [the left endpoint under the question-mark map][d-q-left] · [the right endpoint under the question-mark map][d-q-right]) · [Minkowski, pp. 171–172, discussion of fig. 7](https://jordanbell.info/gs/Minkowski/Minkowski1904.pdf#page=8) · [Minkowski’s plate, fig. 7](https://jordanbell.info/gs/Minkowski/Doppeltafel.pdf#page=3) · [Panti, §1, pp. 1–2](https://arxiv.org/pdf/0705.0584#page=1)

The map $M(u)=u/(1+u)$ sends the root cell to its left child and preserves order. The map $F_1(u)=1/(1+u)$ sends it to the right child and reverses order. To see what happens to subsequent cuts, write their actions on numerator and denominator pairs as $(p,q)\mapsto(p,p+q)$ and $(p,q)\mapsto(q,p+q)$. Both commute with adding the pairs that define a mediant. The corresponding dyadic maps are $t\mapsto t/2$ and $t\mapsto1-t/2$. Since $F_a=M^{a-1}\circ F_1$, we get
$$
Q(F_a(u))=H_a(Q(u)),\qquad H_a(t)=\frac{2-t}{2^a}\quad(0\le u\le1).
$$
The rule writes $a-1$ zeros, a one and the complemented tail. At $H_2(0)=1/2$ both $.01111\ldots$ and $.10000\ldots$ spell the value in binary, and only the first displays the generated prefix $01$. Iteration gives the changes of state at the cumulative counts in §5.3. Equivalently, if $s_i=a_1+\cdots+a_i$, those changes contribute $2\sum_i(-1)^{i-1}2^{-s_i}$, with a finite sum for a completed list. Kesseböhmer and Stratmann give the signed series and the mediant rule in this normalization. [Kesseböhmer and Stratmann, eq. (3.1)](https://arxiv.org/pdf/0706.0453v2#page=6) · [Mediants, Remark 3.2(2)](https://arxiv.org/pdf/0706.0453v2#page=8)

**Proposition 5.4 (an unfinished head).** For any finite list of positive digits the same argument gives $Q(F_{a_1}\circ\cdots\circ F_{a_k}(u))=H_{a_1}\circ\cdots\circ H_{a_k}(Q(u))$. Lean checks this equality with the tail free in $[0,1]$. If its whole range remains possible, the image of that interval in question-mark coordinates has length $2^{-(a_1+\cdots+a_k)}$. The covered strip still has a place in the calculation. Bill Gosper’s continued-fraction arithmetic makes the same operational distinction. It asks for another input term when the unread remainder can still change the next output. (*Lean* · [changing coordinates with the tail free][d-conjugate] · [appending digits composes the two actions][d-append]) · [Gosper, *HAKMEM*, item 101B, p. 40](https://dspace.mit.edu/server/api/core/bitstreams/2a2c547a-f943-4030-9060-e15b1423e474/content#page=41) · [Item 101B in the HTML transcription](https://www.inwap.com/pdp10/hbaker/hakmem/cf.html#item101b)

### 6. Read the stride from the halvings

#### 6.1. Cover Eve’s multiplier

Give the receiver the five carry bits $01010$ from the $3/2$ walk, one per tick. The cumulative counts $0,1,1,2,2$ require $C_n\le n\theta<C_n+1$ at the respective ticks. The first two bits leave $1/2\le\theta<1$, and the third lowers the upper bound to $2/3$. At tick four Eve really halves, but the new restriction $1/2\le\theta<3/4$ leaves the old bounds in place. The fifth tightens them to $1/2\le\theta<3/5$. Each tick has a physical outcome. Only some outcomes reduce the rate interval.

#### 6.2. The next informative question

The receiver starts at $[0/1,1/1)$ and keeps a half-open cell $[a/b,c/d)$ with $bc-ad=1$. A fraction $p/q$ strictly inside has $bp-aq\ge1$ and $cq-dp\ge1$, so
$$
q=d(bp-aq)+b(cq-dp)\ge b+d.
$$
Thus a grid of denominator $n<b+d$ cannot split the remaining interval. At $q=b+d$, the mediant $P/q$ with $P=a+c$ is the only interior grid point. The cumulative count at tick $q-1$ is the same across this cell. Using its interior point $P/q$ gives $\lfloor(q-1)P/q\rfloor=P-1$. A zero carry at $q$ leaves the left child. A one leaves the right child, including a tie at the mediant. Both children have determinant one, and their next cut comes strictly later. Induction from the root gives the exact receiver. It needs the elapsed tick and four endpoint integers. The next possible distinction is already scheduled, and its direction comes from the carry. (*Lean* · [the least possible denominator][d-denominator] · [the carry selects the next cell][d-direction] · [reconstructing the cell from carries][d-read-cell])

![On the tape $01010$, which tick first cuts the bracket left by tick three? A Ford circle rests at each reduced rate $p/q$ with radius $1/(2q^2)$. The largest circle between the two neighbors rests at $3/5$. Its denominator gives the tick. [Ford, *Fractions*, pp. 587–588](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/ford.pdf#page=3)](figures/inline-figures/ford-carry-cut.svg){#fig-ford width=100% latex-placement=H alt="The circle at 3/5 touches both neighbors. Ticks three and four have a filled endpoint at 1/2 and an open one at 2/3. On tick five the open endpoint moves to 3/5."}

For a producing tape through tick $N\ge1$, the cell's endpoints are $\max_{1\le n\le N}C_n/n$ and $\min_{1\le n\le N}(C_n+1)/n$. A candidate rate $\rho$ reproduces the tape if $\lfloor n\rho\rfloor=C_n$ on those ticks, which gives the half-open cell. Keeping the residual $n\rho-C_n$ in the closed interval $[0,1]$ gives the corresponding closed cell. This second test checks whether the proposed lift lays every mark somewhere on a closed turn. It is a test on the candidate rate and the counts. (*Lean* · [the sharp bounds from the counts][d-extrema] · [which rates pass each test][d-candidates])

#### 6.3. Three clocks on one computation

Five physical ticks produce $01010$. The only refinements so far came at ticks 2, 3 and 5, giving the word $100$. For an irrational rate the refinement word names a dyadic cell strictly enclosing $Q(\theta)$, so those are its first three binary places. The coordinate describes the stride. Eve's position is still $x_n$. (*Lean* · [the binary prefix of the question-mark reading][d-q-prefix])

Put one implicit zero before the refinement word. For $\theta=[0;a_1,a_2,\ldots]$ the successive run lengths are then $a_1,a_2,\ldots$. Indeed, each application of $F_a$ prefixes $0^{a-1}1$ and complements the tail word. The first letter of the opposite side certifies the length of the run just completed. On successive tails the change of orientation alternates the sides. Equivalently the refinement word for an irrational slope is $0^{a_1-1}1^{a_2}0^{a_3}\cdots$. The observed word with the implicit zero is $0100$. Which digits can you announce *now*? The 1 closed the first run and the next 0 closed the second, so $a_1=a_2=1$. The third run has length **at least two**. Another zero extends it. A 1 will tell us how long it was.

Stop after the two digits you can announce. What fraction do you get? $[0;1,1]=1/(1+1/1)=1/2$. This is the second convergent. Write $p_i/q_i$ for the $i$th convergent, with $p_0/q_0=0/1$. Just after the last letter of the $a_i$ run, before the opposite letter certifies it, the cell has endpoints $p_{i-1}/q_{i-1}$ and $p_i/q_i$. One sees this by starting with $[0,1/a_1]$ after $a_1-1$ left letters. At each such stage the pair for the slope is proportional to the older endpoint pair plus the newer endpoint pair multiplied by the next complete quotient $v=[a_{i+1};a_{i+2},\ldots]>1$. The next $\lfloor v\rfloor$ cuts keep the newer endpoint and add its pair to the older pair each time, yielding the next convergent pair. Interchange the endpoints and the new coefficient is $1/(v-\lfloor v\rfloor)$. The first of those cuts turns toward $p_i/q_i$ and closes digit $a_i$ at tick $q_{i-1}+q_i$. (*Lean* · [the tick that closes a digit][d-close])

For an irrational input $x$ with first digit $a$, completing one such run takes the fraction to the new tail $1/x-a$. This is one step of the Gauss map. In the binary coordinate the step sends $t$ to $2-2^a t$, by solving $t=H_a(t_{\mathrm{tail}})$. Bettin, Drappeau and Spiegelhofer describe the two accelerated maps together. [Bettin, Drappeau and Spiegelhofer, §2.2, eqs. (2.11)–(2.14)](https://arxiv.org/pdf/1704.05253#page=6)

#### 6.4. Two observers disagree correctly

Enter $\rho=3/5$ against this same tape. The first wrong predicted carry comes at tick five, when $C_5=2$ and $5\rho=3$. The residual is 1, still inside the closed turn. At tick twelve the closed cell is $[7/12,3/5]$. Its next cut at $10/17$ is strictly below the proposed $3/5$ and strictly above $\theta$. On tick 17 the residual $17(3/5)-9=6/5$ proves failure for the second observer. Earlier ticks keep $3/5$ in the closed cell.

Now enter $7/12$. The lower endpoint at tick twelve still survives through 52, with upper endpoint $24/41$ by then. Tick 53 raises the lower endpoint to $31/53$ and both observers can reject. The rooted residual is $53(7/12)-31=-1/12$. If the one comparison on a 53-tick window gives the candidate a fresh opening mark, an opening $1/12$ makes that same terminal residual zero. Checking all windows through a bounded length $W$, with a separately chosen opening each time, is a different rule. In an irrational walk a window of each length $d$ can have either $\lfloor d\theta\rfloor$ or $\lfloor d\theta\rfloor+1$ halvings, by density of the opening phases. Each total $T$ individually permits $d\rho\in[T-1,T+1]$. Intersecting both possibilities for each $d\le W$ recovers the closed cell through rooted tick $W$. (*Lean* · [seven twelfths fails at tick 53][d-seven-twelfths] · [rates that fit every restarted window][d-fresh])

**Reader exercise. Return to Alice’s keyboard.** The convergents $3/5$, $7/12$ and $31/53$ take respectively 3 of 5, 7 of 12 and 31 of 53 equal pitch steps per octave to approximate a pure fifth. On the twelve-tone keyboard Alice's lifted key number after $n$ pure fifths is $\lfloor12n\theta\rfloor=7n+\lfloor n\log_2 r\rfloor$, with $r=531441/524288$ from §2.3. Integer powers give $1<r^{51}<2<r^{52}<4$. Alice therefore pays seven semitones on each of the first 51 moves and eight on move 52. The rooted carry observer first rejects $7/12$ on tick 53. What did each observer count?

<a id="rounded-lap"></a>

#### 6.5. A ruler from one rounded lap

**Use the rounded key as the next departure.** From any key, a pure fifth lands between the keys seven and eight semitones higher. Round down and play from there. Alice pays seven forever. Now take the equally spaced notches off the keyboard and put them on the native interval from 1 to 2. Moving one notch adds $1/N$ to the mantissa. Where should the labels go on a blank hoop?

Store the numerator $k$ of $k/N$, with $N\le k<2N$. Multiply by $3/2$, halve if the product is at least 2, and take the notch at or just below the result as the next departure. In integers the new numerator is
$$
k'=\begin{cases}
\lfloor 3k/2\rfloor & 3k<4N,\\
\lfloor 3k/4\rfloor & 3k\ge4N.
\end{cases}
$$
For the counts in this experiment, start at $k=N$. At the first repeated key, cross out the beginning before its first occurrence and cover the repeated closing key. Each departure left on the page gets one vote. Try $N=16$ and write just the numerators.
$$
16\to24\to18\to27\to20\to30\to22\to16.
$$
Cover the repeated 16. Which entries lie strictly below 20? Just 16 and 18. Below 24 we also have 20 and 22. Put $5/4=20/16$ at $2/7$ of a turn and $3/2=24/16$ at $4/7$.

**Keep the ruler you just made.** Number the seven visits in increasing order, starting at zero. Read those ranks in lap order and credit each wrap. Give Eve back her exact fifth and start again at 1, keeping those same seven marks for the ruler. On which move does Dido first hear a different payment? Do the two counts before reading on.

On move four both markers leave $27/16$, rank five, and both wrap. The rounded marker lands at $20/16$. Two visits are strictly below it. Eve lands at $81/64$, and now $20/16=80/64$ counts too. The two payments are $(7+2-5)/7=4/7$ and $(7+3-5)/7=5/7$. [The seven payments](#fourth-fifth)

Look at the last two arrows on the seven-move lap. $22\frac12$ rounds down to 22 and $16\frac12$ rounds down to 16. **Both lost half a notch. Which lost more of a turn?** Compare $45/44$ with $33/32$ before taking any logarithms.

The last arrow costs more. Recovering its half-notch takes a factor of $1+1/32$ against $1+1/44$ on the preceding arrow. The turns lost are the logarithms of those factors. There is a third loss on this lap, from $81/4$ down to 20. Multiply all three factors. What remains of the seven stored positions?

Write $z_i=k_i/N$ for a stored departure, $c_i$ for its wrap bit, and $y_i=(3/2)z_i/2^{c_i}$ for its landing before rounding. The loss on that move is $\log_2(y_i/z_{i+1})$. On a lap of $p$ moves with $c$ wraps, $z_p=z_0$, so
$$
\prod_{i=0}^{p-1}\frac{y_i}{z_{i+1}}
 =\frac{(3/2)^p}{2^c}\,
   \frac{z_0}{z_1}\frac{z_1}{z_2}\cdots\frac{z_{p-1}}{z_0}
 =\frac{(3/2)^p}{2^c}.
$$
On the seven-move lap this says $(81/80)(45/44)(33/32)=(3/2)^7/2^4$. Taking the logarithm and dividing by $p$ gives the mean phase loss $\theta-c/p$. Each $y_i$ is less than one notch above $z_{i+1}\ge1$, so this mean is between zero and $\eta_N=\log_2(1+1/N)$, strictly below the upper bound. On an even grid, an unhalved landing stays at or above the notch $3/2$ and a halved one stays below. Each landing is the next departure on the lap. The strict visit count at $3/2$ therefore reads $c/p$ on our ruler.

A notch has width $1/N$. To compare losses as the notch gets smaller, keep the **scaled bias** $B_N=N(\theta-c/p)$. Cover the second row and predict what one more bit will do to the lap.

| Grid $N$ | Period $p$ | Wraps $c$ | $B_N$ |
| ---: | ---: | ---: | ---: |
| 4,096 | 701 | 410 | 0.34306487 |
| 8,192 | 53 | 31 | 0.46563610 |

Where have we seen $31/53$ before? The finer of these two grids took the shorter lap. Its scaled loss went up. [Try counting the discarded parts in Appendix B](#bias-prediction)

**Try the same ruler at a departure off the lap.** How many extra visits could the exact fifth pick up? Write the lap departures in increasing order on one strip, the $p$ exact landings on another. Call the two sets $S$ and $Y$. Each landing $y$ rounds down to a different lap key $z$, because the stored landings run exactly once around the lap. Draw a stroke from $z$ up to $y$. For which cuts $t$ does $z$ count as strictly below $t$ while $y$ does not?

The stroke covers $(z,y]$. Each stroke stays in its own grid cell. Thus at every cut the strict count $C_S(t)$ exceeds $C_Y(t)$ by zero or one. Here $C$ counts marks, in whole ranks. On the strip of departures, cut at $4/3$ and move the upper piece to the front. Those $c$ departures wrap. Within each piece an exact fifth $T$ preserves order. Slide a finger to any departure $x$ and count below its exact landing. The two counts obey
$$
C_Y(Tx)=C_S(x)+c-p\,\mathrm{wrap}(x).
$$
If $x$ wraps, only the wrapped departures below $x$ count. Otherwise all the wrapped departures count as well as those below $x$. Replacing $C_Y$ by $C_S$ at the landing gives **$c$ or $c+1$ ranks for every exact fifth**, with the wrap credited. For a stored move on the lap, rounding the whole landing list keeps its order and gives the stored landing exactly its old rank. Every such move pays $c$. Move four on our seven-key ruler shows where the extra rank can enter.

**Will a finer grid give the octave ruler? (Paper proof.)** First pin down $c$. In the product above, a landing stored at $k/N$ costs a factor less than $(k+1)/k$. The landing keys are distinct. Even using *every* key gives a telescoping product from $(N+1)/N$ through $2N/(2N-1)$ equal to 2. The actual product $2^{p\theta-c}$ is at least 1 and cannot equal 1 because $\theta$ is irrational. Hence $c=\lfloor p\theta\rfloor$. In turns, either possible payment on the rank ruler is within $1/p$ of $\theta$.

Follow Eve for $K-1$ exact moves from 1. Mark the first $K$ arrivals including the root. Their readings miss their true phases by at most $(K-1)/p$, by adding the payments and crediting the same wraps. Sort the landmarks. Trap a stranger's label between its two neighbors, including the upper seam at one turn. If the largest circular gap is $G_K$, the stranger's reading is within $G_K+(K-1)/p$ of its phase. How many landmarks do we need for a small gap?

<a id="polygon-count"></a>

**The regular-polygon comparison.** Start at any phase on a circle of one turn. Mark the departure and the next $q-1$ positions. For a fraction $p/q$ in lowest terms the marks at offsets $0,\ldots,q-1$ form a regular $q$-gon. The residues $0,p,\ldots,(q-1)p$ modulo $q$ are all different. Unroll a half-open arc of length $L$ and count the polygon marks inside. Their spacing is $1/q$, so the count is either $\lfloor qL\rfloor$ or $\lceil qL\rceil$.

Now pair each mark with a dot at circular distance at most $\delta$ from it. Move each end of the arc out by $\delta$ to catch every mark whose dot could be inside. Move the ends in by $\delta$ to count marks whose dots must be inside. Stop at the whole circle or the empty arc. Each change costs at most $2\delta$ in length and the polygon count costs at most $1/q$ in the fraction. The fraction of dots in the original arc thus differs from $L$ by at most $2\delta+1/q$, wherever the polygon began.

Here is how to find such a polygon for an irrational step $a$. Successive convergents from §6.3 straddle $a$ and have determinant one. With denominators $q<q'$ the earlier fraction satisfies $|a-p/q|<1/(qq')<1/q^2$. These denominators grow without bound. In a block of $q$ exact rotation marks, the dot at offset $i$ misses its partner by at most $i|a-p/q|<1/q$. We will use this exact comparison again in §12.6.

Take $a=\theta$ and $K=q$. Each polygon mark has an exact landmark less than $1/q$ away. A gap longer than $3/q$ would still have room for a polygon mark after trimming $1/q$ from each end, and its partner would be in the gap. Thus $G_q\le3/q$. Choose $q$ for the gap you want. Then refine the grid. The mean loss bound $0<\theta-c/p<\eta_N$ forces $p$ past every fixed bound, since only finitely many fractions with bounded denominators lie in $[0,1]$. Eventually $(q-1)/p$ is as small as you please. This proves convergence of the whole rank ruler to $\log_2 x$ for any choice of laps. In §10 we will have to bracket a stranger when only *some* departures have been checked. (*Lean* · [the one-step phase error][nc-phase_error])

### 7. One near return, two waiting times

#### 7.1. Suppose the odd numbers were gone

Multiply in the set $\{1\}\cup2\mathbb Z_{>0}$. Which positive even numbers cannot be split into two even factors? A multiple of four splits into $2$ and another even number. An even number with an odd half cannot split, since any product of two even numbers is divisible by four. So the atoms are $2,6,10,14,\ldots$, and $36=2\cdot18=6\cdot6$ gives two factorizations into atoms. Even with this ambiguity, finding the atom at index $j$ starting from zero takes just $4j+2$.

#### 7.2. Make a rate from the sequence

Write the atoms in order after a decimal point to make the rate $\theta=0.261014182226\ldots$. Start Eve at 1 with multiplier $2^\theta$. By Proposition 2.1 she has made $C_n=\lfloor n\theta\rfloor$ halvings after $n$ moves. The two observers hear one bit per move, the difference between successive counts.

David Champernowne concatenated all positive integers to construct a normal decimal. Arthur Copeland and Paul Erdős proved that concatenating the members of an increasing sequence of positive integers in base ten gives a normal number if, for every $0<\gamma<1$, the number of terms at most $X$ exceeds $X^\gamma$ for all sufficiently large $X$. Here the counting function for $X\ge2$ is $\lfloor(X+2)/4\rfloor$. Its ratio to $X$ tends to $1/4$, while $X^{\gamma-1}$ tends to zero, proving the required inequality. A rational decimal is eventually periodic. If its period is $p$, at most $p$ words of length $k$ recur arbitrarily far along it. Normality gives all $10^k$ such words, even for $10^k>p$, so the concatenation is irrational. [Copeland and Erdős, theorem on p. 857][d-copeland]

#### 7.3. Give each observer a stopping condition

**Example 7.3 (two deadlines).** Both observers know the common root, the tick and the entered rate. They hear each carry in order. One compares the next bit with the difference of two successive predicted floors. The other keeps the actual count $C_n$ and tests $0\le n\rho-C_n\le1$. Try $3/5$ again on the fifths tape of §6.4. At tick five the entered rate predicts three wraps and Eve has made two. The fifth carry differs. Write down the residual, $3-2=1$. The closed turn still accepts it.

On the tape made from the atoms, enter the ninth convergent $\rho=p_9/q_9=12791/49005$. Again the candidate is just above the true rate. A different floor at tick $k$ requires a grid point $j/k$ in $(\theta,\rho]$. The candidate itself first lands on the grid at $k=q_9$, since it is in lowest terms. Any point strictly between $\theta$ and $\rho$ lies inside the determinant-one cell $[p_{10}/q_{10},p_9/q_9]$. By §6.2 its denominator must be at least $q_9+q_{10}$. Thus the earlier floors agree. At tick 49,005 the candidate counts 12,791 wraps and Eve counts 12,790. The first observer hears the different carry. The second writes $12{,}791-12{,}790=1$ and waits.

What would put that residual *above* 1? There must be an integer strictly between $k\theta$ and $k\rho$, hence a grid point strictly between the two rates. The denominator bound from §6.2 now requires $k\ge q_9+q_{10}$. Does its mediant actually separate them? The first 100 decimal places put $\theta$ above $p_{10}/q_{10}$ and below $(p_9+p_{10})/(q_9+q_{10})$, which is still below $\rho$. So this mediant does the job, and no earlier grid could. The second observer's first rejection comes at
$$
q_9+q_{10}=21974984081914379426520868298129245937548421
\approx 2.20\times10^{43}.
$$
Lean gives the closed-test deadline for any convergent of an irrational slope in $(0,1)$. Appendix B has the decimal enclosure and the integer products for this tape. (*Lean* · [the first tick that rules out a convergent][d-convergent]) · [The integer certificate](#the-two-waiting-times-7)

At the stage with $p_8/q_8$ and $p_9/q_9$, the tenth partial quotient has 39 decimal digits. It counts consecutive refinement letters that keep $p_9/q_9$ as an endpoint. Each letter replaces the other endpoint by the mediant, adding $q_9$ to its denominator. This run can carry on so long because the true rate is so close to $p_9/q_9$. In fact, writing $v=[a_{10};a_{11},\ldots]$ gives $\theta=(p_8+vp_9)/(q_8+vq_9)$ and a distance $1/[q_9(q_8+vq_9)]$ from that endpoint by the determinant identity. At tick 49,005 the lifted phase $q_9\theta$ falls short of 12,791 by about $4.55\times10^{-44}$ of a turn. The single physical bit already distinguishes the tapes at that near return. The closed turn still has room for both endpoints.

### 8. What can cross a handoff?

#### 8.1. Hand over the wrong summary

Write down the two covered heads $(2)$ and $(1,1)$ in question-mark coordinates. At tail zero they both report $1/2$. As operations, they are $1/2-t/4$ and $1/2+t/4$. Append digit 2 and ask if the resulting value exceeds one half. That digit with a terminal tail supplies $t=H_2(0)=1/2$. The first old head now reports $3/8$, the second $5/8$. A receiver who sees only $1/2$ and the common appended digit owes opposite answers from the same message. (*Lean* · [two names for one half give different continuations][d-half-controls])

#### 8.2. Hand over a number that remembers

After twelve ticks of the $3/2$ walk the bracket is $[7/12,3/5)$. Hand over its midpoint $71/120$ as a reduced fraction. Subtract one from 71 to obtain $70/120=7/12$, and add one to obtain $72/120=3/5$. More generally the midpoint of $a/b<c/d$ with determinant one has numerator $ad+bc=2ad+1$ and denominator $2bd$. The numerator is odd and is coprime to both $b$ and $d$, since it is $-1$ modulo $b$ and $1$ modulo $d$. So the fraction is already reduced and the same decoder recovers the original ends. The receiver given the fraction, tick 12, and later carries can resume at the next cut, tick 17. At every positive tick of a producing tape this handoff gives the later receiver the original receiver's exact later cell. (*Lean* · [the handoff at tick 12][d-worked-handoff] · [recovering the endpoints from the midpoint][d-midpoint-decode] · [resuming from the midpoint][d-midpoint-follow])

The midpoint also uniquely minimizes the worst absolute error in the rate. Write $c=(l+h)/2$ and $r=(h-l)/2$ for a half-open interval $[l,h)$. Its worst error is
$$
\sup_{l\le u<h}|z-u|=\max(|z-l|,|z-h|)=r+|z-c|.
$$
In the worked example its minimum is $1/120$. Change the question and ask for a candidate that still passes the closed-turn test on the next informative tick, regardless of the bit. The two possible closed brackets meet exactly at the mediant, here $10/17$, which is the unique report that survives either next outcome. (*Lean* · [the unique minimax report][d-midpoint-forced] · [the mediant survives the next cut for every slope][d-survival])

Simon Foucart and Chunyang Liao, following Charles Micchelli and Theodore Rivlin, call the first task *optimal recovery*. The smallest closed ball containing all the values still possible tells us both its center and the error of reporting it. Back at Dido's halfway mark, one can also choose *where* to average. Averaging the two endpoint coordinates and then applying the inverse coordinate gives the quasi-arithmetic mean. On the ordinary line it returns $3/2$, and in the logarithmic coordinate it returns $\sqrt2$. [Foucart and Liao, §1.1, eq. (2)](https://arxiv.org/pdf/2111.02601#page=2) · [Pasteczka, §1](https://arxiv.org/pdf/1811.04865#page=1)

#### 8.3. Find the exact cost of the handoff

Fix a public sum $S\ge1$. The inputs are lists of positive digits of total $S$, including lists that end in 1. Alice has to answer for the list she received. Write $S$ positions in a row, and cut between consecutive groups of sizes equal to the digits. There are $n=S-1$ gaps and every binary cut mask is possible. After Alice commits a fixed $b$-bit record, Dido can name a continuation, either empty or a single digit 2, and a bit index. The receiver has only the record, the public frame and this query. For head $h$ and selector $e=0$ or $1$ she must give the selected bit of $K=2^{S+1}H_h(e/2)$. Each composed action has intercept a multiple of $2^{-S}$ and slope $\pm2^{-S}$, by the formula for $H_a$ in §5.4. Thus $K$ is an integer. The index is counted from zero at the least significant end. Appendix B gives the encoding and the legal indices.

**Theorem 8.3 (cost of a fixed-length message).** Serving every later query takes exactly $S-1$ bits. If digit 2 is fixed and only $t$ distinct prefix lengths are announced, it takes exactly $t$ bits. To prove the first lower bound it suffices to consider digit 2. For $1\le k\le S-1$, the $k$th fractional binary place of the value is the parity of the first $k$ gaps, since those are precisely the possible switch points through place $k$. The appended digit puts the final switch at $S+2$, two places beyond the mandatory cut at $S$. Consequently either dyadic spelling gives the same digits through $S-1$. In the scaled integer this is bit $j=S+1-k$. Suppose Alice's encoder gave two different masks the same record. Give both masks to a challenger. At their first differing gap $k$ the prefix parities are opposite. The challenger asks for digit 2 and bit $j=S+1-k$ in both runs. Dido receives the same record and the same legal query, yet she owes opposite answers. Thus $2^b\ge2^{S-1}$. For the two heads of §8.1, $S=2$ and the scaled integers after appending 2 are 3 and 5. Bit 2 distinguishes them. Sending the mask attains $S-1$ bits, even if Dido gets to choose either continuation. The same lower bound holds if digit 2 is known in advance and all prefix queries remain available. (*Lean* · [the first differing gap decides a query][d-first-gap] · [the message length lower bound][d-handoff-lower] · [one bit per gap suffices][d-keep-mask])

With digit 2 fixed, suppose Dido announces a menu of $t$ distinct lengths from $1$ to $S-1$ before the handoff and will later choose one length from it. At $S=3$ the available lengths are 1 and 2. Announce either singleton before Alice writes and one parity bit suffices. Keep the choice between 1 and 2 private until afterward and Alice must serve both lengths. All four pairs of parities occur, so she needs two bits. For a public menu of size $t$, sending the $t$ queried parities in menu order suffices. Every pattern of those parities occurs. Assign any values at the other lengths, set the parity at length zero to zero, and use consecutive XOR differences for the gaps. Thus the shortest record has $t$ bits. A circuit allowed to use all the original inputs when processing the query can still access the gaps themselves and calculate the needed parity. The record bound concerns the receiver whose access to those inputs ends at the handoff. (*Lean* · [the exact cost of a fixed menu][d-menu])

Play again with three squares and both continuations. Before Alice writes, hand Dido the integer on the stopped strip, $K_0=2^{S+1}H_h(0)$. How many of the two message bits can Alice keep? The heads $(3)$ and $(2,1)$ both hand over 4. Append 2 and they give 3 and 5, with opposite answers at bit 2. The other pair, $(1,2)$ and $(1,1,1)$, both hand over 12 and give 13 and 11. In each pair an odd number of divisions takes the stopped integer down one and an even number takes it up one. Alice can send just “odd” or “even.” Dido can now read any bit of either integer.

Let Dido keep a switch as well. Set it to even before the first square and flip it each time a **division closes**, including the last. All four trials used three squares. The switch tells Dido which way to go, and Alice can leave the message blank. At any public sum $S\ge2$ the same two trials $(S)$ and $(S-1,1)$ still hand over 4 and still disagree at bit 2 after appending. Given the stopped integer, Alice owes exactly one more bit. If Dido holds the switch too, Alice owes none. At $S=1$ there is only one head. To decide whether any proposed message suffices, put together everything Dido will hold. Every pair giving her that same record must agree on every legal later question. If they do, she can tabulate the common answer for each record and question. (*Lean* · [the record test][held-lean-agree] · [the one-bit price][held-lean-cost] · [reading the switch][held-lean-parity]) (*Rocq* · [the record test][held-rocq-agree] · [the one-bit price][held-rocq-cost] · [reading the switch][held-rocq-parity])

John Myhill and Anil Nerode studied the analogous test for finite automata. A common continuation that makes one history accepted and the other rejected distinguishes the histories. Here the challenger uses the two histories to exhibit one such query. Dido need only answer the query she receives. [Rabin and Scott, Theorem 2 and Corollary 2.1](https://www.cs.cmu.edu/~cdm/resources/RabinScott1959.pdf#page=5)

For a concrete change in access, take David Barrington's five-state AND program. It reads $x_1,x_2,x_1,x_2$ in that order. A 0 leaves the state alone. On a 1 the four respective instructions apply the cycles $(12345),(13542),(54321),(24531)$. If either input is zero, the remaining permutations cancel in inverse pairs. Two ones give the nonidentity cycle $(13254)$. The third and fourth instructions have access to the same input bits as the first two. To replay those later reads after a handoff, Dido would have to recover $x_1$ and $x_2$. Ask her only for the final permutation and Alice can send the single bit $x_1\wedge x_2$. It selects the identity or the displayed cycle. [Barrington, §3, worked example, p. 153](https://people.cs.umass.edu/~barring/publications/bwbp.pdf#page=4)

#### 8.4. Return to the running walk

Suppose an autonomous machine is initialized once, advances by a fixed deterministic transition each tick and predicts the next carry from its current state. A finite set of states forces the state after some tick $i$ to recur after tick $j>i$. These states would owe identical predictions forever from then on. That would make the carry tape eventually periodic with period $j-i$. A periodic tail with $P$ ones per period $q$ has limiting count per tick $P/q$. But $C_n/n\to\theta$ since $C_n=\lfloor n\theta\rfloor$. Hence for irrational $\theta$ some later carry distinguishes the merged histories. (*Lean* · [one state with two different futures][d-finite-machine])

The carry receiver in §6 can enlarge its four integers, and it learns the side of a new cut from the arriving bit. Its clock may be a growing private count or a public tick supplied on each move. The autonomous predictor had to produce each bit from its repeated state alone. Recall why the line representative mattered in §2.4. The circle let 1 and 2 share a name. Their translates required different names as soon as addition was allowed.

## IV. Back to the circle

### 9. Putting the observations together

Dido checked the move from $1$ to $3/2$, let the next move go, and checked the move from $9/8$ to $27/16$. Both paid her piece. What do those two checks tell her together that either one alone could not?

#### 9.1. Hear Bowen’s question

On the walk we counted every tick from the root. The fraction with a halving, $C_n/n$, settled to the rotation number we met in §2.1. Now color the root of a full binary tree black, its two children white, their four children black, and continue alternating. What fraction of the vertices are black? If you count through depth $2k$, the black count is $1+4+\cdots+4^k=(4^{k+1}-1)/3$ out of $2^{2k+1}-1$. Stop one generation later and the numerator is unchanged while the denominator becomes $2^{2k+2}-1$. The answers tend to $2/3$ and $1/3$ respectively. Every vertex gave a perfectly definite report. Who chose where the count should stop?

Lewis Bowen asks how to average a local measurement in hyperbolic space. Suppose a rule assigns a tiling to each packing $P$ in a compact space $\Sigma$ of packings. Moving a packing by an orientation-preserving isometry keeps it in $\Sigma$ and moves its tiling with it. Give $\Sigma$ a probability measure $\mu$ invariant under those same isometries. Fix a point $p$. For almost every packing, $p$ lies in a single tile $\tau_p(P)$. Measure the fraction of that tile’s volume occupied by the packing. Bowen obtains
$$
D(\mu)=\int_\Sigma\frac{\operatorname{vol}(P\cap\tau_p(P))}
                         {\operatorname{vol}(\tau_p(P))}\,d\mu(P).
$$
The measure says how much weight to give each observation. Its invariance allows the reference point to be moved. [Bowen, eq. (2.5), pp. 24–25](#bowen-notes) · [Bowen and Radin, eq. (21), pp. 11–12](https://arxiv.org/pdf/math/0211417#page=12)

What if every tiling points somewhere? In one of Penrose’s decorated binary tilings, follow the protrusions from any tile. Every such path leads to the same point on the ideal boundary. Moving the complete tiling moves its chosen point with it. A probability on those tilings invariant under the full orientation-preserving isometry group would give an invariant probability on the ideal boundary. In the upper half-plane that boundary is $\mathbb R\cup\{\infty\}$. Translation by one gives all intervals $[j,j+1)$, for integer $j$, the same mass. Finiteness forces each to have mass zero, so countable additivity places all mass at $\infty$. The isometry $z\mapsto-1/z$ sends that point to zero. This rules out the proposed probability. The alternating tree tally is a separate calculation we can do at the board. [Bowen, §2.3.1, p. 43](#bowen-notes) · [Bowen and Radin, Example 6, pp. 13–14](https://arxiv.org/pdf/math/0211417#page=14)

#### 9.2. What can Dido put together?

We chose the cutoff when we counted the tree, and about half the weight fell on the last generation. To recognize the ruler, Dido needs no average over Alice’s errors. The root fixes zero on her lifted ruler, Alice’s scale puts all four marks in order, and Dido has the piece she laid against both moves.

#### 9.3. Transport a comparison

Neither of Dido’s two moves wrapped. Write down their payments, $f(3/2)-f(1)=\rho$ and $f(27/16)-f(9/8)=\rho$. Subtract the first equation from the second. Where else on the ruler do you find the gap from $1$ to $9/8$?

$$
f(9/8)-f(1)=f(27/16)-f(3/2).
$$

The gap between the departures reappears between the arrivals. Dido never called either gap as a move. The same subtraction works for calls made many turns apart. If a move crosses the seam, credit its whole turn first. Now land at a lifted phase $t$ with reading $Q$. Take a checked departure just to its right, crediting whole turns to both readings. Order gives its reading $Q'\ge Q$. After its checked move the reading is $Q'+\rho\ge Q+\rho$. We can carry that lower bound on to the next landing if we can find a checked start on the right each time.

### 10. Why only the logarithm remains

<a id="recognition-theorem"></a>

#### 10.1. Which starts recognize a scale?

Fix the multiplier $1<m<2$ and the set $I$ of move indices that Dido will check. Alice commits to one nondecreasing reading $f:[1,2)\to[0,1]$ with $f(1)=0$. Dido saves the first piece $\rho=f(m)-f(1)$. When move $n$ is called she receives the two issued marks and the halving bit $c_n$. She asks whether $f(x_{n+1})-f(x_n)+c_n=\rho$. Exact comparison of pieces is a permission of this game. The proof may use the multiplication count and logarithms to locate a check. Dido can judge a supplied check without either.

**Theorem 10.1 (recognition).** Suppose $\theta=\log_2m$ is irrational. The logarithm is the unique admissible reading that passes every check in $I$ if and only if the starts $\{x_n:n\in I\}$ meet every open interval in $[1,2)$. The logarithm itself passes because $x_{n+1}2^{c_n}=mx_n$. The next two sections prove forcing and construct the rival when an interval is missed. (*Lean* · [the dense-start criterion][lean-DenseChecks-recognizes_iff_dense])

#### 10.2. Follow a checked move from either side

**Lemma 10.2 (from checked pieces to the whole reading).** Allow Alice to issue marks $q_n\in[0,1]$ just at arrivals. Assume $q_0=0$, assume $x_i\le x_j$ implies $q_i\le q_j$, and suppose that densely started moves all pay one constant $\rho$. Then $\rho=\theta$ and every mark is $q_n=\log_2 x_n$. For a fixed nondecreasing scale these equalities determine its value at every label.

*Build two chains.* Put $t_n=n\theta$, $C_n=\lfloor t_n\rfloor$ and $Q_n=C_n+q_n$. Mark $(t_n+j,Q_n+j)$ for each integer $j$. Height preserves order within a turn because the labels do, and across the seam because $0\le q_n\le1$. At every issued point the height differs from its coordinate by at most one. The root gives an anchor $(j,j)$ on each turn.

In §6.5 we could start a move anywhere, but its payment could vary by one rank. Allow both kinds of slack. Each checked move advances by $\theta$ and pays between $L$ and $U$. Suppose every coordinate $t$ has a checked start in $[t-h,t]$ and another in $[t,t+h]$. Start at an anchor. Pick a checked start on the left, follow its move, and repeat $k$ times. How far along the line must you be? How high could you be? A step left costs at most $h$ in position and never increases height. The chain ends at or beyond $j+k(\theta-h)$ with height at most $j+kU$. Choosing starts on the right puts the end at or before $j+k(\theta+h)$ with height at least $j+kL$.

Every height is within one of its position. Thus $\theta-h-1/k\le U$ and $L\le\theta+h+1/k$ for every $k$. A long enough chain contradicts any proposed excess, so $\theta-h\le U$ and $L\le\theta+h$. For dense starts paying $L=U=\rho$, we may take *any* $h>0$. This forces $\rho=\theta$. (*Lean* · [the forced stride][lean-DenseChecks-dense_checks_force_rate])

*Trap a mark between the chains.* Use the first $K$ orbit landmarks including the root, as in §6.5, and call their largest circular gap $G_K$. Your target is an issued mark at $t$. Allow $A=(K-1)h$ for the sideways steps. Find a landmark $z=j+n\theta$ between $t+A$ and $t+A+G_K$, with $0\le n<K$. Every closed interval of that length contains one of the translated landmarks. From $j$, take $n$ leftward choices. The end is at or beyond $z-nh\ge t$, so its height bounds the target $Q$ from above. For the other side choose $z$ between $t-A-G_K$ and $t-A$ and take the rightward choices. This time the end lies at or below $t$. The two counts give
$$
Q-t\le A+G_K+(K-1)\max(0,U-\theta),\qquad
t-Q\le A+G_K+(K-1)\max(0,\theta-L).
$$
The piece bounds just proved put both maxima at most $h+U-L$. Hence
$$
|Q-t|\le G_K+(K-1)(2h+U-L).
$$
With a checked move everywhere, $h=0$ and a payment spread of $1/p$ give the rank-ruler bound again. For the lemma, $U=L$. First choose $K$ to make $G_K$ small. The polygon in §6.5 gives $G_q\le3/q$ for arbitrarily large $q$. Then choose $h$ for those $K$ landmarks. Every issued height must equal its position. All the chains used only marks from this play and integer translates of them. (*Lean* · [the marks at visited positions][lean-DenseChecks-dense_checks_force_marks])

*Finally, place the stranger’s label.* Take any $1<x<2$ and write $s=\log_2x$. For arbitrarily small $b>0$ there are visited phases on each side of $s$ at distances less than $b$. Their issued readings equal those phases. Order now confines $f(x)$ to $[s-b,s+b]$. At $x=1$ the root already gives the answer. This last step uses the commitment to a reading at the stranger’s label. Order supplies the squeeze even at a possible jump. (*Lean* · [the scale on the whole interval][lean-DenseChecks-dense_checks_force_reading])

#### 10.3. A scale that Dido can miss

At $m=3/2$, keep $h(x)=x$ through $m$, and above $m$ put $h(x)=m+2(x-m)^2$. The two pieces join and increase strictly from $h(1)=1$ to $h(2)=2$. Take $f(x)=\log_2 h(x)$. A halving from $x<2$ lands at $mx/2<m$. At every such arrival $n$, the lifted mark is $n\theta$, so every total between post-halving endpoints pays one first piece per multiplication. Along $9/8\to27/16\to81/64$ the middle input becomes $201/128$ in place of $216/128$. Its reading is low by $d=\log_2(72/67)>0$. The payments are $\theta-d$ and $\theta+d$. (*Lean* · [the three arrivals][lean-ConsecutiveCopies-three_arrivals] · [two errors with the right total][lean-ConsecutiveCopies-halving_endpoint_counterexample])

**Lemma 10.3 (a rival for a missed interval).** At irrational stride, for any open subinterval strictly inside the binade there is a strictly increasing rooted scale, different from the logarithm, whose first piece is $\theta$ and whose advance from every start outside that interval is $\theta$.

*Proof.* Work in the phase $s=\log_2x$. Write $f(2^s)=s+e(s)$ for $0\le s<1$ and extend the error periodically. The lifted advance at $s$ is
$$
\theta+e(s+\theta)-e(s).
$$
An isolated change inside the gap would affect a move from outside that ends there. We need both terms of the *difference* to cancel outside the gap.

Write the missed phase interval as $(\alpha,\beta)\subset(0,1)$. Irrational rotation gives $k\ge1$ with $w=\{k\theta\}$ strictly between $0$ and $(\beta-\alpha)/4$. Put $c=\alpha+w$, $r=w/2$, and let $\tau(s)$ be a one-periodic triangular tent centred at $c$, zero beyond circle distance $r$, of height $r/(2k)$ and slopes of magnitude $1/(2k)$. Set
$$
E(s)=\sum_{j=1}^{k}\tau(s-j\theta),\qquad e(s)=E(s)-E(0).
$$
Sliding the sum one stride cancels every intermediate term, leaving
$$
e(s+\theta)-e(s)=\tau(s)-\tau(s-k\theta).
$$

![Read down the three rows at one departure. For a fifth and $k=12$, eleven peaks match after the shift. Where is the payment too large? Where is it too small? The missed interval is $(1/5,3/10)$ of a turn. All three rows use the same vertical enlargement.](figures/inline-figures/tents-on-a-missed-interval.svg){#fig-tents width=100% latex-placement=H alt="The first two rows each have twelve peaks. Inside the shaded interval one peak moves. Subtracting the first row from the second leaves a peak above the line on the left, a dip on the right, and a flat line everywhere else."}

The two surviving tents are centred at $c$ and $c+w$. Their supports lie inside $(\alpha,\beta)$, and at $c$ only the first is positive. The move from zero therefore pays $\theta$, every move starting outside the gap pays $\theta$, and the move from $c$ pays more. The sum $E$ is Lipschitz with constant at most $k/(2k)=1/2$. Hence $s+e(s)$ increases by at least $(v-u)/2$ from $s=u$ to $s=v>u$. It takes the values $0,1$ at the ends of $[0,1]$ by periodicity and the subtraction of $E(0)$. We have constructed an admissible rival. For a missed interval touching the seam first take a smaller interval strictly inside it. This proves the converse of Theorem 10.1. (*Lean* · [a rival scale in an unchecked interval][lean-DenseChecks-gap_admits_rival])

#### 10.4. Which reading has to keep its promise?

Even-numbered moves alone recognize because $2\theta$ is irrational and the starts $\{2j\theta\}$ are dense. Comparing totals between every pair of halving endpoints, however far apart, allowed the bend of §10.3. On a recognizing schedule a particular wrong installation must fail at some finite check. Conversely, any specified finite list of starts misses an interval, and Lemma 10.3 supplies a rival for that list. One cannot change tomorrow’s reading and count yesterday’s payments as evidence for the new installation. (*Lean* · [checking every other move][lean-DenseChecks-alternate_checks_force_reading])

**Example 10.4 (a dependent multiplier).** There is exactly one $m_*\in(1,2)$ with $m_*+\log_2m_*=2$ because the left side increases continuously from $1$ to $3$. If the stride were rational, $m_*=2-\log_2m_*$ would be rational too, and Proposition 2.2 would make its stride irrational. Thus Theorem 10.1 applies even though the nonzero polynomial $X+Y-2$ vanishes on this pair. (*Lean* · [the unique multiplier][lean-DependentControl-existsUnique_multiplier] · [the polynomial relation][lean-DependentControl-polynomial_relation] · [irrationality of its stride][lean-DependentControl-stride_irrational] · [recognition on this walk][lean-DependentControl-recognizes_iff_dense])

<a id="spend-comma"></a>

#### 10.5. Spend the comma

Draw a hoop of 46 equal spaces for the last note in §2.3. Alice installs one nondecreasing ruler on $[1,2]$. Put 1 at zero and the upper seam, 2, at 46. A space is a unit of measure. A reading can fall anywhere between two tick marks.

Dido can bisect any dyadic parent (a native interval made by halving $[1,2]$ repeatedly). How far is its middle reading from the average of its end readings? Or she can check any of Eve’s first twelve exact fifths from 1. Its payment is the arrival reading less the departure reading, plus 46 for a wrap. How far is it from the first payment? Can Alice keep **every error strictly below two spaces**? Add up what she could pay.

The first midpoint is $3/2$, also the first fifth. The end readings average 23, so the first payment would be less than 25. Each of the next eleven must be within two spaces of the first, hence less than 27. But $25+11\cdot27=322=7\cdot46$. Eve wrapped seven times. As the intervening readings cancel, the payments must cover 322 **plus the final reading**, which is at least zero. A total strictly below 322 cannot do it.

Allow exactly two spaces. Even one payment below its upper bound would leave the sum short. Alice must pay 25 first, 27 on every later move, and read zero at the twelfth arrival. Eve did not land at 1. She landed at $531441/524288$. Alice put two different native labels at the same mark. Her ruler was allowed to do that.

Could Alice use the visit ruler from a single rounded lap for this job? To pay $25/46$ in whole ranks out of $p$ takes a multiple of 46 ranks around the hoop. The two forced payments differ by $2/46$ of a turn. The exact fifths on a lap ruler differ by at most one rank, $1/p\le1/46$ (§6.5).

Can you place the rest of the labels in order? The [writer’s construction](#the-writers-46-space-hoop) fits all twelve arrivals among the native sixteenths. Its largest midpoint errors at the four successive depths are $2,\frac12,1,\frac12$ spaces. **The readings at neighboring sixteenths are at most four spaces apart. How many deeper midpoints must you check?**

None. Every finer dyadic parent lies inside one sixteenth. By order its middle reading lies between its endpoint readings, hence within half their span of their average. Half of four is two. **Two spaces, or $1/23$ turn, is the exact price for twelve fifths and every subdivision depth.** Keeping all those subdivisions, when, if ever, do additional fifths raise the price?

### 11. Choose checks that can be carried out

Alice and Eve take turns writing the schedule for a walk of irrational stride, a finite string of calls and silences at a time. If Alice can append as many silences as she likes on every turn, how can Eve still force a checked departure in every open arc? (See [Appendix C](#appendix-c) for Eve’s strategy.)

#### 11.1. Call at a sound

On the $3/2$ walk Eve can choose her calls at the sound of a halving. At each witnessed halving she acts on one bit, call or skip, then flips it. The call binds the return beginning at that opening. Her toggle has now done its job. Dido still needs evidence of what was paid on that return. Start from either bit. Every opening is in $[1,3/2)$. If its native label $x$ is at least $4/3$, the next product reaches two and the next halving is one move away (G). For $x<4/3$ the next arrival is silent, and its successor halves (H). Thus the next opening is
$$
T(x)=
\begin{cases}
9x/8,&1\le x<4/3\quad(\mathrm H),\\
3x/4,&4/3\le x<3/2\quad(\mathrm G).
\end{cases}
$$

**Proposition 11.1 (where alternate calls open).** From any first called halving, alternate calls open densely in $[1,3/2)$. In phase $s=\log_2x$ the opening interval has length $\theta=\log_2(3/2)$. A return adds $2\theta-1$ on H and $\theta-1$ on G. These agree modulo $\theta$. Two successive returns therefore give one rotation by $4-2/\theta$ on the opening circle rescaled to length one. This number is irrational because $\theta$ is irrational. Its orbit from either initial phase is dense. The report ordinals used to prove density need never be announced. (*Lean* · [dense openings at regularly spaced halvings][lean-HalvingVisits-spaced_openings_dense])

#### 11.2. What settles the silent move?

Suppose the controller can receive a **private arrival signal** at the end of each multiplication during a called return. The sender holds the marker there until acknowledged. On each move the marker sweeps forward, and the controller has armed a peg one original piece ahead of the *actual* departure. Credit contact at the closing endpoint. Fold the strike latch into a running “all reached” bit, disarm the peg and clear the latch. At a silent arrival, rearm from the held marker before releasing it. At the closing halving publish the accumulated bit. Dido receives the original piece, the two return endpoint marks, the tag G or H, and this one bit. She hears nothing at the silent middle arrival. Jens Sparsø describes the timing of such an acknowledgement. The sender presents valid data and waits for the receiver to take them before starting another transfer. Here holding the marker and crediting contact at closure are permissions of the proposed controller. Dido hears only the public result. [Sparsø, §2.1.1, fig. 2.1](https://backend.orbit.dtu.dk/ws/files/424861944/JSPA-async-book-2020-PDF.pdf#page=27)

For $0<\rho<1$, a sweep on the lift from $a$ to $b$ meets the armed peg if and only if $b-a\ge\rho$. Its copies are $a+\rho+j$ with $j$ integral, and the first one strictly past $a$ is $a+\rho$. Including $b$ credits exact arrival. A true bit therefore gives a lower bound $s_i\ge\rho$ on each covered payment. Even for a boundary piece $\rho\in\{0,1\}$ a credited strike strictly after departure implies this lower bound. The converse contact test above assumes an interior piece. Dido separately compares the public total, closing mark minus opening mark plus one wrap, with $d\rho$, where $d=1$ for G and $d=2$ for H. A return *settles* if this equality holds and the bit is true. Then the nonnegative numbers $s_i-\rho$ sum to zero. Each payment must equal $\rho$. (*Lean* · [when the move reaches the peg][lean-MovePassage-reached_iff] · [each move in a settled return pays its due][lean-MovePassage-exact_of_settled_return])

Try the reset on 24 notches before reading the peg table. Open at 4 with a piece of 14. On the first tick let the marker reach 19 and hold it there. Write down where it struck the first peg. Where would you put the second peg if you reset at that strike? Where would you put it from the held mark?

Now uncover the finish at lifted 32. The first strike was at 18. Resetting there puts the second peg at 32, so the closing contact would pass a pair that paid 15 and 13. Resetting from the held 19 puts the peg at 33, one beyond the finish. This is why the strike controller waits for the private arrival signal.

Replay $9/8\to27/16\to81/64$. Use the lower bend $h_-$ from §10.3, $h(x)=x$, and the upper bend $h_+(x)=2x-h_-(x)$. The latter agrees with $x$ through $3/2$ and equals $2-2(2-x)^2$ thereafter, increasing to $2$. Express a local lifted mark $q$ as $2^q$, choosing the opening as $9/8$. One copy multiplies these numbers by $3/2$. The first peg is $216/128$ and the common closing mark is $648/256$. Can a receiver armed only with the old peg tell the second and third rows apart?

| Reading | Held middle mark | First peg | Second peg from held mark | Second peg reached? | Bit heard at H |
| --- | ---: | --- | ---: | --- | ---: |
| $\log_2h_-$ | $201/128$ | missed | $603/256$ | before arrival | 0 |
| $\log_2 x$ | $216/128$ | at arrival | $648/256$ | at arrival | 1 |
| $\log_2h_+$ | $231/128$ | before arrival | $693/256$ | missed | 0 |

All three pay exactly $2\rho$ over the span. Both the logarithm and the upper reading hit the first peg. Rearming at that strike would discard the distance the upper marker still travels before closure. Their ordinary return records agree, so no function of that record alone decides whether both moves were exact. The two peg columns are for a reader auditing the apparatus. Dido gets their conjunction. (*Lean* · [the peg strikes on the three scales][lean-SilentPassage-three_rows] · [what the ordinary return record cannot decide][lean-SilentPassage-no_return_decoder])

**Theorem 11.2 (recognition by alternate returns).** If every alternate call settles for the same admissible reading, then $\rho=\log_2(3/2)$ and $f(x)=\log_2x$ throughout $[1,2)$. Indeed the covered first moves start densely below $3/2$ by Proposition 11.1. The called openings below $4/3$ are dense in $[1,4/3)$. Each opens an H whose second move starts at $3x/2$. These second starts are dense in $[3/2,2)$. Together the covered moves meet every open interval, and settlement establishes each individual payment. Lemma 10.2 applies. Across a handoff the toggle, the original piece and the commitment to $f$ must continue. Within an open call its opening mark, armed peg, strike latch, accumulated bit and demand through closure must also survive. The theorem assumes these permissions whenever the corresponding record is needed. (*Lean* · [recognition from settled alternate returns][lean-DenseReturns-alternate_calls_force_reading])

#### 11.3. What can a finite record earn?

A total mismatch refutes the proposed payments. With an interior piece and the controller of §11.2, a false contact bit certifies that a constituent move fell short. Even a full finite record of successful calls on the logarithmic scale leaves room for a rival. Choose a phase interval whose closure misses the root, the end of the first piece and every constituent departure and arrival in the record. Add a triangular tent there with slopes of magnitude less than one. The perturbed reading remains strictly increasing, and gives exactly the same endpoint marks, peg contacts, totals and reported bits on those calls. A finite list with specified tolerances can certify how far *any* surviving reading lies from the logarithm. The bound requires knowing where the checks started. Its verifier may locate those starts in logarithmic phase even when the caller herself only heard halvings.

**Proposition 11.3 (finite error, paper proof).** Keep one rooted nondecreasing reading, the same first piece and the same $3/2$ walk. On each of finitely many returns assume a true bit certifies each stride is at least $\rho-\varepsilon$, and the measured lifted endpoint total differs from $d\rho$ by at most $\varepsilon$ (including any measurement uncertainty in this bound on the true total). Let $S$ comprise the starting phases of *all constituent moves* in these returns. Suppose every point on the whole unit circle lies within circular distance $\delta$ of $S$, with $\delta,\varepsilon\ge0$. Let $G_N$ be the largest circular gap in $\{n\theta\bmod1:0\le n<N\}$, with $G_1=1$. For every integer $N\ge1$,
$$
\theta-2\delta-2\varepsilon\le\rho\le\theta+2\delta+\varepsilon,\qquad
\sup_{1\le x<2}|f(x)-\log_2x|\le
G_N+(N-1)(4\delta+3\varepsilon).
$$

*Proof.* Write $L=\rho-\varepsilon$, $U=\rho+2\varepsilon$. Both moves in an H are at least $L$. Subtracting either lower bound from the total upper bound $2\rho+\varepsilon$ leaves $U$ for the other. The single G move is at most $\rho+\varepsilon$. Thus every covered stride lies in $[L,U]$.

Try building the two chains of §10.2 from these calls. Coverage promises a start *near* a point. Which point should you give the verifier if the start must be on the left of $t$? Use $t-\delta$. One lift of the start then lies in $[t-2\delta,t]$. Using $t+\delta$ supplies the right start as well. Take $h=2\delta$ in the chain count. The piece bounds $\theta-h\le U$ and $L\le\theta+h$ give the claimed interval for $\rho$. The spread $U-L=3\varepsilon$ gives $G_N+(N-1)(4\delta+3\varepsilon)$ for the mark at $t$. Here Alice has assigned a reading at *every* label, so the chains bracket its value there even at a jump. The verifier can choose the landmarks after the observations arrive.

To certify coverage from just the openings, suppose they hit every ordinary open interval of width $w<1-\theta$ in $[0,\theta)$. There are no internal gaps or end margins longer than $w$ on this lower arc. Restricting to $[0,1-\theta)$ preserves that property, since this subinterval is longer than $w$. These are H openings. Translating their starts by $\theta$ gives the silent second starts on $[\theta,1)$, with the same gap and margin bounds. Across either join the gap is at most $2w$, so the full set of covered starts has circular covering radius at most $w$. Take 105 alternate calls beginning at $9/8$. Count each opening once and, on each H, add the second departure $3x/2$ from its opening $x$. The 105 openings and 74 silent departures give 179 distinct starts. In phase these are the net $S$ for this record. Sorting their native labels, including the gap back across home, gives a whole-circle covering radius below $0.00375$ turns. Appendix B also checks the bound $w=0.01$ on opening gaps, which works from either initial toggle. If the returns settle within tolerance, $\delta=0.01$ is available.

Suppose a finer record supplies $\delta=\varepsilon=10^{-6}$ turns. The verifier can then take $N=665$ auxiliary landmarks of the known rotation to bound $G_N$. Inserting that gap and those finer tolerances gives an error below $0.006186$ turns. Appendix B checks the landmark gap separately. A different finite record, more sparsely spread or measured less closely, earns a different enclosure. All the inequalities use the same rooted scale on both sides of a handoff.

### 12. Later news about an earlier error

Pick up the two slips from §3.5. This time Dido hands them to a new listener. The first names the halving where she joined Eve's walk. The second names the closing of G–H–H. With them she passes a lower bound of $19/256$ on the logarithmic distance between the two. Either bookmark could still have the larger Day error. The next receiver hears H. Both bookmarks are behind her. What did she just learn about them?

#### 12.1. Compare the advances

Put $D(x)=\log_2 x-(x-1)$. For two positions $u<v$ in the binade, subtract the two errors to get

$$
D(v)-D(u)=\log_2(v/u)-(v-u).
$$

The first term measures the advance on the log-circle from the smaller coordinate to the larger. The second measures the same pair on the affine scale. Whichever advance is greater tells Dido which endpoint has the greater error. She compares the two positions on one binade, even when Eve took a longer way around the circle to get from one to the other. (*Lean* · [the change in Day’s error][lean-DayComparison-advance_difference])

**Claim 12.1 (Consecutive halvings).** For the two ends of one witnessed return on the $3/2$ walk, G gives the greater Day error at the opening and H at the closing.

All post-halving positions lie in $[1,3/2)$. On G the opening $x$ is at least $4/3$ and the closing is $3x/4$. On H the opening is below $4/3$ and the closing is $9x/8$. Indeed, one multiplication takes a G opening to the halving threshold or beyond, and on H the second multiplication reaches it since $(3/2)^2>2$. Write $\theta=\log_2(3/2)$. The error change from opening to closing is $\theta-1+x/4$ on G and $2\theta-1-x/8$ on H. The integer comparisons $3^8<2^{13}$ and $3^{12}>2^{19}$ give $\theta<5/8$ and $\theta>7/12$. Hence the first change is less than $5/8-1+3/8=0$ and the second exceeds $2(7/12)-1-(4/3)/8=0$. Dido can answer at closure from the tag. (*Lean* · [which end of a return has the larger error][lean-DayComparison-return_comparison])

<a id="saved-bookmark"></a>

#### 12.2. Save the question with the calculation

Dido joins at a witnessed halving on the walk begun at 1. She knows the multiplier and receives a truthful G or H for every successive return from there. She names the opening, then gives a distinct name to a later witnessed halving. The two names let her point back to the two occurrences in her record. Her calculations receive neither native coordinates nor the root tick, and they have no input from Alice's ruler or the private controller.

Let $x$ be that first position, unknown to Dido. Start with $a=1$ and $[\ell,h)=[1,3/2)$. On G multiply $a$ by $3/4$, and on H multiply it by $9/8$. The current position is now $ax$. As it is another halving arrival, tighten the bounds on the original $x$ by replacing $[\ell,h)$ with

$$
[\ell,h)\cap[1/a,\,3/(2a)).
$$

This test captures the tag itself. For the preceding position $y\in[1,3/2)$, the next candidate $3y/4$ is in the band exactly when $y\ge4/3$, and $9y/8$ is in it exactly when $y<4/3$. At selection of the second bookmark, freeze $b=a$. When the running $a$ changes again, the two selected positions are still $x$ and $bx$. In increasing coordinate order the native span $d=|b-1|x$ lies in $[|b-1|\ell,|b-1|h)$, and the logarithmic span is $\lambda=\log_2 r$ for $r=\max(b,1/b)$. Both selected positions lie in $[1,3/2)$, so $1\le r<2$. At selection Dido bisects $[0,1)$ eight times for $\lambda$. At a midpoint $p/q$ she compares the integer powers obtained by clearing denominators in $2^p\le r^q$. If the inequality holds, she keeps the upper half, including its lower edge. Otherwise she keeps the lower half, excluding its upper edge. She passes the two names, the running $a,\ell,h$, the frozen $b$, and the two log edges. The next receiver uses each new tag to tighten the opening interval and make one more bisection. (*Lean* · [bounds on the opening position][lean-HalvingBookmarks-opening_spec] · [bounds on the logarithmic span][lean-BookmarkReceiver-logCell_spec] · [the record of the two bookmarks][lean-HalvingBookmarks-pair_record])

**Claim 12.2 (A definite answer is sound).** At every prefix, compare the two half-open enclosures. If the native upper edge is at most the log lower edge, name the bookmark with the larger coordinate. If the log upper edge is at most the native lower edge, name the bookmark with the smaller coordinate. Otherwise wait.

Each update contains the actual $x$ by the return rule and the actual $\lambda$ by the power comparison. The bookmarks have distinct positions, since repeating a coordinate would make a positive integer multiple of the irrational $\theta$ a whole turn. Thus $|b-1|>0$ and the native span has an open upper edge too. The first test gives $d<\lambda$, the second $\lambda<d$, including when the compared edges coincide. The sign of $\lambda-d$ gives the winner by the advance identity. When $b<1$ the larger coordinate is the *first* bookmark. (*Lean* · [correctness of a definite verdict][lean-HalvingBookmarks-verdict_sound])

#### 12.3. Use the saved lower edge

**Claim 12.3 (The fourth report).** The G–H–H record leaves the winner undecided. A fourth report of H makes the first bookmark win using the log lower bound already in the handoff.

G gives $4/3\le x<3/2$. Its closing is in $[1,9/8)$, so the next tag is H and brings the current position to $[9/8,81/64)$. The third tag is therefore H as well. At that closing $a=b=243/256$, and the enclosures are

$$
d\in[13/192,39/512),\qquad
\lambda\in[19/256,5/64).
$$

They overlap. Box the frozen $b=243/256$ and the two saved log edges $19/256,20/256$. Leave that box alone when the fourth H arrives. Multiply the running $a$ by $9/8$ to get $2187/2048$. The new arrival satisfies $ax<3/2$, so $x<1024/729$. Use the boxed $b$ to bound $x-bx=13x/256$. Which saved log edge can you put above this span?

$$
x-bx<\frac{52}{729}<\frac{19}{256}\le\log_2(256/243).
$$

The first bookmark has the greater coordinate, so Dido names it. The ninth bisection would lower the log upper edge to $39/512$. Her verdict has already used the old lower edge. Appendix B gives the rational state and power comparisons for the handoff. (*Lean* · [the saved G–H–H record][lean-BookmarkTrace-worked_handoff] · [the fourth report decides the pair][lean-BookmarkTrace-fourth_report_with_saved_log])

To verify that the public record admits both winners, start one trial at rooted arrival 11 and another at rooted arrival 42. Each is a witnessed halving. Both give G–H–H and the same exact logarithmic span. At arrival 11 the first bookmark wins, and at arrival 42 the second wins. The next tag on the first run is H. The reader can compute these coordinates. Dido names the two occurrences by their roles, the opening and the third closing. These names and her calculation agree between trials through report three. Even an exact log span would leave her waiting then. (*Lean* · [the same three reports with opposite winners][lean-BookmarkTrace-opposite_histories])

#### 12.4. Wait for the two spans to separate

**Claim 12.4 (Pointwise decision).** For any two distinct witnessed halvings chosen in this order on the rooted walk, Dido eventually names the bookmark with the greater Day error and gives the same answer at every sufficiently late prefix.

The future halving arrivals are dense in $[1,3/2)$. In fact, the $s$th halving arrives at tick $n=\lceil s/\theta\rceil$. By the turn identity from §2, its log position divided by $\theta$ is $n-s/\theta=\{-s/\theta\}$. Since $1/\theta$ is irrational, the density of irrational rotation applies also after any finite initial segment. In the enclosure calculation a visit at $y=ax$ near 1 brings the candidate lower edge $x/y$ near $x$. A visit near $3/2$ brings the candidate upper edge $(3/2)x/y$ near $x$. The intersections keep both improvements. Thus the width of the native enclosure tends to zero. For this general decision the receiver continues bisecting the log cell once per report. After $k$ more reports its width is $2^{-(8+k)}$. (*Lean* · [dense openings at regularly spaced halvings][lean-HalvingVisits-spaced_openings_dense] · [the opening interval shrinks to a point][lean-HalvingBookmarks-opening_width_tendsto])

Both positions are rational by the multiplication and halving rule, so $d$ is rational. Their ordered ratio is rational and strictly between 1 and 2, so its binary logarithm $\lambda$ is irrational. The gap $|\lambda-d|$ is therefore positive. Once the sum of the two enclosure widths is smaller than that gap, the enclosures must be separated. They remain separated as the bounds tighten. [Proposition 2.2](#rational-multiplier) · (*Lean* · [distinct bookmarks cannot tie][lean-HalvingBookmarks-no_tie] · [a verdict after finitely many reports][lean-HalvingBookmarks-verdict_eventually] · [the larger error for any two bookmarks][lean-HalvingBookmarks-compare_bookmarks])

#### 12.5. How long can two records agree?

**Claim 12.5 (No uniform report deadline, paper corollary).** Fix the second bookmark at the G–H–H closing. For every $N\ge0$ there are two rooted openings with identical public tags through G–H–H and the next $N$ reports, whose winning bookmarks differ.

A freely chosen opening $x\in[1,3/2)$ produces G–H–H exactly when $4/3\le x<3/2$, by the return map in §12.3. On the walk begun at 1 only the actual halving arrivals in that interval are openings. Try its left endpoint. From $4/3$ we get G to 1, H to $9/8$, then H to $81/64$. Yet from the root each multiplication by $3/2$ and each halving keeps the denominator a power of two. Eve never stands at $4/3$.

On the parameter interval the selected positions are $x$ and $243x/256$, and

$$
D(x)-D(243x/256)=\log_2(256/243)-\frac{13}{256}x.
$$

Its unique zero is $x_*=(256/13)\log_2(256/243)$. The worked rooted openings on opposite sides of the comparison put $x_*$ strictly inside $[4/3,3/2)$. The ratio $256/243$ is rational and lies strictly between 1 and 2. Its stride is therefore irrational, and so is its nonzero rational multiple $x_*$. [Proposition 2.2](#rational-multiplier)

Make a second strip for a player who starts at the tie. After a common prefix $w$, both labels have been multiplied by the same positive rational $a_w$. The next tag compares the original label with $4/(3a_w)$. On which side is the tie? Write the cut as $r/s$. To compare $x_*$ with it, compare $256^{256s}$ with $243^{256s}2^{13r}$, two integers. There is no equality. Write the tie's next tag beside the one Dido heard.

Suppose Dido hears H where the tie gives G. Her opening lies below the cut and the tie above it. She can give the opening slip back as the winner. If she hears G against H, the third closing wins. While the words agree, keep the part of the opening interval on the indicated side of each cut. Sometimes the whole interval survives. Its edges are rational and the tie lies strictly inside. Density gives a rooted halving opening on each side of the tie in that very interval. Thus the first different tag is the earliest verdict the reports allow. For each actual pair Claim 12.4 eventually gives a definite verdict, so that tag must come. Try proposing a deadline. Trace the tie just that far and take the two actual openings still on opposite sides. The verdicts differ and all the tags up to the deadline agree. (*Lean* · [irrational stride for a rational multiplier][lean-CarryClock-rational_factor] · [dense openings at regularly spaced halvings][lean-HalvingVisits-spaced_openings_dense])

Would the 46-space board have told the listener more? Lay six slips over the multiplication positions from the opening through the third closing. At rooted ticks 30 and 42 one optimal ruler can show the very same six readings, $24,4,32,13,40,21$. Yet the opening wins at 30 and the closing at 42. You can insert the slips among the writer's marks in native order to check both trials on that one board. [The two insertions](#the-writers-46-space-hoop)

At the near return in §7, one observer waited for a carry mismatch and the other for a count residual to leave a closed turn. Here Dido waits for two spans of a fixed pair to separate. The ratio is already known at selection. It is the unknown original opening, and hence the native span of that pair, that new tags can locate.

<a id="bookmark-tally"></a>

#### 12.6. Give each opening one vote

Every actual case ends, but there is no deadline for them all. Are the long waits rare enough that the average is finite?

When we met Poincaré in §2.1, each tick of Eve’s walk counted once toward the halving rate. Bowen’s question in §9.1 was how much weight to give each observation. Suppose one opening keeps Dido waiting ten more reports. Would you give that opening ten rows on the tally sheet, or one?

Run Eve’s exact walk from 1. Give one row to each actual halving opening that begins G–H–H, in occurrence order. Dido bookmarks that opening and the third closing. She hears only the successive tags from the opening. The root tick and the native coordinate are covered. Count **additional reports**, starting at zero just after the third closing. Call the wait $T$. It ends as soon as every rooted opening compatible with the word heard so far has the same winning bookmark. A receiver might do more bisections in §12.2. Here we count how long the reports themselves leave two answers possible.

**Make the strip.** Mark the eligible interval from $4/3$ up to $3/2$, with the right end open. Use a logarithmic scale, placing $x$ at $u=\log_2(x)/\theta$ with $\theta=\log_2(3/2)$. Mark the tie $x_*=(256/13)\log_2(256/243)$ on it. The opening wins to its left and the third closing wins to its right. Shade the whole strip after G–H–H. The fourth report cuts at $1024/729$ (§12.3). Which piece still allows both winners? After each new report keep shaded just the interval whose word still leaves that choice open.

Put a dot on your strip for each of the first seven eligible openings. Number them as they occur. To locate them, the player keeping the tape can start at 1 and stop at halving arrivals $6,11,18,23,30,35,42$, counting from the first multiplication. Reading left to right you meet dots 2, 4, 6 before $1024/729$, then dots 1, 3, 5 before $262144/177147$, then the tie, then dot 7. Reports four through six leave the part from $1024/729$ to the upper end shaded. At report seven the lower edge moves to $262144/177147$. It stays there through report twelve. To make the cuts yourself, start at the seam $v=1$ and undo one report at a time. Below $9/8$ only G could have landed at $v$, so go to $4v/3$. Otherwise undo H by going to $8v/9$. Mark a cut when it lands on your strip. Change the shading when it enters the interval containing the tie. [Check the edges](#tally-key)

**Make the tally.** Stop at ten columns. Put a stroke in column $j$ exactly when the row needs at least $j$ additional reports. To fill column one, look at the shading *before* report four. Cover the table and follow each dot down your strip. Count the strokes across the rows, then down the columns.

| Row | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| ---: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 1 | $\vert$ | $\vert$ | $\vert$ | $\vert$ | | | | | | |
| 2 | $\vert$ | | | | | | | | | |
| 3 | $\vert$ | $\vert$ | $\vert$ | $\vert$ | | | | | | |
| 4 | $\vert$ | | | | | | | | | |
| 5 | $\vert$ | $\vert$ | $\vert$ | $\vert$ | | | | | | |
| 6 | $\vert$ | | | | | | | | | |
| 7 | $\vert$ | $\vert$ | $\vert$ | $\vert$ | $\vert$ | $\vert$ | $\vert$ | $\vert$ | $\vert$ | $\vert$ |

Across the rows, $4+1+4+1+4+1+10=25$. Down the columns, $7+4+4+4+1+1+1+1+1+1=25$. That is $25/7$ strokes per row, with the seventh row at the edge of the paper. At width $W$ each row contributes $\min(T,W)$. Divide either count by the number of rows. The mean is the sum, through column $W$, of the fractions of rows carrying a stroke.

What if we timed the receiver from §12.2 on those same openings? On rows 1, 3 and 5 the seventh report already puts the whole opening interval below the tie. Its scheduled bisections use three more reports on each of those rows. At width ten that receiver would mark 34 strokes. Our sheet stops a row when the tags settle its winner. [The two clocks](#tally-key)

**Where to put the next cut.** On H the next opening is $9x/8$. Its $u$ increases by $\log_2(9/8)/\theta=2-1/\theta$. Call this step $\alpha$. On G the factor is $3/4$, and $u$ increases by $\alpha-1$. Thus from halving to halving the strip makes one rotation by $\alpha$ modulo one. G is the wrap of this rotation, when $u\ge1-\alpha$. One step here is one report. Eve’s original clock counts multiplications and the calling rule of §11.1 takes every second halving.

Each G counts one crossing of the seam. Starting at $0\le u<1$, the number of G’s in $j$ reports is therefore $\lfloor u+j\alpha\rfloor$. Slide the starting point along the strip. This count ticks up at $\{-j\alpha\}$. Hearing a word of $m$ reports fixes all its prefix counts, and their successive differences give the word back. A count $g$ at report $j$ restricts $u$ to $g-j\alpha\le u<g+1-j\alpha$. Their intersection is again an interval, and crossing any cut changes a count. So the cuts are $0,-\alpha,\ldots,-m\alpha$ modulo one, with one word per gap, including its left edge. They are distinct because $\theta$ is irrational, hence so is $\alpha=2-1/\theta$.

Write $J=[1-\alpha,1)$ for the initial G–H–H interval in $u$. By §12.5 the tie is internal and irrational in *native* coordinates, while the cuts in those coordinates are rational. The tie is inside one gap $I_m$ for every $m\ge3$. Actual rooted openings occur on both sides of the tie in that gap by §12.4. Every other gap in $J$ lies wholly on one winning side. This proves the shading rule and tells us exactly which rows have $T>n$. They are the openings in $I_{3+n}$.

**How often does a column get a stroke?** Take a convergent $p/q$ of the one-report angle $\alpha$. In any block of $q$ successive halving openings, each dot misses its polygon partner by less than $1/q$. By the [regular-polygon comparison](#polygon-count), the fraction in any half-open arc differs from its length by at most $3/q$. Count $M$ successive openings in whole blocks. What can the discarded final block cost? Fewer than $q$ visits, so the error in the fraction is at most $3/q+q/M$. First take $q$ large, then $M$ large. The limiting fraction is the arc’s length in $u$.

Apply the count to both $I_{3+n}$ and $J$. A positive fraction $|J|=\alpha$ of the openings earn rows. Stop the count at the opening of the last row you want. Dividing the two counts gives
$$
\lim_{R\to\infty}\frac{\#\{\text{first }R\text{ eligible rows with }T>n\}}{R}
=\frac{|I_{3+n}|}{|J|}.
$$
The walk gives column $n+1$ its weight, the ratio of these two lengths in **normalized logarithmic phase**. At any fixed width we can add the column fractions, just as we did at width ten.

**Find the comma on your sheet.** Keep the cut made by seven reports. Its distance $e=7\alpha-2=(12\theta-7)/\theta$ below the seam is the twelve-fifths comma from §2.3, measured in units of the opening strip. The shaded interval is $[1-e,1)$. How many more columns could you fill with exactly the same strokes before a new cut enters?

Use the two approximations $7/12<\theta<24/41$ from §6.4. On the report clock they give $7\alpha-2=e>0$ and $24\alpha-7<0$. A cut entering the shade needs $0<j\alpha-i<e$ for some integer $i$. How many copies of $(7,2)$ and $(24,7)$ make $(j,i)$? Take $a=7j-24i$ and $b=7i-2j$. Multiply back to check, using $49-48=1$. Their combined error is $ae+b(24\alpha-7)$. Could either coefficient be zero or negative? If the first is positive and the second nonpositive, the error is at least $e$. If the first is nonpositive and the second nonnegative, the error is at most zero. Two nonpositive coefficients cannot give $j>0$. Both must be positive, so $j\ge7+24=31$.

Run the backward rule to 31. Its cut $2^{83}/3^{52}$ falls between dot 7 and the seam, above the tie. Through reports 7 to 30 the same rows therefore fill columns 5 through 28, a rectangle 24 columns wide. It contributes $24e/|J|$ to the limiting strokes per row. At report 31 an opening beyond the new cut can first certify a win for the third closing. That takes at least 28 additional reports. [Check the two edges](#tally-key)

**Can the columns run out of strokes fast enough?** Put the cuts $-j\alpha$ beside their polygon marks $-jp/q$. For two cuts whose indices differ by $1\le d\le q/2$, their polygon marks are distinct and at least $1/q$ apart around the circle. Subtract the two displacements. Their *relative* error uses only $d$ copies of the step error, at most $d|\alpha-p/q|<1/(2q)$. Thus through depth $m\le q/2$ every gap between cuts, including the one containing the tie, has length at least $1/(2q)$.

Draw one group of columns for depths $\lceil q/4\rceil$ through $\lfloor q/2\rfloor$. For $q\ge16$ there are at least $q/8$ of them. Skip to a denominator above $2q$ for fresh columns. Try 24 and 179. On the first 9,126 halving openings their groups give $3{,}308+10{,}294$ strokes on 2,651 rows. How can we guarantee a gain on later rows too? Take $g$ disjoint groups and stop at the last column. Now take a further convergent denominator $Q\ge12\max q$. In *every* block of $Q$ halving openings the polygon comparison puts at least $Q/(2q)-3\ge Q/(4q)$ strokes in each column of the group for $q$. All those openings earn rows. The group contributes at least $Q/32$ strokes per block.

Count $M$ successive halving openings. Keep the strokes in the $\lfloor M/Q\rfloor$ full blocks alone, but allow all the eligible rows, at most $M$, in the divisor. The strokes per row are at least $gQ\lfloor M/Q\rfloor/(32M)$ once there is a row. Choose $g/32$ above the proposed average. Enough full blocks then put even this lower count above it. The width was fixed before a single row was counted. Each full row is at least as long as its entry on the sheet, and ends by Claim 12.4. [Column numbers and integer endpoints](#tally-key)

**Theorem 12.6 (paper proof). Every row ends. Yet for any proposed average, a sufficiently wide tally sheet already exceeds it in the long run.**

### 13. The first guess, seen again

#### 13.1. Two rulers on the hoop

On $1\le u\le2$ the binary-address marks divide the interval of labels into equal pieces. At every depth $n$, $1+j/2^n$ has the prescribed phase $j/2^n$. Order traps the reading at any $u$ between the two neighboring marks at that depth. Their separation tends to zero, giving the affine ruler $u-1$. On the same hoop with the multiplication clock, equal payments at dense checked starts give the logarithmic ruler by §10. The two tests measure spacing of different objects. (*Lean* · [equal dyadic spacing forces the affine scale][lean-CarryClock-dyadic_marks_force_affine] · [the dense-start criterion][lean-DenseChecks-recognizes_iff_dense])

**Claim 13.1 (The largest separation).** The difference $D(u)=\log_2u-(u-1)$ has a unique maximum at $c=1/\ln 2\in(1,2)$.

The derivative on the positive line is $D'(u)=1/(u\ln2)-1$. It is positive below $c$ and negative above it. Since $1/2<\int_1^2 dt/t=\ln2<1$, the maximum lies in the interior of the binade. The rulers meet at both ends and $D(u)>0$ between them. The peak separation is about $0.0861$ turns. For $0<u<v$, a certified $D(u)\le D(v)$ places $u<c$, since beyond the peak the error strictly decreases. A certified $D(v)\le D(u)$ places $c<v$ by the increasing part of the curve. A tie brackets the peak from both sides. Dido's bookmarks give comparisons of this kind, while the derivative identifies the peak itself. (*Lean* · [bracketing the peak error][lean-DayComparison-bracket_peak] · [the unique maximum of Day’s error][lean-DayComparison-strict_maximum]) · [Day, §4.3, fig. 3][day-eta]

#### 13.2. Erase the hexadecimal constant

For the exact logarithm, taking a reciprocal square root means negating and halving a reading. The positive normal binary32 input already has a reading of a different kind. Write $x=2^k u$, $1\le u<2$, and put $S=2^{23}$. Its fraction field is $S(u-1)$ and its exponent field is $k+127$. If $I$ is the integer obtained by reading the same bits as an unsigned word, and $B=127S$ is the word for $1.0$, then

$$
(I-B)/S=k+(u-1).
$$

Call this binade-by-binade ruler $A(x)$. Its slope is constant within a binade and it gives the right reading at each power of two. Removing the bias, negating and halving, and restoring the bias gives the untuned word, before integer rounding,

$$
B-\frac{I-B}{2}=\frac{3B}{2}-\frac{I}{2}.
$$

Here $B=\texttt{0x3F800000}$ and $3B/2=\texttt{0x5F400000}$. Right-shifting the nonnegative input word gives $\lfloor I/2\rfloor$. The untuned instruction subtracts that integer from $\texttt{0x5F400000}$ and reads the resulting word as a float. For odd $I$ it rounds the ideal output word up by half a code step. The shift implements negated halving in combination with subtraction. The fraction bits and exponent have already supplied the coarse coordinate. [Coonen, pp. 2–3][coonen-pseudolog] · [Day, eqs. (3)–(6), (62)][day-pseudolog]

An offset in the coarse relation $A(x)+2A(y_0)=c_0$ changes the ideal integer constant to $3B/2+Sc_0/2$. The Quake listing uses $\texttt{0x5F3759DF}$, which reduces the untuned word by $\texttt{0x0008A621}$. The exponent bias explains the untuned constant and the chosen intercept explains the offset in this model. To see how good an untuned seed can already be, write $v$ for the normalized significand of $y_0$. In the ideal coarse relation, $\log_2(y_0\sqrt{x})=c_0/2+D(v)+D(u)/2$. At $c_0=0$ this lies between zero and $3D(1/\ln2)/2$, so the relative error before word rounding is less than ten percent. The bit shift determines how the ideal word is rounded. [Day, §3, listing 1 and §9.1, eq. (62)][day-constant] · [Coonen, pp. 3–5][coonen-constant]

Kahan's square-root construction uses positive halving in the coarse logarithmic picture, since $\log_2\sqrt{x}=\tfrac12\log_2x$. He recalled getting about three significant bits from the first integer operations on the IBM 7090 and then refining by Newton iteration. Coonen places that construction in the history of guess-and-iterate methods. The Quake line applies the negative half to get a *reciprocal* square-root guess. [Coonen, p. 5][coonen-history] · [Kahan, oral history, pp. 79–80][kahan-history]

#### 13.3. Make the guess earn its keep

For the reciprocal square root, Newton's method on $y^{-2}-x$ sends the positive guess $y_0$ to

$$
y_1=y_0\left(\frac32-\frac12xy_0^2\right).
$$

Write $y_0=x^{-1/2}(1+\delta)$. In real arithmetic the new relative error is $-\tfrac32\delta^2-\tfrac12\delta^3$. The linear error cancels, giving a quadratic improvement for a sufficiently good guess. A constant chosen to minimize the peak initial error faces a different objective from one chosen to minimize the peak after this map. The rounded evaluation of the map is another specified computation. The Quake listing uses one Newton step. [Day, §3, listing 1 and §§8–9][day-newton] · [Coonen, p. 4][coonen-newton]

Day also allows a freely chosen polynomial for the correction. With $z=xy_0^2$, the exact correction factor is $z^{-1/2}$. If it is replaced by $p(z)$, the final relative error is $\sqrt z\,p(z)-1$. For a prescribed degree in real arithmetic, put $t=z/z_{\min}$ and $q(t)=\sqrt{z_{\min}}\,p(z_{\min}t)$. Choosing $p$ uniformly over the possible $z$ is then choosing $q$ to minimize the peak relative error on $[1,z_{\max}/z_{\min}]$. With all coefficients free, a smaller ratio gives a smaller interval on which to solve the same problem. For the ideal reciprocal-square-root seed in real arithmetic, with the degree prescribed and all correction coefficients free, Day minimizes $z_{\max}/z_{\min}$ over the seed intercepts. He obtains $c=-1/2$ as an optimal intercept, our $c_0$. What word does that give in $3B/2+Sc_0/2$? Compare your division with his equation (62). Newton fixes the correction polynomial, and machine rounding enters when the instructions run. As with the midpoint and mediant in §8, the choice of a best first report begins with the question it must answer. [Day, §4.2, eqs. (7)–(10), §4.4, eq. (44), §7.2 and §9.1, eq. (62)][day-refinement]

#### 13.4. Return the chalk

> "You best start believing in ghost stories, Miss Turner...
> you're in one."
> — Hector Barbossa

**A 24-notch hoop.** Eve starts at 1, takes a pure fifth each tick, and halves the product whenever it reaches 2. Number the notches $0$ through $23$. Alice may choose any one fixed increasing scale. She places 1 at notch 0 and $3/2$ at 14. The finitely many labels placed at notches must have their native order clockwise, and the scale can interpolate between those labels. Dido keeps the first piece of 14 spaces. At a later halving Dido sees notch 4. At the next halving she sees notch 8 and hears H, two moves and one wrap. The middle arrival was silent. Give a partner just that record. Did both moves pay 14 spaces? Ask them to defend the verdict with chalk, and, if two placements of the middle label fit, to draw both and name one observation that would tell them apart.

**Keep the middle mark covered.** After your partner’s verdict, you may replay the two moves to test for equal payments. Start a second counter at zero, counting up one for every space Alice travels. On this replay the middle tick switches the counter to counting down one per space. Alice keeps moving forward. Dido reads the counter only at the end. Try middle notches 17, 18 and 19. Which two trials have the same sum of squares from §3.3? Can the counter tell them apart?

**A blank hoop.** Eve's stride $\theta=\log_2m$ is irrational. Alice fixes one nondecreasing $f:[1,2)\to[0,1]$ with $f(1)=0$. The checked moves start in every open interval and each pays the retained piece $\rho=f(m)$. Someone points to a label Eve has never visited. Could Alice have put it in the wrong place? Hand over the chalk and ask for the argument with the book closed.

Keep the writer's side in Appendix B covered until both verdicts are in. Ask why the affine ruler gave the machine a useful first guess. Now choose a comparison on either hoop. Write down just what Dido witnessed, cover the rest of the play, and hand over the chalk. Your partner must show how the record decides the question or draw two plays that fit it and give different answers. If there are two, let your partner ask for an observation that would tell them apart. The person who answered sets the next question and hands the chalk on.

<a id="135-fable-takes-the-chalk"></a><a id="fable-takes-the-chalk"></a>

#### 13.5. What must we keep for the next question?

Same 24 notches, same piece of 14. Start a fresh drawing with 1 at 0 and $3/2$ at 14. Alice chooses the rest of her increasing scale and keeps it for this play and its replays. At a halving Dido sees notch 12. She hears G at the next halving. The mark at G is covered, as is the silent mark one tick later. At the close she hears H and sees notch 6. Three moves, two wraps.

On the board replay start the counter at zero, counting up by the distance Alice travels. Half a space counts half. G switches the counter to counting down. At the silent arrival a private signal switches it back up. Alice keeps moving forward. Dido reads the counter only at the end. It shows 14. Did all three moves pay 14?

Give your verdict before you take another replay. Keep that reading of 14. This time you may reverse the counter at just one of the two ticks and give Dido one light at the finish. When would you reverse it, and what should make the light come on?

Suppose you chose G and the equality lamp stayed dark. Hand on Dido’s record and the lamp verdict. Keep the counter face covered. Can the next reader tell which move fell short? If two answers fit, draw them. What else would the counter have to remember?

### 14. Conclusion

One last sum for the board. Write $9.8\times10^2+3\times10^1$. What do the $8$ and the $3$ count? Tens. Three tens make $0.3$ of a hundred. We have $9.8+0.3=10.1$ hundreds, which we write $1.01\times10^3$. Dido is counting turns, and when we count tens like that, so are we.

Go back to the two numbers we started with. In base ten a full turn of the hoop takes $1$ to $10$, and the exponents count whole turns. In units of $10^{23}$ the two figures to add are $6.02$ and $1.616\times10^{-58}$. The first $1$ of the smaller number goes in the fifty-eighth place after the decimal point of $6.02$. To three significant digits the sum still reads $6.02\times10^{23}$. On a long enough board you can show where the $1$ went. When we multiplied, we added the exponents. When we added, their difference told us which digits belonged in the same column.

I hope you know that now. I hope the voyage changes who you are. **That** is the beautiful inquisitiveness of the Sciences.

## Acknowledgements

Nothing is ever done alone, though Math can feel awfully lonely sometimes. This work exists because of people who believed in me, even when that wasn't wise, even when I didn't believe in me. Charlotte Lee understood and believed in the coordinative work immanent in arithmetic. Jerome Coonen, decades after noting the "poor man's logarithm" in his dissertation, opened his life to someone obsessed with it. Jeong Dongwoo jumped in to help at a moment where I wasn't sure I still beleived in the endeavor. Those three made this work possible without writing a word in it. 

## Appendix A. Statements and their formal counterparts

Extract `there-and-back-again-referee.zip` and open its PDF or `index.html`. Each proof citation opens its declaration in a local, line-numbered source view. The separately distributed PDF links to the same lines on GitHub. The packet contains the complete `formal/`, `rocq/` and `clients/` directories from Landfall revision `35e83791f2799f7092569e9ae53971596528f3d2`. Lean is pinned to 4.33.1 with its Lake manifest. The Rocq pin specifies core 9.3.0, Stdlib 9.2.0 and OCaml 5.5.2.

Run the following in the extracted `formal/` directory with Git and Elan available. Lake resolves the public dependencies at the revisions in the manifest. For a first build, the cache command below fetches precompiled mathlib dependencies. A populated matching dependency cache also works.

~~~sh
ulimit -n 16384
export LEAN_NUM_THREADS=3
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Base \
  Mathlib.Tactic.Positivity Mathlib.NumberTheory.Real.Irrational \
  Mathlib.Order.PiLex Mathlib.SetTheory.Ordinal.Arithmetic \
  Mathlib.MeasureTheory.Measure.Dirac \
  Mathlib.MeasureTheory.Constructions.BorelSpace.Real \
  Mathlib.Topology.Instances.AddCircle.Real Mathlib.Data.PNat.Prime \
  Mathlib.Topology.Algebra.Group.SubmonoidClosure \
  Mathlib.Topology.Instances.AddCircle.DenseSubgroup \
  Mathlib.Algebra.Order.Floor.Semifield Mathlib.Analysis.Normed.Group.AddCircle
lake build
lake env lean Audit.lean
lake env leanchecker -v Arithmetic
lake env lean ../CheckPaper.lean
~~~

A fresh extraction built 2,298 jobs using the nine pinned dependency checkouts. The Lean audit reports 1,387 declarations and the kernel checker replays 107 project modules including the root. `CheckPaper.lean` prints the types of the 99 Lean declarations cited here.

From the extracted packet root, build the Rocq libraries in a fresh directory. `CheckPaper.v` prints the types and assumptions of all 14 cited Rocq declarations. The last command submits the same table of proposed hidden marks to both kernels.

~~~sh
build=$(mktemp -d)
sh rocq/build-library.sh "$build/lib"
rocq c -q -Q "$build/lib" '' CheckPaper.v
rocq check -silent -Q "$build/lib" '' CheckPaper
sh clients/check.sh clients/three-move-drawings.tsv
~~~

In the correspondence below, paths start at `formal/`. Lean uses total real functions restricted to the indicated interval. `Set.EqOn` asserts equality of their values on that interval. A carry numbered $n$ belongs to the move *out of* $x_n$, so its arrival has index $n+1$.

**2.1. Rooted turn count**  ·  `Arithmetic/CarryClock.lean`

In Lean `orbit m n` is $x_n$ and `turns m n` is $C_n$. The product identity follows from the recurrence for any real multiplier. Taking the floor uses $1\le m<2$, which keeps the orbit on the binade. (*Lean* · [recovering the power from the position and turn count][lean-CarryClock-orbit_pow] · [the turn count as a floor][lean-CarryClock-turns_floor])

**2.2. Rational multipliers have irrational stride**  ·  `Arithmetic/CarryClock.lean`

The input is a rational multiplier strictly between 1 and 2. Lean proves its base-two logarithm is irrational. (*Lean* · [irrational stride for a rational multiplier][lean-CarryClock-rational_factor])

**2.3. Visiting an arc**  ·  `Arithmetic/CarryClock.lean`

The density theorem uses irrational `Real.logb 2 m` and gives a forward visit to every open phase interval with endpoints in $[0,1]$. The translated rotation argument in the text treats tails. (*Lean* · [visits to every open arc][lean-CarryClock-dense_orbit])

**3.1. Lift and cancellation**  ·  `Arithmetic/CarryClock.lean` · `Arithmetic/ConsecutiveCopies.lean`

`stride f m (orbit m n)` is $s_n$. The logarithmic stride identity assumes $m,x_n\in[1,2)$. Example 3.1 uses arrivals 2, 3 and 4 at $m=3/2$. The counterexample covers every pair of post-halving endpoints. (*Lean* · [the sum of successive advances][lean-CarryClock-sum_stride] · [equal logarithmic advances][lean-CarryClock-log_stride] · [the three arrivals][lean-ConsecutiveCopies-three_arrivals] · [two errors with the right total][lean-ConsecutiveCopies-halving_endpoint_counterexample])

**3.3. Timed equality**  ·  `Arithmetic/CarryClock.lean`

Lean takes $g(k)=s_k$ for $0\le k<n$. The inequality holds for real advances, and the equality characterization assumes $n>0$. The passage from turn units to the energy of the circle traversal is the calculation in §3.3. (*Lean* · [the energy bound][lean-CarryClock-energy] · [equality for equal arcs][lean-CarryClock-energy_eq_iff])

**4.1. Addresses and the affine reading**  ·  `Arithmetic/CoordinateReading.lean` · `Arithmetic/CarryClock.lean`

`ReadingPair.mark` names the dyadic point of a Boolean address, with `false` denoting zero. Padding assumes the second word is at least as long. The rigidity theorem prescribes $j/2^n$ for $0\le j\le2^n$, including the lift at 2, and assumes monotonicity on $[1,2]$. (*Lean* · [when two addresses name one mark][d-padding] · [equal dyadic spacing forces the affine scale][d-affine])

**5.4. Action of an unfinished head**  ·  `Arithmetic/SternBrocot.lean` · `Arithmetic/ChangeEvaluation.lean` · `Arithmetic/Continuation/HeadAction.lean`

The endpoint theorems send a cell with address $w$ to the dyadic interval with left endpoint `Reader.address w` divided by $2^{|w|}$. The function `fraction ds u` evaluates the positive digits `ds` at a supplied $u\in[0,1]$. Its image is `ofDigits ds` applied to $Q(u)$, and appending digits composes these actions. (*Lean* · [the left endpoint under the question-mark map][d-q-left] · [the right endpoint under the question-mark map][d-q-right] · [changing coordinates with the tail free][d-conjugate] · [appending digits composes the two actions][d-append])

**6.2. Reconstructing the carry cell**  ·  `Arithmetic/CarryCells.lean`

`cell (read bit N)` holds $a,b,c,d$, with positive denominators and $bc-ad=1$. Under `Produces θ bit`, `bit i` is the carry into arrival $i+1$. At tick $b+d$, the bit at index $b+d-1$ selects the right child on or above the mediant. For $\theta\in[0,1)$ and $N>0$, `Fits` allows the closed residual and `Reproduces` requires the exact floor counts. (*Lean* · [the least possible denominator][d-denominator] · [the carry selects the next cell][d-direction] · [reconstructing the cell from carries][d-read-cell] · [the sharp bounds from the counts][d-extrema] · [which rates pass each test][d-candidates])

**6.3. Digits on three clocks**  ·  `Arithmetic/CarryCells.lean` · `Arithmetic/CarryRateDigits.lean`

With a producing tape and irrational $\theta\in[0,1)$, `qmf_prefix` identifies the dyadic prefix of $Q(\theta)$. In `digit_closure`, a valid stage has an irrational complete quotient greater than one. The two reads are at ticks $q-1$ and $q$, where $q$ is the sum of the endpoint denominators. The recurrence in §6.3 identifies those endpoints with the successive convergents. (*Lean* · [the binary prefix of the question-mark reading][d-q-prefix] · [the tick that closes a digit][d-close])

**6.4. Failure at the root and restarted windows**  ·  `Arithmetic/CarryClock.lean` · `Arithmetic/FreshWindows.lean`

At arrival 53 the turn count is 31 and $7/12$ fails the closed test. The earliest failures for $7/12$ and $3/5$ are calculated in Appendix B. For irrational stride and $W>0$, `FitsFresh` gives each start and each length $1\le d\le W$ its own opening mark in $[0,1]$. (*Lean* · [seven twelfths fails at tick 53][d-seven-twelfths] · [rates that fit every restarted window][d-fresh])

**6.5. A ruler from one rounded lap**  ·  `Arithmetic/NativeCycle.lean`

The integer successor stays on the native grid, agrees with flooring the exact normalized step, and returns $N$ when $3k=4N$. Among the first $N+1$ positions two are equal. Lean checks the seven transitions and the two strict visit counts at $N=16$. (*Lean* · [the step stays on the grid][nc-step_mem] · [rounding the exact step down][nc-step_eq_project] · [landing on the seam][nc-step_at_seam] · [a grid position repeats][nc-repeats] · [the seven moves on the sixteenths grid][nc-sixteenths_lap] · [the two visit counts][nc-sixteenths_counts])

The one-step ratio and phase distance bounds hold for every real arrival $y\ge1$ and every $N>0$. The passage from these bounds to visit fractions on arbitrary laps is a paper proof in §6.5. At any cut, rounding the landings of a lap changes the strict count by at most one. Bracketing a label between exact landmarks gives the bound on the whole rank ruler. Both steps are paper arguments. Appendix B gives a second proof using Galatolo and Sorrentino’s Theorem 2. (*Lean* · [the rounding ratio bound][nc-rounding_ratio] · [the phase error bound][nc-phase_error]) · [Theorem 2][gs-stability]

Lean counts arrivals $1,\ldots,p$. On a closed lap, exchanging the closing arrival for the opening one gives the board count. On even grids the strict $3/2$ test detects exactly the halved moves. The product bound needs only a positive period and return to the start on a positive grid. On even grids Lean gives the resulting logarithmic error bound for the computed reading at $3/2$. (*Lean* · [detecting a halving on an even grid][nc-below_three_halves_iff] · [reading three halves from the count][nc-reading_three_halves] · [the product bound over a lap][nc-cycle_product] · [the error at three halves][nc-three_halves_error])

The scaled biases are integer-lap experiments with logarithms evaluated for display. The low-bit prediction in Appendix B adds a hypothesis about residues within each departure interval. [Experiment and hypothesis](#bias-prediction)

**7.3. The two deadlines**  ·  `Arithmetic/CarryRateDigits.lean`

For irrational $\theta\in(0,1)$, `convergent_exposure` gives the least positive tick at which the older endpoint of stage $i$ fails the closed residual test. Stage $i$ has convergents $i,i+1$. Take $i=9$ here. Normality follows from the cited density theorem. The 100-digit interval and both earliest failures are certified in Appendix B. (*Lean* · [the first tick that rules out a convergent][d-convergent])

**8.1. Two heads with the same terminal value**  ·  `Arithmetic/ChangeEvaluation.lean`

The lists `[2]` and `[1,1]` use terminal tail 0. Appending 2 and terminating supplies $t=1/2$ in question-mark coordinates. The declaration gives the two affine actions for any $t$ and the two numerical outputs. (*Lean* · [two names for one half give different continuations][d-half-controls])

**8.2. Midpoint handoff and the next question**  ·  `Arithmetic/CellMidpoint.lean` · `Arithmetic/CarryCellMidpoint.lean`

The worked words for $m=3/2$ and $151/100$ agree through tick 16. The packet is $71/120$ at tick 12. The decoder inverts the midpoint on any bit tape. Resumption and unique minimax recovery use a producing tape, $\theta\in[0,1)$ and $N>0$, with optimal radius $1/(2bd)$. The next-cut lemma tests every true slope in the current half-open cell at tick $b+d$. (*Lean* · [the handoff at tick 12][d-worked-handoff] · [recovering the endpoints from the midpoint][d-midpoint-decode] · [resuming from the midpoint][d-midpoint-follow] · [the unique minimax report][d-midpoint-forced] · [the mediant survives the next cut for every slope][d-survival])

**8.3. Exact cost of a handoff**  ·  `Arithmetic/Continuation/FixedWidth.lean` · `Arithmetic/Continuation/FirstGap.lean` · `Arithmetic/CircuitInterface.lean` · `Arithmetic/Continuation/Frame.lean` · `Arithmetic/ContinuationMenu.lean`

Lean’s $n=S-1$ counts gaps. The mask has type `Fin n → Bool`, the fixed record has $b$ bits, and `e = true` appends digit 2. If the first differing gap has zero-based index $i$, query $j=n+1-i$ separates the masks. `Handoff.Correct` allows all encoded indices and both selectors. `keepMask` sends all gaps. For the menu, `T : Finset (Fin n)` encodes public lengths $i+1$ and correctness is tested only on their queries. (*Lean* · [the exact fixed width for both selectors][d-exact-width] · [the exact width with digit 2 public][d-appended-width] · [the first differing gap decides a query][d-first-gap] · [the message length lower bound][d-handoff-lower] · [one bit per gap suffices][d-keep-mask] · [the exact cost of a fixed menu][d-menu])

For the second trial, the two `CompleteRecord` modules take a specified observation of the head and a fixed-width message. A total lookup serves both selectors exactly when all legal heads producing each attainable record agree on every legal query. With the scaled stopped integer in hand the least additional width is $\min(S-1,1)$. Its upper bound sends the parity of the number of completed divisions. If that parity is already observed, the decoder takes it directly. The packet’s `clients/CompleteRecord.lean` and `clients/CompleteRecord.v` run the lookup at sum three. (*Lean* · [record agreement][held-lean-agree] · [integer cost][held-lean-cost] · [decoder][held-lean-parity]) (*Rocq* · [record agreement][held-rocq-agree] · [integer cost][held-rocq-cost] · [decoder][held-rocq-parity])

**8.4. An autonomous carry predictor**  ·  `Arithmetic/CarryClock.lean`

The machine has a finite state type, a fixed transition `next`, and a fixed initial state. An irrational logarithmic stride gives $i<j$ with identical states and some $t$ with different carries out of $i+t$ and $j+t$. (*Lean* · [one state with two different futures][d-finite-machine])

**Appendix B. Bits of the framed head**  ·  `Arithmetic/Continuation/ScaledAction.lean` · `Arithmetic/Continuation/Frame.lean`

`answer` selects an unsigned bit of $2^{n+2}H_h(e/2)$, with $n=S-1$. The scaled integer is at most $2^{n+2}$. Encoded indices $j\ge n+3$ therefore return zero. (*Lean* · [the bit selected by the query][d-answer-spec] · [queries above the highest bit][d-unused-index])

**10.1. Recognition by checked starts**  ·  `Arithmetic/Recognition/DenseStarts.lean`

`Recognizes m I` tests `stride f m (orbit m n)` against $f(m)-f(1)$ at each $n\in I$. `DenselyChecked` asks for a checked start in every open interval. `Rooted` includes the zero root and the closed range $[0,1]$. The fixed reading is nondecreasing on $[1,2)$ and the multiplier has irrational logarithmic stride. (*Lean* · [the dense-start criterion][lean-DenseChecks-recognizes_iff_dense])

**10.2. Rate, visited marks and the whole reading**  ·  `Arithmetic/Recognition/OrderedHops.lean`

The first two declarations use a bounded sequence $q_n$ rooted at zero and ordered by the native orbit positions. A common payment on densely started moves fixes the rate, then all the $q_n$. Restricting a fixed nondecreasing $f$ to the arrivals recovers its values on the whole half-open binade. (*Lean* · [the forced stride][lean-DenseChecks-dense_checks_force_rate] · [the marks at visited positions][lean-DenseChecks-dense_checks_force_marks] · [the scale on the whole interval][lean-DenseChecks-dense_checks_force_reading])

In the separate paired checks `experiments/paper-compression/OrderedArrows.lean` and `OrderedArrows.v`, both kernels construct the two finite chains. Given bracketing landmarks and payment bounds, they check the resulting height estimate. Choosing the landmarks, deriving the payment error and supplying the starts for each use in §§6, 10 and 11 are paper steps.

**10.3. The bent middle mark and the general rival**  ·  `Arithmetic/ConsecutiveCopies.lean` · `Arithmetic/Recognition/DenseStarts.lean`

`X 2`, `X 3` and `X 4` are the three arrivals. `firstPiece rival` is $\log_2(3/2)$. The exact error $\log_2(72/67)$ follows by subtracting the two middle readings. `gap_admits_rival` gives a strictly increasing rival with the same first piece for any interior gap $1<a<b<2$. A missed interval meeting the seam contains such a gap. (*Lean* · [the three arrivals][lean-ConsecutiveCopies-three_arrivals] · [two errors with the right total][lean-ConsecutiveCopies-halving_endpoint_counterexample] · [a rival scale in an unchecked interval][lean-DenseChecks-gap_admits_rival])

**10.4. Alternate moves and a dependent multiplier**  ·  `Arithmetic/Recognition/DenseStarts.lean` · `Arithmetic/DependentControl.lean`

The first declaration uses checked move indices $2k$. `DependentControl.multiplier` solves $(m-1)+\log_2m=1$. Its nonzero relation is $X+Y-2$ over $\mathbb Q$. The stride is irrational, so the recognition criterion applies to each set of checked indices for this multiplier. (*Lean* · [checking every other move][lean-DenseChecks-alternate_checks_force_reading] · [the unique multiplier][lean-DependentControl-existsUnique_multiplier] · [the polynomial relation][lean-DependentControl-polynomial_relation] · [irrationality of its stride][lean-DependentControl-stride_irrational] · [recognition on this walk][lean-DependentControl-recognizes_iff_dense])

**10.5. Twelve fifths and the midpoint checks**

The lower bound is a paper count of twelve payments and seven wraps. The exact rational marks in Appendix B attain it on a single nondecreasing scale. Order inside each sixteenth supplies the all-depth bound. [The 46-space construction](#the-writers-46-space-hoop)

**11.1. Dense return openings**  ·  `Arithmetic/HalvingVisits.lean`

`spaced_openings_dense` finds a post-halving opening in $(a,b)$ whose halving number is `first + d * j`, for $1\le a<b\le m$, positive `first` and $d\ne0$. The return opens at arrival $n+1$ after a halving on move $n$. Here $m=3/2$ and $d=2$. (*Lean* · [dense openings at regularly spaced halvings][lean-HalvingVisits-spaced_openings_dense])

**11.2. Settlement under the private controller**  ·  `Arithmetic/MovePassage.lean` · `Arithmetic/SilentPassage.lean` · `Arithmetic/DenseReturns.lean`

Strikes lie in the half-open lifted arc $(a,b]$. `reached_iff` assumes $0<\rho<1$. `SettledReturn` includes a halving gap, contacts on the appropriate moves, arming from actual departures, an exact total and a true aggregate bit. Settlement implies exact payments for every rooted piece. `three_rows` checks both hits and the span, and the two upper readings give the same ordinary return record. `alternate_calls_force_reading` assumes each halving numbered $\mathrm{first}+2j$ opens a settled return of the same rooted nondecreasing $f$. The private signal and the hold at closure are permissions of the game. (*Lean* · [when the move reaches the peg][lean-MovePassage-reached_iff] · [each move in a settled return pays its due][lean-MovePassage-exact_of_settled_return] · [the peg strikes on the three scales][lean-SilentPassage-three_rows] · [what the ordinary return record cannot decide][lean-SilentPassage-no_return_decoder] · [recognition from settled alternate returns][lean-DenseReturns-alternate_calls_force_reading])

**11.3. Finite tolerance**

This is a paper proof. The covering radius $\delta$ concerns the starts of all covered constituent moves on the whole circle. The same $\varepsilon$ bounds the possible shortfall on a credited hit and the error on the total. The $N$ landmarks used to define $G_N$ come from the verifier’s rotation. Appendix B checks the sample bounds by rational arithmetic.

**12.1. Comparing the ends of one return**  ·  `Arithmetic/Bookmarks/DayDifference.lean` · `Arithmetic/DayComparison.lean`

Paper $D$ is `correction`. Lean’s `L` is `Real.logb 2`. When move $n$ halves, its arrival is $n+1$. G closes at $n+2$ and H at $n+3$. The return theorem gives the native coordinate ordering and the strict correction ordering for each tag. (*Lean* · [the change in Day’s error][lean-DayComparison-advance_difference] · [which end of a return has the larger error][lean-DayComparison-return_comparison])

**12.2. Bounds and soundness**  ·  `Arithmetic/HalvingBookmarks.lean` · `Arithmetic/Bookmarks/Enclosures.lean`

The opening is the arrival of a move with `Halves first`. The second bookmark is at report $j>0$ and the verdict uses $k$ further reports. The opening record fields `a`, `lo` and `hi` are $a,\ell,h$. The ratio is `orderedRatio b`, its log cell has undergone $8+k$ bisections, and both upper edges are open. The verdict names the first or second *occurrence in selection order*. (*Lean* · [bounds on the opening position][lean-HalvingBookmarks-opening_spec] · [bounds on the logarithmic span][lean-BookmarkReceiver-logCell_spec] · [the record of the two bookmarks][lean-HalvingBookmarks-pair_record] · [correctness of a definite verdict][lean-HalvingBookmarks-verdict_sound])

**3.5 and 12.3. G–H–H and the fourth report**  ·  `Arithmetic/BookmarkTrace.lean` · `Arithmetic/HalvingBookmarks.lean`

`saved` holds two occurrence names and the report-three calculation. The ordinary H update refines both enclosures. The saved-bound theorem updates only the opening and compares the native upper edge $52/729$ to the retained $19/256$. `Halves 10` and `Halves 41` enter rooted arrivals 11 and 42. (*Lean* · [the saved G–H–H record][lean-BookmarkTrace-worked_handoff] · [the fourth report decides the pair][lean-BookmarkTrace-fourth_report_with_saved_log] · [the same three reports with opposite winners][lean-BookmarkTrace-opposite_histories] · [which move counts as a halving][lean-HalvingBookmarks-Halves])

The two `Short` clients in `experiments/paper-compression/` apply the $1/14$ comparison to the fourth H in §3.5, with real and rational openings respectively. The restored receiver in §12.3 spends the lower bound it already saved.

**12.4. Eventual decision on each pair**  ·  `Arithmetic/HalvingVisits.lean` · `Arithmetic/HalvingBookmarks.lean`

Spacing $d=1$ visits all future halvings. Every later witnessed occurrence has a positive report offset $j$ from the opening. The two enclosures shrink and the spans cannot tie. `verdict_eventually` gives some $N$ for which every $k\ge N$ yields a definite verdict. `verdict_sound` identifies the winning bookmark. (*Lean* · [dense openings at regularly spaced halvings][lean-HalvingVisits-spaced_openings_dense] · [the opening interval shrinks to a point][lean-HalvingBookmarks-opening_width_tendsto] · [distinct bookmarks cannot tie][lean-HalvingBookmarks-no_tie] · [a verdict after finitely many reports][lean-HalvingBookmarks-verdict_eventually] · [the larger error for any two bookmarks][lean-HalvingBookmarks-compare_bookmarks])

**12.5. No uniform report deadline**  ·  `Arithmetic/CarryClock.lean` · `Arithmetic/HalvingVisits.lean`

In the paper proof in §12.5, Proposition 2.2 places the tie at an irrational opening. All cuts for the first $3+N$ reports are rational, and density gives rooted openings on both sides of the tie in the same interval between cuts. (*Lean* · [irrational stride for a rational multiplier][lean-CarryClock-rational_factor] · [dense openings at regularly spaced halvings][lean-HalvingVisits-spaced_openings_dense])

**12.6. Mean wait over the G–H–H openings**

The tie strip in §12.5 gives the earliest deciding report for this fixed pair. The paper proof counts the extra reports needed for agreement among all rooted openings compatible with the public word. The circle rotation, conditional visit fractions and disjoint groups of columns give an arbitrarily large mean on finite-width sheets. The 24 equal columns are a paper calculation for this particular tie. The checked eventual verdict in §12.4 supplies pointwise termination. [Strip and tally indices](#tally-key)

**13.1. The two spacing rules and their largest separation**  ·  `Arithmetic/CarryClock.lean` · `Arithmetic/Recognition/DenseStarts.lean` · `Arithmetic/DayComparison.lean`

The dyadic prescription uses monotonicity on $[1,2]$ and includes both seam lifts. The dense-move theorem uses a rooted nondecreasing scale on $[1,2)$, irrational logarithmic stride and a set of checked move indices. (*Lean* · [equal dyadic spacing forces the affine scale][lean-CarryClock-dyadic_marks_force_affine] · [the dense-start criterion][lean-DenseChecks-recognizes_iff_dense])

Paper $c$ is `peak`. The bracket inequalities assume $0<u<v$. The maximum lies in $(1,2)$ and its value strictly exceeds the correction at every other positive input. (*Lean* · [bracketing the peak error][lean-DayComparison-bracket_peak] · [the unique maximum of Day’s error][lean-DayComparison-strict_maximum])

**13.4. The two board tasks**  ·  `Arithmetic/MovePassage.lean` · `Arithmetic/Recognition/OrderedHops.lean`

The 24-notch example uses an interior piece and counts contact at closure. Its arithmetic is a paper calculation. The blank-hoop argument uses the same rooted order, range and density hypotheses as the rate, mark and reading declarations. (*Lean* · [when the move reaches the peg][lean-MovePassage-reached_iff] · [the forced stride][lean-DenseChecks-dense_checks_force_rate] · [the marks at visited positions][lean-DenseChecks-dense_checks_force_marks] · [the scale on the whole interval][lean-DenseChecks-dense_checks_force_reading])

For the two-move replay, both provers identify the deficit in §3.3 with the square of the signed count. On the blank hoop Lean orders marks issued at arrivals. Rocq starts with a scale assigned throughout the binade and recovers its values from right limits. Appendix B also gives a direct paper argument for the assigned reading at the stranger's label. [Two-move identity in Lean][chalk-lean-two_move_deficit] · [in Rocq][chalk-rocq-two_move_deficit] · [Rocq forcing][chalk-rocq-dense_forces_reading] · [recovering assigned values][chalk-rocq-recover_assigned]

<a id="three-move-checks"></a>

**13.5. Three moves and a covered halving**

The counter identities hold for arbitrary real advances and a retained piece $p$. The rooted examples fix arrival 6 on the $3/2$ walk. Both provers construct a single strictly increasing scale on $[1,2]$ for each drawing, in spaces with endpoints 0 and 24. The verifier uses native positions to construct it. Dido receives the piece, the two endpoint notches, G then H, and the two-switch reading. On the next replay she sees the lamp. Both proofs take the saved reading as a premise for the light. Section 11.2 assumes a private arrival signal to its peg controller during a called return. A chase counter would need access to that signal and to the distance traveled.

| What can the reviewer check? | Lean | Rocq |
| --- | --- | --- |
| Which moves wrap and why is the total 42? | [Rooted moves][chalk-lean-rooted_GH] · [total][chalk-lean-total_of_fits] | [Rooted moves][chalk-rocq-rooted_GH] · [total][chalk-rocq-total_of_fits] |
| What do the ordinary and alternating counts fix? | [Middle and outer payments][chalk-lean-alternating_record_iff] | [Middle and outer payments][chalk-rocq-alternating_record_iff] |
| Which two hidden marks fit? Can one scale realize each pair? | [Exact pairs][chalk-lean-possible_hidden_marks_iff] · [construction][chalk-lean-rooted_realization] | [Exact pairs][chalk-rocq-possible_hidden_marks_iff] · [construction][chalk-rocq-rooted_realization] |
| Can the public record give opposite verdicts? | [Two drawings][chalk-lean-same_record_opposite_verdicts] | [Two drawings][chalk-rocq-same_record_opposite_verdicts] |
| Which single reversal settles the replay? | [First tick][chalk-lean-first_reversal_iff] · [second tick][chalk-lean-second_reversal_iff] | [First tick][chalk-rocq-first_reversal_iff] · [second tick][chalk-rocq-second_reversal_iff] |

Try 2 for the covered halving and 17 for the silent mark. Could they fit? Write the two numbers and your verdict, `yes` or `no`, on a line in a copy of `clients/three-move-drawings.tsv`. Run `sh clients/check.sh my-drawings.tsv` from the packet root with that file. For each row the Lean client imports `Arithmetic.ThreeMoveReplay` and the Rocq client imports `Board.ThreeMoves`. Each kernel checks the claim that such a scale exists or that it is impossible.

For a paper check, keep the worked §13.4 drawing with middle mark 18 as well. In the native order in Appendix B, insert $9/8$ at 4 between the covered halving and the close, $81/64$ at 8 between the close and the opening, and $27/16$ at 18 after the silent mark. With the covered halving at $h$, the enlarged list increases precisely when $0<h<4$. Joining neighbors by straight lines gives all three whole-notch choices in the table in Appendix B. The two `ReplayCounter` clients check the upper bound from $9/8$ at 4. They also let you compare a notch click with a distance on the half-space drawing and try the G switch by itself. For the handoff they check both dark drawings and which comparison locates the short move.

**C.1. Schedules**  ·  `Arithmetic/CheckSchedules.lean`

In Lean, `HasRun j s` means that somewhere in schedule `s` there are $j$ consecutive calls. Eve supplies such a run on her $j$th turn for every positive $j$. Lean proves that every completed schedule with arbitrarily long runs recognizes at irrational stride, and that recognizing schedules are comeagre in the product topology on `ℕ → Bool`. (*Lean* · [recognition from arbitrarily long runs][lean-CheckSchedules-recognizes_of_long_runs] · [recognizing schedules form a comeagre set][lean-CheckSchedules-recognizing_residual])

## Appendix B. Finite certificates and worked records

### The root, the seam and the keyboard (§§2–3)

For $m=3/2$, form $a=3^n$ by repeated multiplication. Choose the unique integer $e$ satisfying $2^e\le a<2^{e+1}$. Then $x_n=a/2^e$ and $C_n=e-n$. At $n=12,41,53$ this gives $e=19,64,84$, respectively. Multiplying out the integer powers gives
$$
1<3^{53}/2^{84}<257/256<3^{12}/2^{19}<65/64,
\qquad 63/32<3^{41}/2^{64}<2 .
$$
For a 24-notch keyboard mark at $x=a/b$, find $j$ with $2^j b^{12}\le a^{12}<2^{j+1}b^{12}$ and write $2j$. Applied to $1,3/2,9/8,27/16,81/64$, the exponents are $0,7,2,9,4$. The 16-notch trial uses two increasing piecewise linear readings through $(1,0),(9/8,2/16),(3/2,k/16),(2,1)$ for $k=8,9$. For a peg at notch $p$, both lifts run from 0 to 18 in notch units, so the full count is $\#\{j\in\mathbb Z:0<p+16j\le18\}$. For $p=9$, the count through the first move is $0$ at $k=8$ and $1$ at $k=9$.

### Binary addresses and the two rectangles (§§4–5)

At depth 3 the address $011$ has $j=3$. At depth 5 the padded address $01100$ has $j=12$. Both name $11/8$ and their upper endpoints are $3/2$ and $45/32$. The square comparisons are $121/64<2<9/4$ and $2025/1024<2$. Appending 1 immediately would give different advances, $1/16$ after $011$ and $1/64$ after $01100$. It would reach $23/16$ with first logarithmic bit 1 in the first case, or $89/64$ with first bit 0 in the second, since $529>512$ and $7921<8192$.

The divisions are $5=2\cdot2+1$ and $5=1\cdot3+2,\ 3=1\cdot2+1$. The common final division is $2=2\cdot1$. With a free tail $u$, the two covered ratios are $1/(2+u)$ and $(1+u)/(2+u)$. At $u=0$ both are $1/2$. At $u=1/2$ they are $2/5$ and $3/5$. In the question-mark coordinate, $H_2(t)=(2-t)/4$ and $H_1(H_1(t))=(2+t)/4$, so appending a completed 2 supplies $t=H_2(0)=1/2$ and gives $3/8$ and $5/8$. The free-tail identity is checked by (*Lean* · [changing coordinates with the tail free][d-conjugate]), and the pair of actions and outputs by (*Lean* · [two names for one half give different continuations][d-half-controls]).

### Carry comparisons and midpoint handoff (§§6 and 8.2)

For integer $n\ge1$ on the $3/2$ walk, find the integer $C_n$ from $2^{n+C_n}\le3^n<2^{n+C_n+1}$. Subtract successive counts to obtain carries. The following table includes every informative tick through 53 as well as the beginning of the tape. The columns use the half-open convention at the upper endpoint.

| Tick $n$ | $C_n$ | Cell | Refinement word |
| ---: | ---: | --- | --- |
| 1 | 0 | $[0,1)$ | empty |
| 2 | 1 | $[1/2,1)$ | $1$ |
| 3 | 1 | $[1/2,2/3)$ | $10$ |
| 4 | 2 | $[1/2,2/3)$ | $10$ |
| 5 | 2 | $[1/2,3/5)$ | $100$ |
| 7 | 4 | $[4/7,3/5)$ | $1001$ |
| 12 | 7 | $[7/12,3/5)$ | $10011$ |
| 17 | 9 | $[7/12,10/17)$ | $100110$ |
| 29 | 16 | $[7/12,17/29)$ | $1001100$ |
| 41 | 23 | $[7/12,24/41)$ | $10011000$ |
| 53 | 31 | $[31/53,24/41)$ | $100110001$ |

The update in §6.2 reproduces the table using just the bits. At tick 5 the upper endpoint $3/5$ first disagrees with the tape because its denominator is 5 and it gives count 3. The preceding four ticks agree since $3/5$ is interior to the preceding cell. At tick 16 the closed cell still contains $3/5$, and tick 17's new upper endpoint is $10/17<3/5$. The lower endpoint $7/12$ agrees with the floor tape through tick 52 because the cell at that tick is $[7/12,24/41)$. Tick 53 puts $7/12$ outside even the closed cell. The keyboard inequalities follow by checking $524288^{51}<531441^{51}<2\cdot524288^{51}$ and $2\cdot524288^{52}<531441^{52}<4\cdot524288^{52}$.

For the midpoint handoff, the sender at tick 12 reports $71/120$, and the receiver decodes $70/120=7/12$ and $72/120=3/5$. The next five carries are $01010$, obtained from counts $7,8,8,9,9$ at ticks 13–17 and count 7 at tick 12. The receiver waits for $12+5=17$ and takes the left child on that zero. The resulting interval is $[7/12,10/17)$. (*Lean* · [the handoff at tick 12][d-worked-handoff])

<a id="one-lap"></a>

### A ruler from one lap (§6.5)

Write $T$ for the exact normalized multiplication by $3/2$ of §2.1. Identify 2 with 1 and take each arrival’s representative $y$ in $[1,2)$. Put $P_N(y)=\lfloor Ny\rfloor/N$. Galatolo and Sorrentino’s discretization projects the output of a map onto the grid at each iteration. Here the grid is equally spaced in the native mantissa. The machine iterates $P_N\circ T$ using the two integer divisions in §6.5. At $3k=4N$ the product reaches 2 exactly and the second division returns $N$. [Galatolo and Sorrentino, §5, pp. 23–24][gs-grid]

To see what one lap measures, use phase $h(y)=\log_2 y\bmod 1$. In this coordinate $T$ adds the irrational angle $\log_2(3/2)$ by §2. For every exact arrival $y$, we have $P_N(y)\ge1$ and $0\le y-P_N(y)<1/N$. Hence
$$
1\le\frac{y}{P_N(y)}<1+\frac1N.
$$
The circular distance between the phases of the two arrivals is at most their difference on the line, $\log_2(y/P_N(y))$. Thus on the whole phase circle the Borel map $h\circ P_N\circ T\circ h^{-1}$ lies within $\log_2(1+1/N)$ of that rotation.

There is also a measure-theoretic route to the limit proved by counting in §6.5. Give each visit on the chosen lap mass $1/p$, where $p$ is its length. One step shifts the visits cyclically, so their phase measure is invariant for the rounded map. As the phase error tends to zero, Theorem 2 of Galatolo and Sorrentino gives weak convergence of these measures to uniform measure on the circle. For $1<x<2$ the arc $h([1,x))$ has length $\log_2 x$. Its two boundary points have zero uniform mass, so weak convergence gives convergence of the actual strict counts divided by $p$. At $x=1$ the count is zero and at $x=2$ it is $p$ on every lap. The choice of lap at one precision places no condition on the next. [Galatolo and Sorrentino, Theorem 2, p. 6][gs-stability]

<a id="fourth-fifth"></a>

**The same ruler on two walks.** The numerators in increasing order are $16,18,20,22,24,27,30$. Each rank counts the entries strictly below its label, so dividing it by seven gives the ruler reading. In lap order the ranks are
$$
0\to4\to1\to5\to2\to6\to3\to0.
$$
Each rise gains four places. Each drop loses three places on a halving, so crediting seven gives four again. Dido’s first piece is $4/7$ of a turn, and every rounded move pays it. (*Lean* · [the seven moves on the sixteenths grid][nc-sixteenths_lap])

Give Eve back her exact fifth. The first three arrivals in §2.1 are the same $24/16,18/16,27/16$, with the same halvings. On move four both walks halve. The rounded arrival is $20/16=80/64$ and the exact one is $81/64$. The strict count at $20/16$ includes only 16 and 18. At $81/64$ it picks up 20 as well, since $80/64<81/64<22/16$. From rank five Dido measures $(7+2-5)/7=4/7$ on the rounded walk and $(7+3-5)/7=5/7$ on Eve’s. The two pitches differ by $(81/64)/(80/64)=81/80$, the syntonic comma. The extra seventh of a turn comes from crossing that one visit. [Mark Lindley, “The Syntonic Comma”][lindley-comma]

<a id="bias-prediction"></a>

### A prediction to try to break

On each grid $N=2^b$, start at $k=N$ and follow the keys to the lap. Choose a fixed interval $[s,t)$ of positive width in the departure mantissas, $1\le s<t\le2$. Give a vote to each departure $x=k/N$ in it. **Prediction.** Within *each such interval*, the fraction of votes in each of the four classes $k\bmod4$ tends to $1/4$ as $b\to\infty$. The strict visit counts in §6.5 tell how many votes the interval gets in proportion to the lap. They leave open how those votes divide among the four classes.

Draw four columns headed 0, 1, 2, 3. Write a stroke under the remainder when the **departure** numerator $k$ is divided by four. Try the short lap at $N=8192$. Start at $k=N$, discard the transient, go around once and cover the repeated closing position. Tally the departures below $4/3$ on one line and the rest on another. To count in a different interval, change the two endpoints in these commands. Run them in the checkout’s `papers/there-and-back-again/` directory or in the extracted referee packet.

~~~sh
python3 ruler_checks.py laps 13 --interval 1 4/3
python3 ruler_checks.py laps 13 --interval 4/3 2
~~~

| Departure $k/N$ | $k\bmod4=0$ | 1 | 2 | 3 |
| --- | ---: | ---: | ---: | ---: |
| $[1,4/3)$ | 3 | 10 | 4 | 5 |
| $[4/3,2)$ | 2 | 12 | 9 | 8 |

What would four equal columns do to the bias? Write $r$ for the fraction of a notch discarded. Below $4/3$ the machine divides $3k$ by 2. Read across the columns and the losses are $0,1/2,0,1/2$. At or above the cut it divides by 4 and loses $0,3/4,1/2,1/4$. Equal columns would give respective means of $1/4$ and $3/8$ of a notch.

A notch costs different amounts around the hoop. If the unrounded landing is $y$, the rounded one is $y-r/N$. The scaled loss $N\log_2(y/(y-r/N))$ lies between $r/(y\ln2)$ and $r/((y-r/N)\ln2)$, by integrating $1/(t\ln2)$ between the two landings. These bounds approach each other uniformly since the stored landing is at least 1. Thus the local weight of the discarded part is $1/(y\ln2)$.

The lap ruler gives $[s,t)$ limiting mass $\log_2 t-\log_2 s$, or $dx/(x\ln2)$ in a narrow strip at departure $x$. Cut each branch into strips. On a fixed strip the hypothesis gives the four proportions, and its least and greatest notch costs bound the weighted loss. Making the strips narrower brings the bounds together. Substitute $y=3x/2$ on the first branch and $y=3x/4$ on the second. The resulting **conditional prediction** is
$$
\begin{aligned}
\lim_{b\to\infty} B_{2^b}
&=\frac{1}{(\ln2)^2}\left(
 \frac16\int_1^{4/3}\frac{dx}{x^2}
 +\frac12\int_{4/3}^{2}\frac{dx}{x^2}\right)\\
&=\frac{1}{6(\ln2)^2}\ \approx\ 0.34689483 .
\end{aligned}
$$
Both integrals are $1/4$, since the integral of $1/x^2$ from $s$ to $t$ is $1/s-1/t$. Compare the longer laps below with the two consecutive precisions first tried on the hoop. [The experiment in §6.5](#rounded-lap)

The periods, wraps and residue votes come from integer transitions. Only the displayed logarithms need approximation.

| Bits $b$ | Period $p$ | Wraps $c$ | $B_{2^b}$ |
| ---: | ---: | ---: | ---: |
| 16 | 2,925 | 1,711 | 0.34313102 |
| 20 | 6,344 | 3,711 | 0.34785732 |
| 24 | 20,256 | 11,849 | 0.34340263 |
| 28 | 1,207,315 | 706,234 | 0.34644323 |
| 32 | 2,908,183 | 1,701,178 | 0.34669805 |

~~~sh
python3 ruler_checks.py laps 12 13 16 20 24 28 32 --interval 5/4 4/3
~~~

The same command counts the full lap for $p$ and $c$ and uses your interval only for the four tally columns. Whether the proportions approach quarters on every fixed strip remains open.

### The two waiting times (§7)

Let $T=10^{100}$. Read these ten groups from left to right, across the first line and then the second, as one 100-digit integer $D$.

~~~text
2610141822 2630343842 4650545862 6670747882 8690949810
2106110114 1181221261 3013413814 2146150154 1581621661
~~~
These digits come from concatenating $4j+2$ in increasing order starting at $j=0$, cutting after the first digit of 170. Thus $D/T<\theta<(D+1)/T$. The lower and upper endpoints differ only in the last place, where the upper ends in 2.

To recover the partial quotients, divide $T$ by $D$, then divide each divisor by its remainder until ten quotients have been recorded. Repeat with $D+1$ as the first divisor. Both endpoints give the same continued-fraction prefix.
$$
[0;\ 3,1,4,1,12,4,13,2,1,\ 448423305416067328364878447059060217069,\ \ldots].
$$
Here is an integer check of the continued fraction and the two deadlines. Start with $(p_{-1},q_{-1})=(1,0)$, $(p_0,q_0)=(0,1)$ and use $(p_i,q_i)=a_i(p_{i-1},q_{i-1})+(p_{i-2},q_{i-2})$. The eighth and ninth pairs are $(8632,33071)$ and $(12791,49005)$. The tenth pair and the next separating pair are as follows.

| Entry | Integer value |
| --- | ---: |
| $p_{10}$ | $5735782499576917197115160216332439236538211$ |
| $q_{10}$ | $21974984081914379426520868298129245937499416$ |
| $P=p_9+p_{10}$ | $5735782499576917197115160216332439236551002$ |
| $N=q_9+q_{10}$ | $21974984081914379426520868298129245937548421$ |

The decimal bounds give three strictly positive integer differences.

- $q_{10}D-p_{10}T$ equals `414298246194126669273500784233108794281385445968520449976`.
- $PT-N(D+1)$ equals `40764654544427769994507229153068126129433379578172504298`.
- $p_9T-q_9(D+1)$ equals `455062900738576414252089927765603441279116954792630453690`.

The recurrence gives $p_9q_8-p_8q_9=1$. The decimal enclosure lies inside the convergent cell, with
$$
p_8/q_8<p_{10}/q_{10}<D/T,\qquad
(D+1)/T<P/N<p_9/q_9 .
$$
As the parameter $v$ goes from $a_{10}$ to $a_{10}+1$, the increasing function $(p_8+vp_9)/(q_8+vq_9)$ runs from $p_{10}/q_{10}$ to $P/N$. Both decimal endpoints are strictly inside this image. Substitution of $1/v$ for the tail after the first nine digits, using the recurrence, proves the first nine floor digits, and $a_{10}<v<a_{10}+1$ proves the tenth for every slope in the enclosure.

For the floor deadline, any different count at a tick $k$ with the entered rate $\rho=p_9/q_9>\theta$ requires a grid point in $(\theta,\rho]$. A point strictly below $\rho$ would be inside $[p_8/q_8,\rho]$, whose determinant is one and whose first interior grid point requires denominator at least $q_8+q_9=82{,}076$. The endpoint $\rho$, in lowest terms, first appears on the grid of tick $q_9$. Since $q_9(p_9/q_9-p_8/q_8)=1/q_8<1$, at that tick
$$
 p_9-1<q_9p_8/q_8<q_9\theta<p_9=q_9\rho.
$$
The counts first differ by one there. The preceding tick has equal counts, so the carries first differ there too. The decimal bounds give
$$
4.5506\times10^{-44}<p_9-q_9\theta<4.5507\times10^{-44}.
$$

For the closed deadline, irrationality places $k\theta$ strictly between its floor and the next integer. A residual outside $[0,1]$ requires a grid point *strictly* between $\theta$ and $\rho$. Now use the determinant-one cell $[p_{10}/q_{10},p_9/q_9]$. Every strict separator is interior to this cell, so its denominator is at least $N$. And $P/N$ is a strict separator by the displayed integer checks. Since $Pq_{10}-Np_{10}=1$,
$$
 P-1<Np_{10}/q_{10}<N\theta<P<Np_9/q_9=P+1/q_9.
$$
Thus the residual at the first failure is $N\rho-(P-1)=1+1/q_9=49006/49005$. In Lean’s stage numbering, stage $0$ uses the pair $(p_0/q_0,p_1/q_1)$, so stage $9$ supplies this closed deadline. (*Lean* · [the first tick that rules out a convergent][d-convergent])

### The handoff of a framed head (§§8.1 and 8.3)

The public length is $S$, the sum of the head digits, so there are $n=S-1$ gap bits. Use selector $e=0$ for no appended digit, $e=1$ for appended digit 2. Given the mask $x$, form its head $h$, and return the selected bit of the integer $K=2^{n+2}H_h(e/2)$, where $H_h$ denotes the composition in §5.4. The index $j$ is an unsigned binary integer on $\lfloor\log_2(n+2)\rfloor+1$ wires, with the low bit of $K$ at index zero. Indices $j\ge n+3$ return zero. For public digit 2, the nonempty prefix lengths $k=1,\ldots,n$ are exactly the queries $j=n+2-k$. With zero-based gap index $i=k-1$ the corresponding query is $j=n+1-i$. Every cut mask is a possible input, including masks whose digit lists end in 1. The record has a fixed number $b$ of bits and the receiver gets only that record and the late query in addition to the frame. (*Lean* · [the bit selected by the query][d-answer-spec] · [queries above the highest bit][d-unused-index] · [the first differing gap decides a query][d-first-gap])

In the rectangle collision $S=2$ and the two one-bit masks are $0$ and $1$. With $e=0$, the scaled integer is $4$ in both cases. With $e=1$, the two integers are $3$ and $5$. Query $j=2$ returns zero and one, respectively. For the menu theorem, the allowed query indices are the images of the lengths announced before the record is sent, and there is a separate query for each such length. (*Lean* · [the exact cost of a fixed menu][d-menu])

### The writer’s 46-space hoop

For the drawing in §10.5, label the sixteenths $s_j=1+j/16$. Read along them from 1 through 2 in spaces.
$$
0,\ 3,\ 6,\ 10,\ 13,\ 17,\ 20,\ 23,\ 25,\ 28,\ 31,\ 33,\ 36,\ 38,\ 40,\ 43,\ 46 .
$$
On separate slips write the twelve fifth arrivals $x_n$. To make each label exactly, start with $x_0=1$, multiply by $3/2$, and halve if the product reaches 2. Read down the left half of the table, then the right. The payment is the new reading less the old, plus 46 on the wrapped moves $2,4,6,7,9,11,12$.

| Fifth $n$ | Native $x_n$ | Reading | Fifth $n$ | Native $x_n$ | Reading |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | $3/2$ | 25 | 7 | $2187/2048$ | 3 |
| 2 | $9/8$ | 6 | 8 | $6561/4096$ | 30 |
| 3 | $27/16$ | 33 | 9 | $19683/16384$ | 11 |
| 4 | $81/64$ | 14 | 10 | $59049/32768$ | 38 |
| 5 | $243/128$ | 41 | 11 | $177147/131072$ | 19 |
| 6 | $729/512$ | 22 | 12 | $531441/524288$ | 0 |

On squared paper put native labels on the horizontal axis from 1 to 2 and readings on the vertical axis from 0 to 46. On the hoop number each visit at its reading, starting at the seam. Where will you have to write two visit numbers at one mark?

Sort the slips by **native label**. The shared labels $x_1=s_8$, $x_2=s_2$, $x_3=s_{11}$ read 25, 6, 33 on both lists. Insert the other nine into the gaps shown below. For instance $x_{12}$ goes immediately after $s_0$.

| Gap, from $s_j$ to $s_{j+1}$ | 0 | 1 | 3 | 4 | 5 | 6 | 9 | 12 | 14 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Insert arrival $n$ | 12 | 7 | 9 | 4 | 11 | 6 | 8 | 10 | 5 |

Join neighboring points $(x,\text{reading})$ by straight segments. The readings never decrease. Notice the little horizontal segment at zero. Follow the slips in *walking* order to check the payments. The first is 25, the second is $6-25+46=27$, and the remaining ten are all 27. To check the midpoint errors use just the sixteenth readings. The first split gives $|25-23|=2$. The next two give $|13-25/2|=|36-71/2|=1/2$. The four errors at the next depth are $1/2,1,1/2,1$. The eight at the last depth are $0,1/2,1/2,1/2,0,1/2,0,0$. The largest change from one sixteenth to the next is four spaces. In the checkout’s `papers/there-and-back-again/` directory or the extracted packet, `python3 ruler_checks.py board` prints the rational labels, the sorted drawing and the four maxima. [The all-depth count](#spend-comma)

For the two trials in §12.5, make six more native labels by starting at $x_{30}=3^{30}/2^{47}$ and taking five normalized fifths. Pin the six readings $24,4,32,13,40,21$ there. Repeat from $x_{42}=3^{42}/2^{66}$. In each pair the tick-30 label comes first. The first three pairs fit between original readings 23 and 25, 3 and 6, and 31 and 33. The fourth pair straddles the old mark at 13 and can lie flat there. The fifth does the same at 40. The last fits between 20 and 22. Join the enlarged list. It preserves every prescribed mark and the four-space bound across each sixteenth. For the verdicts compare $13x_{30}/256<3/40$ and $7/93<13x_{42}/256$ with the power bounds below. [The two clocks and the tie](#tally-key)

### The middle peg and finite phase coverage (§§10–11)

The H replay needs three inputs and one stopping rule. Begin at the post-halving $9/8$ with the copy multiplier $3/2$ in exponentiated coordinates. At the silent $27/16$, hold the mark through endpoint contact and evaluate $h_-$, the identity, or $h_+$ of §11.2. Multiplying their numerators $201,216,231$ over $128$ by $3/2$ places the second pegs over the denominator $256$. At the next halving, $81/64$ is reached after one wrap, giving the local lifted finish $2(81/64)=648/256$. Compare it to each second peg, take the conjunction with the first hit, and stop. This gives the three rows of §11.2.

The following exact specification reproduces the gap computations for Proposition 11.3. For an ordered finite list of positive native marks on a phase circle of period $\log_2 P$, the maximum of successive ratios, including the ratio $P\min/\max$ across the seam, is $2^{\text{largest gap}}$. The code uses rational arithmetic throughout.

~~~python
from fractions import Fraction as F

def gap_ratio(marks, period):
    marks = sorted(marks)
    following = marks[1:] + [period * marks[0]]
    return max(b / a for a, b in zip(marks, following))

def next_open(x):
    return 9*x/8 if x < F(4, 3) else 3*x/4

x = F(9, 8)
calls = []
for _ in range(105):
    calls.append(x)
    x = next_open(next_open(x))
assert gap_ratio(calls, F(3, 2))**100 < 2
starts = calls + [3*x/2 for x in calls if x < F(4, 3)]
assert len(set(starts)) == 179
assert gap_ratio(starts, F(2))**400 < 8

x = F(1)
marks = []
for _ in range(665):
    marks.append(x)
    x *= F(3, 2)
    if x >= 2:
        x /= 2
ratio = gap_ratio(marks, F(2))

def ln_bounds(x):
    z = (x - 1) / (x + 1)
    low = 2 * sum(z**k / k for k in range(1, 24, 2))
    tail = 2 * z**25 / (25 * (1 - z*z))
    return low, low + tail

a, b = ln_bounds(ratio)
c, d = ln_bounds(F(2))
assert F('0.00153775') < a/d <= b/c < F('0.00153776')
assert b/c + 664 * F(7, 10**6) < F('0.006186')
~~~

The first assertion puts the largest opening gap strictly below $1/100$ of a full turn. Changing the first opening only rotates this set on the opening circle. At most 209 further halving reports open the 105th call and at most 210 close it, counting the initial witnessed report as zero and allowing either initial toggle. For the run starting at $9/8$, the bound on the ratio for all 179 starts puts the largest whole-circle gap below $3/400$ of a turn. The covering radius is half that gap. The next loop generates the verifier’s 665 landmarks independently of the calls. Integrating the geometric series for $2/(1-z^2)$ gives the series for $\log((1+z)/(1-z))$. Bounding each omitted denominator by $25$ gives the displayed upper tail. Thus $a/d$ and $b/c$ enclose $G_{665}$. The last assertion uses the finer hypothesized net and tolerance of $10^{-6}$ in §11.3.

### The G–H–H handoff (§12)

The input is the next tag on the rooted $3/2$ walk, beginning at a witnessed halving. Use the two role names “opening” and “GHH closing.” The table lists the running $a$, the enclosure of the original $x$, and, from selection onwards, the frozen factor $b$ and log cell.

| Reports heard | $a$ | Opening enclosure | $b$ | Log cell | Verdict |
| --- | ---: | --- | ---: | --- | --- |
| None | $1$ | $[1,3/2)$ | | | |
| G | $3/4$ | $[4/3,3/2)$ | | | |
| G–H | $27/32$ | $[4/3,3/2)$ | | | |
| G–H–H | $243/256$ | $[4/3,3/2)$ | $243/256$ | $[19/256,5/64)$ | Undecided |
| G–H–H–H | $2187/2048$ | $[4/3,1024/729)$ | $243/256$ | $[19/256,39/512)$ | Opening |

To check the log cells, use these integer inequalities.

$$
2^{19}243^{256}\le256^{256}<2^{20}243^{256},
\qquad
256^{512}<2^{39}243^{512}.
$$

The first two give the unique depth-eight half-open dyadic cell, and the last places the log in its lower half. Equivalently, use the midpoint comparisons in order below. In the bottom row “yes” means $2^p243^q\le256^q$ for that midpoint $p/q$.

| Depth | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Midpoint | $1/2$ | $1/4$ | $1/8$ | $1/16$ | $3/32$ | $5/64$ | $9/128$ | $19/256$ | $39/512$ |
| Keep upper half? | no | no | no | yes | no | no | yes | yes | no |

Stop at the first definite verdict under the rule in Claim 12.2. The original log lower edge suffices at report four, since $52\cdot256<19\cdot729$. The frozen $b$ identifies the opening as the larger coordinate. Folding all four tags into the running receiver and restoring the state after three before hearing H give the same calculation. (*Lean* · [the saved G–H–H record][lean-BookmarkTrace-worked_handoff] · [the fourth report decides the pair][lean-BookmarkTrace-fourth_report_with_saved_log])

The referee can verify both rooted openings by normalizing $x_n=3^n/2^{n+C_n}$. The listed $C_n$ are the unique integers giving $1\le x_n<2$. In each row $x_n\in[4/3,3/2)$, and the previous normalized position is $4x_n/3$, certifying a witnessed halving on arrival. Each therefore begins with G–H–H. The fourth report is H precisely when $x_n<1024/729$.

| Rooted arrival $n$ | $C_n$ | $x_n$ | First four tags | Certificate for native span $13x_n/256$ |
| ---: | ---: | ---: | --- | --- |
| 11 | 6 | $3^{11}/2^{17}$ | G–H–H–H | $13\cdot14\cdot3^{11}<2^{25}$, so the span is less than $1/14$ |
| 42 | 24 | $3^{42}/2^{66}$ | G–H–H–G | $13\cdot93\cdot3^{42}>7\cdot2^{74}$, so the span exceeds $7/93$ |

The log satisfies $1/14<\log_2(256/243)<7/93$, from $2\cdot243^{14}<256^{14}$ and $256^{93}<2^7\cdot243^{93}$. Thus the smaller native span at arrival 11 gives the opening the larger error. At arrival 42 the larger native span gives the closing the larger error. These are referee inputs only. Lean's *Halves 10* and *Halves 41* name the moves into the two arrivals. (*Lean* · [which move counts as a halving][lean-HalvingBookmarks-Halves] · [the same three reports with opposite winners][lean-BookmarkTrace-opposite_histories])

<a id="tally-key"></a>

### The ten-column sheet (§12.6)

To reproduce the shaded strips without rounding a cut, start at $v_0=1$. Take one halving report *backwards* from the seam for each new cut. A closing $v<9/8$ came from a G opening at $4v/3$. A closing $v\ge9/8$ came from H at $8v/9$. Thus $v_j$ is the native label at phase $\{-j\alpha\}$. Through $j=12$ the successive record highs are $1,4/3,1024/729,262144/177147$ at $j=0,1,4,7$. All are below $37/25<x_*$, where the last inequality follows from $2^{481}243^{6400}<256^{6400}$. The right edge of the shaded strip stays at $3/2$ through these reports. Continuing to 31 gives $v_{31}=2^{83}/3^{52}<3/2$, since $2^{84}<3^{53}$. It exceeds $x_{42}=3^{42}/2^{66}$ since $3^{94}<2^{149}$. To verify both fourth-G hands in §3.5, insert $x_6=729/512$. Both labels exceed $1024/729$ and their straight spans satisfy $13x_6/256<3/40<\lambda<7/93<13x_{42}/256$. The middle comparisons are $2^3\,243^{40}<256^{40}$ and $256^{93}<2^7\,243^{93}$.

The first seven eligible root ticks are $6,11,18,23,30,35,42$. These tick numbers let the writer check the sheet. Dido hears the word beginning at the witnessed halving. For column $j$ compare each native opening to the shaded strip after $3+(j-1)$ reports. The ten columns use depths 3 through 12. From the checkout’s `papers/there-and-back-again/` directory or the extracted packet, `python3 ruler_checks.py tally` reproduces the strokes using rational comparisons.

To compare clocks, run the receiver's opening update and one further log bisection per additional report after its initial eight. Through width ten the seven rows then contain $7,1,7,1,7,1,10$ strokes. On the first row the opening upper edge after report seven is $262144/177147$, giving a straight span below $13\cdot1024/177147$. This suffices against the true tie. The scheduled log lower edge is still $153/2048$, too small for that comparison. [The original receiver](#saved-bookmark)

In the proof a depth $m=3+n$ corresponds to column $j=n+1=m-2$. The integer depths from $\lceil q/4\rceil$ through $\lfloor q/2\rfloor$ number at least $q/4-1\ge q/8$ for $q\ge16$. All are at least 3. If the next chosen denominator is $Q>2q$, then $Q/4>q/2$. Its first column is beyond the last one already counted. Only strokes in these chosen groups are needed for the block lower bound. From the directory containing `ruler_checks.py`, `python3 -B experiments/paper-compression/checks.py` replays the two clocks, the cuts through 31 and the block counts, as well as the extra board slips and lap ranks. [Return to the tally](#bookmark-tally)

### The writer's side of the two hoops (§13.4)

**The 24-notch record.** Use the native return $9/8\to27/16\to81/64$. Place $9/8$ at notch 4 and $81/64$ at notch 8. The label $27/16$ lies above $3/2$ at notch 14 and below the seam at lifted notch 24, so any middle notch $k$ from 15 through 23 preserves the order. Interpolate between the marks in native order to obtain one fixed increasing scale for each choice. The two payments are $k-4$ and $24+8-k$, always 28 spaces in all. Only $k=18$ makes both payments 14. Try two neighboring notches.

| Middle notch | First payment | Second payment | Both paid 14? |
| ---: | ---: | ---: | --- |
| 18 | 14 | 14 | Yes |
| 19 | 15 | 13 | No |

The first peg at 18 is reached in both trials. If a private controller can hold the marker at the silent closure and rearm 14 spaces ahead, the next peg is at 8 in the first trial and 9 in the second. The first trial reaches its peg at the closing endpoint. The second stops one space short. The controller's single “all reached” bit resolves the question. This is a paper calculation with the checked contact rule. The student may also use the native label and $3^{12}>2^{19}$ to see that $14/24$ is below the exact logarithmic stride. Dido's board record supplies the piece and reports. (*Lean* · [when the move reaches the peg][lean-MovePassage-reached_iff])

On the two-move replay with middle notch $k$, the signed count is $(k-4)-(32-k)=2k-36$. For $k=17,18,19$ it reads $-2,0,+2$. The ordinary count is 28 each time and the sums of squares are $394,392,394$. For two payments $a,b$ the deficit from §3.3 is $2(a^2+b^2)-(a+b)^2=(a-b)^2$. The final sign tells which payment was larger.

**The blank hoop.** Lift the marks by whole turns to get the nondecreasing function $F(t)=\lfloor t\rfloor+f(2^{\{t\}})$ on the line. Then $F(j)=j$ at integers and $|F(t)-t|\le1$. At each lift of a checked start, $F(s+\theta)-F(s)=\rho$. For $k$ hops, choose checked starts just above the current point, with each gap smaller than $\varepsilon/k$. Order gives a final mark at least $F(t)+k\rho$ at a true phase between $t+k\theta$ and $t+k\theta+\varepsilon$. Checked starts just below give the corresponding lower chain, with final mark at most $F(t)+k\rho$ and true phase between $t+k\theta-\varepsilon$ and $t+k\theta$. At the root $t=0$, taking $\varepsilon<1$ gives $|k\rho-k\theta|\le2$ for every $k$, so $\rho=\theta$.

If a visited phase $t$ reads high by $\eta>0$, choose a later phase $t+k\theta$ less than $\eta$ below an integer $j$ by irrational recurrence. Choose an upper chain with total gaps small enough to finish below $j$. Its final mark is at least $t+k\theta+\eta>j$, against order and $F(j)=j$. A low mark gives the reverse contradiction just above an integer using a lower chain. The visited labels are dense. Squeeze the unvisited label from both sides between visited ones with known logarithmic readings. (*Lean* · [the forced stride][lean-DenseChecks-dense_checks_force_rate] · [the marks at visited positions][lean-DenseChecks-dense_checks_force_marks] · [the scale on the whole interval][lean-DenseChecks-dense_checks_force_reading])

With a scale already assigned at every label, you may start that same comparison at the stranger's phase $s$. Suppose $F(s)=s+\eta$ with $\eta>0$. Choose $s+k\theta$ less than $\eta$ below an integer $j$. Step right to actual checked starts with total gaps smaller than $j-(s+k\theta)$. You finish below $j$ with a reading at least $F(s)+k\theta>j=F(j)$. For a low reading step left and finish above $j$. Order licenses the first step from the stranger. Every move used to earn a piece begins at a checked start.

### The writer's side of Fable's question (§13.5)

Unroll the two wraps from 12 to 54. The three payments satisfy $a+b+c=42$ and the counter gives $a-b+c=14$. Subtract. The middle paid 14. The first and last together paid 28.

| Lifted marks | Payments | Two switches | G-only reading | Lamp |
| --- | --- | ---: | ---: | --- |
| $12\to25\to39\to54$ | $13,14,15$ | 14 | $-16$ | Dark |
| $12\to26\to40\to54$ | $14,14,14$ | 14 | $-14$ | Lit |
| $12\to27\to41\to54$ | $15,14,13$ | 14 | $-12$ | Dark |

Begin the drawings at arrival 6, the halving into $x=729/512$. G takes Eve to $3x/4$, the silent tick to $9x/8$, and H closes at $27x/32$. Their native order is

$$
1<3x/4<27x/32<x<3/2<9x/8<2.
$$

Put the covered halving at $h$. The middle payment puts the silent mark at $h+14$. The seven marks $0,h,6,12,14,h+14,24$ increase precisely when $0<h<6$. Join the neighbors by straight lines. All five whole notches work. The table uses $h=1,2,3$. The opening index and covered marks are for the verifier.

What did Dido have before the lamp replay? The second and third rows both begin at 12, report G then H, close at 6 after two wraps, and leave 14 on the two-switch counter. Now uncover the payments. Asked whether all three moves paid the saved 14, the $14,14,14$ drawing owes yes and the $15,14,13$ drawing owes no. On that shared record, any receiver that gives Dido a correct answer whenever it speaks must wait. Both kernels check this consequence in the packet’s `ReplayCounter` clients. [The two legal drawings](#three-move-checks)

Reverse only at G. The reading $r=a-b-c=2a-42$ lights the lamp at $-14$ exactly when $a=14$. The saved count then gives $c=14$ too. With just the G switch, marks 2 and 17 would pay $14,15,13$ and light the lamp. Their two-switch count is 12. A reversal only at the silent tick tests $c=14$ by lighting at $a+b-c=42-2c=14$.

Cover the G-only readings. With the total of 42 and the two-switch count of 14, a dark lamp says exactly one outer move fell short. The two dark rows give the next reader the same record and put the shortfall on opposite moves. To name it, save one more bit on a dark finish. Was $r$ below $-14$? Below gives $a<14$. Above gives $a>14$, so $c<14$. [Check the drawings and the handoff](#three-move-checks)

### Sources for the coarse step and refinement (§13)

Jerome Coonen, *Quake 3 Reciprocal Square Root: The Fun Parts*, 16 April 2022. Pages 2–3 lay out the word and remove its bias. Page 3 gives the untuned constant, page 4 derives the Newton update, and page 5 discusses tuning and the historical line through Kahan. [Coonen, pp. 2–5][coonen-pseudolog] · [Kahan's own account in the SIAM oral history, pp. 79–80][kahan-history]

Mike Day, *Generalising the Fast Reciprocal Square Root Algorithm*, arXiv:2307.15600v1, 28 July 2023. The Quake implementation appears on p. 2, listing 1. Page 3, equations (3)–(6), gives the pseudolog and its inverse, and equations (7)–(10) give the correction problem. Page 6, figure 3, gives the exponentiated one-binade defect. The rescaled ideal minimax objective is on p. 8, §4.4 and equation (44), and the reciprocal-square-root intercept is on p. 12, §7.2. Page 14, equation (62) and §9.2, turns the intercept into an integer constant and discusses evaluation order and rounding. [Day, pp. 2–14][day-newton]

### Further sources

Catherine Bandle, *Dido’s Problem and Its Impact on Modern Mathematics* (2017), p. 980, gives the merchant's perimeter test. Her co-area formula on p. 983 integrates over the level sets of a function. The peg tally in §3.2 counts the lifts of a point in the traversed interval. [Bandle, p. 980](https://web.archive.org/web/20260617075726id_/https://www.ams.org/journals/notices/201709/rnoti-p980.pdf#page=1) · [Co-area formula, p. 983](https://web.archive.org/web/20260617075726id_/https://www.ams.org/journals/notices/201709/rnoti-p980.pdf#page=4)

<a id="bowen-notes"></a>

Lewis Bowen, *Density in Hyperbolic Spaces* (University of Texas at Austin, 2002). The packing formula in §9.1 is equation (2.5), pp. 24–25. Section 2.3.1, p. 43, sends a complete binary tiling to its preferred boundary point.

Lewis Bowen and Charles Radin, *Optimally Dense Packings of Hyperbolic Space*. [Density formula, eq. (21), pp. 11–12](https://arxiv.org/pdf/math/0211417#page=12) · [Endpoint argument, Example 6, pp. 13–14](https://arxiv.org/pdf/math/0211417#page=14)

Stefano Galatolo and Alfonso Sorrentino, *Quantitative statistical stability and linear response for irrational rotations and diffeomorphisms of the circle*, Discrete and Continuous Dynamical Systems 42 (2022), 815–839. In arXiv:2006.15937v2, §5 gives the projected iteration and Theorem 2 gives weak statistical stability for measurable perturbations of an irrational rotation. [Published article](https://doi.org/10.3934/dcds.2021138) · [Discretization, pp. 23–24][gs-grid] · [Theorem 2, p. 6][gs-stability]

Lewis, D. *We, the Navigators: The Ancient Art of Landfinding in the Pacific*. 2nd ed., University of Hawaii Press, 1994, p. 285. [Publisher’s edition](https://uhpress.hawaii.edu/title/we-the-navigators-the-ancient-art-of-landfinding-in-the-pacific/)

Mark Lindley, *Valuable nuances of tuning for Part I of J. S. Bach’s “Das wohl temperirte Clavier”*, part 1, Staatliches Institut für Musikforschung. Under “The Syntonic Comma,” Lindley derives the ratio $81/80$ by comparing two major thirds. [Calculation and tuning demonstration][lindley-comma]

An earlier draft of this paper appeared as [Adam, *Landfall*](https://adampunk.com/documents/landfall.pdf).

<a id="appendix-c"></a>

## Appendix C. Give Eve a counter

Write a public schedule from left to right. Alice and Eve take turns appending nonempty finite strings. A 1 calls for comparison on the corresponding move. A 0 lets it go. Suppose Alice writes three silences, then five, then two. Eve answers with one call, then two, then three. With a bar at each handoff, their schedule so far reads
$$
000 \mid 1 \mid 00000 \mid 11 \mid 00 \mid 111.
$$

On her $j$th turn Eve writes $j$ consecutive ones. Whatever Alice writes between turns, the finished schedule contains a run of calls of every length. Eve need only count her own turns.

**Proposition C.1 (schedules).** At irrational stride Eve can force a recognizing schedule, and the set of recognizing schedules is comeagre. To see what a long run buys, choose an open arc. The grid in Proposition 2.3 gives a finite list of consecutive starts whose largest circular gap is shorter than the arc. Starting the list at a later move rotates all its points and preserves the gaps. A run that long therefore checks a start in the arc wherever it begins. Eve’s schedule meets the long-run hypothesis, and Theorem 10.1 gives recognition. (*Lean* · [recognition from arbitrarily long runs][lean-CheckSchedules-recognizes_of_long_runs])

A position in the game is the *cylinder* of schedules extending the prefix written so far. For each $j\ge1$, the schedules containing a run of $j$ calls form an open set because a finite prefix witnesses the run. The set is dense because any prefix can be extended by $j$ ones. The intersection over $j$ is comeagre, meaning its complement is a countable union of sets whose closures have empty interior. Every schedule in the intersection recognizes, so the recognizing schedules are comeagre too. (*Lean* · [recognizing schedules form a comeagre set][lean-CheckSchedules-recognizing_residual])

Telgársky discusses Mazur’s interval game in §4, pp. 232–233. In §5 he identifies Davis’s game of appending finite binary strings with the Banach–Mazur game on $2^\omega$. [Telgársky, §5, p. 241][telgarsky-blocks]

[lean-DenseChecks-recognizes_iff_dense]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/Recognition/DenseStarts.lean#L339 "Landfall.DenseChecks.recognizes_iff_dense"
[lean-DenseChecks-dense_checks_force_rate]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/Recognition/OrderedHops.lean#L172 "Landfall.DenseChecks.dense_checks_force_rate"
[lean-DenseChecks-dense_checks_force_marks]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/Recognition/OrderedHops.lean#L192 "Landfall.DenseChecks.dense_checks_force_marks"
[lean-DenseChecks-dense_checks_force_reading]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/Recognition/OrderedHops.lean#L237 "Landfall.DenseChecks.dense_checks_force_reading"
[lean-ConsecutiveCopies-three_arrivals]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/ConsecutiveCopies.lean#L167 "Landfall.ConsecutiveCopies.three_arrivals"
[lean-ConsecutiveCopies-halving_endpoint_counterexample]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/ConsecutiveCopies.lean#L175 "Landfall.ConsecutiveCopies.halving_endpoint_counterexample"
[lean-DenseChecks-gap_admits_rival]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/Recognition/DenseStarts.lean#L234 "Landfall.DenseChecks.gap_admits_rival"
[lean-DenseChecks-alternate_checks_force_reading]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/Recognition/DenseStarts.lean#L75 "Landfall.DenseChecks.alternate_checks_force_reading"
[lean-DependentControl-existsUnique_multiplier]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/DependentControl.lean#L18 "Landfall.DependentControl.existsUnique_multiplier"
[lean-DependentControl-polynomial_relation]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/DependentControl.lean#L47 "Landfall.DependentControl.polynomial_relation"
[lean-DependentControl-stride_irrational]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/DependentControl.lean#L33 "Landfall.DependentControl.stride_irrational"
[lean-DependentControl-recognizes_iff_dense]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/DependentControl.lean#L57 "Landfall.DependentControl.recognizes_iff_dense"
[lean-CheckSchedules-recognizes_of_long_runs]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CheckSchedules.lean#L40 "Landfall.CheckSchedules.recognizes_of_long_runs"
[lean-CheckSchedules-recognizing_residual]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CheckSchedules.lean#L49 "Landfall.CheckSchedules.recognizing_residual"
[lean-HalvingVisits-spaced_openings_dense]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/HalvingVisits.lean#L44 "Landfall.HalvingVisits.spaced_openings_dense"
[lean-MovePassage-reached_iff]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/MovePassage.lean#L41 "Landfall.MovePassage.reached_iff"
[lean-MovePassage-exact_of_settled_return]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/MovePassage.lean#L193 "Landfall.MovePassage.exact_of_settled_return"
[lean-SilentPassage-three_rows]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/SilentPassage.lean#L135 "Landfall.SilentPassage.three_rows"
[lean-SilentPassage-no_return_decoder]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/SilentPassage.lean#L157 "Landfall.SilentPassage.no_return_decoder"
[lean-DenseReturns-alternate_calls_force_reading]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/DenseReturns.lean#L63 "Landfall.DenseReturns.alternate_calls_force_reading"
[telgarsky-blocks]: https://web.archive.org/web/20261202173704/https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-17/issue-2/Topological-games--On-the-50th-anniversary-of-the-Banach/10.1216/RMJ-1987-17-2-227.pdf#page=15
[lean-DayComparison-advance_difference]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/Bookmarks/DayDifference.lean#L7 "Landfall.DayComparison.advance_difference"
[lean-DayComparison-return_comparison]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/DayComparison.lean#L94 "Landfall.DayComparison.return_comparison"
[lean-HalvingBookmarks-opening_spec]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/HalvingBookmarks.lean#L183 "Landfall.HalvingBookmarks.opening_spec"
[lean-BookmarkReceiver-logCell_spec]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/Bookmarks/Enclosures.lean#L21 "Landfall.BookmarkReceiver.logCell_spec"
[lean-HalvingBookmarks-pair_record]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/HalvingBookmarks.lean#L257 "Landfall.HalvingBookmarks.pair_record"
[lean-HalvingBookmarks-verdict_sound]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/HalvingBookmarks.lean#L317 "Landfall.HalvingBookmarks.verdict_sound"
[lean-BookmarkTrace-worked_handoff]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/BookmarkTrace.lean#L20 "Landfall.BookmarkTrace.worked_handoff"
[lean-BookmarkTrace-fourth_report_with_saved_log]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/BookmarkTrace.lean#L66 "Landfall.BookmarkTrace.fourth_report_with_saved_log"
[lean-BookmarkTrace-opposite_histories]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/BookmarkTrace.lean#L42 "Landfall.BookmarkTrace.opposite_histories"
[lean-HalvingBookmarks-Halves]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/HalvingBookmarks.lean#L42 "Landfall.HalvingBookmarks.Halves"
[lean-HalvingBookmarks-opening_width_tendsto]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/HalvingBookmarks.lean#L217 "Landfall.HalvingBookmarks.opening_width_tendsto"
[lean-HalvingBookmarks-no_tie]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/HalvingBookmarks.lean#L308 "Landfall.HalvingBookmarks.no_tie"
[lean-HalvingBookmarks-verdict_eventually]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/HalvingBookmarks.lean#L357 "Landfall.HalvingBookmarks.verdict_eventually"
[lean-HalvingBookmarks-compare_bookmarks]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/HalvingBookmarks.lean#L400 "Landfall.HalvingBookmarks.compare_bookmarks"
[lean-CarryClock-rational_factor]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryClock.lean#L263 "Landfall.CarryClock.rational_factor"
[lean-CarryClock-dyadic_marks_force_affine]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryClock.lean#L436 "Landfall.CarryClock.dyadic_marks_force_affine"
[lean-DayComparison-bracket_peak]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/DayComparison.lean#L162 "Landfall.DayComparison.bracket_peak"
[lean-DayComparison-strict_maximum]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/DayComparison.lean#L196 "Landfall.DayComparison.strict_maximum"
[day-eta]: https://arxiv.org/pdf/2307.15600v1#page=6
[day-pseudolog]: https://arxiv.org/pdf/2307.15600v1#page=3
[day-constant]: https://arxiv.org/pdf/2307.15600v1#page=14
[day-newton]: https://arxiv.org/pdf/2307.15600v1#page=2
[day-refinement]: https://arxiv.org/pdf/2307.15600v1#page=8
[coonen-pseudolog]: https://0x5f37642f.com/documents/CoonenFunParts.pdf#page=2
[coonen-constant]: https://0x5f37642f.com/documents/CoonenFunParts.pdf#page=3
[coonen-newton]: https://0x5f37642f.com/documents/CoonenFunParts.pdf#page=4
[coonen-history]: https://0x5f37642f.com/documents/CoonenFunParts.pdf#page=5
[kahan-history]: https://archive.computerhistory.org/resources/access/text/2023/09/102803612-05-01-acc.pdf#page=79
[d-padding]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CoordinateReading.lean#L41 "Landfall.CoordinateReading.same_mark_iff_padding"
[d-affine]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryClock.lean#L436 "Landfall.CarryClock.dyadic_marks_force_affine"
[d-q-left]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/SternBrocot.lean#L362 "Landfall.SternBrocot.questionMark_left"
[d-q-right]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/SternBrocot.lean#L404 "Landfall.SternBrocot.questionMark_right"
[d-conjugate]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/ChangeEvaluation.lean#L41 "Landfall.ChangeEvaluation.conjugate"
[d-append]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/Continuation/HeadAction.lean#L60 "Landfall.ChangeEvaluation.ofDigits_append"
[d-denominator]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryCells.lean#L11 "Landfall.CarryCells.denominator_bound"
[d-direction]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryCells.lean#L91 "Landfall.CarryCells.threshold_direction"
[d-read-cell]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryCells.lean#L123 "Landfall.CarryCells.read_cell"
[d-extrema]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryCells.lean#L169 "Landfall.CarryCells.extrema"
[d-candidates]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryCells.lean#L190 "Landfall.CarryCells.candidates"
[d-q-prefix]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryCells.lean#L400 "Landfall.CarryCells.qmf_prefix"
[d-close]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryRateDigits.lean#L123 "Landfall.CarryRateDigits.digit_closure"
[d-seven-twelfths]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryClock.lean#L425 "Landfall.CarryClock.seven_twelfths_fails"
[d-fresh]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/FreshWindows.lean#L30 "Landfall.FreshWindows.fitsFresh_iff_cell"
[d-convergent]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryRateDigits.lean#L151 "Landfall.CarryRateDigits.convergent_exposure"
[d-half-controls]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/ChangeEvaluation.lean#L311 "Landfall.ChangeEvaluation.half_controls"
[d-worked-handoff]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CellMidpoint.lean#L951 "Landfall.CellMidpoint.handoff"
[d-midpoint-decode]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryCellMidpoint.lean#L23 "Landfall.CarryCellMidpoint.decodeCell_midpoint_read"
[d-midpoint-follow]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryCellMidpoint.lean#L102 "Landfall.CarryCellMidpoint.follow_midpoint"
[d-midpoint-forced]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryCellMidpoint.lean#L55 "Landfall.CarryCellMidpoint.midpoint_forced"
[d-survival]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CellMidpoint.lean#L301 "Landfall.CellMidpoint.mediant_passes_iff"
[d-first-gap]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/Continuation/FirstGap.lean#L180 "Landfall.PrefixParity.first_gap_separates"
[d-handoff-lower]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CircuitInterface.lean#L48 "Landfall.CircuitInterface.handoff_lower"
[d-keep-mask]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/Continuation/Frame.lean#L99 "Landfall.CircuitInterface.keepMask_correct"
[d-menu]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/ContinuationMenu.lean#L51 "Landfall.ContinuationMenu.answer_menu_iff"
[d-finite-machine]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryClock.lean#L573 "Landfall.CarryClock.finite_machine_merges"
[d-answer-spec]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/Continuation/ScaledAction.lean#L54 "Landfall.CircuitInterface.answer_spec"
[d-unused-index]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/Continuation/Frame.lean#L84 "Landfall.CircuitInterface.unused_index"
[d-day-coarse]: https://arxiv.org/pdf/2307.15600v1#page=2
[d-coonen-coarse]: https://0x5f37642f.com/documents/CoonenFunParts.pdf#page=2
[d-coonen-history]: https://0x5f37642f.com/documents/CoonenFunParts.pdf#page=5
[d-kahan]: https://archive.computerhistory.org/resources/access/text/2023/09/102803612-05-01-acc.pdf#page=79
[d-copeland]: https://users.renyi.hu/~p_erdos/1946-01.pdf#page=1
[lean-CarryClock-orbit_pow]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryClock.lean#L57 "Landfall.CarryClock.orbit_pow"
[lean-CarryClock-turns_floor]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryClock.lean#L79 "Landfall.CarryClock.turns_floor"
[lean-CarryClock-dense_orbit]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryClock.lean#L305 "Landfall.CarryClock.dense_orbit"
[lean-CarryClock-log_stride]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryClock.lean#L116 "Landfall.CarryClock.log_stride"
[lean-CarryClock-sum_stride]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryClock.lean#L106 "Landfall.CarryClock.sum_stride"
[lean-CarryClock-energy]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryClock.lean#L139 "Landfall.CarryClock.energy"
[lean-CarryClock-energy_eq_iff]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/CarryClock.lean#L152 "Landfall.CarryClock.energy_eq_iff"

[gs-grid]: https://arxiv.org/pdf/2006.15937v2#page=23
[gs-stability]: https://arxiv.org/pdf/2006.15937v2#page=6

[nc-step_mem]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/NativeCycle.lean#L17 "Landfall.NativeCycle.step_mem"
[nc-step_at_seam]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/NativeCycle.lean#L22 "Landfall.NativeCycle.step_at_seam"
[nc-step_eq_project]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/NativeCycle.lean#L39 "Landfall.NativeCycle.step_eq_project"
[nc-rounding_ratio]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/NativeCycle.lean#L54 "Landfall.NativeCycle.rounding_ratio"
[nc-phase_error]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/NativeCycle.lean#L74 "Landfall.NativeCycle.phase_error"
[nc-below_three_halves_iff]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/NativeCycle.lean#L89 "Landfall.NativeCycle.below_three_halves_iff"
[nc-repeats]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/NativeCycle.lean#L106 "Landfall.NativeCycle.repeats"
[nc-reading_three_halves]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/NativeCycle.lean#L127 "Landfall.NativeCycle.reading_three_halves"
[nc-cycle_product]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/NativeCycle.lean#L140 "Landfall.NativeCycle.cycle_product"
[nc-three_halves_error]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/NativeCycle.lean#L185 "Landfall.NativeCycle.three_halves_error"
[nc-sixteenths_lap]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/NativeCycle.lean#L202 "Landfall.NativeCycle.sixteenths_lap"
[nc-sixteenths_counts]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/NativeCycle.lean#L205 "Landfall.NativeCycle.sixteenths_counts"

[lindley-comma]: https://www.simpk.de/forschung/publikationen/online-publikationen/1-lindley.html

[d-exact-width]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/Continuation/FixedWidth.lean#L7 "Landfall.CircuitInterface.exact_cost"
[d-appended-width]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/Continuation/FirstGap.lean#L218 "Landfall.PrefixParity.fixed_handoff_iff"

[chalk-lean-two_move_deficit]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/ThreeMoveReplay.lean#L9 "Landfall.ThreeMoveReplay.two_move_deficit"
[chalk-lean-alternating_record_iff]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/ThreeMoveReplay.lean#L22 "Landfall.ThreeMoveReplay.alternating_record_iff"
[chalk-lean-first_reversal_iff]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/ThreeMoveReplay.lean#L27 "Landfall.ThreeMoveReplay.first_reversal_iff"
[chalk-lean-second_reversal_iff]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/ThreeMoveReplay.lean#L37 "Landfall.ThreeMoveReplay.second_reversal_iff"
[chalk-lean-rooted_GH]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/ThreeMoveReplay.lean#L50 "Landfall.ThreeMoveReplay.rooted_GH"
[chalk-lean-total_of_fits]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/ThreeMoveReplay.lean#L72 "Landfall.ThreeMoveReplay.total_of_fits"
[chalk-lean-rooted_realization]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/ThreeMoveReplay.lean#L119 "Landfall.ThreeMoveReplay.rooted_realization"
[chalk-lean-possible_hidden_marks_iff]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/ThreeMoveReplay.lean#L135 "Landfall.ThreeMoveReplay.possible_hidden_marks_iff"
[chalk-lean-same_record_opposite_verdicts]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/ThreeMoveReplay.lean#L155 "Landfall.ThreeMoveReplay.same_record_opposite_verdicts"
[chalk-rocq-two_move_deficit]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/rocq/board/ThreeMoves.v#L7 "Board.ThreeMoves.two_move_deficit"
[chalk-rocq-alternating_record_iff]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/rocq/board/ThreeMoves.v#L17 "Board.ThreeMoves.alternating_record_iff"
[chalk-rocq-first_reversal_iff]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/rocq/board/ThreeMoves.v#L21 "Board.ThreeMoves.first_reversal_iff"
[chalk-rocq-second_reversal_iff]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/rocq/board/ThreeMoves.v#L28 "Board.ThreeMoves.second_reversal_iff"
[chalk-rocq-rooted_GH]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/rocq/board/ThreeMoves.v#L41 "Board.ThreeMoves.rooted_GH"
[chalk-rocq-total_of_fits]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/rocq/board/ThreeMoves.v#L76 "Board.ThreeMoves.total_of_fits"
[chalk-rocq-rooted_realization]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/rocq/board/ThreeMoves.v#L119 "Board.ThreeMoves.rooted_realization"
[chalk-rocq-possible_hidden_marks_iff]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/rocq/board/ThreeMoves.v#L138 "Board.ThreeMoves.possible_hidden_marks_iff"
[chalk-rocq-same_record_opposite_verdicts]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/rocq/board/ThreeMoves.v#L156 "Board.ThreeMoves.same_record_opposite_verdicts"
[chalk-rocq-dense_forces_reading]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/rocq/dense/Forcing.v#L56 "Dense.Forcing.dense_forces_reading"
[chalk-rocq-recover_assigned]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/rocq/dense/RightLimits.v#L70 "Dense.RightLimits.recover_assigned"
[held-lean-agree]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/Continuation/CompleteRecord.lean#L21 "Landfall.CompleteRecord.decoder_iff_same_answers"
[held-rocq-agree]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/rocq/continuation/CompleteRecord.v#L28 "Continuation.CompleteRecord.decoder_iff_same_answers"
[held-lean-parity]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/Continuation/CompleteRecord.lean#L88 "Landfall.CompleteRecord.read_stopped_correct"
[held-rocq-parity]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/rocq/continuation/CompleteRecord.v#L70 "Continuation.CompleteRecord.read_stopped_correct"
[held-lean-cost]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/formal/Arithmetic/Continuation/CompleteRecord.lean#L113 "Landfall.CompleteRecord.stopped_cost"
[held-rocq-cost]: https://github.com/Protonk/landfall/blob/35e83791f2799f7092569e9ae53971596528f3d2/rocq/continuation/CompleteRecord.v#L93 "Continuation.CompleteRecord.stopped_cost"
