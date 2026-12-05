# What survives a chase?

On the native tape, a wrong dyadic reading can preserve the entire address. On the proposed walk by $3/2$, one wrong piece can also hit two successive targets every time Dido sees two consecutive halvings, forever. The same piece fails if Dido counts copies from the original root. These tests differ in which earlier numerical commitment Eve can call on. [Native rules](RETAINED-MARKS.md#what-dido-measures) · [Proposed physical walk](CARRY-CLOCK.md#the-walk-and-what-each-party-holds)

## Recovering the address from the mark

Fix the announced precision $p$, put $M=2^p$, and use the installed affine-power reader. At native position $x$, write $x^M=2^k r$ with $1\le r<2$. Dido's exact mark is $q=(k+r-1)/M$. Alice can keep her own issued total and throw away the native numerator. Given $q$, she computes

$$
k=\lfloor Mq\rfloor,\qquad x^M=2^k(1+Mq-k).
$$

In the reduced fraction on the right, numerator and denominator are both $M$th powers. Take their integer square roots $p$ times. With the tick $n$, the recovered $x$ gives the $n$-bit address $j=2^n(x-1)$, including leading and trailing zeros. Alice can replay every earlier prefix under the fixed installation and answer a request naming any one of them. She uses integer arithmetic on one exact mark of growing bit length, the tick and the known program. [Issued mark](formal/Arithmetic/AffinePower.lean#L75) · [Checked inverse formula](experiments/retained-reading/ChaseWitnesses.lean#L9) · [Executable decoder](experiments/retained-reading/chase_witnesses.py)

Two handoffs locate the loss. At $p=1$, `010` and `011` have the same depth, and every point word and every eligible earlier-difference word so far is zero on both tapes. Their exact marks are $9/32$ and $57/128$. Append the same `1`. The points become $21/16$ and $23/16$, on opposite sides of $\sqrt2$. A receiver who kept only those words and the depth cannot answer both. Conversely, `011` and `01100` give the same exact mark. With the tick forgotten, the next `1` lands at $23/16$ or $89/64$, again on opposite sides. Dido's full record includes the native prefix and the actual mark. Both losses concern a receiver who discarded the specified part. [Earlier zero-padding example](RETAINED-MARKS.md#the-digit-at-011)

**One infinite native history.** Run the one-bit affine reader on `101010…`. Dido may choose any retained occurrence after every arrival. One installation answers every such word correctly, and its first committed mark at $3/2$ is $9/16<\log_2(3/2)$. [All-pairs theorem](formal/Arithmetic/AffinePower.lean#L117) · [Strict error](formal/Arithmetic/AffinePower.lean#L150)

Allowing higher precision later would change the verdict, even without revisiting $3/2$. At six bits the old mark is exactly 36 cells, while $(3/2)^{64}>2^{37}$. At any later arrival whose point word is correct, subtracting Dido's old mark subtracts exactly 36 cells. The native difference subtracts at least 37. More generally, two correct tests at the later arrival, one for its point and one for its difference from the old tie, bound the old error by $2\cdot2^{-p}$. The old point error is the difference of two errors, each smaller than one cell in magnitude. If Eve may request these two words at unbounded precision for that same tie, its old mark must already be logarithmic. The diagnostic stipulates the logarithmic reference and fixes precision before the first move. [Checked six-bit failure and general bound](experiments/retained-reading/ChaseWitnesses.lean#L18) · [Owner’s fixed-precision decision](RETAINED-MARKS.md#dido-chooses-after-the-arrival)

## Two catches after two halvings

Eve starts at $x_0=1$, multiplies by $3/2$ each tick, and halves on reaching two. Dido counts each halving as one whole turn, writes $C_n$ for the count, and keeps the exact installed reading $q_n=f(x_n)$ at each arrival. The exponential claim there is $x_n=2^{q_n}$. The integer $n$ counts Eve’s moves. This is the proposed physical cursor. Going from $3/2$ to $9/8$ on it is a single physical tick. Their native addresses `1` and `001` are separate root replays if the only hardware is the prefix reader. [Cursor permissions](CARRY-CLOCK.md#scoring-a-replayed-cursor)

Announce this score before play. Dido saves the actual advance $\rho$ on the first tick. Whenever the **last two ticks both halved**, she sets two targets from the mark she now holds, one and two copies of that original piece ahead. She scores the next two arrivals, one unit tick apart, comparing their lifted positions with those targets. Writing $Q_n=q_n+C_n$, both $Q_{n+j}=Q_n+j\rho$ for $j=1,2$ must hold. Eve's future positions come from her own multiplication. The targets are bound before either arrival. Dido retains the old length, counts and marks throughout. Both the targets and the arrival readings belong to this installation. An independently placed peg of Eve’s would require its own placement rule. The right to copy and these deadlines are proposed rules for contact.

Here is a single installation for all time. Put $a=9/8$, $d=a^3(a-1)=729/4096$. For $x^2=2^k r$ with $1\le r<2$, set $f(x)=(k+H(r))/2$. Define

$$
H(r)=j d+a^{3-j}(r-a^j)
\quad\text{on }[a^j,a^{j+1}],\quad j=0,1,2,3.
$$

Continue from $(a^4,4d)$ with slope $1/2$ until $r=7463/4096$, then use $H(r)=r-1$ up to two. The pieces meet, increase strictly and take 1 to 0 and 2 to 1. All slopes and breakpoints are dyadic. Alice needs only squaring, comparisons and dyadic arithmetic to issue exact advances. Every one-bit point and difference word remains correct on every native tape. Indeed $2\log_2 x=k+\log_2 r$. Subtraction borrows one cell exactly when the two fractional offsets decrease, and $H$ preserves their order, including ties. This argument also applies to the other increasing offsets below. [Checked order criterion and installation](experiments/retained-reading/ChaseWitnesses.lean#L81) · [Maintained borrow criterion](formal/Arithmetic/AffinePower.lean#L18)

Two successive halvings occur exactly when the resulting $x$ lies in $[1,a)$ after at least two ticks. To see this, if $u$ was the position two ticks ago and $c$ their carry count, then $2^c x=(9/4)u$ with $1\le u<2$. From such an $x$ the next positions are $3x/2$ and $9x/8$, with carries 0 and 1. Their normalized squares are $ar$ and $a^2r$ for $r=x^2$. On $1\le r\le a^3$ the construction gives $H(ar)=H(r)+d$. Consequently both lifted strides are exactly the piece earned from 1 to $3/2$, namely $\rho=(1+d)/2=4825/8192$. The irrational rotation with stride $\log_2(3/2)$ visits the open gate interval infinitely often. Every positive arrival has irrational native time $n\log_2(3/2)-C_n$ and a dyadic committed mark. **Every scored arrival is off the exponential and every target is hit.** The exact trace finds 50 gate openings through tick 300, beginning at 7, 12 and 19. [Checked gate and two copies](experiments/retained-reading/ChaseWitnesses.lean#L142) · [Density and irrationality](formal/Arithmetic/CarryClock.lean#L263)

### Keeping count from the root

Keep exactly the same gates and deadlines, and now compare with one copy for **every elapsed tick from the root**. The installation misses the very first such deadline, tick 8. By the deadline at tick 85, every bounded history using this first piece would need $q_{85}=85\rho-49=8717/8192>1$. If equality is demanded at every tick, the installation's first unequal stride is at 5 and the first impossible bounded mark is at 17. [Exact failures](experiments/retained-reading/chase_witnesses.py)

Take any sequence of committed $q_n\in[0,1]$. If Dido can compare $N$ copies with the lifted advance from tick $i$ to $i+N$, equality gives

$$
N(\rho-\log_2(3/2))
=\bigl(q_{i+N}-\log_2 x_{i+N}\bigr)-\bigl(q_i-\log_2 x_i\bigr).
$$

Its absolute value is at most two. Successful comparisons spanning arbitrarily many ticks therefore force the rate, even if their starting points change. In particular, auditing at sparse unbounded deadlines suffices if an unbroken copy count runs from the **original root** through the silent ticks. At every such rooted deadline the arrival itself is then logarithmic. If every tick must answer, every committed arrival is logarithmic, even when Alice chooses her next reading using her entire past. Extending that conclusion to unvisited positions still needs a hypothesis on the reading there. [Checked interval and adaptive theorems](formal/Arithmetic/ChaseWindows.lean#L11) · [Extension by monotonicity](formal/Arithmetic/CarryClock.lean#L320)

On the same walk, Dido can also keep an instruction outstanding from a local halving. A report on each subsequent halving lets her reconstruct the intervening multiplication count without hearing an empty tick. [What Dido can settle at encounters](SILENT-MOVES.md#a-standing-demand-that-can-actually-fail)

## Same observations, different timed verdicts

In each pair the inputs, the requested ties and the score are common to the two plays. The first two receivers know the family of installations and observe its reports. Giving them its private coefficients or letting Dido signal a numerical difference through her choice of tie would enlarge that record.

**On one native tape.** At $p=1$ use `0011`. Before the last bit, Dido retains the root and the first advance $17/128$, issued at `001`. Give her the proposed right to place a second copy and test the next endpoint. One installation hits the target $136/512$ and the ordinary affine reader arrives at $105/512$. To obtain the first installation write $s=r-1$ and replace the affine offset by

$$
s+\max\bigl(0,\min(s-68/256,\ 31/256,\ (167/256-s)/2)\bigr).
$$

Its slopes are $1,2,1,1/2,1$. The two readers agree exactly through the first advance, and every one-bit word agrees for every late choice of tie, even at the disputed endpoint. This separates two plays for a **word-only receiver** with the same input tape and the same calibrated peg. Dido, who actually holds the last numerical advance, can tell them apart. [Exact native trace](experiments/retained-reading/chase_witnesses.py#L107)

**On the multiplication walk.** Replace $H(r)$ above by $H(r)+\tfrac12\max(0,1/64-|r-a^2|)$. The triangular addition preserves strict increase and both endpoints. The first piece and all one-bit word reports on all tapes agree. Even a receiver given the old gate's exact root-tied releases on `1` and `01` gets the same lengths, $4825/8192$ and $2755/8192$, with the promised three-bit words `100` and `010`. On every other exit that gate is silent. At $9/8$ the two actual readings are $d$ and $d+1/256$. Exactly one hits the two-copy target from the root at tick 2. Under the two-halvings score itself the rival's first missed target comes from the gate at 48, on arrival 49. The earlier gate verdicts agree. An exact cursor report at the relevant arrival supplies information that the releases and the carry record omit. [Release gate](CARRY-CLOCK.md#scoring-a-replayed-cursor) · [Exact comparison](experiments/retained-reading/chase_witnesses.py#L125)

**With the same exact marks, advances and carries.** Use the successful installation in both plays. Give the actuator a positive lifted displacement and one tick to execute it. Suppose it may vary its speed within the tick and publishes only the committed endpoints. Keep Dido's original root peg stationary. In slot two both plays go from $\rho$ to $2\rho$ on the lift. At slot fraction $s$, let one travel to $\rho+\rho s$ and the other to $\rho+\rho w(s)$, where $w(s)=s/2$ up to $1/2$ and $w(s)=(3s-1)/2$ thereafter. Use identical traversals outside this slot. Score **occupancy of the root at the single deadline $s=3367/4825$** in both plays. The first is at one whole turn. The second is at $7463/8192$ and crosses one at $3853/4825$. All exact whole-tick observations, including later measurements from retained marks, agree. A timestamp of the crossing separates the plays. The timed-energy experiment prescribes uniform traversal of each arc and thereby excludes the second trajectory. The native diagnostic specifies observations at arrivals. Deriving either a speed rule or a crossing report from the chase is still open. [Actuator arithmetic](experiments/retained-reading/chase_witnesses.py#L168) · [Uniform-motion premise](CARRY-CLOCK.md#the-timed-form-of-didos-equality)

## Reproduce

From the repository root, with the normal Lean dependencies built, run

```sh
python3 -B experiments/retained-reading/chase_witnesses.py
cd formal
lake env lean -DwarningAsError=true ../experiments/retained-reading/ChaseWitnesses.lean
```

The Python trace uses exact rational arithmetic, checks the inverse on all addresses through depth eight at precisions one through five, and compares all ordered pairs on a 128-point grid against rational powers. The Lean experiment checks the inverse formula, the later precision test, the gated installation and its two copies. Infinitely many gate visits use the maintained density theorem. [Imported bounds on committed histories](formal/Arithmetic/ChaseWindows.lean) · [Lean setup](README.md#reproduce-the-lean-passes)
