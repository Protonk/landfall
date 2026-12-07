# A long span and a long run

$$
\underbrace{9/8}_{\text{halved at tick 2}}
\longrightarrow
\underbrace{27/16}_{\text{no halving at tick 3}}
\longrightarrow
\underbrace{81/64}_{\text{halved at tick 4}}.
$$

Eve starts at 1, multiplies by $3/2$ each tick and halves when the product reaches or exceeds two. Try the reading $f(x)=\log_2 h(x)$, with $h(x)=x$ through $3/2$ and $h(x)=3/2+2(x-3/2)^2$ above it. Dido keeps the first piece $\rho=f(3/2)-f(1)=\log_2(3/2)$. Both halved endpoints read exactly. At the middle arrival $h(27/16)=201/128<216/128=27/16$, so the reading falls short by $d=\log_2(72/67)>0$. Counting a halving as one turn, the advances are $\rho-d$ and $\rho+d$. Both fail individually. Together they pay $2\rho$. [Checked witness](formal/Arithmetic/ConsecutiveCopies.lean#L167)

This rival is rooted, strictly increasing and bounded in $[0,1]$. A halving lands at $(3/2)x/2<3/2$, where the rival agrees with the logarithm. Its lifted mark $Q_n=f(x_n)+C_n$ there equals $n\rho$, where $C_n$ counts halvings. **Any two** post-halving endpoints therefore pay one original piece per elapsed multiplication. Such spans can be arbitrarily long since the next halving always comes within two moves. [All-pairs theorem](formal/Arithmetic/ConsecutiveCopies.lean#L175) · [Return bound](experiments/retained-reading/SilentMoves.lean#L19)

If the markers travel forward along their arcs on the unit circle, every peg gives the same passage count for the two readings over ticks 2 to 4. Each peg counts its lifted copies in the same interval $(Q_2,Q_4]$. The logarithmic marker reaches the peg at phase $\log_2(27/16)$ at tick 3. The rival passes it during the next move. [Passage tallies in the Bandle note](CARRY-CLOCK.md#the-timed-form-of-didos-equality)

## What consecutive tests determine

Keep the walk and the commitment to one rooted monotone $f:[1,2)\to[0,1]$. Each passing move pays its installation’s first piece, $Q_{n+1}-Q_n=\rho$. If for every $L\ge1$ some run of $L$ moves passes, summing gives arbitrarily long exact spans. Bounded marks force $\rho=\log_2(3/2)$. Hence $e_n=f(x_n)-\log_2 x_n$ is constant across the $L+1$ arrivals of each good run, with a possibly different constant on another run. [Rate theorem](formal/Arithmetic/ChaseWindows.lean#L24) · [Reading theorem](formal/Arithmetic/ConsecutiveCopies.lean#L74)

In logarithmic phase the walk is an irrational rotation. Backward translates of any nonempty open interval cover the circle by density. A finite subcover bounds the waiting time from **every** starting phase. Fix $0<t<1$ and $0<\varepsilon<\min(t,1-t)$. Take one good run long enough to hit four intervals. Visits to $(0,\varepsilon)$ and $(1-\varepsilon,1)$ bound its error between $-\varepsilon$ and $\varepsilon$ since readings lie in $[0,1]$. Visits to $(t-\varepsilon,t)$ and $(t,t+\varepsilon)$ on that same run bracket $f(2^t)$ by monotonicity, giving $|f(2^t)-t|<2\varepsilon$. Let $\varepsilon$ decrease to zero. Rooting gives $f(1)=0$. [Uniform return bound](formal/Arithmetic/RotationVisits.lean#L9)

## A Banach–Mazur game on schedules

Fix the walk and installation before play. Alice and Eve alternately append nonempty finite binary blocks to a public schedule. A 1 calls for Dido to compare the next move’s lifted advance against her original piece. A 0 leaves it untested. Dido can follow the calls in order using the two marks and the carry. The walk supplies every carry. Eve seeks a failed call, Alice a pass on every call.

On her $k$-th turn ($k\ge1$) Eve appends $1^k$. Every extension preserves her calls. Schedules containing $1^L$ form an open set because a finite prefix witnesses the run, and a dense set because any prefix can be extended by $1^L$. Their intersection over $L$ is comeagre. Eve’s rule exposes every wrong fixed reading without knowing where it is wrong. Passing every call would give arbitrarily long passing runs. The logarithmic reading passes every schedule by the one-move identity. This strategy argument is on paper. Lean checks the implication from its completed schedules and the category statement at every irrational stride. [Runs and recognition](formal/Arithmetic/CheckSchedules.lean#L40) · [Comeagre schedules](formal/Arithmetic/CheckSchedules.lean#L49) Long runs are one sufficient schedule. The schedules that defeat every wrong reading are exactly those whose calls start at positions dense in $[1,2)$, and Eve can choose her own calls at separated ticks even when Alice appends adjacent calls. [Logarithmic stride](formal/Arithmetic/CarryClock.lean#L116) · [Where the checked moves must start](DENSE-CHECKS.md)

## Carrying the demand through the chase

“Test the next $L$ multiplications against this same piece.” The first open permission is Eve’s right to leave that order binding across a handoff. Dido or her successor would need the piece, the last committed mark and the number of calls still owed. Take $L=2$ at $9/8$. Dido hears nothing at $27/16$. At tick 4 the ordinary halving report `H` accounts for the silent move and the halving. With the endpoint marks she can settle the span. The endpoint record gives the same total for the rival and the logarithm. A controller that acts on the held middle mark can instead supply one bit at H. With an exact total that bit decides either individual equality. [Receiver theorem](formal/Arithmetic/MovePassage.lean#L164) Single calls that start densely would serve in place of the order, so the number of calls still owed need not survive a handoff. Something must still act on Alice’s mark at silent arrivals. [Standing demand at a halving](SILENT-MOVES.md#a-standing-demand-that-can-actually-fail) · [Owner question about the original piece](OPEN-QUESTIONS.md#after-alice-refines-may-eve-demand-a-second-copy-of-the-original-piece) · [What the criterion changes](DENSE-CHECKS.md#what-this-changes-in-the-chase)

Alice can refine her computation while bound to $f$ if it still issues that reading. Changing a future value while honoring earlier marks gives a different installation. On a represented cursor, permission to replay the native address `1011` from its retained root could give Dido the missing reading at $27/16$. Whether Alice arrived before Eve left also depends on the order of their acts at the peg. [Cursor replay](CARRY-CLOCK.md#scoring-a-replayed-cursor) · [Owner question about refinement](OPEN-QUESTIONS.md#may-alice-change-the-installation-that-earned-a-pass-before-eves-next-move) · [The two possible orders](SILENT-MOVES.md#what-can-be-measured-between-events)
