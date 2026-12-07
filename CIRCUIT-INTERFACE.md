# A late bit query on a completed continued-fraction head

Fix a public integer $S\ge1$. Read $S-1$ gap bits $x_0,\ldots,x_{S-2}$ from left to right along a row of $S$ positions. A 1 cuts the row. The block lengths form the positive digits $D=(a_1,\ldots,a_k)$. The inverse places cuts at the proper partial sums. Every mask is valid and each list of digit sum $S$ occurs once. The length frames a completed head. A silent source would need a separate completion rule. [Encoding, inverse and digit sum](formal/Arithmetic/Continuation/Frame.lean#L13)

Put $H_a(t)=(2-t)/2^a$ and $H_D=H_{a_1}\circ\cdots\circ H_{a_k}$. After the head comes a selector $e\in\{0,1\}$ and an index $j$. Selector 0 keeps the empty continuation, with reading 0. Selector 1 appends the digit 2, with reading $H_2(0)=1/2$. The requested Boolean function is

$$
K=2^{S+1}H_D(e/2),\qquad F_S(x,e,j)=\left\lfloor K/2^j\right\rfloor\bmod 2.
$$

$K$ is an integer in $[0,2^{S+1}]$ by the recurrence below. Use $W=S+2$ value bits, bit zero least significant. Already at $S=1$, the head $(1)$ gives $K=4$ on $e=0$. The $q=\lceil\log_2 W\rceil$ index wires encode $j=\sum_{i=0}^{q-1}j_i2^i$. Return 0 for $W\le j<2^q$. There are $S+q$ input wires and one output. [Boolean evaluator and correspondence](formal/Arithmetic/Continuation/Frame.lean#L73)

**Boolean acceptance test.** At $S=2$ the result word represents $4-e$ for $x_0=0$ and $4+e$ for $x_0=1$. To check the table, take the bit of weight four in each displayed word.

| $x_0$ | $e$ | $j_1j_0$ | $K$ | $K$ in four bits, high to low | $F_2$ |
|---|---|---|---:|---|---:|
| 0 | 0 | 10 | 4 | 0100 | 1 |
| 1 | 0 | 10 | 4 | 0100 | 1 |
| 0 | 1 | 10 | 3 | 0011 | 0 |
| 1 | 1 | 10 | 5 | 0101 | 1 |

## The play at the cut

At tick three of Eve’s multiply-and-halve walks by $4/3$ and $3/2$, the carry receiver has closed $(2)$ and $(1,1)$ respectively. Both terminal values are exactly $1/2$. Their actions in the question-mark coordinate are $1/2-t/4$ and $1/2+t/4$. Both walks issue digit 2 at tick seven. The readings become $3/8$ and $5/8$, so a receiver handed only the old value owes opposite bits. The ticks are experimental observations. Lean proves the actions and readings. [Common-time experiment](experiments/gauss-minkowski/test_change_evaluation.py#L56) · [half_controls](formal/Arithmetic/ChangeEvaluation.lean#L311) · [Change-evaluation account](CHANGE-EVALUATION.md#which-pieces-compose)

Alice’s Boolean input begins *after* digit discovery. She reads the gap bits and hands over one record. Dido may then choose either continuation and any index. The receiver sees the record and query and must return the specified bit on every play. Normalizing the two terminal names to one would erase the distinction Dido tests. [Handoff and correctness predicate](formal/Arithmetic/Continuation/Frame.lean#L89)

## Evaluation using bounded integers

Start at the rightmost position. Its head is $(1)$, so the scaled integer is $4-e$. Suppose the suffix already represents $m$ positions, with reading $h$ and integer $v=2^{m+1}h$. Prepend a position and inspect its gap. A 0 lengthens the first digit by one, halving $h$. A 1 prefixes the digit 1, giving $1-h/2$. With the new scale $M=2^{m+2}$ the updates are

| Gap | New integer |
|---|---:|
| 0 | $v$ |
| 1 | $M-v$ |

Initially $0\le v\le4$. At each step $v\le M/2$, so both updates are integers in $[0,M]$. Induction gives the range and scale identity. Lean’s executable `scaled` acts directly on gap bits and returns a bounded natural. `answer` reads its selected bit. Theorems `scaled_eq` and `answer_spec` identify that integer and bit with the `ofDigits` action for every input. [Recurrence and proof](formal/Arithmetic/Continuation/Frame.lean#L57) · [Bit specification and unused indices](formal/Arithmetic/Continuation/ScaledAction.lean#L54)

## Two access rules

**One left-to-right pass, late query.** A deterministic receiver gets all its information about $x$ from one fixed $b$-bit record, including any earlier output it can consult. In the one-way communication matrix, a row is a mask and a column is a query. If two rows agreed, the $W$ valid bits at each $e$ would give equal integers. Cancel the public scale. Equal readings at 0 and $1/2$ imply equal actions by `two_tests`, equal lists by `ofDigits_injective`, and equal masks by the inverse encoding. Thus each pair of distinct masks differs at a *valid binary query*. A shared record would force the same answer there. There are $2^{S-1}$ distinct rows, so $2^b\ge2^{S-1}$. Copying each gap into its own slot as it arrives attains **exactly $S-1$ bits**, including zero at $S=1$. The necessity proof allows arbitrary computation before the cut. [Two probes](formal/Arithmetic/Continuation/HeadAction.lean#L67) · [Faithful actions](formal/Arithmetic/ChangeEvaluation.lean#L294) · [Encoded separation and sharp bound](formal/Arithmetic/CircuitInterface.lean#L18)

The same bound holds with digit 2 announced before the head. For masks first differing at gap $i$, the single late index $j=S-i$ reads the parity up to and including that gap. If Dido first announces a menu $T$ of nonempty prefix lengths, exactly $|T|$ bits must cross the cut. Every answer pattern on that menu is realized by a framed mask. A chase restricting the reachable heads needs its own count of realized patterns. [Bit formula and fixed-selector handoff](PREFIX-PARITY.md) · [Menu theorem and the empty continuation](PREFIX-PARITY.md#one-late-prefix-from-a-public-menu)

**Whole-input circuit.** Supply $x,e,j$ together, with free fan-out. Count each binary AND, binary OR, unary NOT and the shared zero constant once. Inputs and wires are free. Inputs and constants have depth zero. [Gate generator](experiments/circuit-interface/circuit.py#L10)

1. Initialize a little-endian $W$-wire word to $(e,e,\neg e,0,\ldots,0)$. Visit gap indices $i=S-2,\ldots,0$. In stage $i$ the one bit of the minuend $M$ is at position $S+1-i$.
2. Subtract the current word from $M$, rippling a borrow from low to high, initially zero. For word bit $u$ and incoming borrow $c$, form $a=u\lor c$, $b=u\land c$, $d=a\land\neg b$. A zero bit of $M$ gives difference $d$ and outgoing borrow $a$. A one bit gives difference $\neg d$ and outgoing borrow $b$. At each column select the old bit when $x_i=0$ and the difference when $x_i=1$. A multiplexer costs four gates using $(\neg s\land l)\lor(s\land h)$. The integer bound above ensures the final borrow is zero.
3. Pad the word with zero wires to $2^q$ entries. Use $j_0$ to select between adjacent entries, then $j_1$ between adjacent results, up through $j_{q-1}$. The surviving wire is the answer, including on the padded indices.

Initialization costs two gates. Each gap uses at most $9W$ gates, hence at most $9W$ depth. The tree uses $2^q-1$ multiplexers in $q$ levels. **Ripple size is at most $2+9W(S-1)+4(2^q-1)$ and depth at most $1+9W(S-1)+3q$**, both $O(S^2)$. These loops generate the netlist in polynomial time from $1^S$. If a circuit passes $b$ bits computed from $x$ alone to an output side that sees only those bits and $(e,j)$, then $b\ge S-1$. An unrestricted circuit may read $x_i$ directly. Sharing subtree parities gives it linear size and logarithmic depth. The single fixed query $e=1,j=2$ supplies matching asymptotic lower bounds by dependence on all the gaps. [Second generator and gate counts](PREFIX-PARITY.md#whole-input-size-and-depth)

## Reading a circuit claim

| What to locate in the paper | What changes for this task |
|---|---|
| **Input order and reuse** | Does its machine receive $x$ again after the cut? Can it see $e,j$ early, or name an earlier input wire? Our one-pass order is the gaps from left to right followed by the query. The circuit can reuse any wire. |
| **Unit of cost** | Width $w$ counts possible nodes at a layer of a branching program. Naming one of $w$ states takes $\lceil\log_2w\rceil$ bits at a known layer. The handoff counts binary record bits. A circuit counts gates and longest gate path. A $W$-bit integer occupies $W$ Boolean wires in this construction. |
| **Length, program and advice** | $S$ is a digit sum. A single binary partial quotient $S$ needs only $\lfloor\log_2 S\rfloor+1$ payload bits. Here $S-1$ gaps are present even for that head. One fixed generator produces a wired circuit per $S$. Advice can vary with length without a generator. The displayed powers of two are computed from public indices. |
| **Output and horizon** | Evaluation returns $F_S$ on the given input. Holding a prefix and the query fixed, existence asks whether *some* completion earns 1, search must produce one, and counting asks how many. The finite play scores one announced request. Success through all depths requires a compatible play or strategy meeting an entire sequence of tests. |
| **Whose probability?** | The record theorem quantifies over every input and late query. Distributional correctness averages under a specified law. Coins tossed by a verifier or estimator randomize its answer on a fixed instance. A law on paths sampled at one fixed tick and a time average of observations along one path define different experiments. [Ensemble memo, observation times](https://github.com/Protonk/benford/blob/d01812ad2e36d0c5cd6ec07fcdd8e171423e2f94/memos/synthesis/substrate/THE-ENSEMBLE.md#L49-L55) |
| **Oracle access** | A SAT decision oracle answers an existential question about the supplied formula. To learn a particular producer’s hidden state the receiver would need a channel carrying information about that run. |

**Barrington.** Theorem 1 turns a depth-$d$ fan-in-two AND/OR circuit over input literals into a width-five permutation program of length at most $4^d$. To put the shared-prefix circuit in that form, carry each gate's value and complement using De Morgan's laws and express zero as $e\land\neg e$. Depth remains $O(\log S)$, so the whole-input family has polynomial-length width-five programs. [Shared-prefix depth bound](PREFIX-PARITY.md#whole-input-size-and-depth) · [Barrington, JCSS 38 (1989), Thm. 1, pp. 152–153](https://people.cs.umass.edu/~barring/publications/bwbp.pdf#page=3)

Section 1 gives each instruction an input index and two maps. The prescribed schedule can revisit any variable. On p. 153 the AND example queries $1,2,1,2$. Name wire 1 a head bit and wire 2 the selector. The third instruction reads the head bit *again after the selector*. The proof repeats the two subprogram schedules in its commutator. A five-state handoff fails already at $S=4$, where eight records are necessary even with the selector fixed. [Instruction model, pp. 150–151](https://people.cs.umass.edu/~barring/publications/bwbp.pdf#page=1) · [AND example, p. 153](https://people.cs.umass.edu/~barring/publications/bwbp.pdf#page=4)

**Stockmeyer.** Fix an instance $I=(1^S,p,e,j)$, where $p$ is a prefix of the mask. Range over exactly the $m=S-1-|p|$ remaining gap bits $z$. Count $C(I)=|\{z:R_I(z)=1\}|$ for $R_I(z)=F_S(pz,e,j)$. Guessing those $m$ bits and evaluating the explicit circuit gives one accepting computation per successful completion, hence a $\#\mathrm P$ count. In the table, $p$ empty, $e=1$, $j=2$ gives $C=1$.

Stockmeyer’s Theorem 3.1 gives a deterministic polynomial-time approximation with a $\Sigma_2^{\mathrm P}$ oracle. For a given $r$, its oracle predicate asks whether there exist $r$ binary $r\times m$ matrices such that for every accepting $z$ at least one matrix sends $z$ to an image shared by no other accepting string. For fixed $\epsilon,d>0$ the multiplicative factor is $1+\epsilon L^{-d}$ at instance length $L$. The oracle is an extra resource supplied to the estimator. [Stockmeyer, SIAM J. Comput. 14 (1985)](https://doi.org/10.1137/0214060) · [§3, Thm. 3.1 and predicate (2), pp. 857–858](https://web.archive.org/web/20091028104655id_/http://www.geocities.com/stockmeyer@sbcglobal.net/approx_sp.pdf#page=10)

A SAT decision query implements the paper’s **intersection** test on a specified bucket. After fixing $I$ and $r$, draw independent fair bits for an $r\times m$ matrix $A$ and an $r$-bit vector $b$. Ask whether $\exists z\ (R_I(z)=1\ \land\ Az=b)$ over $\mathbb F_2$. The bucket has expected occupancy $C(I)/2^r$. SAT returns one nonemptiness bit. [§2.1, intersection test, p. 851](https://web.archive.org/web/20091028104655id_/http://www.geocities.com/stockmeyer@sbcglobal.net/approx_sp.pdf#page=3)

To identify a CNF model count with $C(I)$, declare all $m$ play variables, fix the instance constants, impose a biconditional for each gate, and assert the output. Topological evaluation gives exactly one auxiliary assignment per accepted $z$. For the bucket count, fix $A,b$ and assert the conjunction with the encoded hash test. For a merely equisatisfiable encoding, count the projection onto $z$ or prove unique extension.

To turn $C(I)$ into a play probability, draw the $m$ remaining gaps once as independent fair bits after $p$, and issue the fixed query at the cut. The probability of output 1 is then $C(I)/2^m$. In the table’s last two rows that gives $1/2$. Under a biased gap it equals the probability of a cut. A query chosen in response to the realized mask needs its own selection rule. The hash coins belong to the estimator.

## Reproduce

Fetched `origin/main` at `7998d608f9435080d62fa59b8060936ba0d5db4d` supplied `half_controls`, `two_tests` and `ofDigits_injective`. [Pinned source](https://github.com/Protonk/landfall/blob/7998d608f9435080d62fa59b8060936ba0d5db4d/formal/Arithmetic/ChangeEvaluation.lean) · [Maintained verification](AUDIT-HANDOFF.md#one-bit-after-a-completed-head)

After the README Lean passes, run from the repository root. The first command compares every mask, selector and encoded index through $S=8$ with the independent exact digit sum and the generated gates. The second prints a complete netlist with numbered wires for $S=2$. [Build and kernel replay](README.md#reproduce-the-lean-passes) · [Rational reference](experiments/gauss-minkowski/farey_dyadic.py#L216)

```sh
python3 -B experiments/circuit-interface/circuit.py
python3 -B experiments/circuit-interface/circuit.py --netlist 2
```
