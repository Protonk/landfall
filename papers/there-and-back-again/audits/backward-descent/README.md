# Play the descent backward

Starting revision on `main` was `08c785fc6a2921874d2c50863233d06cd2fcd873`. This review is on `review/play-the-descent-backward`. Give the readers the first sheet and keep the key at the other end of the table. [Reader sheet](READER.md) · [Answer key and played rounds](ANSWER-KEY.md)

## Why the game gives the question-mark value

**Claim.** For every rational $r\in[0,1]$, the game played from $r$ has numerical value $Q(r)$ in the paper's normalization.

Every reduced interior fraction $p/q$ has a birth cell. While it lies strictly between $a/b$ and $c/d$, the determinant $bc-ad=1$ gives

$$
q=d(bp-aq)+b(cq-dp)\ \ge\ b+d.
$$

Each step down the search increases $b+d$. Thus the search must hit $p/q$ at a finite cut. Until that hit only one child contains it, so its birth endpoints are unambiguous. [The denominator bound in §6.2](../../THERE-AND-BACK-AGAIN.md#62-the-next-informative-question)

Define $G$ by the moves. At the ends $G(0)=\{\,\mid\,\}$ and $G(1)=\{G(0)\mid\,\}$, with values $0$ and $1$. For a fraction $r$ born between $l$ and $h$, set $G(r)=\{G(l)\mid G(h)\}$. Both destinations were available before $r$ was inserted, so this defines a finite game.

At the root the two endpoint games agree with $Q(0)=0$ and $Q(1)=1$. Suppose agreement holds at both ends of a depth-$d$ cell. Read its address as a binary integer $j$, taking $j=0$ at the root. Section 5.4 pairs those ends with $j/2^d$ and $(j+1)/2^d$. These are the two option values for the newly inserted mediant, in strictly increasing order. By John Horton Conway's simplicity theorem (*On Numbers and Games*, ch. 2, Theorem 11), the value of this game is the earliest number strictly between them. The numbers born on finite days in $(0,1)$ are exactly the dyadics, appearing in order of increasing reduced denominator. The grid of denominator $2^d$ and all coarser grids miss the open interval. The next grid puts exactly one mark there, $(2j+1)/2^{d+1}$. This is also the midpoint that §5.4 assigns to the mediant. Both child cells now have agreement at their endpoints, proving the claim by induction. [Conway applies the theorem to numerical options, 2nd ed., ch. 8, pp. 81–82](https://sites.math.rutgers.edu/~zeilberg/EM13/onag2.pdf#page=8) · [The paper's cell pairing, §5.4](../../THERE-AND-BACK-AGAIN.md#54-descend-in-one-coordinate-and-evaluate-in-another)

Adjacency on one dyadic grid is what earned the midpoint. For example, $\{0\mid 3/4\}=1/2$. The half is already inside when it first appears, a full generation before the quarters. Averaging those options would give $3/8$.

## What §5.4 checks in Lean

- For each word $w$ of length $d$, `SternBrocot.questionMark_left` gives the lower endpoint value $j/2^d$ and `questionMark_right` gives the upper value $j/2^d+2^{-d}$, with $j$ the integer address of $w$. The nearby `questionMark_equal_children` proves the root values and the midpoint identity for the mediant in every cell. [Left endpoint](../../../../formal/Arithmetic/SternBrocot.lean#L362) · [Right endpoint](../../../../formal/Arithmetic/SternBrocot.lean#L404) · [Equal children](../../../../formal/Arithmetic/SternBrocot.lean#L423)
- The other two links concern continued fractions. For any list of positive digits and any tail $u\in[0,1]$, `ChangeEvaluation.conjugate` evaluates the head in question-mark coordinates at $Q(u)$. In the same namespace, `ofDigits_append` proves that appending digit lists composes their actions. With tail zero, `terminal` and `half_controls` give the two strip values directly. [Free tail](../../../../formal/Arithmetic/ChangeEvaluation.lean#L41) · [Composition](../../../../formal/Arithmetic/Continuation/HeadAction.lean#L60) · [Terminal value](../../../../formal/Arithmetic/ChangeEvaluation.lean#L47) · [Two rectangles](../../../../formal/Arithmetic/ChangeEvaluation.lean#L311)

A related formal result uses sign sequences on the dyadic grid of $[1,2]$. There the midpoint name is an initial segment of every name strictly between the endpoint names, and its numerical value is their midpoint. The induction above supplies the identification of the rational board's legal-move game with $Q$. [Simplest sign name](../../../../formal/Arithmetic/SignName.lean#L202) · [Value of that name](../../../../formal/Arithmetic/SignName.lean#L298)

I ran `lake build Arithmetic.ChangeEvaluation Arithmetic.SignName` in `formal/`. Lean also checked $Q(2/5)=3/8$ and $Q(3/5)=5/8$ by applying `terminal` to the lists $[2,2]$ and $[1,1,2]$ and rewriting with `half_controls`.

## Placement

**Use a handout at the end of §5.2.** I played both seats in a desk trial. With §5.3 covered, the two birth endpoints let a reader calculate a value even though Left wins on either strip. Keep the reversed half as the last finite round. Matching the counters gives the same copying strategy to Right on one strip and Left on the other. That makes “worth more than half” a claim a partner can challenge over the board. The extra rule earns its place once the readers have their two numbers.

Keep the carry question for a return to the handout after §6.3. At the fifth binary place the readings visibly part company. Counting all halves through tick 32 puts the stride below $19/32$, while reading the first five mediant choices puts its question-mark value above that mark. [Counts and the Conway cut](ANSWER-KEY.md#the-carry-tape)

With $3/5$ against the reversed half, Left can open straight to $1/2$ and give Right the first turn on two matching boards.
