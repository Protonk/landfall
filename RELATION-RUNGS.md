# Rungs under the arithmetic question

The eventual arithmetic question is whether an algebraic relation $P(e,\ln2)=0$ would require a machine to identify two histories whose continuations must differ. This note puts rungs under it. Each rung names a kind of relation, the walk on which it can be stated, the machine the relation would give, what excludes the relation, and what play supplies without a theorem. The support for a line is a Lean theorem, a recorded exact run, a derivation written here, or a classical theorem cited through the concordance, and each line says which. Nothing here is progress on $P(e,\ln2)$ itself. The note says exactly which statement on which walk that relation is, and what the chase lacks to pose it. [The question as the owner states it](OPEN-QUESTIONS.md#questions-for-later-applications) · [SlideRule’s fourth link](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/reckoning/ETAK.md?plain=1#L138-L172) · [Classical names](CLASSICAL-NAMES.md)

The circle project’s brief on Lindemann’s theorem asks that every step be tagged. **Pre-L–W** uses nothing as late as the Lindemann–Weierstrass theorem. **L–W essential** depends on that theorem. The brief places the theorems of Gelfond and Schneider and of Baker after it, and asks that only their statements be used and that every essential use be flagged. The rungs carry those tags. [The brief’s tags](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/memos/LINDEMANN-BRIEF.md?plain=1#L138-L145) · [Its warning on later theorems](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/memos/LINDEMANN-BRIEF.md?plain=1#L66-L70)

## One question on every rung

On the walk by a figure $m$ the carries show a receiver the stride $\theta=\log_2m$. Her cell of strides shrinks onto it, and the carries hold nothing else about the figure. Every rung asks the same thing about that pair: **is the stride algebraic over its figure?**

| Rung | The relation | The walk | The machine it would give | What excludes it | Tag |
| --- | --- | --- | --- | --- | --- |
| Zero | $m^q=2^p$, a rational stride | Any walk | $q$ states keep the carries | Unique factorization, for a rational figure | Pre-L–W, in Lean |
| One | $A\theta^2+B\theta+C=0$, a quadratic stride | A rational figure | Finitely many states issue the rate letters | The Gelfond–Schneider theorem | Later than L–W, essential |
| Higher degree | A stride algebraic of degree three or more | A rational figure | None is known | The Gelfond–Schneider theorem | Later than L–W, essential |
| Two | $P(e,\ln2)=0$, a stride algebraic over a transcendental figure | The walk by $e/2$ | None is known | Nothing proved. A case of Schanuel’s conjecture | Open |

## Rung zero: the walk closes

**The relation and its machine (Lean).** If $m^q=2^p$ with $q>0$, Eve’s position recurs after $q$ ticks and $p$ halvings, so a machine with $q$ states keeps her carries for ever. If $\log_2m$ is irrational she never stands on her start again, her carries never become periodic, and every machine with finitely many states that advances once per tick reaches one state after two tick counts whose later carries differ. For a rational figure strictly between one and two the logarithm is irrational. The relation is therefore equivalent to a machine that never has to identify two such histories, and for a rational figure it never holds. [`relation_closes`](formal/Arithmetic/CarryClock.lean#L493) · [`never_returns`](formal/Arithmetic/CarryClock.lean#L514) · [`periodic_carries`](formal/Arithmetic/CarryClock.lean#L532) · [`finite_machine_merges`](formal/Arithmetic/CarryClock.lean#L573) · [`rational_factor`](formal/Arithmetic/CarryClock.lean#L263)

**What play supplies (Lean, pre-L–W).** A figure $p/q$ entered against the walk by $a/b$ asserts the relation $a^q=2^pb^q$ to within the test. Those two integers differ by at least one, and from that alone the figure fails at every tick after $q(a^q+1)$. Unique factorization is the only arithmetic used. This rung is complete: the relation, the machine, the exclusion and a deadline are all checked, and none uses a theorem about $e$ or $\pi$. [`figure_deadline`](formal/Arithmetic/ExposureDeadline.lean#L132) · [Account](CARRY-CLOCK.md#a-relation-closes-the-walk)

**On the walk by $e/2$.** There the relation reads $e^q=2^{p+q}$ and would make $e$ algebraic. Hermite’s theorem of 1873 excludes it, and the brief counts that theorem as part of Lindemann–Weierstrass. On this walk even rung zero is **L–W essential**. This paragraph is a derivation here. [The brief on Hermite](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/memos/LINDEMANN-BRIEF.md?plain=1#L22)

## Rung one: the rate letters repeat

**The relation and its machine (classical).** The receiver of the carries issues a rate letter each time her cell is cut, left or right of the mediant. For an irrational stride those letters are eventually periodic exactly when the stride satisfies a quadratic equation with integer coefficients, by the theorems of Euler and Lagrange on periodic continued fractions. Exactly then the question-mark reading of the stride is rational. So a quadratic relation on the stride is equivalent to a machine with finitely many states that advances once per rate letter and issues the letters without error. Without the relation, the argument of `finite_machine_merges` applies to letters as it does to carries: such a machine reaches one state after two letter counts whose later letters differ. That last sentence is a derivation here. [Rate letters and the question-mark reading](CLASSICAL-NAMES.md#rate-letters-digits-and-the-question-mark-reading)

**Where Lean stands.** Lean proves that an irrational stride has a question-mark reading that is not dyadic. Rung one is the next statement, that the reading of the stride is not rational. It is not stated in the library. The direction from a machine to a relation is the elementary one, Euler’s, and could be proved in the Gauss–Minkowski modules with no cited theorem. That is a proposal, and the open questions about reusing those modules come first. [`qmf_not_dyadic`](formal/Arithmetic/CarryCells.lean#L551) · [Before building on the Gauss–Minkowski modules](OPEN-QUESTIONS.md#before-building-on-the-gaussminkowski-modules)

**What excludes it (classical, later than L–W, essential).** For a rational figure the Gelfond–Schneider theorem makes the stride transcendental, so it is no quadratic irrational and the rate letters never repeat. This note knows no proof from the integers of the walk. Under the brief’s rule the statement may be used and the use is flagged. [The stride of a rational figure](CLASSICAL-NAMES.md#the-stride-of-a-rational-figure)

**What play supplies (recorded run).** A stated period is refuted at a finite tick. The digits of the stride of the walk by $3/2$, computed from exact powers, begin $1,1,2,2,3,1,5,2,23$. Each of the twenty rules “the digits repeat with period $p$ after the first $k$”, for $k\le4$ and $1\le p\le4$, fails by the ninth digit, which closes at tick 16,266. A receiver of the carries has refuted all twenty by then. A rule with a longer period or a later start needs more digits, and play gives no bound on how many. [`periods_of_the_stride`](experiments/unbroken-count/rows.py#L311) · [`stride_digits`](experiments/unbroken-count/game.py#L234)

**What a deadline would need.** A candidate quadratic stride at distance $\delta$ from Eve’s is outside the receiver’s cell at every tick after $1/\delta$, since a cell held at tick $n$ has ends $a/b<c/d$ with $bc-ad=1$ and $b+d>n$, and so has width at most $1/n$. A deadline in terms of the size of $A$, $B$ and $C$ is therefore a lower bound for the distance from $\log_23$ to a quadratic number in terms of its height. Baker’s theorem with algebraic coefficients is a bound of that kind. Its statement stands on a reference page here and its constants were not checked. The first two sentences are a derivation here. [The deadline under its classical name](CLASSICAL-NAMES.md#the-deadline-for-a-wrong-figure)

**A control.** Strides with periodic digits exist, and their letters show it at once. In the first 45 rate letters the program counts the different stretches of length 1, 2, 3, 4, 6, 8 and 12.

| Stride | Stretches of each length |
| --- | --- |
| Of the walk by $3/2$ | 2, 4, 6, 9, 16, 21, 23 |
| Of the walk by $e/2$ | 2, 4, 8, 14, 27, 33, 34 |
| Every digit 2, which is $\sqrt2-1$ | 2, 4, 4, 4, 4, 4, 4 |
| Every digit 1, which is $(\sqrt5-1)/2$ | 2, 2, 2, 2, 2, 2, 2 |

The stride $\sqrt2-1$ belongs to the walk by $2^{\sqrt2-1}$. On that walk the carries still never repeat, by rung zero, and four states issue the rate letters for ever. Forty-five letters are evidence about the first two rows and no proof.

## Above rung one

For an algebraic stride of degree three or more no description of its digits is known. The classical theorems run from a machine to transcendence. As the concordance records them, a number whose expansion in an integer base is generated by a finite automaton is rational or transcendental, and one whose continued fraction is so generated is a quadratic irrational or transcendental. An algebraic stride of degree three or more therefore has no finite automaton for its digits. As far as these theorems go, its rate letters are no more regular than those of a transcendental stride. The pattern of rungs zero and one, in which a relation is equivalent to a finite machine for one stream, stops at degree two. For a rational figure the Gelfond–Schneider theorem excludes every degree at once. [Algebraic exactly when a finite machine suffices](CLASSICAL-NAMES.md#algebraic-exactly-when-a-finite-machine-suffices)

## Rung two: the stride is algebraic over its figure

**What one walk can say (Lean and a derivation).** Lean proves that Eve’s position times two to the number of her halvings is $m^n$. Each carry therefore decides whether $m^i$ exceeds $2^j$. A gate or a binary digit of her position decides whether $m^i$ exceeds a rational number times a power of two. Every such test is the sign of a sum of logarithms of $m$, of two and of primes, with integer weights. Eve’s moves multiply positions, which adds their readings. The accounts on record also raise a position to a fixed power, which scales its reading, and take the address reading $x-1$ of one position. None adds two of Eve’s positions, and none multiplies a position by a reading. The relation $P(e,\ln2)=0$ is a sum of terms $e^i(\ln2)^j$ and needs both operations. One walk under the present rules cannot state it. [`orbit_pow`](formal/Arithmetic/CarryClock.lean#L57) · [`log_orbit`](formal/Arithmetic/CarryClock.lean#L69)

**The relation as a statement about one walk (derivation).** Let Eve multiply by $m=e/2$, which lies between one and two. Her stride is $\theta=\log_2(e/2)=1/\ln2-1$, so $e=2m$ and $\ln2=1/(1+\theta)$. Substituting and clearing denominators turns a nonzero polynomial $P$ with $P(e,\ln2)=0$ into a nonzero polynomial $R$ with $R(m,\theta)=0$, and back. So a relation $P(e,\ln2)=0$ exists exactly when the figure and the stride of this walk are algebraically dependent. Since $e$ is transcendental, **that is the statement that on the walk by $e/2$ the stride is algebraic over the figure.**

**That walk can be run (recorded run).** From two rational bounds on $\ln2$ that differ by less than $2^{-200}$, the digits of its stride begin $2,3,1,6,3,1,1,2,1,1,1,1,3,10$. The first 60 carries, multiplied out from two rational bounds on $e$, are the carries of that stride. Each of the twenty periodic rules above fails by the ninth digit, which closes at tick 2,731. [`periods_of_the_stride`](experiments/unbroken-count/rows.py#L311)

**A deadline on that walk (derivation from a theorem that was read).** The walk by $e/2$ compares no two integers, so the deadline of rung zero has no counterpart from play. Its stride is $(1-\ln2)/\ln2$, and a figure $p/q$ within $\delta$ of the stride puts the fraction $q/(p+q)$ within $\delta$ of $\ln2$. Zudilin’s essay gives the irrationality exponent $\mu(\ln2)\le3.8913\ldots$, after Rukhadze. So for every $c$ above that exponent, all but finitely many figures $p/q$ lie farther than $(2q)^{-c}$ from the stride and fail at every tick after $(2q)^c$. The essay does not say which figures are the exceptions. On this walk the deadline is a power of the denominator by a theorem about $\ln2$. On the walk by $3/2$ it is exponential by play alone, and a power only with the source requested. [Zudilin, Theorem 1](https://arxiv.org/abs/math/0404523) · [The request for a bound in two logarithms](SOURCE-NEEDED.md#an-explicit-lower-bound-for-a-form-in-two-logarithms)

**Its neighbours that are theorems (classical).** Three statements stand beside the open one.

- For a rational figure, algebraic over the figure means algebraic, and the Gelfond–Schneider theorem excludes it. That is rung one and the degrees above it.
- On the walk by $e/2$ the stride is algebraic over the rationals only if $\ln2$ is algebraic. The theorem of Hermite and Lindemann excludes that, since $e$ to a nonzero algebraic power is transcendental and $e^{\ln2}=2$. So the rate letters of this walk never repeat, and that statement is **L–W essential**.
- A transcendental figure can have an algebraic stride. The walk by $2^{\sqrt2-1}$ in the control has one.

What remains is whether the stride of the walk by $e/2$ is algebraic over the field generated by $e$. Nothing proved excludes it. SlideRule places it under Schanuel’s conjecture, where the circle project places its own target for $e$ and $\pi$. [The brief on what Lindemann–Weierstrass leaves open](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/memos/LINDEMANN-BRIEF.md?plain=1#L28-L42)

**What the chase lacks to pose it.** Three things, each a decision for the owner.

- **A figure that is not rational.** The carry-clock account fixes any figure in the binade, and Lean’s walk takes any real one. Every recorded run uses a rational figure, for which Eve’s position is a ratio of integers and her comparison with two is a comparison of integers. Who supplies $e/2$, and in what representation?
- **An adder for positions.** The terms of $R(m,\theta)$ are summed. Logarithmic addition is already filed under later applications, with the question of who supplies $y/x$.
- **A product of a position with a reading.** The terms are $m^i\theta^j$. Nothing in the chase forms one.

With all three, a machine statement could be attempted: which histories a relation $R(m,\theta)=0$ would let a finite record merge, and which requests would separate them. Without them the arithmetic question is about a game that has not been specified. [The owner question on that walk](OPEN-QUESTIONS.md#questions-for-later-applications) · [The figure in the carry-clock account](CARRY-CLOCK.md#the-walk-and-what-each-party-holds)

**Circularity.** A proof that the relation is impossible would imply that $e$ and $\ln2$ are each transcendental. The brief allows those theorems as weaker lemmas and forbids presenting them as results of the argument. [The circularity risk](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/memos/LINDEMANN-BRIEF.md?plain=1#L46-L70)

## Where the pattern is already a theorem

Over a finite field the pattern holds at every degree. Allouche states the theorem of Christol, Kamae, Mendès France and Rauzy in this form: a series $\sum a_nx^{-n}$ over the field of $q$ elements is algebraic over the rational functions exactly when the sequences $n\mapsto a_{q^kn+r}$ are finite in number. A history there is the last $k$ digits of an index $n$ in base $q$, and a continuation is the sequence of coefficients at the indices that end in those digits. Algebraic means finitely many continuations. That paper was read in full for this note. [Allouche 1990, pages 105 and 106](http://www.numdam.org/item?id=JTNB_1990__2_1_103_0)

**A transcendence proof in the owner’s format.** Allouche proves the analogue of $\pi$ in Carlitz’s theory transcendental by exhibiting infinitely many continuations of one series. For each $k\ge2$ he takes the continuation $n\mapsto b(q^kn+q^k-k)$. It is 0 at every $n$ below $(q^k-1)/(q-1)-1$ and 1 at that $n$. Two different values of $k$ therefore give two histories and one request with different answers. This is the witness the owner asks of anything Alice must keep. [Allouche 1990, pages 106 to 109](http://www.numdam.org/item?id=JTNB_1990__2_1_103_0)

**Rung zero appears there too.** By Cobham’s theorem, as Allouche uses it, a sequence that finite automata generate in two bases $q$ and $r$, and that is not eventually periodic, forces $\log q/\log r$ to be rational. That is the relation of rung zero. [Allouche 1990, page 113](http://www.numdam.org/item?id=JTNB_1990__2_1_103_0)

**What does not carry over.** Three cautions.

- Allouche lists analogues of the Hermite–Lindemann and Gelfond–Schneider theorems for Carlitz’s exponential and logarithm, due to Wade. They are proved by the classical method and not by automata.
- His conclusion says the automaton method needs the expansion to be known explicitly or well enough, and that he could not apply it to every value of Carlitz’s zeta function.
- Over a finite field addition has no carries, and the carry is the subject of the chase. This remark is this note’s own.

Whether the automaton method reaches a relation between an exponential and a logarithm over a finite field is asked of a paper nobody here has read. [Berthé’s paper on the source list](SOURCE-NEEDED.md#berthé-automates-et-valeurs-de-transcendance-du-logarithme-de-carlitz)

## What each rung needs next

| Rung | Holds today | The next step | Who decides |
| --- | --- | --- | --- |
| Zero | Relation, machine, exclusion and deadline in Lean | A deadline that is a power of $q$, from a bound for two logarithms | A source request |
| One | Recorded refutation of twenty periods. The classical equivalence, cited | Euler’s direction in Lean: a finite machine for the letters forces a quadratic relation | The owner, with the reuse questions on the Gauss–Minkowski modules |
| Two | The exact restatement on the walk by $e/2$, and its first digits | A specified game with a non-rational figure, an adder and a product | The owner |

## Reproduce

Run from the repository root with Python 3.9 or later, without `-O`. The last nine lines printed are the block headed `Rungs`.

```sh
python3 -B experiments/unbroken-count/rows.py
```

The digits of the stride of the walk by $3/2$ come from comparisons of exact integer powers. The digits for the walk by $e/2$ come from the series $\sum1/(k2^k)$ for $\ln2$ and $\sum1/k!$ for $e$, each with its tail bounded, and the program asserts that both ends of each bound give the same digits and carries. [`ln2_bounds`](experiments/unbroken-count/game.py#L252) · [`e_bounds`](experiments/unbroken-count/game.py#L259)
