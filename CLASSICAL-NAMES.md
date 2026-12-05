# Classical names for the objects of the chase

The carry stream, the carry cells, the rate letters and the deadline for a wrong figure are classical objects under other names. This note pairs each with its name, states the classical theorem, and says what that theorem gives the chase and what the chase asks that the theorem does not. **No Lean statement and no recorded number depends on a statement cited here.** Each attribution was checked on 4 December 2026 against the page or paper named in its entry. A page of a reference work stands in for the original paper, and the last section says which originals nobody in this thread has read. [Sources for this note](#sources-for-this-note) · [Sources needed](SOURCE-NEEDED.md)

| Here | Classical name | What the classical statement gives |
| --- | --- | --- |
| [Eve’s step](#eves-step-is-a-floating-point-multiplication) | Multiplication of a binary floating-point significand | The count of halvings is the exponent of $m^n$ |
| [The carry stream](#the-carry-stream-is-a-sturmian-word) | A Sturmian word | Exactly $L+1$ stretches of every length $L$ |
| [The marks of ticks 0 to $L$](#the-marks-leave-arcs-of-two-or-three-lengths) | The three-gap theorem | Arcs of two or three lengths, the largest the sum of the other two |
| [Carry cells](#carry-cells-are-farey-intervals) | Intervals of a Farey sequence | How many cells there are and at which tick each is cut |
| [Rate letters, digits and the question-mark reading](#rate-letters-digits-and-the-question-mark-reading) | Stern–Brocot path, continued-fraction digits, Minkowski’s function | Periodic letters exactly for a quadratic stride |
| [Equal strides force the logarithm](#equal-strides-force-the-logarithm) | Rotation number and conjugacy to a rotation | A rate that does not depend on where a count starts |
| [Two histories, one record, one request](#two-histories-one-record-one-request) | A distinguishing extension, in the Myhill–Nerode theorem | Memory counted by histories that some continuation separates |
| [The deadline for a wrong figure](#the-deadline-for-a-wrong-figure) | An irrationality measure, and Baker’s linear forms in logarithms | A deadline that is a power of the denominator |
| [The stride of a rational figure](#the-stride-of-a-rational-figure) | The Gelfond–Schneider theorem | A transcendental stride |
| [Algebraic exactly when a finite machine suffices](#algebraic-exactly-when-a-finite-machine-suffices) | Christol’s theorem and Cobham’s | The pattern of the arithmetic question, proved over a finite field |

## Eve’s step is a floating-point multiplication

**Here.** Eve multiplies a coordinate on $[1,2)$ by a figure $m$ and halves it on leaving. Lean proves that her position times two to the number of her halvings is $m^n$, and that the number of halvings through tick $n$ is $\lfloor n\log_2m\rfloor$. [`orbit_pow`](formal/Arithmetic/CarryClock.lean#L57) · [`turns_floor`](formal/Arithmetic/CarryClock.lean#L79)

**Classical name.** Her position is the significand of $m^n$ in binary floating point, her count of halvings is its exponent, and a carry is one renormalization. *Landfall* began from that coordinate. [The result the plan assesses](LANDFALL-LEAN-PLAN.md#the-result-we-are-trying-to-assess)

**What the chase asks beyond it.** A floating-point number keeps its exponent beside its significand, and nothing in it records how many multiplications produced it. The shared decision is whether the receiver of a handoff holds the exponent, the number of multiplications, both or neither. [The decision the three questions share](OPEN-QUESTIONS.md#the-decision-the-three-questions-share)

## The carry stream is a Sturmian word

**Here.** The carry at tick $n$ is $\lfloor n\theta\rfloor-\lfloor(n-1)\theta\rfloor$ with $\theta=\log_2m$, which is irrational for a rational figure strictly between one and two. Lean proves that the carries never become periodic, and that a finite machine advancing once per tick reaches one state after two tick counts whose later carries differ. The recorded rows find $L+1$ stretches of $L$ carries at $L=5,12,41,89$, and five or six multiplications from a halving to the third halving after it. [`rational_factor`](formal/Arithmetic/CarryClock.lean#L263) · [`periodic_carries`](formal/Arithmetic/CarryClock.lean#L532) · [`finite_machine_merges`](formal/Arithmetic/CarryClock.lean#L573) · [Rows at a tick](UNBROKEN-COUNT.md#at-a-tick-of-a-walk-whose-figure-is-public)

**Classical statement.** A stream of this form codes a rotation of the circle by an irrational angle. Morse and Hedlund named such streams Sturmian in 1940. The reference pages state two facts. A stream with at most $n$ different stretches of some length $n$ is eventually periodic. A Sturmian stream has exactly $n+1$ stretches of every length $n$, and the streams with that count are the balanced streams that are not eventually periodic. Balanced is the usual name for the property that two stretches of one length differ by at most one in their number of ones. [Complexity function, as edited 20 August 2026](https://en.wikipedia.org/wiki/Complexity_function) · [Sturmian word, as edited 30 August 2026](https://en.wikipedia.org/wiki/Sturmian_word)

**What it gives.** The count $L+1$ at every length, where the rows have four lengths. It also gives the bound of one on the difference between the halvings in two windows of one length. That bound is the five or six of the clock question, and it is why a count that restarts tests no product longer than its own run. [A count that restarts](UNBROKEN-COUNT.md#a-count-that-restarts-leaves-an-interval-of-figures-for-ever)

**What the chase asks beyond it.** The classical count is what a receiver who holds nothing must be told. The rows count the stretches left to a receiver who holds a stopwatch, a count of halvings or a tick: 53, 2 and 1 of the 90 stretches of 89 carries. Those numbers are not properties of the stream. They depend on who holds a count.

## The marks leave arcs of two or three lengths

**Here.** Eve’s mark at tick $n$ is $n\theta$ modulo one. In seven recorded sets of marks, five on the walk by $3/2$ and two on BIDDER’s stride, the arcs between neighbouring marks take two or three lengths, and the largest of three is the other two together. On the walk the program compares ratios of exact positions, so no logarithm is computed. [`stretches_and_digits`](experiments/unbroken-count/rows.py#L271)

**Classical statement.** The three-gap theorem: the points $\theta,2\theta,\ldots,n\theta$ cut the circle into arcs of at most three different lengths, and when there are three the largest is the sum of the other two. The reference page credits the conjecture to Steinhaus and cites proofs by Sós, by Surányi and by Świerczkowski, published in 1958 and 1959. [Three-gap theorem, as edited 10 April 2026](https://en.wikipedia.org/wiki/Three-gap_theorem)

**What it gives.** The arcs are the stretches of $L$ carries in mirror image, so the theorem describes every stretch at once. The shortest arc among the marks of ticks 0 to $L$ is the least distance from Eve’s start to one of her marks at ticks 1 to $L$, because two neighbouring marks differ by the mark of the difference of their ticks. A shorter arc therefore appears only when Eve comes nearer her start than at any earlier tick. That last step is a derivation here.

**What the chase asks beyond it.** What a stretch costs in two currencies. Naming one of $L+1$ stretches takes $\lceil\log_2(L+1)\rceil$ bits. Confirming a stretch from a mark cut to binary digits takes as many digits as the narrowest arc demands, which is 144 against 16 at tick 49,005 of BIDDER’s stride. [The stretch is cheap to name and the mark is not](UNBROKEN-COUNT.md#the-stretch-is-cheap-to-name-and-the-mark-is-not)

## Carry cells are Farey intervals

**Here.** The strides that fit a carry tape through tick $n$ form one cell with ends $a/b<c/d$ and $bc-ad=1$. The next carry that cuts the cell arrives at tick $b+d$ and cuts it at the mediant. Lean proves both. The recorded rows count $\sum_{k\le n}\varphi(k)$ tapes at each tick $n\le16$ and find every cell with $b+d\le17$ held from tick $\max(b,d)$ to tick $b+d-1$. [`SternBrocot.unimodular`](formal/Arithmetic/SternBrocot.lean#L61) · [`threshold_direction`](formal/Arithmetic/CarryCells.lean#L91) · [Why the next split is at a known tick](CARRY-CELLS.md#why-the-next-split-is-at-a-known-tick) · [Rows with the figure unknown](UNBROKEN-COUNT.md#with-the-figure-unknown)

**Classical statement.** The Farey sequence of order $n$ lists in order the reduced fractions with denominator at most $n$. Neighbours $a/b<c/d$ in it satisfy $bc-ad=1$. Two fractions with $bc-ad=1$ are neighbours in the sequence of order $\max(b,d)$, and the first fraction to come between them is their mediant, in the sequence of order $b+d$. Between 0 and 1 the sequence of order $n$ has $1+\sum_{m\le n}\varphi(m)$ terms. The reference page names the sequence for John Farey’s letter of 1816, with a proof by Cauchy and an earlier publication by Haros in 1802. [Farey sequence, revision 1378255839](https://en.wikipedia.org/w/index.php?title=Farey_sequence&oldid=1378255839)

**What it gives.** Both recorded facts at every tick. The cells at tick $n$ are the intervals of the sequence of order $n$, one fewer than its terms. A cell is an interval of exactly the orders from $\max(b,d)$ to $b+d-1$, which are the ticks at which it is held.

**What the chase asks beyond it.** The order of the sequence is the tick, and the classical statements take the order as given. A handoff has to say who holds it. A receiver handed a cell without its tick is left with $\min(b,d)$ continuations, and Lean proves that the best report omits the tick. [`report_omits_tick`](formal/Arithmetic/CellMidpoint.lean#L976) · [Is the tick public to the next receiver?](OPEN-QUESTIONS.md#is-the-tick-public-to-the-next-receiver)

## Rate letters, digits and the question-mark reading

**Here.** The receiver of the carries keeps the left or the right part of her cell at each mediant cut. Those choices are her rate letters. The lengths of their runs are the completed digits, and the binary number with those letters is the question-mark reading of the stride. Lean proves that the reading is strictly increasing on $[0,1]$ and that an irrational stride has a reading that is not dyadic. [Issuing digits](CARRY-CELLS.md#issuing-and-resuming-continued-fraction-digits) · [`questionMark_strict`](formal/Arithmetic/CarryCells.lean#L371) · [`qmf_not_dyadic`](formal/Arithmetic/CarryCells.lean#L551) · [Which marks get equal arcs](GAUSS-MINKOWSKI.md#which-marks-get-equal-arcs)

**Classical statement.** The letters are the stride’s path in the Stern–Brocot tree, the digits are its continued-fraction digits, and the reading is Minkowski’s question-mark function of 1904. The reference page states that the function takes rationals to dyadic rationals and quadratic irrationals to rationals that are not dyadic. A second page credits Euler with the theorem that an eventually periodic continued fraction is a quadratic irrational and Lagrange with the converse, citing Davenport’s *The Higher Arithmetic*, page 104. [Minkowski’s question-mark function, as edited 12 October 2026](https://en.wikipedia.org/wiki/Minkowski%27s_question-mark_function) · [Periodic continued fraction, revision 1368460934](https://en.wikipedia.org/w/index.php?title=Periodic_continued_fraction&oldid=1368460934)

**What it gives.** For an irrational stride the rate letters are eventually periodic exactly when the stride is a quadratic irrational, and exactly then its question-mark reading is rational. The equivalence follows from the two cited theorems and the definition of the reading, since a binary expansion repeats exactly when its number is rational. It is the first rung above the Lean theorem on a multiplicative relation. [Rung one](RELATION-RUNGS.md#rung-one-the-rate-letters-repeat)

**What the chase asks beyond it.** Each letter arrives at a tick, the sum of two denominators. A property of the digits of a number becomes a statement about what a receiver has been shown by a given tick and what a finite machine can still hold about it.

## Equal strides force the logarithm

**Here.** Take a reading on $[1,2)$ that is 0 at Eve’s start, stays in $[0,1]$, and advances by one fixed stride at every tick when each halving counts as a turn. Lean proves that the stride is $\log_2m$ and that the reading is $\log_2$ at every position Eve visits. A monotone reading is then $\log_2$ on the whole binade when the logarithm of the figure is irrational. A standalone Lean check proves that comparisons over arbitrarily long spans force the rate wherever each span starts. [`rate_unique`](formal/Arithmetic/CarryClock.lean#L174) · [`equal_strides`](formal/Arithmetic/CarryClock.lean#L230) · [`clock_identified`](formal/Arithmetic/CarryClock.lean#L351) · [`long_windows_force_rate`](experiments/retained-reading/ChaseWitnesses.lean#L171)

**Classical statement.** With the two ends of the binade joined, Eve’s step is a map of the circle to itself. The rotation number of such a map is the limit of its lifted advance per step. The reference page states that Poincaré defined it in 1885 and proved that the limit exists and does not depend on the starting point. It also states that a map with an irrational rotation number and dense orbits is conjugate to the rotation by that number. For Eve’s step the logarithm is that conjugacy and the rotation number is $\log_2m$. [Rotation number, revision 1384654986](https://en.wikipedia.org/w/index.php?title=Rotation_number&oldid=1384654986)

**What it gives.** The rate belongs to Eve’s map and to no starting point. That is why a count restarted at any tick tests the same stride, and why a restarted count and a count from the root reach the same bracket of figures after equally many ticks. The note on mediant readings already lists the equidistribution of an irrational rotation among the theorems it assumes. [External theorems that note assumes](GAUSS-MINKOWSKI.md#external-theorems-this-note-assumes)

**What the chase asks beyond it.** The classical statement is about the whole orbit. The chase asks which finite observations identify the conjugacy: which ticks are compared, from which mark, and by whom. A count that restarts leaves a bracket of rates for ever. One count from the root gives each wrong rational figure a last passing tick. [Is the curve forced?](UNBROKEN-COUNT.md#is-the-curve-forced)

## Two histories, one record, one request

**Here.** The owner asks that anything Alice must keep be shown by two histories with the same record and one legal continuation that needs different answers. The routine `owed` returns such pairs. Lean’s record widths are proved the same way: for two different heads some late index has different answers, so a record that serves every index cannot merge them. [What the owner asks of a witness](OPEN-QUESTIONS.md#what-can-alice-forget-about-a-computation-and-still-answer-for-it-later) · [`owed`](experiments/unbroken-count/game.py#L49) · [`exists_gap_query`](formal/Arithmetic/PrefixParity.lean#L199) · [`fixed_handoff_iff`](formal/Arithmetic/PrefixParity.lean#L205)

**Classical statement.** For a set $L$ of strings, a distinguishing extension of two strings $x$ and $y$ is a string $z$ with exactly one of $xz$ and $yz$ in $L$. The Myhill–Nerode theorem states that a finite automaton recognizes $L$ exactly when the relation of having no distinguishing extension has finitely many classes, and that their number is the number of states of the smallest deterministic automaton for $L$. The reference page dates the theorem to 1957 and cites Nerode’s paper of 1958. [Myhill–Nerode theorem, revision 1387240081](https://en.wikipedia.org/w/index.php?title=Myhill%E2%80%93Nerode_theorem&oldid=1387240081)

**What it gives.** A lower bound on memory from a count of histories that continuations separate, with no assumption about how the memory is organized. `periodic_carries` puts every two ticks of Eve’s walk in different classes, and `finite_machine_merges` draws the conclusion for a finite machine. The circuit account calls the table of histories against requests a one-way communication matrix. [One pass and a late query](CIRCUIT-INTERFACE.md#two-access-rules)

**What the chase asks beyond it.** What the receiver already holds. A stamp, a stopwatch or a witnessed carry divides the histories before any are counted, and Alice’s record has to separate only the histories inside one part. Which of those the receiver holds is the decision about the count. [How a row is computed](UNBROKEN-COUNT.md#how-a-row-is-computed)

## The deadline for a wrong figure

**Here.** On the walk by $a/b$ the integers $a^q$ and $2^pb^q$ are different, so they differ by at least one. From that alone Lean derives $\lvert p-q\log_2(a/b)\rvert\ge1/(a^q+1)$ and fails the figure $p/q$ at every tick after $q(a^q+1)$. [`power_ne`](formal/Arithmetic/ExposureDeadline.lean#L28) · [`log_gap`](formal/Arithmetic/ExposureDeadline.lean#L85) · [`figure_deadline`](formal/Arithmetic/ExposureDeadline.lean#L132)

**Classical name.** A lower bound for $\lvert q\theta-p\rvert$ in terms of $q$ is an irrationality measure of $\theta$. Zudilin’s essay defines the irrationality exponent $\mu(\gamma)$ as the least exponent $c$ for which $\lvert\gamma-a/b\rvert\le\lvert b\rvert^{-c}$ has only finitely many solutions. The bound in Lean is of the oldest kind, a nonzero integer being at least one. Allouche’s introduction describes the classical transcendence proof in the same terms: an equation $I+Q=0$ in which $I$ is an integer and $Q$ is very small. Both papers were read for this note. [Zudilin, arXiv:math/0404523, page 1](https://arxiv.org/abs/math/0404523) · [Allouche 1990, page 103](http://www.numdam.org/item?id=JTNB_1990__2_1_103_0)

**Classical statement.** Baker’s theorem of 1966 bounds a nonzero linear form in logarithms of algebraic numbers from below by a power of the height $H$ of its coefficients, $\lvert\beta_0+\beta_1\lambda_1+\cdots+\beta_n\lambda_n\rvert>H^{-C}$, with $C$ computable from the logarithms and the degree. For integer coefficients the reference page prints the form of Baker and Wüstholz, $\log\lvert\Lambda\rvert>-C\,h(\alpha_1)\cdots h(\alpha_n)\log\max\lvert\beta_i\rvert$ with $C=18\,(n+1)!\,n^{n+1}(32d)^{n+2}\log(2nd)$. This statement is taken from the reference page and has not been checked against the papers. [Baker’s theorem, read 4 December 2026](https://en.wikipedia.org/wiki/Baker%27s_theorem)

**What it gives.** For the walk the form is $q\log(a/b)-p\log2$, with $n=2$ and $d=1$. A bound of that shape replaces $a^q$ in the deadline by a power of $q$. With the constant as printed, about $1.26\times10^9$ before the heights, that power is the smaller of the two only when $q$ is of the order of $10^{10}$ or more. The conventions for the heights were not checked, so this is an order of magnitude from a stand-in. For the figures a receiver meets early the elementary deadline is the better one.

**What is not claimed.** Zudilin’s essay gives $\mu(\log2)\le3.8913\ldots$ after Rukhadze and, after Rhin, $\mu(\gamma)<8.616$ for every nonzero $\gamma$ in $\mathbb Q\log2+\mathbb Q\log3$. Those exponents bound rational approximations to the numbers named. The walk by $3/2$ needs a bound for $q\log3-(p+q)\log2$, in which no term is rational, and the theorem as the essay states it does not give one. The first exponent does apply to the walk by $e/2$, whose stride is $(1-\ln2)/\ln2$. An explicit bound for a form in two logarithms is on the source list. [Zudilin, Theorems 1 and 3](https://arxiv.org/abs/math/0404523) · [Sources needed](SOURCE-NEEDED.md#an-explicit-lower-bound-for-a-form-in-two-logarithms) · [A deadline on the walk by $e/2$](RELATION-RUNGS.md#rung-two-the-stride-is-algebraic-over-its-figure)

**What the chase asks beyond it.** A deadline here is a tick in play. The elementary bound uses only that a power of $a$ is never a power of two times a power of $b$, so Alice and Eve have it before any theorem about $e$ or $\pi$ is assumed. [A deadline from the walk’s own integers](CARRY-CLOCK.md#a-succession-of-lucky-wrong-figures)

## The stride of a rational figure

**Here.** Lean proves from unique factorization that $\log_2$ of a rational number strictly between one and two is irrational. [`rational_factor`](formal/Arithmetic/CarryClock.lean#L263)

**Classical statement.** The Gelfond–Schneider theorem of 1934: if $a$ and $b$ are algebraic, $a$ is neither 0 nor 1, and $b$ is irrational, then every value of $a^b$ is transcendental. The reference page gives the equivalent form that the ratio of the logarithms of two algebraic numbers is rational or transcendental. [Gelfond–Schneider theorem, read 4 December 2026](https://en.wikipedia.org/wiki/Gelfond%E2%80%93Schneider_theorem)

**What it gives.** The stride $\log_2m$ of a rational figure is transcendental. It is then no quadratic irrational, so the rate letters of such a walk never become periodic, and the stride satisfies no polynomial equation with rational coefficients.

**What the chase asks beyond it.** Nothing yet. The library holds the irrationality. The transcendence is used on the rungs, where its use is flagged. [What excludes each relation](RELATION-RUNGS.md#one-question-on-every-rung)

## Algebraic exactly when a finite machine suffices

**Here.** The eventual arithmetic question is whether an algebraic relation $P(e,\ln2)=0$ would require a machine to identify two histories whose continuations must differ. [Questions for later applications](OPEN-QUESTIONS.md#questions-for-later-applications)

**Classical statement over a finite field.** There the corresponding statement is a theorem. Allouche states it from Christol, Kamae, Mendès France and Rauzy: a series $\sum a_nx^{-n}$ with coefficients in the field of $q$ elements is algebraic over the rational functions exactly when the set of sequences $n\mapsto a_{q^kn+r}$, for $k\ge0$ and $0\le r<q^k$, is finite. Each such sequence is what remains to be read after the last $k$ digits of $n$ in base $q$ are fixed, so the condition says that the series has finitely many continuations. Allouche proves that the analogue of $\pi$ in Carlitz’s theory is transcendental by exhibiting infinitely many. He also uses Cobham’s theorem: a sequence that finite automata generate in two bases $q$ and $r$, and that is not eventually periodic, forces $\log q/\log r$ to be rational. That paper was read in full for this note. [Allouche 1990, pages 105 to 109 and 113](http://www.numdam.org/item?id=JTNB_1990__2_1_103_0)

**Classical statements over the rationals.** The known theorems run from the machine to transcendence. Adamczewski and Bugeaud prove that an irrational number whose expansion in an integer base is generated by a finite automaton is transcendental. The reference page on automatic sequences states that a real number whose continued fraction is generated by a finite automaton is a quadratic irrational or transcendental, and cites a paper of the same authors for it. An algebraic irrational therefore has no finite machine for its digits in either expansion, beyond the periodic digits of a quadratic one. [Adamczewski and Bugeaud, arXiv:math/0511674, abstract](https://arxiv.org/abs/math/0511674) · [Automatic sequence, read 4 December 2026](https://en.wikipedia.org/wiki/Automatic_sequence)

**What the chase asks beyond it.** Whether commitments and a count can stand where the finite field stands. Over a finite field an algebraic relation yields a finite machine. Over the rationals no such implication is known for $e$ and $\ln2$. [Where the pattern is already a theorem](RELATION-RUNGS.md#where-the-pattern-is-already-a-theorem)

## Sources for this note

Each line says how the source was read on 4 December 2026 and what stands on it.

| Source | How it was read | What stands on it here |
| --- | --- | --- |
| J.-P. Allouche, “Sur la transcendance de la série formelle $\Pi$”, *Séminaire de Théorie des Nombres de Bordeaux* 2 (1990), 103–117 | The paper, in full, from the scan at Numdam | The theorem of Christol, Kamae, Mendès France and Rauzy as used, the proof for $\Pi$, Cobham’s theorem as used, the description $I+Q=0$ |
| W. Zudilin, “An essay on irrationality measures of $\pi$ and other logarithms”, arXiv:math/0404523v2 | The paper, pages 1 to 4 and 9 to 14 | The definition of the irrationality exponent, Theorems 1 and 3 |
| B. Adamczewski and Y. Bugeaud, “On the complexity of algebraic numbers I”, *Annals of Mathematics* 165 (2007), 547–565 | The abstract at arXiv:math/0511674 | Automatic irrational numbers are transcendental |
| Reference pages for the three-gap theorem, the complexity function, Sturmian words, the Farey sequence, Minkowski’s function, periodic continued fractions, the rotation number, the Myhill–Nerode theorem, Baker’s theorem, the Gelfond–Schneider theorem and automatic sequences | The page, as linked in each entry | Every statement the entries attribute to a reference page |
| Morse and Hedlund 1938 and 1940, Sós 1958, Surányi 1958, Świerczkowski 1959, Minkowski 1904, Poincaré 1885, Nerode 1958, Gelfond 1934, Schneider 1934, Baker 1966, Baker and Wüstholz, Christol, Kamae, Mendès France and Rauzy 1980, Cobham 1969, Davenport | Not read. Cited as the reference pages or the papers above cite them | Nothing beyond the attribution |

The upstream memos of SlideRule and the circle project on $P(e,\ln2)$ and on Lindemann’s theorem are cited at their pinned revisions in the note on the rungs. The originals a later result would lean on are requested from the owner. They are Morse and Hedlund, a bound for two logarithms, and Berthé’s paper on the Carlitz logarithm. [Sources needed](SOURCE-NEEDED.md) · [Source requests](OPEN-QUESTIONS.md#source-requests)
