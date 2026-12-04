# What did Dido retain at `011`?

**When Dido retains Alice’s `0` at `011`, does it belong to the identified point $11/8$, or must it remain correct whatever Eve writes next?** The owner’s provisional answer is that it belongs to $11/8$. Dido keeps that assertion with its subject. Alice’s fresh reply counts at the next point. A promise for every continuation must be issued as such, and at `011` its answer is `?`. [Owner’s answer](OPEN-QUESTIONS.md#what-may-consume-the-digit-kept-at-011)

## One bit at a time

For this diagnostic, a word $w$ of length $n$ and binary address $j$ names $x_w=1+j/2^n$. Its completions fill $I_w=[x_w,x_w+2^{-n})$ under the proposed convention of terminating expansions at dyadic inputs. Appending $b$ changes the address to $2j+b$ and gives $x_{wb}=x_w+b\,2^{-(n+1)}$.

Grant Alice the exact pair $(j,n)$, one fixed program, growing finite integer arithmetic and no additional computational deadline. The pair distinguishes all finite histories. After each incoming bit Alice replies to the stated request. A **point answer** gives the digit at $x_w$. A **continuation answer** commits a digit for every $y\in I_w$. When neither digit is certified Alice may report `?` and issue no digit. Dido keeps an issued digit with its point or prefix, both identifiable from Alice’s pair. Eve supplies the next bit even after `?`.

Write $d(x)$ for the first fractional binary digit of $\log_2 x$ on $[1,2)$. Use the terminating output $0.1000\ldots{}_2$ at $1/2$. Then $d(x)=0$ exactly when $x^2<2$. Set $a=2^n+j$ and $T=2^{2n+1}$. At every depth the point reads `0` if $a^2<T$ and `1` otherwise. The cell certifies `1` if $a^2\ge T$ and `0` if $(a+1)^2\le T$, since its right endpoint is excluded.

| History | Named point $x_w$ | Remaining cell $I_w$ | Point digit | Digit for every completion |
| --- | --- | --- | --- | --- |
| `011` | $11/8$ | $[11/8,3/2)$ | `0` | `?` |
| `0111` | $23/16$ | $[23/16,3/2)$ | `1` | `1` |
| `0110` | $11/8$ | $[11/8,23/16)$ | `0` | `?` |
| `01100` | $11/8$ | $[11/8,45/32)$ | `0` | `0` |

The comparisons are $(11/8)^2=121/64<2$, $(23/16)^2=529/256>2$ and $(45/32)^2=2025/1024<2$. The point $91/64$ lies strictly inside `0110` and its square is $8281/4096>2$. On the right one input bit changes the point and certifies `1`. On the left **two zeros preserve $11/8$ and make `0` certifiable for every completion**. The requested precision stays at one digit however many arithmetic steps Alice takes between input moves.

The all-zero tail completes $w$ at $x_w$, so every uniform digit also answers the point question. A certificate persists on every subcell. At `011` the point digit alone gives no such certificate. Dido can exhibit the true record $(11/8,0)$ after either branch.

## The continuation at the boundary

Let Eve write the binary digits of $\sqrt2-1$. Irrationality puts $\sqrt2$ strictly inside every cell along this path. Each finite named point lies below it and reads `0`. Each cell still straddles the boundary, and the limit $\log_2\sqrt2=1/2$ reads `1`. Admitting $0.01111\ldots{}_2$ at equality adds a completed report there. Values strictly on opposite sides still require opposite first digits.

There is even a **uniform numerical answer** along this path. Every $y$ in the depth-$n$ cell lies within $2^{-n}$ of $\sqrt2$. The derivative of $\log_2 x$ on $[1,2)$ is at most $1/\ln 2<2$, so $|\log_2 y-1/2|<2^{1-n}$. Alice can meet any announced positive error tolerance there by answering $1/2$ once the bound suffices. Away from $\sqrt2$ the shrinking cells eventually certify the digit itself. Requiring eventual issuance on *every* play would add a condition that fails on this boundary input.

## What the existing release checks

By `same_mark_iff_padding`, two finite names give the same native mark exactly when the shorter pads to the longer with zeros. By `consistent_iff_padding`, a reading is a function of the point exactly when appending one zero preserves it. This explains why $d(11/8)$ must agree across all three spellings. Their cells differ. For Alice’s installed lifted estimate, `lifted_iff` characterizes point consistency by zero charge on every reachable incoming `0`. [Finite names and reading criteria](formal/Arithmetic/CoordinateReading.lean#L41)

On the original `01` run the gate offers two pulses after `0`. Dido ties Alice’s reading before Eve’s next bit. On the armed `1` the receiver gets the difference and horizon $(3/8,2)$. Soundness compares the segment’s promised pulses with its native reference for every eligible pre-bit prefix. The `011` diagnostic fixes one prefix and varies its future. By `same_releases`, zeroing charges on incoming zeros before play preserves every `Release.run` output for the same machine and gate. The earlier `01` endpoint experiment gives ties $(0,3/8)$ and $(1/2,7/8)$ in two installations with the same delivery. Release observations alone leave the intermediate readings undetermined. [Runner](formal/Arithmetic/Release.lean#L27) · [Soundness](formal/Arithmetic/Release.lean#L157) · [Release preservation](formal/Arithmetic/CoordinateReading.lean#L10) · [Ties on `01`](audits/rooted-clock-d942242/Endpoints.lean#L18) · [Chronology](CHASE-HANDOFF.md#follow-one-release-on-input-01)

## What later use would bind the digit?

In one proposed test Dido receives just $(11/8,0)$ and one more input bit `1`, with instructions to **advance the point**. From `011` she should reach $23/16$ and report `1`. From `01100` she should reach $89/64$ at `011001` and report `0`, since $89/64<45/32<\sqrt2$. The same record and next bit require different replies. Alice already keeps the depth $n$ needed to add $2^{-(n+1)}$ on that move.

Scoring the digit from `011` on Eve’s later choice would change its subject. The owner settled this point for the present investigation. A different commitment is possible when Dido has actually tied a mark. On `01100` followed by `1` a fresh five-bit point answer can be correct even when the displacement from the old mark misses its own five-bit target. The follow-up traces who has the scale and gives a numerical update that passes both checks. [Extending a retained reading](EXTENDING-THE-READING.md)

## Sources and checks

The play and boundary example are paper arguments from the external discussion. The numerical error bound is a paper consequence here. The finite Python 3 check gives the signed square differences $(-7,16),(17,64),(-28,17),(-112,-23)$ in table order.

```python
for word in ("011", "0111", "0110", "01100"):
    scale = 2 ** len(word)
    a = scale + int(word, 2)
    target = 2 * scale**2
    print(word, a**2 - target, (a + 1)**2 - target)
```

**Revisions read.** `main` was `ee703a7e57e7767ccd567e2ee9df40e9552ac655`. The maintained `CoordinateReading.lean` and `Release.lean` and the earlier endpoint experiment typechecked there with `lake env lean` against existing compiled imports. At `discussion/chase-continuation` `1350c65eca3c285073e73554c9650d9953cba0c4` the public multiplier already determines the third arrival when Eve asks to continue. At `011` Eve’s next bit is still hers to choose. Both remote tips matched the earlier discussion. [Two-tick question at the revision read](https://github.com/Protonk/landfall/blob/1350c65eca3c285073e73554c9650d9953cba0c4/OPEN-QUESTIONS.md#may-alice-refine-after-a-two-tick-pass)

### Borel and further reading

Two passages were checked on page images. Borel’s 1921 code prescribes an action in each of finitely many possible circumstances. His 1912 definition of a calculable number asks, given an integer $n>0$, for a rational within $1/n$ of it. Footnote 1 calls for operations executable in finite time by an unambiguous method. The growing register belongs to this diagnostic. Broader interpretations of the 1905 and 1909 probability papers remain provisional. [1921 note, p. 1304, facsimile on Mazliak’s slide 3](https://edmsa.sciencesconf.org/data/pages/presentationMazliak.pdf#page=3) · [Borel, *Le calcul des intégrales définies*, §II, p. 162](https://www.numdam.org/item/JMPA_1912_6_8__159_0.pdf#page=5)

**Secondary readings**

- Tinne Hoff Kjeldsen follows Borel from the finite list of methods to the win probability for the pair the players choose. [Kjeldsen (2001), §6.1, p. 62](https://web.math.ucsb.edu/~crandall/math201b/vnminimax.pdf#page=24)
- Chris and Thomas Ferguson reconstruct Borel’s *la relance*. Player II knows her own hand and gets a choice to call or fold only after Player I bets. Figure 1 shows exactly where that opportunity occurs. [*On the Borel and von Neumann Poker Models*, §§1–2, fig. 1](https://www.math.ucla.edu/~tom/papers/poker1.pdf#page=4)
- Looking back on the 1909 paper, Paul Lévy distinguishes limits of probabilities of finite-stage events from the probability of an event depending on the whole sequence. [Lévy (1936), ch. I, §1, p. 153](https://www.numdam.org/article/AIHP_1936__6_2_153_0.pdf#page=2)
