# Which checks recognize the logarithm?

For $1<m<2$ with irrational $\theta=\log_2 m$, the logarithm is the unique admissible reading that passes every call **if and only if the called starts meet every open interval in $[1,2)$**. This holds for each fixed set of move indices. [Paper, §10](../../papers/there-and-back-again/THERE-AND-BACK-AGAIN.md#10-why-only-the-logarithm-remains) · [Rocq criterion](Criterion.v#L33)

Dido saves $\rho=f(m)-f(1)$. Each call supplies the departure mark, the arrival mark and the halving bit. She compares arrival minus departure, plus one for a halving, with $\rho$. The game grants exact equality of issued pieces. Alice must use one rooted nondecreasing reading with values in $[0,1]$, and the bit must describe that move. Only the verifier uses the native positions, move indices, logarithm and density hypothesis. [Dido’s test and the walk](Game.v)

## Recovering the assigned mark

Lift the scale to $F(t)=\lfloor t\rfloor+f(2^{\{t\}})$ and put $H(t)=\inf_{u>t} F(u)$. Within a turn, $F$ respects the order of the labels. Across turns, the range $[0,1]$ preserves that order. Checked starts arbitrarily close on the right of $t$ bound both infima and give $H(t+\theta)=H(t)+\rho$. Iterating while $H(t)-t$ stays bounded forces $\rho=\theta$. Whole-turn translates of the checked starts already supply a dense set where $H(t)=t+H(0)$. Monotonicity extends the line to every real $t$. The forcing theorem takes the common payment as an arbitrary real. Irrationality enters in the converse. [Right limits](RightLimits.v) · [Forcing](Forcing.v)

The decisive step for the right-limit argument is $H(u)\le F(t)\le H(t)$ for every $u<t$. Once $H$ is a line, those bounds fix the value Alice actually assigned, even at a possible jump or an unvisited label. The root fixes the additive constant to zero. Lean’s finite chains also cover marks issued only at arrivals. The Rocq proof above uses Alice’s commitment to a reading on the whole binade. [Owner’s argument](../../DENSE-CHECKS.md#why-dense-starts-force-the-reading) · [Lean’s arrival marks](../../formal/Arithmetic/Recognition/OrderedHops.lean#L192)

## A gap and the change in error

Given a missed interval, take its logarithmic endpoints $a<b$. Place $N+1$ rotation phases into $N$ equal cells. Two in one cell give $k\theta=z+w$, with $k>0$ and $|w|<(b-a)/4$ for sufficiently large $N$. Irrationality excludes $w=0$. Put a periodic triangular tent $h$ at the midpoint, with radius $|w|/2$. The verifier builds the reading in phase coordinates with error $e(s)=E(s)-E(0)$, where $E(s)=\sum_{j=1}^k h(s-j\theta)/(2k)$. Over an advance of length $d>0$ the error can fall by at most $d/2$, so the reading increases strictly. [Short return](ShortReturn.v) · [Tent bounds](Tents.v)

The error change is $e(s+\theta)-e(s)=(h(s)-h(s-k\theta))/(2k)$. Both surviving tents lie in the gap. The change is positive at the midpoint and zero at every outside start. In particular the move from the root pays $\theta$, preserving the first piece. Supplying interval endpoints gives this rival directly. Starting with only a negation of density, `not_dense_has_gap` uses classical quantifier negation to obtain the endpoints, and the recognition implication uses double-negation elimination. [Rival](Rival.v) · [Equivalence](Criterion.v)

On the $3/2$ walk, take the two-tent reading of `shared_endpoint_error`. It passes every move starting outside the phase interval $(1/2,7/8)$. The first such move with a nonzero departure error starts at tick 2. Both $9/8$ and its arrival $27/16$ read high by exactly $1/128$, so their advance pays the saved piece. The root and tick 1 already agree with the logarithm. [Checked example](SharedError.v)

## Check

From the repository root, with Rocq 9.3.0, Stdlib 9.2.0 and OCaml 5.5.2 on the shared toolchain, run

```sh
sh rocq/dense/check.sh
```

The command compiles in a fresh directory, prints the theorem signatures and assumptions, then replays `Dense.Audit` and its dependencies with `rocq check`. The last line is `Dense recognition kernel check passed.` [Version pins](../toolchain) · [Check script](check.sh) · [Audit](Audit.v)

| Claim | Rocq | Lean counterpart |
| --- | --- | --- |
| The logarithm passes each native move | [`log_passes`](Coordinates.v#L79) | [`log_stride`](../../formal/Arithmetic/CarryClock.lean#L116) |
| Dense starts determine the piece and the assigned reading | [`dense_forces_reading`](Forcing.v#L56) via [`recover_assigned`](RightLimits.v#L70) | [`dense_checks_force_reading`](../../formal/Arithmetic/Recognition/OrderedHops.lean#L237) via finite chains |
| A short return fits the two surviving tents in the gap | [`short_return`](ShortReturn.v#L23), [`bent_change`](Tents.v#L96) and [`advance_outside`](Rival.v#L12) | [`dense_orbit`](../../formal/Arithmetic/CarryClock.lean#L305) and [`tentedLog_stride`](../../formal/Arithmetic/Recognition/DenseStarts.lean#L201) |
| A missed interval supplies a strictly increasing rival with the same first piece | [`gap_admits_rival`](Rival.v#L95) and [`missed_starts_admit_rival`](Criterion.v#L5) | [`gap_admits_rival`](../../formal/Arithmetic/Recognition/DenseStarts.lean#L234) |
| Recognition on an irrational walk | [`recognizes_iff_dense`](Criterion.v#L33) | [`recognizes_iff_dense`](../../formal/Arithmetic/Recognition/DenseStarts.lean#L339) |

The kernel checks the two directions, the equivalence and the worked move. For each, `Print Assumptions` lists `ClassicalDedekindReals.sig_not_dec`, `ClassicalDedekindReals.sig_forall_dec`, `FunctionalExtensionality.functional_extensionality_dep` and `Classical_Prop.classic`. All four assumptions come from Stdlib. The check compiles and replays proofs, including the worked move. Exact equality of real pieces stays in `Prop` throughout. [Signatures and assumption audit](Audit.v)
