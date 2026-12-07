# Which checks recognize the logarithm?

For a fixed multiplier $1<m<2$, a call schedule whose starts meet every open interval in $[1,2)$ forces Alice’s whole reading to be $\log_2$. The verifier also recovers the piece Alice saved. [Paper, §10](../../paper/THERE-AND-BACK-AGAIN.md#10-why-only-the-logarithm-remains)

Dido saves $\rho=f(m)-f(1)$. Each call supplies the departure mark, the arrival mark and the halving bit. She compares arrival minus departure, plus one for a halving, with $\rho$. The game grants exact equality of issued pieces. Alice must use one rooted nondecreasing reading with values in $[0,1]$, and the bit must describe that move. Only the verifier uses the native positions, move indices, logarithm and density hypothesis. [Dido’s test and the walk](Game.v)

## Recovering the assigned mark

Write $\theta=\log_2 m$. Lift the scale to $F(t)=\lfloor t\rfloor+f(2^{\{t\}})$ and put $H(t)=\inf_{u>t} F(u)$. Within a turn, $F$ respects the order of the labels. Across turns, the allowed range of the marks preserves that order. A checked start arbitrarily close on the right of $t$ bounds both infima and gives $H(t+\theta)=H(t)+\rho$. Iterating this identity while $H(t)-t$ stays bounded forces $\rho=\theta$. The translated checked starts already supply a dense set where $H(t)=t+H(0)$. Monotonicity extends the line to every real $t$. [Right limits](RightLimits.v) · [Forcing](Forcing.v)

The decisive step for the right-limit argument is $H(u)\le F(t)\le H(t)$ for every $u<t$. Once $H$ is a line, those bounds fix the value Alice actually assigned, even at a possible jump or an unvisited label. The root fixes the additive constant to zero. Lean’s finite chains also cover marks issued only at arrivals. The Rocq proof above uses Alice’s commitment to a reading on the whole binade. [Owner’s argument](../../DENSE-CHECKS.md#why-dense-starts-force-the-reading) · [Lean’s arrival marks](../../formal/Arithmetic/DenseChecks.lean#L207)

## Check

From the repository root, with Rocq 9.3.0, Stdlib 9.2.0 and OCaml 5.5.2 on the shared toolchain, run

```sh
sh rocq/dense/check.sh
```

The command compiles in a fresh directory, prints the theorem signatures and assumptions, then replays `Dense.Audit` and its dependencies with `rocq check`. The last line is `Dense recognition kernel check passed.` [Version pins](../toolchain) · [Check script](check.sh) · [Audit](Audit.v)

| Claim | Rocq | Lean counterpart |
| --- | --- | --- |
| The logarithm passes each native move | [`log_passes`](Coordinates.v#L79) | [`log_stride`](../../formal/Arithmetic/CarryClock.lean#L116) |
| Dense starts determine the piece and the assigned reading | [`dense_forces_reading`](Forcing.v#L56) via [`recover_assigned`](RightLimits.v#L70) | [`dense_checks_force_reading`](../../formal/Arithmetic/DenseChecks.lean#L252) via finite chains |

The audit for `dense_forces_reading` lists `ClassicalDedekindReals.sig_not_dec`, `ClassicalDedekindReals.sig_forall_dec`, `FunctionalExtensionality.functional_extensionality_dep` and `Classical_Prop.classic`. These come from Stdlib. The real comparison in the game is a proposition.
