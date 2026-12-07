# What may the root circuit forget?

After two base-four digits, the checker accepts when $q^2\le A<(q+1)^2$. Dido gets $q$ and acceptance before Eve supplies $d$. The prefixes $11_4$ and $12_4$ (5 and 6) both emit $10_2$ and both round to “2, inexact.” Appending 1 gives 21 and 25. The next bit must distinguish the roots 4 and 5.

| Accepted $A$ | $r=A-q^2$ | $r>q$ | $r=q$ | $d=0$ | $d=1$ | $d=2$ | $d=3$ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 5 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| 6 | 2 | 0 | 1 | 0 | 1 | 1 | 1 |
| 7 | 3 | 1 | 0 | 1 | 1 | 1 | 1 |

**What was on a wire?** The checker subtracts four-bit $q^2$ from four-bit $A$. It checks for no borrow and a difference at most $2q$, including when the upper square is 16. All four difference bits feed acceptance. None of the checker wires equals either requested flag on all 16 accepted inputs. Comparing the low three residual bits with zero-extended $q$ produces the flags. The checker costs **40 gates**, that encoder adds **13**, and the receiver costs **3**. Each distinct NOT, AND, OR or XOR counts once. Constants and fanout are free. [Gates](Circuit.v#L53) · [Inventory](bench.ml)

**What crossed the edge?** The one-digit bank latches two public $q$ bits, acceptance, and the two flags. Disconnect the old input and the entire residual bus. The receiver computes

```text
next = greater OR (equal AND (digit_high OR digit_low))
```

The greater flag says to round $\sqrt A$ up to the nearest integer. Equality marks the one radicand at this $q$ with $4A+1=(2q+1)^2$. Digit 0 leaves it one short of the square, digit 1 reaches it, and digits 2 and 3 pass it. For 5 and 6 with $d=1$, the inner OR gives 1 and the AND with **equal** decides the answer. Tie equality low and 6 fails. The smallest such pair is $A=1,2$ at $q=1,d=1$. The pair 5 and 6 also defeats rounding plus inexact. [Register](Circuit.v#L115) · [Integer threshold identities](Root.v#L149)

| Obligation at fixed public $q\ge1$ | Minimum extra bits |
| --- | ---: |
| Stop and return $q$ | 0 |
| Emit the bit for one late digit | 2 |
| Emit the same bit with the digit available before the edge | 1 |
| Resume for every finite suffix | $\lceil\log_2(2q+1)\rceil$ |

At $q=0$ the sole remainder is zero. For a late digit Dido just ORs its pins. [Short proofs, timing controls and prior work](PROOFS.md)

**What happens one edge later?** At $A=4,5$ both saved flags are zero. Digit 0 makes both receivers emit 0 and takes the public root to 4. The full-remainder copies now hold 0 and 4 at radicands 16 and 20. Their new equality wires read 0 and 1 before the second digit arrives. On digit 1 the radicands become 65 and 81, with roots 8 and 9. [Checked gate trace](StageCheck.v#L36)

| Base-four suffix | $A=4$ | $A=5$ | $A=6$ | $A=7$ | $A=8$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| `01` | 8 | 9 | 9 | 10 | 11 |
| `10` | 8 | 9 | 10 | 10 | 11 |

The entries are final integer roots. The five distinct columns force five messages. Sending the remainder takes **three bits**, already the all-suffix price at $q=2$. Any one two-digit suffix yields at most four answers. [Two-digit proof](PROOFS.md#two-late-digits)

Build and replay from the repository root. In the trace below, enter `1` after the circuit prints the sampled wires. [Lean setup](../../README.md#reproduce-the-lean-passes) · [Rocq pins](../../rocq/toolchain)

```sh
sh experiments/root-cut/check.sh
rocq/_build/root-cut 6
```

```text
edge q=2 accept=1 gt=0 eq=1
1
d=1 bit=1
```

To see the next edge, run `rocq/_build/root-cut --two-digits 4` and again with `5`. Enter `0`, inspect the emitted bit and refreshed flags, then enter `1`.

Investigation base `f51c7bda6b35002777c079e276b216e92e57a633`. [Landfall at checkout](https://github.com/Protonk/landfall/tree/f51c7bda6b35002777c079e276b216e92e57a633)
