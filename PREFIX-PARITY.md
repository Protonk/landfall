# The digit-2 query reads a prefix parity

$$
F_S(x,1,j)=P_{S+1-j}\quad(2\le j\le S+1),\qquad
P_k=x_0\oplus\cdots\oplus x_{k-1},\quad P_0=0.
$$

The prefix starts at the **leftmost** gap $x_0$. At $S=3$, the masks `01` and `10` give scaled integers 5 ($00101_2$) and 13 ($01101_2$) on digit 2. Bit 2 reads $P_2=1$ on both. Bit 3 reads $P_1=x_0$, giving 0 and 1. [Lean identity](formal/Arithmetic/PrefixParity.lean#L116) · [Orientation check](formal/Arithmetic/PrefixParity.lean#L224)

Fix public $S\ge1$. The $n=S-1$ gap bits cut a row of $S$ positions into positive digit lengths $D$, with the end supplied by the framing. Each digit $a$ acts by $H_a(t)=(2-t)/2^a$ and the first digit acts outermost. The late selector $e$ chooses the empty continuation or digit 2, whose readings are 0 and $1/2$. The scaled integer $2^{S+1}H_D(e/2)$ lies in $[0,2^{S+1}]$. Use $W=S+2$ bits to include the upper endpoint. Return bit $j$, with bit zero least significant and $j$ given by $q=\lceil\log_2 W\rceil$ unsigned binary wires. [Bounded integer and mathematical action](formal/Arithmetic/CircuitInterface.lean#L131)

| Bit index $j$ | Empty continuation ($e=0$) | Digit 2 ($e=1$) |
|---|---:|---:|
| 0 | 0 | 1 |
| 1 | 0 | $\neg P_n$ |
| 2 | 1 | $P_n$ |
| $3\le j\le S+1$ | $P_{S+1-j}$ | $P_{S+1-j}$ |
| $S+2\le j<2^q$ | 0 | 0 |

Lean’s `answer_bits` states the table on `answer x e j` with `j : BitVec (indexWidth n)`. In its last case natural subtraction gives prefix length zero at every padded index. At $S=1$ the empty mask gives $100_2$ and $011_2$ respectively, and the fourth index encoding returns 0. [All encoded outputs](formal/Arithmetic/PrefixParity.lean#L130)

## Why the cutoff is strict

Start at the rightmost position with value $4-e$. When the integer evaluator prepends gap $i$, a 0 keeps the current value $v$ and a 1 replaces it by $M-v$, where $M=2^r$ and $r=S+1-i$. For $e=1$ the initial value is 3. Every cut preserves oddness, with $0<v<M$ and $0<M-v<M$. Write $M-v=(M-1)-(v-1)$. Subtracting one from odd $v$ clears only bit zero. Subtraction from the $r$ ones of $M-1$ complements the low $r$ bits. Bit zero returns to 1, bits $1$ through $r-1$ flip, and bit $r$ stays zero. [Checked reflection lemma and recurrence step](formal/Arithmetic/PrefixParity.lean#L50)

For $j\ge2$ the initial bit is zero. The contributing cuts satisfy $r>j$, equivalently $i<S+1-j$, exactly the gaps of the stated prefix. Bit 1 starts at one and every cut flips it. For $e=0$, the initial value is 4 and every reflecting $M$ is a multiple of 8, so the reading stays $4\bmod 8$. The two initial values differ by one, and keeping both or reflecting both preserves that distance. If the empty reading is $8t+4$, its neighbour is $8t+3$ or $8t+5$. All three have quotient $t$ on division by eight, proving agreement at every $j\ge3$. [Residue and adjacency](formal/Arithmetic/PrefixParity.lean#L17) · [Transfer of the high bits](formal/Arithmetic/PrefixParity.lean#L106)

## Whole-input size and depth

The second generator takes $x,e,j$ together. It pairs adjacent gap wires and computes each pair’s XOR once. An odd last wire goes up unchanged. Recursing on those totals gives the parity up to every pair boundary. On the way down, if $p$ is the parity before a pair $(a,b)$, its missing middle prefix is $p\oplus a$. The same boundary wire supplies both prefixes. This yields $P_0,\ldots,P_n$ with one XOR going up and one coming down per joined pair. Joining $n\ge1$ leaves to one root takes $n-1$ pairs. [Shared prefix construction](experiments/circuit-interface/prefix_parity.py#L34)

Let $L=e\land\neg P_n$. The low three wires are $e,L,\neg L$. Append the earlier prefix wires $P_{n-1}$ down to $P_0$ when $n>0$, then pad with zeros to $2^q$ leaves. Starting with $j_0$, a binary multiplexer tree selects the output. Inputs and fan-out are free, and the one zero constant counts as a gate at depth zero. In the binary AND/OR, unary NOT basis, XOR is $(a\lor b)\land\neg(a\land b)$ and a multiplexer is $(\neg s\land l)\lor(s\land h)$. Each uses four gates and depth at most three. [Gate expansions and output wiring](experiments/circuit-interface/prefix_parity.py#L26)

| Part | Count in the emitted netlist | Depth bound |
|---|---:|---:|
| Shared prefixes | $2\max(0,n-1)$ XORs | $6h$ |
| Low bits and zero | 3 logic gates and 1 constant | 3 |
| Index selection | $2^q-1$ multiplexers | $3q$ |

Here $h=\lceil\log_2\max(1,n)\rceil$. The generator emits exactly $8\max(0,n-1)+4(2^q-1)+4$ gates at depth at most $6h+3+3q$. Both estimates include $S=1$. For example, the emitted $S=3$ circuit has 40 gates and depth 12. Given unary $S$, generate the levels by pairing wires until one remains, then emit the missing prefixes and the index tree in topological order. The bound $2^q<2W$ makes the mux count linear in $S$.

**Matching orders.** Fix $e=1,j=2$. Flipping any one of the $n$ gaps flips the output $P_n$. A fan-in-two circuit of depth $d$ can depend on at most $2^d$ inputs. Also, the gates and wires leading to the output form a connected graph. With $n$ relevant input vertices and $g$ gates it needs at least $n+g-1$ edges and has at most $2g$. Thus for $n\ge1$ the lower bounds are $\lceil\log_2 n\rceil$ depth and $n-1$ gates. Together with the construction this gives **$\Theta(S)$ size and $\Theta(\log S)$ depth** as $S$ grows. [Lean specialization to the fixed parity query](formal/Arithmetic/PrefixParity.lean#L122)

## One-pass handoff with digit 2 public

The sender reads $x$ left to right. Only its fixed $b$-bit record survives, including any earlier output the receiver can consult. The receiver then gets one index $j$ and must return $F_S(x,1,j)$ on every play. If two masks first differ at zero-based gap $i$, Dido can ask $j=S-i$, which lies between 2 and $S$. Its prefix has length $i+1$. The preceding gaps agree and the last gap differs, so this one query gives opposite answers. Each candidate pair has such a witness. [Encoded index](formal/Arithmetic/PrefixParity.lean#L162) · [First-difference theorem](formal/Arithmetic/PrefixParity.lean#L178)

All $2^n$ masks therefore need different records. Sending the $n$ gap bits in order suffices, with zero padding if $b>n$. Lean’s `fixed_handoff_iff` states that a deterministic sender and a receiver with only the record and the late index exist exactly when $n\le b$. This counts information at the cut. The whole-input lower bounds above instead use dependence on every gap at a *fixed* query. [One-query separation](formal/Arithmetic/PrefixParity.lean#L199) · [Sharp record theorem](formal/Arithmetic/PrefixParity.lean#L205)

## Reproduce

The fetched baseline for this result was `78f3ec1b7f8a14b6ba47bcd8de32c6f87f4e72a0` on `origin/circuit-complexity-handoff`. After the maintained Lean passes, run from the repository root. The first command checks all 7,128 encoded assignments through $S=8$ across both gate generators, the original Lean answer and the independent exact digit evaluator. The second prints the shared-prefix netlist for $S=3$. [Checked revision](https://github.com/Protonk/landfall/commit/6518c1cb00040a59816831406cc5b33f2fd36bdb) · [Verification record](AUDIT-HANDOFF.md#prefix-parities-and-one-late-index)

```sh
python3 -B experiments/circuit-interface/prefix_parity.py
python3 -B experiments/circuit-interface/prefix_parity.py --netlist 3
```
