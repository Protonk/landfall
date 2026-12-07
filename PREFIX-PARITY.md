# The digit-2 query reads a prefix parity

$$
F_S(x,1,j)=P_{S+1-j}\quad(2\le j\le S+1),\qquad
P_k=x_0\oplus\cdots\oplus x_{k-1},\quad P_0=0.
$$

The prefix starts at the **leftmost** gap $x_0$. At $S=3$, the masks `01` and `10` give scaled integers 5 ($00101_2$) and 13 ($01101_2$) on digit 2. Bit 2 reads $P_2=1$ on both. Bit 3 reads $P_1=x_0$, giving 0 and 1. [Lean identity](formal/Arithmetic/Continuation/FirstGap.lean#L118) · [Orientation check](formal/Arithmetic/PrefixParity.lean#L8)

Fix public $S\ge1$. The $n=S-1$ gap bits cut a row of $S$ positions into positive digit lengths $D$, with the end supplied by the framing. Each digit $a$ acts by $H_a(t)=(2-t)/2^a$ and the first digit acts outermost. The late selector $e$ chooses the empty continuation or digit 2, whose readings are 0 and $1/2$. The scaled integer $2^{S+1}H_D(e/2)$ lies in $[0,2^{S+1}]$. Use $W=S+2$ bits to include the upper endpoint. Return bit $j$, with bit zero least significant and $j$ given by $q=\lceil\log_2 W\rceil$ unsigned binary wires. [Bounded integer and mathematical action](formal/Arithmetic/Continuation/ScaledAction.lean#L54)

| Bit index $j$ | Empty continuation ($e=0$) | Digit 2 ($e=1$) |
|---|---:|---:|
| 0 | 0 | 1 |
| 1 | 0 | $\neg P_n$ |
| 2 | 1 | $P_n$ |
| $3\le j\le S+1$ | $P_{S+1-j}$ | $P_{S+1-j}$ |
| $S+2\le j<2^q$ | 0 | 0 |

Lean’s `answer_bits` states the table on `answer x e j` with `j : BitVec (indexWidth n)`. In its last case natural subtraction gives prefix length zero at every padded index. At $S=1$ the empty mask gives $100_2$ and $011_2$ respectively, and the fourth index encoding returns 0. [All encoded outputs](formal/Arithmetic/Continuation/FirstGap.lean#L132)

## Why the cutoff is strict

Start at the rightmost position with value $4-e$. When the integer evaluator prepends gap $i$, a 0 keeps the current value $v$ and a 1 replaces it by $M-v$, where $M=2^r$ and $r=S+1-i$. For $e=1$ the initial value is 3. Every cut preserves oddness, with $0<v<M$ and $0<M-v<M$. Write $M-v=(M-1)-(v-1)$. Subtracting one from odd $v$ clears only bit zero. Subtraction from the $r$ ones of $M-1$ complements the low $r$ bits. Bit zero returns to 1, bits $1$ through $r-1$ flip, and bit $r$ stays zero. [Checked reflection lemma and recurrence step](formal/Arithmetic/Continuation/FirstGap.lean#L52)

For $j\ge2$ the initial bit is zero. The contributing cuts satisfy $r>j$, equivalently $i<S+1-j$, exactly the gaps of the stated prefix. Bit 1 starts at one and every cut flips it. For $e=0$, the initial value is 4 and every reflecting $M$ is a multiple of 8, so the reading stays $4\bmod 8$. The two initial values differ by one, and keeping both or reflecting both preserves that distance. If the empty reading is $8t+4$, its neighbour is $8t+3$ or $8t+5$. All three have quotient $t$ on division by eight, proving agreement at every $j\ge3$. [Residue and adjacency](formal/Arithmetic/Continuation/FirstGap.lean#L19) · [Transfer of the high bits](formal/Arithmetic/Continuation/FirstGap.lean#L108)

## Whole-input size and depth

The second generator takes $x,e,j$ together. It pairs adjacent gap wires and computes each pair’s XOR once. An odd last wire goes up unchanged. Recursing on those totals gives the parity up to every pair boundary. On the way down, if $p$ is the parity before a pair $(a,b)$, its missing middle prefix is $p\oplus a$. The same boundary wire supplies both prefixes. This yields $P_0,\ldots,P_n$ with one XOR going up and one coming down per joined pair. Joining $n\ge1$ leaves to one root takes $n-1$ pairs. [Shared prefix construction](experiments/circuit-interface/prefix_parity.py#L34)

Let $L=e\land\neg P_n$. The low three wires are $e,L,\neg L$. Append the earlier prefix wires $P_{n-1}$ down to $P_0$ when $n>0$, then pad with zeros to $2^q$ leaves. Starting with $j_0$, a binary multiplexer tree selects the output. Inputs and fan-out are free, and the one zero constant counts as a gate at depth zero. In the binary AND/OR, unary NOT basis, XOR is $(a\lor b)\land\neg(a\land b)$ and a multiplexer is $(\neg s\land l)\lor(s\land h)$. Each uses four gates and depth at most three. [Gate expansions and output wiring](experiments/circuit-interface/prefix_parity.py#L26)

| Part | Count in the emitted netlist | Depth bound |
|---|---:|---:|
| Shared prefixes | $2\max(0,n-1)$ XORs | $6h$ |
| Low bits and zero | 3 logic gates and 1 constant | 3 |
| Index selection | $2^q-1$ multiplexers | $3q$ |

Here $h=\lceil\log_2\max(1,n)\rceil$. Each ascent replaces $m$ wires by $\lceil m/2\rceil$ totals. There are at most $h$ XOR levels in each direction. The generator emits exactly $8\max(0,n-1)+4(2^q-1)+4$ gates at depth at most $6h+3+3q$. Both estimates include $S=1$. For example, the emitted $S=3$ circuit has 40 gates and depth 12. Given unary $S$, generate the levels by pairing wires until one remains, then emit the missing prefixes and the index tree in topological order. The bound $2^q<2W$ makes the mux count linear in $S$.

Lean proves that pairing adjacent Booleans, recursively scanning their totals and filling the middle of each pair returns exactly the left-to-right running XORs. Its `scanAnswer_eq_answer` reads these values for every selector and encoded index, including padding, and gives the original `answer`. Gate counts and depth follow from the generator loops and gate expansions above. The two Python builders share a gate interpreter. An exhaustive comparison through $S=8$ checks their wire numbering, gate emission and final selection against Lean and the independent exact digit evaluator. A general theorem about the emitted Python netlist would also need to connect those wires and gates to the Boolean values. [Balanced scan theorem](formal/Arithmetic/ParityScan.lean#L38) · [Encoded scan evaluator and proof](formal/Arithmetic/ContinuationMenu.lean#L140) · [Netlist comparison](experiments/circuit-interface/prefix_parity.py#L61)

**Matching orders.** Fix $e=1,j=2$. Flipping any one of the $n$ gaps flips the output $P_n$. A fan-in-two circuit of depth $d$ can depend on at most $2^d$ inputs. Also, the gates and wires leading to the output form a connected graph. With $n$ relevant input vertices and $g$ gates it needs at least $n+g-1$ edges and has at most $2g$. Thus for $n\ge1$ the lower bounds are $\lceil\log_2 n\rceil$ depth and $n-1$ gates. Together with the construction this gives **$\Theta(S)$ size and $\Theta(\log S)$ depth** as $S$ grows. [Lean specialization to the fixed parity query](formal/Arithmetic/Continuation/FirstGap.lean#L124)

## One-pass handoff with digit 2 public

The sender reads $x$ left to right. Only its fixed $b$-bit record survives, including any earlier output the receiver can consult. The receiver then gets one index $j$ and must return $F_S(x,1,j)$ on every play. If two masks first differ at zero-based gap $i$, Dido can ask $j=S-i$, which lies between 2 and $S$. Its prefix has length $i+1$. The preceding gaps agree and the last gap differs, so this one query gives opposite answers. Each candidate pair has such a witness. [Encoded index](formal/Arithmetic/Continuation/FirstGap.lean#L164) · [First-difference theorem](formal/Arithmetic/Continuation/FirstGap.lean#L180)

All $2^n$ masks therefore need different records. Sending the $n$ gap bits in order suffices, with zero padding if $b>n$. Lean’s `fixed_handoff_iff` states that a deterministic sender and a receiver with only the record and the late index exist exactly when $n\le b$. This counts information at the cut. The whole-input lower bounds above instead use dependence on every gap at a *fixed* query. [One-query separation](formal/Arithmetic/Continuation/FirstGap.lean#L213) · [Sharp record theorem](formal/Arithmetic/Continuation/FirstGap.lean#L218)

## One late prefix from a public menu

Announce $T\subseteq\{1,\ldots,n\}$ and the digit-2 continuation before Alice reads the $n=S-1$ gaps. Only her fixed-width record reaches Dido. Dido chooses one $k\in T$ after the cut and asks for $P_k$ at the unsigned binary index $j=S+1-k$. The least deterministic record width for exact answers on every framed mask is **$|T|$ bits**. [Menu surjectivity on the encoded index](formal/Arithmetic/ContinuationMenu.lean#L33) · [Sharp Landfall record width](formal/Arithmetic/ContinuationMenu.lean#L51)

Prescribe any bits on $T$. Extend them to a word $y_0=0,y_1,\ldots,y_n$, filling unrequested positions with zero. Choose gap $x_i=y_i\oplus y_{i+1}$. Starting with $P_0=0$, the update $P_{i+1}=P_i\oplus x_i$ gives $P_k=y_k$ at every position. Thus all $2^{|T|}$ answer patterns occur. If two different patterns had the same record, one coordinate where they differ would defeat the receiver. One question suffices on that play. The Lean lower bound allows any sender function. Its upper bound is attained in one pass. Alice updates a running XOR once per input and copies it to a slot each time a public menu position arrives. The empty menu needs zero bits. Duplicate requests reuse the same slot, and the known $P_0=0$ can always be answered directly. [Full-word inverse](formal/Arithmetic/ParityMenu.lean#L26) · [Menu theorem independent of continued fractions](formal/Arithmetic/ParityMenu.lean#L53)

For the same $n\ge2$, measure age at the cut in **gaps read since the state was current**. Circuit costs below refer to the whole-input setting with a fixed request.

| Announced menu | State ages at the cut | Longest prefix | Handoff bits | Cost of the longest fixed request |
|---|---:|---:|---:|---|
| $\{1\}$ | $n-1$ | $1$ | $1$ | $P_1=x_0$, an input wire at depth zero |
| $\{n\}$ | $0$ | $n$ | $1$ | $P_n$ needs all $n$ inputs and depth at least $\lceil\log_2 n\rceil$ |
| $\{1,\ldots,n\}$ | $0$ through $n-1$ | $n$ | $n$ | The same fixed query $P_n$ is available |

I would retire “how far back” as a name for the cost. **State age** is $n-k$. **Prefix length** is $k$, also the number of essential input bits here. Flipping gap $i$ changes $P_k$ exactly when $i<k$. The newest state depends on the most inputs and is already current at handoff. **Circuit depth** counts gates on the longest input-to-output path. **Record width** counts bits crossing the cut. The singleton menus separate input dependence from record width. The last two menus keep the longest prefix fixed while record width grows from one to $n$. [Lean input-dependence theorem](formal/Arithmetic/ParityMenu.lean#L38)

The better-posed question here is *which earlier readings must remain answerable from one record?* The theorem places no charge on Alice’s scratch space while reading, the number of updates, elapsed time, or how long a saved bit sits in a slot. A time–memory tradeoff would require a clock and a bound on working storage or permitted rereads. The full-menu lower bound uses the hypothesis that **every framed mask is admissible**. Under a different chase promise, count the answer patterns its reachable heads realize. For a nonempty promise with $R$ such patterns, distinguishing and labeling those patterns costs $\lceil\log_2 R\rceil$ bits in this unrestricted-computation handoff model.

**Reuse.** Import `Arithmetic.ParityMenu` for the state word, its inverse and the menu theorem. Lean labels a nonempty prefix by its last gap `i : Fin n`, so its length is $k=i+1$. In `Arithmetic.ContinuationMenu`, `answer_at_gap` identifies this state with the actual `answer x true (queryAtGap i)`. The earlier `answer_spec` identifies that bit with the scaled integer $2^{S+1}H_D(1/2)$. [Reusable handoff theorem](formal/Arithmetic/ParityMenu.lean#L65) · [Encoded state](formal/Arithmetic/ContinuationMenu.lean#L26) · [Mathematical action](formal/Arithmetic/Continuation/ScaledAction.lean#L54)

With the **empty continuation** public and any encoded $j$ late, bits 0, 1 and 2 are fixed at 0, 0 and 1. The higher bits expose precisely $P_1,\ldots,P_{n-1}$ along with known zeros. Apply the same menu theorem to the nonempty proper prefixes. The public index decoder supplies the constants and dispatches every other request to its menu slot. This gives **$\max(n-1,0)$ bits**, including zero for $n=0$ and $n=1$, with no second count of masks. [Empty-continuation theorem on all encoded indices](formal/Arithmetic/ContinuationMenu.lean#L121)

## Reproduce

The prefix identity was checked from the circuit baseline `78f3ec1`. The menu and balanced-scan proofs extend the fetched prefix-parity tip `8d2c566` and were verified at `3b871a0`. [Original prefix revision](https://github.com/Protonk/landfall/commit/6518c1cb00040a59816831406cc5b33f2fd36bdb) · [Menu and scan revision](https://github.com/Protonk/landfall/commit/3b871a0a638db2ef8fba2cc9fd871dcdeec10433) · [Owner review and verification](AUDIT-HANDOFF.md#owner-review-of-the-circuit-branch)

After the maintained Lean passes, run from the repository root. The first command checks all 7,128 encoded assignments through $S=8$ across both gate generators, the original Lean answer and the independent exact digit evaluator. The second prints the shared-prefix netlist for $S=3$. [Build and kernel replay](README.md#reproduce-the-lean-passes)

```sh
python3 -B experiments/circuit-interface/prefix_parity.py
python3 -B experiments/circuit-interface/prefix_parity.py --netlist 3
```
