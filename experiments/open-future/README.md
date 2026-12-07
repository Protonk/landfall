# Can Dido tell whether the choice is still hers?

An empty tag socket gives Dido one byte, `00`. The carrier could have bypassed the marker, or the marker could have copied its alternative to a tag held elsewhere. Dido can ask the router for one more bit while leaving the carrier untouched. On `00 00` she can say, “I do not know what the next bit will be. I do know that the choice of how to obtain it is still yours.” Both bits are possible for either command, and either command still has its original law. [Certificate and witnesses](Knowledge.v)

Run from the repository root with the existing Rocq and OCaml toolchain.

```sh
sh experiments/open-future/check.sh
```

The command builds in a fresh temporary directory, replays the kernel proofs, and runs the observer and verifier as separate processes. The observer gets public bytes, an opaque carrier and any connected tag. It asks for the receipt before calling the carrier. The default run supplies `read` at the prompt. For an interactive handoff, run `sh experiments/open-future/check.sh live` and supply `read` or `recombine` after the certificate. The sample report can vary. The verifier computes the exact laws by exhausting both private coin faces on fresh specimens. [Build](check.sh) · [Toolchain](../../rocq/toolchain) · [Opaque interface](apparatus.mli)

## Two arithmetic controls

At public digit sum 2, the established head evaluator sends both `[2]` and `[1,1]` to $1/2$ on stopping. Their slopes in the tail are $-1/4$ and $+1/4$. Appending the same late digit 2 supplies a tail value of $1/2$. From the stopped value alone the receiver answers `undecided` twice. With the orientation bit it returns $1/2-1/8=3/8$ and $1/2+1/8=5/8$. Bit 2 of the scaled integer is respectively 0 and 1. The encoder reads the head. Each receiver sees only its own value, optional orientation and later selector. Trial order belongs to the testbench. The successor can request a continuation before the digit arrives. Once the head and digit are fixed the arithmetic has a definite answer. [Existing evaluator](../../rocq/continuation/HeadAction.v) · [Receiver and impossibility witness](Controls.v)

After G H H, the bookmark receiver also answers `undecided`. This time Dido can exhibit two genuine rooted plays compatible with her very same saved record. At move 10 the opening wins and at 41 the closing wins. Those indices belong to the verifier. Knowing the two possibilities establishes that the public record cannot yet settle the winner. [Reused rooted-play theorem](../../rocq/Trace.v#L53)

## What the carrier does

Write $a(b,t)$ for the signed contribution of alternative $b$ at tag value $t$. The tag starts blank. Preparations 0 and 1 have weight on just their named alternative. Preparation with relative sign $p$ gives alternative $b$ the sign $(-1)^{bp}$. Read selects the contribution at $b=y$. Recombine sums $a(0,t)+(-1)^y a(1,t)$. For either command, square the sum **at each fixed tag**, add the two squared weights, and divide by the total weight of both outputs. Integer coefficients suffice because their common normalization cancels. These are stipulated composition and readout rules. Reversing every sign preserves the laws. Reversing just one alternative interchanges the bright and dark recombined outputs. [Operations and common-sign proof](Interference.v#L13)

The entries below are $P(1)$ for (read, recombine). Each command uses a fresh specimen in the verifier. The successor gets one specimen and chooses once.

| Handoff or control | 0 | 1 | + | − |
| --- | --- | --- | --- | --- |
| Intact | 0, ½ | 1, ½ | ½, 0 | ½, 1 |
| Marked, tag withheld | 0, ½ | 1, ½ | ½, ½ | ½, ½ |
| Marked, same tag returned and mark undone | 0, ½ | 1, ½ | ½, 0 | ½, 1 |
| Measured tag, classical bit supplied, inverse attempted | 0, ½ | 1, ½ | ½, ½ | ½, ½ |
| Classical preparation label and fair coin | 0, ½ | 1, ½ | ½, 0 | ½, 1 |

For − and recombined output 0, the two intact paths give $(1-1)/2=0$. Marking applies $t\mapsto t\mathbin{\mathrm{XOR}}b$. The paths now finish at different tags and contribute $1/4+1/4=1/2$, even when nobody reads the tag. Returning the coherent tag permits the same XOR again. It restores the entire initial joint state **before the successor chooses a command**. Measuring the tag instead separates the two classical branches. Even retaining the reported bit and attempting an inverse within each branch gives identical joint weights for + and −. [Inverse and routing](Interference.v) · [Classical-tag control](Interference.v#L126)

A classical sampler given the label returns the named bit when the command matches the preparation basis and a fair bit otherwise. It reproduces every reference row. A sampler given neither carrier nor preparation-correlated information must use one read law for both 0 and 1. All four unlabelled functions of a fair coin fail even the read test. The apparatus stores four signed path weights at the edge and discards the preparation label. The task about possession asks whether the permitted operations on this unknown carrier still realize both laws. Generating a table from a label is a different input contract. The Arago spot motivates passing on something that can still be recombined. The experiment stipulates two alternatives and makes no diffraction-pattern or quantum-advantage claim. [Simulation and label-free obstruction](Interference.v)

## Who certifies what

For a fixed route, openness means **for each command there exists a permitted procedure that works on every promised preparation**. A procedure may use the matching coherent inverse once, then read or recombine. The verifier tries all four programs. On a certified-open record the successor can use one rule across compatible histories. She uses the inverse if the tag is connected and waits for the command. With the tag withheld, both available measurements give identical laws on + and −. Classical choices of measurement or processing of its bit preserve that agreement. [Verifier criterion](Interference.v) · [Uniform successor](Knowledge.v)

The physical socket supplies the first binary report. A trusted, reset router latches its copy-gate write-enable during the routing interval. Asking after that interval earns an explicit zero or one from this latch. The copy event both applies the reversible mark and sets the latch. The pulse fires for **both** marked routes, which have opposite openness. Requesting it takes only the monitor as input. Dido trusts the same-trial framing, the write-enable sensing, the matching tag socket, coherent storage, and the stated list of permitted routes. A classical tag report is outside that socket contract. [Router transitions](Interference.v#L47) · [Public bytes and enumeration](Knowledge.v)

| Public bytes in hex | Compatible routes, each on four preparations | Dido |
| --- | --- | --- |
| `00` | intact, withheld | undecided |
| `00 00` | intact | certified open |
| `00 01` | withheld | certified closed |
| `01` or `01 01` | returned | certified open |
| `01 00` or any other malformed record | none | unreachable |

The smallest pair uses one fixed preparation and the same `00`. Any function of those bytes gives both worlds the same answer. The one additional binary report separates them, so its cost is minimal at this fixed reporting edge. Even after spending a specimen, either single output of either chosen command occurs in some intact and some withheld run. A certificate describes a law on the promised preparations. [Soundness and completeness, including unreachable records](Knowledge.v#L63) · [Single-output witness](Knowledge.v)

In this run Dido first certified that the choice was closed at the handoff. The scheduler then returned the same tag after two silent ticks. Only the scheduler held the vault. In live mode the trial asks for the command at the initial handoff.

```text
bytes [00]   undecided (8 compatible handoffs)
bytes [00 01]   certified closed (4 compatible handoffs)
deadline none   ticks [00]   ever restore? undecided
deadline none   ticks [00 00]   ever restore? undecided
deadline none   ticks [00 00 01]   ever restore? yes
bytes [01]   certified open (4 compatible handoffs)
bytes [01 01]   certified open (4 compatible handoffs)
Dido: I do not know what the next bit will be. I do know that the choice of how to obtain it is still yours.
Inverse complete with matching tag. Carrier still unmeasured.
Successor command (read or recombine):
read -> binary report 1 (one specimen)
```

## Will this same tag ever become available?

Keep the marked carrier unspent. Each silent tick leaves the stored joint state alone. A return connects its original tag and makes the inverse available. After any $n$ silences, returning on tick $n+1$ and never returning give exactly the same prefix. One makes eventual restoration possible and the other rules it out. A received return witnesses yes. Under the sole new promise, delivery occurs by tick $D$ inclusive or never. For $n<D$ the same two continuations are legal. **The silence on tick $D$ is the first prefix certifying no**. When $D=0$ the empty prefix already suffices. With $D=3$, `00 00` is undecided, `00 00 00` certifies no and `00 00 01` certifies yes. Tick records use a separate channel and stop at the first return. [Unbounded forks, deadline and exact forecast](Return.v)

## Evidence and scope

- **Kernel-checked.** Rocq checks the exact laws, coherent inverse, simulator, finite classifier, indistinguishable pair, receipt, uncertainty of the next bit, and the unbounded and deadline claims. The reused real-valued bookmark proof uses Stdlib's classical real decision principles, functional extensionality and classical logic. The other audited declarations are closed under the global context. [Assumption audit](Audit.v)
- **Executed.** The verifier checks all three routes, four preparations and four programs, including unavailable inverse requests. It tests independent fresh copies for each command and coin face, mismatched tags, repeated use and delayed return of the same object. The driver, extraction, compiler and runtime are exercised by these runs. A private pseudorandom draw illustrates one binary report. The exact-law checks use enumeration. [Apparatus](apparatus.ml) · [Transcript and tests](episode.ml)
- **Assumed.** The four preparations, signed superposition, square-law readout, ideal reversible marking and trusted route records define the protocol. A physical identification would require an answer-preserving map between preparations, interventions and records in quantum mechanics and gravitation.

**Licensed.** The quantum handoff and the causal protocol motivated by gravitation share the restriction that restoring interference requires access to the coherent tag, while finite silence without a deadline cannot establish permanent loss of access.

**Unlicensed.** Loss of access to the interference phase establishes the presence of a gravitational horizon.
