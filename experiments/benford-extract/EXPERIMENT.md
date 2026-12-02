# A fitted reading in a rational register

## Installation and observation

Supply Alice with the rational vertices $1,3/2,2$ before the first tick. She starts at the known departure $x=1$. She can advance a physical coordinate by a rational distance, compare it with the installed vertices, and multiply, divide and compare positive rationals. Her second register stores $(R,D)$, with the interpretation $R=2^{DA}$ for a lifted reading $A$. Initially $D=4$. The program has fixed instructions and uses integers of growing size. The physical coordinate comes from the input ticks. The exponent $D$ specifies units of storage. The integer part of $A$ counts whole turns of the fitted clock, and a saved first register value serves as Dido’s reference. [Executable installation](rational_fit.py#L10)

Write $L(x)=\log_2 x$. For each supplied cell $[a,b]$, compute $m=(a+b)/2$ and $C_i=m^2/(ab)$. Initialize $R$ to the largest $C_i$, here $C=25/24$ from the first cell. To traverse a fraction $t$ of a cell, multiply $R$ by $(b/a)^{Dt}$. For rational $t$, first raise $R$ to an integer power and increase $D$ by the same factor until $Dt$ is integral. A zero input moves neither register. A move spanning a vertex uses each traversed cell in order. The logarithm interprets this arithmetic in the proof. All constants, control flow and outputs of the program use rational or integer arithmetic. [Transition](rational_fit.py#L48)

Dido can subtract a tied reading by rescaling the two registers to the same $D$ and dividing their stored rationals. Before a word binds, the observer can extract its $h$ bits from that quotient $V$. Find the integer $e$ with $2^e\le V^{2^h}<2^{e+1}$. The word is the $h$-bit encoding of $\lfloor e/D\rfloor\bmod 2^h$, including leading zeros. This convention retains the lower edge of a pulse cell and treats $A=1$ as a full turn. The rational pair retains a lift and supports later reads. Publishing just the word relinquishes both the within-cell position and the winding. [Readout](rational_fit.py#L25) · [Landfall’s pulse cells](../../formal/Arithmetic/Join.lean#L24)

## Four probes on one computation

In each cell the two input slots accept either zero distance or one physical half-width. The `11` execution visits the left endpoint, midpoint and right endpoint in sequence. The harness retains the cell-entry state to run all four labelled continuations and advances to the next cell from the actual `11` exit. The following are the states on the two successive `11` paths. Direct replay also checks that `01` and `10` end in the same state. The last column belongs to the verifier. [Probe runner](rational_fit.py#L71)

| Physical coordinate | Stored $R$ at scale four | $R/x^4$ |
| --- | ---: | ---: |
| $1$ | $25/24$ | $25/24$ |
| $5/4$ | $75/32$ | $24/25$ |
| $3/2$, shared cell boundary | $675/128$ | $25/24$ |
| $7/4$ | $75/8$ | $2400/2401$ |
| $2$ | $50/3$ | $25/24$ |

**Why this is sharp on the supplied partition.** On entry to $[a,b]$ the register at scale four equals $Ca^4$. Each taken slot multiplies it by $(b/a)^2$. Hence the exit holds $Cb^4$ and at the midpoint it holds $C(ab)^2$. The raw lifted errors are $\tfrac14 L(C)$ at the endpoints and $\tfrac14 L(C/C_i^2)$ at the midpoint. Since $1\le C_i\le C$, all lie within $\tau=\tfrac14L(C)$ of the target. The cell attaining $C$ has errors $+\tau,-\tau,-\tau,+\tau$ on the four labels. In that cell the target discrepancy is $L(C)$, whereas a row-plus-column score has discrepancy zero. The four error bounds force every competitor’s tolerance to be at least $\tau$. This is a derivation for any fixed rational partition of this binade. Landfall had already checked the fixed-partition optimum for real tables. [Discrepancy and loss](../../formal/Arithmetic/FittedMarks.lean#L45) · [Fixed-partition criterion](../../formal/Arithmetic/Partition.lean#L35)

The actual readings qualify for that table comparison. Each taken slot adds $\tfrac12 L(b/a)$ to $A$ and $(b-a)/2$ to $x$. The correction $A-(x-1)$ is therefore an initial value plus one contribution from each slot. The program computes one seed from the supplied partition. Taking each cell’s individually optimal seed would give different biases at $3/2$, since the second cell has $C_i=49/48$.

For arbitrary rational advances within the cell the invariant is

$$
A(x)=\tfrac14 L(C)+L(a)+\frac{x-a}{b-a}L(b/a).
$$

This follows by adding the shares traversed since entry. It gives the same represented reading for every finite native spelling of $x$, including zero padding, and agrees at either side of a shared vertex. It also gives $A(b)-A(1)=L(b)$ from the saved root. The root subtraction removes the raw bias that attained the fit. At $5/4$ the resulting error factor at scale four is $(24/25)^2$, outside the raw tolerance. [Rooted-clock accuracy controls](../../audits/ROOTED-CLOCK-REPAIR.md#vertex-phases-measured-from-an-optimal-fit)

## Put those registers behind a native gate

On native bit $b_i$, starting at $i=0$, call the same transition with distance $b_i/2^{i+1}$. Before either of the first two bits, Dido ties the current register and offers the installed horizon $h$. A `1` releases the quotient of new and tied registers and $h$ and ends the run. A `0` continues. After two zeros the gate stays off. The only possible releases are therefore the histories `1` and `01`, on unrestricted input. The verifier runs native rational squaring on the physical ratio of the endpoints of each actual release. The fitted update never sees that reference word. [Gate and independent reference](rational_fit.py#L110) · [Lean release interface](../../formal/Arithmetic/Release.lean#L47)

| Native history | Physical tie → release | Measured displacement | Three pulses, measured / native | Four pulses, measured / native |
| --- | --- | --- | --- | --- |
| `1` | $1\to3/2$ | $L(3/2)$ | `100` / `100` | `1001` / `1001` |
| `01` | $1\to5/4$ | $L(3/2)/2$ | `010` / `010` | **`0100` / `0101`** |

The two input alphabets matter here. The fit’s `00` reads the root, its `01` and `10` read $5/4$, and its `11` reads $3/2$. The native names for those coordinates are the empty prefix, `01` and `1`, respectively. The fit’s labels do not become native input bits. A single native play takes one branch. Comparing both is a test of an installation on alternative legal inputs to this gate. Obtaining both deliveries for a later observer would require replay or retained, matched runs. The probe scan also supplies the closed endpoint $2$ that a finite native name cannot reach. [Native-name map and gate](MidpointRelease.lean#L85) · [Range of finite names](../../formal/Arithmetic/CoordinateReading.lean#L83)

**Why the fourth bit cannot be repaired by changing charges.** Write $d_m,d_b$ for the measured midpoint and endpoint displacements from their common left reading. A single-valued midpoint in a row-plus-column table gives $2d_m=d_b$ by adding the two off-diagonal readings. The affine correction and any common shift cancel. Soundness at four pulses would put $\{d_m\}$ in $[5/16,6/16)$ and $\{d_b\}$ in $[9/16,10/16)$. Doubling the first interval gives $[10/16,12/16)$, disjoint from the second even modulo one. Coordinate consistency identifies the root tie on `1` with the zero-padded tie on `01`. The scratch proof uses `Release.Sound`, permits arbitrary readable state and any common offset between the fit and the streaming estimate, and requires no sharpness for the obstruction. It also checks that *every* sharp local fit passes both three-pulse tests from its actual first reading. [Three-pulse soundness](MidpointRelease.lean#L119) · [Four-pulse obstruction](MidpointRelease.lean#L134)

The audited runner initializes its real estimate to zero. Its mathematical counterpart here is $A(x)-A(1)$, with charge equal to the reading increment minus the physical step. That increment depends on position, layer and bit and can be determined without consulting the tied copy. The candidate physically retains a rational encoding and can publish a word. Legal access to its initial biased register, subtraction before placement, and conversion of that encoding into an exact timed mark are additional premises. The supplied partition makes the internal relative phase $L(3/2)$, different from the time $1/2$. The geometric minimax theorem would require choosing the partition as well. [Relative fitted vertices](../../formal/Arithmetic/FittedMarks.lean#L97) · [Partition selection](../../formal/Arithmetic/Partition.lean#L105)

## Reuse and signed information

**Refining the same physical coordinate.** Run the same rule on the quarter grid. At $5/4$, subtraction of each installation’s own actual root leaves $R=9/4$ in the coarse run and $R=(5/4)^4=625/256$ in the refined run, both at scale four. Their quotient is $625/576$. The old midpoint has become a vertex. In any such split the change is $L(m)-\tfrac12(L(a)+L(b))=\tfrac12L(C_i)>0$. On native input `01` the refined register delivers `0101`. It preserves all three promised bits `010` while changing the earlier measured displacement. Both roots already read zero after subtraction. [Refinement replay](rational_fit.py#L185)

**One earned orientation bit, given the physical ratio.** On `1` the stored positions give $q=3/2$ and its first square carry $[q^2\ge2]=1$. Read the same registers with a second decoder $2(x-1)-A(x)$, implemented by a rational power of two and a quotient. Its endpoint displacement gives first bit `0` where the fitted decoder gives `1`. Both decoders have the same unsigned errors against their respective targets. A receiver who gets the physical ratio, or knows this identified native input, can make the carry comparison. Receiving a generic length and horizon alone supplies no physical-ratio register. This one-bit control separates these two decoders at this input. [Executable comparison](rational_fit.py#L133) · [Unsigned reflection equivalence](../../formal/Arithmetic/ClockIdentification.lean#L36)

For a diagnostic on *paired* releases, the phase at frequency $(2,-1)$ reads $2d_m-d_b$ modulo one. Our two identified displacements share the left tie. Their fitted factor is exactly $1$ at scale four. The physical ratio pair gives $(5/4)^2/(3/2)=25/24$ at scale one, with a positive lifted log. Thus the fitted midpoint has zero signed defect even though the target has positive defect. The target ratio is available only to the observer with those physical records. The modular statistic alone loses integer turns. Unrelated shifts of the two displacements can change the phase. [Paired controls](paired_controls.py) · [Signed identification hypotheses](../../formal/Arithmetic/ClockIdentification.lean#L130)

For the archive’s paired Fourier primitive, the unconditional amplitude bound is $1$. Two equally weighted pairs $(0,0),(1/2,1/2)$ give zero first marginals and coefficient $1$ at $(1,-1)$. Swapping partners gives $-1$ with the same marginals. Two pairs $(0,0),(1/4,3/4)$ give joint coefficient zero with marginal amplitude product $1/2$. Independence gives a product identity, and uniformly shuffling partners gives the product in expectation for the **complex coefficient**. A particular pairing can fall below that magnitude. Both examples are minimal by sample count, since a single pair has unit marginal and joint magnitudes. [Frozen claims](https://github.com/Protonk/benford/blob/d01812ad2e36d0c5cd6ec07fcdd8e171423e2f94/memos/synthesis/residuals/JOINT-FOURIER-AS-OBSERVABLE.md#L51-L93) · [Exact two-row checks](paired_controls.py#L8)
