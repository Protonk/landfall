# Landfall — what Alice must carry

## The result we are trying to assess

*Landfall* was a human-readable bridge from the affine coordinate in a floating-point number to the cost of correcting its logarithm. This project asks whether a second bridge can be made formal. Start from Dido’s isoperimetric equality on the circle and Day’s coarse approximation and refinement. Lift the equality to the log-circle with its defect. Among the finite ways Alice might approximate the logarithm while trying to catch Eve, could even a succession of lucky wrong inputs succeed along only one curve? Does the equality condition force that curve to be the exponential? [Published *Landfall*](https://adampunk.com/documents/landfall.pdf) · [Day’s paper](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/sources/day_generalize_frsr.pdf)

The second pass is complete at `8632cdb`. Two turned marks can come from a run where Alice’s affine approximation is exact and a run where it needs a positive correction. The same loss of the child choice at the departure parent reappears when the clock advances and when a path is read in a translated tiling. In §6 the marks decide an event after a draw. Its probability before the draw depends on how Eve chooses a child at each parent. [Forced correction](formal/Arithmetic/SuffixResidual.lean#L123) · [Second-pass handoff](AUDIT-HANDOFF.md) · [Geometry and sampling](#6-bring-the-rooted-chase-back-to-the-tiling)

## Literary motivation

> "On two occasions I have been asked, – 'Pray, Mr. Babbage, if
> you put into the machine wrong figures, will the right answers
> come out?' ... I am not able rightly to apprehend the kind of
> confusion of ideas that could provoke such a question."
> — Charles Babbage

> "You best start believing in ghost stories, Miss Turner...
> you're in one."
> — Hector Barbossa

These are the epigraphs of the manuscript. Its question about the cost of addition follows them. [Epigraphs and opening passage](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md?plain=1#L12-L28)

**Dido.** Dido cuts the oxhide into strips to enclose the greatest possible area along the Carthaginian coast. Among plane figures of fixed perimeter, the circle alone encloses the greatest area. This is the equality condition the chase seeks to carry onto the log-circle. When Alice’s gate is armed, Dido ties the rope at Alice’s reading before Eve supplies the next bit. On an incoming 1 Dido keeps the updated reading as the other endpoint. The receiver gets the difference and the pulse horizon promised before the bit arrived. Alice’s update can use the layer, state and incoming bit. Dido keeps the endpoint record out of that update. [Dido’s prerogative](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/iso/DIDOS-PREROGATIVE.md?plain=1#L6-L21) · [Release.endpoints](formal/Arithmetic/Release.lean#L47) · [Release.EndpointRecord.output](formal/Arithmetic/Release.lean#L34)

Dido also reverses a particular piece. A receiver given her record knows that the two phases are $x$ and $\operatorname{fract}(-x)$. Their sum is zero modulo one, so the receiver can certify every zero pulse before reading either wire. A receiver given only the two words must allow all pairs of their completions. [Reversal.recorded_sum](formal/Arithmetic/Reversal.lean#L33) · [Comparison at the join](AUDIT-HANDOFF.md#dido-reverses-the-piece-from-run-b)

**The demon.** “Shannon's demon. It observes one tile at a time. It sorts.” The author gives it two jobs. It must discover something across the boundary and it must aggregate what it learns. “With asymmetry but without aggregation, the demon knows something it cannot use.” This is the motivation for asking which joint information survives the next handoff. [The fire, §6](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md?plain=1#L142-L154)

## Pinned source manuscripts and memos

The sibling repositories own the upstream work. Each link opens the revision used for this assessment.

| Source | Read for |
| --- | --- |
| [SlideRule at `f484071`](https://github.com/Protonk/SlideRule/tree/f484071d8f1e3323ba36beec2e19222b0e84bef8) | The earlier [*Landfall* manuscript](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md), [Day’s coarse and fine stages](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/reckoning/DEPARTURE-POINT.md), and [the objection to supplying the log grid for free](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/reckoning/ABYSSAL-DOUBT.md). |
| [benford at `d01812a`](https://github.com/Protonk/benford/tree/d01812ad2e36d0c5cd6ec07fcdd8e171423e2f94) | [What descends to the log-circle](https://github.com/Protonk/benford/blob/d01812ad2e36d0c5cd6ec07fcdd8e171423e2f94/memos/uplifts/CIRCLES-UPLIFT.md) and [what a law of observed histories measures](https://github.com/Protonk/benford/blob/d01812ad2e36d0c5cd6ec07fcdd8e171423e2f94/memos/synthesis/substrate/THE-ENSEMBLE.md). |
| [wedoincircles at `6a215d9`](https://github.com/Protonk/wedoincircles/tree/6a215d98692fc066fc6683216d93f06f3f2a497a) | [Dido’s equality](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/iso/DIDOS-PREROGATIVE.md), [the strip-to-circle calculation](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/memos/STRIP-H1-HURWITZ-CLOSURE.md), and [the two quotient clocks and their phase defect](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/fft/PHASE-DEFECT.md). |

## Paper derivation of the marked clock

On one binade let $1=x_0<\cdots<x_N=2$. The midpoint of the logarithm’s chord on $[a,b]$ has defect

$$
\log_2\frac{a+b}{2}-\frac{\log_2 a+\log_2 b}{2}
=\frac12\log_2\frac{(a+b)^2}{4ab}.
$$

Subtracting the affine coordinate $x-1$ cancels out of this difference. The factor on the right increases with $b/a>1$. The $N$ ratios multiply to two, so their maximum is least when they are equal. This is the midpoint calculation on paper. The formal experiment has four labelled histories per cell and measures the worst-case error of real row and column charges. [Original midpoint derivation](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/LANDFALL-LEAN-PLAN.md?plain=1#L25-L40) · [The checked observer and its control](AUDIT-HANDOFF.md#which-observer-selects-the-exponential-partition)

Mark $e^{2\pi i\log_2 x_k}$ at time $k/N$ on the rooted, counterclockwise log-circle. For $N\ge3$ equal ratios give the regular inscribed polygon, the equality case of polygonal Dido. The marks carry the clock. If we follow only the whole circle, the clocks $x(t)=2^t$ and $x(t)=1+t$ both have length $2\pi$ and area $\pi$, yet they give different half-time marks. To apply the polygonal equality to a successful chase, a legal history would have to supply the timed marks and force the sharp worst-case error. [Polygonal equality in the upstream account](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/iso/DIDOS-PREROGATIVE.md?plain=1#L6-L21) · [Marked-clock comparison](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/LANDFALL-LEAN-PLAN.md?plain=1#L73-L81)

The paper limit argument also needs a hypothesis on refinement. If each old cell is split in two and its endpoints persist, the largest ratio $R_N$ satisfies $R_{2N}^2\ge R_N$. Along dyadic refinement $R_N^N\to2$ therefore forces equality at every depth. A first split at $3/2$ already gives $R_2^2=9/4$. The archived argument expresses the needed limit as the ratio of the worst-case error to its optimal value tending to one. A proof from observations of the chase would have to derive this relative limit. [Refinement argument and its hypotheses](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/LANDFALL-LEAN-PLAN.md?plain=1#L79-L87)

## Recorded experiment on sharing charges across layers

In SlideRule’s width-five, depth-four sweep, read the two rows with exponent column `1/2`. In `opt_err_ld` (layer-dependent charges) the geometric and uniform partitions give approximately $0.01025$ and $0.01206$. In `opt_err_li` (shared charges) the same rows give $0.02308$ and $0.02200$. The ordering reverses with the permitted weighting. These are measured errors in that sweep. Its fitted machine and objective are part of the comparison. [Geometric row](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/experiments/wall/results/joined_layer_modes.csv?plain=1#L19) · [Uniform row](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/experiments/wall/results/joined_layer_modes.csv?plain=1#L97) · [Experiment register, K1](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/experiments/EXPERIMENTS.md?plain=1#L96-L108)

## Historical build order

The numbered outline guided the completed research pass. Its original “prove” and “if the owner selects” items record choices the owner faced at the time. The checked inventory is in this checkout. The longer pass-by-pass assessments, tables and unselected proposals remain available at the research checkpoint. [Original six-part outline](https://github.com/Protonk/landfall/blob/47028fad22eecb1d7d447053317af2d8a8a92a68/LANDFALL-LEAN-PLAN.md) · [Checkpoint assessment](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/LANDFALL-LEAN-PLAN.md) · [Current declaration inventory](formal/Audit.lean)

- **§§1–3.** The selected route used the native reader, four probes and an ordered partition. The source-repair notes and conductor-eight algebra were companion paper comparisons. The original sketch gives their hypotheses, including the allowed bilinear operations. [Four-address audit route](AUDIT-HANDOFF.md#which-observer-selects-the-exponential-partition) · [Archived source and algebra proposals](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/LANDFALL-LEAN-PLAN.md?plain=1#L329-L366)
- **§§4–5.** The selected route moved the cut from Alice’s readable state to Dido’s retained endpoints and then to the words available at the join. The original halt-interval test, change-of-bit-order example and proposed finite duality have their paper calculations in the checkpoint. In particular, the proposed generalization lets Alice choose a collection of readers and their bit orders. It still owes a witness for each allowed collection. [Chronological and release controls](AUDIT-HANDOFF.md#who-supplies-the-mark-at-the-splice) · [Archived calculations and general problem](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/LANDFALL-LEAN-PLAN.md?plain=1#L368-L398)

The following entries locate the other completed experiments in the historical sequence. Each link opens the declaration for the named observer.

| Audit topic | Entry points |
| --- | --- |
| Eve’s reply at two delivery times, and the rational-charge boundary | [Landfall.Eve.early_exact](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Carry.lean#L124) · [Landfall.Eve.late_optimum](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Carry.lean#L152) · [Landfall.Eve.rational_fit_iff](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/RationalCharges.lean#L39) |
| A wrong cut at one precision, one fixed real cut at every precision, and the sign-name control | [Landfall.Eve.wrong_at_each_precision](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Stopping.lean#L109) · [Landfall.Eve.fixed_cut_iff](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Stopping.lean#L172) · [Landfall.SurrealCut.fixed_wrong_sign_name](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/SurrealCut.lean#L225) |
| Reading the previous quotient and reconstructing the full address | [Landfall.Division.delayed_exact](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Division.lean#L90) · [Landfall.Division.reassembly](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Division.lean#L206) |
| The error at the last bit when the reading before an incoming 1 binds | [Landfall.LastBit.overwrite_optimum](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/LastBit.lean#L169) · [Landfall.Voyage.final_only_exact](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Voyage.lean#L74) · [Landfall.Voyage.binding_common_iff](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Voyage.lean#L103) |
| Reading an absolute origin and perturbing the mark in an ordered field extension | [Landfall.PulseControls.origin_words](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/PulseControls.lean#L37) · [Landfall.SurrealCut.infinitesimal_square](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/SurrealCut.lean#L233) · [Landfall.PulseControls.infinitesimal_carries](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/PulseControls.lean#L105) |
| Choosing a weighting offline, using an installed gate and registering a peg | [Landfall.PulseHorizon.weighting_iff](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/PulseHorizon.lean#L62) · [Landfall.Release.installed_sound_iff](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Release.lean#L167) · [Landfall.Registered.registered_iff](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Registered.lean#L88) |
| The outer-cylinder reader’s release language under two cylinder weights | [Landfall.Navigator.release_language](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Navigator.lean#L97) · [Landfall.ReleaseMass.fair_kraft_mass](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/ReleaseMass.lean#L92) · [Landfall.ReleaseMass.rooted_cylinder_mass](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/ReleaseMass.lean#L98) |

## 6. Bring the rooted chase back to the tiling

### What the ticket carries

Alice reads six child choices starting from a specified parent. Her one-bit register saves the choice at depth one. When the bit at depth six arrives, it replaces the saved bit with the verdict on $E=\{b_1=b_6\}$. The two marks are the initial endpoints of the edges this path enters at those depths. The record `TurnedMarks.VerdictRecord`, the ticket of this section, passes the run identifier and that verdict to the receiver. After the run the verdict is true if the two choices agree and false if they differ. [Register update](formal/Arithmetic/TwoOrders.lean#L120) · [TurnedMarks.VerdictRecord](formal/Arithmetic/TurnedMarks.lean#L52) · [TurnedMarks.fromRegister](formal/Arithmetic/TurnedMarks.lean#L56)

Eve supplies the sampling law. Under $P$ a fair coin selects address $0$ or $53$, and $E$ holds on both runs. Under $Q$ it selects $5$ or $48$, and $E$ fails on both. Forwarding a ticket preserves the verdict for its run. To preserve the probability across a finite population, match all run identifiers by a bijection and give each matched run its original weight. [Four histories and their measurements](AUDIT-HANDOFF.md#two-reading-orders-on-four-histories) · [Sampling and observation in the ensemble memo](https://github.com/Protonk/benford/blob/d01812ad2e36d0c5cd6ec07fcdd8e171423e2f94/memos/synthesis/substrate/THE-ENSEMBLE.md#ensemble-observation-and-amalgamation)

### Turn the preferred end from infinity to zero

**Geometric argument on paper.** Take a binary tiling $T$ in the upper half-plane with preferred end $\infty$ and root interval $[0,1)$ at height 1. In the rooted dyadic patch, the depth-$d$ edge indexed by $k$ runs from $k2^{-d}+i2^{-d}$ to $(k+1)2^{-d}+i2^{-d}$ in increasing horizontal order. Use the initial endpoint $m_{d,k}=2^{-d}(k+i)$ as its mark. The half-open convention assigns a shared endpoint to the edge beginning there. A child of $k$ has index $2k+b$, so its parity records the bit. These are the manuscript’s dyadic descent addresses. [Published *Landfall*, §0 and §3](https://adampunk.com/documents/landfall.pdf#page=2) · [Pinned description of the tiling and its preferred end](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md?plain=1#L98-L106)

Apply $g(z)=-1/z$, the determinant-one matrix with rows $(0,-1)$ and $(1,0)$. It fixes $i$ and sends $\infty$ to $0$. The experiment supplies this change of frame. The native moves $z\mapsto 2z$ and $z\mapsto z+1$, their compositions and their inverses all fix $\infty$. In the image tiling $gT$, a horizontal horocycle $y=h$ becomes the circle $u^2+(t-1/(2h))^2=1/(4h^2)$ tangent at $0$, where $w=u+it=g(z)$. The turn takes each parent, its two children and each marked endpoint to their images. Left and right at the image parent follow the original edge orientation. [Native affine moves in *Landfall*, §2](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md?plain=1#L76-L82) · [Earlier proposal for a change of direction](https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/LANDFALL-LEAN-PLAN.md#6-bring-the-rooted-chase-back-to-the-tiling)

**Checked decoder.** For $z=x+iy$ with $y>0$, the turned point has $t>0$ and $-u/t=x/y$. At $g(m_{d,k})$ this reads $k$ exactly. At depth $d\ge1$ its parity gives the left or right choice from the parent at depth $d-1$. On run $53$ the depth-one mark moves to $-1+i$ and the depth-six mark to $64(-53+i)/2810$. The indices 1 and 53 are both odd. Comparing the two parities from the same run with this root gives exactly the verdict on its ticket, for every six-bit address. [TurnedMarks.turn_coordinate](formal/Arithmetic/TurnedMarks.lean#L14) · [TurnedMarks.turn_mark_index](formal/Arithmetic/TurnedMarks.lean#L25) · [TurnedMarks.readBit_turnedMark](formal/Arithmetic/TurnedMarks.lean#L38) · [TurnedMarks.fromRegister_eq_compareMarks](formal/Arithmetic/TurnedMarks.lean#L60)

### Which event probability survives the turn?

**With the ticket.** Give run $s$ weight $p_s\ge0$, with total weight one. If the receiver gets its ticket at index $h(s)$ under a bijection $h$ and $p'_{h(s)}=p_s$, the probability of $E$ in either frame is $\sum_s p_s\,\mathbf 1_E(s)$. The ticket carries one verdict per identifier. Given the root and the two turned marks from that run, the receiver can also check the verdict geometrically. The resulting probabilities are one for $P$ and zero for $Q$. [TurnedMarks.matched_probability](formal/Arithmetic/TurnedMarks.lean#L66) · [TurnedMarks.rereads_event](formal/Arithmetic/TurnedMarks.lean#L48) · [TurnedMarks.turned_probabilities](formal/Arithmetic/TurnedMarks.lean#L78)

**With separate wire reports.** Suppose the only data from the runs are the frequencies of 0 and 1 on each wire. The frame and the rule reading a bit from a turned mark are known. The mark coordinates and the pairing of the two bits by run are withheld. Under $P$ the two wires carry $00$ or $11$, and under $Q$ they carry $01$ or $10$. Each wire is fair after the turn in both cases. These separate observations admit probabilities one and zero for $E$. The two bits from an identified run would decide $E$ on that run. [TurnedMarks.wireReport](formal/Arithmetic/TurnedMarks.lean#L83) · [TurnedMarks.same_wire_reports](formal/Arithmetic/TurnedMarks.lean#L86) · [TurnedMarks.wire_reports_insufficient](formal/Arithmetic/TurnedMarks.lean#L91)

**Full-law control for a specified root, on paper.** Let $G$ apply $g$ to a rooted path and both marks. For a supplied joint law $\mu$ on these paths, $G^{-1}E_{gT}=E_T$, so $(G_*\mu)(E_{gT})=\mu(E_T)$. The pair $\mu,G_*\mu$ satisfies the probability comparison with a law indexed by each root. The matched-ticket proof specifies which runs and weights correspond. For fresh draws at the new root, agreement still requires evidence about the sampling law. [Checked event on both frames](formal/Arithmetic/TurnedMarks.lean#L48) · [Remaining sampling question](OPEN-QUESTIONS.md#the-rule-for-eves-fresh-draw)

### Which parent names the child entered at depth one?

Translate the departure tiling by $T_a(z)=z+a$, for $a=0$ or $1/2$, then apply $g(z)=-1/z$. Both translated tilings turn towards zero. In each chart, $m_a(d,k)=a+2^{-d}(k+i)$ marks the edge entered at depth $d$, with $k$ the prefix address relative to its departure. Here Alice sees only the exact turned marks from one run, labelled by depths one and six. The departure parent is unknown to her. [Translated mark](formal/Arithmetic/Departure.lean#L12) · [Original frame at zero translation](formal/Arithmetic/Departure.lean#L24)

At depth one, $[1/2,1)$ is the right child of $[0,1)$ and the left child of $[1/2,3/2)$. Eve enters that shared edge, makes four independent fair child choices encoding $U$ from 0 to 15, then takes the right child of the parent just reached. The address recursion gives $j=2(16b_1+U)+1$, hence $33+2U$ from the first departure and $1+2U$ from the second. The depth-six bit is 1 in both. The half-unit translation adds $32/64$ to the second chart’s final mark. For $U=10$ the two words have addresses 53 and 21. Their mark pairs agree exactly, and their bits at depths one and six agree only at address 53. [Departure.children_bijective](formal/Arithmetic/Departure.lean#L86) · [Departure.fresh_bits](formal/Arithmetic/Departure.lean#L98) · [Departure.fresh_addresses](formal/Arithmetic/Departure.lean#L104) · [Departure.fresh_pairs](formal/Arithmetic/Departure.lean#L111) · [Departure.fresh_events](formal/Arithmetic/Departure.lean#L120)

The resulting law on exact observations in **either** frame is

$$
\frac1{16}\sum_{u=0}^{15}
\delta_{\left(g((1+i)/2),\,g((33+2u+i)/64)\right)} .
$$

The equality holds on every set of ordered pairs. Matching the value of $U$ in the two charts proves equality in law. Independent fresh draws give identical pairs on 16 of the 256 outcomes. Yet $E$ has probability one from $[0,1)$ and zero from $[1/2,3/2)$. The same physical edge counts as a different child when its departure parent changes. [Departure.same_joint_law](formal/Arithmetic/Departure.lean#L130) · [Departure.independent_agreement](formal/Arithmetic/Departure.lean#L145) · [Departure.joint_law_insufficient](formal/Arithmetic/Departure.lean#L156)

One observation at departure resolves this ambiguity. Put $\rho(w)=-\Re(w)/\Im(w)$. At the turned initial endpoint $w_0=g(a+i)$, $\rho(w_0)=a$. Alice retains $r=\mathbf 1_{\{\rho(w_0)>0\}}$ and discards $w_0$. At depth $d$ the mark reads $\rho(w)=2^d a+k$. Since $a=r/2$ in these two charts, Alice recovers the full six-bit address as $j=\rho(w_6)-32r$ and can compare $b_1$ with $b_6$. Every sufficient record must distinguish the two departure endpoints because runs 53 and 21 give the same later marks. One bit suffices for every address from these two parents. [Departure.chart_coordinate](formal/Arithmetic/Departure.lean#L30) · [Departure.relative_index](formal/Arithmetic/Departure.lean#L41) · [Departure.known_root_address](formal/Arithmetic/Departure.lean#L48) · [Departure.departure_coordinate](formal/Arithmetic/Departure.lean#L168) · [Departure.departureBit_verdict](formal/Arithmetic/Departure.lean#L178) · [Departure.must_distinguish](formal/Arithmetic/Departure.lean#L184)

### What the two depths determine at every translation

Let $a$ range over $\mathbb R$ in the same translated tilings and keep the turn $g(z)=-1/z$. Alice sees the two turned initial endpoints on the path of one run and knows which was reached at depth $1$ and which at depth $n\ge2$. Write $H=2^{n-1}$, $b\in\{0,1\}$ for the child choice at the departure parent, and $s$ for the index of the remaining $n-1$ choices. The relative indices of the two actual prefixes are $b$ and $j=Hb+s$. Applying $\rho(w)=-\Re(w)/\Im(w)$ to the turned endpoints gives

$$
p=2a+b,\qquad q=2^n a+j,\qquad q-Hp=s .
$$

The difference $q-Hp$ decodes the suffix. Conversely, changing $(a,H+s)$ to $(a+1/2,s)$ leaves both pre-turn coordinates fixed. At depth one the real part is $a+1/2$ on both paths. At depth $n$ it is $a+(H+s)/2^n=a+1/2+s/2^n$. The heights are $1/2$ and $2^{-n}$, so the ordered complex points agree after $g$. For a realized pair, choosing $b=0$ or $1$ fixes $a=(p-b)/2$ and $j=Hb+s$. These are all its possible departures and addresses. [Actual prefixes](formal/Arithmetic/Suffix.lean#L36) · [Coordinate equations](formal/Arithmetic/Suffix.lean#L60) · [Cancellation](formal/Arithmetic/Suffix.lean#L65) · [Equality of physical marks](formal/Arithmetic/Suffix.lean#L80) · [Both offset-address pairs](formal/Arithmetic/Suffix.lean#L90)

One rule can decide an address event $T$ from the marks at every departure exactly when $T(s)=T(H+s)$ for every $0\le s<H$. In that case, evaluate $T$ on the decoded suffix. Two finite sampling laws agreeing on the mark pairs give the same probability for $T$, even if the root varies across runs. If the two values of $T$ differ for some suffix, the point masses on its two colliding runs give identical mark laws and opposite answers. [Criterion and six-bit examples](formal/Arithmetic/Suffix.lean#L112) · [Finite-law implication](formal/Arithmetic/Suffix.lean#L159) · [Converse witnesses](formal/Arithmetic/Suffix.lean#L167)

### The worst-case error from two marks

Use the existing correction $F_n(j)=\log_2(1+j/2^n)-j/2^n$. At $t=s/2^n$ the upper-address target minus the lower-address target is

$$
G(t)=\log_2\!\frac{3/2+t}{1+t}-\frac12 .
$$

The ratio inside the logarithm is $1+1/(2(1+t))$, strictly decreasing on $[0,1/2]$. Its endpoint values are $3/2$ and $4/3$, whose product is $2$. Hence $G(1/2)=-G(0)$ and $G(0)=\log_2(3/2)-1/2=\tfrac12\log_2(9/8)$. The endpoint $1/2$ bounds the grid, and $s=0$ realizes the full gap at every depth. Reporting the midpoint of the two possible corrections gives an error of at most half this gap on either run. [Signed gap](formal/Arithmetic/SuffixResidual.lean#L20) · [Strict decrease](formal/Arithmetic/SuffixResidual.lean#L34) · [Endpoint values](formal/Arithmetic/SuffixResidual.lean#L48) · [Midpoint correction and its error bound](formal/Arithmetic/SuffixResidual.lean#L85)

Address zero at offset $a$ gives exactly the same two marks as address $H$ at $a-1/2$. At $x=1$ the affine approximation $x-1$ is exact. At $x=3/2$ its error is the vertical gap between the logarithm and its chord from $(1,0)$ to $(2,1)$. The two required corrections are $0$ and $2C$, where $C=\tfrac14\log_2(9/8)>0$. Only their midpoint lies within $C$ of both. **Seeing only those two marks, Alice must report $+C$ even on the run where she was already right** to attain the sharp worst-case error. The six-bit register experiment lets her accumulate charges from the layer, residue, held quotient bit and incoming bit. With the quotient held on ticks three and five, its sharp worst-case error and forced correction at the origin are $\tfrac14\log_2(781/760)$. [Origin targets](formal/Arithmetic/SuffixResidual.lean#L100) · [Sharp tolerance](formal/Arithmetic/SuffixResidual.lean#L116) · [Forced origin at every offset](formal/Arithmetic/SuffixResidual.lean#L123) · [Chord identity](formal/Arithmetic/SuffixResidual.lean#L59) · [Register observer and optimum](AUDIT-HANDOFF.md#the-six-bit-register-at-the-origin)

### Earning the departure parity

Before descending from the departure parent, Alice can inspect $w_0=g(a+i)$. She computes $\rho(w_0)=a$, retains the parity of the integer floor $\lfloor2a\rfloor$, and discards the coordinate. Later $\lfloor p\rfloor=\lfloor2a\rfloor+b$. Equal parities identify the left child of the departure parent and opposite parities its right child, including for negative offsets. Together with $s=q-Hp$, the recovered bit gives the whole relative address and the exact logarithmic correction. A shift by $1/2$ adds one to $\lfloor2a\rfloor$. Every sufficient departure record must distinguish $a$ from $a+1/2$, and this one bit separates the two candidates for each realized pair. [Observed coordinate](formal/Arithmetic/Suffix.lean#L182) · [Parity flips under translation](formal/Arithmetic/Suffix.lean#L197) · [Integer floor and decoder](formal/Arithmetic/Suffix.lean#L201) · [Necessity](formal/Arithmetic/Suffix.lean#L214) · [Exact correction](formal/Arithmetic/SuffixResidual.lean#L128)

On one run the saved bit restores the truth value of every address event, including $b_1=b_6$. Across finite samples, equality of the joint law of departure parity and the two marks from its own run forces agreement on every address-event probability. Establishing that equality is a sampling hypothesis for these horizontally translated rooted tilings, this turn and these known depths. [Probabilities with the saved bit](formal/Arithmetic/Suffix.lean#L221)

**Implication still owed.** To invoke Bowen one would need to derive from an allowed computation a single probability measure on the specified binary hyperbolic tiling space that every element of $\mathrm{PSL}_2(\mathbb R)$ preserves. An equivariant rule assigning a different measure to each root still leaves a root to choose. The intended arithmetic application would also need a map from a hypothetical algebraic relation to a collision of legal machine states with separated required continuations. Those are the missing constructions. [Original use of Bowen, §2.1 and §2.3.1](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md?plain=1#L150-L158) · [Arithmetic question](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/reckoning/ETAK.md)

### A registered half-circle

Fix the grid before sampling. At depth $d\ge2$ one turn has $2N=2^d$ cells, and phase $z$ lands in cell $k=\lfloor 2N\,\operatorname{fract}(z)\rfloor$. Registration adds the supplied peg index to $k$ modulo $2N$, so a peg is a stored shift of the grid by a whole number of cells. The first pulse is 1 on the upper half. For the $N$ consecutive cells beginning at a supplied index $j$, use peg $(N-j)\bmod 2N$. It takes $j$ to $N$, the next $N-1$ cells to the rest of the upper half, and $j+N$ to zero. This includes windows crossing zero and phases on a cell’s left boundary. [Registered read from an ordinary word](formal/Arithmetic/Registered.lean#L153) · [Half-open cell](formal/Arithmetic/WindowLaw.lean#L27) · [Peg and forward window](formal/Arithmetic/WindowLaw.lean#L60)

Write $H_j$ for this half-circle event and $h_\mu(j)$ for its probability, where $\mu_k$ sums the weights of all runs landing in cell $k$. Moving the start by one drops $j$ and adds $j+N$. Opposite windows partition the grid, so

$$
h_\mu(j)-h_\mu(j+1)=\mu_j-\mu_{j+N},\qquad h_\mu(j)+h_\mu(j+N)=1.
$$

Agreement on the half-circle probabilities gives agreement on each antipodal difference. Conversely, if $\mu_j-\nu_j=\mu_{j+N}-\nu_{j+N}$ everywhere, the adjacent equations make $h_\mu-h_\nu$ constant around the cycle. The sum of that constant at opposite pegs is $1-1=0$, so it vanishes. This describes what separate yes probabilities determine about a population. For an individual phase, the vector of answers at every peg identifies its cell. [Adjacent windows](formal/Arithmetic/WindowLaw.lean#L155) · [Opposite windows](formal/Arithmetic/WindowLaw.lean#L161) · [Normalization and the converse](formal/Arithmetic/WindowLaw.lean#L179) · [Individual separation](formal/Arithmetic/Registered.lean#L90)

### Two tests on one released phase

The receiver registers at the peg for $H_j$, retains its Boolean answer, then tests $H_{j+1}$ on the same released phase. This takes one retained Boolean and a second reading of that phase. Yes followed by no means the phase was in the one cell lost from the window, $j$. Its probability sums the weights of all runs that land there. In the general experiment the inputs are the two finite sources, their sampling weights and the whole family of adjacent peg pairs. The sources agree on every such probability exactly when their cell laws agree on every subset of the grid. [Bound event](formal/Arithmetic/WindowLaw.lean#L130) · [Probability of a cell](formal/Arithmetic/WindowLaw.lean#L233) · [All sets of cells](formal/Arithmetic/WindowLaw.lean#L253)

At depth two, draw uniformly from $\{0,2\}$ for one population and $\{1,3\}$ for the other, using each cell’s left endpoint as its phase. Every length-two window contains one cell from each support. Testing $H_0$ and then $H_1$ on independent draws gives yes followed by no with probability $(1/2)(1/2)=1/4$ under either law. Testing both on the same draw gives probability $1/2$ on the first population and $0$ on the second. [Cell masses](formal/Arithmetic/CellTests.lean#L14) · [Single-peg probabilities](formal/Arithmetic/CellTests.lean#L20) · [Product sample](formal/Arithmetic/CellTests.lean#L27) · [Bound sample](formal/Arithmetic/CellTests.lean#L33)

### Testing cell four with the two earned pegs

Two calibration runs use the installed held-register release. On $B$, the ordinary eight-pulse word has address 4, so counting back from the half-turn gives $128-4=124$. On $A$ the address is 5 and the peg is $128-5=123$. These are the pegs for $H_4$ and $H_5$ at depth eight. The receiver tests a later release at 124 and then at 123. On a new $B$ the answers are yes and no, identifying cell four. On a new $A$ both are yes. The installed segment and its native reference give the same answers in each case. [Calibration words and pegs](formal/Arithmetic/Splice.lean#L52) · [Calibrated peg pair](formal/Arithmetic/CellTests.lean#L54) · [Later installed and native readings](formal/Arithmetic/CellTests.lean#L91)

At release the receiver gets the measured difference and its promised horizon $h$, nine on $B$ and ten on $A$. Dido keeps the endpoint readings. The two ways to test the later release require different access to it. [Release output](formal/Arithmetic/Release.lean#L34) · [Named releases](formal/Arithmetic/Splice.lean#L36)

| Test | Inputs and operations |
| --- | --- |
| One ordinary run of the clock | Keep the two calibrated peg indices. Check $8\le h$, take eight ordinary pulses once, and retain their word or its address $k$. For each peg $t$ test $(k+t)\bmod 256\ge128$. The segment can be discarded once the word is read, and the word after both tests. |
| Two registered readings | Keep the two peg indices and the released segment. Initialize at its original phase with 124, retain the Boolean, then initialize at that same phase with 123. This requires permission to retain the segment and reset or reread it. |

The horizon certifies the precision of the ordinary observation. Keeping that finite word suffices to compute both answers. Reinitializing the segment requires separate access. These calibrations earn the two pegs for cell four. To recover the whole finite law by adjacent tests, the experiment supplies the peg pair for every cell. [One-word and two-read agreement](formal/Arithmetic/WindowLaw.lean#L136) · [Horizon check](formal/Arithmetic/CellTests.lean#L76) · [Test on the named releases](formal/Arithmetic/CellTests.lean#L100) · [Cell-law criterion](formal/Arithmetic/WindowLaw.lean#L253)

### What a designated clock pulse measures

The receiver calibrates on $B$ and $A$ to earn 124 and 123. On a later release with a horizon of at least eight, it registers once at the start and publishes one designated pulse. For ordinary address $K$, the registered word is the eight-bit expansion of $(K+p)\bmod256$. Adding 124 leaves the low two bits unchanged. Adding 123 subtracts one modulo four, so pulse seven at 123 reports whether the last two ordinary bits agree. The horizons of the named releases, nine and ten pulses, cover the eight-pulse read, and the installed segments give the same word as their native references. [Earned pegs](formal/Arithmetic/CellTests.lean#L54) · [Registered word](formal/Arithmetic/ClockReports.lean#L16) · [Three pulse identities](formal/Arithmetic/ClockReports.lean#L33) · [Horizon-checked publication](formal/Arithmetic/ClockReports.lean#L44)

Let $x,y$ be the probabilities of a 1 on pulses seven and eight at 124, and let $c$ be the probability of a 1 on pulse seven at 123. The four joint probabilities of the ordinary endings $00,01,10,11$, respectively, are

$$
\frac12(1-x-y+c,\quad 1-x+y-c,\quad 1+x-y-c,\quad x+y+c-1).
$$

Each probability can be measured on fresh draws under the same starting law. For the uniform control populations on $\{1,6\}$ and $\{2,5\}$, all eight pulses at 124 have probability $1/2$ of a 1. At 123 the seventh pulse always gives zero and each of the other seven is fair in both populations. Yet the three-bit ending $001$ has probability $1/2$ for the first population and $0$ for the second. [Joint mass reconstruction](formal/Arithmetic/ClockReports.lean#L58) · [All sixteen pulse probabilities](formal/Arithmetic/ClockReports.lean#L88) · [Three-bit witness](formal/Arithmetic/ClockReports.lean#L101)

### The same fold in the clock and the tiling

At depth $d$, put $N=2^{d-1}$. An ordinary tick emits the leading bit of $K$ and leaves $K\bmod N$ at the coarser depth. Coarse cell $j$ thus has mass $S_j=\mu_j+\mu_{j+N}$. Adjacent half-circle probabilities at the fine depth give $D_j=\mu_j-\mu_{j+N}$. The two fine masses are $(S_j+D_j)/2$ and $(S_j-D_j)/2$. Starting from the known one-cell total and working back through the levels recovers the whole finite law. This experiment supplies **every grid peg at each remaining depth** $\ell\ge1$, including $p=(2^{\ell-1}-j)\bmod 2^\ell$ for the half-circle starting at $j$. With a depth-$d$ release, the receiver registers once using the same numerator $p$ on the original grid and publishes pulse $d-\ell+1$. Each probability refers to the same starting law. [Sum under doubling](formal/Arithmetic/ClockFold.lean#L88) · [One-step reconstruction](formal/Arithmetic/ClockFold.lean#L99) · [All successive levels](formal/Arithmetic/ClockFold.lean#L117) · [One initial registration](formal/Arithmetic/ClockFold.lean#L65)

On a path in the tiling, each ordinary pulse selects the next child. Alice retains the two turned endpoints visited on this run, at known depths one and $d$. Their coordinate readings $p,q$ give $q-2^{d-1}p=K\bmod 2^{d-1}$. For $z=\log_2 x$ with $1\le x<2$, the ordinary word is also the squaring-clock word of $x$. Thus the same suffix survives an ordinary clock advance and can be read from the two marks left by its path. The event $b_1=b_6$ still depends on the departure parent. In the two translated charts it has probabilities one and zero for the same law on mark pairs. Departure parity recovers the relative address on a run. Across runs, agreement on the joint law of parity and marks suffices for all address-event probabilities. [Walk using the actual prefixes](formal/Arithmetic/ClockFold.lean#L147) · [Turned coordinate and suffix](formal/Arithmetic/ClockFold.lean#L154) · [Logarithmic address](formal/Arithmetic/ClockFold.lean#L163) · [Sampler as a pulse-driven walk](formal/Arithmetic/FreshDraw.lean#L76) · [Control at the departure parent](formal/Arithmetic/FreshDraw.lean#L302) · [Probabilities with departure parity](formal/Arithmetic/Suffix.lean#L221)

### Before Eve draws

At the turned root Alice can identify the oriented image of the shared edge over $[1/2,1)$ at height $1/2$. Its endpoints are $g((1+i)/2)=-1+i$ and $g(1+i/2)=-4/5+2i/5$. If the mark at the current parent reads $\rho=-\Re(w)/\Im(w)$, its left child reads $2\rho$ and its right child $2\rho+1$. Eve enters that image edge, makes four child choices encoding $U$ most significant bit first, then takes the right child of the parent reached. The folded address is $2U+1$. Cell one is reached exactly when all four choices were left. [Shared edge in both charts](formal/Arithmetic/FreshDraw.lean#L13) · [Construction of the image child](formal/Arithmetic/FreshDraw.lean#L22) · [Order at the parent](formal/Arithmetic/FreshDraw.lean#L31) · [Local descent matches the transported marks](formal/Arithmetic/FreshDraw.lean#L54)

Two procedures show the same turned edge and child order, the same sixteen attainable suffixes and four individually fair choices. One uses four independent fair bits. In the other, an independent hidden fair coin tells Eve whether to copy the first of the four choices into the second or use a fresh fair bit there. The first, third and fourth of the four choices still use fresh fair bits. The two laws differ at the parent reached after a left at the first of them. [Seed operations](formal/Arithmetic/FreshDraw.lean#L97) · [Word probabilities](formal/Arithmetic/FreshDraw.lean#L116) · [Identical observations before the draw](formal/Arithmetic/FreshDraw.lean#L292)

| Selection rule | Probability of a left at the second choice given a left at the first | Probability of folded cell one |
| --- | ---: | ---: |
| Four independent fair choices | $1/2$ | $(1/2)^4=1/16$ |
| Copy the first choice or draw afresh for the second | $1/2+(1/2)(1/2)=3/4$ | $(1/2)(3/4)(1/2)(1/2)=3/32$ |

For these two specified samplers, `FreshDraw.samplers_govern` proves the conditional rule at every parent by counting the 32 equally likely seeds. Under the copy-or-fresh rule each four-bit word beginning with equal bits has probability $3/32$, and each word beginning with unequal bits has probability $1/32$. The probability of cell one is the product of the four conditional left probabilities along its path. The common observations before the draw admit both products. [Sampler follows its rule](formal/Arithmetic/FreshDraw.lean#L225) · [Conditional on the first choice](formal/Arithmetic/FreshDraw.lean#L246) · [Four path factors](formal/Arithmetic/FreshDraw.lean#L187) · [Cell-one probabilities](formal/Arithmetic/FreshDraw.lean#L151) · [Obstruction from the common observations](formal/Arithmetic/FreshDraw.lean#L295)

For an arbitrary finite source, `Governs` says that the root has weight one and each child’s weight equals its parent’s weight times the specified conditional probability. `FreshDraw.ruleProbability_sound` takes this relation as a **hypothesis**. If the same conditional rule governs every reachable parent in both frames, every folded-cell event has the same probability. In particular, `transport_from_rule` applies this hypothesis to the fair rule and the original sixteen-outcome sampler. The two fresh draws may be independent. [FreshDraw.Governs](formal/Arithmetic/FreshDraw.lean#L174) · [FreshDraw.ruleProbability_sound](formal/Arithmetic/FreshDraw.lean#L207) · [FreshDraw.transport_from_rule](formal/Arithmetic/FreshDraw.lean#L259)

After the draw the receiver gets the two exact turned marks from this run, at depths one and six. Reading $q-32p=2U+1$ decides whether the path reached cell one under either rule. For this one event, the four conditional probabilities along the all-left path suffice before the draw. [Readout on the local path](formal/Arithmetic/FreshDraw.lean#L69) · [The live question](OPEN-QUESTIONS.md#the-rule-for-eves-fresh-draw)

**What evidence available before the draw establishes which conditional rule Eve will actually follow?**

### One logarithmic rule at two departures

Fix $P_a=[a,a+1)$ for $a=0,1/2$, the shared interval $J=[1/2,1)$ and its left half $I=[1/2,3/4)$. Use $M_a([u,v))=\log_2((1+v-a)/(1+u-a))$ throughout. Each departure has total mass one. If $p$ is the one-bit word entering $J$, `ReleaseMass.rooted p` gives $M_a(J)$ and `ReleaseMass.rooted (p ++ [false])` gives $M_a(I)$. This follows from the ratio of the cylinder’s endpoint coordinates in the definition of `rooted`. The earlier `rooted_cylinder_mass` sums a prefix-free family of completed words. [Rooted intervals and their values](formal/Arithmetic/DepartureMass.lean#L18) · [Earlier summation](formal/Arithmetic/ReleaseMass.lean#L98)

| Departure | Position of $J$ in its parent | $M_a(I)$ | $M_a(J)$ | $q_a=M_a(I)/M_a(J)$ |
| --- | --- | --- | --- | --- |
| $[0,1)$ | Second half, $p=[\mathtt{true}]$ | $\log_2(7/6)$ | $\log_2(4/3)$ | $\ln(7/6)/\ln(4/3)$ |
| $[1/2,3/2)$ | First half, $p=[\mathtt{false}]$ | $\log_2(5/4)$ | $\log_2(3/2)$ | $\ln(5/4)/\ln(3/2)$ |

**The exact separator is $q_0<6/11<q_{1/2}$.** Both denominators are positive. Monotonicity of $\log_2$ reduces the comparison to $(7/6)^{11}<(4/3)^6$ and $(3/2)^6<(5/4)^{11}$. Multiplication by $6^{11}$ and $4^{11}$, respectively, gives

$$
7^{11}=1\,977\,326\,743 < 2^{23}3^5=2\,038\,431\,744,
\qquad
2^{16}3^6=47\,775\,744 < 5^{11}=48\,828\,125.
$$

Lean checks the power inequalities by exact arithmetic. Ordinary length gives $|I|/|J|=(1/4)/(1/2)=1/2$ at both departures. [Ordinary-length control](formal/Arithmetic/DepartureMass.lean#L32) · [Logarithmic shares and strict bounds](formal/Arithmetic/DepartureMass.lean#L38)

Alice can query **every oriented edge below and including $J$**. A query $(n,k)$ specifies relative depth $n$ and local index $0\le k<2^n$. It returns both exact turned endpoints at absolute depth $n+1$. The children in order have indices $2k,2k+1$ at the next level. Before turning, the chart indices $2^n+k$ and $k$ give the same point $1/2+k/2^{n+1}+i/2^{n+1}$. Replacing $k$ by $k+1$ gives the terminal endpoint. The child construction and descent from the shared turned edge agree with this table for every finite path. [All-depth endpoint identity](formal/Arithmetic/DepartureMass.lean#L68) · [Geometry and ordered descent](formal/Arithmetic/DepartureMass.lean#L90)

The observation withholds the attachment to the parent of $J$, ancestor tiles, exterior neighbours, root-relative labels, departure records, mass labels and weighted samples. The two entire tables agree before the turn and still agree after it, so even an adaptive choice of the next descendant gets the same answer. A finite neighbourhood that reaches above $J$ can see more. No function of the table can return both required shares. Every sufficient additional record must distinguish the two cases. Looking at an incident part of the parent is an extra inspection, even at the boundary of $J$. The parent’s turned initial endpoint is $i$ or $-2/5+4i/5$. The reading $-\Re(w)/\Im(w)$ is $0$ or $1/2$, so one Boolean selects the appropriate entry in a supplied table of the two exact shares. This is a mathematical selection. Generating those constants by permitted arithmetic would need its own construction. An exact native mass of $I$ would itself distinguish the departures after the name was erased. [Necessity and parent-bit control](formal/Arithmetic/DepartureMass.lean#L126) · [Parent coordinate](formal/Arithmetic/Departure.lean#L168) · [Native mass comparison](formal/Arithmetic/DepartureMass.lean#L150)

For the local descendant $K_{n,k}$, keep $a$ in the assignment $\nu_{a,n}(k)=M_a(K_{n,k})/M_a(J)$. Adjacent increments are differences of the same endpoint logarithms. They telescope to $M_a(J)$ across a level and add to the parent increment at every split. The normalized weights are positive and sum to one. The first vectors are $(q_0,1-q_0)$ and $(q_{1/2},1-q_{1/2})$. The event of drawing the turned left edge has probabilities $q_0$ and $q_{1/2}$ on the common geometric support. For each fixed departure, carrying the weight of each cell through the turn preserves every finite-level event probability. The matching of weights is an explicit hypothesis, as in the matched-ticket theorem. The earlier equal joint law used sixteen uniform outcomes. [Refinement and normalization](formal/Arithmetic/DepartureMass.lean#L161) · [Transport and the left-edge event](formal/Arithmetic/DepartureMass.lean#L194) · [Matched tickets](formal/Arithmetic/TurnedMarks.lean#L66) · [Uniform experiment](formal/Arithmetic/Departure.lean#L130)

The two readings at release bracket $I$ in the input interval. The promised horizon compares the pulse word of their measured difference with that of $M_a(I)$. At horizon two, the measured lengths $1/8$ and $3/8$ meet their respective promises. The existing splice takes the delivered lengths and adds them. Its inputs already contain the numerical information for that addition. Certifying pulses of the sum from words requires further evidence about their completions. [Release and merge controls](AUDIT-HANDOFF.md#measuring-at-two-departures) · [Sum certificate](formal/Arithmetic/Join.lean#L96)

The local question is whether catching Eve ever obliges Alice to discard *all* distinguishing information and later supply the original conditional share. The chase may let her carry what the receiver needs. A requirement to sample a child under its original law after erasing that law would need to follow from a legal move and its success criterion. Even if such a move exists, applying Bowen would still require a derivation from successful play to one probability on the space of **complete** binary tilings, invariant under **every** element of $\mathrm{PSL}_2(\mathbb R)$. Finite weighted events can be transported through the supplied turn, and scalars can be added, independently of that implication. [Owner question](OPEN-QUESTIONS.md#source-relative-normalization-after-release) · [Two doubts about the argument](ABYSSAL-DOUBTS.md)

### Reusing lengths from separate runs

Write $x=\log_2(7/6)$ for the native length on input `11` and $y=\log_2(5/4)$ for `01`. Install a single charge table before choosing the counts $m,n$. Take $m$ releases from separate executions on `11` and $n$ on `01`. The experiment adds the delivered lengths, even when the pieces occupy the same geometric interval. It uses neither unions of intervals nor a probability assumption about the runs. For deliveries $a,b$, the **experimental** success condition is

$$
R_{L,k}(a,b)\quad\Longleftrightarrow\quad
\forall m,n\in\mathbb N,\quad 1\le m+n\le L\ \Longrightarrow\
\operatorname{phaseWord}_k(ma+nb)=\operatorname{phaseWord}_k(mx+ny).
$$

Here the pulse reader takes the phase modulo one. `Splice.splice` returns `Option ℝ`. For three or more inputs, `sumReleases` extracts the lengths and returns just their sum, and `sum_runs` identifies that sum on the actual executions. The comparison with the native sum is a further test chosen for this experiment. [Reuse predicate and native sum](formal/Arithmetic/ReleaseReuse.lean#L14) · [Multiple releases](formal/Arithmetic/ReleaseReuse.lean#L172)

**Lean results.** The original table delivers $(1/8,3/8)$, individually sound at two pulses. Two `01` releases splice to $3/4$, with word `11`. The native sum $2y=\log_2(25/16)$ has word `10`, since $(25/16)^2>2$ and $(25/16)^4<8$. Keeping `latest` and its layer-one gate, charges $(-1/16,+1/16)$ on the two eligible transitions deliver $(3/16,5/16)$ and satisfy $R_{2,2}$ for every pair and singleton. With two `11` runs and one `01`, this table delivers $11/16$ (`10`). The native product $245/144$ gives `11`, with $245^4>8\cdot144^4$. Charges $(-1/32,+1/16)$ deliver $(7/32,10/32)$ and satisfy $R_{3,2}$. Both installations satisfy `Release.Sound` on the unrestricted source. [Actual deliveries and soundness](formal/Arithmetic/ReleaseReuse.lean#L136) · [Power certificates and failing splices](formal/Arithmetic/ReleaseReuse.lean#L194) · [All nine native words](AUDIT-HANDOFF.md#reuse-of-the-two-releases)

Among normalized common dyadic grids $(i/2^p,j/2^p)$, the least $p$ for $R_{2,2}$ is 4, with unique numerators $(3,5)$ at that precision. For $R_{3,2}$ it is 5, with unique numerators $(7,10)$. The kernel compares dyadic addresses with the native rational squaring reader for every admissible count. Every coarser grid embeds in the preceding, unsuccessful grid. These minima concern the two delivered values for the specified test. [Exhaustion and grid nesting](formal/Arithmetic/ReleaseReuse.lean#L85)

A receiver given only two words `01`, `01` admits the equal components $(1/4,1/4)$ and $(3/8,3/8)$. Their sums read `10` and `11`. Thus `Join.CanCertify` fails at two pulses even if equality of the two components is also known. Correctness of a particular installed table uses the relation between those deliveries and these two native sources. Certification from the words alone must cover every compatible real completion. [Equal witnesses and impossibility](formal/Arithmetic/ReleaseReuse.lean#L232) · [Earlier splice-precision experiment](formal/Arithmetic/SplicePrecision.lean#L77)

### Carrying the native ratio

**Lean results for an alternative input.** Give the receiver the exact ratio $r=(s+h)/s$ for $J=[u,u+h)$, where $s=1+u-a>0$ and $h>0$. Then $M_a(J)=\log_2 r$. At local coordinate $0\le t\le1$, the ratio for the initial piece is $(s+th)/s=1+t(r-1)$. Its share is $\ln(1+t(r-1))/\ln r$, with positive denominator. Differences between two such shares give the weight of the intervening cell. The half-cell ratios are $(1+r)/2$ and $2r/(1+r)$, whose product is $r$. Here the parent ratios $4/3,3/2$ give the respective left ratios $7/6,5/4$ in `interval_masses`. The exact ratio and local coordinate determine the mathematical law. Rational child updates alone do not evaluate the quotient of logarithms. [Initial share and half ratios](formal/Arithmetic/RatioRecord.lean#L9) · [Connection to the two departures](formal/Arithmetic/RatioRecord.lean#L62)

For root-relative address $0\le j<2^d$, the full-cell ratio is $(N+1)/N$ with $N=2^d+j$. Descending on bit $b$ sends $N$ to $2N+b$. The existing `Pulse.nativeRatio N` is the ratio of the **left half** of that cell. The full-cell record determines $N=1/(r-1)$ exactly. At depth $d$ the $2^d$ addresses have distinct ratios. The inequality $2^d\le N<2^{d+1}$ gives $d+1$ binary digits for $N$. Forgetting the departure name while carrying this exact number retains information acquired there, with growing precision. [Endpoint ratio, recovery and child update](formal/Arithmetic/RatioRecord.lean#L37)

A second receiver is explicitly given the exact rational ratios $r_1,r_2\in[1,2)$ of **two released pieces**. It multiplies them, divides the product by two if necessary to remove one whole turn, then runs the native squaring reader. `product_pulses` proves it obtains the pulses of $\log_2 r_1+\log_2 r_2$ at any finite horizon. Two `01` inputs give $25/16$ and `10`. The original release supplies measured lengths and horizons only. Its two $3/8$ lengths still add to $3/4$. The rational reader uses exact arithmetic on the extra inputs. [Reader, product and example](formal/Arithmetic/RatioRecord.lean#L96)

### Finite budgets and unbounded repetition

**Paper argument for finite budgets.** For every fixed $L,k\in\mathbb N$ there exist normalized dyadic deliveries $a,b$ satisfying $R_{L,k}$. Take $L'=\max(1,L)$ and $k'=\max(2,k)$ so that the single-release gate promise is covered too. For each of the finitely many choices $1\le m+n\le L'$, the native sum is

$$
z_{m,n}=\log_2\!\left(\frac{7^m5^n}{2^{m+2n}3^m}\right).
$$

If $z_{m,n}=\ell/2^{k'}$ for some integer $\ell$, raising the ratio to $2^{k'}$ gives $2^\ell$. The numerator retains a factor 7 when $m>0$ and a factor 5 otherwise. Neither can cancel. Each sum therefore has positive distance from the phase boundaries $2^{-k'}\mathbb Z$. Let $\delta>0$ be the minimum of those finitely many distances. Choose $p$ with $L'2^{-p}<\delta$ and round $x,y$ down to the grid of denominator $2^p$. Both lie in $(0,1)$ before rounding. Every sum moves by at most $L'2^{-p}$ and stays in its original cell. Install the resulting two deliveries with `install`. The table may depend on $L,k$ and serves every later choice of $m,n$ within that budget. [Logarithm of a native product](formal/Arithmetic/ReleaseReuse.lean#L19) · [Installing two lengths](formal/Arithmetic/ReleaseReuse.lean#L136)

**Paper argument for a fixed rational delivery.** For every rational delivery $b$ on `01`, choose an integer $q>0$ with $qb\in\mathbb Z$. The native $y$ is irrational, since $y=A/B$ with $B>0$ would give $5^B=2^{A+2B}$. Thus $\alpha=\{qy\}$ is irrational and lies in $(0,1)$. If $\alpha\ge1/2$, take $t=1$. Otherwise take $t=\lceil1/(2\alpha)\rceil$, so $1/2\le t\alpha<1/2+\alpha<1$. After $tq$ repetitions the delivered phase is zero and the native first pulse is one.

$$
\forall L,k\ \exists\,a,b\text{ dyadic}:\ R_{L,k}(a,b),
\qquad
\neg\exists\,a,b\in\mathbb Q\ \forall L:\ R_{L,1}(a,b).
$$

With unrestricted real charges, `exact_real_table` **does** satisfy every $R_{L,k}$ by installing the exact $x,y$ in advance. Its component gate still offers two pulses. The general finite and rational repetition arguments here are on paper. Whether Eve may demand unlimited repetitions under one fixed representation is a question about the chase. [Checked exact-real control](formal/Arithmetic/ReleaseReuse.lean#L246) · [The repetition question](ABYSSAL-DOUBTS.md#who-chooses-the-repetition-count-after-alice-fixes-her-table)

## Coda

*Landfall* takes its title from Paintapu, a navigator of the Gilbert Islands. David Lewis describes her lying in the canoe “giving orders when to tack, for the wind was contrary”. After her companions threw her overboard, the last canoe picked her up. She guided it to Abemama. [The author’s passage and Lewis (1994), p. 285](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md?plain=1#L172-L177)
