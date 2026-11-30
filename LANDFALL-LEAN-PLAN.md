# Landfall — what Alice must carry

## The result we are trying to assess

*Landfall* was a human-readable bridge from the affine coordinate in a floating-point number to the cost of correcting its logarithm. This project asks whether a second bridge can be made formal. Start from Dido’s isoperimetric equality on the circle and Day’s coarse approximation and refinement. Lift the equality to the log-circle with its defect. Among the finite ways Alice might approximate the logarithm while trying to catch Eve, could even a succession of lucky wrong inputs succeed along only one curve? Does the equality condition force that curve to be the exponential? [Published *Landfall*](https://adampunk.com/documents/landfall.pdf) · [Day’s paper](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/sources/day_generalize_frsr.pdf)

The selected finite experiments are complete. The [audit handoff](AUDIT-HANDOFF.md) gives the Lean-checked results. This plan keeps the motivation, the paper comparison of clocks, the experimental counterexample, and the implications that would still be needed for the chase.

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

**Paintapu.** “We borrow our title from Paintapu, a navigator of the Gilbert Islands whose methods were real, traditional, and entirely alien to her companions”. In David Lewis’s account she lay in the canoe “giving orders when to tack, for the wind was contrary”. After her own companions threw her overboard, the last canoe picked her up. She “guided this one canoe to Abemama”. The navigator knew when to give an order. What entitled anyone aboard to act on it? [The author’s passage and Lewis (1994), p. 285](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md?plain=1#L172-L177)

**Dido.** The older problem gives us “Queen Dido's oxhide cut into thin strips and laid out against the Carthaginian coast to enclose the maximum land.” In the chase Dido ties the rope at Alice’s first quote and fixes its other end after Eve supplies a 1. Someone else may now use a length that Dido measured on this voyage. [Dido’s prerogative](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/iso/DIDOS-PREROGATIVE.md?plain=1#L6-L21) · [The handoff experiment](AUDIT-HANDOFF.md#who-supplies-the-mark-at-the-splice)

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

Subtracting the affine coordinate $x-1$ cancels out of this difference. The factor on the right increases with $b/a>1$. The $N$ ratios multiply to two, so their maximum is least when they are equal. This is the midpoint calculation on paper. The formal experiment has four labelled histories per cell and prices real row and column charges. [Original midpoint derivation](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/LANDFALL-LEAN-PLAN.md?plain=1#L25-L40) · [The checked observer and its control](AUDIT-HANDOFF.md#which-observer-selects-the-exponential-partition)

Mark $e^{2\pi i\log_2 x_k}$ at time $k/N$ on the rooted, counterclockwise log-circle. For $N\ge3$ equal ratios give the regular inscribed polygon, the equality case of polygonal Dido. The marks carry the clock. If we follow only the whole circle, the clocks $x(t)=2^t$ and $x(t)=1+t$ both have length $2\pi$ and area $\pi$, yet they give different half-time marks. To apply the polygonal equality to a successful chase, a legal history would have to supply the timed marks and force the sharp loss. [Polygonal equality in the upstream account](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/iso/DIDOS-PREROGATIVE.md?plain=1#L6-L21) · [Marked-clock comparison](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/LANDFALL-LEAN-PLAN.md?plain=1#L73-L81)

The paper limit argument also needs a hypothesis on refinement. If each old cell is split in two and its endpoints persist, the largest ratio $R_N$ satisfies $R_{2N}^2\ge R_N$. Along dyadic refinement $R_N^N\to2$ therefore forces equality at every depth. A first split at $3/2$ already gives $R_2^2=9/4$. The archived argument expresses the needed limit as worst loss divided by optimal loss tending to one. A proof from voyage observations would have to derive this relative limit. [Refinement argument and its hypotheses](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/LANDFALL-LEAN-PLAN.md?plain=1#L79-L87)

## Recorded experiment on sharing charges across layers

In SlideRule’s width-five, depth-four sweep, read the two rows with exponent column `1/2`. In `opt_err_ld` (layer-dependent charges) the geometric and uniform partitions give approximately $0.01025$ and $0.01206$. In `opt_err_li` (shared charges) the same rows give $0.02308$ and $0.02200$. The ordering reverses with the permitted weighting. These are measured errors in that sweep. Its fitted machine and objective are part of the comparison. [Geometric row](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/experiments/wall/results/joined_layer_modes.csv?plain=1#L19) · [Uniform row](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/experiments/wall/results/joined_layer_modes.csv?plain=1#L97) · [Experiment register, K1](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/experiments/EXPERIMENTS.md?plain=1#L96-L108)

## Historical build order

The numbered outline guided the completed research pass. Its original “prove” and “if the owner selects” items record choices the owner faced at the time. The checked inventory is in this checkout. The longer pass-by-pass assessments, tables and unselected proposals remain available at the research checkpoint. [Original six-part outline](https://github.com/Protonk/landfall/blob/47028fad22eecb1d7d447053317af2d8a8a92a68/LANDFALL-LEAN-PLAN.md) · [Checkpoint assessment](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/LANDFALL-LEAN-PLAN.md) · [Current declaration inventory](formal/Audit.lean)

- **§§1–3.** The selected route used the native reader, four probes and an ordered partition. The source-repair notes and conductor-eight algebra were companion paper comparisons. The original sketch gives their hypotheses, including the allowed bilinear operations. [Four-address audit route](AUDIT-HANDOFF.md#which-observer-selects-the-exponential-partition) · [Archived source and algebra proposals](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/LANDFALL-LEAN-PLAN.md?plain=1#L329-L366)
- **§§4–5.** The selected route moved the cut through the reader, through Dido’s logbook, and finally to the receiver at the join. The original halt-interval test, change-of-bit-order example and proposed finite duality have their paper calculations in the checkpoint. In particular, the proposed generalization lets Alice choose a collection of readers and their bit orders. It still owes a witness for each allowed collection. [Chronological and release controls](AUDIT-HANDOFF.md#who-supplies-the-mark-at-the-splice) · [Archived calculations and general problem](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/LANDFALL-LEAN-PLAN.md?plain=1#L368-L398)

The following entries locate the other completed experiments in the historical sequence. Each link opens the declaration for the named observer.

| Audit topic | Entry points |
| --- | --- |
| Eve’s reply at two delivery times, and the rational-charge boundary | [Landfall.Eve.early_exact](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Carry.lean#L124) · [Landfall.Eve.late_optimum](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Carry.lean#L152) · [Landfall.Eve.rational_fit_iff](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/RationalCharges.lean#L39) |
| A wrong cut at one precision, one fixed real cut at every precision, and the sign-name control | [Landfall.Eve.wrong_at_each_precision](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Stopping.lean#L109) · [Landfall.Eve.fixed_cut_iff](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Stopping.lean#L172) · [Landfall.SurrealCut.fixed_wrong_sign_name](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/SurrealCut.lean#L225) |
| Reading the previous quotient and reconstructing the full address | [Landfall.Division.delayed_exact](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Division.lean#L90) · [Landfall.Division.reassembly](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Division.lean#L206) |
| Pricing the last bit and binding the earlier quote on the actual 1 branch | [Landfall.LastBit.overwrite_optimum](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/LastBit.lean#L169) · [Landfall.Voyage.final_only_exact](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Voyage.lean#L74) · [Landfall.Voyage.binding_common_iff](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Voyage.lean#L103) |
| Quoting an absolute origin and perturbing the mark in an ordered field extension | [Landfall.PulseControls.origin_words](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/PulseControls.lean#L37) · [Landfall.SurrealCut.infinitesimal_square](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/SurrealCut.lean#L233) · [Landfall.PulseControls.infinitesimal_carries](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/PulseControls.lean#L105) |
| Choosing a weighting offline, using an installed gate and registering a peg | [Landfall.PulseHorizon.weighting_iff](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/PulseHorizon.lean#L62) · [Landfall.Release.installed_sound_iff](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Release.lean#L167) · [Landfall.Registered.registered_iff](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Registered.lean#L88) |
| A navigator’s release language under two cylinder weights | [Landfall.Navigator.release_language](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/Navigator.lean#L97) · [Landfall.ReleaseMass.fair_kraft_mass](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/ReleaseMass.lean#L92) · [Landfall.ReleaseMass.rooted_cylinder_mass](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/formal/Arithmetic/ReleaseMass.lean#L98) |

## 6. Bring the rooted chase back to the tiling

**Proposed transport.** Describe a change of preferred direction, give its action on the two wires and any operation record, and specify the joint law a later navigator receives. Then show whether taking an observation after the change gives the transported verdict. The finite waiting-law comparison supplies a specific observation to test. [Checked finite laws](AUDIT-HANDOFF.md#what-the-finite-waiting-laws-establish) · [Question for the owner](OPEN-QUESTIONS.md#who-carries-the-relation)

**Implication still owed.** To invoke Bowen one would need to derive from an allowed computation a single probability measure on the specified binary hyperbolic tiling space that every element of $\mathrm{PSL}_2(\mathbb R)$ preserves. An equivariant rule assigning a different measure to each root still leaves a root to choose. The intended arithmetic application would also need a map from a hypothetical algebraic relation to a collision of legal machine states with separated required continuations. Those are the missing constructions. [Original use of Bowen, §2.1 and §2.3.1](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md?plain=1#L150-L158) · [Arithmetic question](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/reckoning/ETAK.md)
