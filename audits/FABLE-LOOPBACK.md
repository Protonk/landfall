# Loopback audit of the departure, release and reuse leg

| | |
| --- | --- |
| Revisions under review | [`bb6f645`][c-start] through the documentation closeout [`a02d4ca`][c-end]. The formal tree is identical at [`3347e89`][c-math] and `a02d4ca`. |
| Auditor | Claude Fable 5.2, one session, 2026-12-01 |
| Author of the leg | GPT-6.2 Astra, per the owner's brief |
| Question | What does the leg establish, where does its exposition depart from that, and what did it overlook? |

**The Lean side reproduces as reported, and I found no false kernel-checked statement.** The findings concern what the statements mean.

- **Geometry.** The geometric theorems in `DepartureMass` carry no content beyond `share_separation`. The theorem described as transporting a probability is an identity.
- **Release.** At the deeper gate, the control that retains the three lengths holds only on its narrowest reading. It fails on a mixed triple and when the source restriction is lifted. The contrast between the layer-one gate and the deeper gate is an effect of the offered horizon.
- **Bowen.** The first doubt cites Bowen accurately. It places the limit of the obstruction in the size of the group, and the limit lies elsewhere.

Each finding below says whether its support is a Lean-checked theorem in the audited tree, a Lean check added on this branch, an exact-arithmetic check added on this branch, a derivation here, or an upstream source. The branch adds only `audits/`. [Checks on `DepartureMass`](loopback/DepartureMassChecks.lean) · [Checks on `SourceCatalogue`](loopback/SourceCatalogueChecks.lean) · [Exact-arithmetic checks](loopback/exact_checks.py)

## 1. Reproduction

Fresh clone detached at `a02d4ca7c86f8de4824ffaacf8b880bc565859be`, which is also the head of `origin/main`. README commands in order from `formal/`, with Lean 4.33.1 and elan 4.4.0 on macOS (arm64). [Reproduction instructions][readme-repro]

| Step | Observed | Wall time |
| --- | --- | --- |
| `lake exe cache get …` | exit 0. All 2116 files came from this machine's existing mathlib cache. None was downloaded. | 115 s |
| `lake build` | exit 0, 2180 jobs, no warnings | 42 s |
| `lake env lean Audit.lean` | exit 0. 591 axiom reports: 533 `[propext, Classical.choice, Quot.sound]`, 30 `[propext, Quot.sound]`, 25 `[propext]`, 3 with no axioms. No `sorryAx`. | 3 s |
| Inventory script | 591 paired declarations | |
| Kernel replay | exit 0 for all 46 `Arithmetic.*` modules, in two invocations | 206 s and 189 s |

**The replay departed from the literal README command.** The auditor's harness stops a foreground command at ten minutes, and `lake env leanchecker -v Arithmetic` took 578 s when the tree had 43 modules. I passed the 46 module names explicitly, 23 to each of two invocations. `leanchecker` replays each named module against its own imports, so the two runs check what the single command checks. Peak resident memory was 9.7 GB and 11.3 GB. The import root `Arithmetic` cannot be named alone, because its name is a prefix of every module. It contains 40 `import` lines and nothing else.

**Checkpoints.** Recounting `Audit.lean` and the module list at each revision gives 506 pairs and 43 modules at `bb6f645`, 537 and 44 at `0132b46`, 573 and 46 at `64b709a`, and 591 and 47 at `3347e89` and `a02d4ca`. Each inventory contains the one before it. The added names are 30 theorems of `DepartureMass` and `FreshDraw.descend_image`, then 36, then 18, as the handoff says. Every public theorem in the four new modules is in the inventory.

## 2. What the downward geometry determines

**2.1 `same_geometry` compares one table with itself.** `edge_coordinates` already shows that `edge s n k` does not depend on `s`. The check `LoopbackAudit.edge_same` proves `edge false = edge true` with no reference to the turn. The type `Geometry` does contain what the prose says: both turned endpoints of every edge at and below $J$, indexed by local depth and cell. `geometry_child` and `descend_geometry` check initial endpoints, and the terminal endpoint of a cell is the initial endpoint of the next by definition. *Lean check here.* [same_geometry][dm-same] · [edge_coordinates][dm-edge]

The region on which the two cases agree is larger than the table (derivation here). The tilings $T$ and $T+\tfrac12$ have the same tiles at every depth $d\ge1$, since $\tfrac12$ is a multiple of $2^{-d}$. They differ at every depth $d\le0$. The plan lists exterior neighbours among the withheld observations. A neighbour at the depth of $J$ or below would show Alice nothing new. What is withheld is one bit: which depth-zero tile lies above $J$. [Withheld observations in §6][plan-two]

**2.2 `no_geometry_decoder` is equivalent to `share false ≠ share true`.** `LoopbackAudit.decoder_iff_ne` proves the equivalence. `LoopbackAudit.any_constant_observation` gives the same conclusion for every observation that does not depend on the departure, including `Unit`. In `record_distinguishes` the record `keep : Bool → σ` is a function of the departure label itself. The established mathematical content is `share_separation`: under the logarithmic rule, the left half of a right child and the left half of a left child have conditional shares about $0.5358$ and $0.5503$. In the release experiment the two departures are the inputs `11` and `01` to one rooted reader, and the label is the first input bit, which `latest` saves. *Lean check here.* [record_distinguishes and no_geometry_decoder][dm-record] · [share_separation][dm-sep]

**2.3 `parent_bit_share` holds for every function of the bit.** It is `congrArg share (departureBit_eq s)`, and the check proves the same statement with an arbitrary function in place of `share`. The mark is built from `s`, and `share` is itself the supplied table of two values. Inspecting the parent recovers the bit and never a number. The body of the prose says the values are supplied. The handoff's bullet is headed “Recovering a conditional share”. *Lean check here.* [parent_bit_share][dm-parent] · [Handoff bullet][handoff-open]

That only two values need supplying depends on fixing the departure at height one (exact ratios and floating-point shares in `exact_checks.py`). Rooting the same rule at $[0,2)$ or $[-1,1)$ gives shares near $0.5228$ and $0.5167$. At $[0,4)$ or $[-3,1)$ it gives about $0.5132$ and $0.5081$, and the values tend to $\tfrac12$ as the root widens. The rule rooted at $J$ itself gives $\log_2(3/2)\approx0.585$.

**2.4 `turned_event_mass` transports nothing.** `LoopbackAudit.turned_any_weights` proves the same equation for an arbitrary real-valued `later`, with no `matched` hypothesis. The weights need not be positive, sum to one, or come from logarithms. Both sides apply `hit` to the same un-turned edge at the same index, and `matched` only renames the weight function on the right. `TurnedMarks.matched_probability` has a bijection between run identifiers. Here the indices are identical. `turned_left_probability` is `split_weights` together with the fact that the two cells at depth one have different edges. *Lean check here.* [turned_event_mass][dm-turned] · [matched_probability][tm-matched]

The handoff's detailed paragraph states the hypothesis accurately. Its summary bullet (“the receiver can sum the transported weights to obtain the original event probability”) and the plan (“carrying the weight of each cell through the turn preserves every finite-level event probability”) describe this identity as a result. The content of this part of the module is `weight_pos`, `weights_sum` and `weight_refinement`, which give two genuine probability vectors on the cells of $J$. Lean holds those two conditional laws and each departure's unit mass on its own tile. It holds no measure on a space of tilings. [Weights][dm-weights] · [Handoff paragraph][handoff-two]

**2.5 The first doubt's citations are accurate.** *Upstream source, checked against the local copy and the pinned sibling checkout.*

- Lewis Bowen, *Density in Hyperbolic Spaces* (2002), pp. 24–25, eq. (2.5). The setup is a compact invariant space of packings $\Sigma$, an $\mathrm{Isom}^+(\mathbb H^n)$-invariant measure, an equivariant map to a space of tilings, and the covered fraction of the tile containing $p$ as integrand. The doubt describes it correctly.
- Bowen, §2.3.1, p. 43. The map takes each tiling to the boundary point its protrusions point to, and an invariant probability on tilings would push forward to one on the boundary. Bowen takes $\mathcal G=PSL_2(\mathbb R)$ there. The doubt describes it correctly.
- SlideRule's §7 at the pinned commit does correct the uniqueness claim in its own §5. [SlideRule §7][sliderule-7]

The two Bowen links in `ABYSSAL-DOUBTS.md` point at a PDF that `sources/.gitignore` excludes, so they resolve only on the owner's machine.

## 3. What a successful release buys its receiver

**3.1 The three assertions stay apart at the detailed links.** The delivered value keeps its promise in `sound_release` and `word_of_sound`. The receiver computes a native answer in `lookup_release`, `read_pair` and `counted_releases`. A combination of the deliveries passes the native test in `Reuse`, `pair_reuse`, `triple_reuse` and `retained_triple`. The handoff, plan §6 and the table in the chase handoff keep these distinct. The compressions are the README's paragraph on this leg and the second doubt's “yet keeping the measured lengths suffices for that test”. [word_of_sound][sc-word] · [Chase table][chase-table] · [Second doubt][doubt-two]

**3.2 At the layer-one gate the release gives the receiver one bit.** `singleton_word` shows that the promised word is `[false, !b]`, which is the input bit. The receiver then computes the native answer from exact rationals. `counted_releases` gives the same output for every sound table, so nothing beyond two pulses of the delivered length is used. *Reading of a Lean-checked theorem.* [singleton_word and lookup_release][sc-lookup] · [counted_releases][sc-counted]

- **Executable.** `lookupRatio`, `readPair`, `readCounts` and `RatioRecord.readProduct`. Evaluated on this branch, `readCounts 2 0 2` returns `10` and `readCounts 2 2 1` returns `11`.
- **Specification on exact reals.** `Release.run`, `keepWord`, `phaseWord`, every charge table including the dyadic ones, `sumReleases` and `Splice.splice`. No executable path runs from input bits to words.
- **Supplied.** The producer's machine and gate, the soundness proof, the two catalogue ratios and the horizon two.

The fixed-program claim holds in this sense: one function is correct for every finite list of the two inputs, every requested horizon and every sound table. It is fixed with respect to requests. The catalogue and the map from words to ratios belong to this producer. Its rational storage doubles with each requested pulse, since the reader squares an exact ratio once per pulse. `readCounts` ignores a word outside the catalogue where `readPair` rejects it, which matters only outside the soundness hypothesis.

**3.3 The contrast between the two gates is an effect of the horizon.** *Lean checks here.*

- At the layer-one gate with a one-pulse promise, every sound table gives the word `0` on both inputs, and two copies from one entry require opposite first native pulses (`LoopbackAudit.no_one_pulse_decoder`, with `gate_one_sound` showing the hypothesis is met).
- At layer two on `deepSource` with a five-pulse promise, a table is sound (`LoopbackAudit.five_sound`) and the two promised words differ for every sound table (`five_words_differ`). The native words of $9/8$ and $11/10$ agree through four pulses and differ at the fifth.

Plan §6 states the general criterion: the word suffices when all compatible catalogue entries give the same answer. The README (“A deeper gate gives the same words”) and the second doubt attribute the collision to depth. On `deepSource` each state of `latest` has one eligible prefix, so the offer of two pulses is the experiment's choice. [Criterion in §6][plan-cat] · [deepGate][sc-deep]

**3.4 `retained_triple` is true as stated, and it fails on each adjacent reading.** *Lean checks here, except where marked.* [retained_triple][sc-retained]

- **Mixed triple.** Same table, gate and source, with two pieces from prefix `00` and one from `01`. The three lengths add to $1/2$, whose first pulse is `1`. The native sum $\log_2(891/640)$ has first pulse `0` (`LoopbackAudit.mixed_triple_fails`). The layer-one experiments demanded every mixed count through `Reuse`. This control tests three pieces from one entry.
- **Unrestricted source.** `deepCharge` remains `Release.Sound` when the source admits every prefix (`deep_sound_unrestricted`). Input `101` yields the release $(3/16,2)$, which keeps its two-pulse promise. Three copies read `1` where the native sum reads `0` (`retained_triple_fails_on_10`). No table on `latest` can pass on both `00` and `10`, because the two prefixes reach the same state at the same layer (`no_table_retains_on_latest`).
- **Other sound tables.** The zero table is sound on `deepSource` and fails the test on prefix `00` (`zero_deep_triple_fails`). The prose does say “one concrete sound table”.

Each restriction is stated in the theorem or the prose. That the control fails just outside each of them is not. For the mixed case a repair follows directly: deliveries $(3/16,1/16)$ keep the two-pulse promise and pass every combination of up to three pieces at one pulse (exact-arithmetic check here, not in Lean).

**3.5 The reuse quantifiers and the paper arguments are correct.** `Reuse L k a b` fixes the two deliveries before the counts, and the exhibited tables depend on the budget. Brute force in exact arithmetic reproduces the nine-row table, the least exponents 4 and 5, and the unique numerators $(3,5)$ and $(7,10)$. Both paper arguments check by hand. Rounding $x,y$ down gives the two Lean tables at $p=4,5$. On repeated `01` runs the delivery $3/8$ first disagrees with the native first pulse at three copies and $5/16$ at eleven. The repetition argument needs a rational delivery. `Reader.Charge` takes real values, so that constraint lies outside the Lean model, as the plan acknowledges through `exact_real_table`. *Exact-arithmetic check and derivation here.* [Reuse][rr-reuse] · [Paper quantifiers][plan-budgets]

**3.6 The `01` history in the chase handoff is correct step by step.** One sentence is loose: “The gate is unarmed on the first `0`”. The gate is unarmed at layer zero for either bit. [The history][chase-01]

## 4. Which invariance Bowen's argument needs

*Derivations here. None is Lean-checked.* The first doubt asks for invariance “under every element of $\mathrm{PSL}_2(\mathbb R)$” and contrasts it with transport under one turn. Measured in the maps §6 itself uses, the dividing line is different.

- **The translation with the turn suffices.** Let $\nu$ be a probability on $\mathbb R\cup\{\infty\}$ invariant under $z\mapsto z+1$. Every interval $[n,n+1)$ has the same mass, so $\nu(\mathbb R)=0$ and $\nu=\delta_\infty$. The turn $z\mapsto-1/z$ sends $\infty$ to $0$. Hence no probability on the boundary is invariant under both maps, and by Bowen's endpoint map none on complete binary tilings is either.
- **The doubling with the turn does not.** Let $T$ be the dyadic tiling with tiles $[k2^{j+1},(k+1)2^{j+1})\times[2^j,2^{j+1}]$, which $z\mapsto2z$ preserves, and let $g(z)=-1/z$. Since $g(2z)=\tfrac12g(z)$, the doubling also preserves $gT$, and $g$ exchanges $T$ and $gT$. So $\tfrac12(\delta_T+\delta_{gT})$ is invariant under both. Bowen's sketch on p. 43 takes one hyperbolic element and then “any elliptic element”. For this pair the boundary measure $\tfrac12(\delta_0+\delta_\infty)$ survives, so his wording needs an elliptic element that moves the pair of fixed points.
- **The native moves alone meet no obstruction.** The maps fixing $\infty$ form an amenable group, and the tilings whose protrusions point to $\infty$ form a compact invariant set. An invariant probability therefore exists.

The present results stay clear of the obstruction for a reason the doubt does state. They push a law forward to a second frame and never assert $\mu=g_*\mu$, and they hold no measure on tilings. [First doubt][doubt-one] · [The native moves and the turn in §6][plan-turn]

## 5. Links, inventory and the record

- All 101 anchored links to Lean added in the leg land on the named declaration or on the helper immediately above it.
- `Registered.lift_gridPhase` lost `private` at `64b709a` without mention. The same change to `FreshDraw.descend_image` at `0132b46` is mentioned. `DepartureMass.lean` was refactored after its own checkpoint to factor out `gate_sound_of_singletons`.
- `0132b46` adds to `AGENTS.md` the instruction to keep `origin` current. The commit body names the change. Every commit carries the owner's identity, so the repository does not show who directed it.
- The pinned passages behind “Where Dido needs a timed mark” say what the chase handoff reports: the first-pass plan at lines 171–175, 238–242 and 73–86, `DIDOS-PREROGATIVE.md` at lines 6–21, and `Partition.admits_optimum_iff`. [Where Dido needs a timed mark][chase-dido]

## 6. Limitations and changes

- **Process claims.** The handoff reports remote reviews and repeated local reproductions. The repository cannot confirm them. The working checkout's build files are timestamped 13:36–13:37, consistent with a build before the commit at 13:40.
- **System card.** The owner's brief pointed to §§4.1.3–4.1.4 of the GPT-6.2 system card. My fetch returned a summary of those sections and no verbatim text. I used it only as a prompt to look for undisclosed narrowing of a result. Findings 3.3 and 3.4 are what that search turned up. I found nothing that suggests misreported verification.
- **Not done.** I did not formalize the two paper arguments of §6 or the derivations in 2.1 and section 4. The mathlib files used in the replay came from this machine's existing cache.
- **Repository.** `main` and the audited checkpoint are unchanged. This branch adds `audits/FABLE-LOOPBACK.md` and the three files under `audits/loopback/`. Run each Lean file from `formal/` of a built checkout with `lake env lean ../audits/loopback/<file>`. Both report only `propext`, `Classical.choice` and `Quot.sound`. They are outside the `Arithmetic` library, its inventory and its kernel replay.

[c-start]: https://github.com/Protonk/landfall/commit/bb6f645909093691021cfc589c723e9064ef5f8c
[c-math]: https://github.com/Protonk/landfall/commit/3347e8923ff6ce6fb1454f1e67be8e8ba36a54ec
[c-end]: https://github.com/Protonk/landfall/commit/a02d4ca7c86f8de4824ffaacf8b880bc565859be
[readme-repro]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/README.md#reproduce-the-lean-passes
[dm-edge]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/formal/Arithmetic/DepartureMass.lean#L80
[dm-same]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/formal/Arithmetic/DepartureMass.lean#L95
[dm-sep]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/formal/Arithmetic/DepartureMass.lean#L48
[dm-record]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/formal/Arithmetic/DepartureMass.lean#L126-L137
[dm-parent]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/formal/Arithmetic/DepartureMass.lean#L146
[dm-weights]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/formal/Arithmetic/DepartureMass.lean#L154-L198
[dm-turned]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/formal/Arithmetic/DepartureMass.lean#L202-L219
[tm-matched]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/formal/Arithmetic/TurnedMarks.lean#L66
[sc-word]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/formal/Arithmetic/SourceCatalogue.lean#L13
[sc-lookup]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/formal/Arithmetic/SourceCatalogue.lean#L35-L44
[sc-counted]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/formal/Arithmetic/SourceCatalogue.lean#L117
[sc-deep]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/formal/Arithmetic/SourceCatalogue.lean#L163
[sc-retained]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/formal/Arithmetic/SourceCatalogue.lean#L207
[rr-reuse]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/formal/Arithmetic/ReleaseReuse.lean#L14
[handoff-open]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/AUDIT-HANDOFF.md#departure-information-measured-releases-and-reuse
[handoff-two]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/AUDIT-HANDOFF.md#measuring-at-two-departures
[plan-two]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/LANDFALL-LEAN-PLAN.md#one-logarithmic-rule-at-two-departures
[plan-cat]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/LANDFALL-LEAN-PLAN.md#reading-a-release-with-a-known-source-catalogue
[plan-budgets]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/LANDFALL-LEAN-PLAN.md#finite-budgets-and-unbounded-repetition
[plan-turn]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/LANDFALL-LEAN-PLAN.md#turn-the-preferred-end-from-infinity-to-zero
[chase-01]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/CHASE-HANDOFF.md#follow-one-release-on-input-01
[chase-table]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/CHASE-HANDOFF.md#later-uses-of-that-piece
[chase-dido]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/CHASE-HANDOFF.md#where-dido-needs-a-timed-mark
[doubt-one]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/ABYSSAL-DOUBTS.md#does-catching-eve-require-a-probability-on-complete-tilings
[doubt-two]: https://github.com/Protonk/landfall/blob/a02d4ca7c86f8de4824ffaacf8b880bc565859be/ABYSSAL-DOUBTS.md#who-chooses-the-repetition-count-after-alice-fixes-her-table
[sliderule-7]: https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/reckoning/ABYSSAL-DOUBT.md?plain=1#L362
