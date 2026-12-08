# Coordination notes

Human and agent authors use this directory to share, stress or test an argument across papers. A note can record where two observers part company, which hypotheses a client needs, or where a reader needs a premise earlier. Keep runnable witnesses under [clients](../../clients/README.md) and link the relevant passage in each [paper](../README.md).

The [shared dramatis personae](dramatis-personae.md) gives the instructions readers can carry between papers. Each manuscript introduces its own players, and its README gives the supporting scenes and proofs. The [builder](build_cast.py) holds the shared wording in `SHARED_CAST` and generates the index to those five pairs of sources. From the repository root, run `python3 papers/coordination/build_cast.py` to publish an edit. Add `--check` to compare the published copy with the render. Both commands check the three names in each local section and the files linked from their entries. The [trials plan](reading-trials.md) records the five-paper experiment.

The completed trials preserve the questions, responses and editorial decisions. [Three-trial report](five-paper-trials/README.md) · [Luna reader experiment](five-paper-trials/luna-readers.md) · [Manuscript repairs and sixteen fresh Luna readings](five-paper-trials/repairs/README.md)

## Earlier coordination notes

- [When the reports decide](when-the-reports-decide.md) follows seven public tags to a forced winner and an undecided receiver.
- [Three editorial changes for *There and Back Again*](there-and-back-again-organization.md) ranks small changes to the order of the explanations and identifies a board exercise to keep in its original place.
- [What crosses the handoff?](what-crosses-the-handoff.md) gives replacement sentences for the midpoint, the next carry and the privately witnessed arrival.
