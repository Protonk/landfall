# Publishing a paper against the Landfall libraries

The paper directories are working examples. From the repository root, the first command builds Adam’s reading copy and offline referee ZIP. The others build standalone reading copies. Each writes its outputs into its own directory. [There and Back Again](there-and-back-again/README.md) · [What a Return Remembers](return-remembers/README.md) · [Which Number Should Dido Send?](optimal-recovery/README.md) · [Untitled paper on rounded laps](footprints/README.md) · [What Must Be Put Right](what-must-be-put-right/README.md) · [Which Way Is Out?](which-way-is-out/README.md) · [When to Tack: Waves and Wavelets in Paintapu’s field](when-to-tack/README.md)

```sh
python3 papers/there-and-back-again/build_referee.py
python3 papers/return-remembers/build_return.py
python3 papers/optimal-recovery/build_paper.py
python3 papers/footprints/build_paper.py
python3 papers/what-must-be-put-right/build_paper.py
python3 papers/which-way-is-out/build_paper.py
python3 papers/when-to-tack/build_paper.py
```

1. Create a directory such as `papers/third-paper/`. Put the manuscript, its build script and any figures it actually uses there. For a reading copy like the second example, adapt `papers/return-remembers/build_return.py` to the new manuscript filename, then run `python3 papers/third-paper/build_return.py`. Keep the rendered PDF beside its source.
2. Cite the public statements you use, with the hypotheses your reader supplies. Put any new typed witnesses under `clients/third-paper/` and include them in `clients/check.sh` alongside the existing clients. Run `sh clients/check.sh` from the root with the pinned toolchains. The guide gives the Lean package path `formal/` and Rocq logical imports such as `Bookmark.Soundness`. [Client guide](../clients/README.md)
3. Give the paper a `README.md` linking the manuscript, reading copy and clients, with its exact build command and dependencies. Link that entry from the root README and this index. For a referee packet, the first paper’s builder shows how to pin the proof sources, check declaration links and assemble a ZIP. Verify the declaration checks from an extraction outside the checkout.

[Coordination notes](coordination/README.md) record what authors learn by trying an argument or interface in a second paper.
