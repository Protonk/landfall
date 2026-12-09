# Publishing a paper against the Landfall libraries

The paper directories are working examples. From the repository root, the first command builds Adam’s reading copy and offline referee ZIP. The others build standalone reading copies. Each writes its outputs into its own directory. [There and Back Again](there-and-back-again/README.md) · [What a Return Remembers](return-remembers/README.md) · [Which Number Should Dido Send?](optimal-recovery/README.md) · [A Ruler Made of Footprints](footprints/README.md) · [What Must Be Put Right](what-must-be-put-right/README.md) · [Which Way Is Out?](which-way-is-out/README.md) · [When to Tack: Waves and Wavelets in Paintapu’s field](when-to-tack/README.md)

```sh
python3 papers/there-and-back-again/build_referee.py
python3 papers/return-remembers/build_return.py
python3 papers/optimal-recovery/build_paper.py
python3 papers/footprints/build_paper.py
python3 papers/what-must-be-put-right/build_paper.py
python3 papers/which-way-is-out/build_paper.py
python3 papers/when-to-tack/build_paper.py
```

## Bind the book

The [three questions](book/three-questions.md) open the book before the [introduction](book/introduction.md). The [prerequisites](book/prerequisites.md) supply the seven chapter links and their binding order. Readers can take them in any order. The [acknowledgements](book/acknowledgements.md) and [postscript](book/postscript.md) close the volume. The contents also link to the [dramatis personae](coordination/dramatis-personae.md) and [library guide](book/library.md) as companions.

The title page takes its title from the introduction. All seven papers and the shared sections use the [print rules from *There and Back Again*](reading_copy.py). A blank page follows each paper, including the last one before the acknowledgements. Page numbers in the contents include those leaves and jump to the corresponding opening. The PDF also carries the cast and library guide as HTML attachments for offline reading. [Collected reading copy](book/LANDFALL.pdf)

To build from the manuscripts, use Python 3.9 or later, Git, Pandoc, XeLaTeX, DejaVu Sans Mono, `rsvg-convert` and `pypdf==6.21.4`. The first paper’s pinned Git revision supplies its referee sources. From the repository root, run

```sh
python3 papers/coordination/build_cast.py --check
python3 papers/book/build_index.py --check
python3 papers/book/build_book.py
```

To update the library index after editing a proof source, run `python3 papers/book/build_index.py` without `--check`. It refreshes the marked portion of the guide and resolves the named references in its seven-paper concordance. The first paper’s referee builder uses that same guide for the section-by-section correspondence in its offline packet.

## Publish a standalone paper

Use a title without a byline and a one-paragraph abstract where possible, two paragraphs at most. Follow the abstract with an opening epigraph. Keep qualifications with the argument and collect source notes in the paper’s Sources section. Reserve footnotes for cases where the note needs to appear on the same page as the passage.

1. Put the manuscript and its figures in a directory such as `papers/third-paper/`. Run `python3 papers/reading_copy.py papers/third-paper/PAPER.md` to write the PDF beside its source. To give a reader time to try a board before turning to its answer, insert `<!-- page break -->` between the two. For a standalone build, copy the builder beside the manuscript, keep the relative figure paths and pass the manuscript name to the builder.
2. Cite the public statements you use, with the hypotheses your reader supplies. Put any new typed witnesses under `clients/third-paper/` and include them in `clients/check.sh` alongside the existing clients. Run `sh clients/check.sh` from the root with the pinned toolchains. The guide gives the Lean package path `formal/` and Rocq logical imports such as `Bookmark.Soundness`. [Client guide](../clients/README.md)
3. Give the paper a `README.md` linking the manuscript, reading copy and clients, with its exact build command and dependencies. Link that entry from the root README and this index. For a referee packet, the first paper’s builder shows how to pin the proof sources, check declaration links and assemble a ZIP. Verify the declaration checks from an extraction outside the checkout.

[Coordination notes](coordination/README.md) record what authors learn by trying an argument or interface in a second paper.
