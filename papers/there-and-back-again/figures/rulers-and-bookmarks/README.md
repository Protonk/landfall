# Rulers and bookmarks

Print the [reader’s sheets](reader-proof.pdf) at letter size. Hand over one page for the sitting and keep the matching page of the [writer’s key](writers-key.pdf) covered until the reader has made a count or a drawing. Each task also has its inputs and argument in the manuscript.

| Page | What to give the reader | What the drawing should let them explain |
| --- | --- | --- |
| 1 · §6.5 | The seven stored keys and two strips for the exact landings and the cuts | Count strictly below a cut. Show why rounding changes that count by at most one, and why the fourth exact payment can pick up the extra rank. |
| 2 · §§10.2 and 11.3 | Two copies of the root, four checked starts, a horizontal stride and a payment | Follow a checked move from either side of a landing. Use the two ends to put limits on an unknown reading using order alone. |
| 3 · §10.5 | A 46-space hoop, a native grid and two lists of readings | Separate walking order from native order. Construct one ruler, then use the span of a sixteenth to account for all the finer midpoints. |
| 4 · §12.6 | The logarithmically spaced opening strip and seven rows in occurrence order | Shade the openings that can still go either way. Count the same strokes twice at width ten, then carry the surviving row across the 24 columns bought by the comma. |

With Python 3.9 or later and librsvg’s `rsvg-convert` on the path, run this from the `papers/there-and-back-again/` directory. The generator takes its board readings and rooted openings from the paper’s arithmetic checker.

```sh
python3 -B figures/rulers-and-bookmarks/draw.py
```
