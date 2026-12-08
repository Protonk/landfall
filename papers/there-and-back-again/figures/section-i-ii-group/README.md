# Parts I–II handouts

Each section has editable reader SVGs and a `draw.py` that builds its reader proof and writer’s key. The shared page is edited directly in [at-the-table.svg](../shared-handout-material/at-the-table.svg). The §3 generator reads the original [middle-mark drawing](../middle-mark.svg).

## Regenerate

Run these commands from the `papers/there-and-back-again/` directory with Python 3.9 or later and `rsvg-convert` (librsvg).

```sh
SOURCE_DATE_EPOCH=0 rsvg-convert -f pdf -o figures/shared-handout-material/at-the-table.pdf figures/shared-handout-material/at-the-table.svg
python3 figures/section-i-ii-group/section-i/draw.py
python3 figures/section-i-ii-group/part-ii-walk/draw.py
python3 figures/section-i-ii-group/part-ii-first-piece/draw.py
```

## What to print

Print one copy of [At the table: Parts I–II](../shared-handout-material/at-the-table.pdf) per table and keep it there for §§1–3. Print the reader handout for the section in use, single-sided on Letter paper at actual size.

1. [§1 — The circle](section-i/reader-proof.pdf)
2. [§2 — A walk that needs no logarithm table](part-ii-walk/reader-proof.pdf)
3. [§3 — Dido keeps the first piece](part-ii-first-piece/reader-proof.pdf)

Keep the writer’s copies separate. [§1 key](section-i/writers-key.pdf) · [§2 key](part-ii-walk/writers-key.pdf) · [§3 key](part-ii-first-piece/writers-key.pdf)
