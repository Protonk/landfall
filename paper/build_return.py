"""Render the return paper with Pandoc and the Python typst package."""

import json
from pathlib import Path
import subprocess
from tempfile import NamedTemporaryFile

import typst


SOURCE = Path(__file__).resolve().with_name("WHAT-A-RETURN-REMEMBERS.md")
LAYOUT = """
#set page(paper: "us-letter", margin: (x: 66pt, y: 58pt), numbering: "1")
#set text(font: "Libertinus Serif", size: 11.9pt, lang: "en")
#set par(justify: true, leading: 0.64em, spacing: 0.77em)
#set heading(numbering: none)
#show heading: set text(hyphenate: false)
#show heading: set par(justify: false)
#show heading.where(level: 1): set text(size: 21pt)
#show heading.where(level: 2): set text(size: 16pt)
#show heading.where(level: 2): set block(above: 1.3em, below: 0.55em)
#show link: set text(fill: rgb("#205469"))
#set table(stroke: none, inset: (x: 6pt, y: 3pt))
#show table: set par(justify: false)
#show table: set text(hyphenate: false)
#show figure.caption: set text(size: 10pt)
"""


def main():
    title = SOURCE.read_text(encoding="utf-8").splitlines()[0].removeprefix("# ")
    body = subprocess.check_output(
        ["pandoc", "--from=markdown", "--to=typst", "--wrap=none", "--fail-if-warnings", SOURCE],
        text=True,
    )
    # Keep relative figure paths next to the manuscript during typesetting.
    with NamedTemporaryFile(mode="w", suffix=".typ", dir=SOURCE.parent, encoding="utf-8") as f:
        f.write(f"#set document(title: {json.dumps(title)}, date: none)\n")
        f.write(LAYOUT)
        f.write(body)
        f.flush()
        pdf = typst.compile(f.name, root=SOURCE.parent.parent)
    SOURCE.with_suffix(".pdf").write_bytes(pdf)


if __name__ == "__main__":
    main()
