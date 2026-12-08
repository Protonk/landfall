"""Build the reading copy from the manuscript and its two board drawings."""

from pathlib import Path
import subprocess
from tempfile import NamedTemporaryFile

import typst


SOURCE = Path(__file__).resolve().with_name("WHICH-WAY-IS-OUT.md")
LAYOUT = """
#set document(title: "Which Way Is Out?", date: none)
#set page(paper: "us-letter", margin: (x: 73pt, top: 52pt, bottom: 53pt), numbering: "1")
#set text(font: "Libertinus Serif", size: 13.4pt, lang: "en")
#set par(leading: 0.66em, spacing: 1.08em)
#set heading(numbering: none)
#show heading: set text(hyphenate: false, fill: rgb("#244b50"))
#show heading.where(level: 1): set text(size: 28pt)
#show heading.where(level: 2): it => {
  pagebreak(weak: true)
  block(above: 0pt, below: 13pt, text(size: 23pt, it.body))
}
#show heading.where(level: 3): set text(size: 16pt)
#set figure(numbering: none)
#show figure.caption: set text(size: 10.5pt, style: "italic")
#set table(stroke: none, inset: (x: 7.5pt, y: 5pt))
#show table: set text(size: 12.5pt, hyphenate: false)
#show math.equation.where(block: true): set text(size: 15pt)
"""


def main():
    body = subprocess.check_output(
        ["pandoc", "--from=markdown", "--to=typst", "--wrap=none", "--fail-if-warnings", SOURCE],
        encoding="utf-8",
    )
    with NamedTemporaryFile(mode="w", suffix=".typ", dir=SOURCE.parent, encoding="utf-8") as layout:
        layout.write(LAYOUT + body)
        layout.flush()
        pdf = typst.compile(layout.name, root=SOURCE.parent, ignore_system_fonts=True)
    SOURCE.with_suffix(".pdf").write_bytes(pdf)


if __name__ == "__main__":
    main()
