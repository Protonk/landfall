"""Build the standalone reading copy with its traceable hoop diagrams."""

from pathlib import Path
import subprocess
from tempfile import NamedTemporaryFile

import typst


SOURCE = Path(__file__).resolve().with_name("WHEN-TO-TACK.md")
LAYOUT = """
#set document(title: "When to Tack: Waves and Wavelets in Paintapu’s field", date: none)
#set page(paper: "us-letter", margin: (x: 70pt, top: 49pt, bottom: 50pt), numbering: "1")
#set text(font: "Libertinus Serif", size: 13.0pt, lang: "en")
#set par(leading: 0.64em, spacing: 1em)
#set heading(numbering: none)
#show heading: set text(hyphenate: false, fill: rgb("#174753"))
#show heading.where(level: 1): it => {
  set text(size: 25pt, weight: "bold")
  show ":": [:#linebreak()]
  block(below: 13pt, it.body)
}
#show heading.where(level: 2): it => {
  pagebreak(weak: true)
  block(above: 0pt, below: 13pt, text(size: 23pt, it.body))
}
#set figure(numbering: none)
#show figure.caption: set text(size: 10.5pt, style: "italic")
#set table(stroke: none, inset: (x: 6pt, y: 4pt))
#show table: set text(size: 12pt, hyphenate: false)
#show link: set text(fill: rgb("#195864"))
#show footnote.entry: set text(size: 9.8pt)
#show footnote.entry: set par(leading: 0.48em)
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
