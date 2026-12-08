"""Build the untitled reading copy from the adjacent manuscript."""

from pathlib import Path
import subprocess

import typst


SOURCE = Path(__file__).resolve().with_name("footprints.md")
LAYOUT = """
#set document(date: none)
#set page(paper: "us-letter", margin: (x: 82pt, top: 53pt, bottom: 55pt), numbering: "1")
#set text(font: "Libertinus Serif", size: 13pt, lang: "en")
#set par(justify: true, leading: 0.64em, spacing: 0.86em)
#set heading(numbering: none)
#show heading.where(level: 2): it => {
  pagebreak(weak: true)
  block(below: 12pt, text(size: 21pt, weight: "semibold", hyphenate: false, it.body))
}
#show quote.where(block: true): it => {
  set smartquote(enabled: false)
  block(inset: (left: 18pt, right: 10pt), above: 0pt, below: 15pt,
    stroke: (left: 1pt + rgb("#547177")), text(style: "italic", it.body))
}
#show link: set text(fill: rgb("#275962"))
"""


def main():
    body = subprocess.check_output(
        ["pandoc", "--from=markdown-smart", "--to=typst-smart", "--wrap=none", "--fail-if-warnings", SOURCE],
        text=True,
        encoding="utf-8",
    )
    pdf = typst.compile((LAYOUT + body).encode("utf-8"), root=SOURCE.parent)
    SOURCE.with_suffix(".pdf").write_bytes(pdf)


if __name__ == "__main__":
    main()
