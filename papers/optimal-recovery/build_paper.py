"""Render the standalone reading copy with Pandoc and Typst."""

import json
from pathlib import Path
import subprocess

import typst


SOURCE = Path(__file__).with_name("WHICH-NUMBER-SHOULD-DIDO-SEND.md").resolve()
LAYOUT = """
#set page(paper: "us-letter", margin: (x: 57pt, top: 43pt, bottom: 43pt), numbering: "1")
#set text(font: "Libertinus Serif", size: 11.6pt, lang: "en")
#set par(justify: true, leading: 0.55em, spacing: 0.74em)
#set heading(numbering: none)
#show heading: set par(justify: false)
#show heading: set text(hyphenate: false)
#show heading.where(level: 1): set text(size: 24pt)
#show heading.where(level: 2): set text(size: 18pt)
#show heading.where(level: 2): it => { pagebreak(weak: true); it }
#show heading.where(level: 3): set text(size: 14pt)
#show heading.where(level: 3): set block(above: 1em, below: 0.45em)
#show link: set text(fill: rgb("#24536b"))
#set table(stroke: none, inset: (x: 5pt, y: 4pt))
#show table: set text(size: 11pt, hyphenate: false)
#show table: set par(justify: false)
#show footnote.entry: set text(size: 9pt)
#show footnote.entry: set par(leading: 0.5em)
"""


def main():
    title = SOURCE.read_text(encoding="utf-8").splitlines()[0].removeprefix("# ")
    body = subprocess.check_output(
        ["pandoc", "--from=markdown", "--to=typst", "--wrap=none", "--fail-if-warnings", SOURCE],
        text=True,
    )
    document = f"#set document(title: {json.dumps(title)}, date: none)\n{LAYOUT}\n{body}"
    pdf = typst.compile(document.encode("utf-8"), root=SOURCE.parent, ignore_system_fonts=True)
    SOURCE.with_suffix(".pdf").write_bytes(pdf)


if __name__ == "__main__":
    main()
