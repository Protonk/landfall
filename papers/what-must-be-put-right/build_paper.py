"""Build the reading copy from the adjacent Markdown and interval drawing."""

import json
from pathlib import Path
import subprocess
from tempfile import NamedTemporaryFile

import typst


SOURCE = Path(__file__).resolve().with_name("WHAT-MUST-BE-PUT-RIGHT.md")
LAYOUT = """
#set page(paper: "us-letter", margin: (x: 70pt, top: 50pt, bottom: 49pt), numbering: "1")
#set text(font: "Libertinus Serif", size: 12.4pt, lang: "en")
#set par(justify: true, leading: 0.55em, spacing: 0.74em)
#set heading(numbering: none)
#show heading: set par(justify: false)
#show heading: set text(hyphenate: false, fill: rgb("#203b40"))
#show heading.where(level: 1): set text(size: 27pt)
#show heading.where(level: 2): set text(size: 20pt)
#show heading.where(level: 2): it => { pagebreak(weak: true); it }
#set table(stroke: none, inset: (x: 5pt, y: 3.5pt))
#show table: set text(size: 11.7pt, hyphenate: false)
#show table: set par(justify: false)
#show figure.caption: set text(size: 9.8pt)
#show footnote.entry: set text(size: 9.2pt)
#show footnote.entry: set par(leading: 0.48em)
#show link: set text(fill: rgb("#205b67"))
"""


def main():
    title = SOURCE.read_text(encoding="utf-8").splitlines()[0].removeprefix("# ")
    body = subprocess.check_output(
        ["pandoc", "--from=markdown", "--to=typst", "--wrap=none", "--fail-if-warnings", SOURCE],
        encoding="utf-8",
    )
    with NamedTemporaryFile(mode="w", suffix=".typ", dir=SOURCE.parent, encoding="utf-8") as layout:
        layout.write(f"#set document(title: {json.dumps(title)}, date: none)\n{LAYOUT}\n{body}")
        layout.flush()
        pdf = typst.compile(layout.name, root=SOURCE.parent, ignore_system_fonts=True)
    SOURCE.with_suffix(".pdf").write_bytes(pdf)


if __name__ == "__main__":
    main()
