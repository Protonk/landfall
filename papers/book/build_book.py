"""Bind the shared book sections and the reading copies listed in the prerequisites."""

import argparse
from html import escape, unescape
from io import BytesIO
from pathlib import Path
import re
import subprocess
from tempfile import NamedTemporaryFile
from urllib.parse import urlsplit

from pypdf import PdfReader, PdfWriter
from pypdf.generic import ArrayObject, NameObject
import typst


BOOK = Path(__file__).resolve().parent
ROOT = BOOK.parent.parent
ONLINE = "https://github.com/Protonk/landfall/blob/main/"
LAYOUT = """
#set document(title: "Landfall", date: none)
#set page(paper: "us-letter", margin: (x: 65pt, top: 45pt, bottom: 43pt))
#set text(font: "Libertinus Serif", size: 12pt, lang: "en")
#set par(leading: 0.5em, spacing: 0.77em)
#set heading(numbering: none)
#show heading: set text(fill: rgb("#244e5a"), hyphenate: false)
#show heading.where(level: 1): set text(size: 29pt)
#show heading.where(level: 2): set text(size: 22pt)
#show link: set text(fill: rgb("#205568"))
#set enum(spacing: 0.8em)
"""


def online(source):
    return ONLINE + source.relative_to(ROOT).as_posix()


def companion(source, title):
    html = subprocess.check_output([
        "pandoc", "--from=markdown", "--to=html5", "--standalone", "--math-method=mathml",
        "--metadata", f"pagetitle={title}", "--metadata", "lang=en", "--fail-if-warnings", source,
    ], encoding="utf-8")

    def href(match):
        url = urlsplit(unescape(match[1]))
        if url.scheme or url.netloc or not url.path:
            return match[0]
        path = (source.parent / url.path).resolve()
        if not path.exists():
            raise ValueError(f"Missing companion link in {source.name}: {url.path}")
        absolute = online(path) + (f"#{url.fragment}" if url.fragment else "")
        return f'href="{escape(absolute, quote=True)}"'

    html = re.sub(r'href="([^"]+)"', href, html)
    return html.replace("</head>", """<style>
body { max-width: 65rem; }
p { max-width: 75ch; }
details p { max-width: none; overflow-wrap: anywhere; }
table { display: block; overflow-x: auto; }
td { vertical-align: top; }
</style></head>""", 1).encode()


def render_section(source, starts):
    # Convert ordinary checkout links to usable PDF links. The binder turns
    # the contents entries into local PDF destinations once all pages exist.
    def link(match):
        target = urlsplit(match[2])
        if target.scheme or not target.path:
            return match[0]
        path = (source.parent / target.path).resolve()
        if not path.is_file():
            raise ValueError(f"Missing link in {source.name}: {match[2]}")
        page = f" (book p. {starts[path] + 1})" if path in starts else ""
        fragment = f"#{target.fragment}" if target.fragment else ""
        return f"[{match[1]}{page}]({online(path)}{fragment})"

    text = re.sub(r"\[([^]\n]+)\]\(([^()\s]+)\)", link, source.read_text(encoding="utf-8"))
    layout = LAYOUT
    if source.name == "prerequisites.md":
        def contents_entry(match):
            number, heading = match.groups()
            pagebreak = "```{=typst}\n#pagebreak()\n```\n\n" if number == "5" else ""
            return f"{pagebreak}### {number}. {heading.rstrip('.')}\n\n"

        text = re.sub(r"^(\d+)\. \*\*(.+?)\*\* ", contents_entry, text, flags=re.M)
        layout += """
#set text(size: 13pt)
#show heading.where(level: 3): set text(size: 15pt)
#show heading.where(level: 3): set block(above: 1.15em, below: 0.45em)
"""
    body = subprocess.check_output(["pandoc", "--from=markdown", "--to=typst", "--wrap=none",
                                    "--fail-if-warnings"], input=text, encoding="utf-8")
    pdf = typst.compile((layout + body).encode(), ignore_system_fonts=True)
    return PdfReader(BytesIO(pdf))


def bind(output):
    toc = BOOK / "prerequisites.md"
    chapters = [(title, (BOOK / path).resolve()) for title, path in re.findall(
        r"^\d+\. \*\*\[([^]]+)\]\(([^)]+\.md)\)", toc.read_text(encoding="utf-8"), re.M)]
    if len(chapters) != 7 or len({path for _, path in chapters}) != 7:
        raise ValueError("Expected seven distinct paper links in the prerequisites")
    sections = [("Intro", BOOK / "introduction.md"), ("What to bring to each paper", toc), *chapters,
                ("Acknowledgements", BOOK / "acknowledgements.md"), ("Postscript", BOOK / "postscript.md")]
    chapter_paths = {path for _, path in chapters}
    readers = {path: PdfReader(path.with_suffix(".pdf")) for path in chapter_paths}
    for _, path in sections:
        if path not in readers:
            readers[path] = render_section(path, {})

    # A printed page reference can wrap a line in the contents.
    for _ in range(4):
        offset = 0
        starts = {}
        for _, path in sections:
            starts[path] = offset
            offset += len(readers[path].pages)
        contents = render_section(toc, starts)
        previous = len(readers[toc].pages)
        readers[toc] = contents
        if len(contents.pages) == previous:
            break
    else:
        raise ValueError("Page references did not settle in the printed contents")

    writer = PdfWriter()
    writer.add_metadata({"/Title": "Landfall"})
    for title, path in sections:
        reader = readers[path]
        # Several papers use the same internal name for a local cast list.
        # Resolve named page links in their own paper before combining them.
        names = reader.named_destinations
        for page in reader.pages:
            for reference in page.get("/Annots", []):
                annotation = reference.get_object()
                holder = annotation.get("/A", {})
                if "/Dest" in annotation:
                    holder, key = annotation, "/Dest"
                elif holder.get("/S") == "/GoTo":
                    key = "/D"
                else:
                    continue
                destination = holder[key]
                if isinstance(destination, str):
                    holder[NameObject(key)] = names[destination].dest_array
        writer.append(reader, outline_item=title, import_outline=path in chapter_paths)

    destinations = {online(path): writer.pages[number].indirect_reference for path, number in starts.items()}
    linked = set()
    for i in range(starts[toc], starts[chapters[0][1]]):
        for reference in writer.pages[i].get("/Annots", []):
            annotation = reference.get_object()
            url = annotation.get("/A", {}).get("/URI")
            if url in destinations:
                del annotation["/A"]
                annotation[NameObject("/Dest")] = ArrayObject([destinations[url], NameObject("/Fit")])
                linked.add(url)
    expected = {online(path) for _, path in sections[2:]}
    if linked != expected:
        raise ValueError(f"Contents destinations differ: {linked ^ expected}")

    # Leave the papers' own folios and full-size board drawings in place.
    footer = """
#set document(date: none)
#set page(paper: "us-letter", margin: 0pt)
#set text(font: "Libertinus Serif", size: 8.5pt, fill: rgb("#46575c"))
#for n in range(1, PAGE_COUNT + 1) {
  if n > 1 { pagebreak() }
  place(bottom + right, dx: -27pt, dy: -15pt, [Landfall · #n])
}
""".replace("PAGE_COUNT", str(len(writer.pages)))
    folios = PdfReader(BytesIO(typst.compile(footer.encode(), ignore_system_fonts=True)))
    if len(folios.pages) != len(writer.pages):
        raise ValueError("Missing book folios")
    for page, folio in zip(writer.pages, folios.pages):
        page.merge_page(folio)
    for title, source in (("Dramatis personae", BOOK.parent / "coordination/dramatis-personae.md"),
                          ("A guide to the Landfall library", BOOK / "library.md")):
        writer.add_attachment(source.with_suffix(".html").name, companion(source, title))
    with NamedTemporaryFile(dir=output.parent, suffix=".pdf", delete=False) as tmp:
        temp_path = Path(tmp.name)
    try:
        writer.write(temp_path)
        temp_path.replace(output)
    finally:
        temp_path.unlink(missing_ok=True)
    print(f"{output} ({len(writer.pages)} pages)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=BOOK / "LANDFALL.pdf")
    bind(parser.parse_args().output.resolve())
