"""Typeset the seven papers and their shared sections as one volume."""

import argparse
from html import escape, unescape
from io import BytesIO
from pathlib import Path
import re
import subprocess
import sys
from tempfile import NamedTemporaryFile
from urllib.parse import urlsplit

from pypdf import PdfReader, PdfWriter
from pypdf.generic import ArrayObject, NameObject


BOOK = Path(__file__).resolve().parent
ROOT = BOOK.parent.parent
sys.path.insert(0, str(BOOK.parent))
sys.path.insert(0, str(BOOK.parent / "there-and-back-again"))
import build_referee
from reading_copy import markdown_document, pdf_figures, render_paper, set_title, typeset

ONLINE = "https://github.com/Protonk/landfall/blob/main/"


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
    html = build_referee.SCROLLABLE.sub(build_referee.scrollable, html)
    return html.replace("</head>", f"{build_referee.STYLE}</head>", 1).encode()


def render_contents(toc, starts, first_page):
    def link(match):
        label, target = match.groups()
        url = urlsplit(target)
        if url.scheme or not url.path:
            return match[0]
        path = (toc.parent / url.path).resolve()
        if not path.is_file():
            raise ValueError(f"Missing contents link: {target}")
        page = f" (p.\N{NO-BREAK SPACE}{starts[path]})" if path in starts else ""
        fragment = f"#{url.fragment}" if url.fragment else ""
        return f"[{label}{page}]({online(path)}{fragment})"

    def entry(match):
        number, heading = match.groups()
        turn = "\n\n\\clearpage\n\n" if number == "5" else ""
        return f"{turn}### {number}. {heading.rstrip('.')}\n\n"

    text = re.sub(r"\[([^]\n]+)\]\(([^()\s]+)\)", link, toc.read_text(encoding="utf-8"))
    text = re.sub(r"^(\d+)\. \*\*(.+?)\*\* ", entry, text, flags=re.M)
    pdf = typeset(markdown_document(text), {}, title="What to bring to each paper", first_page=first_page)
    return PdfReader(BytesIO(pdf))


def render_questions(source, title, first_page):
    doc = markdown_document(source.read_text(encoding="utf-8"))
    heading, questions, closing = doc["blocks"]
    if questions["t"] != "OrderedList":
        raise ValueError("Expected a numbered list on the opening questions page")
    numbering, items = questions["c"]
    centered = []
    for number, (paragraph,) in enumerate(items, start=numbering[0]):
        label = {"t": "Str", "c": f"{number}.\N{NO-BREAK SPACE}"}
        centered.append({"t": "Para", "c": [label, *paragraph["c"]]})
    doc["blocks"] = [
        {"t": "RawBlock", "c": ["latex", r"\noindent\begin{minipage}[c][\textheight][c]{\linewidth}"
                                r"\centering\setlength{\parskip}{.9\baselineskip}"]},
        heading, *centered,
        {"t": "RawBlock", "c": ["latex", r"\bigskip"]},
        closing,
        {"t": "RawBlock", "c": ["latex", r"\end{minipage}"]},
    ]
    return PdfReader(BytesIO(typeset(doc, {}, title=title, first_page=first_page)))


def outline_nodes(items):
    for item in items:
        if isinstance(item, list):
            yield from outline_nodes(item)
        else:
            yield item.indirect_reference.get_object()


def append_section(writer, reader, title, *, headings=False):
    # TeX reuses destination names across articles. Resolve links and bookmarks
    # to pages in their own article before the book combines the name tables.
    names = reader.named_destinations
    links = [ref.get_object() for page in reader.pages for ref in page.get("/Annots", [])]
    if headings:
        links.extend(outline_nodes(reader.outline))
    for link in links:
        holder = link.get("/A", {})
        if "/Dest" in link:
            holder, key = link, "/Dest"
        elif holder.get("/S") == "/GoTo":
            key = "/D"
        else:
            continue
        destination = holder[key]
        if isinstance(destination, str):
            holder[NameObject(key)] = names[destination].dest_array
    writer.append(reader, outline_item=title, import_outline=headings)


def bind(output):
    toc = BOOK / "prerequisites.md"
    chapters = [(title, (BOOK / path).resolve()) for title, path in re.findall(
        r"^\d+\. \*\*\[([^]]+)\]\(([^)]+\.md)\)", toc.read_text(encoding="utf-8"), re.M)]
    if len(chapters) != 7 or len({path for _, path in chapters}) != 7:
        raise ValueError("Expected seven distinct paper links in the prerequisites")
    back = [("Acknowledgements", BOOK / "acknowledgements.md"), ("Postscript", BOOK / "postscript.md")]

    intro = markdown_document((BOOK / "introduction.md").read_text(encoding="utf-8"))
    cover = {**intro, "meta": {}, "blocks": []}
    heading = intro["blocks"].pop(0)
    if heading["t"] != "Header" or heading["c"][0] != 1:
        raise ValueError("Expected the book title at the head of the introduction")
    set_title(cover, heading["c"][2])
    title_page = PdfReader(BytesIO(typeset(cover, {}, title="Landfall", title_page=True)))
    if len(title_page.pages) != 1:
        raise ValueError("Expected one title page")
    questions_title = "Three things I don’t know"
    questions_page = render_questions(BOOK / "three-questions.md", questions_title, first_page=2)
    if len(questions_page.pages) != 1:
        raise ValueError("Expected the three questions to fit on one page")
    intro_page = 2 + len(questions_page.pages)
    introduction = PdfReader(BytesIO(typeset(intro, {}, title="Intro", first_page=intro_page)))
    toc_page = intro_page + len(introduction.pages)
    # Two-digit placeholders reserve the space taken by printed page references.
    placeholders = {path: 88 for _, path in chapters + back}
    contents = render_contents(toc, placeholders, toc_page)

    first_paper = build_referee.PAPER / "THERE-AND-BACK-AGAIN.md"
    doc, _, _, _, svgs = build_referee.render_document(
        first_paper.read_text(encoding="utf-8"), first_paper.parent, build_referee.pinned_sources(), build_referee.TITLE)
    epoch = build_referee.run("git", "show", "-s", "--format=%ct", build_referee.REVISION).decode().strip()
    figures = pdf_figures(svgs, epoch)
    chapter_paths = {path for _, path in chapters}
    for _ in range(3):
        page = toc_page + len(contents.pages)
        starts, sections = {}, []
        for title, path in chapters + back:
            blank_before = path in chapter_paths and bool(sections)
            page += int(blank_before)
            starts[path] = page
            if path == first_paper:
                pdf = build_referee.typeset_pdf(doc, epoch, figures, online=True, first_page=page)
            elif path in chapter_paths:
                pdf = render_paper(path, first_page=page)
            else:
                pdf = typeset(markdown_document(path.read_text(encoding="utf-8")), {}, title=title, first_page=page)
            reader = PdfReader(BytesIO(pdf))
            sections.append((title, path, reader, blank_before))
            page += len(reader.pages)
        final_contents = render_contents(toc, starts, toc_page)
        if len(final_contents.pages) == len(contents.pages):
            break
        contents = final_contents
    else:
        raise ValueError("Page references did not settle in the printed contents")

    writer = PdfWriter()
    writer.add_metadata({"/Title": "Landfall"})
    append_section(writer, title_page, "Landfall")
    append_section(writer, questions_page, questions_title)
    append_section(writer, introduction, "Intro")
    append_section(writer, final_contents, "What to bring to each paper")
    for title, path, reader, blank_before in sections:
        if blank_before:
            writer.add_blank_page()
        append_section(writer, reader, title, headings=path in chapter_paths)

    destinations = {online(path): writer.pages[page - 1].indirect_reference for path, page in starts.items()}
    linked = set()
    for page in writer.pages[toc_page - 1:toc_page - 1 + len(final_contents.pages)]:
        for reference in page.get("/Annots", []):
            annotation = reference.get_object()
            url = annotation.get("/A", {}).get("/URI")
            if url in destinations:
                del annotation["/A"]
                annotation[NameObject("/Dest")] = ArrayObject([destinations[url], NameObject("/Fit")])
                linked.add(url)
    if linked != destinations.keys():
        raise ValueError(f"Missing contents destinations: {destinations.keys() - linked}")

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
