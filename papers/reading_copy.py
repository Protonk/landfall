"""Typeset a Landfall manuscript in the print style of There and Back Again."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


# The same clock as the first paper's pinned referee edition, including for SVGs.
PRINT_EPOCH = "1796747665"
# Existing standalone build commands also work in a folder with just their inputs.
PAPER_FILES = (
    "WHAT-A-RETURN-REMEMBERS.md", "WHICH-NUMBER-SHOULD-DIDO-SEND.md", "footprints.md",
    "WHAT-MUST-BE-PUT-RIGHT.md", "WHICH-WAY-IS-OUT.md", "WHEN-TO-TACK.md",
)


def run(*command, data=None, env=None, cwd=None):
    result = subprocess.run(command, cwd=cwd, input=data, capture_output=True, env=env)
    if result.returncode:
        diagnostic = (result.stdout[-4000:] + result.stderr).decode(errors="replace")
        raise ValueError(f"{' '.join(command)}\n{diagnostic.strip()}")
    return result.stdout


def markdown_document(text):
    return json.loads(run("pandoc", "--from=markdown", "--to=json", "--fail-if-warnings",
                          data=text.encode()))


def pandoc_nodes(value):
    if isinstance(value, list):
        for child in value:
            yield from pandoc_nodes(child)
    elif isinstance(value, dict):
        yield value
        for child in value.values():
            yield from pandoc_nodes(child)


def set_title(doc, title, *, prefix=()):
    """Give the native article title its subtitle on the first paper's measure."""
    colon = next((i for i, word in enumerate(title)
                  if word["t"] == "Str" and word["c"].endswith(":")), None)
    if colon is not None:
        subtitle = title[colon + 1:]
        if subtitle and subtitle[0]["t"] == "Space":
            subtitle = subtitle[1:]
        doc["meta"]["subtitle"] = {"t": "MetaInlines", "c": [
            {"t": "RawInline", "c": ["latex", r"\parbox{.50\linewidth}{\centering "]},
            *subtitle, {"t": "RawInline", "c": ["latex", "}"]},
        ]}
        title = title[:colon + 1]
    if prefix:
        # The first thing printed in Which Way Is Out? is Eve's opening slip.
        title = [{"t": "RawInline", "c": ["latex", r"{\normalfont\normalsize "]},
                 *prefix, {"t": "RawInline", "c": ["latex", r"\par}"]}, *title]
    doc["meta"]["title"] = {"t": "MetaInlines", "c": title}


def print_figure(name, content, epoch):
    path = Path(name)
    if path.suffix.lower() == ".svg":
        content = run("rsvg-convert", "--format=pdf", data=content,
                      env={**os.environ, "SOURCE_DATE_EPOCH": epoch})
        path = path.with_suffix(".pdf")
    return str(path), content


def pdf_figures(figures, epoch):
    return dict(print_figure(name, content, epoch) for name, content in figures.items())


def typeset(doc, figures, *, title, first_page=1, title_page=False, epoch=PRINT_EPOCH):
    data = json.dumps(doc).encode()
    layout = []
    if first_page != 1:
        layout += ["-V", rf"header-includes=\AtBeginDocument{{\setcounter{{page}}{{{first_page}}}}}"]
    if title_page:
        layout += ["-V", "classoption=titlepage"]
    elif "title" in doc["meta"] and not any(key in doc["meta"] for key in ("author", "date")):
        # The article class otherwise reserves a byline and date under an unsigned title.
        layout += ["-V", r"header-includes=\makeatletter\renewcommand{\@maketitle}{"
                         r"\begin{center}{\LARGE\@title\par}\end{center}\vspace{.5em}}\makeatother"]
    identity = sha256(data + " ".join(layout).encode()).hexdigest()[:32]
    latex = run(
        "pandoc", "--from=json", "--to=latex", "--standalone", "--pdf-engine=xelatex", "--fail-if-warnings",
        "-V", "papersize=letter", "-V", "geometry=margin=0.85in", "-V", "fontsize=11pt",
        "-V", r"header-includes=\usepackage{float}",
        "-V", "monofont=DejaVuSansMono.ttf",
        "-V", "monofontoptions=Scale=0.85,BoldFont=DejaVuSansMono-Bold.ttf,"
              "ItalicFont=DejaVuSansMono-Oblique.ttf,BoldItalicFont=DejaVuSansMono-BoldOblique.ttf",
        "-V", "colorlinks=true", "-V", "urlcolor=blue", "-V", "linkcolor=blue", "-V", "filecolor=blue",
        "-V", f"title-meta={title}", "-V", f"pdf-trailer-id=<{identity}> <{identity}>", *layout, data=data,
    )
    environment = {**os.environ, "SOURCE_DATE_EPOCH": epoch, "FORCE_SOURCE_DATE": "1", "TZ": "UTC"}
    with TemporaryDirectory() as directory:
        for name, content in figures.items():
            path = Path(directory) / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content)
        # xdvipdfmx uses the input name in font subset tags; keep it reproducible.
        source = Path(directory) / f"paper-{identity}.tex"
        source.write_bytes(latex)
        for _ in range(2):
            run("xelatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode",
                source.name, cwd=directory, env=environment)
        return source.with_suffix(".pdf").read_bytes()


def render_paper(source, first_page=1):
    doc = markdown_document(source.read_text(encoding="utf-8"))
    blocks = doc["blocks"]
    heading = next((i for i, b in enumerate(blocks) if b["t"] == "Header" and b["c"][0] == 1), None)
    title = ""
    if heading is not None:
        inlines = blocks[heading]["c"][2]
        title = "".join(word["c"] if word["t"] == "Str" else " " for word in inlines)
        if heading == 0:
            prefix = []
        elif heading == 1 and blocks[0]["t"] == "Para":
            prefix = blocks[0]["c"]
        else:
            raise ValueError(f"Unexpected material before the title in {source.name}")
        set_title(doc, inlines, prefix=prefix)
        del blocks[:heading + 1]

    figures = {}
    for node in pandoc_nodes(blocks):
        if node.get("t") == "Figure":
            placement = node["c"][0][2]
            if not any(key == "latex-placement" for key, _ in placement):
                placement.append(["latex-placement", "H"])
        elif node.get("t") == "Image":
            attributes, _, target = node["c"]
            path = source.parent / target[0]
            # A shared drawing can live above the paper. Stage it inside the
            # print directory, including when two drawings have the same name.
            name = f"figures/{len(figures) + 1}-{path.name}"
            target[0], content = print_figure(name, path.read_bytes(), PRINT_EPOCH)
            figures[target[0]] = content
            if not any(key == "width" for key, _ in attributes[2]):
                attributes[2].append(["width", "100%"])
        elif node.get("t") == "RawBlock" and node["c"] == ["html", "<!-- page break -->"]:
            node["c"] = ["latex", r"\clearpage"]
    return typeset(doc, figures, title=title, first_page=first_page)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manuscript", nargs="?", type=Path)
    args = parser.parse_args()
    source = args.manuscript
    if source is None:
        directory = Path(__file__).absolute().parent
        candidates = [directory / name for name in PAPER_FILES if (directory / name).is_file()]
        if len(candidates) != 1:
            parser.error("supply the path to one manuscript")
        source = candidates[0]
    source.with_suffix(".pdf").write_bytes(render_paper(source))
