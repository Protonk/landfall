#!/usr/bin/env python3
"""Build the paper PDF and referee ZIP with python3 papers/there-and-back-again/build_referee.py.

Requires Git, Pandoc, rsvg-convert, XeLaTeX and DejaVu Sans Mono. Use --html-only for Git
and Pandoc alone. The Git object database must include the pinned revision.
Rebuilding with the same inputs and tool versions produces the same ZIP bytes.
"""

import argparse
from copy import deepcopy
from hashlib import sha256
from html import escape
from html.parser import HTMLParser
import json
import os
from pathlib import Path
import posixpath
import re
import subprocess
from tempfile import NamedTemporaryFile, TemporaryDirectory
from urllib.parse import unquote, urlsplit
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


PAPER = Path(__file__).resolve().parent
FIGURE_DIR = PAPER / "figures" / "inline-figures"
TITLE = "There and Back Again: Arithmetic Memory and Logarithmic Rigidity in a Game on the Circle"
REVISION = "35e83791f2799f7092569e9ae53971596528f3d2"
PINNED_BLOB = f"https://github.com/Protonk/landfall/blob/{REVISION}/"
SOURCE_TREES = {
    "formal": "2eb8e2647a075c2e0555fde8e37388c986eb5d86",
    "rocq": "0ab039165df76fe48db6beb5fd2bee13ec9802e5",
    "clients": "522ab8a0f3c9154118b49d107075840a91614052",
}
ROCQ_LIBRARIES = {"rocq": "Bookmark", "rocq/continuation": "Continuation",
                  "rocq/dense": "Dense", "rocq/board": "Board"}
IDENTIFIER = r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*"
PROOF_NAME = re.compile(rf"(?:Landfall|{'|'.join(ROCQ_LIBRARIES.values())})\.{IDENTIFIER}")
PROOF_CITATION = re.compile(
    re.escape(PINNED_BLOB) + r"(formal/(?:\w+/)*\w+\.lean|rocq/(?:\w+/)*\w+\.v)#L([1-9][0-9]*)"
)
PROJECT_REPOSITORIES = {"landfall", "sliderule", "benford", "wedoincircles", "bidder"}
DECLARATION = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:noncomputable |protected |unsafe |partial |local |scoped )*"
    rf"(?:abbrev|axiom|class|def|inductive|lemma|opaque|structure|theorem)\s+({IDENTIFIER})(?=[\s:({{\[]|$)"
)
SCOPE = re.compile(rf"^(?:noncomputable )?(namespace|section|end)(?:\s+({IDENTIFIER}))?\s*$")
LEAN_TOKEN = re.compile(r'/-|--[^\n]*|"(?:[^"\\\n]|\\.)*"')
BLOCK_COMMENT_TOKEN = re.compile(r"/-|-/")
ROCQ_TOKEN = re.compile(r'\(\*|\*\)|"(?:[^"]|"")*"')
ROCQ_BLOCK_TOKEN = re.compile(r'\(\*|\*\)')
ROCQ_DECLARATION = re.compile(r"^[ \t]*(?:Theorem|Lemma|Definition|Record|Example|Corollary)\s+(\w+)\b")
SCROLLABLE = re.compile(r'<table\b[^>]*>.*?</table>|<math display="block"[^>]*>.*?</math>', re.S)
PANDOC_TOC = re.compile(r'<nav\b(?=[^>]*\bid="TOC")[^>]*>.*?</nav>\s*', re.S)

STYLE = """
<style>
  body { box-sizing: border-box; max-width: 78ch; padding: 2rem 1.25rem;
         font-size: 1.06rem; overflow-wrap: anywhere; }
  h1, h2, h3, h4 { line-height: 1.25; }
  a { text-decoration: underline; text-underline-offset: .14em; }
  :focus-visible { outline: 2px solid #175e87; outline-offset: .15em; }
  :target { background: #fff1b5; scroll-margin: 1rem; }
  code { white-space: pre-wrap; }
  pre > code { white-space: pre; }
  pre, .scrollable { max-width: 100%; overflow-x: auto; }
  .scrollable { display: block; padding: .25em; margin: .5em 0; }
  .scrollable table { margin: .5em 0; }
  .scrollable [display="block"] { min-width: max-content; }
  th, td { min-width: 4ch; padding: .3em .6em; vertical-align: top; }
  figure { margin: 1.5em 0; break-inside: avoid; }
  figure img { display: block; width: 100%; height: auto; }
  figcaption { margin-top: .5em; }
  .contents { margin: 1rem 0 1.5rem; }
  .contents summary { cursor: pointer; font-weight: 600; }
  #TOC ul { margin-block: .3em; }
  #TOC a:focus-visible { text-decoration: underline; }
  @media (max-width: 600px) { body { padding: 1rem; } }
  @media print {
    html, body, :target, pre, th, td, tr { color: #000; background: #fff; }
    body { max-width: none; padding: 0; }
    .contents { display: none; }
    pre, .scrollable { overflow: visible; }
    pre, pre > code { white-space: pre-wrap; overflow-wrap: anywhere; }
    .scrollable table { width: 100%; }
    .scrollable [display="block"] { min-width: 0; }
    thead { display: table-header-group; }
    tr { break-inside: avoid; }
  }
</style>
"""

SOURCE_STYLE = """
<style>
  html { color: #1a1a1a; background: #fff; }
  body { margin: 0 auto; max-width: 112ch; line-height: 1.45; }
  h1 { font-size: 1.5rem; }
  nav a { margin-right: 1em; }
  .line { display: grid; grid-template-columns: 5ch minmax(0, 1fr);
          gap: 1ch; font: .92rem/1.55 ui-monospace, monospace; }
  .line a { color: #3d5e70; text-align: right; }
  .line code { font: inherit; min-height: 1.55em; }
  .line:target { box-shadow: inset .25rem 0 #ae6500; }
  @media print {
    body { max-width: none; }
    .line:target { box-shadow: none; }
  }
</style>
"""


def run(*command, data=None, env=None, cwd=PAPER):
    result = subprocess.run(command, cwd=cwd, input=data, capture_output=True, check=False, env=env)
    if result.returncode:
        diagnostic = result.stderr or result.stdout[-4000:]
        raise ValueError(f"{' '.join(command)}\n{diagnostic.decode(errors='replace').strip()}")
    return result.stdout


def pinned_sources():
    git = ("git", "--no-replace-objects")
    for root, expected in SOURCE_TREES.items():
        tree = run(*git, "rev-parse", f"{REVISION}:{root}").decode().strip()
        if tree != expected:
            raise ValueError(f"Expected {root} tree {expected}, found {tree}")
    entries = run(*git, "ls-tree", "-rz", "--full-tree", REVISION, "--", *SOURCE_TREES).decode().rstrip("\0").split("\0")
    files = {}
    for entry in entries:
        description, path = entry.split("\t", 1)
        mode, kind, oid = description.split()
        if kind != "blob" or mode not in {"100644", "100755"}:
            raise ValueError(f"Unsupported entry in pinned sources: {entry}")
        files[path] = (run(*git, "cat-file", "blob", oid), int(mode, 8))
    return files


def code_lines(source, tokens, block_tokens, opening, closing):
    """Remove nested comments, preserving declaration line numbers."""
    depth = 0
    for line in source.split("\n"):
        cursor = 0
        visible = []
        while cursor < len(line):
            token = (block_tokens if depth else tokens).search(line, cursor)
            if not depth:
                visible.append(line[cursor:token.start()] if token else line[cursor:])
            if not token or token[0].startswith("--"):
                break
            cursor = token.end()
            if token[0] == opening:
                depth += 1
                visible.append(" ")
            elif token[0] == closing:
                depth -= 1
            else:
                visible.append(token[0])
        yield "".join(visible)


def declaration_lines(source):
    scopes = []
    declarations = {}
    for line_number, line in enumerate(code_lines(source, LEAN_TOKEN, BLOCK_COMMENT_TOKEN, "/-", "-/"), 1):
        scope = SCOPE.fullmatch(line)
        if scope:
            command, name = scope.groups()
            if command == "end":
                if not scopes:
                    raise ValueError(f"Could not identify the Lean scope at line {line_number}")
                scopes.pop()
            else:
                scopes.append(name if command == "namespace" else None)
        declaration = DECLARATION.match(line)
        if declaration:
            name = declaration[1]
            if name.startswith("_root_."):
                qualified = name.removeprefix("_root_.")
            else:
                qualified = ".".join(part for part in [*scopes, name] if part)
            declarations[qualified] = line_number
    return declarations


def rocq_declaration_lines(path, source):
    prefix = f"{ROCQ_LIBRARIES[posixpath.dirname(path)]}.{Path(path).stem}"
    lines = code_lines(source, ROCQ_TOKEN, ROCQ_BLOCK_TOKEN, "(*", "*)")
    return {f"{prefix}.{match[1]}": n for n, line in enumerate(lines, 1)
            if (match := ROCQ_DECLARATION.match(line))}


def pandoc_nodes(value):
    if isinstance(value, list):
        for child in value:
            yield from pandoc_nodes(child)
    elif isinstance(value, dict):
        yield value
        for child in value.values():
            yield from pandoc_nodes(child)


def citation_label(inlines):
    parts = []
    for inline in inlines:
        if inline["t"] == "Code":
            parts.append(inline["c"][1])
        elif inline["t"] == "Str":
            parts.append(inline["c"])
        elif inline["t"] in {"Emph", "Strong"}:
            parts.append(citation_label(inline["c"]))
        else:
            return ""
    return "".join(parts)


def render_paper(manuscript, sources):
    document = json.loads(run("pandoc", "--from=markdown", "--to=json", "--fail-if-warnings", str(manuscript)))
    citations = {}
    cited_sources = {}
    module_declarations = {}
    figures = {}
    errors = []
    for node in pandoc_nodes(document):
        if node.get("t") == "Image":
            target = node["c"][2]
            path = (manuscript.parent / target[0]).resolve()
            if path.parent != FIGURE_DIR or path.suffix != ".svg":
                raise ValueError(f"Expected an SVG from {FIGURE_DIR}, found {target[0]}")
            target[0] = f"figures/{path.name}"
            figures[target[0]] = path.read_bytes()
            continue
        if node.get("t") != "Link":
            continue
        _, label, target = node["c"]
        url = target[0]
        match = PROOF_CITATION.fullmatch(url)
        title = target[1]
        name = title if PROOF_NAME.fullmatch(title) else citation_label(label)
        if not match:
            if PROOF_NAME.fullmatch(name):
                errors.append(f"{name} must link to its pinned declaration, found {url}")
            continue
        path, line = match.groups()
        if not PROOF_NAME.fullmatch(name):
            errors.append(f"{url} requires a fully qualified declaration name in its title or link text")
            continue
        if path not in sources:
            errors.append(f"{url} is absent from the source revision {REVISION}")
            continue
        if path not in cited_sources:
            cited_sources[path] = sources[path][0].decode("utf-8")
            module_declarations[path] = (declaration_lines(cited_sources[path]) if path.endswith(".lean")
                                         else rocq_declaration_lines(path, cited_sources[path]))
        actual = module_declarations[path].get(name)
        if actual != int(line):
            correction = f"is on line {actual}" if actual else "is absent from this module"
            errors.append(f"{url} cites {name}, which {correction}")
            continue
        target[0] = f"{source_view_path(path)}#L{line}"
        citations[name] = target[0]
    if errors:
        raise ValueError("\n".join(errors))
    if not citations:
        raise ValueError("The manuscript has no declaration citations")

    html = run(
        "pandoc", "--from=json", "--to=html5", "--standalone", "--math-method=mathml",
        "--toc", "--toc-depth=3",
        "--fail-if-warnings", "--metadata", f"pagetitle={TITLE}", "--metadata", "lang=en",
        data=json.dumps(document).encode(),
    ).decode("utf-8")
    html = place_contents(html)
    html = SCROLLABLE.sub(scrollable, html)
    html = html.replace("</head>", f"{STYLE}</head>", 1)
    html = html.replace("<body>", "<body>\n<main>", 1).replace("</body>", "</main>\n</body>", 1)

    return document, html, citations, cited_sources, figures


def typeset_pdf(article, revision_time, print_figures, *, online):
    """Both print editions use one layout. Only their source-link destinations differ."""
    doc = deepcopy(article)
    heading, byline = doc["blocks"][:2]
    if heading["t"] != "Header" or byline["t"] != "Para":
        raise ValueError("Expected the title and byline before the abstract")
    title = heading["c"][2]
    colon = next((i for i, word in enumerate(title) if word["t"] == "Str" and word["c"].endswith(":")), None)
    if colon is None:
        raise ValueError("Expected the paper title and subtitle separated by a colon")
    subtitle = title[colon + 2:]
    doc["meta"].update({
        "title": {"t": "MetaInlines", "c": title[:colon + 1]},
        "subtitle": {"t": "MetaInlines", "c": [
            {"t": "RawInline", "c": ["latex", r"\parbox{.50\linewidth}{\centering "]},
            *subtitle, {"t": "RawInline", "c": ["latex", "}"]},
        ]},
        "author": {"t": "MetaInlines", "c": byline["c"]},
    })
    blocks = []
    appendix = ""
    for block in doc["blocks"][2:]:
        anchor = block["c"][1][0] if block["t"] == "Header" else ""
        if block["t"] == "Para" and len(block["c"]) == 2 and block["c"][0]["t"] == "RawInline":
            # A section can have an explicit HTML anchor just before its heading.
            fmt, raw = block["c"][0]["c"]
            if fmt == "html" and (match := re.fullmatch(r'<a id="([\w-]+)">', raw)):
                anchor = match[1]
        is_appendix_heading = anchor.startswith(("appendix-a.", "appendix-b.")) or anchor == "appendix-c"
        if is_appendix_heading:
            appendix = anchor.split(".")[0]
        if is_appendix_heading or anchor in {"i.-the-circle", "return-the-chalk", "conclusion", "three-move-checks"}:
            blocks.append({"t": "RawBlock", "c": ["latex", r"\clearpage"]})
        if appendix == "appendix-a" and block["t"] == "Para" and block["c"][0]["t"] == "Strong":
            # Keep each entry's declaration paths with the first lines of its statement.
            blocks.extend([{"t": "RawBlock", "c": ["latex", r"\begin{samepage}"]}, block,
                           {"t": "RawBlock", "c": ["latex", r"\end{samepage}\nopagebreak[4]"]}])
        else:
            blocks.append(block)
        if anchor.startswith("appendix-b."):
            # Leave the bottom rule of the eleven-row carry table on its data page.
            blocks.append({"t": "RawBlock", "c": ["latex", r"\renewcommand{\arraystretch}{0.92}"]})
    doc["blocks"] = blocks
    for node in pandoc_nodes(doc["blocks"]):
        if node.get("t") == "Image":
            target = node["c"][2]
            target[0] = str(Path(target[0]).with_suffix(".pdf"))
        elif node.get("t") == "Link" and online:
            target = node["c"][2]
            match = re.fullmatch(r"(lean/.+\.lean|rocq/.+\.v)\.html(#L[0-9]+)", target[0])
            if match:
                raw_path = match[1].replace("lean/", "formal/", 1) if match[1].startswith("lean/") else match[1]
                target[0] = f"{PINNED_BLOB}{raw_path}{match[2]}"
        elif node.get("t") == "Code" and re.fullmatch(r"[\w./-]+\.lean", node["c"][1]):
            # Long lists of module paths in Appendix A can break at a directory separator.
            node.update(t="RawInline", c=["latex", r"\texttt{\nolinkurl{" + node["c"][1] + "}}"])
        elif node.get("t") == "RawInline" and node["c"][0] == "html":
            anchor = re.fullmatch(r'<a id="([\w-]+)">', node["c"][1])
            if anchor:
                node["c"] = ["latex", rf"\phantomsection\label{{{anchor[1]}}}"]
            elif node["c"][1] == "</a>":
                node["c"] = ["latex", ""]

    data = json.dumps(doc).encode()
    identity = sha256(data).hexdigest()[:32]
    latex = run(
        "pandoc", "--from=json", "--to=latex", "--standalone", "--pdf-engine=xelatex", "--fail-if-warnings",
        "-V", "papersize=letter", "-V", "geometry=margin=0.85in", "-V", "fontsize=11pt",
        "-V", r"header-includes=\usepackage{float}",
        "-V", "monofont=DejaVuSansMono.ttf",
        "-V", "monofontoptions=Scale=0.85,BoldFont=DejaVuSansMono-Bold.ttf,"
              "ItalicFont=DejaVuSansMono-Oblique.ttf,BoldItalicFont=DejaVuSansMono-BoldOblique.ttf",
        "-V", "colorlinks=true", "-V", "urlcolor=blue", "-V", "linkcolor=blue", "-V", "filecolor=blue",
        "-V", f"title-meta={TITLE}", "-V", f"pdf-trailer-id=<{identity}> <{identity}>", data=data,
    )
    environment = {**os.environ, "SOURCE_DATE_EPOCH": revision_time, "FORCE_SOURCE_DATE": "1", "TZ": "UTC"}
    with TemporaryDirectory() as directory:
        for name, content in print_figures.items():
            path = Path(directory) / name
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(content)
        # xdvipdfmx includes the input/output names in the font subset tags.
        # Relative names stay stable across temporary directories and concurrent builds.
        source = Path(directory) / f"paper-{identity}.tex"
        source.write_bytes(latex)
        for _ in range(2):  # The second pass resolves the manuscript's cross-references.
            run("xelatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode",
                source.name, cwd=directory, env=environment)
        return source.with_suffix(".pdf").read_bytes()


def place_contents(html):
    toc = PANDOC_TOC.search(html)
    if not toc:
        return html
    after_toc = html[toc.end():]
    # Pandoc puts navigation before the manuscript body. Keep the title first.
    title_end = after_toc.find("</h1>")
    at = title_end + len("</h1>") if title_end >= 0 else 0
    details = f'<details class="contents">\n<summary>Contents</summary>\n{toc[0].rstrip()}\n</details>\n'
    return f"{html[:toc.start()]}{after_toc[:at]}\n{details}{after_toc[at:]}"


def scrollable(match):
    content = match[0]
    tag, label = ("div", "Table") if content.startswith("<table") else ("span", "Displayed equation")
    return f'<{tag} class="scrollable" role="region" aria-label="{label}" tabindex="0">{content}</{tag}>'


def source_view_path(path):
    return f"{path.replace('formal/', 'lean/', 1)}.html"


def source_view(path, source):
    directory = posixpath.dirname(source_view_path(path))
    paper_url = posixpath.relpath("index.html", directory)
    raw_url = posixpath.relpath(path, directory)
    lines = "\n".join(
        f'<div id="L{n}" class="line"><a href="#L{n}" aria-label="Line {n}">{n}</a>'
        f'<code>{escape(line)}</code></div>'
        for n, line in enumerate(source.removesuffix("\n").split("\n"), 1)
    )
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{escape(path)}</title>
{STYLE}{SOURCE_STYLE}
</head>
<body>
<nav aria-label="Paper and source">
  <a href="{paper_url}">Read the paper</a>
  <a href="{escape(raw_url)}" download>Raw source</a>
</nav>
<main>
<h1>{escape(path)}</h1>
<p>Source Git tree <code>{SOURCE_TREES[path.split('/')[0]]}</code></p>
{lines}
</main>
</body>
</html>
"""


class PageLinks(HTMLParser):
    def __init__(self, path, html):
        super().__init__()
        self.path = path
        self.anchors = set()
        self.urls = []
        self.claims = []
        self.current_link = None
        self.feed(html)
        self.close()

    def handle_starttag(self, tag, attrs):
        if tag in {"base", "script"}:
            raise ValueError(f"{self.path} includes unsupported <{tag}> markup")
        if tag == "a" and (href := dict(attrs).get("href")):
            self.current_link = (href, [])
            title = dict(attrs).get("title") or ""
            if PROOF_NAME.fullmatch(title):
                self.claims.append((title, href))
        for key, value in attrs:
            if not value:
                continue
            if key == "id" or (tag == "a" and key == "name"):
                if value in self.anchors:
                    raise ValueError(f"{self.path} duplicates anchor #{value}")
                self.anchors.add(value)
            if key in {"href", "src", "xlink:href", "poster"} or (tag == "object" and key == "data"):
                self.urls.append((value, tag == "a" and key == "href"))
            if key in {"srcset", "srcdoc"} or key.startswith("on"):
                raise ValueError(f"{self.path} includes unsupported {key} markup")

    def handle_data(self, data):
        if self.current_link:
            self.current_link[1].append(data)

    def handle_endtag(self, tag):
        if tag == "a" and self.current_link:
            url, text = self.current_link
            name = "".join(text).strip()
            if PROOF_NAME.fullmatch(name):
                self.claims.append((name, url))
            self.current_link = None


def private_checkout(host, path):
    components = posixpath.normpath(path).strip("/").lower().split("/")
    if host == "api.github.com" and components[0] == "repos":
        components = components[1:]
    github_hosts = {"github.com", "www.github.com", "raw.githubusercontent.com", "raw.github.com",
                    "api.github.com", "codeload.github.com"}
    return (host in github_hosts and len(components) >= 2 and components[0] == "protonk"
            and components[1].removesuffix(".git") in PROJECT_REPOSITORIES)


def check_links(pages, files, citations):
    parsed = {path: PageLinks(path, html) for path, html in pages.items()}
    errors = []
    for page in parsed.values():
        for name, url in page.claims:
            if citations.get(name) != url:
                errors.append(f"{page.path}: {name} must link to its pinned declaration")
        for url, outgoing in page.urls:
            parts = urlsplit(url)
            path = unquote(parts.path)
            if parts.scheme or parts.netloc:
                excluded = (private_checkout(parts.hostname, path)
                            or path.rstrip("/").lower().endswith((".md", ".markdown")))
                if not (outgoing and parts.scheme in {"http", "https"} and parts.netloc and not excluded):
                    errors.append(f"{page.path}: unsupported external URL {url}")
                continue
            if path.startswith("/") or "\\" in path or parts.query:
                errors.append(f"{page.path}: unsupported local URL {url}")
                continue
            destination = posixpath.normpath(posixpath.join(posixpath.dirname(page.path), path)) if path else page.path
            if destination not in files:
                errors.append(f"{page.path}: missing local destination {url}")
            elif parts.fragment and (
                destination not in parsed or unquote(parts.fragment) not in parsed[destination].anchors
            ):
                errors.append(f"{page.path}: missing anchor {url}")
    if errors:
        raise ValueError("\n".join(errors))


def write_zip(output, files):
    with NamedTemporaryFile(dir=output.parent, prefix=f".{output.name}.", delete=False) as temporary:
        path = Path(temporary.name)
    try:
        with ZipFile(path, "w") as archive:
            for name, (content, mode) in sorted(files.items()):
                entry = ZipInfo(name)
                entry.create_system = 3
                entry.external_attr = mode << 16
                archive.writestr(entry, content, ZIP_DEFLATED, compresslevel=9)
        path.replace(output)
    finally:
        path.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manuscript", type=Path, default=PAPER / "THERE-AND-BACK-AGAIN.md")
    parser.add_argument("--output", type=Path, default=PAPER / "there-and-back-again-referee.zip")
    parser.add_argument("--html-only", action="store_true", help="build the HTML and proof sources without either PDF")
    args = parser.parse_args()
    try:
        files = pinned_sources()
        files["ruler_checks.py"] = ((PAPER / "ruler_checks.py").read_bytes(), 0o100644)
        study = Path("experiments/paper-compression")
        for name in ("OrderedArrows.lean", "OrderedArrows.v", "Short.lean", "Short.v", "checks.py"):
            path = study / name
            files[path.as_posix()] = ((PAPER / path).read_bytes(), 0o100644)
        document, article, citations, sources, figures = render_paper(args.manuscript.resolve(), files)
        files.update({name: (content, 0o100644) for name, content in figures.items()})
        pages = {"index.html": article}
        pages.update({source_view_path(path): source_view(path, source) for path, source in sources.items()})
        files.update({path: (html.encode("utf-8"), 0o100644) for path, html in pages.items()})
        lean = sorted(name for name, path in citations.items() if path.startswith("lean/"))
        rocq = sorted(name for name, path in citations.items() if path.startswith("rocq/"))
        check_file = ["import Arithmetic", "", *(f"#check {name}" for name in lean), ""]
        files["CheckPaper.lean"] = ("\n".join(check_file).encode("utf-8"), 0o100644)
        imports = sorted({name.rsplit(".", 1)[0] for name in rocq})
        check_file = [*(f"Require {module}." for module in imports), ""]
        for name in rocq:
            check_file.extend([f"Check {name}.", f"Print Assumptions {name}."])
        files["CheckPaper.v"] = (("\n".join(check_file) + "\n").encode("utf-8"), 0o100644)
        check_links(pages, files, citations)
        archive = args.output.resolve()
        if args.html_only:
            write_zip(archive, files)
        else:
            pdf_name = args.manuscript.with_suffix(".pdf").name
            pdf_path = archive.with_name(pdf_name)
            if archive == pdf_path or pdf_path.is_dir():
                raise ValueError(f"Expected separate PDF and archive file paths, got {pdf_path} and {archive}")
            revision_time = run("git", "show", "-s", "--format=%ct", REVISION).decode().strip()
            print_figures = {
                str(Path(name).with_suffix(".pdf")): run("rsvg-convert", "--format=pdf", data=svg,
                    env={**os.environ, "SOURCE_DATE_EPOCH": revision_time})
                for name, svg in figures.items()
            }
            files[pdf_name] = (typeset_pdf(document, revision_time, print_figures, online=False), 0o100644)
            with TemporaryDirectory(dir=archive.parent) as staging:
                standalone = Path(staging) / pdf_name
                standalone.write_bytes(typeset_pdf(document, revision_time, print_figures, online=True))
                write_zip(archive, files)
                standalone.replace(pdf_path)
    except (OSError, ValueError) as error:
        parser.exit(1, f"{error}\n")
    print(f"{args.output} ({len(lean)} Lean and {len(rocq)} Rocq declarations in {len(sources)} modules, revision {REVISION})")


if __name__ == "__main__":
    main()
