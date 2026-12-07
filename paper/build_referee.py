#!/usr/bin/env python3
"""Build the referee ZIP from the repository root with python3 paper/build_referee.py.

Requires Git and Pandoc with native MathML output. The Git object database
must include the pinned revision. Rebuilding with the same inputs and tool
versions produces the same ZIP bytes.
"""

import argparse
from html import escape
from html.parser import HTMLParser
import json
from pathlib import Path
import posixpath
import re
import subprocess
from tempfile import NamedTemporaryFile
from urllib.parse import unquote, urlsplit
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


PAPER = Path(__file__).resolve().parent
ROOT = PAPER.parent
TITLE = "There and Back Again: Arithmetic Memory and Logarithmic Rigidity in a Game on the Circle"
REVISION = "131ab0981bf24dd51508195aaa6e760f9b8bd60b"
FORMAL_TREE = "a65567d6a4f1f6dd0073556b167f84caecfc4c6d"
IDENTIFIER = r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*"
LEAN_NAME = re.compile(rf"Landfall\.{IDENTIFIER}")
LEAN_CITATION = re.compile(r"\.\./(formal/(?:[\w]+/)*[\w]+\.lean)#L([1-9][0-9]*)")
PROJECT_REPOSITORIES = {"landfall", "sliderule", "benford", "wedoincircles", "bidder"}
DECLARATION = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:noncomputable |protected |unsafe |partial |local |scoped )*"
    rf"(?:abbrev|axiom|class|def|inductive|lemma|opaque|structure|theorem)\s+({IDENTIFIER})(?=[\s:({{\[]|$)"
)
SCOPE = re.compile(rf"^(?:noncomputable )?(namespace|section|end)(?:\s+({IDENTIFIER}))?\s*$")
LEAN_TOKEN = re.compile(r'/-|--[^\n]*|"(?:[^"\\\n]|\\.)*"')
BLOCK_COMMENT_TOKEN = re.compile(r"/-|-/")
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


def run(*command, data=None):
    result = subprocess.run(command, cwd=ROOT, input=data, capture_output=True, check=False)
    if result.returncode:
        raise ValueError(f"{' '.join(command)}\n{result.stderr.decode().strip()}")
    return result.stdout


def pinned_sources():
    git = ("git", "--no-replace-objects")
    tree = run(*git, "rev-parse", f"{REVISION}:formal").decode().strip()
    if tree != FORMAL_TREE:
        raise ValueError(f"Expected formal tree {FORMAL_TREE}, found {tree}")
    entries = run(*git, "ls-tree", "-rz", tree).decode().rstrip("\0").split("\0")
    files = {}
    for entry in entries:
        description, path = entry.split("\t", 1)
        mode, kind, oid = description.split()
        if kind != "blob" or mode not in {"100644", "100755"}:
            raise ValueError(f"Unsupported entry in pinned formal tree: {entry}")
        files[f"formal/{path}"] = (run(*git, "cat-file", "blob", oid), int(mode, 8))
    return files


def lean_statements(source):
    """Yield source lines with Lean comments removed and line numbers preserved."""
    depth = 0
    for line in source.split("\n"):
        cursor = 0
        visible = []
        while cursor < len(line):
            token = (BLOCK_COMMENT_TOKEN if depth else LEAN_TOKEN).search(line, cursor)
            if not depth:
                visible.append(line[cursor:token.start()] if token else line[cursor:])
            if not token or token[0].startswith("--"):
                break
            cursor = token.end()
            if token[0] == "/-":
                depth += 1
                visible.append(" ")
            elif token[0] == "-/":
                depth -= 1
            else:
                visible.append(token[0])
        yield "".join(visible)


def declaration_lines(source):
    scopes = []
    declarations = {}
    for line_number, line in enumerate(lean_statements(source), 1):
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
    errors = []
    for node in pandoc_nodes(document):
        if node.get("t") != "Link":
            continue
        _, label, target = node["c"]
        url = target[0]
        match = LEAN_CITATION.fullmatch(url)
        title = target[1]
        name = title if LEAN_NAME.fullmatch(title) else citation_label(label)
        if not match:
            if LEAN_NAME.fullmatch(name):
                errors.append(f"{name} must link to its declaration in the pinned formal tree, found {url}")
            continue
        path, line = match.groups()
        if not LEAN_NAME.fullmatch(name):
            errors.append(f"{url} requires a fully qualified Lean declaration name in its title or link text")
            continue
        if path not in sources:
            errors.append(f"{url} is absent from pinned formal tree {FORMAL_TREE}")
            continue
        if path not in cited_sources:
            cited_sources[path] = sources[path][0].decode("utf-8")
            module_declarations[path] = declaration_lines(cited_sources[path])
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
        raise ValueError("The manuscript has no Lean declaration citations")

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
    return html, citations, cited_sources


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
    return f"lean/{path.removeprefix('formal/')}.html"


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
  <a href="{escape(raw_url)}" download>Raw Lean source</a>
</nav>
<main>
<h1>{escape(path)}</h1>
<p>Formal Git tree <code>{FORMAL_TREE}</code></p>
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
            if LEAN_NAME.fullmatch(title):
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
            if LEAN_NAME.fullmatch(name):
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
                errors.append(f"{page.path}: {name} must link to its declaration in the pinned formal tree")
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
    args = parser.parse_args()
    try:
        files = pinned_sources()
        article, citations, sources = render_paper(args.manuscript.resolve(), files)
        pages = {"index.html": article}
        pages.update({source_view_path(path): source_view(path, source) for path, source in sources.items()})
        files.update({path: (html.encode("utf-8"), 0o100644) for path, html in pages.items()})
        check_file = ["import Arithmetic", "", *(f"#check {name}" for name in sorted(citations)), ""]
        files["CheckPaper.lean"] = ("\n".join(check_file).encode("utf-8"), 0o100644)
        check_links(pages, files, citations)
        write_zip(args.output.resolve(), files)
    except (OSError, ValueError) as error:
        parser.exit(1, f"{error}\n")
    print(f"{args.output} ({len(citations)} declarations in {len(sources)} modules, formal tree {FORMAL_TREE})")


if __name__ == "__main__":
    main()
