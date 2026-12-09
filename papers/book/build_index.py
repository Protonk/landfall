"""Regenerate the library guide's source index, or use --check to verify it."""

import argparse
from collections import defaultdict
import os
from pathlib import Path
import re
import shlex
import sys


BOOK = Path(__file__).resolve().parent
ROOT = BOOK.parent.parent
GUIDE = BOOK / "library.md"
sys.path.insert(0, str(BOOK.parent))
from proof_declarations import declaration_lines, rocq_declaration_lines


CLIENT_SHELVES = {
    ".": "There and Back Again",
    "return": "What a Return Remembers",
    "optimal-recovery": "Which Number Should Dido Send?",
    "footprints": "A Ruler Made of Footprints",
    "what-must-be-put-right": "What Must Be Put Right",
    "which-way-is-out": "Which Way Is Out?",
    "when-to-tack": "When to Tack",
}


def lean_library():
    pending = ["Arithmetic"]
    seen = set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        path = ROOT / "formal" / (module.replace(".", "/") + ".lean")
        yield module, path
        pending.extend(re.findall(r"^import (Arithmetic(?:\.\w+)+)$", path.read_text(), re.M))


def rocq_library():
    base = ROOT / "rocq"
    for line in (base / "build-library.sh").read_text().splitlines():
        if line.startswith("compile "):
            _, directory, collection, *units = shlex.split(line)
            directory = base / directory.removeprefix("$src").lstrip("/")
            for unit in units:
                yield f"{collection}.{unit}", directory / f"{unit}.v"


def modules():
    for shelf, sources in (("Shared Lean library", lean_library()), ("Shared Rocq libraries", rocq_library())):
        for module, path in sources:
            yield shelf, module, path

    clients = ROOT / "clients"
    for path in sorted(clients.rglob("*")):
        if path.suffix in {".lean", ".v"}:
            shelf = CLIENT_SHELVES[str(path.parent.relative_to(clients))]
            module = f"Client.{path.stem}" if path.suffix == ".v" else path.stem
            yield shelf, module, path

    exercises = ROOT / "papers/there-and-back-again/experiments/paper-compression"
    for path in sorted(exercises.iterdir()):
        if path.suffix in {".lean", ".v"}:
            yield "There and Back Again", path.stem, path
    yield "What a Return Remembers", "Bookmark.Trace", ROOT / "rocq/Trace.v"
    yield "What a Return Remembers", "Continuation.Examples", ROOT / "rocq/continuation/Examples.v"


def render(manuscript):
    start = "<!-- generated index -->\n"
    end = "<!-- end generated index -->"
    if manuscript.count(start) != 1 or manuscript.count(end) != 1:
        raise ValueError("Expected one generated section in library.md")
    before, rest = manuscript.split(start)
    _, after = rest.split(end)
    shelves = defaultdict(list)
    references = {}
    for shelf, module, path in modules():
        relative = os.path.relpath(path, BOOK)
        source = path.read_text(encoding="utf-8")
        names = declaration_lines(source) if path.suffix == ".lean" else rocq_declaration_lines(module, source)
        links = []
        for name, line in names.items():
            url = f"{relative}#L{line}"
            if name in references:
                raise ValueError(f"Duplicate declaration {name} in {path}")
            references[name] = url
            links.append(f"[`{name}`]({url})")
        language = "Lean" if path.suffix == ".lean" else "Rocq"
        row = f"**{language}** [`{module}`]({relative})"
        if links:
            row += " — " + " · ".join(links)
        shelves[shelf].append((module, language, row))

    lines = []
    for shelf in ("Shared Lean library", "Shared Rocq libraries", *CLIENT_SHELVES.values()):
        entries = shelves[shelf]
        if not entries:
            raise ValueError(f"No sources for {shelf}")
        lines.extend(["<details>", f"<summary>{shelf} ({len(entries)} modules)</summary>", ""])
        for _, _, row in sorted(entries):
            lines.extend([row, ""])
        lines.extend(["</details>", ""])
    # These reference-style links also let editors cite a name in the introduction
    # without hand-maintaining a second set of line numbers.
    labels = set(re.findall(r"\]\[([\w.']+)\]", before + after))
    for name in sorted(labels):
        if name not in references:
            raise ValueError(f"The guide cites an unknown declaration: {name}")
        lines.append(f"[{name}]: {references[name]}")
    return before + start + "\n" + "\n".join(lines) + "\n\n" + end + after


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    source = GUIDE.read_text(encoding="utf-8")
    result = render(source)
    if args.check:
        if result != source:
            parser.exit(1, "Stale index. Run python3 papers/book/build_index.py\n")
    elif result != source:
        GUIDE.write_text(result, encoding="utf-8")


if __name__ == "__main__":
    main()
