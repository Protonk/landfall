"""Collect the local casts and their proof notes, grouped by character."""

import argparse
import os
from pathlib import Path
import re
from urllib.parse import urlsplit, urlunsplit


HERE = Path(__file__).resolve().parent
OUTPUT = HERE / "dramatis-personae.md"
PAPERS = (
    ("There and Back Again", "there-and-back-again/THERE-AND-BACK-AGAIN.md"),
    ("What a Return Remembers", "return-remembers/WHAT-A-RETURN-REMEMBERS.md"),
    ("Which Number Should Dido Send?", "optimal-recovery/WHICH-NUMBER-SHOULD-DIDO-SEND.md"),
    ("Rounded-lap paper (untitled)", "footprints/footprints.md"),
    ("What Must Be Put Right", "what-must-be-put-right/WHAT-MUST-BE-PUT-RIGHT.md"),
)
PEOPLE = ("Alice", "Eve", "Dido")


def entries(source, heading):
    text = source.read_text(encoding="utf-8")
    section = re.search(rf"^#+ {re.escape(heading)}$", text, re.MULTILINE)
    if not section:
        raise ValueError(f"Missing {heading!r} in {source}")
    body = re.split(r"^#+ ", text[section.end():], maxsplit=1, flags=re.MULTILINE)[0]
    result = {}
    for paragraph in re.split(r"\n\s*\n", body.strip()):
        name = re.match(r"^\*\*(Alice|Eve|Dido)\*\*", paragraph)
        if name:
            person = name.group(1)
            if person in result:
                raise ValueError(f"Two entries for {person} in {source} under {heading}")
            result[person] = paragraph
    if set(result) != set(PEOPLE):
        raise ValueError(f"Incomplete cast in {source} under {heading}: {list(result)}")
    return result


def links_from_map(paragraph, source):
    def rebase(match):
        uri = urlsplit(match.group(1))
        if uri.scheme or uri.netloc:
            return match.group()
        target = source.parent / uri.path if uri.path else source
        if not target.is_file():
            raise ValueError(f"Broken link in {source}: {uri.geturl()}")
        path = os.path.relpath(target, HERE)
        return "](" + urlunsplit(("", "", path, uri.query, uri.fragment)) + ")"

    return re.sub(r"\]\(([^)\s]+)\)", rebase, paragraph)


def render():
    papers = []
    for title, filename in PAPERS:
        source = HERE.parent / filename
        guide = source.with_name("README.md")
        papers.append((title, source, entries(source, "Dramatis personae"),
                       guide, entries(guide, "Cast and proofs")))

    lines = [
        "# Shared dramatis personae",
        "",
        "A working cast for agreement across five papers. Each quotation comes from the "
        "local introduction. The passage beneath it follows that person into the particular "
        "game and gives the evidence for what they may see, keep or decide. The earlier "
        "*Landfall* is their antecedent. [Earlier manuscript](https://github.com/Protonk/"
        "SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md)",
        "",
    ]
    for person in PEOPLE:
        lines.extend([f"## {person}", ""])
        for title, source, cast, guide, evidence in papers:
            local = os.path.relpath(source, HERE)
            quote = links_from_map(cast[person], source).replace("\n", "\n> ")
            proof = links_from_map(evidence[person], guide)
            lines.extend([f"### {title}", "", f"> {quote}", "",
                          f"{proof} · [Local cast]({local}#dramatis-personae)", ""])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the published cast for drift")
    args = parser.parse_args()
    document = render()
    if args.check:
        if not OUTPUT.is_file() or OUTPUT.read_text(encoding="utf-8") != document:
            parser.exit(1, "Regenerate the shared cast with python3 papers/coordination/build_cast.py\n")
    else:
        OUTPUT.write_text(document, encoding="utf-8")


if __name__ == "__main__":
    main()
