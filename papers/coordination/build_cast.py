"""Publish the shared cast and check the local introductions and proof notes."""

import argparse
from pathlib import Path
import re
from urllib.parse import urlsplit


HERE = Path(__file__).resolve().parent
OUTPUT = HERE / "dramatis-personae.md"
PAPERS = (
    ("There and Back Again", "there-and-back-again/THERE-AND-BACK-AGAIN.md"),
    ("What a Return Remembers", "return-remembers/WHAT-A-RETURN-REMEMBERS.md"),
    ("Which Number Should Dido Send?", "optimal-recovery/WHICH-NUMBER-SHOULD-DIDO-SEND.md"),
    ("Rounded-lap paper (untitled)", "footprints/footprints.md"),
    ("What Must Be Put Right", "what-must-be-put-right/WHAT-MUST-BE-PUT-RIGHT.md"),
)
PEOPLE = {"Alice", "Eve", "Dido"}

SHARED_CAST = """# Shared dramatis personae

## Alice

Alice fixes one ruler for a payment trial. For a late bit query she writes her
message while she can see the dividers in the head. Dido chooses the continuation
and bit index after the head is taken away.

## Eve

Eve multiplies from the landing she kept and halves when the product reaches or
exceeds two. On a rounded lap she rounds down before moving again. She selects
a called return at its opening and reports its length at its close. In the
ledger a clerk appends the announced digit to Alice’s actual head.

## Dido

Dido’s string fixes the perimeter of the enclosure. With a carry tape she can
send a fraction. As a recipient she uses the record and the prior information
the game lets her keep. In the ledger she writes in the box named by her order.

For a payment total, subtract the opening mark from the closing mark and add the
wraps. On a called return the controller counts contact through each arrival,
then rearms one saved piece ahead of the actual held mark. Only the all-reached
bit goes from controller to judge. If it is true and the total equals the saved
piece times the number of moves, every move paid that piece.

## Counting a row

Alice and Dido count marks strictly below a label and divide by the number of
marks in their row. Alice uses all the native notches at a native notch. Dido
uses the departure slips from a complete lap at any real label in $[1,2)$.

## At the pegs

Eve has the counter and the sign. Dido chooses where to put the two pegs.
The reader wires the lamps and gets to name the first tick from which the
outside lamp stays lit. In the last trial each partner has only a finite slip
and gets to choose how the tape continues.

## On watch

Paintapu gave the order to tack in the tradition related by David Lewis.
In the hoop game a dealer turns the field. A navigator sees two looks,
registers them against the bow and sends the crew the order they asked for.
Either partner can take the first hoop away.
"""


def check_entries(source, heading):
    text = source.read_text(encoding="utf-8")
    section = re.search(rf"^#+ {re.escape(heading)}$", text, re.MULTILINE)
    if not section:
        raise ValueError(f"Missing {heading!r} in {source}")
    body = re.split(r"^#+ ", text[section.end():], maxsplit=1, flags=re.MULTILINE)[0]
    found = set()
    for paragraph in re.split(r"\n\s*\n", body.strip()):
        name = re.match(r"^\*\*(Alice|Eve|Dido)\*\*", paragraph)
        if not name:
            continue
        person = name.group(1)
        if person in found:
            raise ValueError(f"Two entries for {person} in {source} under {heading}")
        found.add(person)
        for link in re.findall(r"\]\(([^)\s]+)\)", paragraph):
            uri = urlsplit(link)
            if uri.scheme or uri.netloc:
                continue
            target = source.parent / uri.path if uri.path else source
            if not target.is_file():
                raise ValueError(f"Broken link in {source}: {link}")
    if found != PEOPLE:
        raise ValueError(f"Incomplete cast in {source} under {heading}: {sorted(found)}")


def render():
    lines = [SHARED_CAST, "## Local casts and proofs", ""]
    for title, filename in PAPERS:
        local = Path("..") / filename
        guide = local.with_name("README.md")
        check_entries(HERE / local, "Dramatis personae")
        check_entries(HERE / guide, "Cast and proofs")
        lines.append(f"- [{title}]({local.as_posix()}#dramatis-personae) · "
                     f"[Cast and proofs]({guide.as_posix()}#cast-and-proofs)")
    for title, filename in (
        ("Which Way Is Out?", "which-way-is-out/WHICH-WAY-IS-OUT.md"),
        ("When to Tack: Waves and Wavelets in Paintapu’s field", "when-to-tack/WHEN-TO-TACK.md"),
    ):
        local = Path("..") / filename
        guide = local.with_name("README.md")
        if not (HERE / local).is_file() or "## What the kernels check" not in (HERE / guide).read_text():
            raise ValueError(f"Missing opening or proof notes for {title}")
        lines.append(f"- [{title}]({local.as_posix()}) · "
                     f"[What the kernels check]({guide.as_posix()}#what-the-kernels-check)")
    lines.extend(["", "[Earlier *Landfall* manuscript](https://github.com/Protonk/SlideRule/blob/"
                  "f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md)", ""])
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
