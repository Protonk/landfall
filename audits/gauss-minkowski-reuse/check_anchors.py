"""Check that line-anchored links in the branch's accounts land on a declaration.

Run from the repository root:

    python3 -B audits/gauss-minkowski-reuse/check_anchors.py

In the three accounts and the handoff, a link labelled with a declaration name in backticks
must have that name on its line, and every other anchored link must land on a line that
starts a declaration, a docstring or a constant. Anchors in the README, the audit handoff
and the open questions are counted and not checked. The review's own anchors into its
artifacts are checked by the same rule.
"""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
NEW = ["GAUSS-MINKOWSKI.md", "CARRY-CELLS.md", "CHANGE-EVALUATION.md",
       "audits/GAUSS-MINKOWSKI-HANDOFF.md"]
OTHER = ["README.md", "AUDIT-HANDOFF.md", "OPEN-QUESTIONS.md"]
REVIEW = ["audits/GAUSS-MINKOWSKI-REUSE-REVIEW.md"]
LINK = re.compile(r"\[([^\]\[]+)\]\(([^)\s#]+)#L(\d+)(?:-L\d+)?\)")
STARTS = re.compile(r"\s*(def |class |theorem |private theorem |noncomputable def |structure "
                    r"|@dataclass|/--|\"\"\"|[A-Z_]+ = )")


def anchors(doc):
    text = (ROOT / doc).read_text(encoding="utf-8")
    for label, target, line in LINK.findall(text):
        if not target.startswith("http"):
            yield label, ((ROOT / doc).parent / target).resolve(), int(line)


def main():
    bad = 0
    groups = (("new accounts and handoff", NEW), ("README, audit handoff, questions", OTHER),
              ("this review", REVIEW))
    for group, docs in groups:
        count = named = 0
        for doc in docs:
            for label, path, line in anchors(doc):
                count += 1
                text = path.read_text(encoding="utf-8").splitlines()[line - 1]
                name = re.fullmatch(r"`([^`]+)`", label)
                if name:
                    named += 1
                    ok = name.group(1).split(".")[-1] in text
                else:
                    ok = bool(STARTS.match(text)) or group.startswith("README")
                if not ok:
                    bad += 1
                    print(f"{doc}: [{label}] -> {path.name}#L{line}: {text.strip()[:60]}")
        print(f"{group}: {count} line anchors, {named} labelled with a declaration name")
    print("anchors off their target:", bad)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
