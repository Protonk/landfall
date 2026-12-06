"""Rebuild the Section I figures with Python 3 and rsvg-convert (librsvg).

Run python3 figures/section-i/draw.py. The editable worksheet is the-circle.svg.
After direct edits in a vector editor, export those edits from this directory with
rsvg-convert --format pdf --output reader-proof.pdf the-circle.svg.
"""

from math import pi
import os
from pathlib import Path
import subprocess
import xml.etree.ElementTree as ET


HERE = Path(__file__).resolve().parent
REV = "8481bb6eaf096afbd041e0477a665791c8d43159"
PAPER = f"https://github.com/Protonk/landfall/blob/{REV}/paper/THERE-AND-BACK-AGAIN.md"

# All geometry uses one point scale. Set 2πr equal to the rectangle's
# perimeter before either outline is drawn.
UNIT = 37.5
LONG, SHORT = 5, 1
R = (LONG + SHORT) * UNIT / pi
LEFT, RIGHT = 39, 573
LAND = "#e3e3e3"
INK = "#191919"
XLINK = "http://www.w3.org/1999/xlink"
ET.register_namespace("xlink", XLINK)


def node(parent, tag, **attrs):
    return ET.SubElement(parent, tag, {k.replace("_", "-"): str(v) for k, v in attrs.items()})


def text(parent, x, y, words, kind="body", anchor="start"):
    element = node(parent, "text", x=x, y=y, text_anchor=anchor)
    element.set("class", kind)
    element.text = words
    return element


def paragraph(parent, x, y, rows, leading=15, kind="body"):
    for i, row in enumerate(rows):
        text(parent, x, y + leading * i, row, kind)


def rule(parent, x, y, end, weight=0.6, ink="#929292"):
    node(parent, "line", x1=x, y1=y, x2=end, y2=y, stroke=ink, stroke_width=weight)


def page(role):
    root = ET.Element("svg", xmlns="http://www.w3.org/2000/svg", width="8.5in",
                      height="11in", viewBox="0 0 612 792")
    node(root, "title").text = f"There and Back Again — The circle — {role}"
    css = node(root, "style")
    css.text = """
    text { font-family: Arial, 'Liberation Sans', sans-serif; fill: #191919; }
    .body { font-size: 12px; }
    .head { font: 26px Georgia, 'Liberation Serif', serif; }
    .question { font: 15px Georgia, 'Liberation Serif', serif; }
    .math { font-size: 13px; }
    .running { font-size: 9px; font-weight: bold; letter-spacing: 0.9px; }
    .small { font-size: 10.5px; }
    .col { font-size: 10px; font-weight: bold; }
    .foot { font-size: 9px; }
    """
    text(root, LEFT, 29, "THERE AND BACK AGAIN", "running")
    text(root, RIGHT, 29, "SECTION I   /   THE CIRCLE", "running", "end")
    rule(root, LEFT, 39, RIGHT, 0.75, INK)
    return root


def source_form(parent, x, y, fill):
    # Both instances inherit the same stroke and differ only in interior paint.
    node(parent, "use", x=x, y=y, fill=fill, stroke=INK, stroke_width=1.35,
         **{f"{{{XLINK}}}href": "#rim"})


def shore(parent):
    g = node(parent, "g", id="dido-buys-an-island")
    text(g, LEFT, 70, "Dido buys an island", "head")
    paragraph(g, LEFT, 92, [
        "Both shores are the same length. The merchant tells Dido how far it is around his island.",
        "Has he told her how much land she is buying?",
    ])
    cx, cy = 146, 191
    source_form(g, cx, cy, LAND)
    width, height = LONG * UNIT, SHORT * UNIT
    node(g, "rect", id="long-island", x=423 - width / 2, y=cy - height / 2,
         width=width, height=height, fill=LAND, stroke=INK, stroke_width=1.35)


def halfway(parent):
    g = node(parent, "g", id="put-a-finger-halfway-around")
    text(g, LEFT, 309, "Put a finger halfway around", "head")
    cx, cy = 146, 416
    source_form(g, cx, cy, "none")
    node(g, "circle", id="home", cx=cx, cy=cy - R, r=3.3, fill=INK)
    text(g, cx, cy - R - 9, "set out at 1, come home at 2.", "small", "middle")
    paragraph(g, 263, 343, [
        "Keep the circular shore. Start two fingertips at the dot.",
        "Trace in opposite directions, covering equal lengths",
        "until your fingertips meet.",
    ])
    paragraph(g, 263, 398, [
        "Keep a finger there. Give Alice a label that makes the",
        "differences equal, then one that makes the ratios equal.",
    ])
    for y, wording in [(445, "Equal differences:"), (474, "Equal ratios:")]:
        text(g, 263, y, wording, "math")
        rule(g, 379, y + 1, RIGHT)
    text(g, 263, 501, "Why can both labels belong at this place?")


def trials(parent):
    g = node(parent, "g", id="try-each-label-twice")
    text(g, LEFT, 544, "Try each label twice", "head")
    paragraph(g, LEFT, 568, [
        "Use each label above for both moves of its row. Predict both endings before you calculate.",
        "On each move Eve multiplies by that label. If the product reaches or exceeds 2, she halves it.",
    ])
    centers = (194, 268, 345, 445, 543)
    text(g, LEFT, 614, "Multiplier", "col")
    for x, wording in zip(centers, ["Predicted end", "Start", "First arrival", "Second product", "Ending"]):
        text(g, x, 614, wording, "col", "middle")
    rule(g, LEFT, 622, RIGHT)
    for y, wording in [(648, "Difference label"), (682, "Ratio label")]:
        row = node(g, "g")
        text(row, LEFT, y, wording)
        text(row, centers[1], y, "1", "math", "middle")
        for i, half_width in [(0, 33), (2, 34), (3, 44), (4, 30)]:
            rule(row, centers[i] - half_width, y + 2, centers[i] + half_width)
    text(g, LEFT, 719, "On the second move, which product passes 2, and which reaches 2 exactly?", "question")
    rule(g, LEFT, 748, RIGHT)


def reader():
    root = page("Reader proof")
    defs = node(root, "defs")
    node(defs, "circle", id="rim", cx=0, cy=0, r=R)
    shore(root)
    rule(root, LEFT, 277, RIGHT, 0.55, "#b6b6b6")
    halfway(root)
    rule(root, LEFT, 513, RIGHT, 0.55, "#b6b6b6")
    trials(root)
    return root


def key():
    root = page("Writer’s key")
    text(root, LEFT, 77, "Writer’s key", "head")
    text(root, LEFT, 117, "Dido buys an island", "question")
    paragraph(root, LEFT, 143, [
        "The rectangle is 5 by 1. Its perimeter is 2(5 + 1) = 12 and its area is 5.",
        "At the same scale, the circle has radius 6/π, circumference 12, and area 36/π.",
        "The two possible purchases already give different acreages for the merchant’s figure.",
    ], 19)
    paragraph(root, LEFT, 210, [
        "The theorem in §1.1 supplies the upper bound. For a simple closed shore of length L,",
        "the area is at most L²/(4π). The circle alone attains it.",
    ], 17)
    rule(root, LEFT, 254, RIGHT)

    text(root, LEFT, 287, "Put a finger halfway around", "question")
    paragraph(root, LEFT, 313, [
        "At the first meeting after departure, the two traced arcs together make the whole rim.",
        "The fingers have covered equal lengths, so each has traced half the shore.",
    ], 17)
    text(root, LEFT, 369, "Equal differences", "col")
    text(root, 316, 369, "Equal ratios", "col")
    text(root, LEFT, 397, "3/2 − 1 = 2 − 3/2 = 1/2", "math")
    text(root, 316, 397, "√2 / 1 = 2 / √2 = √2", "math")
    paragraph(root, LEFT, 434, [
        "The finger stays in one place for both answers. Alice writes 3/2 when she divides",
        "the difference into equal parts, or √2 when she divides the ratio into equal factors.",
    ], 17)
    rule(root, LEFT, 476, RIGHT)

    text(root, LEFT, 509, "Try each label twice", "question")
    xs = (39, 119, 233, 372, 470)
    for x, s in zip(xs, ["Multiplier", "First move", "Second product", "Compare with 2", "After halving"]):
        text(root, x, 541, s, "col")
    rule(root, LEFT, 550, RIGHT)
    for y, row in [(577, ("3/2", "1 × 3/2 = 3/2", "(3/2) × (3/2) = 9/4", "9/4 > 2", "(9/4)/2 = 9/8")),
                   (610, ("√2", "1 × √2 = √2", "√2 × √2 = 2", "2 = 2", "2/2 = 1"))]:
        for x, s in zip(xs, row):
            text(root, x, y, s, "body")
    paragraph(root, LEFT, 650, [
        "Both second products trigger a halving. At 9/4 Eve has passed home and ends at 9/8.",
        "At 2 she lands exactly at home and ends at 1.",
    ], 18)

    rule(root, LEFT, 715, RIGHT)
    for x, name, start, end in [(LEFT, "§1.1  Dido buys an island", 41, 47),
                                (208, "§1.2  Put 1 and 2 at the same mark", 49, 53),
                                (422, "§1.3  Try the proposed halfway", 55, 57)]:
        link = node(root, "a", **{f"{{{XLINK}}}href": f"{PAPER}#L{start}-L{end}"})
        text(link, x, 738, name, "foot")
    text(root, LEFT, 759, f"Manuscript checkout   /   {REV}", "foot")
    return root


def serialize(root):
    ET.indent(root, space="  ")
    return ET.tostring(root, encoding="utf-8", xml_declaration=True) + b"\n"


def export_pdf(data, filename):
    # Cairo uses SOURCE_DATE_EPOCH for repeatable PDF metadata.
    env = dict(os.environ, SOURCE_DATE_EPOCH="0")
    subprocess.run(["rsvg-convert", "--format", "pdf", "--output", str(HERE / filename)],
                   input=data, check=True, env=env)


if __name__ == "__main__":
    artwork = serialize(reader())
    (HERE / "the-circle.svg").write_bytes(artwork)
    export_pdf(artwork, "reader-proof.pdf")
    export_pdf(serialize(key()), "writers-key.pdf")
