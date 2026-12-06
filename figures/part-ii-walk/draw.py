"""Build the §2 pencil proofs with Python 3 and rsvg-convert (librsvg).

Run python3 figures/part-ii-walk/draw.py. It shares the accepted Section I
rim, type styles and SVG helpers. Each reader page is directly editable.
To print direct SVG edits, run the following in this directory:
rsvg-convert -f pdf -o reader-proof.pdf lift.svg seam.svg representatives.svg
"""

from fractions import Fraction
from math import cos, log2, sin, tau
import os
from pathlib import Path
import re
from runpy import run_path
import subprocess
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import xml.etree.ElementTree as ET


HERE = Path(__file__).resolve().parent
SECTION_I = HERE.parent / "section-i"
base = SimpleNamespace(**run_path(str(SECTION_I / "draw.py")))
node, text, para, rule = base.node, base.text, base.paragraph, base.rule
LEFT, RIGHT, R, INK = base.LEFT, base.RIGHT, base.R, base.INK
TURN = tau * R
REV = "9770bf2a9e82b49c41fb35bfdb39f54e3b90e8cb"
PAPER = f"https://github.com/Protonk/landfall/blob/{REV}/paper/THERE-AND-BACK-AGAIN.md"
STYLE = ET.parse(SECTION_I / "the-circle.svg").getroot().find("{*}style").text


def page(title, section, role):
    root = ET.Element("svg", xmlns="http://www.w3.org/2000/svg", width="8.5in",
                      height="11in", viewBox="0 0 612 792")
    node(root, "title").text = f"There and Back Again — {section} — {title}"
    node(root, "style").text = STYLE
    node(node(root, "defs"), "circle", id="rim", cx=0, cy=0, r=R)
    text(root, LEFT, 29, "THERE AND BACK AGAIN", "running")
    text(root, RIGHT, 29, f"PART II   /   {section}", "running", "end")
    rule(root, LEFT, 39, RIGHT, 0.75, INK)
    text(root, LEFT, 75, title, "head")
    text(root, RIGHT, 765, role, "foot", "end")
    return root


def line(g, x1, y1, x2, y2, width=1, ink=INK, **attrs):
    return node(g, "line", x1=x1, y1=y1, x2=x2, y2=y2, stroke=ink, stroke_width=width, **attrs)


def dot(g, x, y, r):
    node(g, "circle", cx=x, cy=y, r=r, fill=INK)


def math_line(g, x, y, words, kind="math"):
    """Set exponents in editable SVG text, including letters without Unicode superscripts."""
    parts = re.split(r"\^\{([^}]+)\}", words)
    element = text(g, x, y, parts[0], kind)
    for exponent, rest in zip(parts[1::2], parts[2::2]):
        span = node(element, "tspan", baseline_shift="super", font_size="75%")
        span.text, span.tail = exponent, rest


def field(g, x, y, words, left, right):
    text(g, x, y, words)
    rule(g, left, y + 2, right)


def cover(g, y):
    line(g, LEFT, y, RIGHT, y, 0.7, "#777", stroke_dasharray="3.5 3")


def rim(g, cx, cy):
    base.source_form(g, cx, cy, "none")
    dot(g, cx, cy - R, 3.3)


def point(cx, cy, phase, radius=R):
    return cx + radius * sin(tau * phase), cy - radius * cos(tau * phase)


def windows(g, y, links):
    # Pinned manuscript links also survive as PDF link annotations.
    for x, name, start, end in links:
        a = node(g, "a", **{f"{{{base.XLINK}}}href": f"{PAPER}#L{start}-L{end}"})
        text(a, x, y, name, "foot")


# Coordinates on the lift are in turns; at actual size its unit is exactly
# the circumference of the accepted hoop.
STRIDE = log2(3 / 2)
PHASE = log2(9 / 8)
ZERO = 42


def lift_line(g, y, worked=False):
    seam = ZERO + TURN
    end = seam + PHASE * TURN
    first = ZERO + STRIDE * TURN
    line(g, ZERO, y, end, y, 1.25)
    for x in (ZERO, seam):
        line(g, x, y - 7, x, y + 7)
    for x in (first, end):
        dot(g, x, y, 2.7)
    text(g, ZERO, y + 23, "0", "small", "middle")
    text(g, first, y + 23, "move 1", "small", "middle")
    text(g, seam, y + 23, "1 turn", "small", "middle")
    text(g, end, y + 23, "move 2", "small", "end")
    text(g, end, y - 14, "1 + log₂(9/8)", "math", "end")
    if worked:
        phase = ZERO + PHASE * TURN
        line(g, phase, y - 6, phase, y + 6)
        text(g, phase, y - 14, "log₂(9/8)", "math", "middle")
        for a, b in ((ZERO, phase), (seam, end)):
            line(g, a, y + 35, b, y + 35)
            for edge in (a, b):
                line(g, edge, y + 32, edge, y + 38)


def lift_page():
    g = page("Where did the whole turn go?", "§§2.1–2.2", "Reader   /   1")
    text(g, LEFT, 105, "Cover everything below the dotted line with a spare sheet.", "col")
    para(g, LEFT, 131, [
        "Eve starts at 1. Her first multiplication by 3/2 gives 3/2, with no halving. Make move 2.",
        "Multiply by 3/2. If the product reaches or exceeds 2, halve it and write 1. Otherwise keep",
        "the product and write 0. The number you enter is where the next move starts.",
    ], 16)
    field(g, LEFT, 194, "Product", 91, 183)
    field(g, 210, 194, "Entered arrival", 304, 388)
    field(g, 416, 194, "Halving bit", 485, RIGHT)
    field(g, LEFT, 224, "Move 3. Enter the next arrival", 216, 332)
    field(g, 360, 224, "and write its bit", 455, RIGHT)
    cover(g, 247)
    reveal = node(g, "g", id="read-the-same-arrival")
    cx, cy = 146, 355
    rim(reveal, cx, cy)
    text(reveal, cx, cy - R - 10, "home", "small", "middle")
    for phase, s, dx, dy, anchor in [(STRIDE, "3/2", -9, 12, "end"), (PHASE, "9/8", 10, 0, "start")]:
        x, y = point(cx, cy, phase)
        dot(reveal, x, y, 2.8)
        text(reveal, x + dx, y + dy, s, "math", anchor)
    text(reveal, 273, 291, "Find the second arrival on the rim", "question")
    para(reveal, 273, 318, [
        "Here a label x sits log₂ x turns clockwise from home.",
        "Start at home and trace to 3/2. Follow the next",
        "move across home to your move-2 label.",
    ], 17)
    para(reveal, 273, 382, [
        "Keep one finger there. With the other, find the",
        "same arrival on the line below.",
    ], 17)
    text(reveal, LEFT, 459, "Cut at home and lay out the turns", "question")
    para(reveal, LEFT, 482, [
        "From 0 to 1 the line is one rim long. Bracket the completed turn. Run a pencil from the",
        "second home mark to Eve’s second arrival. That extra length is her phase within the turn.",
    ], 16)
    lift_line(reveal, 540)
    para(reveal, LEFT, 600, [
        "Put the corner of a paper edge at 1 turn. Mark the arrival on the edge. Slide the corner",
        "back to 0 and pencil in the phase tick. What did the slide take away?",
    ], 16)
    field(reveal, LEFT, 648, "Whole turns completed", 180, 276)
    field(reveal, 304, 648, "Phase in turns", 392, RIGHT)
    rule(reveal, LEFT, 673, RIGHT)
    text(reveal, LEFT, 697, "At the board  ·  Can the walk return exactly?", "question")
    math_line(reveal, LEFT, 719, "Recall the Section I multipliers. Home after q > 0 moves and p halvings means m^{q} = 2^{p}.", "small")
    text(reveal, LEFT, 736, "Which trial gives that equality? Could any positive number of moves give it for 3/2?", "small")
    return g


ARRIVALS = ((12, 19), (41, 64), (53, 84))
ZOOM = 20
WINDOW = Fraction(1, 40)
HOME_X = 306


def seam_offset(n, exponent):
    x = Fraction(3**n, 2**exponent)
    # The chart straddles a copy of home. A label near 2 approaches from
    # below; express it relative to that copy, one full turn back.
    return log2(x / 2 if x > Fraction(3, 2) else x)


def seam_window(g, y, worked=False):
    half = float(WINDOW) * TURN * ZOOM
    line(g, HOME_X - half, y, HOME_X + half, y, 1.25)
    for sign, s in [(-1, "before home"), (1, "past home")]:
        text(g, HOME_X + sign * half / 2, y - 25, s, "small", "middle")
        x = HOME_X + sign * half
        line(g, x, y - 4, x, y + 4)
    line(g, HOME_X, y - 13, HOME_X, y + 11, 1.4)
    text(g, HOME_X, y - 25, "home", "col", "middle")
    for n, e in ARRIVALS:
        x = HOME_X + ZOOM * TURN * seam_offset(n, e)
        line(g, x, y - 5, x, y + 6)
        if worked:
            text(g, x, y + 24, str(n), "math", "middle")
        else:
            rule(g, x - 19, y + 29, x + 19)


def seam_page():
    g = page("Which side of home?", "§2.3", "Reader   /   2")
    para(g, LEFT, 105, ["Put a pencil on home. Three arrivals on the 3/2 walk lie close to its tip.",
                        "Follow the rim clockwise. A label near 2 approaches home. A label just above 1 has passed it."], 17)
    cx, cy = 146, 230
    rim(g, cx, cy)
    for n, e in ARRIVALS:
        t = seam_offset(n, e)
        line(g, *point(cx, cy, t, R - 4), *point(cx, cy, t, R + 1), 0.8)
    p1, p2 = point(cx, cy, -WINDOW, R + 10), point(cx, cy, WINDOW, R + 10)
    node(g, "path", d=f"M {p1[0]} {p1[1]} A {R+10} {R+10} 0 0 1 {p2[0]} {p2[1]}",
         fill="none", stroke=INK, stroke_width=0.7)
    for t in (-WINDOW, WINDOW):
        line(g, *point(cx, cy, t, R + 7), *point(cx, cy, t, R + 13), 0.7)
    for x, label in [(257, "Arrival"), (320, "Entered label x"), (423, "Exact bounds")]:
        text(g, x, 178, label, "col")
    rule(g, 257, 187, RIGHT)
    for y, parts in [(213, ("12", "3¹²/2¹⁹", "257/256 < x < 65/64")),
                     (244, ("41", "3⁴¹/2⁶⁴", "63/32 < x < 127/64")),
                     (275, ("53", "3⁵³/2⁸⁴", "1 < x < 257/256"))]:
        for x, s in zip((257, 320, 423), parts):
            text(g, x, y, s)
    text(g, LEFT, 343, "Open the short arc across the seam", "question")
    para(g, LEFT, 371, ["The bracket above spans 1/40 turn on each side of home. Below, that same arc is straightened",
                       "and enlarged twentyfold. Use the fractions to identify the three arrivals. Write each arrival",
                       "number under its tick."], 16)
    seam_window(g, 470)
    field(g, LEFT, 546, "Which arrival still has a little way to go before home?", 349, RIGHT)
    field(g, LEFT, 582, "Of the two just past home, which is closer?", 297, RIGHT)
    rule(g, LEFT, 613, RIGHT)
    text(g, LEFT, 643, "If I choose the arc", "question")
    para(g, LEFT, 670, ["Suppose I choose a smaller open arc and a later starting move. How small would the gaps",
                       "between sampled arrivals have to be to guarantee a visit inside my arc?"], 17)
    rule(g, LEFT, 725, RIGHT)
    return g


def number_line(g, y, start, worked=False):
    x1, step = 95, 113
    line(g, x1 - 26, y, x1 + 2 * step + 25, y, 1)
    for k in (1, 2, 3):
        x = x1 + (k - 1) * step
        line(g, x, y - 4, x, y + 5)
        text(g, x, y + 22, str(k), "small", "middle")
    x = x1 + (start - 1) * step
    dot(g, x, y, 3)
    if worked:
        line(g, x, y - 10, x + step, y - 10)
        line(g, x + step - 6, y - 13, x + step, y - 10)
        line(g, x + step - 6, y - 7, x + step, y - 10)


def representatives_page():
    g = page("One mark on the rim", "§2.4", "Reader   /   3")
    text(g, LEFT, 106, "Cover everything below the dotted line. The dot is all you receive.", "col")
    rim(g, 146, 224)
    text(g, 268, 195, "Put your pencil on the dot.", "question")
    text(g, 268, 226, "Add one. Where should the pencil go?", "question")
    text(g, 268, 264, "My first answer", "small")
    rule(g, 268, 292, RIGHT)
    cover(g, 331)
    reveal = node(g, "g", id="uncover-representatives")
    text(reveal, LEFT, 371, "Uncover the starting number", "head")
    para(reveal, LEFT, 403, ["Each line gives a possible number behind the very same dot. From the filled starting point,",
                         "draw a one-unit step to the right. Write the sum. To read its rim label, halve the sum",
                         "until it lies in [1, 2)."], 17)
    text(reveal, 68, 484, "On the ordinary number line", "col")
    text(reveal, 391, 484, "Sum", "col")
    text(reveal, 481, 484, "Rim label", "col")
    for y, start in [(521, 1), (591, 2)]:
        number_line(reveal, y, start)
        rule(reveal, 391, y + 1, 453)
        rule(reveal, 481, y + 1, RIGHT)
    rule(reveal, LEFT, 642, RIGHT)
    text(reveal, LEFT, 678, "What would you have to send along with the dot to settle the addition?", "question")
    rule(reveal, LEFT, 721, RIGHT)
    return g


def key_lift():
    g = page("The turn carried onto the line", "§§2.1–2.2", "Writer’s key   /   1")
    text(g, LEFT, 112, "Make the move behind the cover", "question")
    para(g, LEFT, 138, [
        "The first move from 1 enters 3/2 with bit 0. The second product is (3/2)(3/2) = 9/4.",
        "It exceeds 2. Eve enters 9/8 and writes 1. The next product is (9/8)(3/2) = 27/16.",
        "It is below 2, so she enters 27/16 and writes 0. The running halving count is still 1.",
    ], 18)
    rule(g, LEFT, 204, RIGHT)
    text(g, LEFT, 239, "Read the second arrival twice", "question")
    para(g, LEFT, 264, [
        "The rim places 9/8 clockwise beyond home at phase log₂(9/8). On the lift, two equal",
        "moves put the same arrival at 2 log₂(3/2) = log₂(9/4) = 1 + log₂(9/8) turns.",
        "The integer 1 records the halving. The fractional part measures the arc since the crossing.",
    ], 18)
    lift_line(g, 357, worked=True)
    para(g, LEFT, 429, [
        "The marked edge spans log₂(9/8) of a turn in either position. Sliding the edge back",
        "by one circumference lands the phase tick in the first turn. The slide removes one whole turn.",
        "One turn is 450 points at actual size, the circumference of the Section I hoop.",
    ], 18)
    math_line(g, LEFT, 500, "After n moves, the entry x and halving count C satisfy x · 2^{C} = m^{n} and n log₂ m = C + log₂ x.", "body")
    rule(g, LEFT, 522, RIGHT)
    text(g, LEFT, 557, "Board check from the Section I trials", "question")
    math_line(g, LEFT, 584, "An exact return is x = 1 after q > 0 moves. Undoing the p halvings gives m^{q} = 2^{p}.", "body")
    text(g, LEFT, 606, "For √2, the second product is 2 and one halving returns Eve to 1.", "body")
    math_line(g, LEFT, 629, "For 3/2, clearing the denominator gives 3^{q} = 2^{p+q}. The left side is odd and the right side", "body")
    text(g, LEFT, 648, "is even since p ≥ 0 and q > 0. The Section I rows supply both trials for this argument.")
    rule(g, LEFT, 692, RIGHT)
    windows(g, 717, [(LEFT, "§2.1  Give Eve the arithmetic", 63, 82),
                     (290, "§2.2  Rational multipliers and irrational strides", 84, 90)])
    text(g, LEFT, 741, f"Manuscript checkout   /   {REV}", "foot")
    return g


def key_seam_and_addition():
    g = page("Two sides of home", "§§2.3–2.4", "Writer’s key   /   2")
    text(g, LEFT, 111, "Label the enlargement", "question")
    para(g, LEFT, 137, [
        "At 41 the entry lies just below 2. Measure from that copy of home using log₂(x/2),",
        "a negative offset. At 53 and 12 measure from 1 using log₂ x. Both offsets are positive.",
        "The exact bounds put x at 53 below 257/256 and x at 12 above it, so 53 is closer.",
    ], 17)
    seam_window(g, 232, worked=True)
    text(g, LEFT, 284, "The printed offsets in turns are approximately −0.016537, +0.003013 and +0.019550.", "small")
    text(g, LEFT, 304, "To verify the supplied rational bounds, clear the denominators in each exact entry.", "body")
    math_line(g, LEFT, 329, "At 12, 257 × 2^{11} < 3^{12} < 65 × 2^{13}.", "body")
    math_line(g, 299, 329, "At 41, 63 × 2^{59} < 3^{41} < 127 × 2^{58}.", "body")
    math_line(g, LEFT, 351, "At 53, 2^{84} < 3^{53} < 257 × 2^{76}.", "body")
    rule(g, LEFT, 372, RIGHT)
    text(g, LEFT, 402, "Make the largest gap smaller than the chosen arc", "question")
    para(g, LEFT, 427, [
        "For an open arc of length ℓ, choose N with 1/N < ℓ. The first N + 1 phases are distinct",
        "at irrational stride. Two fall in one of N equal cells. Their positive index difference q",
        "gives a step of +h or −h modulo a turn, with 0 < h < 1/N.",
        "From any later departure r, take r, r + q, …, r + ⌊1/h⌋q. In the direction of the step,",
        "successive gaps are h and the leftover gap is at most h. Every gap is shorter than ℓ,",
        "so the chosen open arc contains a sample. The three marked arrivals show a single scale.",
    ], 16)
    rule(g, LEFT, 527, RIGHT)
    text(g, LEFT, 555, "Make both additions on the ordinary line", "question")
    for y, start, caption in [(588, 1, "1 + 1 = 2     →     rim label 1"),
                             (635, 2, "2 + 1 = 3     →     rim label 3/2")]:
        number_line(g, y, start, worked=True)
        text(g, 368, y + 3, caption, "small")
    para(g, LEFT, 684, ["Initially either representative fits the home dot. Both additions are forced on the line.",
                         "Their rim destinations differ. Keeping the representative settles which destination is owed."], 16)
    rule(g, LEFT, 717, RIGHT)
    windows(g, 739, [(LEFT, "§2.3  Visiting an arc", 92, 98),
                     (290, "§2.4  What did we leave on the line?", 100, 102)])
    return g


def pdf(pages, target):
    subprocess.run(["rsvg-convert", "--format", "pdf", "--output", str(target), *map(str, pages)],
                   check=True, env=dict(os.environ, SOURCE_DATE_EPOCH="0"))


if __name__ == "__main__":
    pages = []
    for name, draw in [("lift", lift_page), ("seam", seam_page), ("representatives", representatives_page)]:
        path = HERE / f"{name}.svg"
        path.write_bytes(base.serialize(draw()))
        pages.append(path)
    pdf(pages, HERE / "reader-proof.pdf")
    with TemporaryDirectory() as temp:
        paths = []
        for name, draw in [("lift", key_lift), ("seam-and-addition", key_seam_and_addition)]:
            path = Path(temp) / f"{name}.svg"
            path.write_bytes(base.serialize(draw()))
            paths.append(path)
        pdf(paths, HERE / "writers-key.pdf")
