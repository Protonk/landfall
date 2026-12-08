"""Produce the §3 worksheets with Python 3 and rsvg-convert.

Run python3 papers/there-and-back-again/figures/section-i-ii-group/part-ii-first-piece/draw.py from the checkout. To export
hand-edited reader SVGs, run this in their directory:
rsvg-convert -f pdf -o reader-proof.pdf middle.svg watcher.svg receipt.svg
"""

from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import xml.etree.ElementTree as ET


HERE = Path(__file__).resolve().parent
walk = SimpleNamespace(**run_path(str(HERE.parent / "part-ii-walk" / "draw.py")))
page, node, text, para = walk.page, walk.node, walk.text, walk.para
line, dot, rule, field = walk.line, walk.dot, walk.rule, walk.field
LEFT, RIGHT = walk.LEFT, walk.RIGHT
REV = "474fec0363e7cbc916cabfa1eab9b308639ede36"
BLOB = f"https://github.com/Protonk/landfall/blob/{REV}"
PAPER = f"{BLOB}/paper/THERE-AND-BACK-AGAIN.md"
NOTCH = walk.TURN / 16


def middle_rulers(g, y, worked=False):
    """Fit the accepted two-ruler geometry to the §2 lift's 450-point turn."""
    original = ET.parse(HERE.parents[1] / "middle-mark.svg").getroot()
    marks = original.findall("{*}circle")
    start, mid, end = [float(p.get("cx")) for p in marks[:3]]
    earlier = float(marks[4].get("cx"))
    seam = float(next(t.get("x") for t in original.findall("{*}text") if t.text == "seam"))
    # The first row in the source has equal log strides from 9/8.
    scale = walk.TURN * walk.STRIDE / (mid - start)
    left = (612 - scale * (end - start)) / 2
    a, b, c, home, low = [left + (x - start) * scale for x in (start, mid, end, seam, earlier)]
    gap = 45
    for x in (a, b, c):
        line(g, x, y + 5, x, y + gap - 5, 0.6, "#888", stroke_dasharray="2.5 3")
    for axis_y in (y, y + gap):
        line(g, a, axis_y, c, axis_y, 1.25)
        line(g, home, axis_y - 5, home, axis_y + 6, 0.9)
        for x in (a, c):
            dot(g, x, axis_y, 2.9)
    dot(g, b, y, 2.9)
    for x, caption in ((a, "9/8"), (b, "27/16"), (c, "81/64"), (home, "seam")):
        text(g, x, y - 14, caption, "small", {a: "start", c: "end"}.get(x, "middle"))
    if worked:
        for x in ((a + b) / 2, (b + c) / 2):
            text(g, x, y - 7, "ρ", "math", "middle")
        dot(g, low, y + gap, 2.9)
        for x, caption in (((a + low) / 2, "ρ − d"), ((low + c) / 2, "ρ + d")):
            text(g, x, y + gap - 8, caption, "math", "middle")
        for x in (low, b):
            line(g, x, y + gap + 4, x, y + gap + 15, 0.6)
        line(g, low, y + gap + 12, b, y + gap + 12, 0.6)
        text(g, (b + low) / 2, y + gap + 29, "d", "small", "middle")


def middle_page():
    g = page("Keep the first piece", "§3.1", "Reader   /   1")
    para(g, LEFT, 106, [
        "Mark the first piece on a spare paper edge. It runs from 1 to 3/2 and is measured in turns.",
        "The scale f stays fixed throughout each run and reads 0 at home.",
    ], 17)
    x, y = 45, 156
    end = x + walk.TURN * walk.STRIDE
    line(g, x, y, end, y, 1.4)
    for edge in (x, end):
        line(g, edge, y - 5, edge, y + 5)
    text(g, end + 24, y + 4, "ρ = f(m) − f(1),   m = 3/2", "math")
    text(g, LEFT, 182, "Both scales below issue this first piece. Keep it for every check.", "small")
    rule(g, LEFT, 198, RIGHT)
    text(g, LEFT, 225, "Check the two moves", "question")
    para(g, LEFT, 249, [
        "Cover the rulers below. Subtract departure from arrival and add the halving bit in turns.",
        "Circle each payment that matches your piece. The reading at 9/8 is u.",
    ], 17)
    for x, label in ((LEFT, "Move"), (220, "Departure"), (344, "Arrival"), (521, "Halving bit")):
        text(g, x, 296, label, "col")
    rule(g, LEFT, 304, RIGHT)
    for y, labels in [(328, ("9/8   →   27/16", "u", "u + ρ", "0")),
                      (355, ("27/16   →   81/64", "u + ρ", "u + 2ρ − 1", "1"))]:
        for x, label in zip((LEFT, 220, 344, 538), labels):
            text(g, x, y, label, "math")
    field(g, LEFT, 390, "First payment", 128, 256)
    field(g, 284, 390, "Second payment", 390, RIGHT)
    walk.cover(g, 412)
    text(g, LEFT, 440, "Keep both ends fixed", "question")
    para(g, LEFT, 465, [
        "Uncover the lifted run you just checked. Below it, try a second fixed scale. Put its",
        "27/16 mark a little earlier than the upper mark. Call that displacement d. Both ends,",
        "both bits and the retained piece stay fixed. Lay your paper edge against each payment.",
    ], 16)
    middle_rulers(g, 538)
    text(g, LEFT, 614, "The second scale issues u + ρ − d at 27/16 on both moves. Which payment loses what", "body")
    text(g, LEFT, 631, "the other gains? Write both payments in terms of ρ and d.", "body")
    field(g, LEFT, 664, "First", 76, 260)
    field(g, 284, 664, "Second", 343, RIGHT)
    field(g, LEFT, 704, "From the two outside readings and the bits, what is the total?", 385, RIGHT)
    return g


def hoop(g, cx, cy):
    walk.rim(g, cx, cy)
    for n in range(16):
        phase = n / 16
        line(g, *walk.point(cx, cy, phase, walk.R - 4),
             *walk.point(cx, cy, phase, walk.R + 4), 0.9)
    for n in (0, 2, 8, 9):
        x, y = walk.point(cx, cy, n / 16, walk.R + 16)
        text(g, x, y + 3.5, str(n), "small", "middle")
    # A stationary pointer inside the rim leaves the path free for the counter.
    tip = walk.point(cx, cy, 9 / 16, walk.R - 5)
    sides = [walk.point(cx, cy, 9 / 16 + delta, walk.R - 17) for delta in (-0.014, 0.014)]
    node(g, "polygon", points=" ".join(f"{x},{y}" for x, y in [tip, *sides]),
         stroke=walk.INK, stroke_width=1, fill="none")


def watcher_page():
    g = page("Put a finger on notch 9", "§§3.2–3.3", "Reader   /   2")
    para(g, LEFT, 105, [
        "Put your finger on the pointer at 9 and a counter at 0. Move the counter clockwise.",
        "Keep your finger still. Count contact even at arrival. A departure adds no passage.",
    ], 17)
    hoop(g, 145, 235)
    text(g, 266, 172, "Same hoop, two placements of 3/2", "question")
    para(g, 266, 200, [
        "Open at 0 (label 1). At tick one, stop at 3/2.",
        "At tick two, finish at 2 (label 9/8) after one wrap.",
    ], 18)
    para(g, 266, 253, [
        "Put 3/2 at notch 8 for the first trial.",
        "Then reset to 0 and put 3/2 at notch 9.",
        "Write Yes or No before taking tick two.",
    ], 18)
    text(g, LEFT, 354, "By the first tick, has the marker reached your finger?", "question")
    text(g, LEFT, 379, "After both ticks, how many passages did you count?", "question")
    for x, label in ((LEFT, "3/2 at"), (168, "Reached by tick one?"), (375, "Passages after both ticks")):
        text(g, x, 414, label, "col")
    rule(g, LEFT, 422, RIGHT)
    for y, label in [(449, "Notch 8"), (481, "Notch 9")]:
        text(g, LEFT, y, label)
        rule(g, 168, y + 2, 312)
        rule(g, 375, y + 2, RIGHT)
    rule(g, LEFT, 503, RIGHT)
    text(g, LEFT, 533, "Give each move one tick", "question")
    para(g, LEFT, 557, [
        "Use the trials above. Count the notch-spaces traveled in each tick. Square each distance",
        "and add the two squares. Take motion to be uniform within each tick.",
    ], 16)
    for x, label in ((LEFT, "3/2 at"), (146, "First distance"), (266, "Second distance"), (408, "Sum of squares")):
        text(g, x, 603, label, "col")
    rule(g, LEFT, 611, RIGHT)
    for y, label in ((638, "Notch 8"), (669, "Notch 9")):
        text(g, LEFT, y, label)
        for left, right in ((146, 236), (266, 361), (408, RIGHT)):
            rule(g, left, y + 2, right)
    field(g, LEFT, 713, "Which trial covers the same distance on both ticks?", 342, RIGHT)
    return g


LIFT_ZERO = (612 - 18 * NOTCH) / 2
MIDDLE_COVER = (252, 172, 79, 64)
BIT_COVER = (422, 391, 139, 45)


def cover_box(g, rect):
    x, y, w, h = rect
    node(g, "rect", x=x, y=y, width=w, height=h, fill="none", stroke="#707070",
         stroke_width=0.65, stroke_dasharray="3.5 3")


def lift(g, y):
    line(g, LIFT_ZERO, y, LIFT_ZERO + 18 * NOTCH, y, 1.25)
    for n in range(19):
        x = LIFT_ZERO + n * NOTCH
        h = 7 if n in (0, 16, 18) else 3.5
        line(g, x, y - h, x, y + h, 0.9)
    for n, label, anchor in ((0, "opening 0", "start"), (16, "home", "end"),
                             (18, "closing 2", "end")):
        text(g, LIFT_ZERO + n * NOTCH, y + 26, label, "small", anchor)


def receipt_page():
    g = page("What can the receiver certify?", "§§3.2–3.4", "Reader   /   3")
    para(g, LEFT, 105, [
        "Watcher, privately repeat either trial. Circle the first stop on the line. Write only Yes or No",
        "in the lower box. Cover both dotted boxes with scraps and pass this sheet to the receiver.",
        "Keep the trial sheet out of sight.",
    ], 16)
    lift(g, 198)
    cover_box(g, MIDDLE_COVER)
    text(g, LEFT, 266, "Receiver  ·  Keep both covers down", "question")
    para(g, LEFT, 291, [
        "Sixteen notches. Opening 0, closing 2. Two forward ticks, one wrap. The watcher stays at 9.",
        "The first stop is either 8 or 9. What follows from the public record?",
    ], 17)
    field(g, LEFT, 341, "Total travel in notch-spaces", 209, 322)
    field(g, 341, 341, "Final tally at 9", 433, RIGHT)
    field(g, LEFT, 375, "Can you tell how that travel was divided?", 290, RIGHT)
    cover_box(g, BIT_COVER)
    text(g, LEFT, 410, "Now lift only the cover beside this question.", "col")
    text(g, LEFT, 429, "Had the marker reached notch 9 by tick one?", "question")
    field(g, LEFT, 474, "Which first stop fits?", 167, 306)
    field(g, 327, 474, "Two payments", 425, RIGHT)
    text(g, LEFT, 511, "What did the timing of this one observation settle?", "body")
    rule(g, LEFT, 540, RIGHT)
    rule(g, LEFT, 570, RIGHT, 0.8, walk.INK)
    text(g, LEFT, 603, "At the board  ·  Put the labels in order", "question")
    para(g, LEFT, 631, [
        "Which native label is smaller, 9/8 or 3/2? Which arrival comes later on the lifted walk?",
        "Place √2 between two visited labels. Alice’s reading is nondecreasing. What does the",
        "order of the two labels tell you about her reading at √2?",
    ], 18)
    for y in (700, 733):
        rule(g, LEFT, y, RIGHT)
    return g


def references(g, entries):
    rule(g, LEFT, 707, RIGHT)
    for x, label, target in entries:
        a = node(g, "a", **{f"{{{walk.base.XLINK}}}href": target})
        text(a, x, 728, label, "foot")
    text(g, LEFT, 750, f"Manuscript checkout   /   {REV}", "foot")


def key_middle():
    g = page("What the two readings buy", "§3.1", "Writer’s key   /   1")
    text(g, LEFT, 115, "Retain one piece from each fixed scale", "question")
    para(g, LEFT, 143, [
        "Both scales give the same reading at 1 and at m = 3/2. Each therefore gives Dido",
        "the same reference ρ = f(m) − f(1). At a checked move she receives departure, arrival",
        "and the halving bit c. She tests arrival − departure + c = ρ, with readings in turns.",
    ], 18)
    text(g, LEFT, 224, "On the logarithmic scale", "question")
    para(g, LEFT, 252, [
        "Write u = f(9/8). Move one pays (u + ρ) − u + 0 = ρ.",
        "Move two pays (u + 2ρ − 1) − (u + ρ) + 1 = ρ. Both pass.",
        "The −1 in the issued closing reading comes from halving. The bit restores that turn.",
    ], 18)
    middle_rulers(g, 354, worked=True)
    text(g, LEFT, 468, "On the second scale", "question")
    para(g, LEFT, 495, [
        "Keep the left and right marks and choose a small d > 0. The same lower middle reading",
        "is issued at the first arrival and at the next departure. Set the second scale before the run.",
        "Move one pays (u + ρ − d) − u = ρ − d. Move two pays",
        "(u + 2ρ − 1) − (u + ρ − d) + 1 = ρ + d. Neither payment equals the retained piece.",
    ], 18)
    text(g, LEFT, 597, "Cover the middle and add", "question")
    para(g, LEFT, 624, [
        "Dido still knows the two outside readings and one halving. Their lifted difference is",
        "(u + 2ρ − 1) − u + 1 = 2ρ on either scale. The shortfall and the surplus cancel.",
        "The printed reference, both lifted rulers and the §2 hoop use 450 points per full turn.",
    ], 18)
    references(g, [(LEFT, "§3.1   How Dido checks a move", PAPER + "#L106-L114"),
                   (320, "Source drawing   ·   The middle mark", BLOB + "/figures/middle-mark.svg")])
    return g


def key_watcher():
    g = page("What the watcher can tell", "§§3.2–3.4", "Writer’s key   /   2")
    text(g, LEFT, 110, "Read the first tick, then the whole run", "question")
    for x, label in ((LEFT, "Lift"), (178, "Reached by tick one?"), (297, "Final tally at 9"), (432, "Payments")):
        text(g, x, 138, label, "col")
    rule(g, LEFT, 146, RIGHT)
    for y, labels in ((172, ("0 → 8 → 18", "No", "1", "8 and 10")),
                      (199, ("0 → 9 → 18", "Yes", "1", "9 and 9"))):
        for x, label in zip((LEFT, 178, 297, 432), labels):
            text(g, x, y, label, "math")
    para(g, LEFT, 229, [
        "At 8 the first sweep stops short of the watcher. At 9 contact at arrival counts. Departing",
        "again from 9 adds no passage. On the full lift both trials traverse (0, 18]. A watcher at u",
        "counts the copies u + 16j in this interval, for integer j. Each stationary watcher gets",
        "the same final count across trials. Notch 1 counts twice (1 and 17), notch 9 once.",
    ], 17)
    rule(g, LEFT, 297, RIGHT)
    text(g, LEFT, 326, "Read the receipt with the trial sheet out of sight", "question")
    para(g, LEFT, 352, [
        "With both boxes covered, the endpoints and wrap give 16 + 2 − 0 = 18 spaces. The",
        "final tally of one at 9 fits either split. Expose only the Yes/No box. No singles out 8",
        "then 10. Yes singles out 9 then 9. This inference uses the stated menu of first stops.",
        "Without that menu, Yes says the first move covered at least 9 spaces and No says fewer.",
    ], 17)
    text(g, LEFT, 452, "Spend the same two ticks on the same rim", "question")
    para(g, LEFT, 479, [
        "Both paths travel 18 spaces in two unit ticks. The sums of squared distances are",
        "8² + 10² = 164 and 9² + 9² = 162, in squared notch-spaces. The second trial alone",
        "travels 18/2 = 9 on each tick. With uniform motion within each tick these distances also",
        "give the speeds in spaces per tick. The island keeps its shape and area in both trials.",
    ], 17)
    text(g, LEFT, 574, "Board questions", "question")
    para(g, LEFT, 600, [
        "9/8 < 3/2, yet Eve reaches 9/8 at lifted notch 18, after 3/2 at 8 or 9. Since",
        "9/8 < √2 < 3/2, the reading satisfies f(9/8) ≤ f(√2) ≤ f(3/2). One pair gives bounds.",
        "Two equal payments settle two ticks. At irrational stride, for one fixed rooted nondecreasing",
        "scale, checks of the common piece force the logarithmic reading throughout exactly when",
        "the starting positions of checked moves are dense in the octave.",
    ], 17)
    references(g, [(LEFT, "§3.2   Eight and ten, or nine and nine", PAPER + "#L116-L122"),
                   (221, "§3.3   The same perimeter, a different pace", PAPER + "#L124-L130"),
                   (433, "§3.4   What would recognize a scale?", PAPER + "#L132-L134")])
    return g


def export(pages, folder, output):
    paths = []
    for name, draw in pages:
        path = folder / f"{name}.svg"
        path.write_bytes(walk.base.serialize(draw()))
        paths.append(path)
    walk.pdf(paths, output)


if __name__ == "__main__":
    export([("middle", middle_page), ("watcher", watcher_page), ("receipt", receipt_page)],
           HERE, HERE / "reader-proof.pdf")
    with TemporaryDirectory() as temp:
        export([("middle", key_middle), ("watcher", key_watcher)],
               Path(temp), HERE / "writers-key.pdf")
