"""Editable vector masters for the Landfall chalk proofs.

Run python3 papers/there-and-back-again/figures/chalk-proofs/draw.py with ReportLab and DejaVu Sans.
Set DEJAVU_FONT to DejaVuSans.ttf if installed in a nonstandard location.
The two PDFs are written beside this file. All dimensions are PostScript points
(72 per inch), measured rightward and downward from a landscape Letter corner.
The shared PDF forms keep the two strips and the two rims literally identical.
"""

from math import cos, radians, sin
import os
from pathlib import Path
import sys

import reportlab
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas


HERE = Path(__file__).resolve().parent
REV = "3b0eb0f9cf6de0847448d3041dda0dc7d03f0b75"
PAPER = f"https://github.com/Protonk/landfall/blob/{REV}/paper/THERE-AND-BACK-AGAIN.md"
W, H = 792, 612
def regular_font():
    if "DEJAVU_FONT" in os.environ:
        return Path(os.environ["DEJAVU_FONT"])
    for folder in (Path("/usr/share/fonts/truetype/dejavu"), Path.home() / "Library/Fonts",
                   Path("/Library/Fonts"), Path(sys.prefix).parent / "native/poppler/poppler/fonts"):
        path = folder / "DejaVuSans.ttf"
        if path.is_file():
            return path
    raise FileNotFoundError("Set DEJAVU_FONT to the path of DejaVuSans.ttf.")


pdfmetrics.registerFont(TTFont("Sans", str(regular_font())))
pdfmetrics.registerFont(TTFont("Bold", str(Path(reportlab.__file__).parent / "fonts/VeraBd.ttf")))

SERIF = "Times-Roman"
EDGE = 39


def txt(c, x, y, s, size=12, font="Sans", align="left", gray=0.07):
    """Text baseline at y. Rules, text and drawings use the same page coordinates."""
    c.setFillGray(gray)
    c.setFont(font, size)
    draw = {"left": c.drawString, "center": c.drawCentredString, "right": c.drawRightString}
    draw[align](x, H - y, s)


def lines(c, x, y, rows, size=12, leading=17, font="Sans"):
    for i, s in enumerate(rows):
        txt(c, x, y + leading * i, s, size, font)


def line(c, x1, y1, x2, y2, width=0.65, gray=0.12):
    c.setStrokeGray(gray)
    c.setLineWidth(width)
    c.line(x1, H - y1, x2, H - y2)


def box(c, x, y, w, h, width=0.8, gray=0.14, paper=False, dashed=False):
    c.saveState()
    c.setLineWidth(width)
    c.setStrokeGray(gray)
    if dashed:
        c.setDash(4, 3)
    c.setFillGray(1)
    c.rect(x, H - y - h, w, h, stroke=1, fill=paper)
    c.restoreState()


def label(c, x, y, s):
    txt(c, x, y, s, 9, "Bold")


def field(c, x, y, s, end, size=12):
    txt(c, x, y, s, size)
    line(c, x + pdfmetrics.stringWidth(s, "Sans", size) + 8, y + 2, end, y + 2, 0.55, 0.42)


def header(c, section, title):
    label(c, EDGE, 34, "THERE AND BACK AGAIN")
    txt(c, W - EDGE, 34, section, 10, align="right")
    line(c, EDGE, 45, W - EDGE, 45)
    txt(c, EDGE - 1, 89, title, 38, SERIF)


def footer(c, role, number):
    line(c, EDGE, 568, W - EDGE, 568, 0.55)
    txt(c, EDGE, 587, role, 9)
    txt(c, W - EDGE, 587, str(number), 10, align="right")
    c.showPage()


def anchors(c, items):
    """Human-readable print references with links pinned to this manuscript."""
    x = EDGE
    for name, first, last in items:
        width = pdfmetrics.stringWidth(name, "Sans", 9)
        txt(c, x, 549, name, 9)
        line(c, x, 551, x + width, 551, 0.4, 0.45)
        c.linkURL(f"{PAPER}#L{first}-L{last}", (x, H - 554, x + width, H - 538))
        x += width + 20


def put(c, form, x, y):
    # Forms use native PDF coordinates with their top at zero.
    c.saveState()
    c.translate(x, H - y)
    c.doForm(form)
    c.restoreState()


UNIT = 32
MASK = 82


def rectangle_form(c, height):
    """One Euclidean cutting per master. Small perimeter ticks measure units."""
    w, h = 5 * UNIT, height * UNIT
    c.beginForm(f"rect-{height}", -2, -h - 2, w + 2, 2)
    c.saveState()
    c.translate(0, -H)
    box(c, 0, 0, w, h, 1.45)
    for j in range(1, 5):
        for y, dy in [(0, 4), (h, -4)]:
            line(c, j * UNIT, y, j * UNIT, y + dy)
    for j in range(1, height):
        for x, dx in [(0, 4), (w, -4)]:
            line(c, x, j * UNIT, x + dx, j * UNIT)
    if height == 2:
        for j in [2, 4]:
            line(c, j * UNIT, 0, j * UNIT, h, 1.45)
        squares = [(1, 1, 2), (3, 1, 2)]
    else:
        line(c, 3 * UNIT, 0, 3 * UNIT, h, 1.45)
        line(c, 3 * UNIT, 2 * UNIT, w, 2 * UNIT, 1.45)
        squares = [(1.5, 1.5, 3), (4, 1, 2)]
    for x, y, n in squares:
        txt(c, x * UNIT, y * UNIT + 4, f"{n} × {n}", 12, align="center")
    c.restoreState()
    c.endForm()


def stopped_slip(c, x, y, cut=False):
    box(c, x, y, MASK, MASK, 0.7, paper=True, dashed=cut)
    txt(c, x + MASK / 2, y + MASK / 2 + 3, "Stopped here", 9, align="center")


def rectangle_pair(c, x1, x2, y, covered=False):
    for x, height in [(x1, 2), (x2, 3)]:
        put(c, f"rect-{height}", x, y)
    if covered:
        stopped_slip(c, x1 + 4 * UNIT + 0.6, y - 9)
        stopped_slip(c, x2 + 3 * UNIT + 0.4, y + 2 * UNIT + 0.6)


def reader_rectangles(c):
    header(c, "§§5.1–5.2  /  §8.1", "Cover the remainder")
    lines(c, EDGE, 119, ["Start with a slip over each scrap. A digit a counts the squares in a run of equal size.",
                         "Read a cut backwards as 1/(a + u), where u is the ratio of the remaining sides."])
    rectangle_pair(c, 111, 486, 169)
    txt(c, EDGE, 341, "Suppose the division ended here", 23, SERIF)
    txt(c, EDGE, 362, "Use zero for the tail. Record the square counts and the resulting ratio for each cutting.")
    for x in (EDGE, 415):
        field(c, x, 394, "Counts", x + 140)
        field(c, x + 162, 394, "Ratio", x + 307)
    txt(c, EDGE, 437, "Now uncover the scrap.", 23, SERIF)
    txt(c, EDGE, 459, "Measure short side over long side. Work back through the same cuts with that tail.")
    for x in (EDGE, 415):
        field(c, x, 492, "Scrap ratio", x + 147)
        field(c, x + 162, 492, "Whole ratio", x + 307)
    txt(c, EDGE, 545, "For the handoff, keep this sheet and pass only the detached question-mark card.", 11)
    footer(c, "Reader proof   /   Rectangle divisions", 1)


def key_rectangles(c):
    header(c, "Writer’s key  /  §§5.1–5.4, 8.1", "Two cuts, one report")
    txt(c, EDGE, 116, "Place the slips before handing over the rectangle sheet. Lift them in place for the second reading.")
    rectangle_pair(c, 281, 548, 140, covered=True)
    label(c, EDGE, 159, "SUPPOSE IT ENDED HERE")
    lines(c, EDGE, 182, ["Left head (2)", "Right head (1, 1)", "Ordinary ratio at tail zero"], 11)
    txt(c, EDGE, 251, "Both read 1/2.", 23, SERIF)
    lines(c, EDGE, 271, ["At right, the exposed heights 3 and 2",
                         "still let the reader infer a depth of 1."], 10.5, 15)
    line(c, EDGE, 298, W - EDGE, 298, 0.5, 0.55)
    rectangle_pair(c, 281, 548, 315)
    label(c, EDGE, 331, "UNCOVER THE SCRAP")
    lines(c, EDGE, 355, ["Each tail u is 1/2.", "Left: 1/(2 + u) = 2/5.", "Right: (1 + u)/(2 + u) = 3/5."], 12)
    line(c, EDGE, 427, W - EDGE, 427, 0.5, 0.55)
    label(c, EDGE, 449, "QUESTION-MARK HANDOFF")
    lines(c, EDGE, 471, ["Both heads report 1/2 at termination. Appending 2 and terminating supplies t = (2 − 0)/4 = 1/2.",
                         "The head (2) gives 1/2 − t/4 = 3/8 (no). The head (1, 1) gives 1/2 + t/4 = 5/8 (yes).",
                         "Use the same loose card for either history. The old reading has lost the direction of change."], 11.5)
    anchors(c, [("§5.1  Cover the remainder", 165, 175), ("§8.1  Hand over the wrong summary", 273, 277),
                ("App. B  Binary addresses and the two rectangles", 783, 787)])
    footer(c, f"Manuscript checkout   /   {REV}", 1)


BOX_W, BOX_H = 83, 46
TAPE_X = 227
BITS = "01010"


def strip_form(c):
    c.beginForm("five-carries", -1, -BOX_H - 1, 5 * BOX_W + 1, 1)
    c.setLineWidth(1.1)
    c.setStrokeGray(0.08)
    c.rect(0, -BOX_H, 5 * BOX_W, BOX_H)
    c.setFont("Sans", 24)
    c.setFillGray(0.05)
    for j, bit in enumerate(BITS):
        if j:
            c.line(j * BOX_W, 0, j * BOX_W, -BOX_H)
        c.drawCentredString((j + 0.5) * BOX_W, -BOX_H / 2 - 8, bit)
    c.endForm()


def strip(c, y, start, letters=None):
    label(c, EDGE, y - 12, "PHYSICAL TICK")
    label(c, EDGE, y + 28, "HALVING BIT")
    label(c, EDGE, y + BOX_H + 35, "NEW LETTER")
    put(c, "five-carries", TAPE_X, y)
    for i in range(5):
        x = TAPE_X + (i + 0.5) * BOX_W
        txt(c, x, y - 12, str(start + i + 1), 12, align="center")
        if letters:
            txt(c, x, y + BOX_H + 34, letters[i], 16, align="center")
        line(c, x - 27, y + BOX_H + 41, x + 27, y + BOX_H + 41, 0.6, 0.34)


def reader_strip(c, start):
    header(c, "§§6.1–6.3" if start == 0 else "§8.2", "Read the next five moves")
    label(c, EDGE, 121, "STARTING RECORD")
    if start == 0:
        txt(c, EDGE, 151, "Root cell  [0/1, 1/1)     ·     Tick 0", 22, SERIF)
        txt(c, EDGE, 183, "Before seeing any bits, use the two denominators to schedule the first split.")
    else:
        txt(c, EDGE, 151, "Reduced midpoint  71/120     ·     Tick 12", 22, SERIF)
        txt(c, EDGE, 178, "Subtract one from the numerator for the lower end. Add one for the upper end. Reduce both.")
        for x, s in [(EDGE, "Lower end"), (414, "Upper end")]:
            field(c, x, 207, s, x + 160)
            field(c, x + 171, 207, "=", x + 283)
    field(c, EDGE, 245, "Next split tick", 236)
    field(c, 250, 245, "+", 338)
    field(c, 351, 245, "=", 447)
    txt(c, 470, 245, "Write this before lifting the cover.", 11, "Bold")
    strip(c, 302, start)
    field(c, EDGE, 428, "Cell after the five moves", 551)
    line(c, EDGE, 454, W - EDGE, 454, 0.6)
    label(c, EDGE, 477, "HOW TO READ THE STRIP")
    lines(c, EDGE, 499, ["Slide the cover right, one box per tick. A 1 records a halving. A 0 records a move without one.",
                         "In [a/b, c/d), the next split is at tick b + d. Cut at (a + c)/(b + d). On that tick, write the bit",
                         "as a letter and keep the lower cell for 0 or the upper cell for 1. At every other tick write a dash",
                         "(—) for “no new letter.” Recompute the next split whenever the cell changes."], 11, 16)
    footer(c, "Reader proof   /   Carry receiver", 2 if start == 0 else 3)


def key_strips(c):
    header(c, "Writer’s key  /  §§6.1–6.3, 8.2", "What each receiver can issue")
    txt(c, EDGE, 118, "Start at the root cell [0/1, 1/1), tick 0.", 17, SERIF)
    strip(c, 152, 0, "—10—0")
    lines(c, EDGE, 266, ["The split ticks are 1 + 1 = 2, then 2 + 1 = 3, then 2 + 3 = 5. The letters spell 100.",
                         "Eve halves at tick 4 (bit 1). The cell stays [1/2, 2/3). Tick 5 leaves [1/2, 3/5)."], 11.5)
    line(c, EDGE, 304, W - EDGE, 304, 0.6)
    txt(c, EDGE, 335, "Resume from the reduced midpoint 71/120, tick 12.", 17, SERIF)
    strip(c, 371, 12, "————0")
    lines(c, EDGE, 484, ["Recover 70/120 = 7/12 and 72/120 = 3/5. Schedule 12 + 5 = 17 while every bit is still hidden.",
                         "The cut is (7 + 3)/(12 + 5) = 10/17. Tick 17 brings 0, so keep the lower cell [7/12, 10/17)."], 11.5)
    anchors(c, [("§6.2  The next informative question", 205, 213), ("§8.2  Hand over a number that remembers", 279, 281),
                ("App. B  Carry comparisons and midpoint handoff", 789, 809)])
    footer(c, "Worked tape on Eve’s 3/2 walk   /   The receiver gets the packet, clock and incoming bits.", 2)


RIM = 83


def point(cx, cy, radius, turns):
    angle = radians(360 * turns)
    return cx + radius * sin(angle), cy - radius * cos(angle)


def arrow_tip(c, x, y, angle, length=7):
    # Angle is the clockwise bearing from the positive horizontal axis.
    for offset in (-29, 29):
        a = radians(angle + offset)
        line(c, x, y, x - length * cos(a), y - length * sin(a), 1.3)


def hoop_form(c):
    """A single rim, rooted and clockwise. Even the opening has a bare antipode."""
    c.beginForm("seamed-hoop", -RIM - 3, -RIM - 3, RIM + 3, RIM + 25)
    c.setLineWidth(1.6)
    c.setStrokeGray(0.08)
    c.circle(0, 0, RIM)
    c.saveState()
    c.translate(0, -H)
    line(c, 0, -RIM - 8, 0, -RIM + 6, 1.2)
    txt(c, -9, -RIM - 4, "2", 13, align="right")
    txt(c, 9, -RIM - 4, "1", 13)
    x, y = point(0, 0, RIM, 0.092)
    arrow_tip(c, x, y, 360 * 0.092, 8)
    c.restoreState()
    c.endForm()


def reader_hoops(c):
    header(c, "§1.2  /  §13.4", "What can you place on the hoop?")
    line(c, 394, 115, 394, 545, 0.5, 0.61)
    txt(c, EDGE, 133, "At the opening", 23, SERIF)
    txt(c, 414, 133, "On returning", 23, SERIF)
    put(c, "seamed-hoop", 131, 267)
    put(c, "seamed-hoop", 506, 267)
    lines(c, 235, 204, ["Set out from 1.", "Come home at 2.", "", "Put a finger halfway", "around. Give that spot",
                          "a label by each rule."], 12, 18)
    lines(c, 606, 164, ["From 1, Eve multiplies", "by m each tick, 1 < m < 2.", "At 2 or above, she halves.",
                          "Her stride θ = log₂ m", "is irrational.", "",
                          "Alice fixes one rooted,", "nondecreasing reading", "f: [1, 2) → [0, 1], f(1) = 0.", "",
                          "Checked moves start in", "every open interval.", "Each pays the retained", "piece ρ = f(m), counting", "a wrap as one turn."], 10.5, 14)
    for y, name in [(395, "Divide the difference."), (476, "Divide the ratio.")]:
        txt(c, EDGE, y, name, 18, SERIF)
        field(c, EDGE, y + 29, "Halfway label", 366)
        field(c, EDGE, y + 54, "Check", 366)
    lines(c, 414, 395, ["Could Alice misplace a label", "Eve never visited?"], 18, 20, SERIF)
    for y, name in [(447, "Rate"), (488, "Visited marks"), (529, "Bracket the stranger")]:
        field(c, 414, y, name, W - EDGE, 11)
    footer(c, "Reader proof   /   Use pencil on both rims.", 4)


def notch_ring(c, cx, cy, r, middle=None):
    """Clockwise notches. Only the four witnessed notches get names on a card."""
    c.setStrokeGray(0.08)
    c.setLineWidth(1)
    c.circle(cx, H - cy, r)
    for j in range(24):
        start = point(cx, cy, r - 3, j / 24)
        end = point(cx, cy, r + 3, j / 24)
        line(c, *start, *end, 0.7)
    for j in (0, 4, 8, 14):
        x, y = point(cx, cy, r + 13, j / 24)
        txt(c, x, y + 3, str(j), 10, align="center")
    if middle is None:
        return
    x, y = point(cx, cy, r + 14, middle / 24)
    txt(c, x, y + 4, str(middle), 12, "Bold", "center")
    for a, b, radius in [(4, middle, r - 9), (middle, 24 + 8, r - 17)]:
        path = c.beginPath()
        for i in range(65):
            t = (a + (b - a) * i / 64) / 24
            x, y = point(cx, cy, radius, t)
            if i == 0:
                path.moveTo(x, H - y)
            else:
                path.lineTo(x, H - y)
        c.setLineWidth(1.05)
        c.setStrokeGray(0.06)
        c.drawPath(path)
        arrow_tip(c, x, y, 360 * b / 24, 6)
    for j in (4, middle, 8):
        x, y = point(cx, cy, r, j / 24)
        c.setFillGray(0.06)
        c.circle(x, H - y, 2.4, fill=1, stroke=0)


def card_sheet(c):
    header(c, "Cut sheet  /  Print single-sided at 100%", "Cut along the dashed edges")
    # No cut edge or registration mark can tie the one loose handoff to a head.
    box(c, EDGE, 114, 418, 330, dashed=True)
    txt(c, 55, 145, "A 24-notch hoop", 22, SERIF)
    lines(c, 55, 166, ["Number 0–23 clockwise. Use one fixed increasing scale.",
                        "Put 1 at notch 0 and 3/2 at notch 14. Retain 14 spaces.",
                        "Opening 4. Closing 8. H: two moves, one wrap."], 11, 16)
    txt(c, 55, 231, "Did both moves pay 14?", 19, SERIF)
    txt(c, 55, 251, "Draw two plays if you can. What would tell them apart?", 11)
    notch_ring(c, 145, 335, 52)
    notch_ring(c, 349, 335, 52)
    line(c, 57, 422, 438, 422, 0.55, 0.38)

    box(c, 480, 114, 273, 119, dashed=True)
    for i, s in enumerate(["Previous question-mark reading: 1/2.", "Append digit 2 and terminate.",
                           "Is the result above half?"]):
        txt(c, 616.5, 155 + 19 * i, s, 13, SERIF, "center")
    label(c, 480, 259, "PASS THE LOOSE CARD ALONE.")

    stopped_slip(c, 480, 286, cut=True)
    stopped_slip(c, 585, 286, cut=True)
    lines(c, 480, 393, ["Place one slip over each scrap before play.",
                         "Align an edge with the last cut and let",
                         "the rest of the slip project outwards."], 11, 16)

    box(c, EDGE, 479, 5 * BOX_W + 12, BOX_H + 10, dashed=True)
    txt(c, EDGE + (5 * BOX_W + 12) / 2, 512, "Slide one box at a time", 12, align="center")
    lines(c, 486, 495, ["Cover all five bits before handing over",
                         "either strip. Keep the tick numbers visible.",
                         "Use opaque paper or back the slips."], 11, 16)
    footer(c, "Reader proof   /   Loose cards and covers", 5)


def key_hoops(c):
    header(c, "Writer’s key  /  §§1.2, 10.2, 13.4", "From halfway to an unvisited label")
    put(c, "seamed-hoop", 144, 260)
    # Two legitimate labels for the same finger position.
    line(c, 144, 260 + RIM - 5, 144, 260 + RIM + 5, 1.1)
    txt(c, 144, 372, "3/2   or   √2", 14, align="center")
    label(c, EDGE, 132, "OPENING HOOP")
    lines(c, EDGE, 417, ["Equal differences", "3/2 − 1 = 2 − 3/2"], 12, 20)
    lines(c, EDGE, 481, ["Equal ratios", "√2 / 1 = 2 / √2"], 12, 20)
    line(c, 260, 120, 260, 522, 0.55, 0.48)
    label(c, 280, 132, "CLOSING HOOP")
    txt(c, 280, 164, "Force the rate.", 20, SERIF)
    lines(c, 280, 187, ["Lift the reading to F on the line. Roots give F(j) = j at integers.",
                          "Bounded readings give |F(t) − t| ≤ 1. From the root, chain k checked",
                          "moves, jumping right each time by less than 1/k to a checked start.",
                          "Order gives final height ≥ kρ at a point below kθ + 1. Jumps left give",
                          "height ≤ kρ above kθ − 1. Thus |kρ − kθ| ≤ 2 for all k, forcing ρ = θ."], 11.3, 16)
    txt(c, 280, 292, "Locate the visited marks.", 20, SERIF)
    lines(c, 280, 315, ["If a visited lift reads high by η, irrational recurrence gives a later",
                          "phase just below an integer J, within η. Take the rightward chain",
                          "with gaps small enough to end below J. Its height exceeds F(J) = J.",
                          "A low mark gives the reverse contradiction just above J. Every visited",
                          "phase reads true, so the issued mark at x is log₂ x."], 11.3, 16)
    txt(c, 280, 419, "Bracket the stranger.", 20, SERIF)
    lines(c, 280, 442, ["Visited labels approach any interior x from below and above.",
                          "Their logarithmic readings squeeze the one fixed nondecreasing f(x)",
                          "to log₂ x. The root fixes x = 1. Alice has no freedom at the stranger."], 11.3, 16)
    anchors(c, [("§1.2  Put 1 and 2 at the same mark", 49, 53), ("§10.2  Follow a checked move from either side", 352, 364),
                ("App. B  The blank hoop", 998, 1000)])
    footer(c, "Manuscript argument   /   DenseChecks.dense_checks_force_rate, dense_checks_force_marks, dense_checks_force_reading", 3)


def key_card(c):
    header(c, "Writer’s key  /  §13.4", "The silent middle notch")
    txt(c, EDGE, 120, "The record fixes a total of 24 + 8 − 4 = 28 spaces. It leaves the middle notch open.")
    for x, mid, verdict in [(208, 18, "14 + 14 = 28   ·   Yes"), (581, 19, "15 + 13 = 28   ·   No")]:
        notch_ring(c, x, 230, 70, middle=mid)
        txt(c, x, 335, verdict, 18, SERIF, "center")
    lines(c, EDGE, 365, ["The silent label 27/16 lies between 3/2 and 2. Either middle notch preserves clockwise order.",
                         "Interpolate through each set of marks for one fixed increasing scale per play. From 4 to k costs",
                         "k − 4 spaces. From k to 8 across the seam costs 32 − k. Seeing k would settle both payments."], 11.5, 17)
    line(c, EDGE, 423, W - EDGE, 423, 0.6)
    label(c, EDGE, 446, "COVER CHECK")
    lines(c, EDGE, 467, ["At print size the loose covers leave the square counts, clock and midpoint decoder visible.",
                         "A blind receiver needs her own sheet. Showing the root strip and announcing the repeat gives away",
                         "the last bit. Detach both handoff cards and keep this key separate, including its answer captions.",
                         "Checked with opaque masks on the exported pages. A physical paper trial is still pending."], 11, 16)
    anchors(c, [("§13.4  Return the chalk", 592, 602), ("App. B  The 24-notch record", 987, 996)])
    footer(c, "Finite construction from the public board record   /   Both trials fit one H and one wrap.", 4)


def make_pdf(filename, title, pages):
    c = Canvas(str(HERE / filename), pagesize=(W, H), pageCompression=1, invariant=1)
    c.setTitle(f"There and Back Again — {title}")
    c.setAuthor("Landfall")
    c.setSubject(f"Print single-sided at actual size on US Letter. Manuscript {REV}.")
    rectangle_form(c, 2)
    rectangle_form(c, 3)
    strip_form(c)
    hoop_form(c)
    for page in pages:
        page(c)
    c.save()


if __name__ == "__main__":
    make_pdf("reader-proof.pdf", "Reader proof",
             [reader_rectangles, lambda c: reader_strip(c, 0), lambda c: reader_strip(c, 12),
              reader_hoops, card_sheet])
    make_pdf("writers-key.pdf", "Writer’s key", [key_rectangles, key_strips, key_hoops, key_card])
