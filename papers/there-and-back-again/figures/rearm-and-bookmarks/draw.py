"""Build both landscape Letter chalk proofs with Python 3, ReportLab and DejaVu Sans.

Run python3 papers/there-and-back-again/figures/rearm-and-bookmarks/draw.py from the repository checkout.
The first batch supplies the page and type helpers. DEJAVU_FONT can point to
DejaVuSans.ttf. Layout coordinates are in points, measured from the top left.
"""

from contextlib import contextmanager
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace

from reportlab.pdfbase.pdfmetrics import stringWidth
from reportlab.pdfgen.canvas import Canvas


HERE = Path(__file__).resolve().parent
base = SimpleNamespace(**run_path(str(HERE.parent / "chalk-proofs" / "draw.py")))
txt, lines, label, field = base.txt, base.lines, base.label, base.field
line, box, put = base.line, base.box, base.put
W, H, SERIF, EDGE = base.W, base.H, base.SERIF, base.EDGE
REV = "ede264f1631d4853f14f88979beed48f5a1f1bb8"
PAPER = f"https://github.com/Protonk/landfall/blob/{REV}/paper/THERE-AND-BACK-AGAIN.md"


def anchors(c, links):
    x = EDGE
    for title, start, stop in links:
        width = stringWidth(title, "Sans", 9)
        txt(c, x, 549, title, 9)
        line(c, x, 551, x + width, 551, 0.4, 0.45)
        c.linkURL(f"{PAPER}#L{start}-L{stop}", (x, H - 554, x + width, H - 538))
        x += width + 20


@contextmanager
def form(c, name, left, top, right, bottom):
    """Let a reusable PDF form use the page helpers' downward y axis."""
    c.beginForm(name, left, -bottom, right, -top)
    c.saveState()
    c.translate(0, -H)
    yield
    c.restoreState()
    c.endForm()


STEP = 23
PIECE = 14 * STEP
TRACK_X = 61


def local_notch(n):
    return (n - 4) * STEP


def track_forms(c):
    with form(c, "unrolled-track", -25, -46, local_notch(33) + 15, 55):
        # The lifted closing is 32. The extra space gives an overrun peg a home.
        for rail in (0, 24):
            line(c, 0, rail, local_notch(32), rail, 0.95)
            c.saveState()
            c.setDash(2, 3)
            line(c, local_notch(32), rail, local_notch(33), rail, 0.75)
            c.restoreState()
        for n in range(4, 34):
            x = local_notch(n)
            line(c, x, 27, x, 52, 0.5, 0.67)
            for rail in (0, 24):
                line(c, x, rail - 3, x, rail + 3, 1.3 if n in (4, 24, 32) else 0.8)
            txt(c, x, 16, str(n), 10.5, align="center")
        for n, tag in [(4, "start"), (24, "seam · 0"), (32, "close · 8")]:
            txt(c, local_notch(n), -31, tag, 10, "Bold", "center")
        line(c, 0, 52, local_notch(33), 52, 0.6, 0.44)
    with form(c, "retained-piece", -1, -1, PIECE + 1, 37):
        box(c, 0, 0, PIECE, 36, dashed=True)
        for i in range(1, 14):
            line(c, STEP * i, 0, STEP * i, 5, 0.7)
        txt(c, 7, 24, "Foot", 10, "Bold")
        txt(c, PIECE / 2, 24, "14 notch-spaces", 13, align="center")
        txt(c, PIECE - 7, 24, "Tip", 10, "Bold", "right")


def pointer(c, x, y, word, points_up):
    w, h = 60, 24
    box(c, x, y, w, h, dashed=True)
    ax = x + w / 2
    ay = y + 1 if points_up else y + h - 1
    by = ay + 7 if points_up else ay - 7
    path = c.beginPath()
    path.moveTo(ax, H - ay)
    path.lineTo(ax - 4, H - by)
    path.lineTo(ax + 4, H - by)
    path.close()
    c.setFillGray(0.08)
    c.drawPath(path, fill=1, stroke=0)
    txt(c, ax, y + (20 if points_up else 11), word, 9.5, align="center")


def didos_card(c):
    base.header(c, "§11.3  /  Dido", "Rearm at arrival")
    x, right = 56, 483
    box(c, EDGE, 111, 463, 433, dashed=True)
    label(c, x, 136, "DIDO’S CARD")
    txt(c, x, 168, "Did both moves pay 14?", 26, SERIF)
    lines(c, x, 194, ["24 notches clockwise. A fixed increasing scale places", "1 at notch 0 and 3/2 at 14. Retain 14 spaces.",
                     "Opening 4. Closing 8. H means two moves and one wrap."], 12, 18)
    line(c, x, 246, right, 246, 0.55, 0.48)
    label(c, x, 268, "BEFORE THE BIT")
    field(c, x, 292, "Total payment", right)
    field(c, x, 320, "What can you decide from this record?", right, 11.5)
    line(c, x, 347, right, 347, 0.5, 0.45)
    label(c, x, 375, "AT CLOSURE")
    lines(c, x, 398, ["Each peg was set 14 ahead of that move’s actual start.",
                     "Exact arrival counts. The bit is 1 if both pegs were reached,", "and 0 otherwise. Only this bit comes back."], 11.5, 15.5)
    field(c, x, 456, "Bit received", x + 149, 11.5)
    field(c, 239, 456, "Verdict for this return", right, 11.5)
    field(c, x, 489, "What does 1 prove?", right, 11.5)
    field(c, x, 522, "What does 0 settle or leave open?", right, 11.5)

    label(c, 526, 138, "SLIP TO BE PASSED AT CLOSURE")
    box(c, 526, 153, 225, 81, dashed=True)
    field(c, 543, 200, "Bit", 726, 16)
    txt(c, 526, 279, "Deal the parts", 20, SERIF)
    lines(c, 526, 302, ["Give Dido the large card. She", "writes her first decision before", "the controller returns this slip.",
                          "", "The controller takes page 2.", "Keep it out of Dido’s sight.", "Run each trial in silence. Erase",
                          "and reuse the same slip.", "", "For the bookmark exercise, fold", "the bottom of page 3 behind it",
                          "before the receiver sees it."], 11.5, 17)
    base.footer(c, "Reader proof   /   Print single-sided at 100% on landscape Letter. Cut on dashed edges.", 1)


def controller(c):
    base.header(c, "§11.3  /  Private controller sheet", "Rearm at arrival")
    txt(c, EDGE, 111, "Choose 17, 18 or 19 as the private middle. Run all three in an order Dido cannot see.", 12)
    txt(c, EDGE, 129, "Peg above the top rail. Marker below the middle rail. Top edge of the strip on the bottom guide.", 11.5)
    put(c, "unrolled-track", TRACK_X, 178)
    txt(c, EDGE, 288, "Sweep to the middle", 20, SERIF)
    txt(c, 412, 288, "Rearm, then sweep to 32", 20, SERIF)
    lines(c, EDGE, 311, ["Start the marker at 4. Lay the foot at 4 and set", "the peg at the tip. Sweep to the private middle.",
                         "Credit a crossing or a landing. At the arrival signal,", "hold the marker there. Record the first hit or miss."], 11.5, 16)
    lines(c, 412, 311, ["Lift the strip. Set its foot at the held marker.", "Move the peg to the tip. Only now release",
                          "the marker and sweep to 32. Credit exact contact.", "Return 1 if both pegs were reached, else 0."], 11.5, 17)
    field(c, EDGE, 385, "First contact?", 244, 11)
    field(c, 270, 385, "Second contact?", 495, 11)
    field(c, 524, 385, "Bit on slip", 751, 11)
    line(c, EDGE, 400, W - EDGE, 400, 0.6)
    txt(c, EDGE, 422, "Replay the 19 trial", 20, SERIF)
    lines(c, EDGE, 445, ["Keep this replay private. Sweep from 4 to 19 again. This time put the foot at the strike at 18.",
                         "Set the peg at the tip. Sweep from the held 19 to 32 and score both contacts again."], 11.5, 17)
    field(c, EDGE, 487, "Replay target", 234, 11)
    field(c, 265, 487, "Replay bit", 440, 11)
    txt(c, 494, 487, "Cut out the strip and both pointers.", 11)
    put(c, "retained-piece", EDGE, 514)
    pointer(c, 502, 514, "Marker", True)
    pointer(c, 626, 514, "Peg", False)
    base.footer(c, "Controller   /   Reset the strip and erase the trial fields between plays.", 2)


# A single span ruler is used for the reader's pencil and the writer's overlay.
# 1/1536 locates all four saved edges at integer ticks without any log table.
FIRST_TICK, LAST_TICK, PITCH = 102, 122, 27
SCALE_X = 181
LANES = (17, 39, 61)
D_OLD = F(13, 192), F(39, 512)
LOG = F(19, 256), F(5, 64)
D_NEW = D_OLD[0], F(52, 729)


def span_x(value):
    return SCALE_X + (float(value * 1536) - FIRST_TICK) * PITCH


def ruler_form(c):
    with form(c, "span-ruler", -145, -21, (LAST_TICK - FIRST_TICK) * PITCH + 20, 66):
        for tick in range(FIRST_TICK, LAST_TICK + 1):
            x = (tick - FIRST_TICK) * PITCH
            line(c, x, -4, x, LANES[-1] + 3, 0.45, 0.76)
            if tick % 2 == 0:
                txt(c, x, -9, str(tick), 10, align="center")
        for y, s in zip(LANES, ["Native  d", "Saved  λ", "Revised  d"]):
            txt(c, -142, y + 4, s, 12)
            line(c, 0, y, (LAST_TICK - FIRST_TICK) * PITCH, y, 0.5, 0.65)


def worked_ruler(c, y):
    put(c, "span-ruler", SCALE_X, y)
    for lane, (lo, hi) in zip(LANES, [D_OLD, LOG, D_NEW]):
        a, b = span_x(lo), span_x(hi)
        level = y + lane
        line(c, a, level, b, level, 2.1)
        c.setStrokeGray(0.08)
        c.setLineWidth(1.2)
        for x, shade in [(a, 0.08), (b, 1)]:
            c.setFillGray(shade)
            c.circle(x, H - level, 3.8, stroke=1, fill=1)
    c.saveState()
    c.setDash(2, 2)
    for edge in [LOG[0], D_NEW[1]]:
        x = span_x(edge)
        line(c, x, y + LANES[1] + 5, x, y + LANES[2] - 5, 0.75)
    c.restoreState()


def bookmarks(c):
    base.header(c, "§12.3  /  Receiver", "Keep the bookmarks still")
    txt(c, EDGE, 120, "Which of these two occurrences has the larger Day error?", 20, SERIF)
    line(c, EDGE, 136, W - EDGE, 136)
    txt(c, EDGE, 159, "opening", 13, "Bold")
    txt(c, 113, 159, "x", 14)
    txt(c, 207, 159, "G–H–H closing", 13, "Bold")
    txt(c, 332, 159, "bx", 14)
    txt(c, 517, 159, "Frozen factor   b = 243/256", 13, "Bold")
    line(c, EDGE, 170, W - EDGE, 170)
    lines(c, EDGE, 190, ["At selection, a = b on the 3/2 walk. The original x lies in [4/3, 3/2).",
                          "Native span d = (1 − b)x lies in [13/192, 39/512). Log span λ = log₂(256/243) lies in [19/256, 5/64).",
                          "Day error is D(u) = log₂ u − (u − 1), so D(x) − D(bx) = λ − d."], 11.5, 17)
    txt(c, EDGE, 255, "Mark the two saved intervals. Each division is 1/1536. Fill the lower ends and leave the upper ends open.", 11)
    put(c, "span-ruler", SCALE_X, 284)
    field(c, EDGE, 376, "Before the next tag, name a winner or explain why you must wait.", 751, 12)
    line(c, EDGE, 399, W - EDGE, 399, 0.55, 0.4)
    c.saveState()
    c.setDash(5, 3)
    line(c, EDGE, 425, W - EDGE, 425, 0.7)
    c.restoreState()
    txt(c, W - EDGE, 420, "Fold under here before the handoff", 9, align="right")
    txt(c, EDGE, 454, "The next tag is H.", 22, SERIF)
    txt(c, 244, 453, "Update a ← 9a/8. The new arrival satisfies ax < 3/2.", 12)
    field(c, EDGE, 483, "Running a =", 238)
    field(c, 264, 483, "So x <", 465)
    field(c, 493, 483, "Hence d <", 751)
    txt(c, EDGE, 511, "Mark the revised native interval on the same ruler. Compare its upper edge with the saved log lower edge.", 11.5)
    field(c, EDGE, 545, "Which occurrence wins, and why?", 751)
    base.footer(c, "Reader proof   /   Hand over the chalk after the first verdict.", 3)


def key_controller(c):
    base.header(c, "Writer’s key  /  §11.3", "One bit from two sweeps")
    lines(c, EDGE, 116, ["The 24-notch construction models the controller on a chosen increasing scale. For a middle k,",
                          "payments are k − 4 and 32 − k. The first peg is 4 + 14 = 18. Rearming at k sets the next at k + 14."], 11.5)
    cols = (EDGE, 134, 238, 418, 703)
    for x, s in zip(cols, ["Middle", "Payments", "First peg at 18", "Second peg", "Bit"]):
        label(c, x, 159, s.upper())
    line(c, EDGE, 167, W - EDGE, 167, 0.8)
    trials = [
        ("17", "13, 15", "Missed", "31 · reached before closing", "0"),
        ("18", "14, 14", "Reached at arrival", "32 · reached at closing", "1"),
        ("19", "15, 13", "Reached before arrival", "33 · missed", "0"),
    ]
    for i, trial in enumerate(trials):
        y = 186 + 23 * i
        for x, s in zip(cols, trial):
            txt(c, x, y, s, 12)
    line(c, EDGE, 241, W - EDGE, 241, 0.65)
    lines(c, EDGE, 263, ["Before the bit, 24 + 8 − 4 = 28 fits all three plays. With bit 1 each payment is at least 14.",
                         "Their sum is 28, so both equal 14. With bit 0 one fell short and the other exceeded 14.",
                         "The trials at 17 and 19 send Dido the same 0 with opposite short moves."], 11.5, 16)
    txt(c, EDGE, 332, "Replay the same 4 → 19 → 32 sweep", 19, "Sans")
    put(c, "unrolled-track", TRACK_X, 379)
    put(c, "retained-piece", TRACK_X + local_notch(19), 431)
    txt(c, EDGE, 453, "From held 19, the peg at 33 is missed.", 12)
    put(c, "retained-piece", TRACK_X + local_notch(18), 476)
    txt(c, EDGE, 498, "From strike 18, the peg at 32 is reached.", 12)
    txt(c, EDGE, 525, "The mistaken replay reports 1 on payments of 15 and 13. The first move’s extra space bought that false pass.", 11)
    anchors(c, [("§11.3  What settles the silent move?", 417, 431), ("§13.4  The public hoop", 592, 598),
                ("App. B  The 24-notch record", 987, 996)])
    base.footer(c, f"Manuscript checkout   /   {REV}", 1)


def key_bookmarks(c):
    base.header(c, "Writer’s key  /  §12.3", "Spend the saved lower edge")
    label(c, EDGE, 118, "AT SELECTION")
    lines(c, EDGE, 139, ["After G–H–H, a = b = (3/4)(9/8)² = 243/256. The pair is x and bx, with 4/3 ≤ x < 3/2.",
                         "Multiply the opening interval by 1 − b = 13/256. This gives d in [13/192, 39/512).",
                         "The saved λ = log₂(256/243) lies in [19/256, 5/64). The overlap is [19/256, 39/512).",
                         "Wait. The two rooted histories on the next page show why the public record cannot choose a winner."], 11.5, 17)
    label(c, EDGE, 220, "ON THE COMMON RULER   /   ONE DIVISION = 1/1536")
    worked_ruler(c, 251)
    txt(c, EDGE, 339, "After H the upper native edge sits just past 109½ divisions. The old log lower edge is at 114.", 11.5)
    line(c, EDGE, 355, W - EDGE, 355, 0.6)
    label(c, EDGE, 379, "AFTER THE NEXT H")
    lines(c, EDGE, 401, ["The running factor becomes a = (9/8)(243/256) = 2187/2048. The condition ax < 3/2 gives",
                         "x < (3/2)(2048/2187) = 1024/729. Keep b = 243/256, so d = (13/256)x < 52/729.",
                         "Since 52 × 256 = 13,312 < 13,851 = 19 × 729, the edges satisfy d < 52/729 < 19/256 ≤ λ."], 11.5, 19)
    txt(c, EDGE, 479, "The opening wins.", 22, SERIF)
    txt(c, EDGE, 503, "Here x > bx and D(x) − D(bx) = log₂(x/bx) − (x − bx) = λ − d > 0. The saved log edge suffices.", 11.5)
    anchors(c, [("§12.1  Compare the advances", 475, 483), ("§12.3  Use the saved lower edge", 505, 524),
                ("App. B  The G–H–H handoff", 949, 976)])
    base.footer(c, "Manuscript calculation   /   BookmarkTrace.worked_handoff and fourth_report_with_saved_log", 2)


def key_histories(c):
    base.header(c, "Writer’s key  /  §12.3", "Why the first verdict must wait")
    lines(c, EDGE, 118, ["Overlapping enclosures leave this bound comparison open. To rule out every decoder of the",
                         "same public handoff, exhibit two actual openings with opposite winners."], 12, 18)
    txt(c, EDGE, 179, "Rooted arrival 11", 21, SERIF)
    txt(c, 411, 179, "Rooted arrival 42", 21, SERIF)
    lines(c, EDGE, 204, ["6 halvings. The opening is 3¹¹/2¹⁷.", "The public tags are G–H–H.",
                         "13 × 14 × 3¹¹ < 2²⁵ gives d < 1/14.", "The opening has the larger Day error."], 12, 18)
    lines(c, 411, 204, ["24 halvings. The opening is 3⁴²/2⁶⁶.", "The public tags are G–H–H.",
                          "13 × 93 × 3⁴² > 7 × 2⁷⁴ gives d > 7/93.", "The G–H–H closing has the larger Day error."], 12, 18)
    line(c, EDGE, 279, W - EDGE, 279, 0.6)
    lines(c, EDGE, 304, ["Each x lies in [4/3, 3/2), with previous position 4x/3. Both are witnessed halvings. Both give the",
                         "same pair of role names, factors, opening enclosure and saved log interval through report three.",
                         "Even the exact log span agrees. The integer tests 2 × 243¹⁴ < 256¹⁴ and 256⁹³ < 2⁷ × 243⁹³ give",
                         "1/14 < λ < 7/93. Thus λ − d is positive at arrival 11 and negative at arrival 42.",
                         "Their fourth tags are H and G, respectively. The receiver learns H only after recording her first verdict."], 11.5, 19)
    line(c, EDGE, 405, W - EDGE, 405, 0.6)
    label(c, EDGE, 427, "CHECKS ON THE EXPORTED PAGES")
    lines(c, EDGE, 449, ["With the board out of view, Dido received identical zero slips for opposite misses. The 19 replay",
                         "produced a false pass. With the lower panel masked, both bookmark names, all saved bounds,",
                         "the ruler and the first decision field remained visible. The fourth tag settled the same pair."],
          11.5, 17)
    txt(c, EDGE, 521, "Paper trial pending. No printer was available for this pass.", 11.5)
    anchors(c, [("§12.2  Save the question with the calculation", 489, 503), ("§12.3  The two rooted arrivals", 522, 524),
                ("App. B  Rooted certificates", 978, 985)])
    base.footer(c, "Verifier’s arithmetic   /   BookmarkTrace.opposite_histories", 3)


def make_pdf(filename, role, pages):
    c = Canvas(str(HERE / filename), pagesize=(W, H), pageCompression=1, invariant=1)
    c.setTitle(f"There and Back Again — Rearm at arrival and Keep the bookmarks still — {role}")
    c.setAuthor("Landfall")
    c.setSubject(f"Single-sided landscape Letter at actual size. Manuscript {REV}.")
    track_forms(c)
    ruler_form(c)
    for page in pages:
        page(c)
    c.save()


if __name__ == "__main__":
    make_pdf("reader-proof.pdf", "Reader proof", [didos_card, controller, bookmarks])
    make_pdf("writers-key.pdf", "Writer’s key", [key_controller, key_bookmarks, key_histories])
