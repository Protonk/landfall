"""Build the ruler and bookmark worksheets with Python 3.9+ and rsvg-convert."""

from fractions import Fraction
from itertools import islice
from math import atan2, cos, log2, sin, tau
import os
from pathlib import Path
from runpy import run_path
import subprocess
from tempfile import TemporaryDirectory
import xml.etree.ElementTree as ET

HERE = Path(__file__).resolve().parent
figures = run_path(str(HERE.parent / "draw.py"))
Drawing, INK, TEAL, GUIDE = (figures[k] for k in ("Drawing", "INK", "TEAL", "GUIDE"))
CHECK = run_path(str(HERE.parents[1] / "paper/ruler_checks.py"))
LEFT, RIGHT = 44, 568


def words(g, x, y, label, size=12.5, **options):
    g.text(x, y, label, anchor="start", size=size, **options)


def lines(g, y, labels, spacing=19):
    for i, label in enumerate(labels):
        words(g, LEFT, y + i * spacing, label)


def page(title, section, worked):
    g = Drawing(612, 792, title, section)
    g.root.set("width", "8.5in")
    g.root.set("height", "11in")
    words(g, LEFT, 31, "THERE AND BACK AGAIN", 10)
    g.text(RIGHT, 31, section, anchor="end", size=10)
    g.line(LEFT, 42, RIGHT, 42, INK, 0.8)
    words(g, LEFT, 83, title, 27, numeric=True)
    g.line(LEFT, 739, RIGHT, 739, GUIDE, 0.7)
    words(g, LEFT, 759, "Writer’s key" if worked else "Reader’s sheet", 10)
    g.text(RIGHT, 759, section, anchor="end", size=10)
    return g


def answer_space(g, y, count=2):
    for i in range(count):
        g.line(LEFT, y + 31*i, RIGHT, y + 31*i, GUIDE, 0.55)


def ranks(worked):
    g = page("What does rounding move past the cut?", "§6.5   /   The seven-key lap", worked)
    lines(g, 116, [
        "Start at 16. Multiply by 3/2, halve at 32 and round down to a whole notch.",
        "Use the rounded key for the next departure. Cover the repeated 16.",
        "The seven departures are 16, 24, 18, 27, 20, 30, 22. Circle the four wraps.",
    ])
    lines(g, 193, [
        "Plot the seven exact landings on the lower strip before rounding them.",
        "On the third strip draw the part between each stored landing and its exact",
        "landing. Include a cut t there precisely when only the stored key is below t.",
    ])
    low, high = 58, 551
    def axis(k):
        return low + float(k-16) * (high-low)/16

    keys = (16, 24, 18, 27, 20, 30, 22)
    exact = [Fraction(3*k, 4 if 3*k >= 64 else 2) for k in keys]
    for y, label in ((303, "Stored landings"), (377, "Exact landings"), (451, "Cuts that change the count")):
        words(g, LEFT, y-26, label, 13.5)
        g.line(low, y, high, y, INK, 1)
        for k in range(16,33):
            x = axis(k)
            g.line(x, y-4, x, y+5, GUIDE, 0.8)
            if k % 2 == 0:
                g.text(x, y+20, str(k), size=10)
    for k in keys:
        g.dot(axis(k), 303, INK, radius=2.4)
    if worked:
        for y in exact:
            g.dot(axis(y), 377, TEAL, radius=2.3)
            k = int(y)
            if y != k:
                g.line(axis(k), 451, axis(y), 451, TEAL, 3)
                g.dot(axis(k), 451, TEAL, hollow=True, radius=2.4)
                g.dot(axis(y), 451, TEAL, radius=2.4)
        lines(g, 503, [
            "The exact landings in lap order are 24, 18, 27, 81/4, 30, 45/2, 33/2.",
            "The three strokes cover (20, 81/4], (22, 45/2] and (16, 33/2].",
            "At the left end even the stored key is not strictly below the cut. At the right",
            "end only the stored key is below it. Each stroke lies in its own grid cell.",
        ])
        lines(g, 607, [
            "Move four leaves rank 5 and wraps. The stored landing has 2 visits below it,",
            "the exact landing 3. The payments are 7 + 2 − 5 = 4 and 7 + 3 − 5 = 5.",
            "Move the wrap departures to the front of the sorted list. The rank payment",
            "is the wrap count, with one extra rank if the exact cut catches a stroke.",
        ])
    else:
        lines(g, 512, [
            "Which end of each stroke is open? Can one cut meet two strokes?",
            "Explain your answer for any lap with distinct stored landings.",
        ])
        answer_space(g, 568)
        lines(g, 643, [
            "Replay move four from 27. Count the seven visits below the stored landing,",
            "then below the exact landing. What does the wrap add to each payment?",
        ])
        answer_space(g, 703, 1)
    return g


def chains(worked):
    g = page("Get to the mark from either side", "§§10.2 and 11.4   /   Ordered moves", worked)
    lines(g, 116, [
        "Each division is 1/8 turn. Position runs across the page, ruler reading up it.",
        "The root is (0, 0). One turn later its copy is (8, 8). Checked starts at 0, 6, 8",
        "and 10 read their own positions. Each checked move goes 5 divisions right",
        "and pays 6. Draw the four moves.",
    ])
    lines(g, 216, [
        "Start at 0, take its move, then choose start 6 on the right and take its move.",
        "Start at 8, take its move, then choose start 10 on the left. Who brackets 12?",
    ])
    def point(t, h):
        return 91 + 26*t, 506 - 13*h

    for i in range(17):
        x, y = point(i, i)
        weight = 0.55 if i % 2 == 0 else 0.22
        g.line(x, point(0,16)[1], x, 506, GUIDE, weight)
        g.line(91, y, point(16,0)[0], y, GUIDE, weight)
        if i % 2 == 0:
            g.text(x, 524, str(i), size=10)
            g.text(78, y+4, str(i), size=10, anchor="end")
    words(g, LEFT, 279, "Reading (divisions)", 11)
    g.text(507, 549, "Position (divisions)", anchor="end", size=11)
    g.line(*point(12,0), *point(12,16), INK, 0.8, dash="3 4")
    for t in (0, 6, 8, 10):
        g.dot(*point(t,t), INK, radius=2.8)
    if worked:
        def arrow(a, b, color, dash=None):
            x, y = point(*a)
            u, v = point(*b)
            g.line(x, y, u, v, color, 1.8, dash=dash)
            angle = atan2(v-y, u-x)
            for side in (-0.46, 0.46):
                g.line(u-8*cos(angle+side), v-8*sin(angle+side), u, v, color, 1.6)

        for t in (0, 6, 8, 10):
            arrow((t, t), (t+5, t+6), TEAL)
        arrow((5, 6), (6, 6), INK, "3 3")
        arrow((13, 14), (10, 10), INK, "3 3")
        for t, h in ((11, 12), (15, 16)):
            g.line(*point(t, h), *point(12, h), INK, 0.8, dash="3 3")
            g.line(*point(11.8, h), *point(12.2, h), INK, 1.4)
        g.line(*point(12, 12), *point(12, 16), INK, 2)
        lines(g, 587, [
            "From anchor 0, go to (5, 6), step right to (6, 6) and finish at (11, 12).",
            "From anchor 8, go to (13, 14), step left to (10, 10) and finish at (15, 16).",
            "The target at 12 is between the ends. Its reading lies between 12 and 16.",
        ])
        lines(g, 667, [
            "Cover the two end readings. Each chain pays twice. The step right can only",
            "help the lower count, 0 + 12. The step left keeps the upper count at most",
            "8 + 12. The target is still bracketed using just the payments and order.",
        ])
    else:
        lines(g, 586, [
            "From root 0 you end at ( ______ , ______ ).    From 8 at ( ______ , ______ ).",
            "Which end supplies the lower bound on the reading at 12? Which the upper?",
            "Cover their heights. What bounds can you get by counting the two payments?",
        ])
        answer_space(g, 676)
    return g


def board(worked):
    g = page("Spend two spaces on the comma", "§10.5   /   The 46-space ruler", worked)
    lines(g, 116, [
        "Draw the twelve arrivals clockwise on the hoop, counting from 0 at the top.",
        "On the unrolled ruler plot native sixteenths as dots and exact fifths as squares.",
        "Generate each fifth from 1 by multiplying by 3/2 and halving at 2.",
    ])
    cx, cy, radius = 152, 288, 72
    def hoop(r, d):
        return cx+d*sin(tau*r/46), cy-d*cos(tau*r/46)
    g.element("circle", cx=cx, cy=cy, r=radius, fill="none", stroke=INK, stroke_width=1.4)
    for r in range(46):
        g.line(*hoop(r,radius-3.5), *hoop(r,radius+4), INK, 0.9)
    fifths, sixteenths = CHECK["FIFTHS"], CHECK["SIXTEENTHS"]
    if worked:
        for i,r in enumerate(fifths,1):
            g.dot(*hoop(r,radius), TEAL, radius=2.2)
            x,y = hoop(r,radius+16)
            g.text(x,y+4,"0, 12" if i == 12 else str(i),size=11)
    else:
        g.text(cx, cy-radius-10, "0", size=12)
    g.text(cx,cy+4,"46 spaces",size=13)
    words(g, 265, 218, "Readings at native sixteenths", 14)
    words(g, 265, 243, "From 1 through 3/2", 12)
    words(g, 265, 263, "0   3   6   10   13   17   20   23   25", 13)
    words(g, 265, 286, "After 3/2 through 2", 12)
    words(g, 265, 306, "28   31   33   36   38   40   43   46", 13)
    words(g, 265, 339, "Readings at fifth arrivals in walking order", 13)
    words(g, 265, 360, "25   6   33   14   41   22", 13)
    words(g, 265, 379, "3   30   11   38   19   0", 13)
    words(g, LEFT, 414, "Reading in spaces", 11)
    left, right, bottom, top = 76, 552, 601, 434
    def plot(x,r):
        return left+float(x-1)*(right-left), bottom-r*(bottom-top)/46
    marks = {1+Fraction(j,16):r for j,r in enumerate(sixteenths)}
    for j,x in enumerate(marks):
        gx,_ = plot(x,0)
        g.line(gx,top,gx,bottom,GUIDE,0.5)
        if j % 4 == 0:
            g.text(gx,bottom+18,str(x),size=11)
    for r in (0,23,46):
        _,y = plot(1,r)
        g.line(left,y,right,y,GUIDE,0.7)
        g.text(left-9,y+4,str(r),anchor="end",size=11)
    if worked:
        arrivals = [(x,r) for (x,_),r in zip(CHECK["exact_fifths"](),fifths)]
        vertices = sorted(dict([*marks.items(), *arrivals]).items())
        for a,b in zip(vertices,vertices[1:]):
            g.line(*plot(*a),*plot(*b),TEAL,1.5)
        for x,r in arrivals:
            gx,gy = plot(x,r)
            g.element("rect",x=gx-3,y=gy-3,width=6,height=6,fill="white",stroke=INK,stroke_width=1)
        for x,r in marks.items():
            g.dot(*plot(x,r), TEAL, radius=1.2)
        lines(g, 649, [
            "At 531441/524288 the graph still reads 0. The payments are 25, then eleven",
            "27s. The four midpoint maxima are 2, 1/2, 1 and 1/2. Every finer parent",
            "fits inside a sixteenth of span at most 4. Its midpoint error is at most 2.",
        ])
    else:
        lines(g, 651, [
            "Join neighbors in native order. Where is the graph level? Walk it in fifth order",
            "and check the wrap payments. What are the four midpoint maxima?",
        ])
        answer_space(g, 711, 1)
    return g


def bookmarks(worked):
    g = page("Give each opening one row", "§12.6   /   The ten-column sheet", worked)
    lines(g, 114, [
        "Keep the opening and third closing of G–H–H. A stroke in column j means",
        "the tags still allow both winners before additional report j. Give each actual",
        "eligible opening one row. The numbers on the top strip are occurrence order.",
    ])
    left, right = 122, 554
    def axis(x):
        return left + log2(float(x)/(4/3)) / log2((3/2)/(4/3)) * (right-left)

    edges = [Fraction(4,3), Fraction(1024,729), Fraction(262144,177147)]
    tie = axis(256/13*log2(256/243))
    rows = [x for _,x in islice(CHECK["eligible_openings"](),7)]
    words(g,LEFT,201,"Openings",11)
    g.line(left,203,right,203,INK,0.8)
    for i,x in enumerate(rows,1):
        u = axis(x)
        g.dot(u,203,INK,radius=1.8)
        g.text(u,194,str(i),size=10.5)
    g.text(left,222,"4/3",size=11)
    g.text(right,222,"3/2",size=11)
    for edge,y,label in zip(edges,(249,280,311),("3 reports","4–6","7–12")):
        words(g,LEFT,y+12,label,11)
        start = axis(edge)
        if worked:
            g.rect(start,y,right-start,15,"#bddbd5")
        g.element("rect",x=left,y=y,width=right-left,height=15,fill="none",stroke=GUIDE,stroke_width=0.8)
        g.line(start,y,start,y+15,INK,1.2)
    g.line(tie,234,tie,332,INK,1,dash="3 2")
    g.text(tie-4,243,"tie",anchor="end",size=10)
    lines(g, 360, [
        "The short vertical ticks mark 4/3, 1024/729 and 262144/177147 in turn.",
        "Shade from each tick toward the end that keeps the tie inside. Follow each",
        "dot through the three strips. Look at report 3 before filling column 1.",
    ])
    start, step, head, height = 94, 45, 445, 24
    words(g,LEFT,head+3,"Row",11)
    for j in range(10):
        g.text(start+(j+0.5)*step,head+3,str(j+1),size=11)
    for i in range(8):
        y = head+10+i*height
        g.line(LEFT,y,start+10*step,y,GUIDE,0.65)
        if i < 7:
            g.text(62,y+16,str(i+1),size=11)
            if worked:
                for j in range(10):
                    edge = edges[0 if j==0 else 1 if j<4 else 2]
                    if rows[i] >= edge:
                        u = start+(j+0.5)*step
                        g.line(u-2,y+18,u+2,y+6,INK,1.5)
    for j in range(11):
        u = start+j*step
        g.line(u,head+10,u,head+10+7*height,GUIDE,0.6)
    if worked:
        lines(g, 648, [
            "By rows, 4 + 1 + 4 + 1 + 4 + 1 + 10 = 25. By columns, 7 + 4 + 4 + 4 + 6 = 25.",
            "The seven-report strip keeps its edges through report 30. In each of the",
            "24 columns below, only row 7 of these seven gets a stroke.",
        ])
    else:
        lines(g, 648, [
            "Total by rows __________    Total by columns __________    Per row __________",
            "Now widen the sheet. The seven-report strip keeps its edges through report 30.",
            "Continue row 7 below. Would any other row mark these columns?",
        ])
    width = (right - left)/24
    words(g, LEFT, 710, "Row 7", 11)
    for j in range(24):
        x = left+j*width
        g.element("rect", x=x, y=695, width=width, height=20, fill="none", stroke=GUIDE, stroke_width=0.6)
        if worked:
            g.line(x+width/2-2,711,x+width/2+2,699,INK,1.3)
        if j in (0,5,10,15,20,23):
            g.text(x+width/2,730,str(j+5),size=9)
    return g


def build():
    with TemporaryDirectory() as temp:
        for worked, filename in ((False, "reader-proof.pdf"), (True, "writers-key.pdf")):
            pages = []
            for draw in (ranks, chains, board, bookmarks):
                path = Path(temp) / (draw.__name__ + ".svg")
                path.write_bytes(ET.tostring(draw(worked).root, encoding="utf-8"))
                pages.append(path)
            subprocess.run(["rsvg-convert", "-f", "pdf", "-o", HERE / filename, *pages],
                           check=True, env=dict(os.environ, SOURCE_DATE_EPOCH="0"))


if __name__ == "__main__":
    build()
