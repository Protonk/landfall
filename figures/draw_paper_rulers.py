"""Draw the two inline paper figures with Python 3.9+ and rsvg-convert."""

from fractions import Fraction
from itertools import islice
from math import cos, log2, sin, tau
from pathlib import Path
from runpy import run_path
import subprocess
import xml.etree.ElementTree as ET

from draw import Drawing, GUIDE, INK, PAPER, RUST, TEAL


MANUSCRIPT = Path(__file__).resolve().parents[1] / "paper"
CHECKS = run_path(str(MANUSCRIPT / "ruler_checks.py"))


def publish(drawing, name):
    folder = MANUSCRIPT / "figures"
    folder.mkdir(exist_ok=True)
    subprocess.run(["rsvg-convert", "--zoom", "3", "-o", str(folder / name)],
                   input=ET.tostring(drawing.root, encoding="utf-8"), check=True)


def comma_ruler():
    g = Drawing(860, 267, "The 46-space hoop and its unrolled ruler",
                "The numbers outside the hoop are arrivals. On the graph circles mark "
                "native sixteenths and squares mark fifths. The first segment is level.")
    cx, cy, radius = 138, 127, 84

    def hoop(reading, r):
        angle = tau * reading / 46
        return cx + r * sin(angle), cy - r * cos(angle)

    g.element("circle", cx=cx, cy=cy, r=radius, stroke=INK, fill="none", stroke_width=2)
    for reading in range(46):
        g.line(*hoop(reading, radius - 5), *hoop(reading, radius + 4), INK, 1.3)
    for n, reading in enumerate(CHECKS["FIFTHS"], 1):
        g.dot(*hoop(reading, radius), RUST, radius=3)
        x, y = hoop(reading, radius + 24)
        g.text(x, y + 6, "0, 12" if n == 12 else str(n), size=18)
    g.text(cx, cy - 5, "46 spaces", size=20)
    g.text(cx, cy + 18, "clockwise", size=16)

    left, right, top, bottom = 365, 828, 30, 199

    def graph(x, reading):
        return left + float(x - 1) * (right - left), bottom - reading / 46 * (bottom - top)

    g.text(left, 18, "Reading in spaces", anchor="start", size=16)
    marks = {1 + Fraction(j, 16): r for j, r in enumerate(CHECKS["SIXTEENTHS"])}
    sixteenths = list(marks.items())
    for x in marks:
        gx, _ = graph(x, 0)
        g.line(gx, top, gx, bottom, "#dde3e3", 1)
    for r in (0, 23, 46):
        _, gy = graph(1, r)
        g.text(left - 10, gy + 5, str(r), anchor="end", size=17)
        g.line(left, gy, right, gy, GUIDE, 1)
    for x in (1, Fraction(5, 4), Fraction(3, 2), Fraction(7, 4), 2):
        gx, _ = graph(x, 0)
        g.text(gx, bottom + 20, str(x), numeric=True, size=17)
    fifths = [(x, r) for (x, _), r in zip(CHECKS["exact_fifths"](), CHECKS["FIFTHS"])]
    marks.update(fifths)
    ordered = sorted(marks.items())
    for a, b in zip(ordered, ordered[1:]):
        g.line(*graph(*a), *graph(*b), TEAL, 2.1)
    for point in fifths:
        gx, gy = graph(*point)
        g.element("rect", x=gx-4, y=gy-4, width=8, height=8,
                  fill=PAPER, stroke=RUST, stroke_width=1.7)
    for point in sixteenths:
        g.dot(*graph(*point), TEAL, radius=1.8)
    g.text(cx, 261, "Arrival number on the walk", size=16)
    g.dot(413, 248, TEAL, radius=2)
    g.text(423, 253, "Native sixteenth", anchor="start", size=16)
    g.element("rect", x=605, y=244, width=8, height=8, fill=PAPER, stroke=RUST, stroke_width=1.7)
    g.text(621, 253, "Fifth arrival", anchor="start", size=16)
    publish(g, "comma-ruler.png")


def bookmark_strip():
    g = Drawing(860, 164, "Which openings still allow both winners?",
                "All of the G–H–H strip is shaded at three reports. Its left edge "
                "moves in at four and seven reports. The tie stays inside it.")
    left, right = 182, 819

    def position(x):
        return left + log2(float(x) / (4/3)) / log2((3/2) / (4/3)) * (right - left)

    tie = position(256/13 * log2(256/243))
    g.text(15, 21, "Native label", anchor="start", size=17)
    for x, label in [(left, "4/3"), (position(1024/729), "1024/729"),
                     (tie, "tie"), (right, "3/2")]:
        g.text(x, 21, label, size=18)
    g.text(15, 53, "Opening row", anchor="start", size=17)
    g.line(left, 59, right, 59, GUIDE, 1)
    for row, (_, x) in enumerate(islice(CHECKS["eligible_openings"](), 7), 1):
        gx = position(x)
        g.text(gx, 51, str(row), size=16)
        g.dot(gx, 59, INK, radius=2.3)
    for y, label, edge in [(75, "After report 3", 4/3), (107, "4–6", 1024/729),
                           (139, "7–12", 262144/177147)]:
        start = position(edge)
        g.text(15, y + 14, label, anchor="start", size=18)
        g.rect(start, y, right - start, 17, "#a7cbc4")
        g.element("rect", x=left, y=y, width=right-left, height=17,
                  fill="none", stroke=GUIDE, stroke_width=1)
        g.line(start, y, start, y+17, TEAL, 1.7)
    g.line(tie, 26, tie, 160, INK, 1.3, dash="4 3")
    publish(g, "bookmark-strip.png")


if __name__ == "__main__":
    comma_ruler()
    bookmark_strip()
