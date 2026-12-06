"""Regenerate the three manuscript figures with Python 3.9+ (standard library)."""

from fractions import Fraction
from math import log2
from pathlib import Path
import xml.etree.ElementTree as ET


OUTPUT = Path(__file__).resolve().parent
INK = "#202e34"
TEAL = "#14655f"
RUST = "#994422"
GUIDE = "#acb9b9"
PALE = "#e8f2ef"
PAPER = "white"


class Drawing:
    """SVG with a shared type scale. All layout coordinates are in viewBox units."""

    def __init__(self, width, height, title, description):
        self.root = ET.Element("svg", {
            "xmlns": "http://www.w3.org/2000/svg", "viewBox": f"0 0 {width} {height}",
            "width": str(width), "height": str(height), "role": "img",
            "aria-labelledby": "title desc",
        })
        ET.SubElement(self.root, "title", id="title").text = title
        ET.SubElement(self.root, "desc", id="desc").text = description
        self.rect(0, 0, width, height, PAPER)

    def element(self, tag, **attributes):
        return ET.SubElement(self.root, tag, {
            name.replace("_", "-"): f"{value:.3f}" if isinstance(value, float) else str(value)
            for name, value in attributes.items()
        })

    def line(self, x1, y1, x2, y2, color=INK, weight=1.5, dash=None):
        stroke = self.element("line", x1=x1, y1=y1, x2=x2, y2=y2,
                              stroke=color, stroke_width=weight)
        if dash:
            stroke.set("stroke-dasharray", dash)

    def dot(self, x, y, color=INK, *, hollow=False, radius=5):
        self.element("circle", cx=x, cy=y, r=radius, stroke=color,
                     stroke_width=2, fill=PAPER if hollow else color)

    def rect(self, x, y, width, height, color):
        self.element("rect", x=x, y=y, width=width, height=height, fill=color)

    def text(self, x, y, label, *, anchor="middle", size=19, color=INK, numeric=False):
        family = "Georgia, DejaVu Serif, serif" if numeric else "Arial, Helvetica, sans-serif"
        self.element("text", x=x, y=y, text_anchor=anchor, font_family=family,
                     font_size=size, fill=color).text = label

    def save(self, name):
        ET.indent(self.root, space="  ")
        ET.ElementTree(self.root).write(OUTPUT / name, encoding="utf-8", xml_declaration=True)


def middle_mark():
    # Example 3.1 and §10.3. Measure lifted advance from the opening at 9/8.
    opening = Fraction(9, 8)
    rho = log2(Fraction(3, 2))
    defect = log2(Fraction(72, 67))

    def x(advance):
        return 180 + 650 * advance / (2 * rho)

    g = Drawing(910, 300, "Two moves with the same total advance",
                "The two rulers agree at 9/8 and 81/64. At 27/16 the bent ruler reads "
                "low by d. Its first move is shorter by d and its second longer by d.")
    top, bottom = 91, 204
    end = x(2 * rho)
    for advance, label in [(0, "9/8"), (rho, "27/16"), (2 * rho, "81/64")]:
        g.text(x(advance), 32, label, numeric=True, size=22)
        g.line(x(advance), 42, x(advance), top - 8, GUIDE)
    for pos in (x(0), end):
        g.line(pos, top + 8, pos, bottom + 37, GUIDE, dash="3 5")

    # Both scales agree at the seam. The second move halves on the way to 81/64.
    seam = x(1 - log2(opening))
    # Break the guide around the payment labels.
    for y1, y2 in [(42, top - 37), (top - 4, bottom - 37), (bottom - 4, bottom + 11)]:
        g.line(seam, y1, seam, y2, GUIDE, dash="3 5")
    g.text(seam, 32, "seam", size=16)
    for y, name, middle, payments, color in [
        (top, "Logarithmic ruler", rho, ("ρ", "ρ"), TEAL),
        (bottom, "Bent ruler", rho - defect, ("ρ − d", "ρ + d"), RUST),
    ]:
        g.text(17, y + 6, name, anchor="start", size=18)
        g.line(x(0), y, end, y, color, 4)
        for pos in (x(0), x(middle), end):
            g.dot(pos, y, color)
        for left, right, payment in [(0, middle, payments[0]), (middle, 2 * rho, payments[1])]:
            g.text((x(left) + x(right)) / 2, y - 12, payment, numeric=True, size=23)

    # The two thin guides expose the displacement of the very same native label.
    y = (top + bottom) / 2
    low, exact = x(rho - defect), x(rho)
    g.line(exact, top + 7, exact, y + 5, GUIDE, dash="3 4")
    g.line(low, y - 5, low, bottom - 7, GUIDE, dash="3 4")
    g.line(low, y, exact, y, INK)
    g.line(low, y, low + 6, y - 4)
    g.line(low, y, low + 6, y + 4)
    g.text((low + exact) / 2, y - 9, "d", numeric=True)
    g.line(x(0), 250, end, 250)
    for pos in (x(0), end):
        g.line(pos, 243, pos, 251)
    g.text((x(0) + end) / 2, 280, "Total lifted advance   2ρ", size=19)
    g.save("middle-mark.svg")


def one_lap():
    # §6.4 and Appendix B, “The same ruler on two walks.” Omit the repeated final 16.
    N = 16
    lap = [16, 24, 18, 27, 20, 30, 22]
    visits = sorted(Fraction(k, N) for k in lap)
    rounded = Fraction(20, 16)
    exact = Fraction(81, 64)

    def below(x):
        return sum(v < x for v in visits)

    def native(x):
        return 66 + 430 * float(x - 1)

    def height(count):
        return 275 - 27 * count

    g = Drawing(910, 345, "A ruler made from one rounded lap",
                "The fraction of visits strictly below x rises just after each visited label. "
                "At the fourth rounded arrival, 80/64, it is 2/7. At the exact arrival, "
                "81/64, it is 3/7 on the same ruler.")
    g.text(17, 36, "Fraction of one lap strictly below x", anchor="start", size=21)
    g.line(538, 20, 538, 320, GUIDE)
    for count, label in [(0, "0"), (2, "2/7"), (4, "4/7"), (len(lap), "1")]:
        y = height(count)
        g.text(48, y + 6, label, anchor="end", numeric=True)
        g.line(native(1), y, native(2), y, GUIDE, 1, dash="2 5")
    for value in (Fraction(1), rounded, Fraction(3, 2), Fraction(2)):
        g.text(native(value), 305, str(value), numeric=True)
    g.text((native(1) + native(2)) / 2, 333, "Native mantissa x", size=17)
    for value, next_value in zip(visits, visits[1:] + [Fraction(2)]):
        count = below(value)
        pos = native(value)
        g.line(pos, height(count), pos, height(count + 1), GUIDE, 1, dash="2 4")
        g.line(pos, height(count + 1), native(next_value), height(count + 1), TEAL, 3)
        g.dot(pos, height(count), RUST if value == rounded else TEAL, radius=3.8)
        g.dot(pos, height(count + 1), TEAL, hollow=True, radius=3.8)
    g.dot(native(2), height(len(lap)), TEAL, radius=3.8)
    g.dot(native(exact), height(below(exact)), RUST, radius=2.6)

    # Enlarge the fourth arrival horizontally so that 80/64 and 81/64 can be distinguished.
    def detail(x):
        return 678 + 125 * float((x - rounded) / (exact - rounded))

    g.text(562, 36, "Fourth arrival, enlarged", anchor="start", size=21)
    low, high = 219, 123
    for count, y in [(below(rounded), low), (below(exact), high)]:
        g.text(610, y + 6, f"{count}/{len(lap)}", anchor="end", numeric=True)
    g.line(625, low, detail(rounded), low, TEAL, 3)
    g.line(detail(rounded), low, detail(rounded), high, GUIDE, dash="3 5")
    g.line(detail(rounded), high, 884, high, TEAL, 3)
    g.line(detail(exact), high + 6, detail(exact), 251, GUIDE, dash="3 5")
    g.line(detail(rounded), low + 6, detail(rounded), 251, GUIDE, dash="3 5")
    g.dot(detail(rounded), high, TEAL, hollow=True)
    g.dot(detail(rounded), low, RUST)
    g.dot(detail(exact), high, RUST)
    for value, fraction, label in [(rounded, "80/64", "rounded"), (exact, "81/64", "exact")]:
        g.text(detail(value), 275, fraction, numeric=True, size=21)
        g.text(detail(value), 300, label, size=17)
    g.save("one-lap.svg")


def bookmark_spans():
    # §12.3: keep the log enclosure Dido had at handoff, before a ninth bisection.
    native_lower = Fraction(13, 192)
    native_upper = Fraction(39, 512)
    after_h = Fraction(52, 729)
    log_lower, log_upper = Fraction(19, 256), Fraction(5, 64)

    def x(bound):
        return 252 + 575 * float((bound - native_lower) / (log_upper - native_lower))

    g = Drawing(910, 300, "The fourth report separates the two spans",
                "The native interval after G–H–H overlaps the saved log interval. After one "
                "more H the native upper edge is 52/729, below the saved lower edge 19/256.")
    g.text(17, 35, "Enclosures for the same two bookmarks", anchor="start", size=21)
    g.rect(x(log_lower), 58, x(log_upper) - x(log_lower), 203, PALE)
    g.line(x(log_lower), 97, x(log_lower), 261, TEAL, 1.25, dash="4 4")
    for y, name, lower, upper, color in [
        (91, "Saved log span", log_lower, log_upper, TEAL),
        (162, "Native after G–H–H", native_lower, native_upper, INK),
        (233, "Native after G–H–H–H", native_lower, after_h, RUST),
    ]:
        g.text(17, y + 6, name, anchor="start", size=18)
        g.line(x(lower), y, x(upper), y, color, 4)
        g.dot(x(lower), y, color)
        g.dot(x(upper), y, color, hollow=True)
        for bound in (lower, upper):
            g.text(x(bound), y - 13, str(bound), numeric=True)
    g.line(x(after_h), 242, x(after_h), 261, GUIDE, dash="3 4")
    g.line(x(after_h), 261, x(log_lower), 261, GUIDE)
    g.text((x(after_h) + x(log_lower)) / 2, 285,
           f"{after_h} < {log_lower}", numeric=True, size=21)
    g.save("bookmark-spans.svg")


if __name__ == "__main__":
    middle_mark()
    one_lap()
    bookmark_spans()
