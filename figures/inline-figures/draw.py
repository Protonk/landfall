"""Generate the manuscript figures and three additional studies with Python 3.9+."""

import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import cos, log2, pi, sin
from pathlib import Path
from xml.etree import ElementTree as ET

OUT = Path(__file__).resolve().parent
INK = "#1d3036"
TEAL = "#006957"
LIGHT = "#d5e8e0"
RUST = "#a04523"
PEACH = "#f6e5d6"
GRAY = "#65757a"
GRID = "#bac5c3"
WHITE = "#ffffff"


def number(v):
    return f"{float(v):.4f}".rstrip("0").rstrip(".")


class Figure:
    def __init__(self, height, title, description):
        self.root = ET.Element("svg", xmlns="http://www.w3.org/2000/svg",
                               width="720", height=str(height), viewBox=f"0 0 720 {height}",
                               role="img", attrib={"aria-labelledby": "title desc"})
        ET.SubElement(self.root, "title", id="title").text = title
        ET.SubElement(self.root, "desc", id="desc").text = description
        self.rect(0, 0, 720, height, WHITE)

    def add(self, tag, **attrs):
        return ET.SubElement(self.root, tag, {
            k.replace("_", "-"): number(v) if isinstance(v, (int, float, F)) else v
            for k, v in attrs.items()})

    def label(self, x, y, value, size=17, color=INK, anchor="start", bold=False):
        self.add("text", x=x, y=y, text_anchor=anchor, fill=color, font_size=size,
                 font_family="Helvetica, Arial, sans-serif",
                 font_weight="bold" if bold else "normal").text = str(value)

    def line(self, x1, y1, x2, y2, color=INK, width=1.5, **attrs):
        self.add("line", x1=x1, y1=y1, x2=x2, y2=y2, stroke=color, stroke_width=width, **attrs)

    def rect(self, x, y, w, h, color):
        self.add("rect", x=x, y=y, width=w, height=h, fill=color)

    def dot(self, x, y, r, fill=INK, stroke="none", width=1):
        self.add("circle", cx=x, cy=y, r=r, fill=fill, stroke=stroke, stroke_width=width)

    def path(self, points, color, width=2, fill="none"):
        self.add("polyline", points=" ".join(f"{number(x)},{number(y)}" for x, y in points),
                 fill=fill, stroke=color, stroke_width=width, stroke_linejoin="round")

    def encode(self):
        ET.indent(self.root)
        return ET.tostring(self.root, encoding="utf-8", xml_declaration=True) + b"\n"


def step(x):
    y = x * F(3, 2)
    return y / 2 if y >= 2 else y


def circular_visits():
    fig = Figure(298, "A near return becomes a small stride",
                 "Two equal phase circles show consecutive fifths and visits at multiples of twelve. "
                 "The second sample reaches the highlighted arc at tick 240.")
    r = F(3**12, 2**19)
    assert 1 < r and r**51 < 2 < r**52
    arc_lo, arc_hi = F(3, 8), F(13, 32)

    def inside(x):
        return 2**12 <= x**32 < 2**13

    def point(cx, t, radius=88):
        return cx + radius*sin(2*pi*t), 148-radius*cos(2*pi*t)

    x = F(1)
    walk = []
    for _ in range(613):
        walk.append(x)
        x = step(x)
    assert walk[12] == r
    assert all(walk[12*k] == r**k for k in range(52))
    assert [i for i in range(13) if inside(walk[i])] == []
    assert [k for k in range(52) if inside(walk[12*k])] == [20]
    for cx, subtitle, ticks in [(176, "Every tick", range(13)), (539, "Every twelfth tick", range(0, 613, 12))]:
        fig.label(cx, 27, subtitle, 22, anchor="middle", bold=True)
        fig.dot(cx, 148, 88, "none", GRAY, 1.6)
        arc = [point(cx, arc_lo+(arc_hi-arc_lo)*i/50) for i in range(51)]
        fig.path(arc, PEACH, 17)
        fig.path(arc, RUST, 1.8)
        for tick in ticks:
            px, py = point(cx, log2(float(walk[tick])))
            fig.dot(px, py, 3.2 if tick else 4.6, TEAL if inside(walk[tick]) else INK)
        if cx == 176:
            fig.label(cx, 152, "ticks 0–12", 17, anchor="middle")
        else:
            fig.label(cx, 121, "Seam detail", 15, anchor="middle")
            seam = cx-17
            fig.line(seam-27,151,seam+66,151,GRAY)
            for tick,offset,tx,ty in [(612,log2(float(walk[612]))-1,-40,177),
                                       (0,0,4,142),(12,log2(float(r)),54,177)]:
                sx = seam+2710*offset
                fig.line(sx,147,sx,155,INK,1.6)
                fig.line(sx,151,seam+tx,ty-6,GRAY,1)
                fig.label(seam+tx,ty,tick,14,anchor="middle")
    for tick, label, lx, ly in [(0,"0",156,56),(12,"12",210,61)]:
        px, py = point(176, log2(float(walk[tick])))
        fig.line(px, py-3, lx, ly-2, GRAY, 1)
        fig.label(lx, ly-5, label, 15, anchor="middle")
    px, py = point(539, log2(float(walk[240])))
    fig.line(px+3, py+3, px+31, py+25, TEAL)
    fig.label(px+34, py+30, "240", 17, TEAL, bold=True)
    fig.label(176, 267, "Twelve fifths end just past home.", 16, anchor="middle")
    fig.label(539, 267, "Tick 612 still falls short of home.", 16, anchor="middle")
    fig.label(360, 292, "Clockwise phase in turns  ·  shaded arc [3/8, 13/32)", 15, GRAY, "middle")
    return fig


def ford_cut():
    fig = Figure(333, "The first circle that fits the carry bracket",
                 "Ford circles at one half and two thirds touch. The largest interior circle "
                 "touching both is based at three fifths. The bracket is unchanged on tick four.")
    lo, hi = F(1,2), F(2,3)
    mid = F(lo.numerator+hi.numerator, lo.denominator+hi.denominator)
    assert mid == F(3,5)
    inner = sorted({F(p,q) for q in range(1,13) for p in range(q+1) if lo < F(p,q) < hi})
    assert [z for z in inner if z.denominator <= 5] == [mid]

    def radius(z):
        return F(1, 2*z.denominator**2)

    def tangent(a,b):
        return (a-b)**2+(radius(a)-radius(b))**2 == (radius(a)+radius(b))**2

    assert all(tangent(a,b) for a,b in [(lo,hi), (lo,mid), (mid,hi)])
    assert all(not tangent(lo,z) or not tangent(z,hi) for z in inner if z != mid)
    scale = 960
    def project(z):
        return 142 + scale*(z-lo)
    for z in [lo,hi] + inner:
        rad = scale*radius(z)
        color = TEAL if z == mid else INK if z in (lo,hi) else GRAY
        fig.dot(project(z), 268-rad, rad, "#bad5ca" if z == mid else WHITE, color, 2 if z in (lo,mid,hi) else 1)
    for z in (lo,mid,hi):
        rad = scale*radius(z)
        fig.label(project(z), 273-rad, f"q = {z.denominator}" if z != mid else "5",
                  17 if z != mid else 15, TEAL if z == mid else GRAY, "middle")
    fig.line(18,268,363,268)
    for z in (lo,mid,hi):
        fig.line(project(z), 268, project(z), 275, TEAL if z == mid else INK)
        fig.label(project(z), 297, z, 18, TEAL if z == mid else INK, "middle", z == mid)
    fig.label(189, 323, "Candidate rate", 16, GRAY, "middle")
    fig.label(398, 54, "What the carry receiver keeps", 19, bold=True)
    x = F(1)
    low, high, wraps = F(0), F(1), 0
    cells = []
    for n in range(1,6):
        wraps += 3*x >= 4
        x = step(x)
        low, high = max(low, F(wraps,n)), min(high, F(wraps+1,n))
        cells.append((low,high))
    assert cells[2:] == [(lo,hi),(lo,hi),(lo,mid)]
    def right_x(z):
        return 495 + 181*(z-lo)/(hi-lo)
    for n,(a,b) in enumerate(cells[2:],3):
        y = 103 + (n-3)*57
        fig.label(399,y+6,f"Tick {n}", 17)
        fig.line(right_x(lo),y,right_x(hi),y,GRID,1)
        fig.line(right_x(a),y,right_x(b),y,TEAL,4)
        fig.dot(right_x(a),y,4.5,TEAL)
        fig.dot(right_x(b),y,4.5,WHITE,TEAL,2)
    for z in (lo,mid,hi):
        fig.label(right_x(z),253,z,16,anchor="middle")
    fig.label(398,291,"A halving at 4 leaves the bracket intact.", 15)
    fig.label(398,314,"The zero at 5 excludes the new cut.", 15)
    return fig


def framed_heads():
    fig = Figure(308, "One continuation separates sixteen heads",
                 "Eight shared terminal reports each split into two after appending digit two. "
                 "Four rows beneath them show the answer bits for the four possible prefix queries.")
    S = 5
    records = []
    for mask in product((0,1), repeat=S-1):
        boundaries = [0] + [i for i,bit in enumerate(mask,1) if bit] + [S]
        head = [b-a for a,b in zip(boundaries,boundaries[1:])]
        def evaluate(tail):
            for a in reversed(head):
                tail = (2-tail)/2**a
            return 2**(S+1)*tail
        terminal, appended = evaluate(F(0)), evaluate(F(1,2))
        bits = tuple(sum(mask[:k]) % 2 for k in range(1,S))
        assert appended.denominator == 1
        assert bits == tuple((int(appended) >> (S+1-k)) & 1 for k in range(1,S))
        records.append((terminal, appended, bits, tuple(head)))
    counts = Counter(t for t,v,b,head in records)
    assert len(counts) == 8 and set(counts.values()) == {2}
    assert len({b for t,v,b,head in records}) == 16
    def px(k):
        return 104 + k*9.42
    fig.label(102,24,"Each pair of heads shares a terminal report (scaled by 64)",17, bold=True)
    for t in sorted(counts):
        fig.label(px(t),54,int(t),16,anchor="middle")
    for t,v,bits,head in records:
        color = RUST if t == 4 else TEAL
        fig.line(px(t),69,px(v),139,color,2)
        if t == 4:
            assert (v,head) in [(3,(5,)),(5,(4,1))]
            tx,ty = (105,101) if head == (5,) else (167,115)
            fig.line(tx+(3 if head==(5,) else -3),ty-4,(px(t)+px(v))/2,104,color,1)
            fig.label(tx,ty,"(5)" if head==(5,) else "(4, 1)",15,color,
                      "end" if head==(5,) else "start")
        fig.dot(px(v),139,3.5,color)
        fig.label(px(v),163,int(v),14,anchor="middle")
        for k,bit in enumerate(bits,1):
            fig.dot(px(v),185+21*(k-1),5.1,INK if bit else WHITE,INK,1)
    for t in counts:
        fig.dot(px(t),69,4,INK)
    fig.label(15,149,"Append 2",16,TEAL,bold=True)
    for k in range(1,S):
        fig.label(96,190+21*(k-1),f"k {k} · bit {S+1-k}",15,GRAY,"end")
    fig.label(104,281,"Each column answers the four queries by prefix length k.",16)
    fig.dot(110,301,4.6,INK,INK)
    fig.label(122,306,"one",14)
    fig.dot(182,301,4.6,WHITE,INK)
    fig.label(194,306,"zero",14)
    return fig


def tent_witness():
    fig = Figure(299, "Twelve tents on the ruler, two in the payment",
                 "The original and shifted sums agree at eleven peaks. Subtraction gives a positive "
                 "and a negative tent inside the shaded missed interval. Every other departure pays the stride.")
    theta = log2(1.5)
    k = 12
    # Integer power bounds enclose theta. Check the support ordering throughout the enclosure.
    low,high = F(58496,100000), F(58497,100000)
    assert 2**158496 < 3**100000 < 2**158497
    a,b = F(1,5), F(3,10)
    def geometry(angle):
        w = k*angle-7
        c, r = a+w, w/2
        centers = [(c+j*angle)%1 for j in range(k+1)]
        return w,r,centers
    wlo,rlo,clo = geometry(low)
    whi,rhi,chi = geometry(high)
    assert 0 < wlo <= whi < (b-a)/4
    assert all(int(a+k*low-7+j*low) == int(a+k*high-7+j*high) for j in range(k+1))
    assert all(0 < u-rhi and v+rhi < 1 for u,v in zip(clo,chi))
    # The supports at j=0 and j=k meet at a zero; all others are separate.
    order = sorted(range(k+1),key=lambda j:clo[j])
    for i,j in zip(order,order[1:]):
        if (i,j) == (0,k):
            continue
        assert chi[i]+rhi < clo[j]-rhi
    assert a < clo[0]-rhi and chi[k]+rhi < b
    original = Counter(range(1,k+1))
    shifted = Counter(range(k))
    difference = shifted.copy()
    difference.subtract(original)
    assert {j:q for j,q in difference.items() if q} == {0:1,k:-1}

    w,r,centers = geometry(theta)
    def px(s):
        return 167+526*s
    fig.rect(px(a),41,px(b)-px(a),202,PEACH)
    for edge in (a,b):
        fig.line(px(edge),41,px(edge),243,GRAY,1,stroke_dasharray="4 3")
    fig.label((px(a)+px(b))/2,25,"missed starts",16,RUST,"middle")
    for y,terms,label in [(83,original,"Ruler error"),(148,shifted,"One stride later"),(210,difference,"Payment error")]:
        fig.label(14,y+5,label,17,bold=True)
        fig.line(px(0),y,px(1),y,GRAY,1.2)
        for j,coef in terms.items():
            if not coef:
                continue
            c = centers[j]
            color = TEAL if coef > 0 else RUST
            pts = [(px(c-r),y),(px(c),y-coef*28),(px(c+r),y)]
            fig.path(pts,color,1.6,LIGHT if coef > 0 else PEACH)
    for s in (F(0), F(1,4), F(1,2), F(3,4), F(1)):
        fig.line(px(s),245,px(s),250,GRAY)
        fig.label(px(s),268,s,15,anchor="middle")
    fig.label(430,293,"Departure phase, in turns",16,GRAY,"middle")
    return fig


def bookmark_columns():
    fig = Figure(433, "Twenty-four columns from one unchanged interval",
                 "Upper plot shows inverse seam cuts over the whole halving circle, the eligible G–H–H "
                 "strip and its surviving tie interval. Only three cuts alter that interval over the "
                 "displayed depths. Lower plot shows the corresponding limiting column fractions.")
    J = (F(4,3),F(3,2))
    tie_lo,tie_hi = F(37,25),F(149,100)
    def below_tie(z):
        return 2**(13*z.numerator)*243**(256*z.denominator) < 256**(256*z.denominator)
    assert below_tie(tie_lo) and not below_tie(tie_hi)
    lo,hi = J
    cut = F(1)
    cells = []
    cuts = []
    for depth in range(1,35):
        cut = 4*cut/3 if cut < F(9,8) else 8*cut/9
        if lo < cut < hi:
            assert cut <= tie_lo or cut >= tie_hi
            if cut <= tie_lo:
                lo = cut
            else:
                hi = cut
        if depth >= 3:
            cells.append((lo,hi))
            cuts.append(cut)
    assert len(cells)==32
    assert [i+1 for i,cell in enumerate(cells) if i==0 or cell != cells[i-1]] == [1,2,5,29]
    assert cells[4] == (F(262144,177147), J[1])
    assert cells[28] == (cells[4][0], F(2**83,3**52))
    def weight(cell):
        return log2(float(cell[1]/cell[0]))/log2(float(J[1]/J[0]))
    p = weight(cells[4])
    assert abs(p - (7*(2-1/log2(1.5))-2)/(2-1/log2(1.5))) < 1e-13
    x0, w = 79, 19
    end = x0+32*w
    def py(z):
        return 149-99*log2(float(z))/log2(1.5)
    fig.label(15,21,"Where the backward cut falls",19,bold=True)
    fig.rect(x0,py(J[1]),32*w,py(J[0])-py(J[1]),PEACH)
    fig.line(x0,py(J[0]),end,py(J[0]),RUST,1)
    fig.line(x0,py(F(1)),end,py(F(1)),GRID,1)
    for j,(cut,cell) in enumerate(zip(cuts,cells),1):
        x = x0+(j-1)*w
        fig.rect(x,py(cell[1]),w,py(cell[0])-py(cell[1]),LIGHT)
        cx,cy = x+w/2,py(cut)
        if j > 1 and cell != cells[j-2]:
            fig.path([(cx,cy-4),(cx+4,cy),(cx,cy+4),(cx-4,cy),(cx,cy-4)],RUST,1,RUST)
        else:
            fig.dot(cx,cy,2.8,INK)
    for y,label in [(py(J[1])+5,"1"),(py(J[0])+5,"1 − α"),(py(1)+5,"0")]:
        fig.label(x0-10,y,label,15,GRAY,"end")
    fig.label(683,19,"Log phase on the halving circle",15,GRAY,"end")
    fig.rect(81,170,15,13,PEACH)
    fig.label(102,182,"G–H–H openings",15)
    fig.rect(255,170,15,13,LIGHT)
    fig.label(276,182,"still admit both winners",15)
    fig.path([(471,172),(475,176),(471,180),(467,176),(471,172)],RUST,1,RUST)
    fig.label(482,182,"cut changes a tie-interval edge",15)
    fig.label(15,224,"Limiting share of eligible openings still needing a report",19,bold=True)
    y0, h = 362, 110
    for frac in (0,0.5,1):
        y = y0-h*frac
        fig.line(x0,y,end,y,GRID,1)
        fig.label(x0-10,y+5,f"{frac:.0%}",15,GRAY,"end")
    for j,cell in enumerate(cells,1):
        v = weight(cell)
        fig.rect(x0+(j-1)*w+0.6,y0-h*v,w-1.2,h*v,TEAL if 5<=j<=28 else GRAY)
    for j in (1,5,10,15,20,25,28,32):
        x = x0+(j-.5)*w
        fig.line(x,y0,x,y0+5,GRAY)
        fig.label(x,y0+24,j,15,anchor="middle")
    fig.label(385,418,"Additional report j  ·  column j uses the cuts through report j + 2",
              16,GRAY,"middle")
    left, right = x0+4*w+1, x0+28*w-1
    y = 324
    fig.line(left,y,right,y,TEAL)
    for x in (left,right):
        fig.line(x,y,x,y+8,TEAL)
    fig.label((left+right)/2,y-30,f"The same {p:.1%} occupy 24 columns",18,TEAL,"middle",True)
    return fig


FIGURES = {
    "twelfth-tick-orbit": circular_visits,
    "ford-carry-cut": ford_cut,
    "sixteen-continuations": framed_heads,
    "tents-on-a-missed-interval": tent_witness,
    "twenty-four-columns": bookmark_columns,
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify arithmetic and compare existing SVG bytes")
    args = parser.parse_args()
    for name,build in FIGURES.items():
        path = OUT/(name+".svg")
        image = build().encode()
        if args.check:
            if path.read_bytes() != image:
                raise SystemExit(f"Stale image: {path}")
        else:
            path.write_bytes(image)
        print(name)


if __name__ == "__main__":
    main()
