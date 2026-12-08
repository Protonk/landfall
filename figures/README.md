# Figures for *There and Back Again*

For the Parts I–II teaching packet, see [What to print](section-i-ii-group/README.md#what-to-print). The [shared table sheet](shared-handout-material/at-the-table.pdf) stays with the readers through §§1–3.

For the seven-key rank count, the two chains, the 46-space hoop and the bookmark tally, print the [reader’s sheets](rulers-and-bookmarks/reader-proof.pdf) and keep the [writer’s key](rulers-and-bookmarks/writers-key.pdf) for the second pass. Each page can be used on its own. [Tasks and reproduction](rulers-and-bookmarks/README.md)

The [inline figures](inline-figures/README.md) show the Ford circles in §6.2 and the cancellation of the shifted tents in §10.3. Their generator checks the fractions and tent positions used in the drawings.

## Drawings for the worked examples

Use the manuscript as the source for every numerical detail. The inputs in [draw.py](draw.py) are transcribed by hand from the passages linked under each figure. When an example changes, edit its inputs and caption together. To regenerate all three SVGs, run `python3 figures/draw.py` from the repository root with Python 3.9 or later.

![Two unrolled rulers share both endpoints. An arrow at the middle mark shows the backward displacement on the bent ruler.](middle-mark.svg)

**Figure 1. The middle mark cancels from the total.** Read each row from $9/8$ to $81/64$, crediting the halving on the second move. The logarithmic ruler pays its first piece $\rho=\log_2(3/2)$ twice. On the bent ruler the mark at $27/16$ comes earlier by $d=\log_2(72/67)$. The first move loses exactly what the second gains. Dido measures $2\rho$ between the endpoints on either ruler. [Example 3.1](../paper/THERE-AND-BACK-AGAIN.md#31-how-dido-checks-a-move) · [The bend in §10.3](../paper/THERE-AND-BACK-AGAIN.md#103-a-scale-that-dido-can-miss)

![A staircase counts visits strictly below each native mantissa. A detail enlarges the step between the rounded and exact fourth arrivals.](one-lap.svg)

**Figure 2. One visit changes the fourth payment.** Each step records one of the seven visits on the $N=16$ lap. The filled dot gives the reading at the visited label itself. At $80/64$ two visits lie below the label. At $81/64$ the visit at $80/64$ counts too, and the reading rises to $3/7$. Both moves leave rank five and halve, so the rounded move pays $4/7$ of a turn and the exact fifth pays $5/7$ on the same ruler. [The lap in §6.5](../paper/THERE-AND-BACK-AGAIN.md#rounded-lap) · [The fourth move in Appendix B](../paper/THERE-AND-BACK-AGAIN.md#fourth-fifth)

![The native span overlaps the saved log enclosure after G–H–H. After another H its upper edge lies to the left of the saved lower edge.](bookmark-spans.svg)

**Figure 3. A later report decides an earlier pair.** The shaded band is Dido’s saved enclosure of the log span between the opening and the G–H–H closing. Filled endpoints are included and open endpoints excluded. At handoff the enclosure of the native span overlaps the band. One more H lowers the native upper edge to $52/729$, below the saved lower edge $19/256$. The opening is the larger native position, so Dido can name it as the bookmark with the greater Day error before another bisection. [Claim 12.3](../paper/THERE-AND-BACK-AGAIN.md#123-use-the-saved-lower-edge) · [The saved bounds in Appendix B](../paper/THERE-AND-BACK-AGAIN.md#the-ghh-handoff-12)
