# When to Tack: Waves and Wavelets in Paintapu’s field

The seventh and final paper in the Landfall series gives the navigator both skies before a partner takes either away. Two transparent hoops let the reader register a turn. A pair of signed measuring strips lets the crew decide when to tack. [Manuscript](WHEN-TO-TACK.md) · [Reading PDF](WHEN-TO-TACK.pdf)

## Deal the hoops

Print the reading copy at actual size. Trace each hoop on its own transparent sheet, including the bow triangle and centre. The filled dots on an earlier view fit inside the rings on the later view. The maker can count clockwise from the bow and cover the numerals for play. The bow belongs to the observer’s frame. The dealer turns only the field.

- **Register a pair.** On seven notches the bow is zero. Use the two complete looks on page 1. For a secret turn with one light covered, copy only the surviving lights onto a clean rim so the cover’s position gives nothing away. On page 3 deal the same pair of complete eight-notch views under the two different orders. [Seven-notch pair](seven-hoops.svg) · [Alternating pair](alternating-hoops.svg)
- **Stand watch.** On pages 5 and 7 notch 7 is at the bow. The measuring strips and all six looks print at the same scale. Trace the strips, pin their triangles to the bow in each look, and stop uncovering the watch as soon as the crew calls tack. [Measuring strips](measuring-strips.svg) · [Six looks](watch.svg)
- **Choose the handoff.** On the final page announce the one-notch order, then decide when the earlier view leaves. The dealer’s two earlier skies and a later question let the partners test what a command slip can settle. [Handoff](WHEN-TO-TACK.md#when-may-the-first-hoop-go)

The exercise also runs with Python 3 from the repository root. The first command uses all the lit and dark notches. The next two use positive sightings alone. The fourth declares the two sightings to be a *complete* field. Their answers are `1`, `1`, `1 2 6` and `No compatible rotation.` [Runnable exercise](../../clients/when-to-tack/hoops.py)

~~~sh
python3 clients/when-to-tack/hoops.py match 7 --before 0 1 3 --after 1 2 4
python3 clients/when-to-tack/hoops.py match 7 --before 0 1 3 --visible 2 4
python3 clients/when-to-tack/hoops.py match 7 --before 0 1 3 --visible 2
python3 clients/when-to-tack/hoops.py match 7 --before 0 1 3 --after 2 4
~~~

Run `watch` to deal the six looks. Each row is a rim opened at the bow and read clockwise. Use `--key` to reveal the measurements and the first call. The dealer can supply any sequence of total shifts from the starting field. For instance, in the last command the crew can hold throughout. The `table` command deals every single turn with its missing place and both readings.

~~~sh
python3 clients/when-to-tack/hoops.py watch
python3 clients/when-to-tack/hoops.py watch --key
python3 clients/when-to-tack/hoops.py table
python3 clients/when-to-tack/hoops.py watch 3 5 7 0 --key
~~~

## What the kernels check

Both clients rotate each notch by a common shift and record the occupied positions in rim order. The source order of the lights disappears. For a complete view, `registrations` tests equality. For positive sightings, `sightings` tests inclusion. The reader has the fixed bow and the promised moves in each trial. [Lean definitions](../../clients/when-to-tack/HoopOrders.lean#L7) · [Rocq definitions](../../clients/when-to-tack/HoopOrders.v#L6)

| Declarations | Hypotheses and result |
| --- | --- |
| `opening_registration`, `any_visible_pair`, `one_visible` | Start with $0,1,3$ on seven notches. The opening looks match at shift one. Declaring $2,4$ alone to be the complete later field yields no match. At every turn, every two distinct surviving lights identify that turn. Each single sighting admits three shifts. [Lean](../../clients/when-to-tack/HoopOrders.lean#L21) · [Rocq](../../clients/when-to-tack/HoopOrders.v#L20) |
| `symmetric_registration`, `symmetric_orders` | Every odd shift takes the even field to the odd field. With the initial field fixed and the two possible histories $+1,-1$, both histories yield the same later view. Among the eight available actions, one clockwise step restores the earlier field on both. No writer of the actual inverse can succeed on both. Each client applies the earlier `common_repair_iff` directly. [Lean application](../../clients/when-to-tack/HoopOrders.lean#L41) · [Rocq application](../../clients/when-to-tack/HoopOrders.v#L48) · [Original statement and hypotheses](../what-must-be-put-right/README.md#run-the-reviewer-client) |
| `eight_readings`, `tack_exact`, `first_call`, `fourth_light` | For every rotation of $0,2,4$, the computed strip pair is $(-3,+1)$ exactly when $(6+s)\bmod8=7$. The six-look watch first satisfies this at look five (zero-based index four). Restoring the fourth light makes the local detail zero at all eight turns. [Lean](../../clients/when-to-tack/HoopOrders.lean#L56) · [Rocq](../../clients/when-to-tack/HoopOrders.v#L61) |
| `removed_reference` | Fix the surviving view $1,2,4$. The three earlier fields on the last page match it at shifts one, six and zero respectively. The first two require opposite commands. The last two share a hold and answer the later standstill question differently. [Lean](../../clients/when-to-tack/HoopOrders.lean#L79) · [Rocq](../../clients/when-to-tack/HoopOrders.v#L90) |

The proof that the matches on an arbitrary marked rim form a translate of its symmetries is in the manuscript. The printed watch is a particular finite trace. In the exact-call check, the dealer uses the turn to produce the field and the referee uses it to locate the missing place. The navigator’s `tack` function receives only the pair of strip readings. Both kernels compare its answer to the referee’s for every turn. [General proof](WHEN-TO-TACK.md#what-an-order-requires) · [Strip argument](WHEN-TO-TACK.md#which-reading-earns-the-call)

Run the shared checker from the repository root with the pinned toolchains. It compiles `RepairOrders` before `HoopOrders` and replays the clients in both kernels. [Client guide](../../clients/README.md) · [Lean setup](../../README.md#reproduce-the-lean-passes) · [Rocq versions](../../rocq/toolchain)

~~~sh
sh clients/check.sh
~~~

## Sources and reading copy

Lewis’s 1972 edition gives the Abemaman tradition he credits to Fr Sabatier and his inference about an overhead star. Printed p. 244 qualifies what can be known of the actual method. The rigid fields, bow alignment and command signals are the paper’s inventions. [Account, printed pp. 240–242](https://openresearch-repository.anu.edu.au/server/api/core/bitstreams/35973a2c-80e5-49ef-9b0a-38ee01bbdf4f/content#page=259) · [Qualification, printed p. 244](https://openresearch-repository.anu.edu.au/server/api/core/bitstreams/35973a2c-80e5-49ef-9b0a-38ee01bbdf4f/content#page=263)

Daubechies supplies the distinction between recoverability and ease of reading, and presents Haar’s elementary wavelet. Bidder’s account of registering intermediate results motivates the choice of when to remove a hoop. The earlier *Paintapu’s Field* memo asks what a machine can distinguish when it gives different configurations the same reading. Here the test of a lost distinction is the order the crew must carry out. [Daubechies, §1](https://sites.math.duke.edu/~ingrid/publications/Diff_persp.pdf#page=1) · [§2.3](https://sites.math.duke.edu/~ingrid/publications/Diff_persp.pdf#page=7) · [Bidder’s address](https://www.devonperspectives.co.uk/georgebidder/OnMentalCalculation.pdf#page=9) · [Earlier memo](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/reckoning/PAINTAPUS-FIELD.md)

From the repository root, with Pandoc on PATH and the Python package `typst` installed, run

~~~sh
python3 papers/when-to-tack/build_paper.py
~~~

The builder needs the adjacent Markdown and four SVGs. It writes the PDF beside them. The reading copy uses Pandoc 3.12.1, `typst==0.15.2` and its bundled fonts. [Builder](build_paper.py)
