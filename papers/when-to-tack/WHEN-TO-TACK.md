# When to Tack: Waves and Wavelets in Paintapu’s field

**Abstract.** What can a navigator order from two looks at a turning field of lights? On a notched hoop, one matching turn and the rotational symmetries of the first pattern give every turn compatible with two complete views. An order is justified when it works for all of them. On an eight-notch hoop, a wave measured around the whole rim and a short Haar strip together tell the navigator when a gap reaches the bow. Either strip alone can give the same reading for “hold” and “tack.”

> “When the sun gets too high, you steer by the waves.”\
> — Nainoa Thompson, [“On Wayfinding”](https://archive.hokulea.com/ike/hookele/on_wayfinding.html)

Paintapu told the crew when to tack. In an Abemaman tradition recorded by Fr Sabatier and related by David Lewis, she was navigating from Tarawa to Abemama. The wind was contrary. For hours she lay in the bottom of the canoe looking up at the sky, giving the orders for the turns. Lewis inferred that she had been observing an overhead star. A few pages later he says that the actual method of making such observations is unknown. What comes down to us is the order she gave. How she arrived at it is open.

Keep her question for the crew at your table. The hoops and their rules are ours. Give the navigator two wide views. Trace each rim below on a separate piece of transparent film or tracing paper. A short stroke marks a notch. On the earlier sheet a solid dot means lit. On the later sheet an open circle means lit, so you can see a dot through it. The triangle on each sheet records the bow at the instant of the look. All the lights move together by a whole number of notches. The bow stays with the observer.

![Trace both rims at the same size.](seven-hoops.svg)

Put the sheets together with the bows aligned. **What happened at the notch that was lit both times?** Put your finger there and answer from that notch alone.

Now keep the later sheet still. Turn the earlier sheet until the *whole* pattern comes into register. Where is its bow mark now? Which light came under your finger? You may answer by pointing.

**Which motions carry the entire observed pattern into the next one, and do those motions call for different acts?**

<!-- page break -->

## Cover any one light

At your fingertip the answer was *lit, then lit*. To fill all three circles with dots, you had to turn the earlier sheet one notch clockwise. At your fingertip you now see the dot that used to be at the bow. The dot that was under your finger has moved one place on.

Here is the maker’s key. On the seven-notch hoops count clockwise from zero at the bow. Put the first three lights at $0,1,3$ and the later three at $1,2,4$. Cover the numerals before handing over the hoops. The occupied notch common to the two views was $1$.

Let your partner deal a fresh, secret turn of the first pattern. This time have them cover any one of the three lights on the second hoop. A clean way to do it is to copy just the two remaining lights onto a fresh rim. You get two sightings and no mark telling you where the cover was. Slide the first pattern under the two sightings. How many ways fit?

Choose either visible light as your start. Count clockwise from it to the other. The same directed gap had to occur on the first hoop. Here are all the trips from one of its lights to another.

| Clockwise gap | 1 | 2 | 3 | 4 | 5 | 6 |
|:--------------|:-:|:-:|:-:|:-:|:-:|:-:|
| From | 0 | 1 | 0 | 3 | 3 | 1 |
| To   | 1 | 3 | 3 | 0 | 1 | 0 |

Each nonzero gap occurs once. If you see $2$ and $4$, their gap of two fits only the trip from $1$ to $3$. Carry its start from $1$ to $2$ and the turn is fixed. Any two sightings work by the same argument. You need preserve neither a particular pair nor a name for either light.

Rub out one more sighting. If only $2$ remains, an earlier $0$, $1$ or $3$ could have come there. Those are turns of two, one or six notches clockwise. All three are genuine plays. The extra reach of the two-light view lay in the gap you could measure *after* you saw what was left.

<!-- page break -->

## Two turns, one appearance

Make a rim with eight notches. Light every other notch. Keep a fixed bow outside the rim and leave the moving part free of scratches or pointers that could betray its turn. Your partner gives you two looks, one before the move and one after. The only moves in the bag are one notch clockwise and one notch counterclockwise.

Suppose the earlier lights occupy the even notches. After a clockwise step all four occupy the odd notches. Reset and turn counterclockwise. Check all eight places. You have the same even field before the turn and the same odd field afterwards. You can tell that every notch changed occupancy.

![Use this pair of views for both orders.](alternating-hoops.svg)

Ask your partner to write one instruction to restore the earlier appearance, then one to undo the dealer’s step. Would they send both instructions?

**Restore the earlier appearance.** Take the later hoop. Give it one clockwise step. Every odd notch goes to an even one. Try that instruction on the other play. It succeeds again.

**Undo the actual turn.** Put your hand back on the same later hoop. If the dealer went clockwise, you owe one counterclockwise step. If the dealer went counterclockwise, you owe a clockwise step. The required turns are distinct even as displacements modulo eight. Your partner can put either history behind the two sheets in your hand. Which way could you tell the crew to go?

If the dealer allowed all eight rotations, one, three, five and seven steps would each carry even to odd. Under the one-step promise only one and seven remain. Even that promise leaves the undo order undecided. The two complete views are identical across the two plays. Any measurement computed from those views, however elaborate, receives exactly the same input twice.

Put the hoops back in register by either of the successful moves. What the crew needed to recover depended on which order it heard.

<!-- page break -->

## What an order requires

Give the fixed rim $n\ge1$ notches. Write $X$ for the set lit at the first look, $Y$ for the set lit at the second, and $X+s$ for moving every member of $X$ clockwise by $s$ notches, counting around the rim. Under the common rigid-turn rule, the compatible motions are exactly

$$M(X,Y)=\{s\in\mathbb Z/n\mathbb Z:X+s=Y\}.$$

Put down one genuine match $s_0$. The turns that leave the first field as it was form its group of symmetries $H_X=\{h:X+h=X\}$. It contains zero, and following or reversing such turns preserves $X$. Each $s_0+h$ for $h\in H_X$ gives the same $Y$. Conversely, follow any match $s$ by the reverse of $s_0$. This takes $X$ back to $X$, so $s-s_0$ is a symmetry. Thus **all the matches are $s_0+H_X$**. A further promise about the move keeps just the allowed members of that set.

Check that at least one allowed match survives. A first field with three lights and a second with two, both certified complete, fails the rigid-turn rule. Report the failed match. The two-sighting game worked because the second view there was explicitly partial.

For a genuine observation, let each possible motion $s$ prescribe a command $c(s)$. The observation decides the order exactly when all the remaining motions prescribe the same available command. If they agree, send it. If two disagree, a writer holding the same observation on both plays must give the same answer and would fail on one.

If several actions can succeed, write $G(s)$ for those that work on play $s$ and $A$ for those the crew can perform. The common-action criterion from *What Must Be Put Right* asks whether

$$A\ \cap\! \bigcap_{s\in M} G(s)\ \ne\ \varnothing.$$

Here $M$ is the nonempty set of allowed matches. Send any action in the intersection. Any safe order must belong to it. The new calculation on a rim is finding which plays go into that intersection.

Two snapshots constrain the net rotation modulo a full turn. Extra laps, reversals between looks and the physical cause of the change are beyond their record. Your hand did no Euclidean division when it turned the overlay. It still distinguished lit from dark and a full match from a near miss. You could make all those comparisons before giving a single light a name.

<!-- page break -->

## Lay two strips against the bow

Set up a new eight-notch game. This time put **notch 7 at the fixed bow mark**. Zero is the next notch clockwise. Light $0,2,4$. Where a fourth light would complete the alternating pattern, at $6$, leave a gap. Announce the order before anyone turns the field. **Hold until the first look with the gap at the bow. Then call “tack” and end the watch.** This signal belongs to our board game.

Give one reader the moving field and the other two measuring strips traced from the drawing. Align the triangles. A strip adds one for each lit notch beside a plus and subtracts one for each beside a minus. An unmarked place contributes zero.

![The starting field, the whole-rim wave and the four-notch strip. The strips stay at the bow as the field turns.](measuring-strips.svg)

The first strip carries one wave all the way around the rim, $+,-,+,-,+,-,+,-$ in order from zero. Call its reading $W$. The second covers notches $4,5,6,7$ with weights $+,+,-,-$. Its reading $H$ is the count on the first half minus the count on the second.

Ingrid Daubechies asks how readily you can tell when a note sounded. A full Fourier transform carries timing information in its phase, yet the time can be hard to read off. Our $W$ is just one coefficient. What could a measurement at a chosen place and scale expose? In §2.3 Daubechies uses Alfred Haar’s wavelet, positive on the first half of an interval and negative on the second. Our short strip is its unnormalized four-notch detail. Try it on the starting field. At $4,5,6,7$ it reads $+1$. Slide it to $0,1,2,3$ and it reads zero. Return it to the bow alignment for the game.

Deal all eight turns, including no turn. For each, move the gap with the field, read both strips and decide whether to call. Cover the next page until each reader has tried the clockwise and counterclockwise one-step turns.

<!-- page break -->

## Which reading earns the call?

One clockwise step gives lights at $1,3,5$. All three lie on minus signs of the wave, so $W=-3$. Inside the short strip only $5$ is lit. It lies on the plus half, so $H=+1$. The gap has reached $7$. One counterclockwise step gives $7,1,3$. Again $W=-3$. Now only $7$ lies in the window and $H=-1$. The gap is at $5$.

Try issuing the order from either strip by itself. The whole-rim wave gives $-3$ on both these plays. The short strip gives $+1$ both on the clockwise play and before any move, when the gap was still at $6$. Each of those ties puts a hold and a tack on the same reading.

| Clockwise turn | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|:---------------|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|
| Gap arrives at | 6 | 7 | 0 | 1 | 2 | 3 | 4 | 5 |
| Wave $W$ | $+3$ | $-3$ | $+3$ | $-3$ | $+3$ | $-3$ | $+3$ | $-3$ |
| Haar $H$ | $+1$ | $+1$ | $0$ | $0$ | $0$ | $0$ | $-1$ | $-1$ |

Close your hand over the table. Why does **$W=-3$ together with $H=+1$** authorize the call?

The wave has put all three lights on the odd set. If that set were full, the short strip would see one light at $5$ on its plus half and one at $7$ on its minus half. They would cancel. Only one light is missing. A reading of $+1$ means the light at $5$ is present and the light at $7$ is missing. Conversely, a gap at $7$ puts the field on the odd set and leaves precisely that $+1$. The width and position of the strip matter. A two-notch strip over $6,7$ alone would see two dark notches on the tack play.

On turns three and five the same pair of readings, $(-3,0)$, earns a hold. The crew can perform that order with the gap still unresolved between two places. Carry both strips over to the watch.

<!-- page break -->

## Take the watch

Cover the looks below with a piece of paper. Uncover them one at a time, reading across the top row first. The dealer may turn the field by any amount between looks. The bow stays fixed. On each look put down the two strips, say the order aloud, and let your partner lift the paper again only if you said “hold”. Give the number of the first look at which you called “tack”.

![Six successive looks. The triangles are all the same fixed bow.](watch.svg)

To check the watch, the dealer used total turns $0,7,3,5,1,1$ from the starting field. The first two looks each offered one of the readings you wanted. Looks three and four both gave $(-3,0)$. On look five the readings were $(-3,+1)$ together. The crew tacks then. It can leave look six covered.

Now put the fourth light back at $6$ on the starting hoop. Try the two one-step turns again. Both present the entire odd set, the wave reads $-4$, and the short strip balances at zero. There is no missing place to bring to the bow. Even if the dealer privately designates the restored light, you cannot follow that particular light from the two unlabelled views. The earlier imbalance came from the gap in the field.

<!-- page break -->

## When may the first hoop go?

George Parker Bidder Sr., explaining his mental calculation, distinguished computing a result from registering it accurately enough to use it. He could take in $763$ as one quantity. Remembering a $7$, a $6$ and a $3$ separately would give him three things to keep straight. In multiplication he incorporated a partial product into the running total so that he could release it. Take his question to the hoops. Which intermediate result must you still carry accurately to give the crew its order?

**Announce a fresh order before either look.** On seven notches the dealer may start with any three lights and make any rigid turn. Call “tack” for a net turn of exactly one notch clockwise. Call “hold” for every other turn. Give your partner control of when the first hoop leaves.

**Let it stay through registration.** Try the earlier pattern one notch clockwise against the later one. A full match earns tack. A miss earns hold. Why is that one comparison enough? On seven notches every nonzero step visits all seven places before returning. If a three-light field had such a symmetry, following any one light around would force all seven places to be lit. Thus every genuine pair in this game has exactly one matching shift. You can register the result of the one-step test on a tack-or-hold slip, discard both hoops and deliver it. A hold requires no search for the shift that did occur.

**Let it go one look earlier.** Start over. This time the first hoop leaves before comparison, with no known starting template, copy or remembered reference. The surviving field is $Y=\{1,2,4\}$. Give your partner two possible earlier skies. From $\{0,1,3\}$ a one-notch clockwise turn produces $Y$ and requires tack. From $\{2,3,5\}$ a one-notch counterclockwise turn produces the same $Y$ and requires hold. Try each overlay. After early removal neither answer is justified by the surviving sky.

Exchange roles once more. A partner who received a justified hold now asks, “Did the field stand still?” Both the counterclockwise play and the play $Y$ to $Y$ sent hold. The slip settled the order announced before the looks. It cannot answer this later question.

Hand your partner the command and clear the table. Have them say why the hoops could go *then*. If they move the moment of removal back one look, put the two possible earlier skies in their hands.

## Sources

David Lewis, *We, the Navigators* (1972). Lewis credits Sabatier (1939, pp. 94–95) for the account of the voyage. [The voyage and the overhead star, printed pp. 240–242](https://openresearch-repository.anu.edu.au/server/api/core/bitstreams/35973a2c-80e5-49ef-9b0a-38ee01bbdf4f/content#page=259) · [Uncertainty about the technique, printed p. 244](https://openresearch-repository.anu.edu.au/server/api/core/bitstreams/35973a2c-80e5-49ef-9b0a-38ee01bbdf4f/content#page=263)

Ingrid Daubechies, *Wavelet Transforms and Orthogonal Wavelet Bases* (1993). [§1 on localization](https://sites.math.duke.edu/~ingrid/publications/Diff_persp.pdf#page=1) · [§2.3 on Haar’s basis](https://sites.math.duke.edu/~ingrid/publications/Diff_persp.pdf#page=7)

George Parker Bidder, *On Mental Calculation*, address to the Institution of Civil Engineers, 1856. [Running calculation, transcription p. 8](https://www.devonperspectives.co.uk/georgebidder/OnMentalCalculation.pdf#page=8) · [Registration and 763, transcription p. 9](https://www.devonperspectives.co.uk/georgebidder/OnMentalCalculation.pdf#page=9)

On the rim the pair of views supplies the record for the common repair criterion, and the announced order sets the success test. [*What Must Be Put Right*, “Two boxes in Dido’s ledger”](https://github.com/Protonk/landfall/blob/647a7bf8db6755f592c2002b3a74c678f2687671/papers/what-must-be-put-right/WHAT-MUST-BE-PUT-RIGHT.md#two-boxes-in-didos-ledger)

The Lean and Rocq `HoopOrders` clients check the finite registrations, the two orders on the alternating field, the eight strip pairs and the first call in the watch. For arbitrary rim size, the proof in “What an order requires” uses one match $s_0$ and the symmetries of $X$. [Lean client](https://github.com/Protonk/landfall/blob/47f07551753718e1f9044fb6761fa15866f01a42/clients/when-to-tack/HoopOrders.lean) · [Rocq client](https://github.com/Protonk/landfall/blob/47f07551753718e1f9044fb6761fa15866f01a42/clients/when-to-tack/HoopOrders.v)
