$$1,-2,3,-4,\ldots$$

# Which Way Is Out?

**Abstract.** Eve’s counter takes her farther from zero at each tick while her reports alternate in sign. Joining the ends of the number line gives her tape a limit at the seam. With the ends apart, a tape that eventually leaves every bounded interval reaches a signed end exactly when its sign settles. In another trial Eve changes the sign from plus to minus if a given program halts. The magnitude on tick $n$ is still $n$. A procedure that always named the end from the program number would decide the halting problem.

> “But of that day and hour knoweth no man,\
> no, not the angels of heaven, but my Father only.”\
> — Matthew 24:36 (King James Version)

Give Eve a counter showing one and a sign showing plus. On each tick she reports the signed number, advances the counter by one and reverses the sign. Write her first four reports on a slip. Keep it for both trials.

Take a strip with zero in the middle. Give every real number its own place, the negatives to the left and the positives to the right. Space the labels closer together as you approach either tip. There is room for another number beyond any number you mark. Leave the tips themselves for the ends.

![The strip and the hoop carry the same four marks.](boards.svg)

**Leave the ends apart.** Touch a place where you think the reports might settle. A partner may fence off as small a neighborhood of that place as they please. At a number, they can draw a little open interval around it. At a tip, they can put a peg as far out as they like and keep just the part beyond it. Can you name a tick from which *every* report lands in the part they kept? You get to see the fence before you choose your tick. Write down your answer while the strip is flat.

**Bring the ends together.** Bend the strip into a hoop and fasten just the tips. Every finite label still has its own place. Pinch out a little arc around the seam. A finger follows that arc out past the positive labels, across the join and back among the negatives. Run Eve again from one, with the same sign and the same rule.

**Where do her reports settle?** If you think a board has no such place, say so. Give both answers to your partner before turning the page.

*Ends apart* \_\_\_\_\_\_\_\_\_\_\_\_\_\_\_  *Ends joined* \_\_\_\_\_\_\_\_\_\_\_\_\_\_\_

<!-- page break -->

## Wire the third lamp

Dido sets pegs at $-3$ and $3$. She gives you two leads. The left lamp lights when a report lies strictly left of both pegs. The right lamp lights when it lies strictly right of both. Try the report $3$ against its peg before you enter tick four.

| Tick | 1 | 2 | 3 | 4 | 5 | 6 |
|:-----|:-:|:-:|:-:|:-:|:-:|:-:|
| Report | $1$ | $-2$ | $3$ | $-4$ | $5$ | $-6$ |
| Left lamp | off | off | off | on | off | on |
| Right lamp | off | off | off | off | on | off |
| Your lamp | \_\_\_ | \_\_\_ | \_\_\_ | \_\_\_ | \_\_\_ | \_\_\_ |

At tick four the left lamp lights. At tick five the right one does. Wire a third lamp that first lights at four and never goes out on Eve’s run. Both leads are available afresh at each tick. You have no clock or latch at the lamp. What should it do when both leads are dark? What can make it light?

![Put a rule in the empty box and fill in the last row of the table.](lamps.svg)

Now let Dido move the pegs. Try $-5,5$, then put both pegs at zero. For each setting, call the first tick from which your lamp stays lit. Dido writes a nonnegative integer $R$ on the back of the slip and places the pegs at $-R,R$. Write your answer in terms of her $R$.

| Peg setting | $R=5$ | $R=0$ | Dido’s $R$ |
|:------------|:-----:|:-----:|:----------:|
| First tick | \_\_\_\_\_ | \_\_\_\_\_ | \_\_\_\_\_ |

Cover the six ticks you filled in. Your partner may ask about a tick a million places later. Give them a reason from Eve’s rule that your answer still holds there.

<!-- page break -->

## What stays lit?

Join the two leads with **OR**. Either lead can power the third lamp on this tick. Its six entries are *off, off, off, on, on, on*. The fourth and fifth entries agree even though the current comes down a different lead.

With pegs at $-R,R$, the third lamp lights exactly when the report $x$ satisfies $x<-R$ or $R<x$. Eve’s counter gives the distance of her report from zero. On tick $n$ that distance is $n$. Thus the third lamp lights exactly when $n>R$. Its first lit tick is **$R+1$**, and every later counter reading is larger still. At $R=0$ this works from tick one. Dido could watch six ticks or six million. The reason she can say *never goes out* is that she has the counter rule.

Read these two instructions aloud with the pegs at $-3,3$.

1. Name a tick from which, at every tick, one or the other lamp is lit.
2. Pick one particular lamp. Name a tick from which that lamp is lit at every tick.

Tick four answers the first instruction. Try answering the second. After any proposed cutoff $N\ge1$, tick $2N$ reports $-2N$ and tick $2N+1$ reports $2N+1$. The negative report leaves the right lamp dark. The positive report leaves the left lamp dark. Whichever lead you picked, your partner can hand you a later tick that defeats it.

> “In every army large enough, there is always somebody who doesn’t get the message, gets it wrong, or forgets it.”\
> — A military maxim, via [Velvel Kahan](https://people.eecs.berkeley.edu/~wkahan/Infinity.pdf#page=5)

On the hoop the two outer pieces meet at the seam. A finite report lies in that seam neighborhood exactly when the third lamp lights. Move both pegs far enough and the pieces fit inside any arc your partner keeps around the seam. The tick $R+1$ answers every such challenge. Call the seam $\infty$. Eve prints a finite number on every tick, and on this board her reports **converge to infinity**.

On the strip each tip has its own lamp. Both tips have just failed. Could some finite label $a$ pass? Put $a$ and the whole interval $(a-1,a+1)$ between the pegs by choosing an integer $R>|a|+1$. From tick $R+1$ every report misses that interval. This rules out every finite label on either board. On the strip we have tried every kind of point. **No limit** means that none passes its test. There is nowhere else to point.

The strip you used, with its tips $-\infty$ and $+\infty$, is the **extended real line**. The hoop you made by joining them is the **one-point compactification** of the real line.

<!-- page break -->

## Change Eve’s tape

### Give her a way home

Feed the same lamps the reports

$$1,0,2,0,3,0,\ldots$$

Eve reads the next counter value, then reports zero before advancing the counter. Give your partner one peg setting that defeats a claim of escape on the hoop. Keep those pegs fixed. Your partner gets to choose how late Dido starts listening.

Try $-1,1$. At every even tick the report is zero and the third lamp goes dark. Whatever starting tick $N\ge1$ your partner chooses, tick $2N$ brings Eve home. Yet she passes every right peg, however late you set it. For pegs at $-R,R$, choose an integer $k$ larger than both $R$ and $N$. Tick $2k-1$ reports $k$. You can produce a report arbitrarily far away after any cutoff. Your partner can still produce a return after that cutoff. Escape asks for all the later reports.

### Turn the opening slip over

On its back write the reciprocal of each original entry. Continue taking reciprocals as Eve runs her original counter.

$$1,-\tfrac12,\tfrac13,-\tfrac14,\ldots$$

Draw a little interval around zero. How could you use your old answer $R+1$ to name a tick from which every reciprocal fits? Try the open interval $(-1/4,1/4)$. At tick four the report touches its edge. Tick five works.

Let your partner choose any tolerance $\varepsilon>0$. Put the old pegs at $-R,R$ with an integer $R\ge 1/\varepsilon$. From tick $R+1$ the old report has magnitude $n>R\ge 1/\varepsilon$. Its reciprocal therefore has magnitude $1/n<\varepsilon$. You have turned the very same cutoff into a closeness witness. Both boards give zero the same little intervals, so both give the limit zero. Your pencil still crosses zero at every step.

<!-- page break -->

## When does a direction settle?

Give Dido any tape of real reports. This time she has a promise. For every bounded interval there is a tick after which all reports lie outside it. She can use the third lamp to express the whole promise. Every bounded interval fits between some pair of integer pegs $-R,R$, and the pegs themselves count as inside.

**For a tape with that promise, the reports converge to a signed end on the strip exactly when their sign is eventually constant.** The eventual sign tells you which end.

Start at the right tip. If the reports converge there, Dido can put her right peg at zero. From some tick on, every report is positive. A left peg at zero gives eventual negativity for the left tip.

Now suppose the sign stays positive from tick $S$. Let your partner set any $R$. By the promise there is a tick $E$ from which the third lamp stays lit at these pegs. Start at the later of $S$ and $E$. A positive report cannot light the left lamp. On every tick from there the right one must light. This works for every $R$, so the reports converge to $+\infty$. If the sign stays negative, the right lead is dark and the same argument gives $-\infty$. Taking $R=0$ in the promise already puts every sufficiently late report strictly on one side or the other.

| Eve reports on tick $n$ | Strip | Hoop |
|:------------------------|:------|:-----|
| $n$ | $+\infty$ | $\infty$ |
| $-n$ | $-\infty$ | $\infty$ |
| $n$ on odd ticks, $-n$ on even ticks | no limit | $\infty$ |

Does joining the tips “cost a bit”? Cover the strip column. If Eve promised one of the first two rows, a partner who sees only the hoop verdict needs one more yes-or-no answer to recover which direction settled. In the third row there was never a settled direction to send. The hoop verdict is exact in all three rows. Each tape eventually leaves every pair of pegs behind.

The Lean and Rocq clients check the $R+1$ witness for every peg setting, the late reports on opposite sides, the exclusion of a finite limit under escape, and the signed-end test above for every real tape with the promise. The six columns you filled in are a finite trace. You can replay them with different pegs and inspect each lamp yourself.

<!-- page break -->

### Give Eve a program number

Write a program number $e$ on Eve’s slip. Give Dido the same number and the reporting rule. Eve runs program $e$ on input $e$, one step per tick. On tick $n\ge1$ she reports $+n$ if the program is still running and $-n$ if it has halted by then. Every tick gets a report, even if the program runs forever. Once a minus appears, she keeps the minus.

**When does the joined lamp stay lit?** Set the pegs at $-R,R$ and cover the sign with your thumb. The magnitude on tick $n$ is $n$, so the lamp lights exactly when $n>R$. The first tick is still $R+1$.

**Does each tape reach a signed end on the strip?** Yes. Each tape escapes, and its sign changes at most once. By the peg criterion you just proved, the tape reaches the left end if the program halts and the right end if it runs forever. On the opening tape the sign keeps alternating, so neither signed end exists.

**Can Dido always name the end and finish?** No. A minus report certifies the left end. A run of pluses, however long, tells her only that the program was still running on the last tick she saw. If Dido had a procedure that took any program number $e$, always finished and named the correct end, she could decide whether $e$ halts on its own input, contrary to the diagonal halting theorem.

The peg criterion `signed_end_iff` is checked in [Lean](https://github.com/Protonk/landfall/blob/647a7bf8db6755f592c2002b3a74c678f2687671/clients/which-way-is-out/PegLamps.lean#L35) and [Rocq](https://github.com/Protonk/landfall/blob/647a7bf8db6755f592c2002b3a74c678f2687671/clients/which-way-is-out/PegLamps.v#L28). The reduction is a paper argument using [“Recursive Functions,” §3.3, Corollary 3.1](https://plato.stanford.edu/entries/recursive-functions/).

<!-- page break -->

## Exchange the slips

Take Eve’s rule off the table. Give two readers identical copies of the first four entries. Each may add entries to their own copy. Every old entry must stay. The first reader must make the reports converge to a signed end. The second must give the hoop a tape with no limit anywhere. Write your continuations out of each other’s sight.

Exchange them. For the first continuation, move a peg and demand a tick. For the second, try to defend the seam by naming a cutoff, then try to defend a finite label by drawing a little interval around it. Make the other reader produce a report that settles each challenge. A continuation needs a rule your partner can run past whatever tick you name.

Here is one pair you can check on *any* finite slip. If there are $m$ entries, the first reader can append $1,2,3,\ldots$. For every $R$, the report at tick $m+R+1$ is $R+1$, and all later reports exceed the right peg too.

The second reader can append $1,0,2,0,3,0,\ldots$. With pegs at $-1,1$, the zero at tick $m+2k$ defeats the seam however large you make $k$. Name any finite label $a$ and set a right peg beyond $a+1$. Pick $k$ larger than both the peg and your partner’s cutoff. Tick $m+2k-1$ reports $k$ and misses $(a-1,a+1)$. The seam and every finite label fail. Both readers kept every entry you handed them. Nothing on the slip was erroneous. The continuations answered a question the slip left open.

Pick up the first slip again.

$$1,-2,3,-4$$

Give Eve back her original counter rule. Close the book and point to those four marks on your partner’s strip. “No limit here.” Let them name an end and a cutoff, or put a finger at a number. Show them a later report on the other side, or a little interval the tape eventually misses. Now bring the tips together. “Infinity there.” Hold the third lead and hand your partner the pegs. They call $R$. You call the tick.
