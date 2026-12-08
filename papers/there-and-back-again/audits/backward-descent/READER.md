# Play the descent backward

## Put one fraction on each board

Take a rectangle apiece. Each letter occupies one unit square. Each block of matching capitals is one cut-out square. The lowercase letters mark the strip you uncovered.

```text
A · 5 by 2         B · 5 by 3
X X Y Y u          X X X Y Y
X X Y Y v          X X X Y Y
                   X X X u v
```

What short-to-long ratio do $u$ and $v$ make together? Work outward from that strip. If $a$ big squares came off and the remainder has ratio $t$, the previous rectangle had ratio $1/(a+t)$. Write the recovered fraction on each board. Cover the two binary spellings in §5.3 until you have a game value for each fraction.

**Which two earlier fractions made yours?** Write $0/1$ and $1/1$ at opposite ends of a line. Between $a/b$ and $c/d$ insert $(a+c)/(b+d)$, their *mediant*. Keep the side containing your fraction and split again until you insert the fraction itself. Circle the two ends of that last cell. These are its **birth endpoints**. Leave the earlier cuts on the line for your partner to use.

## Play once

Put a counter on the fraction. Left may move it to its lower birth endpoint. Right may move it to its upper birth endpoint. At $0$ neither player has a move. At $1$ only Left can move, to $0$. Alternate turns. Whoever has no legal move loses.

Start Left on board B. The search for $3/5$ passed through $2/3$. Can Left go straight to $1/2$? Point to the cell that decides it. Play to the end and record the moves. If someone heard only who won, could she tell which strip you played? On either board, could Right ever leave Left without a move?

## Find a value

Leave room under each fraction for its value. The board at $0$ is worth $0$. The board at $1$ gives Left one move to $0$ and is worth $1$. For each new fraction, write down the values of **both** destinations. John Horton Conway's simplicity rule asks which number appeared first strictly between those option values. On the unit interval you can try the marks of a ruler in order. Start with the ends, then mark the half, then the new quarters, then the new eighths. [Conway, *On Numbers and Games*, 2nd ed., ch. 8, pp. 81–82](https://sites.math.rutgers.edu/~zeilberg/EM13/onag2.pdf#page=8)

Work board A together. Cover the last column and uncover it one row at a time.

| Fraction | Left goes to | Right goes to | Values of those moves | First mark inside |
| --- | --- | --- | --- | --- |
| $1/2$ | $0$ | $1$ | $0, 1$ | $1/2$ |
| $1/3$ | $0$ | $1/2$ | $0, 1/2$ | $1/4$ |
| $2/5$ | $1/3$ | $1/2$ | $1/4, 1/2$ | $3/8$ |

On board B, which destination still needs a value? Make a row for it, then a row for $3/5$. Once both answers are on the table, uncover §5.3. Which spelling agrees with which value?

## Play against half

Beside a strip board put a fresh copy of the $1/2$ board. Exchange Left's and Right's moves **on the copy**, all the way to the end. Each turn, choose one board and make one legal move there. You lose when you cannot move on either board.

Start Left. Try A against the copy, then reset and try B against the copy. When the two counters show the same fraction, how can the player who just made them match answer the next move? From Left's seat, which strip would you trade for half?

## After §6.3 · Listen at powers of two

Start Eve at $1$. Multiply by $3/2$ each tick. Record a $1$ and halve the product whenever it reaches or exceeds $2$, and record a $0$ otherwise. Make the first eight marks yourself. Here is the tape through tick 32, in groups of eight.

```text
01010110 10110101 01101011 01010110
```

Stop at $n=1,2,4,8,16,32$. Each time, count the ones from the start and call the count $C_n$. Write the pair $C_n/n,\ (C_n+1)/n$. Suppose you continue through **all** powers of two. What number has all the lower marks as Left options and all the upper marks as Right options?

Now read just the marks at ticks $2,3,5,7,12$, when the mediant cell splits. Compare that five-bit word with the five places you can read from your pair at tick 32. On which side of $19/32$ does each reading put its number? Write a name above each.
