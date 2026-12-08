# Play the descent backward · Answer key

## The rectangles and a play

Each leftover strip has ratio $1/2$. On A the two large squares give $1/(2+1/2)=2/5$. On B undo the cuts in reverse order. The $2\times2$ square gives $1/(1+1/2)=2/3$ for its rectangle, and the $3\times3$ square gives $1/(1+2/3)=3/5$ for the whole board.

Both searches first insert $1/2$. On its left, $0/1$ and $1/2$ make $1/3$, then $1/3$ and $1/2$ make $2/5$. On its right, $1/2$ and $1/1$ make $2/3$, then $1/2$ and $2/3$ make $3/5$. The single predecessor of $3/5$ in the search tree is $2/3$. The older $1/2$ still bounds the cell at birth, so Left can open this way on B.

$$
\frac{3}{5}\xrightarrow{\mathrm{Left}}\frac{1}{2}
\xrightarrow{\mathrm{Right}}1
\xrightarrow{\mathrm{Left}}0.
$$

Right has no move. Hearing “Left won” still leaves both strips possible, with either starter. Every interior move drops a birth level, and a move from $1$ ends at $0$, so play must finish. Right can only move to a positive fraction, where Left always has a reply.

## What are the moves worth?

The $1/2$ board offers $0$ to Left and $1$ to Right, so it is worth $1/2$. The $1/3$ board offers values $0$ and $1/2$, giving $1/4$. On the other side, $2/3$ offers $1/2$ and $1$, giving $3/4$. Now read the two strip boards.

| Board | Birth endpoints | Values at those endpoints | Simplest value strictly inside |
| --- | --- | --- | --- |
| $2/5$ | $1/3, 1/2$ | $1/4, 1/2$ | $3/8$ |
| $3/5$ | $1/2, 2/3$ | $1/2, 3/4$ | $5/8$ |

Uncover the spellings. A reads $0.011000\ldots_2=3/8$. B reads $0.100111\ldots_2$. Its ones from the fourth place onward sum to $1/8$, giving $1/2+1/8=5/8$, also written $0.101000\ldots_2$. [The covered display in §5.3](../../paper/THERE-AND-BACK-AGAIN.md#53-decode-the-counts-into-binary-states)

## Against the reversed half

Each pair below records the strip first and the reversed copy second. Left opened both trials. Read down each column.

| Who moved | A against the copy | B against the copy |
| --- | --- | --- |
| Start | $(2/5,1/2)$ | $(3/5,1/2)$ |
| Left | $(1/3,1/2)$ | $(1/2,1/2)$ |
| Right | $(1/2,1/2)$ | $(1/2,0)$ |
| Left | $(0,1/2)$ | $(0,0)$ |
| Right | $(0,0)$ | Stuck. Left wins. |
| Left | Stuck. Right wins. | — |

Once the boards match, whoever moves second can copy every move on the other board until the first player runs out. On A, Right can also open by making the halves match. If Left tries opening on the copy instead, it goes to $1$. Right moves the strip to $1/2$, Left must take it to $0$, and Right takes the copy to $0$. On B, if Right opens on the strip, Left answers $2/3\to1/2$ and the halves match. If Right opens on the copy, it goes to $0$ and Left has the solo win on B.

Reversing the roles gives the negative of a game. A turn on either board gives the sum. These plays compare each value with half. A is short by $1/8$ and Right wins. B has $1/8$ to spare and Left wins. From Left's seat, trade A for half and keep B. [John Horton Conway, *On Numbers and Games*, 2nd ed., ch. 7, pp. 73–76, especially Theorem 51](https://sites.math.rutgers.edu/~zeilberg/EM13/onag2.pdf#page=5)

## The carry tape

| Tick $n$ | Ones through $n$ | Lower mark | Upper mark |
| ---: | ---: | ---: | ---: |
| $1$ | $0$ | $0/1$ | $1/1$ |
| $2$ | $1$ | $1/2$ | $2/2$ |
| $4$ | $2$ | $2/4$ | $3/4$ |
| $8$ | $4$ | $4/8$ | $5/8$ |
| $16$ | $9$ | $9/16$ | $10/16$ |
| $32$ | $18$ | $18/32$ | $19/32$ |

Starting at $1$ gives $x_n2^{C_n}=(3/2)^n$ with $1\le x_n<2$. Taking logarithms gives $C_n\le n\theta<C_n+1$ for $\theta=\log_2(3/2)$. Equality at the lower end for any $n>0$ would give $3^n=2^{n+C_n}$, impossible by parity. Thus both marks are strict bounds. [Counting from the root, §2.1](../../paper/THERE-AND-BACK-AGAIN.md#21-give-eve-the-arithmetic) · [Irrational stride, §2.2](../../paper/THERE-AND-BACK-AGAIN.md#22-rational-multipliers-and-irrational-strides)

Call the marks at $n=2^k$ $l_k$ and $u_k$. They are dyadics a distance $2^{-k}$ apart. For any dyadic $d<\theta$, take $2^{-k}<\theta-d$. Then even $l_k$ exceeds $d$. For any dyadic $e>\theta$, taking $2^{-k}<e-\theta$ puts even $u_k$ below $e$. The options therefore impose the same strict comparisons as **all** dyadics on either side of $\theta$. Conway's simplicity rule selects the same number as that usual dyadic name,

$$
\{\,l_k\ (k\ge0)\mid u_k\ (k\ge0)\,\}
=\text{the embedded real }\log_2(3/2).
$$

Adding a positive infinitesimal to this real also passes every bound. [Conway on reals as cuts in the dyadics, ch. 0, p. 12](https://sites.math.rutgers.edu/~zeilberg/EM13/onag1.pdf#page=13)

The first five informative ticks give $10011$, so $19/32<Q(\theta)<20/32$. Counting through tick 32 gives $18/32<\theta<19/32$, with first five places $10010$. The mark $19/32$ separates the two answers. Eve's multiplication determines every carry. A finite tape from this irrational stride still admits an interval of rates, and the informative choices specify only a finite cell for their question-mark values. [How the cell splits, §6.2](../../paper/THERE-AND-BACK-AGAIN.md#62-the-next-informative-question) · [Which word gives binary places, §6.3](../../paper/THERE-AND-BACK-AGAIN.md#63-three-clocks-on-one-computation)
