# There and Back Again: Arithmetic Memory and Logarithmic Rigidity in a Game on the Circle

## Abstract

Start at 1, repeatedly multiply by $3/2$, and halve whenever the product reaches or exceeds 2. Consider the two successive moves $9/8\to27/16\to81/64$. A strictly increasing scale can measure their combined advance correctly while measuring both individual advances incorrectly. Indeed, a nonlogarithmic scale can survive every comparison between successive halving endpoints.

We construct a game in which the logarithm is recognized without the referee evaluating a logarithm. For a multiplier with irrational logarithmic stride, we prove that the logarithm is the unique rooted nondecreasing scale assigning its first advance to every checked move if and only if the starting positions of those moves are dense. On the $3/2$ walk, one bit of scheduling memory suffices to select returns that force this conclusion, provided the referee can certify that each constituent move paid its due.

Following the arithmetic into continued fractions and Minkowski’s question-mark function, we distinguish the value of a computation from the information needed to continue it, establishing exact memory bounds for finite continuation problems. We return to the circle to compare errors in the affine scale supplied by binary floating-point representation.

The principal mathematical results are formalized in Lean. Together they investigate how arithmetic can pursue arbitrarily fine distinctions while retaining the evidence needed to compare them.
