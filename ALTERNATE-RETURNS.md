# What can Eve call with one bit?

At a witnessed halving Eve calls the return about to open, or lets it pass, according to one bit. She flips the bit at every heard halving and hands it on if another caller takes over. Starting from either value, her calls open densely in $[1,3/2)$. If every called return settles, those **settled** openings satisfy the hypothesis of the Lean theorem and Alice’s fixed rooted monotone reading is the logarithm. A wrong reading must fail a called return. This uses the right to call at each opening and the proposed private peg controller for judging what happened inside. [Settled openings in Lean](formal/Arithmetic/DenseReturns.lean#L33) · [The controller at a silent arrival](PASSAGE-AT-A-SILENT-MOVE.md#what-reaches-dido-at-the-silent-mark)

## A deadline in heard halvings

Write $\theta=\log_2(3/2)$. From a post-halving position $x\in[1,3/2)$ the next post-halving position is

$$
T(x)=
\begin{cases}
9x/8,&1\le x<4/3 \quad(\mathrm H),\\
3x/4,&4/3\le x<3/2 \quad(\mathrm G).
\end{cases}
$$

Below $4/3$ the first product stays below two and the second reaches it. At $4/3$ the first product is exactly two, so this is a G and $T(4/3)=1$. The left limit is $3/2$, the excluded endpoint. [One- and two-move returns](experiments/retained-reading/SilentMoves.lean#L19)

In phase $s=\log_2 x\in[0,\theta)$ the two branches add $2\theta-1$ and $\theta-1$. They differ by one trip around this opening circle, of circumference $\theta$. Calling every other return therefore rotates the normalized opening circle by $\beta=2(2\theta-1)/\theta=4-2/\theta\approx0.5809774173$. A rational $\beta$ would make $\theta$ rational, while $\theta=p/q$ with $q>0$ would give $3^q=2^{p+q}$. The rotation is irrational and its forward orbit is dense from every opening. Skipping the first return simply starts the calls at $T(x)$. Eve flips the toggle at the report itself. Lean verifies the density directly using the count $k$ at a halving. At its arrival tick $n$, the normalized opening phase is $n-k/\theta$. Taking every other $k$ rotates this phase by $-2/\theta$ modulo one, the same rotation as $\beta$. The first called halving may have any positive report number. These indices are available to the verifier. The caller keeps only the toggle. [Openings at spaced halvings](formal/Arithmetic/HalvingVisits.lean#L44) · [Recognition when every call settles](formal/Arithmetic/DenseReturns.lean#L63)

Fix a target $(a,b)$ in opening coordinates, of binary-log width $w=\log_2(b/a)>0$. Take a continued-fraction convergent $p/q$ of $\beta$ with $q>2\theta/w$. On the unit circle the $q$ points $jp/q$, $0\le j<q$, are a regular grid. Replacing them by $j\beta$ shifts them by signed amounts $j(\beta-p/q)$ of total range $(q-1)|\beta-p/q|<1/q$. Their circular order survives and each gap grows by at most that range. On the opening circle the largest gap is at most

$$
\theta\left(\frac1q+(q-1)\left|\beta-\frac pq\right|\right)
<\frac{2\theta}{q}<w.
$$

Hence every translate hits the *open* target. Count the initial witnessed halving as zero. The first call opens at report 0 or 1, the other $q-1$ calls are two reports apart, and each closes one report later. The target gets a called opening within **$2q-1$ further heard halvings** and its closing report within **$2q$**. The deadline is available to a verifier. Eve only flips her bit. This grid estimate is a paper derivation. Slater studies the return and spacing problems for rotations, and van Ravenstein gives the three-gap theorem. [Slater, pp. 1115–1123](https://doi.org/10.1017/S0305004100042195) · [Van Ravenstein, Theorem 2.2](https://doi.org/10.1017/S1446788700031062)

At $w=0.01$ the sufficient denominator threshold $2\theta/w$ is about 117. Sorting the openings gives a sharper deadline. Starting at $9/8$ and calling first, openings 73 and 30 (numbered from zero) bound an ordinary gap of width $0.01051239\ldots$ among the first **104** calls. With **105** calls the largest circular gap is $0.00602507\ldots$. Translation gives that same maximum from every start and either bit. Thus 105 calls suffice, with at most **209** further halvings to open and **210** to close. The certificate sorts rational marks, includes the wrap ratio $(3/2)x_{\min}/x_{\max}$, and compares the hundredth power of the maximum ratio with two. [Exact certificate](experiments/retained-reading/alternate_returns.py)

## What finitely many successful returns certify

Keep one nondecreasing $f:[1,2)\to[0,1]$ with $f(1)=0$ and the original piece $\rho=f(3/2)-f(1)$. Suppose each return used has a true “all reached” bit, each credited hit guarantees a lifted stride of at least $\rho-\varepsilon$, and the lifted total lies within $\varepsilon$ of $d\rho$, with $d=1$ for G and $d=2$ for H. Let $S$ be the finite set of starting phases of all moves covered by these successful returns. Assume every phase on the **whole unit circle** is within $\delta$ turns of a member of $S$ in circular distance. Both tolerances are nonnegative.

Let $G_N(\theta)$ be the largest circular gap among the phases $n\theta\bmod 1$ for $0\le n<N$, with $G_1=1$. The paper bound for every integer $N\ge1$ includes the assigned values at jumps of $f$.

$$
\sup_{1\le x<2}|f(x)-\log_2 x|
\ \le\ G_N(\theta)+(N-1)(4\delta+3\varepsilon).
$$

**From returns to strides.** Write $L=\rho-\varepsilon$ and $U=\rho+2\varepsilon$. In an H return each stride is at most $2\rho+\varepsilon-L=U$. In a G return the upper bound is $\rho+\varepsilon$. Thus every covered stride lies in $[L,U]$.

**From strides to the piece.** Lift the reading by $F(t)=\lfloor t\rfloor+f(2^{\{t\}})$. Its range on each turn makes it nondecreasing across the seam, $F(j)=j$ at each integer $j$, and $F(t+1)=F(t)+1$. At each lift $s$ of a tested start, $L\le F(s+\theta)-F(s)\le U$. Put $h=2\delta$. Applying the net condition at $t-\delta$ and $t+\delta$ gives tested lifts in $[t-h,t]$ and $[t,t+h]$. Order against the first and then the second gives, for every real $t$,

$$
F(t+\theta-h)\le F(t)+U,\qquad F(t+\theta+h)\ge F(t)+L.
$$

These inequalities compare the assigned values at their points, even if $F$ jumps there. Iterate each inequality $k$ times from zero. Since $F(v)-v$ is bounded, division by $k$ and passage to the limit give $\theta-h\le U$ and $L\le\theta+h$. In particular the piece itself satisfies

$$
\theta-h-2\varepsilon\le\rho\le\theta+h+\varepsilon.
$$

**From the piece to any reading.** Put $A=(N-1)h$. Every closed interval of length $G_N$ contains some $j+n\theta$ with $j$ integral and $0\le n<N$. Pick one in $[t+A,t+A+G_N]$. Then $j+n(\theta-h)\ge t$, and iteration from $j$ gives

$$
F(t)\le j+nU\le t+A+G_N+(N-1)(h+3\varepsilon).
$$

For the other direction pick $j+n\theta$ in $[t-A-G_N,t-A]$. Then $j+n(\theta+h)\le t$ and $F(t)\ge j+nL\ge t-A-G_N-(N-1)(h+3\varepsilon)$. Substituting $h=2\delta$ gives the bound. All iterations use inequalities already implied by the finite observations. [Exact ordered-hop argument](DENSE-CHECKS.md#why-dense-starts-force-the-reading)

For a target error $\tau>0$, choose a convergent denominator $q>4/\tau$ of **$\theta$**. The unit-circle grid estimate gives $G_q(\theta)<2/q$. Taking $(q-1)(4\delta+3\varepsilon)\le\tau/2$ certifies error below $\tau$. At $\delta=\varepsilon=10^{-6}$, the verifier uses $N=665$ proof landmarks, finds $0.00153775<G_{665}<0.00153776$, and bounds the reading error by **less than $0.006187$ turns**. $N$ can be chosen after the data arrive. The estimate above uses a fixed rotation and tests of one reading. Galatolo and Sorrentino study the change in invariant measures under perturbations of the rotation map. [Related stability theorem, §2.2](https://arxiv.org/abs/2006.15937)

**From openings to the required net.** Suppose the called openings hit every ordinary interval of phase width $w<1-\theta$ in $[0,\theta)$ and all those returns pass the tolerance tests. These openings cover the lower arc with internal gaps and end margins at most $w$. The openings in $[0,1-\theta)$ start H returns. Their silent second moves start at those phases plus $\theta$, giving the same bounds on $[\theta,1)$. Each gap across a join, including the wrap to zero, is at most $2w$. The starts of the covered moves therefore have circular covering radius at most $w$. The 105-call example supplies $\delta\le0.01$ upon success. The finer numerical error example requires coverage at $10^{-6}$.

## Reproduce

The web agent supplied the toggle and finite-error proofs in response to the review of main. The first command checks the numerical examples with rational arithmetic. For $G_{665}$ it sorts $x_0,\ldots,x_{664}$ with wrap factor two. To certify the decimal bounds it sums twelve terms of $\ln r=2(z+z^3/3+\cdots)$ with $z=(r-1)/(r+1)$, bounds the tail by a geometric series, and divides by an enclosure of $\ln 2$. The second command replays the proposed private closure on three readings and publishes their bits at H. [Reviewed revision 194bb88](https://github.com/Protonk/landfall/commit/194bb88b082588bf3e2831c289f18506432962ad)

~~~sh
python3 -B experiments/retained-reading/alternate_returns.py
python3 -B experiments/retained-reading/passage_at_a_silent_move.py
~~~
