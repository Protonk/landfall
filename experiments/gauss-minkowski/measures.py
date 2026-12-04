"""Three weights on one Stern-Brocot cell, and which rule produces each.

Run from the repository root with Python 3.9+:

    python3 -B experiments/gauss-minkowski/measures.py

On the cell [a/b, c/d] of a depth-n word:

* its length is 1/(bd);
* giving the two children of every cell equal weight gives it 2^-n;
* the law with distribution function log2(1+x) gives it log2(1 + 1/N), N = d(a+b).

The third weight is kept as the exact rational 1 + 1/N. A comparison of its
logarithm with a rational is a comparison of integer powers. Decimal columns in
the printed tables use floating point and are displays only.
"""

from fractions import Fraction as Q
import math

from clocks import farey
from farey_dyadic import blocks, cell, minkowski, word_from_blocks, words


def length(c):
    return Q(1, c.b * c.d)


def equal_children(c):
    return Q(1, 2**c.n)


def gauss_index(c):
    """N with (1 + c/d)/(1 + a/b) = 1 + 1/N. It equals d(a+b) because bc - ad = 1."""
    return c.d * (c.a + c.b)


def gauss_ratio(c):
    """The ratio of the cell's two binade endpoints. Its base-two logarithm is the Gauss weight."""
    return Q((c.c + c.d) * c.b, c.d * (c.a + c.b))


def compare_power(ratio, exponent, other, other_exponent):
    """Sign of ratio^exponent - other^other_exponent for positive rationals and exponents >= 0."""
    left = Q(ratio) ** exponent
    right = Q(other) ** other_exponent
    return (left > right) - (left < right)


def compare_log2(ratio, value):
    """Sign of log2(ratio) - value for a positive rational ratio and a rational value."""
    value = Q(value)
    p, q = value.numerator, value.denominator
    powered = Q(ratio) ** q
    target = Q(2) ** p
    return (powered > target) - (powered < target)


def log2_floor(numerator, denominator=1):
    """floor(log2(numerator/denominator)) for positive integers, by shifts and comparisons."""
    if numerator <= 0 or denominator <= 0:
        raise ValueError("expected positive integers")
    exponent = numerator.bit_length() - denominator.bit_length()
    if exponent >= 0:
        below = (denominator << exponent) > numerator
    else:
        below = denominator > (numerator << -exponent)
    return exponent - 1 if below else exponent


def log2_cell(ratio, bits):
    """The integer m with m/2^bits <= log2(ratio) < (m+1)/2^bits, from one exact power."""
    powered = Q(ratio) ** (2**bits)
    return log2_floor(powered.numerator, powered.denominator)


def log2_ceiling_cell(ratio, bits):
    """The integer m with (m-1)/2^bits < log2(ratio) <= m/2^bits."""
    powered = Q(ratio) ** (2**bits)
    below = log2_floor(powered.numerator, powered.denominator)
    exact = powered.numerator == powered.denominator << below if below >= 0 else \
        powered.numerator << -below == powered.denominator
    return below if exact else below + 1


def shared_log_digits(word, limit=10):
    """How many leading binary digits of log2(1+x) are the same for every point x of the
    word's Stern-Brocot cell: the largest p <= limit with both ends in one closed cell
    of width 2^-p."""
    c = cell(word)
    low, high = Q(c.a + c.b, c.b), Q(c.c + c.d, c.d)
    shared = 0
    for bits in range(1, limit + 1):
        if log2_cell(low, bits) != log2_ceiling_cell(high, bits) - 1:
            break
        shared = bits
    return shared


def compare_share(child_ratio, parent_ratio, value):
    """Sign of log(child_ratio)/log(parent_ratio) - value for parent_ratio > 1."""
    value = Q(value)
    return compare_power(child_ratio, value.denominator, parent_ratio, value.numerator)


# Both distribution functions solve the same invariance equation for the accelerated map.

def minkowski_branch(t, k):
    """Both sides of Q(1/(k+t)) = 2^(1-k) - 2^-k Q(t)."""
    return minkowski(1 / (k + Q(t))), Q(2, 2**k) - minkowski(t) / 2**k


def minkowski_preimage_mass(t, branches):
    """Equal-children mass of the first `branches` preimage intervals of [0, t]."""
    return sum(minkowski(Q(1, k)) - minkowski(1 / (k + Q(t))) for k in range(1, branches + 1))


def gauss_preimage_ratio(t, branches):
    """Product of the binade ratios of the first `branches` preimage intervals of [0, t]."""
    ratio = Q(1)
    for k in range(1, branches + 1):
        ratio *= (1 + Q(1, k)) / (1 + 1 / (k + Q(t)))
    return ratio


# The reciprocal coordinate t = 1/x turns the Farey map into: subtract one above
# two, and on the binade subtract one and take the reciprocal.

def farey_reciprocal(t):
    t = Q(t)
    if t <= 1:
        raise ValueError("defined for t > 1")
    return t - 1 if t > 2 else 1 / (t - 1)


def haar_preimage_ratio(low, high):
    """Product of the endpoint ratios of the two preimages of [low, high], for 1 < low < high.
    Invariance of dt/t says this equals high/low."""
    low, high = Q(low), Q(high)
    return ((high + 1) / (low + 1)) * ((1 + 1 / low) / (1 + 1 / high))


def return_to_binade(y, binade="[1,2)"):
    """Follow the Farey map from x = 1/(1+y) until its reciprocal is next in the binade.
    Returns (steps taken, mantissa of the reciprocal at the return).

    The binade [1, 2) is Landfall's. The other half-open choice (1, 2] differs only when
    the orbit meets 1/2, and there it changes the count and the mantissa. An orbit that
    reaches 0 first never returns, and the result is (None, 0)."""
    y = Q(y)
    inside = {"[1,2)": lambda x: Q(1, 2) < x <= 1, "(1,2]": lambda x: Q(1, 2) <= x < 1}[binade]
    if not 0 <= y <= 1 or not inside(1 / (1 + y)):
        raise ValueError("expected a mantissa of the chosen binade")
    x = farey(1 / (1 + y))
    steps = 1
    while not inside(x):
        if x == 0:
            return None, Q(0)
        x = farey(x)
        steps += 1
    return steps, 1 / x - 1


# The length clock. On one branch of the Farey map,
#     |F(y) - F(x)| = |y - x| (1 + F(x)) (1 + F(y)),
# so lengths grow by the product of the binade coordinates of the image's ends. No
# derivative is taken. Along the orbit of a fraction the factors telescope to its
# denominator.

def branch_stretch(x, y):
    """Both sides of the identity above for two points on one closed branch."""
    x, y = Q(x), Q(y)
    if not (max(x, y) <= Q(1, 2) or min(x, y) >= Q(1, 2)):
        raise ValueError("the two points lie on different branches")
    return abs(farey(y) - farey(x)), abs(y - x) * (1 + farey(x)) * (1 + farey(y))


def orbit_factors(x):
    """The binade coordinates 1 + F^k(x), k >= 1, until the orbit of a rational reaches 0."""
    x = Q(x)
    factors = []
    while x != 0:
        x = farey(x)
        factors.append(1 + x)
    return factors


def length_stride(parent, bit):
    """Parent length over child length: one plus the kept denominator over the replaced one."""
    kept, replaced = (parent.b, parent.d) if bit == "0" else (parent.d, parent.b)
    return 1 + Q(kept, replaced)


# Block lengths under each weight.

def first_digit_cell(k):
    """The cell of all points with first digit at least k, minus the next one, is [1/(k+1), 1/k]."""
    return cell(word_from_blocks((k,), 1))


def digits_cell(digits):
    return cell(word_from_blocks(tuple(digits), 1))


def mean_ticks(n):
    """Mean number of completed digits after n letters, by equal weights and by length (exact),
    and by the Gauss weight (floating point display)."""
    by_count = Q(0)
    by_length = Q(0)
    by_gauss = 0.0
    for word in words(n):
        c = cell(word)
        ticks = blocks(word).ticks
        by_count += equal_children(c) * ticks
        by_length += length(c) * ticks
        by_gauss += math.log2(gauss_ratio(c)) * ticks
    return by_count, by_length, by_gauss


# The level-n floor: constant density on each depth-n cell, chosen to give it mass 2^-n.

def floor_density(word):
    c = cell(word)
    return equal_children(c) / length(c)


def floor_mass(n, word):
    """Mass the level-n floor gives to the cell of a word of length at least n."""
    if len(word) < n:
        raise ValueError("the word must reach depth n")
    return floor_density(word[:n]) * length(cell(word))


def floor_reading(n, x):
    """The distribution function of the level-n floor at a rational point of [0, 1]."""
    x = Q(x)
    current = cell("")
    for _ in range(n):
        current = current.child("0" if x < current.mediant else "1")
    return current.dyadic_left + current.dyadic_width * (x - current.left) / current.width


def partition_distance(n, m):
    """Largest difference between the level-n floor and equal children over unions of depth-m
    cells. This convention has no factor of two: it is half the sum of absolute differences."""
    total = Q(0)
    for word in words(m):
        total += abs(floor_mass(n, word) - Q(1, 2**m))
    return total / 2


def main():
    print("The control [0, 1/2] = [0, 1/3] u [1/3, 1/2]")
    parent, left = cell("0"), cell("00")
    print(f"  length share        {length(left) / length(parent)}")
    print(f"  equal-children share {equal_children(left) / equal_children(parent)}")
    print(f"  Gauss share log({gauss_ratio(left)})/log({gauss_ratio(parent)}) > 2/3:",
          compare_share(gauss_ratio(left), gauss_ratio(parent), Q(2, 3)) > 0,
          "(256 > 243); between 709/1000 and 710/1000:",
          compare_share(gauss_ratio(left), gauss_ratio(parent), Q(709, 1000)) > 0
          and compare_share(gauss_ratio(left), gauss_ratio(parent), Q(710, 1000)) < 0)
    print()
    print("Equal binade ratio, unequal count and length")
    for word in ("00", "1"):
        c = cell(word)
        print(f"  [{c.left}, {c.right}]: ratio {gauss_ratio(c)}, equal children {equal_children(c)},"
              f" length {length(c)}")
    print()
    print("First digit k   equal children   length      Gauss ratio   (display)")
    for k in range(1, 7):
        c = first_digit_cell(k)
        print(f"  {k}             {equal_children(c)!s:16} {length(c)!s:11} {gauss_ratio(c)!s:13}"
              f" {math.log2(gauss_ratio(c)):.6f}")
    print()
    print("Mean completed digits after n letters: equal weights, length, Gauss (display)")
    for n in (4, 8, 12, 16):
        by_count, by_length, by_gauss = mean_ticks(n)
        print(f"  n = {n:2}: {by_count}   {float(by_length):.4f}   {by_gauss:.4f}")
    print()
    print("Largest gap between plain length and equal children on unions of depth-m cells")
    for m in (1, 2, 4, 8, 12, 16):
        print(f"  m = {m:2}: {float(partition_distance(0, m)):.6f}")
    print("Level-4 floor against equal children")
    for m in (4, 5, 8, 12, 16):
        print(f"  m = {m:2}: {float(partition_distance(4, m)):.6f}")


if __name__ == "__main__":
    main()
