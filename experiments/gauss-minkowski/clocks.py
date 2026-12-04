"""Elementary and accelerated clocks on the paired subdivisions.

Run from the repository root with Python 3.9+:

    python3 -B experiments/gauss-minkowski/clocks.py

The elementary maps are the Farey map on the Stern-Brocot side and the tent map
on the dyadic side. The accelerated maps apply the elementary map once for each
letter of the first block. Points are exact rationals. The functions that speak
for a finite prefix take the word, never one of its endpoints.

Two endpoint conventions for the accelerated map are kept under separate names:

* `floor`: digit floor(1/x), so x in (1/(k+1), 1/k]. This is the fractional-part map.
* `source`: x in [1/(k+1), 1/k), with the points 0 and 1 sent to 0. This is the
  convention of Bettin, Drappeau and Spiegelhofer, eqs. (2.11)-(2.14).
"""

from fractions import Fraction as Q

from farey_dyadic import blocks, cell, cf_floor, word_from_blocks, zero_padded_digits

HALF = Q(1, 2)


def farey(x):
    """x/(1-x) below one half and (1-x)/x from one half on. The two formulas agree at 1/2."""
    x = Q(x)
    if not 0 <= x <= 1:
        raise ValueError("expected a point of [0, 1]")
    return x / (1 - x) if x < HALF else (1 - x) / x


def tent(u):
    u = Q(u)
    if not 0 <= u <= 1:
        raise ValueError("expected a point of [0, 1]")
    return 2 * u if u < HALF else 2 - 2 * u


def branch(x, at_half):
    """Which branch a point is on. At exactly one half the value of the map is the same on
    both branches and only the recorded letter depends on the convention."""
    if x == HALF:
        if at_half not in "LR":
            raise ValueError("choose L or R at one half")
        return at_half
    return "L" if x < HALF else "R"


def orbit_itinerary(x, steps, at_half="R", step=None):
    """Branch letters of the first `steps` images under the Farey map, or under `step`,
    starting with the point itself."""
    step = farey if step is None else step
    letters = []
    for _ in range(steps):
        letters.append(branch(x, at_half))
        x = step(x)
    return "".join(letters)


def farey_keeping_order(x):
    """The order-preserving partner: x/(1-x) below one half and 2 - 1/x from one half on."""
    x = Q(x)
    return x / (1 - x) if x < HALF else 2 - 1 / x


def doubling(u):
    u = Q(u)
    return 2 * u if u < HALF else 2 * u - 1


def iterate(function, x, count):
    for _ in range(count):
        x = function(x)
    return x


def gauss_floor(x):
    """(digit, image) with digit = floor(1/x). The point 0 has no digit."""
    x = Q(x)
    if x == 0:
        return None, Q(0)
    digit = x.denominator // x.numerator
    return digit, 1 / x - digit


def gauss_source(x):
    """(digit, image) with x in [1/(digit+1), 1/digit). The points 0 and 1 go to 0 with no digit."""
    x = Q(x)
    if x in (0, 1):
        return None, Q(0)
    inverse = 1 / x
    digit = inverse.numerator // inverse.denominator
    if inverse == digit:                 # x = 1/digit is the closed left end of the next interval down
        digit -= 1
    return digit, inverse - digit


def dyadic_floor(u):
    """(k, 2 - 2^k u) with u in (2^-k, 2^(1-k)]. The point 0 has no digit."""
    u = Q(u)
    if u == 0:
        return None, Q(0)
    k = 1
    while u <= Q(1, 2**k):
        k += 1
    return k, 2 - 2**k * u


def dyadic_source(u):
    """(k, 2 - 2^k u) with u in [2^-k, 2^(1-k)). The points 0 and 1 go to 0 with no digit."""
    u = Q(u)
    if u in (0, 1):
        return None, Q(0)
    k = 1
    while u < Q(1, 2**k):
        k += 1
    return k, 2 - 2**k * u


def accelerated_orbit(x, convention):
    """Rows (digit, image, elementary steps so far) until the orbit reaches 0.

    The elementary count adds the digit at each accelerated step. Under the source
    convention the last step from 1 to 0 has no digit and still costs one Farey step.
    """
    step = {"floor": gauss_floor, "source": gauss_source}[convention]
    rows, elementary = [], 0
    x = Q(x)
    while x:
        digit, image = step(x)
        elementary += digit if digit is not None else 1
        rows.append((digit, image, elementary))
        x = image
    return rows


def elementary_steps_to_zero(x):
    count, x = 0, Q(x)
    while x:
        x = farey(x)
        count += 1
    return count


# What a finite prefix determines.

def identified_digits(word):
    """Closed runs retained by every address extension, including eventually constant ones."""
    return blocks(word).completed


def open_digit_range(word):
    """Least length of the open address run. Any larger length can also be issued."""
    return blocks(word).run


def completions_with_digit(word, digit):
    """A continuation of `word` whose next digit is exactly `digit`, or None below the open run."""
    state = blocks(word)
    if digit < state.run:
        return None
    return word_from_blocks(state.completed + (digit,), 1)


def floor_digits_of_named_point(word):
    """The fractional-part digits of the exact left endpoint. This is a statement about one
    point. Compare it with `identified_digits` before attributing it to a prefix."""
    left = cell(word).left
    return cf_floor(left) if left else []


def main():
    print("Elementary steps inside one accelerated step")
    for x in (Q(2, 7), Q(1, 3), Q(1, 2), Q(5, 8)):
        print(f"  x = {x}: floor {accelerated_orbit(x, 'floor')}")
        print(f"  {'':{len(str(x)) + 4}}  source {accelerated_orbit(x, 'source')}"
              f"  Farey steps to 0: {elementary_steps_to_zero(x)}")
    print()
    print("Address  closed runs  open length   named point   its floor digits  its zero-padded digits")
    for word in ("0", "00", "000", "01", "011", "0110", "1"):
        named = cell(word).left
        print(f"  {word:6} {str(identified_digits(word)):11} >= {open_digit_range(word):<9}"
              f" {str(named):13} {str(floor_digits_of_named_point(word)):17}"
              f" {zero_padded_digits(word)}")
    print()
    print("Same completed record, different next cell")
    for word in ("01", "011"):
        after = word + "0"
        c = cell(after)
        print(f"  {word} -> {after}: completed {identified_digits(word)} -> {identified_digits(after)},"
              f" cell [{c.left}, {c.right}]")


if __name__ == "__main__":
    main()
