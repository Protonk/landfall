"""Exact tests of the Farey-dyadic bridge, the two clocks, the three weights,
the integration certificate and the carry-clock bracket.

Run from the repository root:

    python3 -B -m unittest discover -s experiments/gauss-minkowski
"""

from fractions import Fraction as Q
from itertools import product
import unittest

import carry_bracket
from carry_bracket import (counted_fits, descend, simplest_between, smaller_walk_backwards,
                           stride_sign, survivors, visits_to_first_arc, word_of_digits)
from clocks import (accelerated_orbit, completions_with_digit, doubling, dyadic_floor,
                    dyadic_source, elementary_steps_to_zero, farey, farey_keeping_order,
                    floor_digits_of_named_point, gauss_floor, gauss_source, identified_digits,
                    iterate, open_digit_range, orbit_itinerary, tent)
from farey_dyadic import (START, address, binade_endpoints, blocks, cell, cell_from_blocks,
                          cf_floor, cf_long, cf_value, complement, endpoint_from_stern, forward,
                          itinerary, minkowski, minkowski_from, native_point, one_padded_digits,
                          orientation, stern, stern_prefix, stern_row, stern_stream,
                          word_from_blocks, words, zero_padded_digits)
from measures import (branch_stretch, compare_log2, compare_power, compare_share, digits_cell,
                      equal_children, farey_reciprocal, first_digit_cell, floor_mass,
                      floor_reading, gauss_index, gauss_preimage_ratio, gauss_ratio,
                      haar_preimage_ratio, length, length_stride, log2_cell, log2_ceiling_cell,
                      log2_floor, mean_ticks, minkowski_branch, minkowski_preimage_mass,
                      orbit_factors, partition_distance, return_to_binade, shared_log_digits)
from stieltjes import (DIMENSION_ALKAUSKAS, above, below, bracket, check_rows,
                       dimension_bracket, exact_certificate, lower_product_from_cells,
                       lower_product_from_rows, row_product, streaming_certificate, verify_exact)


def all_words(deepest):
    for n in range(deepest + 1):
        yield from words(n)


def fibonacci(count):
    values = [0, 1]
    while len(values) <= count:
        values.append(values[-1] + values[-2])
    return values


class Bridge(unittest.TestCase):
    def test_shallow_trees_exhaustively(self):
        for word in all_words(12):
            c = cell(word)
            self.assertGreater(c.b, 0)
            self.assertGreater(c.d, 0)
            self.assertEqual(c.determinant, 1)
            self.assertLess(c.left, c.mediant)
            self.assertLess(c.mediant, c.right)
            self.assertEqual(c.width, Q(1, c.b * c.d))
            self.assertEqual((c.n, c.dyadic_width), (len(word), Q(1, 2**len(word))))
            low, high = c.child("0"), c.child("1")
            self.assertEqual((low.left, low.right, high.left, high.right),
                             (c.left, c.mediant, c.mediant, c.right))
            self.assertEqual(low.width + high.width, c.width)
            self.assertEqual((low.dyadic_left, low.dyadic_right, high.dyadic_right),
                             (c.dyadic_left, (c.dyadic_left + c.dyadic_right) / 2, c.dyadic_right))

    def test_cells_tile_both_intervals_in_address_order(self):
        for n in range(13):
            cells = [cell(word) for word in words(n)]
            self.assertEqual([c.j for c in cells], list(range(2**n)))
            self.assertEqual((cells[0].left, cells[-1].right), (0, 1))
            for before, after in zip(cells, cells[1:]):
                self.assertEqual(before.right, after.left)
                self.assertEqual(before.dyadic_right, after.dyadic_left)

    def test_endpoint_values_are_the_dyadic_endpoints(self):
        # The question-mark value is computed from the continued fraction of each endpoint.
        for word in all_words(11):
            c = cell(word)
            self.assertEqual(minkowski(c.left), c.dyadic_left)
            self.assertEqual(minkowski(c.right), c.dyadic_right)
            self.assertEqual(minkowski(c.right) - minkowski(c.left), Q(1, 2**c.n))
            self.assertEqual(endpoint_from_stern(c.j, c.n), c.left)
            self.assertEqual(endpoint_from_stern(c.j + 1, c.n), c.right)

    def test_stern_sequence(self):
        values = [0, 1]
        for m in range(2, 2**11 + 2):
            values.append(values[m // 2] if m % 2 == 0 else values[m // 2] + values[m // 2 + 1])
        self.assertEqual([stern(m) for m in range(len(values))], values)
        fib = fibonacci(16)
        for n in range(11):
            row = stern_row(n)
            self.assertEqual(row, values[2**n:2**(n + 1) + 1])
            self.assertEqual(list(stern_stream(n)), row)
            self.assertEqual(row, row[::-1])
            self.assertEqual(max(row), fib[n + 2])
            self.assertEqual([c.b for c in map(cell, words(n))], row[:-1])
        for n in range(10):
            for i in range(2**n + 1):
                self.assertEqual(stern(2**(n + 1) + i), stern(2**n + i) + stern(i))

    def test_long_one_sided_runs(self):
        for n in (1, 2, 3, 10, 100, 1000, 4000):
            low, high = cell("0" * n), cell("1" * n)
            self.assertEqual((low.left, low.right), (0, Q(1, n + 1)))
            self.assertEqual((high.left, high.right), (Q(n, n + 1), 1))
            self.assertEqual(low.width, Q(1, n + 1))
            self.assertEqual(low.bits()["endpoint"], (n + 1).bit_length())
            self.assertEqual(low.dyadic_width, Q(1, 2**n))

    def test_alternating_paths_have_fibonacci_denominators(self):
        fib = fibonacci(70)
        for n in range(1, 65):
            word = ("10" * n)[:n]
            c = cell(word)
            self.assertEqual({c.b, c.d}, {fib[n + 1], fib[n + 2]})
            self.assertEqual(blocks(word).completed, (1,) * n)
            self.assertEqual(c.width, Q(1, fib[n + 1] * fib[n + 2]))
        self.assertGreater(cell("10" * 32).bits()["endpoint"], 44)

    def test_shared_rational_boundaries_have_two_names(self):
        for n in range(1, 11):
            names = list(words(n))
            for before, after in zip(names, names[1:]):
                shared = cell(after).left
                self.assertEqual(cell(before).right, shared)
                from_right, from_left = zero_padded_digits(after), one_padded_digits(before)
                self.assertEqual(cf_value(from_right), shared)
                self.assertEqual(cf_value(from_left), shared)
                self.assertEqual({tuple(from_right), tuple(from_left)},
                                 {tuple(cf_floor(shared)), tuple(cf_long(shared))})
                self.assertNotEqual(from_right, from_left)
                self.assertEqual(minkowski_from(from_right), minkowski_from(from_left))
        self.assertEqual((zero_padded_digits("01"), one_padded_digits("00")), ([2, 1], [3]))

    def test_native_and_stern_brocot_coordinates_stay_distinct(self):
        self.assertEqual((native_point("01"), cell("01").left, binade_endpoints("01")),
                         (Q(5, 4), Q(1, 3), (Q(4, 3), Q(3, 2))))
        self.assertEqual((native_point("011"), cell("011").left, binade_endpoints("011")),
                         (Q(11, 8), Q(2, 5), (Q(7, 5), Q(3, 2))))
        for word in all_words(10):
            # The native mantissa is the question-mark value of the Stern-Brocot endpoint.
            self.assertEqual(native_point(word) - 1, minkowski(cell(word).left))
            # Padding with zeros keeps the named point on both sides.
            self.assertEqual(native_point(word + "0"), native_point(word))
            self.assertEqual(cell(word + "0").left, cell(word).left)
        self.assertEqual([w for w in all_words(6) if native_point(w) - 1 == cell(w).left and "1" in w],
                         ["1", "10", "100", "1000", "10000", "100000"])


class Codings(unittest.TestCase):
    def test_itinerary_and_address_are_inverse(self):
        for word in all_words(12):
            self.assertEqual(address(itinerary(word)), word)
        for symbols in map("".join, product("LR", repeat=8)):
            self.assertEqual(itinerary(address(symbols)), symbols)

    def test_itinerary_is_what_the_maps_do(self):
        for word in all_words(9):
            inside = cell(word + "01").mediant
            for at_half in "LR":
                self.assertEqual(orbit_itinerary(inside, len(word), at_half), itinerary(word))
                self.assertEqual(orbit_itinerary(minkowski(inside), len(word), at_half, tent),
                                 itinerary(word))

    def test_forward_images_of_cells(self):
        for word in all_words(10):
            if not word:
                continue
            c, image = cell(word), cell(forward(word))
            ends = (farey(c.left), farey(c.right))
            dyadic_ends = (tent(c.dyadic_left), tent(c.dyadic_right))
            if word[0] == "0":
                self.assertEqual(ends, (image.left, image.right))
                self.assertEqual(dyadic_ends, (image.dyadic_left, image.dyadic_right))
            else:
                self.assertEqual(ends, (image.right, image.left))
                self.assertEqual(dyadic_ends, (image.dyadic_right, image.dyadic_left))
            self.assertEqual(itinerary(forward(word)), itinerary(word)[1:])

    def test_orientation_state_after_several_steps(self):
        for word in all_words(9):
            c = cell(word)
            remaining = word
            for steps in range(1, len(word) + 1):
                remaining = forward(remaining)
                image = cell(remaining)
                ends = (iterate(farey, c.left, steps), iterate(farey, c.right, steps))
                expected = (image.left, image.right)
                if orientation(word, steps) == "reversed":
                    expected = expected[::-1]
                self.assertEqual(ends, expected)
                self.assertEqual(orientation(word, steps) == "reversed",
                                 itinerary(word)[:steps].count("R") % 2 == 1)

    def test_order_preserving_partner_shifts_the_address(self):
        for word in all_words(10):
            if not word:
                continue
            c, image = cell(word), cell(word[1:])
            # Left endpoints and interior points follow the shift. The right endpoint 1/2
            # of a cell in the left half jumps to 0, as 1/2 does under doubling.
            self.assertEqual(farey_keeping_order(c.left), image.left)
            self.assertEqual(doubling(c.dyadic_left), image.dyadic_left)
            self.assertEqual(farey_keeping_order(c.mediant), image.mediant)
            self.assertEqual(minkowski(farey_keeping_order(c.mediant)),
                             doubling(minkowski(c.mediant)))
        self.assertEqual((farey_keeping_order(Q(1, 2)), doubling(Q(1, 2))), (0, 0))

    def test_an_itinerary_read_as_an_address_names_another_cell(self):
        def relabel(symbols):
            return symbols.replace("L", "0").replace("R", "1")

        self.assertEqual(itinerary("11"), "RL")
        self.assertEqual(orbit_itinerary(cell("11").mediant, 2), "RL")
        self.assertEqual(orbit_itinerary(cell("11").left, 2), "RR")
        mistaken = cell(relabel(itinerary("11")))
        self.assertEqual((cell("11").left, cell("11").right), (Q(2, 3), 1))
        self.assertEqual((mistaken.left, mistaken.right), (Q(1, 2), Q(2, 3)))
        # The two codings agree only before and at the first 1.
        agreeing = [w for w in all_words(4) if relabel(itinerary(w)) == w]
        self.assertEqual(agreeing, ["", "0", "1", "00", "01", "000", "001", "0000", "0001"])
        self.assertEqual(forward("10110"), complement("0110"))


class Clocks(unittest.TestCase):
    def endpoints(self, deepest):
        return sorted({cell(word).left for word in all_words(deepest)} | {Q(1)})

    def test_question_mark_conjugates_farey_to_tent(self):
        for x in self.endpoints(11):
            self.assertEqual(minkowski(farey(x)), tent(minkowski(x)))

    def test_one_accelerated_step_is_a_counted_number_of_elementary_steps(self):
        for x in self.endpoints(10):
            if x == 0:
                self.assertEqual((gauss_floor(x), gauss_source(x)), ((None, 0), (None, 0)))
                continue
            digit, image = gauss_floor(x)
            self.assertEqual(iterate(farey, x, digit), image)
            self.assertEqual(image, 1 / x - digit)
            self.assertTrue(Q(1, digit + 1) < x <= Q(1, digit))
            digit, image = gauss_source(x)
            if x == 1:
                self.assertEqual((digit, image, farey(x)), (None, 0, 0))
                continue
            self.assertEqual(iterate(farey, x, digit), image)
            self.assertTrue(Q(1, digit + 1) <= x < Q(1, digit))

    def test_closed_form_holds_on_the_closed_interval(self):
        for k in range(1, 9):
            for x in (Q(1, k + 1), Q(1, k), Q(2, 2 * k + 1), Q(3, 3 * k + 1), Q(5, 5 * k + 3)):
                self.assertEqual(iterate(farey, x, k), 1 / x - k)
            for u in (Q(1, 2**k), Q(2, 2**k), Q(3, 2**(k + 1)), Q(5, 2**(k + 2)), Q(7, 2**(k + 2))):
                self.assertEqual(iterate(tent, u, k), 2 - 2**k * u)
        # At 1/k both neighbouring counts are valid. They stop at 1 and at 0.
        for k in range(2, 30):
            self.assertEqual((iterate(farey, Q(1, k), k - 1), iterate(farey, Q(1, k), k)), (1, 0))

    def test_accelerated_conjugacy_with_matching_conventions(self):
        for x in self.endpoints(10):
            u = minkowski(x)
            digit, image = gauss_floor(x)
            self.assertEqual(dyadic_floor(u), (digit, minkowski(image)))
            digit, image = gauss_source(x)
            self.assertEqual(dyadic_source(u), (digit, minkowski(image)))

    def test_the_two_conventions_differ_exactly_at_unit_fractions(self):
        for x in self.endpoints(10):
            if x in (0, 1):
                continue
            unit = x.numerator == 1
            self.assertEqual(gauss_floor(x) != gauss_source(x), unit)
        for k in range(2, 40):
            x = Q(1, k)
            self.assertEqual((gauss_floor(x), gauss_source(x)), ((k, 0), (k - 1, 1)))
            # Mixing them breaks the conjugacy at the same points.
            self.assertEqual(dyadic_source(minkowski(x)), (k - 1, 1))
            self.assertNotEqual(minkowski(gauss_floor(x)[1]), dyadic_source(minkowski(x))[1])

    def test_elementary_count_does_not_depend_on_the_convention(self):
        for x in self.endpoints(10):
            if x == 0:
                continue
            by_floor = accelerated_orbit(x, "floor")
            by_source = accelerated_orbit(x, "source")
            steps = elementary_steps_to_zero(x)
            self.assertEqual((by_floor[-1][2], by_source[-1][2]), (steps, steps))
            self.assertEqual(steps, sum(cf_floor(x)))
            self.assertEqual([row[0] for row in by_floor], cf_floor(x))
            # The source orbit always ends 1 -> 0. That step has no digit and stands for the
            # final 1 of the longer terminating form.
            self.assertEqual((by_source[-1][0], by_source[-1][1]), (None, 0))
            self.assertEqual([row[0] for row in by_source[:-1]] + [1], cf_long(x))
            self.assertEqual(len(by_source) - len(by_floor), 0 if x == 1 else 1)

    def test_each_convention_reads_one_terminating_form(self):
        for word in all_words(10):
            x = cell(word).left
            padded = zero_padded_digits(word)
            if x == 0:
                self.assertEqual(padded, [])
                continue
            floor = [row[0] for row in accelerated_orbit(x, "floor")]
            source = [row[0] for row in accelerated_orbit(x, "source")[:-1]] + [1]
            self.assertEqual((floor, source), (cf_floor(x), cf_long(x)))
            self.assertEqual(floor_digits_of_named_point(word), floor)
            # Padding the address with zeros selects the form with an even number of
            # digits. Neither convention for the accelerated map does that on every word.
            self.assertEqual(len(padded) % 2, 0)
            self.assertIn(padded, (floor, source))
            state = blocks(word)
            ones = state.run if state.side == "1" else state.completed[-1]
            self.assertEqual(padded == floor, ones >= 2)
            self.assertEqual(padded == source, ones == 1)
        self.assertEqual((zero_padded_digits("01"), zero_padded_digits("011")), ([2, 1], [2, 2]))

    def test_branch_convention_at_one_half_selects_the_form(self):
        def digits_of(symbols):
            found, run = [], 1
            for symbol in symbols:
                if symbol == "R":
                    found.append(run)
                    run = 1
                else:
                    run += 1
            return found

        for x in self.endpoints(10):
            if x in (0, 1):
                continue
            steps = elementary_steps_to_zero(x)
            visits = [iterate(farey, x, k) for k in range(steps + 1)]
            self.assertEqual(visits[-3:], [Q(1, 2), 1, 0])
            self.assertEqual(visits.count(Q(1, 2)), 1)
            self.assertEqual(digits_of(orbit_itinerary(x, steps, "R")), cf_long(x))
            self.assertEqual(digits_of(orbit_itinerary(x, steps, "L")), cf_floor(x))


class Online(unittest.TestCase):
    def test_retained_blocks_are_the_whole_word(self):
        self.assertEqual(blocks(""), START)
        for word in all_words(12):
            state = blocks(word)
            self.assertEqual(word_from_blocks(state.completed, state.run), word)
            self.assertEqual(state.depth, len(word))
            self.assertEqual(state.depth, sum(state.completed) + state.run - 1)
            self.assertEqual(state.side, "0" if state.ticks % 2 == 0 else "1")
            c = cell(word)
            self.assertEqual(cell_from_blocks(state.completed, state.run), (c.left, c.right))

    def test_a_digit_is_identified_when_its_block_closes(self):
        for word in all_words(8):
            state = blocks(word)
            seen = set()
            for tail in all_words(5):
                later = blocks(word + tail)
                self.assertEqual(later.completed[:state.ticks], state.completed)
                if later.ticks > state.ticks:
                    seen.add(later.completed[state.ticks])
            self.assertEqual(min(seen), state.run)
            self.assertGreaterEqual(len(seen), 4)
            self.assertEqual(identified_digits(word), state.completed)
            self.assertEqual(open_digit_range(word), state.run)
            self.assertIsNone(completions_with_digit(word, state.run - 1))
            for digit in (state.run, state.run + 1, state.run + 9):
                longer = completions_with_digit(word, digit)
                self.assertTrue(longer.startswith(word))
                self.assertEqual(blocks(longer).completed, state.completed + (digit,))
            # The block closes at elementary time a1 + ... + ak and no earlier.
            for k in range(1, state.ticks + 1):
                closing = sum(state.completed[:k])
                self.assertEqual(blocks(word[:closing]).ticks, k)
                self.assertEqual(blocks(word[:closing - 1]).ticks, k - 1)

    def test_same_completed_record_with_different_continuations(self):
        short, long = blocks("01"), blocks("011")
        self.assertEqual((short.completed, long.completed), ((2,), (2,)))
        self.assertEqual((short.run, long.run), (1, 2))
        self.assertEqual((blocks("010").completed, blocks("0110").completed), ((2, 1), (2, 2)))
        self.assertEqual((cell("010").left, cell("010").right), (Q(1, 3), Q(2, 5)))
        self.assertEqual((cell("0110").left, cell("0110").right), (Q(2, 5), Q(3, 7)))
        # The completed digits alone merge words of different depths. Keeping either the
        # depth or the open run separates them again.
        every = list(all_words(10))
        states = [blocks(word) for word in every]
        self.assertLess(len({state.completed for state in states}), len(every))
        self.assertEqual(len({(state.completed, state.depth) for state in states}), len(every))
        self.assertEqual(len({(state.completed, state.run) for state in states}), len(every))
        merged = [word for word in every if blocks(word).completed == (2,)]
        self.assertEqual(merged, ["01", "011", "0111", "01111", "011111", "0111111",
                                  "01111111", "011111111", "0111111111"])

    def test_point_answer_and_continuation_promise(self):
        # The same half-open cell contains two different fractional-part digits.
        named, inner = cell("01").left, cell("01").mediant
        self.assertEqual((named, inner), (Q(1, 3), Q(2, 5)))
        self.assertEqual((gauss_floor(named)[0], gauss_floor(inner)[0]), (3, 2))
        self.assertEqual(floor_digits_of_named_point("01"), [3])
        # Every address extension retains the closed run, even the address of the named point.
        self.assertEqual(identified_digits("01"), (2,))
        for tail in all_words(7):
            self.assertEqual(blocks("01" + tail).completed[0], 2)
        self.assertEqual(zero_padded_digits("01"), [2, 1])
        self.assertEqual(blocks("011").completed + (blocks("011").run,), (2, 2))
        # The source convention emits 2, 1 and then a terminal step with no digit.
        self.assertEqual([row[0] for row in accelerated_orbit(cell("011").left, "source")],
                         [2, 1, None])
        self.assertEqual(open_digit_range("011"), 2)
        self.assertEqual((identified_digits("0110"), cell("0110").left), ((2, 2), Q(2, 5)))
        # Whenever a word ends in exactly one 1, the fractional-part digits of the named
        # point contradict the last closed address run.
        for word in all_words(11):
            state = blocks(word)
            floor = floor_digits_of_named_point(word)
            if state.side == "1" and state.run == 1:
                self.assertEqual(floor, list(state.completed[:-1]) + [state.completed[-1] + 1])
            elif state.side == "1":
                self.assertEqual(floor, list(state.completed) + [state.run])
            elif state.completed and state.completed[-1] == 1:
                self.assertEqual(floor, list(state.completed[:-2]) + [state.completed[-2] + 1])
            else:
                self.assertEqual(floor, list(state.completed))

    def test_an_unfinished_block_still_permits_certified_output(self):
        self.assertEqual(shared_log_digits("00"), 1)
        self.assertEqual(compare_log2(Q(4, 3), Q(1, 2)), -1)          # 16 < 18
        shared = [shared_log_digits("0" * r, 12) for r in (2, 7, 15, 31, 63, 127, 255)]
        self.assertEqual(shared, [1, 2, 3, 4, 5, 6, 7])
        for r in range(1, 300):
            state = blocks("0" * r)
            self.assertEqual((state.ticks, state.run, state.depth), (0, r + 1, r))
        # After any prefix, repeating its last letter adds depth and no tick.
        for word in all_words(7):
            if word:
                stalled = blocks(word + word[-1] * 50)
                self.assertEqual((stalled.ticks, stalled.depth), (blocks(word).ticks, len(word) + 50))


class Measures(unittest.TestCase):
    def test_three_weights_on_the_first_split(self):
        parent, left, right = cell("0"), cell("00"), cell("01")
        self.assertEqual((left.left, left.right, right.right), (0, Q(1, 3), Q(1, 2)))
        self.assertEqual(length(left) / length(parent), Q(2, 3))
        self.assertEqual(equal_children(left) / equal_children(parent), Q(1, 2))
        self.assertEqual((gauss_ratio(parent), gauss_ratio(left), gauss_ratio(right)),
                         (Q(3, 2), Q(4, 3), Q(9, 8)))
        self.assertEqual(compare_share(Q(4, 3), Q(3, 2), Q(2, 3)), 1)
        self.assertGreater(4**3 * 2**2, 3**3 * 3**2)                    # 256 > 243
        self.assertEqual(compare_share(Q(4, 3), Q(3, 2), Q(709, 1000)), 1)
        self.assertEqual(compare_share(Q(4, 3), Q(3, 2), Q(710, 1000)), -1)

    def test_gauss_weight_is_one_plus_a_unit_fraction(self):
        for word in all_words(12):
            c = cell(word)
            self.assertEqual(gauss_ratio(c), 1 + Q(1, gauss_index(c)))
            self.assertEqual(gauss_ratio(c.child("0")) * gauss_ratio(c.child("1")), gauss_ratio(c))
            low, high = binade_endpoints(word)
            self.assertEqual(high / low, gauss_ratio(c))
            self.assertEqual(low.denominator * high.numerator - low.numerator * high.denominator, 1)
        for n in range(11):
            total = Q(1)
            for word in words(n):
                total *= gauss_ratio(cell(word))
            self.assertEqual(total, 2)

    def test_equal_ratio_does_not_mean_equal_count_or_length(self):
        first, second = cell("00"), cell("1")
        self.assertEqual((gauss_ratio(first), gauss_ratio(second)), (Q(4, 3), Q(4, 3)))
        self.assertEqual((equal_children(first), equal_children(second)), (Q(1, 4), Q(1, 2)))
        self.assertEqual((length(first), length(second)), (Q(1, 3), Q(1, 2)))

    def test_neither_reading_obeys_the_other_rule(self):
        self.assertEqual(compare_log2(gauss_ratio(cell("0")), Q(1, 2)), 1)       # 9/4 > 2
        self.assertEqual(compare_log2(gauss_ratio(cell("00")), Q(1, 4)), 1)      # 256/81 > 2
        self.assertEqual(compare_log2(gauss_ratio(cell("00")), Q(1, 3)), 1)      # 64/27 > 2
        self.assertEqual(minkowski(Q(1, 3)), Q(1, 4))

    def test_both_readings_solve_the_invariance_equation(self):
        for word in all_words(6):
            t = cell(word).right
            for k in range(1, 8):
                left, right = minkowski_branch(t, k)
                self.assertEqual(left, right)
            for branches in (1, 2, 5, 12):
                self.assertEqual(minkowski_preimage_mass(t, branches),
                                 minkowski(t) * (1 - Q(1, 2**branches)))
                self.assertEqual(gauss_preimage_ratio(t, branches),
                                 (branches + 1) * (1 + t) / (branches + 1 + t))

    def test_haar_measure_and_the_return_to_the_binade(self):
        samples = sorted({cell(word).mediant for word in all_words(8)})
        for x in samples:
            self.assertEqual(farey_reciprocal(1 / x), 1 / farey(x))
        for low, high in zip(samples, samples[3:]):
            self.assertEqual(haar_preimage_ratio(1 / high, 1 / low), high / low)
            self.assertEqual(haar_preimage_ratio(1 + low, 2 + high), (2 + high) / (1 + low))
        for y in samples:
            digit, image = gauss_floor(y)
            self.assertEqual(return_to_binade(y), (digit, image))
        # The half-open choice of the binade is the endpoint convention of the accelerated
        # map: [1, 2) gives the fractional-part map and (1, 2] gives the source's.
        for y in samples:
            self.assertEqual(return_to_binade(y, "(1,2]"), gauss_source(y))
        # At the included endpoint of either section the orbit goes to zero and never returns.
        self.assertEqual(return_to_binade(Q(0)), (None, 0))
        self.assertEqual(return_to_binade(Q(1), "(1,2]"), (None, 0))
        with self.assertRaises(ValueError):
            return_to_binade(Q(1))
        with self.assertRaises(ValueError):
            return_to_binade(Q(0), "(1,2]")
        self.assertEqual((return_to_binade(Q(1, 3)), return_to_binade(Q(1, 3), "(1,2]")),
                         ((3, 0), (2, 1)))
        differing = [y for y in samples if return_to_binade(y) != return_to_binade(y, "(1,2]")]
        self.assertEqual(differing, [y for y in samples if y.numerator == 1])

    def test_length_clock_is_a_sum_of_binade_readings(self):
        # On one branch, an image length is the length times the binade coordinates of the
        # image's two ends. No derivative is taken.
        points = sorted({Q(p, q) for q in range(1, 24) for p in range(0, q + 1)})
        for x, y in zip(points, points[1:]):
            if y <= Q(1, 2) or x >= Q(1, 2):
                image, stretched = branch_stretch(x, y)
                self.assertEqual(image, stretched)
        with self.assertRaises(ValueError):
            branch_stretch(Q(1, 3), Q(2, 3))
        # Along the orbit of a fraction the coordinates multiply to its denominator.
        for x in points:
            if x == 0:
                continue
            factors = orbit_factors(x)
            product_of_factors = Q(1)
            for factor in factors:
                self.assertTrue(1 <= factor <= 2)
                product_of_factors *= factor
            self.assertEqual(product_of_factors, x.denominator)
        # So the reciprocal length of a cell is the product over both ends.
        for word in all_words(9):
            c = cell(word)
            total = Q(1)
            for end in (c.left, c.right):
                for factor in orbit_factors(end):
                    total *= factor
            self.assertEqual(total, 1 / length(c))
        self.assertEqual(orbit_factors(Q(2, 5)), [Q(5, 3), Q(3, 2), Q(2), Q(1)])

    def test_block_lengths_under_each_weight(self):
        for k in range(1, 40):
            c = first_digit_cell(k)
            self.assertEqual((c.left, c.right), (Q(1, k + 1), Q(1, k)))
            self.assertEqual(equal_children(c), Q(1, 2**k))
            self.assertEqual(length(c), Q(1, k * (k + 1)))
            self.assertEqual(gauss_ratio(c), Q((k + 1)**2, k * (k + 2)))
            # Tails: 2^(1-k), 1/k, and log2(1 + 1/k) >= 1/k.
            tail = cell("0" * (k - 1))
            self.assertEqual((equal_children(tail), length(tail), gauss_ratio(tail)),
                             (Q(2, 2**k), Q(1, k), Q(k + 1, k)))
            self.assertGreaterEqual((k + 1)**k, 2 * k**k)
        self.assertEqual((gauss_ratio(first_digit_cell(4)), gauss_ratio(first_digit_cell(8))),
                         (Q(25, 24), Q(81, 80)))
        for j, k in product(range(1, 7), repeat=2):
            self.assertEqual(equal_children(digits_cell((j, k))), Q(1, 2**(j + k)))
        # Under the Gauss weight the first two digits are dependent.
        self.assertEqual(gauss_ratio(digits_cell((1, 1))), Q(10, 9))
        self.assertEqual(compare_log2(Q(10, 9), Q(153, 1000)), -1)
        self.assertEqual(compare_log2(Q(4, 3), Q(41, 100)), 1)
        self.assertGreater(Q(41, 100)**2, Q(153, 1000))

    def test_mean_number_of_completed_digits(self):
        previous = Q(0)
        for n in range(1, 13):
            by_count, by_length, by_gauss = mean_ticks(n)
            self.assertEqual(by_count, Q(n, 2))
            self.assertLess(by_length, by_count if n > 1 else by_count + 1)
            self.assertGreater(by_length, previous)
            self.assertLess(by_gauss, float(by_length) + 1e-9)
            previous = by_length
        self.assertEqual(mean_ticks(4)[1], Q(593, 420))

    def test_floor_is_exact_at_its_depth_and_not_below(self):
        for n in range(8):
            for word in words(n):
                self.assertEqual(floor_mass(n, word), Q(1, 2**n))
                c = cell(word)
                self.assertEqual(floor_reading(n, c.left), c.dyadic_left)
                self.assertEqual(floor_reading(n, c.right), c.dyadic_right)
                self.assertEqual(floor_mass(n, word + "0"), Q(1, 2**n) * c.child("0").width / c.width)
                # Only the root cell is cut in half by its mediant.
                self.assertEqual(floor_mass(n, word + "0") == Q(1, 2**(n + 1)), n == 0)
        self.assertEqual((floor_mass(1, "00"), floor_mass(1, "01")), (Q(1, 3), Q(1, 6)))
        for n in range(6):
            worst = max(abs(floor_reading(n, cell(word).left) - cell(word).dyadic_left)
                        for word in words(n + 7))
            self.assertLess(worst, Q(1, 2**n))
            self.assertGreater(worst, Q(1, 2**(n + 4)))

    def test_distance_on_finite_partitions_grows_and_stays_below_one(self):
        distances = [partition_distance(0, m) for m in range(1, 13)]
        self.assertEqual(distances[:4], [0, Q(1, 6), Q(1, 4), Q(41, 140)])
        self.assertEqual(distances, sorted(distances))
        self.assertGreater(distances[-1], Q(1, 2))
        self.assertLess(distances[-1], 1)
        # The level-4 floor passes every test on depth-4 cells and fails one at depth 5.
        self.assertEqual(partition_distance(4, 4), 0)
        self.assertEqual(partition_distance(4, 5), Q(4087, 22880))

    def test_integer_logarithms(self):
        for numerator, denominator in product(range(1, 40), repeat=2):
            e = log2_floor(numerator, denominator)
            self.assertTrue(Q(2)**e <= Q(numerator, denominator) < Q(2)**(e + 1))
        self.assertEqual((log2_cell(Q(3, 2), 3), log2_ceiling_cell(Q(3, 2), 3)), (4, 5))
        self.assertEqual((log2_cell(Q(2), 5), log2_ceiling_cell(Q(2), 5)), (32, 32))
        self.assertEqual(compare_power(Q(3, 2), 12, Q(2), 7), 1)        # 3^12 > 2^19
        self.assertEqual(compare_power(Q(3, 2), 5, Q(2), 3), -1)        # 3^5 < 2^8


class Integration(unittest.TestCase):
    def test_three_routes_to_the_left_sum(self):
        for n in range(1, 10):
            from_cells = lower_product_from_cells(n)
            self.assertEqual(from_cells, lower_product_from_rows(n))
            self.assertEqual(2 * from_cells**2 * row_product(n)**2, row_product(n + 1))

    def test_rows_meet_what_the_certificates_assume(self):
        for n in range(0, 15):
            self.assertEqual(check_rows(n), 6 * 2**n + 5)
        # The numerators and denominators of the depth-n endpoints are the two Stern rows.
        for n in range(0, 11):
            cells = [cell(word) for word in words(n)]
            self.assertEqual([c.a for c in cells] + [1], stern_prefix(n))
            self.assertEqual([c.b for c in cells] + [1], stern_row(n))

    def test_exact_certificate_is_two_integer_comparisons(self):
        for n in range(1, 13):
            row, next_row = row_product(n), row_product(n + 1)
            result = exact_certificate(n, row, next_row)
            self.assertTrue(verify_exact(n, result["halvings"], row, next_row))
            self.assertFalse(verify_exact(n, result["halvings"] + 1, row, next_row))
            self.assertEqual(result["high"] - result["low"], Q(3, 2**(n + 1)))
            if n <= 9:
                squared = 2 * lower_product_from_cells(n)**2
                self.assertEqual(result["halvings"],
                                 log2_floor(squared.numerator, squared.denominator))
        self.assertEqual(bracket(3, 8, 1), (Q(1, 2), Q(11, 16)))

    def test_streaming_enclosure_contains_the_exact_sum(self):
        for n in range(1, 13):
            exact = exact_certificate(n)
            stream = streaming_certificate(n, precision=96, fraction_bits=24)
            # log2 P_n lies in [ (E-1)/2, E/2 ) and in the streamed enclosure.
            self.assertLess(stream["sum_low"], Q(exact["halvings"], 2))
            self.assertGreaterEqual(stream["sum_high"], Q(exact["halvings"] - 1, 2))
            self.assertLess(stream["sum_high"] - stream["sum_low"], Q(1, 2**20))
            self.assertLess(stream["high"] - stream["low"], Q(1, 2**n) * (1 + Q(1, 2**20)))
            self.assertLessEqual(stream["register_bits"], 3 * 96)
            if n <= 8:
                power = lower_product_from_cells(n) ** (2**10)
                cell_index = log2_floor(power.numerator, power.denominator)
                self.assertLessEqual(stream["sum_low"], Q(cell_index + 1, 2**10))
                self.assertGreaterEqual(stream["sum_high"], Q(cell_index, 2**10))

    def test_printed_ends_are_rounded_outward(self):
        for value in (Q(-5, 3), Q(-1, 8), Q(-1, 1000), Q(0), Q(1, 8), Q(1, 3), Q(2, 3),
                      Q(1198760, 2**21), Q(1198763, 2**21)):
            for digits in (0, 1, 3, 12):
                low, high = Q(below(value, digits)), Q(above(value, digits))
                self.assertTrue(low <= value <= high)
                self.assertLessEqual(high - low, Q(1, 10**digits))
        self.assertEqual((below(Q(1, 8), 3), above(Q(1, 8), 3)), ("0.125", "0.125"))
        self.assertEqual((below(Q(2, 3), 4), above(Q(2, 3), 4)), ("0.6666", "0.6667"))
        self.assertEqual((below(Q(1198760, 2**21), 10), above(Q(1198763, 2**21), 10)),
                         ("0.5716133117", "0.5716147423"))

    def test_coarse_mantissas_bound_the_exact_product(self):
        # At n=7, precision=1 used to give I >= 1247/2048, above the exact upper bound 37/64.
        # Eliminate logs from both comparisons, even when a bound is negative.
        for n in (0, 1, 4, 7, 8):
            product = lower_product_from_cells(n)
            for precision in (1, 2, 8, 32):
                for bits in (0, 4):
                    stream = streaming_certificate(n, precision, bits)
                    scale = 2**(bits + 1)
                    low, high = stream["sum_low"] * scale, stream["sum_high"] * scale
                    self.assertEqual((low.denominator, high.denominator), (1, 1))
                    exact = product**scale
                    self.assertLessEqual(Q(2)**low.numerator, exact)
                    self.assertLessEqual(exact, Q(2)**high.numerator)
        coarse = streaming_certificate(0)
        self.assertLessEqual(coarse["low"], 0)
        with self.assertRaises(ValueError):
            dimension_bracket(coarse["low"], coarse["high"])

    def test_brackets_share_a_point(self):
        published = 1 / (2 * Q(DIMENSION_ALKAUSKAS))
        low, high = Q(0), Q(1)
        for n in range(1, 15):
            for result in (exact_certificate(n), streaming_certificate(n)):
                self.assertTrue(result["low"] <= published <= result["high"])
                low, high = max(low, result["low"]), min(high, result["high"])
        self.assertLess(low, high)

    def test_symmetry_and_the_mean_of_the_defect(self):
        for n in range(1, 10):
            lefts = [cell(word).left for word in words(n)]
            mirrored = Q(1)
            for x in lefts:
                mirrored *= 2 - x
            self.assertEqual(mirrored, 2 * lower_product_from_cells(n))
            # The left and right sums for the integrand x bracket one half.
            self.assertEqual(sum(lefts), Q(2**n - 1, 2))
            self.assertEqual(sum(lefts) / 2**n, Q(1, 2) - Q(1, 2**(n + 1)))

    def test_denominator_products_and_the_length_clock(self):
        for n in range(0, 11):
            cells = [cell(word) for word in words(n)]
            row, next_row = row_product(n), row_product(n + 1)
            products = sums = 1
            for c in cells:
                products *= c.b * c.d
                sums *= c.b + c.d
                # The mediant denominator is at least twice the geometric mean of the two ends.
                self.assertEqual((c.b + c.d)**2 == 4 * c.b * c.d, n == 0)
                self.assertGreaterEqual((c.b + c.d)**2, 4 * c.b * c.d)
                # One letter stretches the length clock by one plus kept over replaced.
                for bit in "01":
                    self.assertEqual(length(c) / length(c.child(bit)), length_stride(c, bit))
                self.assertEqual(length_stride(c, "0") * length_stride(c, "1"),
                                 Q((c.b + c.d)**2, c.b * c.d))
            self.assertEqual(products, row * row)
            self.assertEqual(sums * row, next_row)
            # So (D_(n+1)/D_n^2)^2 is the product over cells of the two stretches of one letter.
            self.assertEqual(Q(next_row, row * row)**2, Q(sums**2, products))

    def test_depth_twenty_against_published_values(self):
        result = streaming_certificate(20)
        low, high = result["low"], result["high"]
        self.assertLess(high - low, Q(1, 2**20) * (1 + Q(1, 2**40)))
        d_low, d_high = dimension_bracket(low, high)
        self.assertTrue(d_low <= Q(DIMENSION_ALKAUSKAS) <= d_high)
        self.assertTrue(d_low <= Q("0.874716305108207") and Q("0.874716305108213") <= d_high)
        # Bettin-Drappeau-Spiegelhofer print alpha = I ln 2 as 0.396212...
        self.assertLess(low * Q("0.6931471805"), Q("0.396213"))
        self.assertGreater(high * Q("0.6931471806"), Q("0.396212"))
        # Kesseboehmer-Stratmann print the expectation as 0.571612... The certificate
        # places it above 0.571613.
        self.assertGreater(low, Q("0.571613"))
        # Two 192-bit halves and one Stern number of at most 15 bits before each cut.
        self.assertEqual(result["stern_bits"], 15)
        self.assertEqual(result["counter_bits"], (3**21).bit_length())
        self.assertLessEqual(result["register_bits"], 2 * 192 + 15)
        self.assertGreater(result["register_bits"], 2 * 192)


class CarryBracket(unittest.TestCase):
    def test_window_of_surviving_strides_is_a_stern_brocot_cell(self):
        for figure in (Q(3, 2), Q(5, 4), Q(4, 3), Q(7, 4), Q(9, 8), Q(11, 8)):
            for ticks in range(1, 200):
                low, high = survivors(figure, ticks)
                c, word = descend(figure, ticks)
                self.assertEqual((c.left, c.right), (low, high))
                self.assertEqual(c.determinant, 1)
                self.assertTrue(max(c.b, c.d) <= ticks < c.b + c.d)
                self.assertEqual(len(word), c.n)
                self.assertEqual((stride_sign(figure, low), stride_sign(figure, high)), (1, -1))

    def test_first_exposure_is_the_simplest_separating_fraction(self):
        figure = Q(3, 2)
        _, _, totals = carry_bracket.walk(figure, 700)
        pinned = {Q(1, 2): 7, Q(3, 5): 17, Q(19, 32): 17, Q(29, 50): 12, Q(7, 12): 53,
                  Q(24, 41): 94, Q(31, 53): 359, Q(599, 1024): 665}
        for entered, tick in pinned.items():
            self.assertEqual(carry_bracket.exposed(entered, totals), tick)
            self.assertEqual(simplest_between(figure, entered).denominator, tick)
        for q in range(1, 41):
            for p in range(q + 1):
                entered = Q(p, q)
                self.assertEqual(carry_bracket.exposed(entered, totals),
                                 simplest_between(figure, entered).denominator)

    def test_counted_fits_give_the_digits_of_the_stride(self):
        digits, ratios = counted_fits(Q(3, 2), 9)
        self.assertEqual(digits, [1, 1, 2, 2, 3, 1, 5, 2, 23])
        self.assertEqual(ratios[:6], [2, Q(3, 2), Q(4, 3), Q(9, 8), Q(256, 243), Q(531441, 524288)])
        word = descend(Q(3, 2), 665)[1]
        self.assertEqual(word, "1001100010000011")
        self.assertEqual(word_of_digits(digits[:8]), word)
        self.assertEqual(blocks(word).completed, tuple(digits[:7]))
        value = minkowski_from(digits[:8])
        self.assertEqual(value, Q(int(word, 2), 2**len(word)))
        for figure in (Q(5, 4), Q(7, 4), Q(9, 8)):
            found, _ = counted_fits(figure, 6)
            c, descent = descend(figure, 400)
            self.assertEqual(blocks(descent).completed, tuple(found[:blocks(descent).ticks]))

    def test_a_gauss_step_on_the_stride_is_the_walk_seen_on_its_first_arc(self):
        # One count of fits replaces the binade [1, 2) and the figure m by the binade [1, m)
        # and the figure 2/m^a1. Watched only on [1, m), the first walk is the second one
        # run backwards.
        for figure in (Q(3, 2), Q(5, 4), Q(4, 3), Q(7, 4), Q(9, 8), Q(11, 8)):
            seen = visits_to_first_arc(figure, 300)
            self.assertGreater(len(seen), 50)
            self.assertEqual(seen, smaller_walk_backwards(figure, len(seen)))
        self.assertEqual(counted_fits(Q(3, 2), 1), ([1], [2, Q(3, 2), Q(4, 3)]))
        self.assertEqual(visits_to_first_arc(Q(3, 2), 8),
                         [1, Q(9, 8), Q(81, 64), Q(729, 512), Q(2187, 2048)])
        # Forwards, the smaller walk multiplies by 9/8 = (3/2)/(4/3) and divides by 3/2 on leaving.
        self.assertEqual(Q(9, 8) * Q(4, 3), Q(3, 2))

    def test_a_convergent_survives_to_the_sum_of_two_denominators(self):
        figure = Q(3, 2)
        digits, _ = counted_fits(figure, 9)
        _, _, totals = carry_bracket.walk(figure, 700)
        convergents = [cf_value(digits[:k]) for k in range(1, 9)]
        self.assertEqual(convergents[:7], [1, Q(1, 2), Q(3, 5), Q(7, 12), Q(24, 41), Q(31, 53),
                                           Q(179, 306)])
        for current, following in zip(convergents[1:6], convergents[2:7]):
            self.assertEqual(carry_bracket.exposed(current, totals),
                             current.denominator + following.denominator)

    def test_other_readings_on_the_walk_by_three_halves(self):
        positions, carries, _ = carry_bracket.walk(Q(3, 2), 2)
        self.assertEqual((positions, carries), ([1, Q(3, 2), Q(9, 8)], [0, 1]))
        marks = [minkowski(x - 1) for x in positions]
        self.assertEqual(marks, [0, Q(1, 2), Q(1, 128)])
        strides = [marks[k + 1] - marks[k] + carries[k] for k in range(2)]
        self.assertEqual(strides, [Q(1, 2), Q(65, 128)])
        affine = [(positions[k + 1] - 1) - (positions[k] - 1) + carries[k] for k in range(2)]
        self.assertEqual(affine, [Q(1, 2), Q(5, 8)])


if __name__ == "__main__":
    unittest.main()
