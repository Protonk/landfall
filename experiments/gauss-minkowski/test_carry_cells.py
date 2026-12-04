"""Checks of the carry-only receiver and of the permission to emit a rate digit."""

from fractions import Fraction as Q
from math import gcd
import unittest

from carry_bracket import (CarryReceiver, counted_fits, descend, digit_arrivals, simplest_between,
                           smaller_walk_backwards, stride_sign, survivors, walk_ticks)
from farey_dyadic import cf_value


def slope_bits(slope, horizon):
    previous = 0
    for tick in range(1, horizon + 1):
        count = (tick * slope.numerator) // slope.denominator
        yield count - previous
        previous = count


class CarryCells(unittest.TestCase):
    def test_causal_against_both_controls(self):
        panel = (Q(3, 2), Q(5, 4), Q(4, 3), Q(7, 4), Q(9, 8), Q(11, 8),
                 Q(17, 16), Q(31, 16), Q(33, 32))
        for figure in panel:
            receiver = CarryReceiver()
            total, low, high = 0, Q(0), Q(1)
            for tick, (_, bit) in enumerate(walk_ticks(figure, 200), 1):
                prior = receiver
                receiver = prior.observe(bit)
                total += bit
                low, high = max(low, Q(total, tick)), min(high, Q(total + 1, tick))
                c, word = descend(figure, tick)
                self.assertEqual((receiver.rate_cell, receiver.word), (c, word))
                self.assertEqual((c.left, c.right), (low, high))
                self.assertEqual((c.determinant, gcd(c.a, c.b), gcd(c.c, c.d)), (1, 1, 1))
                self.assertTrue(max(c.b, c.d) <= tick < c.b + c.d)
                self.assertEqual((stride_sign(figure, c.left), stride_sign(figure, c.right)), (1, -1))
                self.assertEqual(c.width, Q(1, c.b * c.d))
                self.assertEqual(c.dyadic_width, Q(1, 2**len(word)))
                self.assertEqual(c != prior.rate_cell, tick == prior.next_refinement)
                if c != prior.rate_cell:
                    self.assertEqual(receiver.word, prior.word + str(bit))
                else:
                    with self.assertRaises(ValueError):
                        prior.observe(1 - bit)
                report = receiver.digit_record()
                self.assertEqual(CarryReceiver.from_completed(tick, report.completed), receiver)
            self.assertEqual((low, high), survivors(figure, 200))

    def test_endpoints_and_first_exposure(self):
        receiver = CarryReceiver()
        first = {}
        for tick, (_, bit) in enumerate(walk_ticks(Q(3, 2), 53), 1):
            receiver = receiver.observe(bit)
            c = receiver.rate_cell
            for candidate in (Q(3, 5), Q(7, 12), Q(0), Q(1)):
                if not c.left <= candidate <= c.right:
                    first.setdefault((candidate, "closed"), tick)
                if not c.left <= candidate < c.right:
                    first.setdefault((candidate, "floor"), tick)
            if tick == 5:
                self.assertEqual((c.right, 5 * Q(3, 5) - 2), (Q(3, 5), 1))
            if tick == 12:
                self.assertEqual((c.left, c.right, receiver.word), (Q(7, 12), Q(3, 5), "10011"))
            if tick == 53:
                self.assertEqual((c.left, c.right, receiver.word), (Q(31, 53), Q(24, 41), "100110001"))
                self.assertEqual(53 * Q(7, 12) - 31, -Q(1, 12))
        self.assertEqual([first[Q(3, 5), k] for k in ("floor", "closed")], [5, 17])
        self.assertEqual(first[Q(7, 12), "closed"], 53)
        self.assertEqual((first[Q(0), "closed"], first[Q(1), "closed"]), (2, 3))

    def test_all_cells_at_a_common_time_and_both_next_directions(self):
        states = [CarryReceiver()]
        for tick in range(1, 26):
            new = []
            for state in states:
                c = state.rate_cell
                if state.next_refinement == tick:
                    for bit in (0, 1):
                        child = state.observe(bit)
                        witness = child.rate_cell.mediant
                        bits = list(slope_bits(witness, tick))
                        self.assertEqual(bits[-1], bit)
                        self.assertEqual(bits[:-1], list(slope_bits(c.left, tick - 1)))
                        new.append(child)
                else:
                    new.append(state.observe(list(slope_bits(c.left, tick))[-1]))
            states = new
            self.assertEqual(len({s.digit_record().completed for s in states}), len(states))
            for state in states:
                self.assertEqual(CarryReceiver.from_completed(tick, state.digit_record().completed), state)

    def test_rational_tie_and_sustained_runs(self):
        receiver = CarryReceiver()
        self.assertEqual((receiver.word, receiver.next_refinement), ("", 2))
        self.assertEqual(CarryReceiver.from_completed(0, ()), receiver)
        with self.assertRaises(ValueError):
            CarryReceiver.from_completed(2.5, (1,))
        with self.assertRaises(ValueError):
            receiver.observe(1)
        with self.assertRaises(ValueError):
            CarryReceiver.from_completed(1, (1,))
        with self.assertRaises(ValueError):
            CarryReceiver.from_completed(16, (1, 1, 2, 2))
        with self.assertRaises(ValueError):
            CarryReceiver.from_completed(3, (0,))
        for slope in (Q(0), Q(1, 5000), Q(4999, 5000), Q(1, 2), Q(3, 5)):
            receiver = CarryReceiver()
            for tick, bit in enumerate(slope_bits(slope, 1000), 1):
                receiver = receiver.observe(bit)
                self.assertTrue(receiver.rate_cell.left <= slope < receiver.rate_cell.right)
                if tick == slope.denominator and slope:
                    self.assertEqual(receiver.rate_cell.left, slope)
            self.assertEqual(CarryReceiver.from_completed(1000, receiver.digit_record().completed), receiver)
            if slope == Q(1, 2):
                self.assertEqual(receiver.digit_record().completed, (1, 1))
                self.assertEqual(receiver.rate_cell.left, slope)

    def test_digit_closures_at_convergent_denominator_sums(self):
        for figure in (Q(3, 2), Q(5, 4), Q(4, 3), Q(7, 4), Q(9, 8), Q(11, 8)):
            receiver, issued = CarryReceiver(), []
            for tick, (_, bit) in enumerate(walk_ticks(figure, 700), 1):
                receiver = receiver.observe(bit)
                closed = receiver.digit_record().completed
                if len(closed) > len(issued):
                    current = cf_value(closed)
                    previous = cf_value(closed[:-1])
                    self.assertEqual(tick, current.denominator + previous.denominator)
                    issued.append(closed[-1])
            expected, _ = counted_fits(figure, len(issued))
            self.assertEqual(issued, expected)

    def test_digit_events_and_an_omission_at_the_same_physical_tick(self):
        def stream(figure, horizon):
            return (b for _, b in walk_ticks(figure, horizon))

        events = list(digit_arrivals(stream(Q(3, 2), 53)))
        self.assertEqual([(t, a) for t, _, a in events if a is not None],
                         [(2, 1), (3, 1), (7, 2), (17, 2), (53, 3)])
        self.assertEqual(sum(letter is not None for _, letter, _ in events), 9)
        self.assertEqual(events[3], (4, None, None))
        partial, next_events = [], []
        for figure in (Q(55, 32), Q(39, 32)):
            bits = list(stream(figure, 14))
            r = CarryReceiver()
            for bit in bits[:-1]:
                r = r.observe(bit)
            d = r.digit_record()
            partial.append((r.ticks, d.depth, len(d.completed), d.completed[-1], d.side, d.run))
            next_events.append((d.completed, r.word, r.next_refinement, bits[-1],
                                list(digit_arrivals(bits))[-1]))
            self.assertEqual(CarryReceiver.from_completed(13, d.completed).observe(bits[-1]),
                             r.observe(bits[-1]))
        self.assertEqual(partial, [(13, 5, 3, 1, "1", 1)] * 2)
        self.assertEqual(next_events, [((1, 3, 1), "11101", 14, 0, (14, 0, 1)),
                                       ((3, 1, 1), "00101", 18, 0, (14, None, None))])

    def test_first_separators_and_initial_convergents(self):
        grid = {Q(p, q) for q in range(1, 13) for p in range(q + 1)} | {Q(-1, 8), Q(9, 8)}
        for figure in (Q(3, 2), Q(5, 4), Q(7, 4), Q(11, 8), Q(31, 16), Q(33, 32)):
            counts, total = [], 0
            for _, bit in walk_ticks(figure, 180):
                total += bit
                counts.append(total)
            for rho in grid:
                least = simplest_between(figure, rho).denominator
                first = next((n for n, c in enumerate(counts, 1) if not 0 <= n*rho-c <= 1), None)
                self.assertEqual(first, least if least <= len(counts) else None)
            digits, _ = counted_fits(figure, 4)
            for i in range(4):
                older, newer = cf_value(digits[:i]), cf_value(digits[:i + 1])
                self.assertEqual(simplest_between(figure, older).denominator,
                                 older.denominator + newer.denominator)
        # Irrationality cannot be dropped from strict separation.
        self.assertEqual(list(slope_bits(Q(1, 2), 2)), [0, 1])
        self.assertLess(2 * Q(0) - 1, 0)
        self.assertFalse(any(0 < Q(p, q) < Q(1, 2) for q in (1, 2) for p in range(q + 1)))

    def test_return_times_of_the_reversed_smaller_walk(self):
        for figure in (Q(3, 2), Q(5, 4), Q(4, 3), Q(7, 4), Q(9, 8), Q(11, 8)):
            times, points = [0], [Q(1)]
            digit = counted_fits(figure, 1)[0][0]
            for t, (x, carry) in enumerate(walk_ticks(figure, 200), 1):
                self.assertEqual(bool(carry), x < figure)
                if carry:
                    times.append(t)
                    points.append(x)
                    self.assertIn(times[-1] - times[-2], (digit, digit + 1))
            self.assertEqual(points, smaller_walk_backwards(figure, len(times)))
            if figure == Q(3, 2):
                self.assertEqual(times[:8], [0, 2, 4, 6, 7, 9, 11, 12])


if __name__ == "__main__":
    unittest.main()
