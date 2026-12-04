"""Checks of the carry-only receiver and of the permission to emit a rate digit."""

from fractions import Fraction as Q
import unittest

from carry_bracket import CarryReceiver, counted_fits, descend, survivors, walk_ticks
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
            receiver.observe(1)
        with self.assertRaises(ValueError):
            CarryReceiver.from_completed(1, (1,))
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


if __name__ == "__main__":
    unittest.main()
