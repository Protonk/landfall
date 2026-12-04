"""Exact controls for change evaluation, including substitution on live continuations."""

from fractions import Fraction as F
from itertools import product
import unittest

from carry_bracket import CarryReceiver, walk_ticks
from change_evaluation import DigitAction, OpenEvaluation, evaluate_carries
from farey_dyadic import cell, cf_value, minkowski, minkowski_from, word_from_blocks


def compositions(n):
    if n == 0:
        yield ()
    for first in range(1, n + 1):
        for rest in compositions(n - first):
            yield (first,) + rest


def continuant(digits, tail):
    a, b, c, d = 1, 0, 0, 1
    for digit in digits:
        a, b, c, d = b, a + digit*b, d, c + digit*d
    return (a*tail + b) / (c*tail + d)


class ChangeEvaluation(unittest.TestCase):
    def test_independent_blocks_and_two_coordinate_actions(self):
        for duration in range(9):
            seen = set()
            for ds in compositions(duration):
                action = DigitAction.from_digits(ds)
                self.assertNotIn(action, seen)
                seen.add(action)
                self.assertEqual((action.total, action.duration, action.sign),
                                 (minkowski_from(ds), duration, (-1)**len(ds)))
                if ds:
                    self.assertEqual(action.total.denominator, 1 << (duration - 1))
                for cut in range(len(ds) + 1):
                    prefix = DigitAction.from_digits(ds[:cut])
                    suffix = DigitAction.from_digits(ds[cut:])
                    self.assertEqual(prefix.compose(suffix), action)
                for x in (F(0), F(1), F(1, 2), F(2, 5)):
                    self.assertEqual(minkowski(continuant(ds, x)), action.apply(minkowski(x)))
                word = word_from_blocks(ds, 1)
                c = cell(word)
                self.assertEqual(c.n, duration)
                self.assertEqual(sorted((action.apply(0), action.apply(1))),
                                 [c.dyadic_left, c.dyadic_right])
                self.assertEqual(sorted((continuant(ds, F(0)), continuant(ds, F(1)))),
                                 [c.left, c.right])
        for u, v, w in product(((), (1,), (2,), (1, 2), (3, 2)), repeat=3):
            p, q, r = map(DigitAction.from_digits, (u, v, w))
            self.assertEqual(p.compose(q).compose(r), p.compose(q.compose(r)))

    def test_equal_terminal_points_different_continuation_in_both_geometries(self):
        p, q = (DigitAction.from_digits(ds) for ds in ((2,), (1, 1)))
        self.assertEqual((p.total, p.duration, p.sign), (F(1, 2), 2, -1))
        self.assertEqual((q.total, q.duration, q.sign), (F(1, 2), 2, 1))
        self.assertEqual((p.apply(1), q.apply(1)), (F(1, 4), F(3, 4)))
        self.assertEqual((cf_value((2, 2)), cf_value((1, 1, 2))), (F(2, 5), F(3, 5)))
        self.assertEqual((p.compose(p).total, q.compose(p).total), (F(3, 8), F(5, 8)))
        for factor, closed, later in ((F(4, 3), 1, F(3, 8)), (F(3, 2), 2, F(5, 8))):
            events = list(evaluate_carries(c for _, c in walk_ticks(factor, 7)))
            at_three = events[2][3]
            self.assertEqual((at_three.action.total, at_three.action.duration, at_three.depth),
                             (F(1, 2), 2, 2))
            self.assertEqual(sum(d is not None for _, _, d, _ in events[:3]), closed)
            self.assertEqual((events[6][2], events[6][3].action.total), (2, later))

    def test_substitution_for_a_fixed_output_precision(self):
        p, q = DigitAction.digit(3), DigitAction.digit(4)
        for action in (p, q):
            # An affine map attains both endpoints on [0,1].
            self.assertEqual((2 * action.apply(0) // 1, 2 * action.apply(1) // 1), (0, 0))
        self.assertEqual((4 * p.total // 1, 4 * q.total // 1), (1, 0))

    def test_cutting_a_live_run_is_a_different_operation(self):
        # Two resolved ones on one tape leave the second digit open. Independently interpreting
        # each one from the root instead supplies two completed copies of digit 1.
        events = list(evaluate_carries(c for _, c in walk_ticks(F(7, 4), 3)))
        live = events[-1][3]
        separate = DigitAction.digit(1).compose(DigitAction.digit(1))
        self.assertEqual([b for _, b, _, _ in events if b is not None], [1, 1])
        self.assertEqual((live.action.total, live.enclosure), (1, (F(3, 4), 1)))
        self.assertEqual((separate.apply(0), separate.apply(1)), (F(1, 2), F(3, 4)))

    def test_summary_from_public_tick_matches_every_carry_and_exact_cell(self):
        for m in (F(3, 2), F(5, 4), F(4, 3), F(7, 4), F(9, 8), F(11, 8),
                  F(17, 16), F(31, 16), F(33, 32)):
            bits = [b for _, b in walk_ticks(m, 210)]
            receiver, issued, previous = CarryReceiver(), [], OpenEvaluation.from_report(0, ())
            for (n, letter, digit, state), bit in zip(evaluate_carries(bits), bits):
                receiver = receiver.observe(bit)
                if digit is not None:
                    issued.append(digit)
                    self.assertEqual(state.action.total - previous.action.total,
                                     F(previous.action.sign, 1 << previous.depth))
                else:
                    self.assertEqual(state.action, previous.action)
                self.assertEqual(state.depth - previous.depth, int(letter is not None))
                self.assertEqual(state, OpenEvaluation.from_report(n, issued))
                c = receiver.rate_cell
                self.assertEqual(state.enclosure, (c.dyadic_left, c.dyadic_right))
                previous = state

    def test_no_letter_expansion_in_report_evaluation(self):
        horizon = 10**12
        root_run = OpenEvaluation.from_report(horizon, ())
        self.assertEqual((root_run.depth, root_run.action), (horizon - 1, DigitAction()))
        after_turn = OpenEvaluation.from_report(horizon, (2,))
        self.assertEqual((after_turn.depth, after_turn.action.total), (2 + (horizon - 3)//2, F(1, 2)))
        long_digit = OpenEvaluation.from_report(horizon + 1, (horizon,))
        self.assertEqual((long_digit.depth, long_digit.action.origin_units, long_digit.action.sign),
                         (horizon, 2, -1))
        with self.assertRaises(ValueError):
            OpenEvaluation.from_report(horizon, (horizon,))
        with self.assertRaises(ValueError):
            DigitAction.digit(0)
        with self.assertRaises(ValueError):
            DigitAction(2, 1, 0)

    def test_a_different_weight_on_the_same_changes(self):
        def action(digits, r, tail):
            for a in reversed(digits):
                tail = r**(a - 1) - r**a * tail
            return tail

        for r in (F(1, 2), F(1, 3)):
            for ds in compositions(7):
                word = word_from_blocks(ds, 1)
                last = int(word[-1])
                states = sum((1-r)*int(b)*r**i for i, b in enumerate(word)) + last*r**len(word)
                self.assertEqual(action(ds, r, F(0)), states)
                for cut in range(len(ds) + 1):
                    self.assertEqual(action(ds[:cut], r, action(ds[cut:], r, F(2, 5))),
                                     action(ds, r, F(2, 5)))
        self.assertEqual((action((2,), F(1, 3), 0), action((1, 1), F(1, 3), 0)),
                         (F(1, 3), F(2, 3)))


if __name__ == "__main__":
    unittest.main()
