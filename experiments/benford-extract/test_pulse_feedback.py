import unittest
from fractions import Fraction as Q

from pulse_feedback import (execute_motion, knots, measured_peg, prepare,
                            rational_knot, run, score, select_correction)
from rational_fit import Cursor, MidpointFit, Reading
from refined_travel import finish_travel
from refinement import P1, Piece, add_lengths, issue_01


class ReportProtocol(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.issue = issue_01()
        cls.piece = cls.issue.piece

    def test_measured_peg_and_clearance(self):
        peg, ratio = measured_peg(self.piece)
        self.assertEqual((peg, ratio), (Reading(Q(81, 16), 4), Q(3, 2)))
        for k in range(11):
            plan = prepare(self.piece, k)
            h = plan.feedback_depth
            self.assertEqual(plan.target_word, peg.word(k))
            self.assertEqual(plan.clearance_word, peg.word(h))
            self.assertEqual(plan.clearance_word[k:], "0"*(h-k-1) + "1")
            lower_address = int(plan.target_word or "0", 2) << (h-k)
            self.assertEqual(int(plan.clearance_word, 2), lower_address + 1)
        with self.assertRaisesRegex(ValueError, "lower cell edge"):
            prepare(Piece(Reading(Q(1), 4), 3), 1)

    def test_rational_knots_require_distinct_adjustments(self):
        peg, _ = measured_peg(self.piece)
        previous = None
        for n in range(20):
            t = rational_knot(n)
            arrival = execute_motion(self.piece, knots(t))
            # Independent encoding of the sole traversed cell's right increment.
            share = Q(1, 4) / (Q(3, 2) - t)
            right = Reading((Q(3, 2)/t)**share.numerator, share.denominator)
            self.assertEqual(arrival.minus(add_lengths(self.piece.length, right)).power, 1)
            required = peg.minus(arrival)
            if previous is not None:
                self.assertGreater(required.minus(previous).power, 1)
            previous = required
        final = peg.minus(execute_motion(self.piece, knots(Q(5, 4))))
        self.assertEqual(final.at_scale(4), Q(625, 576))
        self.assertGreater(final.minus(previous).power, 1)

    def test_exact_records_and_one_report(self):
        plan = prepare(self.piece, 1)
        corrections = []
        for t in (rational_knot(0), rational_knot(1), Q(5, 4)):
            flight = run(plan, knots(t))
            _, _, exact = finish_travel(MidpointFit(knots(t)), Cursor(Q(5, 4), self.piece.length),
                                        Q(3, 2), plan.peg)
            self.assertTrue(score(add_lengths(flight.arrival, exact), plan).contact)
            self.assertEqual(flight.report, "0000")
            self.assertEqual(flight.correction, select_correction("0000"))
            corrections.append(exact)
        self.assertTrue(all(a.minus(b).power != 1 for a, b in zip(corrections, corrections[1:])))

    def test_bracketing_formula_on_a_subdivided_right_motion(self):
        x, parent = Q(5, 4), Q(3, 2)
        for count in range(2, 8):
            for t in (rational_knot(count), x):
                right_knots = {x + (parent-x)*i/count for i in range(1, count)}
                vertices = tuple(sorted(set(knots(t)) | right_knots))
                a = max(v for v in vertices if v <= x)
                b = min(v for v in vertices if x <= v)
                share = (x-a)/(b-a) if a < b else Q(0)
                covered = Reading((b/a)**share.numerator, share.denominator)
                right = Reading(parent/a, 1).minus(covered)
                actual = execute_motion(self.piece, vertices)
                self.assertEqual(actual.minus(add_lengths(self.piece.length, right)).power, 1)

    def test_open_loop_five_and_six(self):
        self.assertGreater(54**64, 2**71 * 25**64)
        self.assertLess(3**128, 2**203)
        self.assertGreater(25**32, 2 * 24**32)
        five, six = prepare(self.piece, 5), prepare(self.piece, 6)
        forward = Reading(Q(2), 128)
        for n in range(8):
            arrival = execute_motion(self.piece, knots(rational_knot(n)))
            self.assertEqual(score(add_lengths(arrival, forward), five).word, "10010")
        coarse = execute_motion(self.piece, knots(Q(1)))
        inserted = execute_motion(self.piece, knots(Q(5, 4)))
        self.assertEqual(score(add_lengths(inserted, forward), five).word, "10010")
        self.assertTrue(score(coarse, five).contact)
        overshoot = score(add_lengths(coarse, forward), five)
        self.assertFalse(overshoot.contact)
        self.assertFalse(overshoot.at_or_below)
        for shift in (Reading(Q(1), 1), forward, add_lengths(forward, Reading(Q(2), 1))):
            self.assertNotEqual(score(add_lengths(coarse, shift), six).word,
                                score(add_lengths(inserted, shift), six).word)

    def test_finite_deadlines_and_schedule(self):
        for k in (0, 1, 5, 6, 8):
            plan = prepare(self.piece, k)
            for vertices in (knots(Q(1)), knots(rational_knot(1)), knots(rational_knot(4)), P1):
                flight = run(plan, vertices)
                h = plan.feedback_depth
                gap = plan.peg.minus(flight.arrival)
                self.assertEqual(flight.report, gap.word(h))
                self.assertEqual(len(flight.report), h)
                residual = plan.peg.minus(flight.position)
                self.assertGreaterEqual(residual.power, 1)
                self.assertLess(residual.minus(Reading(Q(2), 1 << h)).power, 1)
                self.assertTrue(flight.scored.at_or_below and flight.scored.word_agrees)
                self.assertEqual(flight.correction, select_correction(flight.report))
                self.assertIs(flight.plan.piece, self.piece)
        plan = prepare(self.piece, 6)
        early, late = run(plan, P1, score_before=True), run(plan, P1)
        self.assertEqual((early.scored.word, late.scored.word), ("100011", "100101"))
        self.assertEqual((early.report, early.correction, early.position),
                         (late.report, late.correction, late.position))
        self.assertFalse(late.scored.contact)
        self.assertEqual(self.piece.length.word(4), "0100")

    def test_boundary_control(self):
        edge = Reading(Q(2), 2)
        self.assertEqual(edge.word(1), "1")
        for h in range(2, 11):
            near = edge.minus(Reading(Q(2), 1 << h))
            self.assertEqual(near.word(1), "0")


if __name__ == "__main__":
    unittest.main()
