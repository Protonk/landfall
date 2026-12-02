import unittest
from fractions import Fraction as Q

from contact_interfaces import (MID, PARENT, calibrate_finite_family, decode,
                                encode_bracket, frame, performed_motion, read_frame,
                                same_value, sweep_verdicts, symbolic_trip, zero_prefix_witness)
from pulse_feedback import execute_motion, knots, measured_peg, select_correction
from rational_fit import Reading
from refinement import add_lengths, issue_01


class ExactContactInterfaces(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.piece = issue_01().piece
        cls.peg, _ = measured_peg(cls.piece)
        cls.delta = decode(encode_bracket(MID, MID))

    def test_frame_stops_at_its_own_end(self):
        for n in [*range(256), 2**257 + 3]:
            self.assertEqual(read_frame(frame(n) + "101"), (n, "101"))
        for incomplete in ("", "1", "11", "111", "12", "x"):
            with self.assertRaises(ValueError):
                read_frame(incomplete)
        for invalid in (frame(0), encode_bracket(MID, MID) + "0",
                        encode_bracket(Q(1), Q(9, 8))):
            with self.assertRaises(ValueError):
                decode(invalid)
        self.assertEqual(read_frame(encode_bracket(MID, MID)), (1224, ""))

    def test_symbolic_motion_on_the_actual_issue(self):
        for j in range(32, 41):
            t = Q(j, 32)
            trip = symbolic_trip(self.piece, knots(t))
            self.assertIs(trip.piece, self.piece)
            self.assertEqual(trip.arrival, execute_motion(self.piece, knots(t)))
            self.assertTrue(same_value(trip.correction, self.peg.minus(trip.arrival)))
            self.assertTrue(same_value(self.peg.minus(decode(trip.wire)), trip.arrival))
            self.assertTrue(same_value(trip.position, self.peg))
        self.assertEqual(self.delta, Reading(Q(25, 24), 2))
        self.assertEqual(self.piece.length.word(4), "0100")
        self.assertFalse(same_value(self.peg, add_lengths(self.peg, Reading(Q(2), 1))))

    def test_bracket_can_forget_a_traversed_vertex(self):
        base = (Q(1), Q(9, 8), Q(11, 8), PARENT, Q(2))
        refined = tuple(sorted((*base, Q(23, 16))))
        one, two = (symbolic_trip(self.piece, vs) for vs in (base, refined))
        self.assertEqual(one.wire, two.wire)
        self.assertEqual(one.correction, two.correction)
        self.assertTrue(same_value(one.arrival, two.arrival))
        self.assertTrue(same_value(two.position, self.peg))

    def test_message_from_a_different_execution(self):
        coarse, inserted = (symbolic_trip(self.piece, knots(t)) for t in (Q(1), MID))
        for arrival, wrong_wire in ((coarse.arrival, inserted.wire),
                                    (inserted.arrival, coarse.wire)):
            self.assertFalse(same_value(add_lengths(arrival, decode(wrong_wire)), self.peg))

    def test_fixed_sweep_scores_different_events(self):
        for t in (Q(1), Q(9, 8), MID):
            trip = symbolic_trip(self.piece, knots(t))
            self.assertEqual(same_value(trip.arrival, self.peg), t == 1)
            self.assertEqual(sweep_verdicts(trip.arrival, self.peg, self.delta), (True, t == MID))
            self.assertTrue(same_value(trip.position, self.peg))

    def test_finite_prefix_hides_a_positive_gap(self):
        origin, coarse_wire = performed_motion(self.piece, knots(Q(1)))
        zero = self.peg.minus(origin)
        for h in (0, 4, 6, 8):
            t, gap = zero_prefix_witness(self.piece, h)
            self.assertGreater(t, 1)
            self.assertLessEqual(t, MID)
            self.assertTrue(gap.power > 1 and zero.power == 1)
            self.assertEqual(gap.word(h), zero.word(h))
            trip = symbolic_trip(self.piece, knots(t))
            self.assertNotEqual(trip.wire, coarse_wire)
            self.assertTrue(same_value(trip.correction, gap))
        t, gap = zero_prefix_witness(self.piece, 8)
        self.assertEqual(t, Q(65, 64))
        power = t**32 / PARENT
        self.assertTrue(1 < power and power**256 < 2**62)
        self.assertTrue(same_value(gap, Reading(power, 62)))

    def test_known_bound_and_its_removal(self):
        legal = [Q(i, 16) for i in range(16, 21)]
        candidates = [decode(performed_motion(self.piece, knots(t))[1]) for t in legal]
        # Calibration can identify the same lifted correction at different scales.
        candidates.append(Reading(self.delta.power**2, 2*self.delta.scale))
        h, menu = calibrate_finite_family(candidates)
        self.assertEqual((h, len(menu)), (8, 5))
        for t in legal:
            g, _ = performed_motion(self.piece, knots(t))
            report = self.peg.minus(g).word(h)
            self.assertTrue(same_value(add_lengths(g, menu[report]), self.peg))
        t, gap = zero_prefix_witness(self.piece, h)
        self.assertNotIn(t, legal)
        self.assertFalse(same_value(menu[gap.word(h)], gap))
        with self.assertRaises(ValueError):
            calibrate_finite_family([Reading(Q(2), 1)])

    def test_finitely_many_dyadic_advances(self):
        trip = symbolic_trip(self.piece, knots(MID))
        bits = self.delta.word(10)
        position = trip.arrival
        for i, bit in enumerate(bits, start=1):
            if bit == "1":
                position = add_lengths(position, Reading(Q(2), 2**i))
            lower = select_correction(bits[:i])
            self.assertTrue(same_value(position, add_lengths(trip.arrival, lower)))
            self.assertGreater(self.peg.minus(position).power, 1)
        self.assertTrue(same_value(add_lengths(trip.arrival, self.delta), self.peg))


if __name__ == "__main__":
    unittest.main()
