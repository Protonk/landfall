"""Exact checks on the records before and after the later request."""

from dataclasses import replace
from fractions import Fraction as Q
import unittest

from rational_fit import Cursor, MidpointFit, Reading
from refinement import (P0, P1, NativeCertificate, add_lengths, correct_midpoint,
                        insert_released_midpoint, issue_01, recover_cell_ratio, registered_bit)


class AfterRelease(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.issued = issue_01()
        cls.update = insert_released_midpoint(cls.issued, P1, 4)
        cls.native4 = cls.issued.native.extend(4)

    def test_issued_and_transported_registers(self):
        old, new = self.issued, self.update
        self.assertIs(new.issued, old)
        self.assertIs(new.corrected.original, old.piece)
        self.assertEqual((old.knots.first, old.knots.last, old.knots.horizon),
                         (Cursor(Q(1), Reading(Q(25, 24), 4)),
                          Cursor(Q(5, 4), Reading(Q(75, 32), 4)), 3))
        self.assertEqual(old.piece.length, Reading(Q(9, 4), 4))
        self.assertEqual(new.corrected.correction, Reading(Q(625, 576), 4))
        self.assertEqual(new.corrected.total, Reading(Q(625, 256), 4))
        self.assertEqual(new.bias_change, Reading(Q(243, 250), 4))
        self.assertEqual(new.new_root, Reading(Q(81, 80), 4))
        self.assertEqual(new.new_endpoint, Reading(Q(10125, 4096), 4))
        self.assertEqual(new.new_endpoint.minus(new.new_root), new.corrected.total)
        self.assertEqual(new.observed_word, "0101")
        named_native = Reading(old.native.last / old.native.first, 1)
        self.assertEqual(named_native.minus(old.piece.length), new.corrected.correction)
        # Independent execution of the specified register transition as a verifier.
        fine = MidpointFit(P1)
        self.assertEqual(fine.root.reading, new.new_root)
        self.assertEqual(fine.move(fine.root, old.knots.last.x-old.knots.first.x).reading,
                         new.new_endpoint)
        mixed = new.new_endpoint.minus(old.knots.first.reading)
        self.assertEqual((mixed.power, mixed.word(3), mixed.word(4)),
                         (Q(1215, 512), "010", "0100"))

    def test_old_bias_on_every_refined_probe(self):
        old = self.issued
        fine = MidpointFit(P1)
        for root, tolerance_factor in ((old.knots.first, Q(25, 24)), (fine.root, Q(81, 80))):
            cursor = root
            worst = Q(1)
            for a, b in fine.cells:
                half = (b-a)/2
                for u, v in ((0, 0), (0, 1), (1, 0), (1, 1)):
                    probe = fine.move(fine.move(cursor, half*u), half*v)
                    error = probe.reading.at_scale(4) / probe.x**4
                    worst = max(worst, error, 1/error)
                cursor = probe  # actual 11 exit
            self.assertEqual(worst, tolerance_factor)
        fixed_bias_end = add_lengths(old.knots.last.reading, self.update.corrected.correction)
        self.assertEqual(fixed_bias_end, Reading(Q(15625, 6144), 4))
        self.assertEqual(fixed_bias_end, fine.move(old.knots.first, Q(1, 4)).reading)
        self.assertEqual(fixed_bias_end.minus(old.knots.first.reading), self.update.corrected.total)
        self.assertGreater(old.knots.first.reading.power, fine.root.reading.power)

    def test_native_extension_justifies_same_target(self):
        old, new = self.issued.native, self.native4
        self.assertEqual((old.word, old.remainder), ("010", Q(390625, 262144)))
        self.assertTrue(new.extends(old))
        self.assertEqual((new.word, new.remainder), ("0101", old.remainder**2 / 2))
        self.assertTrue(new.extend(6).extends(old))
        self.assertEqual(old.extend(6), new.extend(6))
        self.assertFalse(replace(new, word="0100").extends(old))
        self.assertFalse(replace(new, remainder=Q(1)).extends(old))
        with self.assertRaises(ValueError):
            NativeCertificate.certify(old.first, old.last, replace(self.issued.piece, horizon=4))
        other = NativeCertificate.certify(1, Q(6, 5), self.issued.piece).extend(4)
        self.assertTrue(other.valid() and other.word.startswith(old.word))
        self.assertEqual(other.word, "0100")
        self.assertFalse(other.extends(old))
        # Matching ratios and words still refer to different physical endpoints.
        translated = NativeCertificate.certify(Q(6, 5), Q(3, 2), self.issued.piece).extend(4)
        self.assertEqual((translated.word, translated.remainder), (new.word, new.remainder))
        self.assertFalse(translated.extends(old))

    def test_later_observations_and_join(self):
        for length, fourth, doubled, peg in ((self.issued.piece.length, "0100", "100", "0"),
                                             (self.update.corrected.total, "0101", "101", "1")):
            self.assertEqual((length.word(3), length.word(4)), ("010", fourth))
            two_copies = add_lengths(length, length)  # grant duplication for this control
            self.assertEqual((two_copies.word(2), two_copies.word(3)), ("10", doubled))
            self.assertEqual(registered_bit(length, 3), peg)
        self.assertEqual(self.update.observed_word, self.native4.word)
        self.assertEqual(self.issued.piece.promised_word(), self.issued.native.word)

    def test_nested_root_readings_and_right_half(self):
        def relative(vertices, x):
            fit = MidpointFit(vertices)
            return fit.move(fit.root, x-1).reading.minus(fit.root.reading)

        x = Q(5, 4)
        partial = (Q(1), Q(9, 8), Q(3, 2), Q(2))
        inserted = tuple(sorted(set(partial) | set(P1)))
        later = tuple(sorted(set(inserted) | {Q(19, 16)}))
        readings = [relative(p, x) for p in (P0, partial, inserted, later)]
        self.assertEqual([r.word(3) for r in readings], ["010"]*4)
        self.assertGreater(readings[1].minus(readings[0]).power, 1)
        self.assertGreater(readings[2].minus(readings[1]).power, 1)
        for r in readings[2:]:
            self.assertEqual(r.minus(self.update.corrected.total).power, 1)
        b = Q(3, 2)
        coarse_right = relative(P0, b).minus(self.issued.piece.length)
        fine_right = relative(P1, b).minus(self.update.corrected.total)
        self.assertEqual(coarse_right, self.issued.piece.length)
        self.assertEqual(fine_right.at_scale(4), Q(6, 5)**4)
        self.assertLess(fine_right.minus(coarse_right).power, 1)

    def test_cell_ratio_recovery_and_rejected_updates(self):
        piece = self.issued.piece
        self.assertEqual(recover_cell_ratio(piece), Q(3, 2))
        self.assertEqual(correct_midpoint(piece, recover_cell_ratio(piece)), self.update.corrected)
        with self.assertRaises(ValueError):
            recover_cell_ratio(replace(piece, length=Reading(Q(5, 2), 4)))
        with self.assertRaises(ValueError):
            insert_released_midpoint(self.issued, P0, 4)
        with self.assertRaises(ValueError):
            insert_released_midpoint(self.issued, (Q(1), Q(5, 4), Q(2)), 4)
        with self.assertRaises(ValueError):
            correct_midpoint(self.issued.piece, Q(7, 4))
        old = self.issued.knots
        mixed = replace(old, last=replace(old.last, reading=self.update.new_endpoint))
        with self.assertRaises(ValueError):
            insert_released_midpoint(replace(self.issued, knots=mixed), P1, 4)


if __name__ == "__main__":
    unittest.main()
