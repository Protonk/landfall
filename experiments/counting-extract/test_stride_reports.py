from fractions import Fraction as Q
from itertools import product
import unittest

from stride_reports import (cell_diagnostic, cell_report, exact_verdict, measurements,
                            native_address, register_report)
from carry_clock import FACTOR, walk
from rational_fit import MidpointFit, Reading, first_release
from refinement import P0, P1


INSERTED = tuple(sorted((*P1, Q(9, 8))))


class StrideReports(unittest.TestCase):
    def test_matched_gate_and_opposite_scores(self):
        original, inserted = MidpointFit(P1), MidpointFit(INSERTED)
        for depth in range(6):
            for bits in product("01", repeat=depth):
                for horizon in (0, 3, 12):
                    a = first_release(original, bits, horizon)
                    b = first_release(inserted, bits, horizon)
                    if a is None:
                        self.assertIsNone(b)
                    else:
                        self.assertEqual(a.horizon, b.horizon)
                        self.assertEqual(a.measured().minus(b.measured()).power, 1)
        self.assertIsNone(first_release(original, "001", 3))
        self.assertIsNone(first_release(inserted, "001", 3))
        bad = register_report(measurements(P1, 2))
        good = register_report(measurements(INSERTED, 2))
        self.assertEqual(bad[0], good[0])
        self.assertEqual(bad[1], (1, 25, 16, 4))
        self.assertEqual(good[1], (1, 6561, 4096, 4))
        self.assertEqual((exact_verdict(bad), exact_verdict(good)), ("unequal", "equal"))

    def test_finite_pass_then_failure_on_one_partition(self):
        longer = register_report(measurements(INSERTED, 3))
        self.assertEqual(longer[:2], register_report(measurements(INSERTED, 2)))
        self.assertEqual(exact_verdict(longer), "unequal")
        self.assertEqual(exact_verdict(register_report(measurements(P0, 2))), "unequal")
        # The independent physical endpoint is a verifier's control. A native
        # tape spelling the third arrival hits the old gate on its FIRST bit.
        x = walk(FACTOR, 3)[0][-1]
        self.assertEqual(native_address(x), "1011")
        self.assertEqual(first_release(MidpointFit(INSERTED), "1011", 3).last.x, Q(3, 2))

    def test_payload_semantics_and_whole_turn(self):
        # A different rational-log record, with independently changed scales.
        # Its first advance is log2(8/5), its second endpoint encodes (8/5)^2/2.
        first, second = Q(8, 5)**3, (Q(8, 5)**2 / 2)**7
        rows = [(0, first.numerator, first.denominator, 3),
                (1, second.numerator, second.denominator, 7)]
        self.assertEqual(exact_verdict(rows), "equal")
        rows[1] = (0, *rows[1][1:])
        self.assertEqual(exact_verdict(rows), "unequal")
        # The lift at one turn and the lift at zero have identical phase words.
        self.assertEqual(exact_verdict([(0, 1, 1, 1), (0, 2, 1, 1)]), "unequal")

    def test_cell_indices_certified_by_rational_powers(self):
        for partition in (P0, P1, INSERTED):
            samples = tuple(measurements(partition, 5))
            exact = register_report(samples)
            for depth in (0, 3, 9):
                p, cells = cell_report(samples, depth)
                self.assertEqual(len(cells), len(exact))
                for (c, num, den, scale), (carry, j) in zip(exact, cells):
                    self.assertEqual(c, carry)
                    power = Q(num, den) ** (1 << p)
                    self.assertLessEqual(Q(2)**(j * scale), power)
                    self.assertLess(power, Q(2)**((j + 1) * scale))
        for j in (-9, -1, 0, 1, 8):
            edge = Reading(Q(2)**j, 8)
            self.assertEqual(edge.lifted_cell(3), j)
            self.assertEqual(int(edge.word(3), 2), j % 8)

    def test_finite_precision_changes_what_is_certified(self):
        original = tuple(measurements(P1, 2))
        inserted = tuple(measurements(INSERTED, 2))
        coarse = cell_report(original, 3)
        self.assertEqual(coarse, cell_report(inserted, 3))
        self.assertEqual(coarse, (3, ((0, 4), (1, 1))))
        self.assertEqual(cell_diagnostic(coarse).verdict, "unresolved")
        fine = cell_diagnostic(cell_report(original, 9))
        self.assertEqual((fine.variance_of_lower_edges, fine.width, fine.verdict),
                         (Q(1, 65536), Q(1, 512), "unequal"))
        self.assertEqual(cell_diagnostic(cell_report(inserted, 9)).verdict, "unresolved")
        self.assertEqual(cell_diagnostic(cell_report(original[:1], 0)).verdict, "equal")

    def test_arbitrary_window_with_known_rational_strides(self):
        # A second producer with rational lifts. Compare the receiver's
        # rational certificate to the exact variance, without square roots.
        positions, carries, _ = walk(FACTOR, 8)
        lifts = [x - 1 for x in positions]  # the existing affine competitor
        for n in range(2, 9):
            strides = [lifts[k+1] - lifts[k] + carries[k] for k in range(n)]
            mean = sum(strides) / n
            variance = sum((s - mean)**2 for s in strides) / n
            for p in range(7):
                cells = [(c, int(f * (1 << p))) for c, f in zip(carries[:n], lifts[1:])]
                diagnostic = cell_diagnostic((p, cells))
                approx, width = diagnostic.variance_of_lower_edges, diagnostic.width
                excess = variance + approx - width**2
                self.assertTrue(excess <= 0 or excess**2 <= 4 * variance * approx)
                if diagnostic.verdict == "unequal":
                    self.assertGreater(variance, 0)

    def test_wire_domain(self):
        for bad in ([], [(0, 1, 0, 1)], [(1, 1, 1, 0)], [(2, 1, 1, 1)],
                    [(0, 1.0, 1, 1)]):
            with self.assertRaises(ValueError):
                exact_verdict(bad)
        for bad in ((-1, [(0, 0)]), (1, []), (1, [(3, 0)]), (1, [(0, Q(1, 2))])):
            with self.assertRaises(ValueError):
                cell_diagnostic(bad)
        with self.assertRaises(ValueError):
            register_report(measurements(P1, 0))
        for x in (Q(2), Q(4, 3), Q(1, 2)):
            with self.assertRaises(ValueError):
                native_address(x)


if __name__ == "__main__":
    unittest.main()
