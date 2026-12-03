"""Finite certificates from the issued motion and small exact source controls."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
import unittest

from issued_orbit import gap_certificate, inserted_run, sorted_endpoints, target_bracket
from contact_interfaces import sweep_verdicts
from rational_fit import Reading


class IssuedOrbit(unittest.TestCase):
    def test_neighbours_and_multiplicities(self):
        step = inserted_run()[0].length
        turn = 2**step.scale
        # Several prefixes have only two lengths. Check every edge including the wrap.
        for count in range(2, 101):
            with self.subTest(count=count):
                cert = gap_certificate(step, count)
                self.assertEqual((cert.step, cert.count), (step, count))
                a, b = cert.lower.as_integer_ratio()
                c, d = cert.upper.as_integer_ratio()
                self.assertEqual(cert.determinant, 1)
                self.assertLess(max(b, d), count)
                self.assertGreaterEqual(b + d, count)
                self.assertGreater(step.power**b, turn**a)
                self.assertLess(step.power**d, turn**c)
                points = sorted_endpoints(step, count)
                histogram = Counter()
                for (x, k), (y, j) in zip(points, points[1:] + [(turn, 0)]):
                    self.assertEqual(cert.successor(k), j)
                    histogram[y / x] += 1
                self.assertEqual(histogram, {v: n for v, n in cert.gaps() if n})

    def test_bracket_for_the_actual_peg(self):
        piece, arrival, peg = inserted_run()
        step = piece.length
        self.assertEqual(piece.promised_word(), "010")
        self.assertEqual((step.power, arrival.power, peg.power),
                         (Q(9, 4), Q(2916, 625), Q(81, 16)))
        self.assertEqual((step.scale, arrival.scale, peg.scale), (4, 4, 4))
        self.assertEqual(step.power**2, peg.power)
        target = peg.minus(arrival).power
        self.assertEqual(target, Q(625, 576))
        turn = 2**step.scale
        cert = gap_certificate(step, 100)
        self.assertEqual((cert.comparisons, cert.lower, cert.upper),
                         (9, Q(19, 65), Q(12, 41)))
        self.assertEqual([n for _, n in cert.gaps()], [35, 59, 6])
        largest = max(power for power, n in cert.gaps() if n)
        self.assertEqual(largest, step.power**24 / turn**7)
        self.assertLess(largest**32, turn)
        self.assertGreater(largest**64, turn)
        points = sorted_endpoints(step, 100)
        (lo, i), (hi, j) = target_bracket(points, target, turn)
        self.assertEqual((i, j), (24, 89))
        self.assertLess(lo, target)
        self.assertLess(target, hi)
        self.assertLess(hi/target, target/lo)
        self.assertLess((hi/target)**512, turn)
        self.assertGreater((hi/target)**1024, turn)
        # The lift of copy 89 includes 26 whole turns before this circular endpoint.
        self.assertEqual(step.power**j, turn**26 * hi)
        self.assertLess(peg.power, arrival.power * hi)
        self.assertGreater(step.power, target)  # even one copy exceeds the lifted budget

    def test_one_dyadic_traversal(self):
        _, arrival, peg = inserted_run()
        gap_at_four = peg.minus(arrival).power
        for denominator, crosses in [(64, False), (32, True)]:
            command = Reading(Q(2), denominator)
            # Compare the gap with 1/denominator at scale four.
            self.assertEqual(gap_at_four**denominator < 16, crosses)
            self.assertEqual(sweep_verdicts(arrival, peg, command), (crosses, False))

    def test_repeated_third(self):
        third = Reading(Q(2), 3)
        self.assertEqual(sorted_endpoints(third, 3), [(1, 0), (2, 1), (4, 2)])
        cert = gap_certificate(third, 3)
        self.assertEqual([cert.successor(k) for k in range(3)], [1, 2, 0])
        self.assertEqual(sorted_endpoints(third, 4)[1], (1, 3))
        with self.assertRaisesRegex(ValueError, "repeats"):
            gap_certificate(third, 4)


class ArchiveControls(unittest.TestCase):
    def test_grid_intersection_and_composition(self):
        def grid(n):
            return {Q(k, n) for k in range(n)}

        eighths, twelfths = grid(8), grid(12)
        self.assertEqual(eighths & twelfths, grid(4))
        self.assertEqual({(x+y) % 1 for x, y in product(eighths, twelfths)}, grid(24))
        self.assertNotIn(Q(1, 24), eighths | twelfths)
        self.assertEqual(Q(1, 8) - Q(1, 12), Q(1, 24))
        travel = sum([Q(1, 8)] + [Q(1, 12)] * 11)
        self.assertEqual(travel, Q(25, 24))
        self.assertEqual(travel % 1, Q(1, 24))
        self.assertNotIn(Q(1, 3), eighths)
        self.assertIn(Q(1, 3), twelfths)

    def test_first_vertical_repeat_away_from_half(self):
        seen = defaultdict(list)
        for n in range(3, 10):
            for k in range(n):
                u = Q(2*k+1, 2*n)
                if n < 9 and u != Q(1, 2):
                    self.assertFalse(seen[u])
                seen[u].append((n, k))
        self.assertEqual(seen[Q(1, 6)], [(3, 0), (9, 1)])
        self.assertEqual(seen[Q(5, 6)], [(3, 2), (9, 7)])

    def test_triangle_fixed_square_rotated(self):
        triangle = [-2, 1, 1]

        def square(cosine, sine):
            return [x*cosine-y*sine for x, y in product((-1, 1), repeat=2)]

        self.assertEqual(set(triangle + square(1, 0)), {-2, -1, 1})
        c, s = Q(3, 5), Q(4, 5)
        self.assertEqual(c*c + s*s, 1)
        self.assertEqual(set(triangle + square(c, s)),
                         {-2, 1, Q(7, 5), Q(-7, 5), Q(1, 5), Q(-1, 5)})

    def test_integer_midpoint_raster(self):
        radius, x, y = 2, 0, 2
        midpoint_test = 4*(x+1)**2 + (2*y-1)**2 - 4*radius**2
        self.assertEqual(midpoint_test, -3)
        pixel = (x+1, y if midpoint_test < 0 else y-1)
        self.assertEqual(pixel, (1, 2))
        self.assertEqual(sum(v*v for v in pixel), 5)


if __name__ == "__main__":
    unittest.main()
