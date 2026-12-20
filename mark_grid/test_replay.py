# SPDX-License-Identifier: Apache-2.0
"""Algebra and rejection controls for replay.py. No generated witness needed."""
from fractions import Fraction as Q
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import replay as m


class Tests(unittest.TestCase):
    def test_linear_moments_including_right_edge(self):
        # W(s) = 1 + N(s-L) over four cells
        at = m.moments([m.UNIT * i for i in range(1, 6)])
        for t in (0, Q(3, 7), 1, Q(5, 2), 4):
            z = m.L + Q(t, m.N)
            for j, actual in enumerate(at(z)):
                def primitive(x):
                    return ((1 - m.N * m.L) * x**(j + 1) / (j + 1)
                            + m.N * x**(j + 2) / (j + 2))
                self.assertEqual(actual, primitive(z) - primitive(m.L))
        for t in (-1, 5):
            with self.assertRaisesRegex(ValueError, "outside"):
                at(m.L + Q(t, m.N))

    def test_piecewise_tent(self):
        step = Q(1, m.N)
        peak = m.L + step
        at = m.moments([0, m.UNIT, 0])
        self.assertEqual(at(peak + step),
                         (step, peak * step, step * (peak**2 + step**2 / 6)))

    def test_change_of_variables(self):
        at = m.moments([m.UNIT] * 4)
        x, y = Q(-1, 3), Q(3, 5)
        for p, q in ((0, 3), (2, 2), (3, 1)):
            a, b = m.L + Q(p, m.N), m.L + Q(q, m.N)
            lhs = m.along(at, x, y, a, b)
            rhs = ((y - x) * (p + q) / (2 * m.N),
                   (y - x) * ((2 * x + y) * p + (x + 2 * y) * q) / (6 * m.N))
            self.assertEqual(lhs, rhs)

    def test_quadrature(self):
        x, y = Q(-2, 3), Q(4, 7)
        for j in range(6):
            exact = (y**(j + 1) - x**(j + 1)) / (j + 1)
            self.assertEqual(m.boole(lambda z: z**j, x, y), exact)

    def test_corrupt_bytes(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "bad.txt"
            path.write_bytes(b"0\n" * 65536 + b"0")
            with self.assertRaisesRegex(ValueError, "digest"):
                m.load_witness(path)

    def test_rejection_controls(self):
        w = [0] * 65537
        vals = [Q(580518408307, 10**12)] * 41
        for row, msg in ((vals[:-1], "41 rational"), ([0.5] + vals[1:], "41 rational"),
                         ([Q(-1)] + vals[1:], "below target"), ([Q(0)] * 41, "endpoint"),
                         (vals, "second difference")):
            with self.assertRaisesRegex(ValueError, msg):
                m.check(w, row)
        w[m.FIRST + 11] = 1
        with self.assertRaisesRegex(ValueError, "interpolation"):
            m.check(w, vals)


if __name__ == "__main__":
    unittest.main()
