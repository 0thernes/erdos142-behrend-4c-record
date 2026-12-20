# SPDX-License-Identifier: Apache-2.0
"""Fast rejection checks. Full arithmetic replay runs in the separate finite job."""
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

if not sys.flags.isolated:
    raise SystemExit("Use python3 -I -B test_controls.py")
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import verify
import verify_independent as cross


class Controls(unittest.TestCase):
    def test_ordinary_cusp_and_ramp_endpoint(self):
        v = verify
        jump = v.kappa**2 * v.XL1**2 * v.chi_low_c / (v.XL1 - v.XL0)
        self.assertEqual(jump, v.Q(29270787, 3906250000000))
        self.assertGreater(jump, v.Q(5, 10**6))
        self.assertLess(jump, v.Q(1, 4300))
        self.assertEqual(-2 * v.kappa**2 * v.mixed_coeff, v.Q(-84677, 3125000000000))
        v.geometry()

    def test_ordinary_cuts_cannot_share_a_cell(self):
        v = verify
        cap = (v.hi - v.r) / (2 * v.B)
        with self.assertRaisesRegex(ArithmeticError, "ordinary cuts share a cell"):
            v.ordinary_chord(v.lam, v.aux, v.b0, cap + v.Q(1, 100 * v.n))

    def test_ordinary_ramp_slope_and_chord_budget(self):
        v = verify
        with self.assertRaisesRegex(ArithmeticError, "ramp slope bound"):
            v.ordinary_chord(v.lam, v.aux, v.b0, v.Q(1, 10))
        with self.assertRaisesRegex(ArithmeticError, "chord allowance"):
            v.ordinary_chord(v.lam, v.lam, v.b0, v.XH1)

    def test_optimized_python_cannot_skip_assertions(self):
        proc = subprocess.run([sys.executable, "-I", "-B", "-O", str(ROOT / "verify_independent.py")],
                              capture_output=True, text=True, timeout=10)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("Assertions must be enabled", proc.stderr)

    def test_unexpected_failure_is_not_a_pass(self):
        for error in (ZeroDivisionError(), ArithmeticError("unrelated failure")):
            with self.subTest(error=error), patch.object(verify, "build_and_verify", side_effect=error):
                with self.assertRaisesRegex(RuntimeError, "wrong reason"):
                    verify.run_negative_controls()

    def test_unexpected_success_is_not_a_pass(self):
        with patch.object(verify, "build_and_verify", return_value={}):
            with self.assertRaisesRegex(RuntimeError, "unexpectedly passed"):
                verify.run_negative_controls()

    def test_direct_row_rejects_an_impossible_value(self):
        w = [0] * 65537
        w[0] = 10**30
        with self.assertRaisesRegex(ArithmeticError, "row 0$"):
            cross.ordinary_rows(w)

    def test_truncated_witness(self):
        with self.assertRaisesRegex(ValueError, "wrong witness shape"):
            cross.ordinary_rows([0] * 65536)

    def test_pins_and_carry_samples(self):
        self.assertEqual(cross.EXPECTED_SHA, verify.EXPECTED_WITNESS)
        self.assertEqual(cross.check_carry_triples(), 1000)
        cross.independent_log_check()


if __name__ == "__main__":
    unittest.main()
