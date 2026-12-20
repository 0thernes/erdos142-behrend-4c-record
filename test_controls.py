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
