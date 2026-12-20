#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Optional differential test. Only this test imports both implementations."""
import argparse
from fractions import Fraction as Q
from pathlib import Path
import sys

if __name__ == "__main__":
    folder = Path(__file__).resolve().parent
    sys.path[:0] = [str(folder), str(folder.parent)]
    import replay
    import verify

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    nodes = replay.load_witness(parser.parse_args().witness)
    actual = replay.grid(nodes)
    replay.check(nodes, actual)

    _, at = verify.primitives(list(nodes))
    g0 = (verify.b0 + verify.b1 * (verify.h_max - Q(1, 3))) / (4 * verify.lam)
    g1 = verify.b1 * verify.g / (4 * verify.lam)
    expected = verify.mark_values(
        list(nodes), at, verify.lam, verify.lam, g0, g1,
        eval_knots=[i * verify.T / 40 for i in range(41)],
    )
    if len(expected) != len(actual):
        raise ArithmeticError("different grid lengths")
    for i, (a, b) in enumerate(zip(actual, expected)):
        if type(b) is not Q or a != b:
            raise ArithmeticError(f"marked integral mismatch at index {i}")
    print("PASS all 41 exact fractions match verify.mark_values")
