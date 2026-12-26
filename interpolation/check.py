#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Rational hypotheses and finite checks for the marked interval theorem.

The piecewise integral differentiation is proved on paper. This script tests
the input vector, endpoint comparisons and rational estimates in that proof.
"""
import argparse
import importlib.util
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("moments_v2", ROOT / "mark_grid" / "replay.py")
if spec is None or spec.loader is None:
    raise RuntimeError("Cannot read the moment evaluator")
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
q = Q
lam, k, g, r, t = m.RATE, m.K, m.G, m.R, m.T
a = q(-1, 3)


def need(ok, label):
    if not ok:
        raise ValueError(label)


def vector(nodes):
    need(len(nodes) == 65537 and all(type(z) is int for z in nodes), "integer vector shape")
    need(min(nodes) >= 0 and max(nodes) <= m.UNIT, "range of W")
    need(10 * min(nodes[36864:]) >= 9 * m.UNIT, "left boundary lower bound")
    need(min(nodes[49152:]) == m.UNIT, "upper plateau")
    h = tuple(q(nodes[m.FIRST + 22 * j], m.UNIT) for j in range(21))
    need(all(20 * (v - u) <= q(1, 1000) for u, v in zip(h, h[1:])), "slope of H")
    for j in range(20):
        start = m.FIRST + 22 * j
        need(all(22 * nodes[start + i] == (22 - i) * nodes[start] + i * nodes[start + 22]
                 for i in range(23)), "marked segment is not affine")
    return h


def endpoint(h, values):
    need(len(h) == len(values) == 21, "knot count")
    need(all(type(z) is Q for z in (*h, *values)), "rational knots")
    slack = [v - lam * z for v, z in zip(values, h)]
    need(min(slack) >= 0, "negative knot surplus")
    return min(slack)


def published_floor(slack):
    # The paper reports the floor after scaling by 10^18, not a rounded decimal.
    scaled = slack * 10**18 // 1
    need(scaled == 307638065, "published minimum knot surplus")
    return scaled


def constants():
    need((m.N, m.FIRST, m.UNIT, m.LO, m.HI, m.L) ==
         (49152, 45277, 22 * 10**15, a, q(2, 3), q(-1, 2)), "grid and normalization")
    need((lam, k, r, m.B, t, g) ==
         (q(72564801, 125000000), q(68, 10000), q(18116, 49152), q(49152, 41402),
          440 * m.B / 49152, m.B - 1 / (2 * r)), "model parameters")
    need(m.P1 == q("0.26759") + q("0.15180") / 3 and m.P2 == -q("0.15180") * g,
         "proxy parameters")
    need(m.G0 == (q("1.292") + q(".84") * (q(".0061") + a)) / (4 * lam)
         and m.G1 == q(".84") * g / (4 * lam), "charge parameters")
    p = -3 * m.B * t + q(6, 500)
    need(q(".58") < lam < q(".59") and q(".36") < r < q(".37"), "rate and clip")
    need(q("-.17") < g < q("-.16") and q("-.026") < p < q("-.025"), "slopes")
    need(q("1.14") < m.slope(t) < m.slope(0) < q("1.18")
         and m.slope(t) - m.slope(0) == p, "positive affine multiplier")
    need(q(".17") / q("1.30") < q(".131"), "interface multiplier")
    # c, f, e and the two clipping points are ratios of affine functions.
    # Their denominators stay positive, so the endpoint tests suffice.
    for sgn in (1, -2):
        for u in (0, 1):
            s = q(sgn * (1 - u), 250)
            b = m.slope(t * u)
            c = s / (b - g)
            f = (q(1, 2) + s) / (b - g)
            e = (q(1, 2) + s) / b
            j = (r - m.HI + s) / b
            h = (m.HI - r + 2 * s) / (2 * b)
            need(a < q("-.30") < q("-.28") < j < q("-.01") < c
                 < q(".01") < q(".09") < q(".11") < h < q(".36") < f
                 < q(".39") < q(".41") < e < q(".45"), "boundary order")
            need((sgn * c > 0 if u == 0 else c == 0), "zero crossing")
            need(q(".25") < m.HI + b * a - s < r, "left endpoint U")
            need(m.HI + g * c >= q(".5") and m.HI - 2 * g * c >= q(".5")
                 and m.HI + g * f >= q(".5"), "plateau arguments")
            need(a + g * f > q("-.41") and -2 * (a + g * f) < q(5, 6), "edge domain")
            v = lambda x: p * x + q(sgn, 250)
            vf, vmax = (q(".0062"), q(".013")) if sgn == 1 else (q(".0182"), q(".020"))
            need(abs(v(f)) < vf and max(abs(v(a)), abs(v(e))) < vmax, "velocity bounds")
            if sgn == 1:
                need(v(a) >= q(".0123"), "left velocity")
    need(all(q("-.5") <= a + g * z <= q(5, 6) and 0 < m.G0 + m.G1 * z < q(".5")
             for z in (q("-.41"), r)), "composed arguments and charge derivative")
    need(k * (1 + k * (abs(m.P1) + abs(m.P2))) / (4 * lam) < q(".003"), "M derivative")
    need(q(".45") - q(".003") / 3 == q(".449"), "left coefficient")
    need(q(".5") + q(".39") * q(".003") < q(".502"), "jump coefficient")
    need(3 * q(".003") + 2 * q(".45") * k**2 * q(".5") * q("2.5") < q(".01"),
         "mixed derivative")
    need(q(".45") - a < q(".8"), "range length")
    plus = -q(".449") * q(".0123")**2 + q(".131") * q(".502") * q(".0062")**2 + q(".008") * q(".013")**2
    minus = q(".131") * q(".502") * q(".0182")**2 + q(".008") * q(".020")**2
    need(plus <= -q(64, 10**6) and minus <= q(25, 10**6), "two curvature budgets")
    need(-q(103, 10**6) / (4 * lam) < -q(1, 30000) < 2 * lam * p / 1000, "curvature gap")
    return plus, minus


def controls(nodes, h, values):
    def reject(cause, fn, *args):
        try:
            fn(*args)
        except ValueError as exc:
            if str(exc) == cause:
                return
            raise
        raise RuntimeError("Accepted altered input: " + cause)

    reject("integer vector shape", vector, nodes[:-1])
    for i, z, label in [(0, -1, "range of W"), (36864, 0, "left boundary lower bound"),
                        (49152, m.UNIT - 1, "upper plateau"), (45277, 9 * m.UNIT // 10, "slope of H"),
                        (45278, nodes[45278] - 1, "marked segment is not affine")]:
        row = list(nodes)
        row[i] = z
        reject(label, vector, row)
    reject("knot count", endpoint, h, values[:-1])
    reject("rational knots", endpoint, h, (0,) + values[1:])
    reject("negative knot surplus", endpoint, h, values[:-1] + (lam * h[-1] - q(1, 10**25),))
    print("PASS nine targeted negative controls")
    # A positive surplus can still disagree with the numerical result in the paper.
    lower = q(307638065, 10**18)
    step = q(1, 10**18)
    need(published_floor(lower) == published_floor(lower + step / 2), "floor interval")
    reject("published minimum knot surplus", published_floor, lower - step / 2)
    reject("published minimum knot surplus", published_floor, lower + step)
    print("PASS two published minimum controls")


def lean_tables(source, nodes, values):
    """Require the exact decimals in the two Lean definitions and their fallbacks."""
    nums = [nodes[m.FIRST + 22 * j] for j in range(21)]
    nm = "def numerator : ℕ → ℕ"
    sm = "noncomputable def sample : ℕ → ℝ"
    for label, signature, expected in [
        ("Lean heights", nm, [str(z) for z in nums]),
        ("Lean samples", sm, [f"{z.numerator} / {z.denominator}" for z in values]),
    ]:
        body = signature + "\n"
        body += "".join(f"  | {j} => {x}\n" for j, x in enumerate(expected))
        body += "  | _ => 0\n\n"
        need(source.count(signature) == 1 and source.count(body) == 1, label)


def compare_lean(nodes, values):
    source = (ROOT / "interpolation" / "MarkedChord.lean").read_text(encoding="utf-8")
    lean_tables(source, nodes, values)
    for label, literal in (
        ("Lean heights", str(nodes[m.FIRST + 22 * 8])),
        ("Lean samples", str(values[1].numerator)),
    ):
        need(source.count(literal) == 1, "ambiguous test mutation")
        try:
            lean_tables(source.replace(literal, str(int(literal) + 1)), nodes, values)
        except ValueError as exc:
            if str(exc) != label:
                raise
        else:
            raise RuntimeError("missed a changed entry in " + label)
    print("PASS 21 Lean heights, 21 reduced Lean fractions and both corruption tests")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("witness", type=Path)
    opt = cli.parse_args()
    need(m.DIGEST == "f0d1b3825cad5c373cdcde764e452715c7c2307f8b5b36baf2e7369bb2e520a2",
         "witness pin")
    nodes = m.load_witness(opt.witness)
    h = vector(nodes)
    print("PASS witness and 20 slopes")
    print("PASS rational budgets", *constants())
    values = tuple(m.grid(nodes)[::2])
    compare_lean(nodes, values)
    slack = endpoint(h, values)
    print("PASS 21 knot surpluses, floor of minimum times 10^18 =", published_floor(slack))
    controls(nodes, h, values)
