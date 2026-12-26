#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Re-evaluate the displayed marked operator directly. Only the optional
comparison imports the published evaluator. All comparisons use rationals.
"""

import argparse
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from math import comb
from pathlib import Path

N = 49152
scale = 22 * 10**15
lam, kap = Q("0.580518408"), Q(".0068")
a, h, r = -Q(1, 3), Q(2, 3), Q(18116, N)
B, T = Q(N, 41402), Q(440, 41402)
g, p = B - 1 / (2 * r), Q(".012") - 3 * B * T
p1, p2 = Q(".26759") + Q(".15180") / 3, -Q(".15180") * g
g0 = (Q("1.292") + Q(".84") * (Q(".0061") + a)) / (4 * lam)
g1 = Q(".84") * g / (4 * lam)
half = Q(1, 2)
digest = "f0d1b3825cad5c373cdcde764e452715c7c2307f8b5b36baf2e7369bb2e520a2"


def need(ok, message):
    if not ok:
        raise ArithmeticError(message)


def axes(u, sign):
    b = B - Q(".012") + p * u
    s = Q(sign, 250) * (1 - u)
    return (
        b,
        s,
        (r - h + s) / b,
        s / (b - g),
        (h - r + 2 * s) / (2 * b),
        (half + s) / (b - g),
        (half + s) / b,
    )


def budget():
    """Scalar bounds in the variant that does not require a plateau."""
    need(-Q(".17") < g < -Q(".16") and -Q(".026") < p < -Q(".025"), "affine constants")
    need(kap * (1 + kap * (abs(p1) + abs(p2))) / (4 * lam) < Q(".003"), "M'")
    for z in (-Q(".41"), r):
        need(-half < a + g * z < Q(5, 6) and 0 < g0 + g1 * z < half, "composed terms")
    need(3 * Q(".003") + 2 * Q(".45") * kap**2 * half * Q("2.5") < Q(".01"), "mixed partial")
    need(1 + Q(".39") * Q(".003") < Q("1.002"), "jump at f")
    bounds = []
    for sign, vf, mass in ((1, Q(".0059"), Q(".000032")), (-2, Q(".0179"), Q(".000095"))):

        def v(x, sign=sign):
            return p * x + Q(sign, 250)

        vc = Q(abs(sign), 250)
        for u in (0, 1):
            b, s, j, c, k, f, e = axes(u, sign)
            need(Q("1.149") < b < Q("1.18") and 0 < -g / (b - g) < Q(".129"), "b or ratio")
            need(
                a
                < -Q(".30")
                < -Q(".28")
                < j
                < -Q(".01")
                < c
                < Q(".01")
                < Q(".09")
                < Q(".11")
                < k
                < Q(".36")
                < f
                < Q(".39")
                < Q(".41")
                < e
                < Q(".44"),
                "cut order",
            )
            need(sign * c >= 0 and (c == 0) == (u == 1), "zero crossing")
            need(abs(v(c)) <= vc and abs(v(f)) < vf, "cut velocities")
            need(Q(".27") < h + b * a - s < Q(".284") < r, "lower boundary probe")
            need(-Q(".41") < a + g * f < a < a + g * a < 0 and -2 * (a + g * a) > r, "A,D")
            need(
                half < h + g * c < Q(".68")
                and half < h - 2 * g * c < Q(".82")
                and half < h + g * f < Q(".68"),
                "upper edges",
            )
        total = (v(Q(".44")) ** 3 - v(a) ** 3) / (3 * p)
        need(0 < total < mass, "integral of squared velocity")
        if sign == 1:
            need(v(a) > Q(".0126"), "positive branch velocity")
            left = -Q(".449") * Q(".0126") ** 2
        else:
            need(abs(v(a)) < Q(".00062"), "other velocity")
            left = Q(".001") * Q(".00062") ** 2
        bound = left + Q(".129") * (half * vc**2 + Q("1.002") * vf**2) + Q(".01") * mass
        bounds.append(bound)
    need(bounds[0] < -Q(65, 10**6) and bounds[1] < Q(47, 10**6), "individual budgets")
    need(-Q(83, 10**6) / (4 * lam) < -Q(1, 30000) < 2 * lam * p / 1000, "curvature")
    print("PASS plateau-free curvature bounds", *bounds)


def primitive(nodes):
    # For t=N(z+1/2), q(t)=2*N*scale*P(z) is quadratic on every unit cell.
    # Precompute integrals of q and t*q from 0 to i by Simpson's rule.
    # All whole-cell sums use a common denominator 12.
    q, S, U = [0], [0], [0]
    for i, (n, m) in enumerate(zip(nodes, nodes[1:])):
        x = q[-1]
        y = x + n + m
        mid4 = 4 * x + 3 * n + m
        q.append(y)
        S.append(S[-1] + 2 * (x + mid4 + y))
        U.append(U[-1] + 2 * i * x + (2 * i + 1) * mid4 + 2 * (i + 1) * y)

    @lru_cache(maxsize=8192)
    def at(t):
        t = Q(t)
        need(0 <= t <= len(q) - 1, "W domain")
        i = min(t // 1, len(q) - 2)
        d = t - i

        def value(x):
            return q[i] + 2 * nodes[i] * x + (nodes[i + 1] - nodes[i]) * x * x

        y, z = value(d / 2), value(d)
        s = Q(S[i], 12) + d * (q[i] + 4 * y + z) / 6
        u = Q(U[i], 12) + d * (i * q[i] + 4 * (i + d / 2) * y + t * z) / 6
        return z, s, u

    return at


def value(at, area, u, sign):
    b, s, j, c, k, f, e = axes(u, sign)
    cuts = sorted({a, -Q(".30"), -Q(".28"), j, c, Q(0), Q(".09"), Q(".11"), k, f, e})

    # z=m*x+o. E and U in the table below are the uncapped edges.
    def piece(left, t):
        mid = (left + t) / 2
        A = (g, a) if mid < f else (b, a - s - half)
        D = (-2 * A[0], -2 * A[1])
        E = D if mid < c else (-2 * b, h + 2 * s)
        U = (b, h - s) if mid < c else ((g, h) if mid < f else (b, h - s - half))
        fixed = (Q(0), r)
        Ecap, Ucap = (fixed if mid < k else E), (U if mid < j else fixed)

        def mon(power):
            return (t ** (power + 1) - left ** (power + 1)) / (power + 1)

        def poly(edge, xpower, zpower):
            m, o = edge
            return sum(
                comb(zpower, i) * m**i * o ** (zpower - i) * mon(xpower + i)
                for i in range(zpower + 1)
            )

        def integrate_P(edge, weighted=False):
            # Integrate P(mx+o), optionally times x, by the affine substitution.
            m, o = edge
            alpha, beta = N * m, N * (o + half)
            if alpha == 0:
                return at(beta)[0] * mon(int(weighted)) / (2 * N * scale)
            _, S0, U0 = at(alpha * left + beta)
            _, S1, U1 = at(alpha * t + beta)
            if weighted:
                return (U1 - U0 - beta * (S1 - S0)) / (alpha**2 * 2 * N * scale)
            return (S1 - S0) / (alpha * 2 * N * scale)

        def M(edge):
            m, o = edge
            return (
                (
                    integrate_P((g * m, a + g * o), True) / g
                    + kap * (p1 * poly(edge, 1, 2) / 2 + p2 * poly(edge, 1, 3) / 3)
                )
                * kap
                / (4 * lam)
            )

        def J(edge):
            return (
                (g0 * r + g1 * r * r / 2) * mon(2)
                - g0 * poly(edge, 2, 1)
                - g1 * poly(edge, 2, 2) / 2
            )

        def ramp(offset):
            if mid < offset:
                return 0
            if mid > offset + Q(1, 50):
                return mon(2)
            return 50 * (mon(3) - offset * mon(2))

        chi = Q(".04134") * (ramp(-Q(".30")) + 2 * ramp(Q(".09")))
        return (
            (integrate_P(U) - integrate_P(A)) / 2
            + (integrate_P(D) - integrate_P(E)) / 4
            + M(Ucap)
            - M(A)
            - M(fixed)
            + M(Ecap)
            - kap**2 * (J(A) / 2 + J(Ecap) + chi + Q(".000293") * abs(mon(1)))
        )

    result = sum(piece(left, right) for left, right in zip(cuts, cuts[1:]))
    return Q(3, 4) * (h + (area - half - T - s) / b + result / lam)


def check_nodes(nodes):
    need(len(nodes) == 65537 and 0 <= min(nodes) <= max(nodes) <= scale, "nodes")
    lo, hi = N * (Q(".27") + half), N * (Q(".284") + half)
    need(10 * min(nodes[lo // 1 : 1 + (-(-hi // 1))]) >= 9 * scale, "local W lower bound")
    hs = [Q(nodes[i], scale) for i in range(45277, 45718, 22)]
    need(len(hs) == 21 and min(hs) > 0 and max(hs) == hs[-1] == 1, "target heights")
    slopes = [20 * (y - x) for x, y in zip(hs, hs[1:])]
    need(max(slopes) == Q(".00069410574714") < Q(".001"), "maximum slope")
    for i in range(45277, 45717):
        need(
            Q(nodes[i + 1] - nodes[i], scale) * 440 == slopes[(i - 45277) // 22],
            "all 440 increments",
        )
    print("PASS local W, 440 fine slopes, max H slope", max(slopes))
    return hs


def check_values(values, hs):
    need(len(values) == 41 and all(type(x) is Q for x in values), "exact values")
    slacks = [x - lam * y for x, y in zip(values[::2], hs)]
    m = min(slacks)
    need(slacks[-1] == m and min(slacks[:-1]) - m > Q(159, 10**10), "isolated terminal minimum")
    need(
        values[-1] == lam + m and values[-1] * 10**18 // 1 == 580518408307638065,
        "terminal ratio",
    )
    need(
        Q(83, 10**6) / (4 * lam) + 2 * lam * p / 1000 > Q(5, 10**6),
        "strong concavity coefficient",
    )
    need(m * 10**18 // 1 == 307638065, "minimum floor")
    tilt = (slacks[1] - m) * 20 / 19
    need(Q(3076380659810094, 10**25) < m < Q(3076380659810095, 10**25), "margin bin")
    need(Q(167429493069290730, 10**25) < tilt < Q(167429493069290731, 10**25), "tilt bin")
    residuals = [d - m - tilt * Q(20 - j, 20) for j, d in enumerate(slacks)]
    need(
        min(residuals) == 0 and [j for j, d in enumerate(residuals) if d == 0] == [1, 20],
        "tilt contact",
    )
    print("PASS exact supporting line at knots 1 and 20 only")
    print("PASS floors at scale 10^25", m * 10**25 // 1, tilt * 10**25 // 1)
    print("PASS nonterminal knot margins exceed terminal surplus by more than 159/10^10")
    print("PASS terminal ratio scaled by 10^18 and rounded down", values[-1] * 10**18 // 1)
    print("PASS minimum scaled by 10^18 and rounded down", m * 10**18 // 1)
    print("minimizing indices", [i for i, x in enumerate(slacks) if x == m])
    print("minimum exact", m)
    print("21 knot floors", *[x * 10**18 // 1 for x in slacks])


def controls(nodes, values, hs):
    """Test data corruption after the digest gate and within the rational output."""

    def reject(cause, func, *args):
        try:
            func(*args)
        except ArithmeticError as exc:
            if str(exc) != cause:
                raise
            return
        raise RuntimeError("Accepted corrupted data at " + cause)

    reject("nodes", check_nodes, nodes[:-1])
    for j, x, reason in [
        (38000, 0, "local W lower bound"),
        (45717, scale - 1, "target heights"),
        (45278, nodes[45278] + 1, "all 440 increments"),
    ]:
        changed = list(nodes)
        changed[j] = x
        reject(reason, check_nodes, changed)
    reject("exact values", check_values, values[:-1], hs)
    reject("exact values", check_values, [float(values[0]), *values[1:]], hs)
    changed = list(values)
    changed[2] = lam * hs[1] + values[-1] - lam + Q(159, 10**10)
    reject("isolated terminal minimum", check_values, changed, hs)
    changed = [*values[:-1], values[-1] + Q(1, 10**18)]
    reject("terminal ratio", check_values, changed, hs)
    changed = [*values[:-1], values[-1] + Q(1, 10**25)]
    reject("margin bin", check_values, changed, hs)
    changed = list(values)
    changed[2] += Q(1, 10**25)
    reject("tilt bin", check_values, changed, hs)
    # A third point on the supporting line would break strict separation.
    changed = list(values)
    changed[0] = (
        lam * hs[0]
        + values[-1]
        - lam
        + (values[2] - lam * hs[1] - values[-1] + lam) * Q(20, 19)
    )
    reject("tilt contact", check_values, changed, hs)
    print("PASS eleven corrupted inputs rejected with the expected reasons")


def run(path, compare):
    data = path.read_bytes()
    need(sha256(data).hexdigest() == digest, "witness digest")
    nodes = list(map(int, data.splitlines()))
    hs = check_nodes(nodes)
    at = primitive(nodes)
    area = B * (at(Q(45717))[0] - at(Q(45277))[0]) / (2 * N * scale)
    values = []
    for i in range(41):
        u = Q(i, 40)
        values.append((2 * value(at, area, u, 1) + value(at, area, u, -2)) / 3)
    check_values(values, hs)
    controls(nodes, values, hs)
    if compare is not None:
        import importlib.util

        need(
            sha256(compare.read_bytes()).hexdigest()
            == "8758665dea267de18ca35d105b41993100b4559b441d4f666f76d295d0300632",
            "comparison source",
        )
        spec = importlib.util.spec_from_file_location("reference", compare)
        ref = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(ref)
        reference = ref.grid(nodes)
        need(
            len(reference) == 41
            and all(type(x) is Q for x in reference)
            and values == reference,
            "differential replay",
        )
        print("PASS 41 exact fractions agree with published moment evaluator")

    return values


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument(
        "--compare",
        type=Path,
        metavar="REPLAY",
        help="compare with the pinned mark_grid/replay.py file",
    )
    parser.add_argument(
        "--knots",
        type=Path,
        metavar="JSON",
        help="write 21 reduced numerator-denominator pairs to a new JSON file",
    )
    args = parser.parse_args()
    budget()
    result = run(args.witness, args.compare)
    if args.knots is not None:
        import json

        with args.knots.open("x", encoding="ascii", newline="\n") as out:
            json.dump([[z.numerator, z.denominator] for z in result[::2]], out, indent=2)
            out.write("\n")
