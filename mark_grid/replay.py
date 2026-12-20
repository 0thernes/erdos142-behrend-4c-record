#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Evaluate the v2 marked integral at 41 rational grid points from witness bytes."""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from pathlib import Path

DIGEST = "f0d1b3825cad5c373cdcde764e452715c7c2307f8b5b36baf2e7369bb2e520a2"
N, UNIT, FIRST = 49152, 22 * 10**15, 45277
L, LO, HI = Q(-1, 2), Q(-1, 3), Q(2, 3)
R, B = Q(18116, N), Q(N, 2 * 20701)
G, T = B - 1 / (2 * R), 440 * B / N
RATE, K = Q(72564801, 125000000), Q(68, 10000)
P1, P2 = Q(26759, 100000) + Q(15180, 300000), Q(-15180, 100000) * G
G0 = (Q(1292, 1000) + Q(84, 100) * (Q(61, 10000) + LO)) / (4 * RATE)
G1 = Q(84, 100) * G / (4 * RATE)


def load_witness(path):
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != DIGEST:
        raise ValueError("wrong v2 witness digest")
    nodes = tuple(map(int, raw.split(b"\n")))
    if len(nodes) != 65537:
        raise ValueError("expected 65537 nodes")
    return nodes


def moments(nodes):
    """Prefix integrals of s^j W(s), j=0,1,2. Use integer arithmetic on whole cells."""
    p0, p1, p2 = [0], [0], [0]
    for i, (u, v) in enumerate(zip(nodes, nodes[1:])):
        # Twelve times the moments in coordinates local to cell i.
        a, b, c = 6 * (u + v), 2 * u + 4 * v, u + 3 * v
        p0.append(p0[-1] + a)
        p1.append(p1[-1] + i * a + b)
        p2.append(p2[-1] + i * i * a + 2 * i * b + c)

    @lru_cache(maxsize=4096)
    def at(z):
        t = (z - L) * N
        if not 0 <= t <= len(nodes) - 1:
            raise ValueError("integration outside witness")
        i = min(t // 1, len(nodes) - 2)
        h, u, d = t - i, nodes[i], nodes[i + 1] - nodes[i]
        a = h * u + d * h**2 / 2
        b = h**2 * u / 2 + d * h**3 / 3
        c = h**3 * u / 3 + d * h**4 / 4
        m0 = (Q(p0[i], 12) + a) / (UNIT * N)
        m1 = (Q(p1[i], 12) + i * a + b) / (UNIT * N**2)
        m2 = (Q(p2[i], 12) + i * i * a + 2 * i * b + c) / (UNIT * N**3)
        return m0, L * m0 + m1, L**2 * m0 + 2 * L * m1 + m2

    return at


def along(at, x, y, a, b):
    """Integrate P(z) and x P(z), z affine through (x,a),(y,b), P = integral W."""
    if a == b:
        mass = (y - x) * at(a)[0]
        return mass, mass * (x + y) / 2

    def antiderivatives(z):
        m0, m1, m2 = at(z)
        return z * m0 - m1, (z**2 * m0 - m2) / 2

    u0, u1 = antiderivatives(a)
    v0, v1 = antiderivatives(b)
    scale = (y - x) / (b - a)
    mass = scale * (v0 - u0)
    return mass, (x - a * scale) * mass + scale**2 * (v1 - u1)


def boole(f, x, y):
    """Closed five-point quadrature, exact through degree five."""
    h = (y - x) / 4
    return (y - x) * sum(c * f(x + i * h) for i, c in enumerate((7, 32, 12, 32, 7))) / 90


def slope(t):
    return B * (1 - 3 * t) - 6 * (1 - t / T) / 500


def marked(at, area, t, sigma):
    b, shift = slope(t), 2 * sigma * (1 - t / T) / 500
    end = (Q(1, 2) + shift) / b

    def edges(x):
        d = (b - G) * x - shift
        a = LO + G * x + max(0, d - Q(1, 2))
        return a, a + 1 + min(0, d), -2 * a, -2 * (a + min(Q(1, 2), max(0, d)))

    def clipped(x):
        a, u, _, e = edges(x)
        return min(R, u), a, R, min(R, e)

    # On each affine branch find both clipping intersections geometrically.
    cuts = {LO, Q(-30, 100), Q(-28, 100), Q(0), Q(9, 100), Q(11, 100), end}
    for v in (shift, shift + Q(1, 2)):
        x = v / (b - G)
        if LO < x < end:
            cuts.add(x)
    coarse = sorted(cuts)
    for x, y in zip(coarse, coarse[1:]):
        for a, z in zip(edges(x)[1::2], edges(y)[1::2]):
            if min(a, z) < R < max(a, z):
                cuts.add(x + (y - x) * (R - a) / (z - a))

    def poly(x):
        def charge(z):
            return (R - z) * (G0 + G1 * (R + z) / 2)

        def ramp(z):
            return min(1, max(0, z))

        u, a, r, e = clipped(x)
        chi = Q(4134, 100000) * (ramp(50 * x + 15) + 2 * ramp(50 * x - Q(9, 2)))
        loss = x**2 * (charge(a) / 2 + charge(e) + chi) + Q(293, 1000000) * abs(x)
        proxy = sum(sign * (P1 * z**2 / 2 + P2 * z**3 / 3)
                    for sign, z in zip((1, -1, -1, 1), (u, a, r, e)))
        return K**2 * (x * proxy / (4 * RATE) - loss)

    result = HI + (area - Q(1, 2) - T - shift) / b
    cuts = sorted(cuts)
    for x, y in zip(cuts, cuts[1:]):
        a, u, d, e = (along(at, x, y, p, q)[0] for p, q in zip(edges(x), edges(y)))
        motion = sum(sign * along(at, x, y, G * p + LO, G * q + LO)[1]
                     for sign, p, q in zip((1, -1, -1, 1), clipped(x), clipped(y)))
        result += ((2 * (u - a) + d - e) / 4 + K * motion / (4 * RATE * G)
                   + boole(poly, x, y)) / RATE
    return 3 * result / 4


def grid(nodes):
    at = moments(nodes)
    area = B * (at(L + Q(FIRST + 440, N))[0] - at(L + Q(FIRST, N))[0])
    return [(2 * marked(at, area, t, 1) + marked(at, area, t, -2)) / 3
            for t in (i * T / 40 for i in range(41))]


def check(nodes, values):
    if len(values) != 41 or any(type(v) is not Q for v in values):
        raise ValueError("expected 41 rational marks")
    for i, v in enumerate(values):
        j = FIRST + 11 * i
        if i % 2 and 2 * nodes[j] != nodes[j - 11] + nodes[j + 11]:
            raise ValueError(f"H interpolation at midpoint {i}")
        if v * UNIT < RATE * nodes[j]:
            raise ValueError(f"mark below target at index {i}")
    if values[-1] * 10**12 // 1 != 580518408307:
        raise ValueError("endpoint floor mismatch")
    weighted = [slope(i * T / 40) * v for i, v in enumerate(values)]
    for stride in (1, 2):
        dt = stride * T / 40
        row = weighted[::stride]
        for j, (a, b, c) in enumerate(zip(row, row[1:], row[2:]), 1):
            if 2 * (a - 2 * b + c) >= -dt**2:
                raise ValueError(f"second difference at index {stride * j}, stride {stride}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    witness = load_witness(parser.parse_args().witness)
    check(witness, grid(witness))
    print("PASS v2 witness digest, 21 knots, 20 midpoints, endpoint floor, 19 + 39 second differences")
