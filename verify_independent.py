#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Cross-check the finite marked-tower witness.

The primary implementation generates the witness and evaluates marked rows.
A separate direct integration checks all ordinary rows from the witness alone.
Carry samples and log estimates also have their own implementations.
"""
from __future__ import annotations

import hashlib
import importlib.util
import time
from fractions import Fraction as Q
from pathlib import Path


if not __debug__:
    raise RuntimeError("Assertions must be enabled. Run without -O or -OO.")


EXPECTED_SHA = "f0d1b3825cad5c373cdcde764e452715c7c2307f8b5b36baf2e7369bb2e520a2"


def ordinary_rows(w: list[int]) -> int:
    """Integrate W directly, with no primary row, primitive or coefficient routines."""
    n, scale = 49152, 22 * 10**15
    if len(w) != 65537 or any(type(v) is not int for v in w):
        raise ValueError("wrong witness shape")
    B = Q(n, 2 * 20701)
    g = B - Q(n, 2 * 18116)
    r = Q(18116, n)
    lam, aux, k = Q(72564801, 125000000), Q(5805184176, 10**10), Q(68, 10000)
    lo, half = -Q(1, 3), Q(1, 2)
    g0 = (Q(1292, 1000) + Q(84, 100) * (Q(61, 10000) + lo)) / (4 * lam)
    g1 = Q(84, 100) * g / (4 * lam)
    p1, p2 = Q(26759, 100000) - Q(15180, 100000) * lo, -Q(15180, 100000) * g
    prefix = [0]
    for u, v in zip(w, w[1:]):
        prefix.append(prefix[-1] + u + v)

    def area(x):
        # Complete trapezoids and a final fractional trapezoid.
        i, t = divmod((x + half) * n, 1)
        if not 0 <= i < len(w) - 1:
            raise ValueError("integration outside the witness")
        right = (1 - t) * w[i] + t * w[i + 1]
        return (prefix[i] + t * (w[i] + right)) / (2 * n * scale)

    def memory(u):
        poly = p1 * u**2 / 2 + p2 * u**3 / 3
        return (area(g * u + lo) / g + k * poly) / (2 * lam)

    def charge(u):
        return (r - u) * (g0 + g1 * (u + r) / 2)

    def ramp(z):
        return min(1, max(0, z))

    mr = memory(r)
    for i in range(45278):
        x = Q(i, n) - half
        z = (B - g) * x
        a = lo + g * x + max(0, z - half)
        u = a + 1 + min(0, z)
        d = -2 * a
        e = d - 2 * min(half, max(0, z))
        base = (area(u) - area(a)) / 2 + (area(d) - area(e)) / 4
        v = min(r, e)
        shift = memory(min(r, u)) - memory(a) - mr + memory(v)
        chi = Q(4134, 100000) * (ramp(50 * x + 15) + 2 * ramp(50 * x - Q(9, 2)))
        loss = (charge(a) / 2 + charge(v) + chi) * x**2 + Q(293, 10**6) * abs(x)
        lhs = base + k * x * shift / 2 - k**2 * loss
        if lhs < aux * Q(w[i], scale):
            raise ArithmeticError(f"ordinary inequality failed at row {i}")
    return i + 1


def load_primary():
    p = Path(__file__).resolve().parent / "verify.py"
    spec = importlib.util.spec_from_file_location("_primary_verify", p)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def check_carry_triples() -> int:
    # Independent exact parameter recomputation from raw integers only
    n, j0, j1, pieces, step = 49152, 18116, 20701, 20, 22
    a = Q(n, 4 * j0)
    B = Q(n, 2 * j1)
    g = B - 2 * a
    T = Q(pieces * step, n) * B
    d0 = Q(1, 500)
    checked = 0

    # 500 exact Case-1 triples (t1=t2=t3=t in (0, T], sum sigma = 0, sum x = 0)
    for k in range(1, 501):
        t = T * Q(k, 500)
        dt = d0 * (1 - t / T)
        bt = B * (1 - 3 * t) - 6 * dt
        x1 = Q(-1, 6) + Q(k % 47, 150)
        x2 = Q(-1, 6) + Q((29 * k) % 43, 150)
        x3 = -(x1 + x2)
        assert Q(-1, 3) <= x1 <= Q(2, 3) and Q(-1, 3) <= x2 <= Q(2, 3) and Q(-1, 3) <= x3 <= Q(2, 3)
        q_sum = Q(0)
        surp_sum = Q(0)
        for s, x in zip((1, 1, -2), (x1, x2, x3)):
            z = x + s * t
            q2 = -g * s * t
            u2 = (bt - g) * x - 2 * s * dt
            surp = 2 * a * z - (q2 + u2)
            assert surp == (B * t + 2 * dt) * (s + 3 * x), "Case 1 surplus identity mismatch"
            q_sum += q2
            surp_sum += surp
        assert q_sum == 0 and surp_sum == 0, "Case 1 exact cancellation failed"
        checked += 1

    # 500 exact Case-2 triples (sigma = 1, arbitrary t_i >= 0, x_i >= -1/3 when t_i > 0)
    for k in range(1, 501):
        for shift in (1, 7, 13):
            t_i = T * Q((shift * k) % 20, 20)
            dt_i = d0 * (1 - t_i / T) if t_i > 0 else Q(0)
            bt_i = B * (1 - 3 * t_i) - 6 * dt_i
            x_i = Q(-1, 3) + Q((19 * k) % 100, 100) if t_i > 0 else Q(-1, 2) + Q((23 * k) % 100, 100)
            z_i = x_i + t_i
            q2_i = -g * t_i
            u2_i = (bt_i - g) * x_i - 2 * dt_i
            surp_i = 2 * a * z_i - (q2_i + u2_i)
            assert surp_i == (B * t_i + 2 * dt_i) * (1 + 3 * x_i), "Case 2 surplus identity mismatch"
            assert q2_i >= 0 and surp_i >= 0, "Case 2 nonnegativity failed"
        checked += 1
    return checked


def independent_log_check() -> None:
    lam_v = Q(72564801, 125000000)

    def ln_bracket(x: Q) -> tuple[Q, Q]:
        z = (x - 1) / (x + 1)
        s = Q(0)
        p = z
        z2 = z * z
        for k in range(30):
            s += 2 * p / (2 * k + 1)
            p *= z2
        return s, s + 2 * p / (61 * (1 - z2))

    _, ln_inv_hi = ln_bracket(1 / lam_v)
    ln2_lo, _ = ln_bracket(Q(2))
    assert 8 * ln_inv_hi < Q(2505332361, 10**9) ** 2 * ln2_lo
    assert 8 * ln_inv_hi < Q(2085826010, 10**9) ** 2


def main() -> None:
    t0 = time.time()
    triples = check_carry_triples()
    primary = load_primary()
    res = primary.build_and_verify(verbose=False)
    w: list[int] = res["w"]
    sha = hashlib.sha256("\n".join(map(str, w)).encode("ascii")).hexdigest()
    assert sha == EXPECTED_SHA == res["witness_sha256"], "witness_sha256 mismatch"
    rows = ordinary_rows(w)

    g0 = (primary.b0 + primary.b1 * (primary.h_max - Q(1, 3))) / (4 * primary.lam)
    g1 = (primary.b1 * primary.g) / (4 * primary.lam)
    _, at = primary.primitives(w)
    mids = [(j + Q(1, 2)) * primary.T / primary.pieces for j in range(primary.pieces)]
    mid_vals = primary.mark_values(w, at, primary.lam, primary.lam, g0, g1, eval_knots=mids)
    h_knots = w[primary.first : primary.first + primary.q + 1 : primary.step]
    h_mids = [Q(h_knots[j] + h_knots[j + 1], 2 * primary.unit) for j in range(primary.pieces)]
    min_mid_slack = min(y - primary.lam * hm for y, hm in zip(mid_vals, h_mids))
    assert min_mid_slack > 0, f"Midpoint mark slack failed: {float(min_mid_slack)}"

    full_t = [j * primary.T / (2 * primary.pieces) for j in range(2 * primary.pieces + 1)]
    knot_vals = primary.mark_values(w, at, primary.lam, primary.lam, g0, g1)
    full_vals = []
    for j in range(primary.pieces):
        full_vals.append(knot_vals[j])
        full_vals.append(mid_vals[j])
    full_vals.append(knot_vals[-1])
    assert len(mid_vals) == 20 and len(full_vals) == 41
    dt_half = primary.T / (2 * primary.pieces)
    bG_full = [primary.b_of(tk) * y for tk, y in zip(full_t, full_vals)]
    dd_full = [(bG_full[i + 1] - 2 * bG_full[i] + bG_full[i - 1]) / (dt_half * dt_half) for i in range(1, len(full_t) - 1)]
    assert max(dd_full) < -Q(1, 2), f"41-point concavity failed: {float(max(dd_full))}"

    independent_log_check()
    print(f"FINITE CROSS-CHECK PASS ({time.time()-t0:.2f}s)!")
    print(f"  ordinary rows by direct integration: {rows}/45278")
    print(f"  exact-Fraction carry triples verified: {triples}/1000 (500 Case-1 + 500 Case-2)")
    print(f"  witness_sha256 matched bit-for-bit:    {sha}")
    print(f"  20/20 subinterval midpoints strictly positive: min slack = +{float(min_mid_slack):.10e}")
    print(f"  39 scaled second differences on 41 samples:       [{float(min(dd_full)):.6f}, {float(max(dd_full)):.6f}] (< -0.5)")
    print(f"  30-term independent atanh bracket:     C_4c < 2.505332361, C_nat < 2.085826010 PASS")


if __name__ == "__main__":
    main()
