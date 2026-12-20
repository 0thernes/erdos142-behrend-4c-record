#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Finite rational checks for a candidate Behrend 4c bound (v2):
    lambda = 72,564,801 / 125,000,000 = 0.580518408
    C_4c <= sqrt(8 * log_2(125,000,000 / 72,564,801)) < 2.505332361
    C_nat <= sqrt(8 * ln(125,000,000 / 72,564,801)) < 2.085826010

Numerical comparisons with [Gu2026] (2.505333822*), [Don2026-4c] (2.505332615*), and
[Kaw2026b] (2.505332492*, lambda = 4644147/8000000 = 0.580518375) by combining:
  1. Sigma-asymmetric marked upper endpoint u_sigma(x, t) = (b(t) - g)*x/2 - sigma*delta(t)
     with linear delta(t) = d0*(1 - t/T), b(t) = B*(1 - 3*t) - 6*delta(t), d0 = 1/500,
     whose exact surplus factorization 2*a*z - (2*q + 2*u_sigma) = (B*t + 2*delta(t))*(sigma + 3*x)
     is kernel-verified in Lean 4.35.0.
  2. Continuous t-uniform support-restricted chi-triangle ramps phi_low(x) on [-30/100, -28/100]
     and phi_hi(x) on [9/100, 11/100], eliminating spurious chi penalties outside the actual
     support around s = r for all t in [0, T] and both sigma in {1, -2}.
  3. Child-memory parameter h_max = 61/10000 >= max(kappa/2, kappa*(1+4*d0)/b_min),
     affine slope envelope W'(s) <= b0 + b1*s on [A_lo, A_hi], and continuum linear S-proxy
     verified across all exact breakpoints of W(g*s - 1/3) plus exact quadratic sag.
  4. Jointly optimized n = 49,152 exact rational grid (j0 = 18116, j1 = 20701, pieces = 20,
     step = 22, q = 440, kappa = 68/10000, d0 = 1/500).

Decisions use exact rationals. Timing and formatted diagnostics are approximate.
Run:
    python3 -I -B verify.py
    python3 -I -B verify.py --controls
    python3 -I -B verify.py --witness-out nodes.txt
"""
from __future__ import annotations

import hashlib
import sys
import time
from fractions import Fraction as Q
from math import isqrt, lcm

# Exact rational parameters
n = 49152
j0, j1 = 18116, 20701
pieces, step = 20, 22
q = pieces * step  # 440
a = Q(n, 4 * j0)
B = Q(n, 2 * j1)
g = B - 2 * a
T = q * B / n
L, R = -Q(1, 2), Q(5, 6)
lo, hi = -Q(1, 3), Q(2, 3)

d0 = Q(1, 500)
kappa = Q(68, 10000)
r = Q(j0, n)

lam = Q(72564801, 125000000)   # 0.580518408
aux = Q(5805184176, 10**10)    # aux - lam = 9.6e-9
unit = step * 10**15
first = n // 2 + j1            # 45277
last = 4 * n // 3              # 65536
knots = [i * T / pieces for i in range(pieces + 1)]

# Support-restricted continuous chi-ramp breakpoints (t-independent, valid for all t, sigma)
XL0, XL1 = Q(-30, 100), Q(-28, 100)
XH0, XH1 = Q(9, 100), Q(11, 100)

# Child-memory envelope used by the proposed model
b_min = B * (1 - 3 * T) - 6 * d0
h_max = Q(61, 10000)

# Parameters of the ordinary row formula and the proposed reduction
b0 = Q(1292, 1000)
b1 = Q(84, 100)
alpha0 = Q(26759, 100000)
alpha1 = Q(-15180, 100000)
eps_m = Q(185, 100000)
c_chi = Q(224, 1000)

p1 = alpha0 - alpha1 * Q(1, 3)
p2 = alpha1 * g

chi_low_c = Q(4134, 100000)    # >= c_chi / (4*(B - g))
chi_hi_c = Q(8268, 100000)     # >= c_chi / (2*(B - g))
mixed_coeff = Q(293, 1000000)  # >= eps_m * (13/144 + r^2/2)

TARGET_C4C_NUM = 2505332361    # strict upper bound 2.505332361
TARGET_C4C_DEN = 10**9
TARGET_CNAT_NUM = 2085826010   # strict upper bound 2.085826010
TURNS = 105


def need(ok: bool, msg: str = "comparison failed") -> None:
    if not ok:
        raise ArithmeticError(msg)


def delta_of(t: Q, d0_v: Q = d0) -> Q:
    return d0_v * (1 - t / T)


def b_of(t: Q, d0_v: Q = d0) -> Q:
    return B * (1 - 3 * t) - 6 * delta_of(t, d0_v)


def phi_ramp(x: Q, x0: Q, x1: Q) -> Q:
    if x <= x0:
        return Q(0)
    if x >= x1:
        return Q(1)
    return (x - x0) / (x1 - x0)


def ordinary_chord(lam_v: Q, aux_v: Q, b0_v: Q, xh1_v: Q) -> None:
    """Scalar hypotheses for the ordinary interpolation proof in section 3."""
    need(-n * L == 24576 and n * (r - L) == 42692, "ordinary grid alignment")
    need(-2 * kappa**2 * mixed_coeff == Q(-84677, 3125000000000), "cusp at zero")
    need(L < XL0 < XL1 < 0 < XH0 < xh1_v < r, "ramp ordering")
    x_minus, x_plus = (r - hi) / B, (hi - r) / (2 * B)
    cuts = [x_minus, x_plus, XL0, XL1, XH0, xh1_v]
    cells = [n * (x - L) // 1 for x in cuts]
    need(len(set(cells)) == 6, "ordinary cuts share a cell")

    # The start of each ramp contributes a downward jump, its end an
    # upward one. Each cap crossing and ramp corner is in a separate cell.
    low = chi_low_c / (XL1 - XL0)
    high = chi_hi_c / (xh1_v - XH0)
    need(max(low, high) < 5, "ramp slope bound")
    up = (kappa * (hi - r) * Q(11, 50) / 2,
          kappa**2 * XL1**2 * low, kappa**2 * xh1_v**2 * high)
    need(max(up) < Q(1, 4300), "ordinary upward jump budget")

    # Apply the separate W, Lip(W) and S(r) tests below on [-1/2,r].
    mag = kappa * (abs(p1) + abs(p2) / 2) / 2
    need(mag < Q(3, 20) and 1 + mag < 2 * lam_v, "0 < S < 1")
    need(Q(108, 100) * abs(g) + kappa * (abs(p1) + abs(p2)) < 2 * lam_v / 5,
         "smooth S slope")
    gamma = lambda y: (b0_v + b1 * (h_max + lo + g * y)) / (4 * lam_v)
    need(0 < gamma(r) < gamma(L) < Q(1, 2) and abs(b1 * g) < 4 * lam_v / 10,
         "gamma range and slope")
    need(Q(3, 4) + chi_low_c + chi_hi_c < 1, "quadratic charge bound")
    correction = (kappa / 2 * (8 * B + 3 * B**2 / 5)
                  + kappa**2 * (2 + 2 * (5 * B / 4 + 5) + 9 * B**2 / 80))
    need(correction < Q(20, 100), "smooth correction bound")
    need(Q(108, 100) * 3 * B**2 + Q(20, 100) <= Q(477, 100), "smooth row bound")
    need(Q(477, 100 * 8 * n * n) + Q(1, 4300 * 4 * n) <= Q(3, 20) * (aux_v - lam_v),
         "chord allowance")


def geometry(
    lam_v: Q = lam,
    aux_v: Q = aux,
    b0_v: Q = b0,
    d0_v: Q = d0,
    xh1_v: Q = XH1,
) -> None:
    b_min_v = B * (1 - 3 * T) - 6 * d0_v
    need(Q(2, 3) < a < Q(7, 10), "a range")
    need(-Q(17, 100) < g < -Q(4, 25), "g range")
    need(0 < T < Q(11, 1000), "T range")
    need(0 <= d0_v < Q(1, 100), "d0 range")
    need(Q(113, 100) < b_min_v < B < Q(6, 5), "b(t) range")
    need((Q(1, 2) + T + 2 * d0_v) / b_min_v < hi, "high branch inside J for all t, sigma")
    need(Q(9, 25) < r == 1 / (2 * (B - g)) < Q(37, 100), "r identity & range")
    need(h_max >= kappa / 2 and h_max >= kappa * (1 + 4 * d0_v) / b_min_v, "h_max covers all child h'")
    need(h_max < -g / (2 * B), "p = (t'-gx)/2 >= h/2 on bx > 1/2")
    need(-g * (1 / (2 * B)) + h_max < Q(1, 12), "A_h > -5/12 => D_h < 5/6")
    # Support-restriction safety across all t in [0, T] and both sigma in {1, -2}:
    need(b_min_v * XL1 + 4 * d0_v + hi < r, "low-branch chi disjointness on x <= XL1")
    need(hi - 2 * B * xh1_v - 8 * d0_v > r + 2 * kappa * xh1_v / (B - g), "high-branch chi disjointness on x <= XH1")
    need(0 < j0 < j1 and first + q < last, "grid ordering")
    need(c_chi / (4 * (B - g)) <= chi_low_c, "chi_low_c bound")
    need(c_chi / (2 * (B - g)) <= chi_hi_c, "chi_hi_c bound")
    need(eps_m * (Q(13, 144) + r * r / 2) <= mixed_coeff, "mixed_coeff bound")
    ordinary_chord(lam_v, aux_v, b0_v, xh1_v)
    need(3 * B - 6 * d0_v / T > Q(24, 10), "-b'(t) > 2.4")
    need(b0_v > 0 and b1 > 0, "affine slope signs")


def edges_s(x: Q, b: Q, sft: Q) -> tuple[Q, Q, Q, Q]:
    A = max(g * x, b * x - sft - Q(1, 2)) + lo
    U = A + 1 + min(Q(0), (b - g) * x - sft)
    D = -2 * A
    E = D - 2 * min(Q(1, 2), max(Q(0), (b - g) * x - sft))
    need(L < A < U < R and L < E <= D < R, "edges inside I")
    return A, U, D, E


def quad_int(u: Q, g0: Q, g1: Q) -> Q:
    return g0 * (r - u) + g1 * (r * r - u * u) / 2


def coeffs_s(x: Q, b: Q, sft: Q, g0: Q, g1: Q, xh1_v: Q = XH1) -> tuple[tuple[Q, Q, Q, Q], Q, Q, Q]:
    A, U, D, E = edges_s(x, b, sft)
    E0 = min(r, E)
    points = (min(r, U), A, r, E0)
    chi_c = chi_low_c * phi_ramp(x, XL0, XL1) + chi_hi_c * phi_ramp(x, XH0, xh1_v)
    charge = quad_int(A, g0, g1) / 2 + quad_int(E0, g0, g1) + chi_c
    return points, charge, A, E0


def primitives(w: list[int]):
    sums = [0]
    sums2 = [0]
    sums3 = [0]
    for u, v in zip(w, w[1:]):
        sums3.append(sums3[-1] + 4 * sums2[-1] + 6 * sums[-1] + 3 * u + v)
        sums2.append(sums2[-1] + 3 * sums[-1] + 2 * u + v)
        sums.append(sums[-1] + u + v)

    def at(x: Q) -> tuple[Q, Q, Q]:
        i, t = divmod(n * (x - L), 1)
        need(0 <= i < last, "primitive index")
        delta = w[i + 1] - w[i]
        p = sums[i] + 2 * w[i] * t + delta * t * t
        h = sums2[i] + 3 * sums[i] * t + 3 * w[i] * t * t + delta * t**3
        j = sums3[i] + 4 * sums2[i] * t + 6 * sums[i] * t * t + 4 * w[i] * t**3 + delta * t**4
        return p / (2 * n * unit), h / (6 * n * n * unit), j / (24 * n**3 * unit)

    return sums, at


def mark_values(
    w: list[int],
    at,
    rate: Q,
    lam_v: Q,
    g0: Q,
    g1: Q,
    d0_v: Q = d0,
    xh1_v: Q = XH1,
    eval_knots: list[Q] | None = None,
) -> list[Q]:
    def average(x: Q, y: Q) -> Q:
        px, hx, _ = at(x)
        if x == y:
            return px
        return (at(y)[1] - hx) / (y - x)

    def correction(x: Q, y: Q, b: Q, sft: Q) -> Q:
        ps, _, Ax, E0x = coeffs_s(x, b, sft, g0, g1, xh1_v)
        qs, _, Ay, E0y = coeffs_s(y, b, sft, g0, g1, xh1_v)
        d2, d3, d4, d5 = ((y**j - x**j) / j for j in (2, 3, 4, 5))

        def line(p: Q, q_: Q) -> tuple[Q, Q]:
            m = (q_ - p) / (y - x)
            return m, p - m * x

        def moment(p: Q, q_: Q) -> Q:
            m, c = line(p, q_)
            v = g * p + lo
            if m:
                _, hx, jx = at(v)
                _, hy, jy = at(g * q_ + lo)
                s = g * m
                mass = (y * hy - x * hx) / s - (jy - jx) / (s * s)
            else:
                mass = d2 * at(v)[0]
            poly2 = m * m * d4 + 2 * m * c * d3 + c * c * d2
            poly3 = m**3 * d5 + 3 * m * m * c * d4 + 3 * m * c * c * d3 + c**3 * d2
            return (mass / g + kappa * (p1 * poly2 / 2 + p2 * poly3 / 3)) / (2 * lam_v)

        t_m, u_m, v_m, z_m = map(moment, ps, qs)

        def int_x2_quad(p: Q, q_: Q) -> Q:
            m, c = line(p, q_)
            return (
                (g0 * r + g1 * r * r / 2) * d3
                - g0 * (m * d4 + c * d3)
                - (g1 / 2) * (m * m * d5 + 2 * m * c * d4 + c * c * d3)
            )

        cx = chi_low_c * phi_ramp(x, XL0, XL1) + chi_hi_c * phi_ramp(x, XH0, xh1_v)
        cy = chi_low_c * phi_ramp(y, XL0, XL1) + chi_hi_c * phi_ramp(y, XH0, xh1_v)
        cm, cb = line(cx, cy)
        chi_int = cm * d4 + cb * d3

        charge_int = int_x2_quad(Ax, Ay) / 2 + int_x2_quad(E0x, E0y) + chi_int
        return kappa * (t_m - u_m - v_m + z_m) / 2 - kappa * kappa * (charge_int + mixed_coeff * abs(d2))

    area = sum(w[first + i] + w[first + i + 1] for i in range(q)) * B / (2 * n * unit)

    def value_sigma(t: Q, sigma: int) -> Q:
        dt = delta_of(t, d0_v)
        b = b_of(t, d0_v)
        sft = 2 * sigma * dt
        x_end = (Q(1, 2) + sft) / b
        cand = [
            lo, XL0, XL1, Q(0), XH0, xh1_v,
            sft / (b - g),
            (r - hi + sft) / b,
            (hi - r + 2 * sft) / (2 * b),
            (Q(1, 2) + sft) / (b - g),
            x_end,
        ]
        xs = sorted({p for p in cand if lo <= p <= x_end})
        mass = hi + (area - Q(1, 2) - T - sft) / b
        for x, y in zip(xs, xs[1:]):
            need(x < y, "split order")
            A, U, D, E = map(average, edges_s(x, b, sft), edges_s(y, b, sft))
            mass += ((y - x) * (2 * (U - A) + D - E) / 4 + correction(x, y, b, sft)) / rate
        return 3 * mass / 4

    def value(t: Q) -> Q:
        return (2 * value_sigma(t, 1) + value_sigma(t, -2)) / 3

    pts = knots if eval_knots is None else eval_knots
    return [value(t) for t in pts]


def build_and_verify(
    lam_v: Q = lam,
    aux_v: Q = aux,
    b0_v: Q = b0,
    d0_v: Q = d0,
    xh1_v: Q = XH1,
    target_c4c_num: int = TARGET_C4C_NUM,
    tamper_w_idx: int | None = None,
    verbose: bool = True,
) -> dict[str, object]:
    t0 = time.time()
    geometry(lam_v, aux_v, b0_v, d0_v, xh1_v)
    g0 = (b0_v + b1 * (h_max - Q(1, 3))) / (4 * lam_v)
    g1 = (b1 * g) / (4 * lam_v)
    ch2_max = g0 + g1 * L

    den = lcm(3, B.denominator, g.denominator)

    def locate(x: Q, d: int) -> tuple[int, int]:
        t = n * (x - L) * d
        need(t.denominator == 1, "exact locate")
        return divmod(t.numerator, d)

    rows = []
    c0 = 1 / (8 * n * den * den * aux_v)
    for i in range(first + 1):
        x = L + Q(i, n)
        base = tuple(locate(v, den) for v in edges_s(x, B, Q(0)))
        points, charge, _, _ = coeffs_s(x, B, Q(0), g0, g1, xh1_v)
        inner = tuple(locate(g * v + lo, den * den) for v in points)
        c1 = kappa * x / (8 * lam_v * g * n * den**4 * aux_v)
        t_p, u_p, v_p, y_p = points
        poly_F = p1 * (t_p**2 - u_p**2 - v_p**2 + y_p**2) / 2 + p2 * (t_p**3 - u_p**3 - v_p**3 + y_p**3) / 3
        c2 = unit * kappa * kappa / aux_v * (x * poly_F / (4 * lam_v) - charge * x * x - mixed_coeff * abs(x))
        d = lcm(c0.denominator, c1.denominator, c2.denominator)
        rows.append((base, inner, int(c0 * d), int(c1 * d), int(c2 * d), d))

    def extend(w_ord: list[int], h_vals: list[int]) -> list[int]:
        w_out = list(w_ord)
        for u, v in zip(h_vals, h_vals[1:]):
            need((v - u) % step == 0, "step divisibility")
            w_out.extend(u + i * ((v - u) // step) for i in range(1, step + 1))
        w_out.extend([unit] * (last + 1 - len(w_out)))
        return w_out

    w = extend([0] * (first + 1), [0] * pieces + [unit])
    for turn in range(TURNS + 1):
        if turn == TURNS and tamper_w_idx is not None:
            w[tamper_w_idx] += 10**13
        sums, at = primitives(w)

        def primitive(i: int, t: int, d: int) -> int:
            return d * d * sums[i] + 2 * d * t * w[i] + t * t * (w[i + 1] - w[i])

        ordinary = []
        for base, inner, c0_i, c1_i, c2_i, d_i in rows:
            A, U, D, E = (primitive(i, t, den) for i, t in base)
            p_v, q1, s_v, v_v = (primitive(i, t, den * den) for i, t in inner)
            ordinary.append((c0_i * (2 * (U - A) + D - E) + c1_i * (p_v - q1 - s_v + v_v) + c2_i) // d_i)
        if turn == TURNS:
            need(all(v >= u for v, u in zip(ordinary, w)), "fixedpoint R_B^* W >= aux*W failed")
            break
        ordinary[-1] -= ordinary[-1] % step
        vals_aux = mark_values(w, at, aux_v, lam_v, g0, g1, d0_v, xh1_v)
        h_next = [ordinary[-1]] + [step * (v * unit // (aux_v * step)) for v in vals_aux[1:-1]] + [unit]
        w = extend(ordinary, h_next)

    witness_sha256 = hashlib.sha256("\n".join(map(str, w)).encode("ascii")).hexdigest()

    need(len(w) == last + 1, "length")
    need(min(w) * 20 >= 3 * unit and max(w) <= unit, "3/20 <= W <= 1")
    need(n * max(abs(v - u) for u, v in zip(w, w[1:])) <= Q(108, 100) * unit, "Lip(W) <= 108/100")
    need(5 * min(w[n // 2 + n // 4 :]) >= 4 * unit, "W|_{[1/4,5/6]} >= 4/5")

    # Continuum check #1: affine slope envelope W'(s) <= b0 + b1*s on [A_lo, A_hi]
    A_lo = g * r + lo - h_max
    A_hi = g * L + lo + h_max
    i_lo = int((A_lo - L) * n)
    i_hi = int(-(-(A_hi - L) * n // 1))
    for k in range(i_lo, i_hi):
        need((w[k + 1] - w[k]) * n <= (b0_v + b1 * (L + Q(k, n))) * unit, f"affine slope failed at cell {k}")

    # Continuum check #2: linear proxy |S(s) - (alpha0 + alpha1*s)| across all exact breakpoints
    def eval_W(s: Q) -> Q:
        idx_q, frac = divmod(n * (s - L), 1)
        idx = int(idx_q)
        return (w[idx] + frac * (w[idx + 1] - w[idx])) / unit

    def eval_S(s: Q) -> Q:
        return (eval_W(g * s + lo) + kappa * s * (p1 + p2 * s)) / (2 * lam_v)

    y_lo = g * A_hi + lo
    y_hi = g * A_lo + lo
    k_start = int(-(-(y_lo - L) * n // 1))
    k_end = int((y_hi - L) * n)
    break_pts = [A_lo, A_hi] + [(L + Q(k, n) - lo) / g for k in range(k_start, k_end + 1)]
    quad_sag = abs(kappa * p2) / (8 * lam_v * (abs(g) * n) ** 2)
    res_S_exact = max(abs(eval_S(s) - (alpha0 + alpha1 * s)) for s in break_pts) + quad_sag
    eps_needed = (res_S_exact + abs(alpha1) * h_max / 2 + ch2_max * kappa / 2 + eps_m * kappa / 2) / (2 * lam_v)
    need(eps_needed <= eps_m, "continuum linear-proxy eps_m bound failed")

    # Continuum check #3: S(r) < 11/50 and W <= 0.42 on [A_lo, A_hi]
    need(0 < eval_S(r) < Q(11, 50), "0 < S(r) < 11/50")
    need(max(w[i_lo : i_hi + 1]) * 100 <= 42 * unit, "W <= 0.42 on [A_lo, A_hi]")

    # Continuum check #4: local chi density bound
    x_chi_hi = r + h_max / (B - g)
    x_chi_lo = r - h_max / (B - g)
    A_chi_lo = g * x_chi_hi + lo - h_max
    A_chi_hi = g * x_chi_lo + lo + h_max
    ic_lo = int((A_chi_lo - L) * n)
    ic_hi = int(-(-(A_chi_hi - L) * n // 1))
    need(L <= A_chi_lo <= A_chi_hi <= R and 0 <= ic_lo <= ic_hi <= last,
         "chi grid range")
    w_chi_max = Q(max(w[ic_lo : ic_hi + 1]), unit)
    S_chi_max = alpha0 + alpha1 * A_chi_lo + res_S_exact
    chi_value = (w_chi_max + h_max * S_chi_max) / (2 * lam_v)
    need(isinstance(chi_value, Q), "inexact chi comparison")
    need(chi_value <= c_chi, "chi bound failed")

    # Check H' <= 7/100 and mark inequalities G_hat(t_j) >= lam*H(t_j)
    h_knots = w[first : first + q + 1 : step]
    need(100 * pieces * max(v - u for u, v in zip(h_knots, h_knots[1:])) <= 7 * T * unit, "H' <= 7/100")
    _, at_final = primitives(w)
    vals = mark_values(w, at_final, lam_v, lam_v, g0, g1, d0_v, xh1_v)
    need(all(y * unit >= lam_v * v for y, v in zip(vals, h_knots)), "marks G_hat(t_j) >= lam*H(t_j) failed")

    # Exact second-difference concavity verification on b(t)*G_hat(t)
    dt_k = T / pieces
    bG = [b_of(tk, d0_v) * y for tk, y in zip(knots, vals)]
    bG_dd = [(bG[j + 1] - 2 * bG[j] + bG[j - 1]) / (dt_k * dt_k) for j in range(1, pieces)]
    need(max(bG_dd) < -Q(1, 2), "second differences must be below -1/2")

    # Exact 24-term Taylor logarithm certificate
    def logarithm(x: Q) -> tuple[Q, Q]:
        z = (x - 1) / (x + 1)
        need(0 < z < 1, "log domain")
        lower = sum(2 * z ** (2 * i + 1) / (2 * i + 1) for i in range(24))
        return lower, lower + 2 * z**49 / (49 * (1 - z * z))

    ln_inv_lo, ln_inv_hi = logarithm(1 / lam_v)
    ln2_lo, ln2_hi = logarithm(Q(2))
    c4c_sq_ub = 8 * ln_inv_hi / ln2_lo
    cnat_sq_ub = 8 * ln_inv_hi
    need(c4c_sq_ub < Q(target_c4c_num, TARGET_C4C_DEN) ** 2, "C_4c target bound failed")
    need(cnat_sq_ub < Q(TARGET_CNAT_NUM, TARGET_C4C_DEN) ** 2, "C_nat target bound failed")

    elapsed = time.time() - t0
    gt_floor_12 = int(vals[-1] * 10**12 // 1)
    c4c_floor_12 = isqrt(int(c4c_sq_ub * 10**24 // 1))
    cnat_floor_12 = isqrt(int(cnat_sq_ub * 10**24 // 1))
    if verbose:
        need(witness_sha256 == EXPECTED_WITNESS, "baseline witness mismatch")
        print(f"PASS ({elapsed:.2f}s) - finite rational checks")
        print(f"  exact chi slack = {c_chi - chi_value}")
        print(f"  n = {n}, j0 = {j0}, j1 = {j1}, pieces = {pieces}, step = {step}, kappa = {kappa}, d0 = {d0_v}")
        print(f"  witness_sha256 = {witness_sha256}")
        print(f"  lambda = {lam_v} = {float(lam_v):.12f}")
        print(f"  floor(10^12 G_hat(T)) = {gt_floor_12}")
        print(f"  continuum S-proxy breakpoints checked = {len(break_pts)}, res_S_exact (rounded) = {float(res_S_exact):.8f}")
        print(f"  eps_needed = {float(eps_needed):.8f} <= {float(eps_m):.8f}")
        print(f"  19 scaled second differences = [{float(min(bG_dd)):.6f}, {float(max(bG_dd)):.6f}] (< -0.5)")
        print(f"  C_4c  < {target_c4c_num / TARGET_C4C_DEN:.9f}  (strict 12-dec UB {(c4c_floor_12 + 1) / 10**12:.12f})")
        print(f"  C_nat < {TARGET_CNAT_NUM / TARGET_C4C_DEN:.9f}  (strict 12-dec UB {(cnat_floor_12 + 1) / 10**12:.12f})")
        print(f"  Numerical comparison with [Kaw2026b] (2.505332492*): delta_lambda = +{(float(lam_v)-0.580518375)*1e8:.3f}e-8, delta_C4c = -{(2.505332492 - target_c4c_num/TARGET_C4C_DEN)*1e7:.3f}e-7")
    return {
        "w": w,
        "witness_sha256": witness_sha256,
        "gt_floor_12": gt_floor_12,
        "c4c_ub_12": Q(c4c_floor_12 + 1, 10**12),
        "cnat_ub_12": Q(cnat_floor_12 + 1, 10**12),
        "breakpoints_checked": len(break_pts),
    }


EXPECTED_WITNESS = "f0d1b3825cad5c373cdcde764e452715c7c2307f8b5b36baf2e7369bb2e520a2"


def run_negative_controls() -> None:
    cases = [
        (dict(lam_v=lam + Q(1, 10**8), aux_v=aux + Q(1, 10**8)), "marks G_hat(t_j) >= lam*H(t_j) failed"),
        (dict(tamper_w_idx=10000), "fixedpoint R_B^* W >= aux*W failed"),
        (dict(b0_v=b0 - Q(1, 100)), "affine slope failed at cell 5523"),
        (dict(xh1_v=Q(15, 100)), "high-branch chi disjointness on x <= XH1"),
        (dict(d0_v=-Q(1, 500)), "d0 range"),
        (dict(target_c4c_num=2505332360), "C_4c target bound failed"),
    ]
    for i, (change, expected) in enumerate(cases, 1):
        try:
            build_and_verify(verbose=False, **change)
        except ArithmeticError as error:
            if type(error) is not ArithmeticError or str(error) != expected:
                raise RuntimeError(f"Control {i} rejected for the wrong reason") from error
            print(f"Control {i} correctly rejected: {error}", flush=True)
        else:
            raise RuntimeError(f"Control {i} unexpectedly passed")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description="Replay the finite marked-tower checks")
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--witness-out", help="Write the verified v2 nodes to a new file")
    opts = parser.parse_args()
    result = build_and_verify()
    if opts.controls:
        run_negative_controls()
    if opts.witness_out is not None:
        data = "\n".join(map(str, result["w"])).encode("ascii")
        need(hashlib.sha256(data).hexdigest() == EXPECTED_WITNESS, "wrong witness for export")
        with open(opts.witness_out, "xb") as stream:
            stream.write(data)
