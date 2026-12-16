# Behrend Constant `4c` Record: `C_4c < 2.505332361` (`λ = 72,564,801 / 125,000,000 = 0.580518408`)

**Author:** Alexander Stephen Donahue (ORCID: [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648), Independent Researcher, Spokane, Washington, USA)  
**License:** `Apache-2.0`  
**Status:** Unrefereed research artifact; prepared with AI assistance under human direction and independently replayed from scratch. Erdős Problem #142 remains open.

## Headline Result

Certifies the volume growth rate
$$\lambda = \frac{72{,}564{,}801}{125{,}000{,}000} = 0.580518408$$
yielding strict upper bounds on Entry `4c` of Tao's optimization constants repository:
- **$C_{4c} \le \sqrt{8\log_2(125{,}000{,}000 / 72{,}564{,}801)} < 2.505332361$** (strict 12-decimal upper bound `2.505332360874`),
- **$C_{\mathrm{nat}} \le \sqrt{8\ln(125{,}000{,}000 / 72{,}564{,}801)} < 2.085826010$** (strict 12-decimal upper bound `2.085826009528`).

This strictly improves `[Gu2026]` (`2.505333822*`, $\Delta C_{4c} = -1.46\times 10^{-6}$), `[Don2026-4c]` (`2.505332615*`, $\Delta C_{4c} = -2.54\times 10^{-7}$), and `[Kaw2026b]` (`2.505332492*`, $\Delta\lambda = +3.3\times 10^{-8}$, $\Delta C_{4c} = -1.31\times 10^{-7}$).

## Key Mathematical Refinements

1. **Generalized $\sigma$-asymmetric marked endpoint (Lean 4.35.0 kernel-verified):** $u_\sigma(x, t) = \frac{b(t)-g}{2}x - \sigma\delta(t)$ with $\delta(t) = d_0(1 - t/T)$, $d_0 = 1/500$, $b(t) = B(1 - 3t) - 6\delta(t)$, satisfying the exact polynomial identity $2az - (2q + 2u_\sigma) = (Bt + 2\delta)(\sigma + 3x)$ (`Solution.t1_sigma_surplus`, `Solution.t2_sigma_case1_and_case2`).
2. **Continuous $t$-uniform support-restricted $\chi$-triangle envelopes:** Piecewise-linear ramps $\phi_{\mathrm{low}}$ on $[-30/100, -28/100]$ and $\phi_{\mathrm{hi}}$ on $[9/100, 11/100]$ proven disjoint from the $\chi$-support across all $t \in [0, T]$ and both $\sigma \in \{1, -2\}$ inside the Lean 4.35.0 kernel (`Solution.t6_geometry_and_disjointness`).
3. **Exact sharp child-memory bound & continuum linear $S$-proxy:** $|h'| \le h_{\max} = 61/10000 < \kappa$, affine slope envelope $W'(s) \le 1292/1000 + (84/100)s$, and exact breakpoint verification across all $1{,}329$ breakpoints of $W(gs - 1/3)$ plus exact quadratic sag, together with $S(r) < 11/50$.
4. **Jointly optimized $n = 49{,}152$ exact rational grid:** $j_0 = 18{,}116$, $j_1 = 20{,}701$, $20$ mark pieces, $\mathrm{step} = 22$ ($q = 440$), $\kappa = 68/10000$, $d_0 = 1/500$, $\Lambda = 5{,}805{,}184{,}176/10^{10}$.

## Reproducible Verification

```bash
# 1. Exact zero-float Python verifier + 6/6 adversarial negative controls (~62 s + controls)
python3 -I -B verify.py --controls

# 2. Clean-room independent cross-check (1,000 exact carry triples, 20 midpoints, 41-pt concavity, 30-term log)
python3 -I -B verify_independent.py

# 3. Zero-Mathlib constructive Lean 4.35.0 build, axiom audit, and fresh leanchecker replay
cd lean
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh Solution
```

## Honest Verification Boundary

- **Lean 4.35.0 kernel (`[propext, Quot.sound]`, zero `Classical.choice`, zero `sorry`, zero `native_decide`):** Certifies all algebraic carry-exclusion and height-gap theorems (Lemmas 1--3 with $\sigma$-asymmetry), all 25 rational geometry / $h_{\max}$ / $t$-uniform $\chi$-disjointness / chord-allowance inequalities, strict comparison against `[Gu2026]`/`[Don2026-4c]`/`[Kaw2026b]`, and the exact 10-term `atanh` Taylor logarithm conversion certifying $C_{4c} < 2.505332361$ and $C_{\mathrm{nat}} < 2.085826010$.
- **Exact zero-float Python `Fraction` (`verify.py`, `verify_independent.py`):** Certifies the $45{,}278$-node operator fixed point, affine slope cells, continuum $S$-proxy breakpoints, 41-point mark knots/midpoints and concavity, and $6/6$ negative controls.
- **Prose-checked transfer:** The continuous Fubini / Green--Wolf measure-theoretic reduction from $\mathbb{T}^d$ to $\{1,\dots,N\}$ follows `[Gu2026]` Sections 6--7. No independent third-party outside replay is claimed yet; Erdős Problem #142 remains open.
