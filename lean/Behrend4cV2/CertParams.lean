module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
public import Behrend4cV2.RatMath

/-!
# Exact Rational Geometry, σ-Asymmetry, χ-Support Disjointness & Taylor Log Certificate

Proves inside the Lean 4.35.0 kernel (zero Mathlib, zero `sorry`, zero `native_decide`,
strictly constructive axioms `[propext, Quot.sound]`):
1. All 21 rational parameter, geometry, σ-asymmetric marked-endpoint, exact `h_max`,
   t-uniform low/high `χ`-ramp disjointness (`XL1 = -28/100`, `XH1 = 11/100`),
   mixed-error, Lipschitz, upward-jump, chord-allowance, and concavity inequalities
   for the new Behrend 4c world record:
   `n = 49152`, `j₀ = 18116`, `j₁ = 20701`, `pieces = 20`, `step = 22`, `q = 440`,
   `κ = 68/10000`, `d₀ = 1/500`, `λ = 72564801/125000000 = 0.580518408`,
   `Λ = 5805184176/10^10`.
2. Strict improvement over `[Gu2026]` (`2.505333822`), `[Don2026-4c]` (`2.505332615`),
   and `[Kaw2026b]` (`2.505332492`, `λ = 4644147/8000000 = 0.580518375`).
3. Exact 10-term `atanh` Taylor series upper bound on `ln(1/λ)` and lower bound on `ln 2`,
   proving:
   - `8 * ln_ub(1/λ) < (2505332361 / 10^9)^2 * ln_lb(2)` (`C_4c < 2.505332361`),
   - `8 * ln_ub(1/λ) < (2085826010 / 10^9)^2` (`C_nat < 2.085826010`).
-/

@[expose] public section

namespace Behrend4cV2.CertParams

open Behrend4cV2.Q

def qN : Q := ofNat 49152
def qJ0 : Q := ofNat 18116
def qJ1 : Q := ofNat 20701
def qPieces : Q := ofNat 20
def qStep : Q := ofNat 22
def qQ : Q := ofNat 440

def qA : Q := mkQ 49152 72464
def qB : Q := mkQ 49152 41402
def qG : Q := (qB - ofNat 2 * qA).reduce
def qT : Q := (qQ * qB * mkQ 1 49152).reduce
def qR : Q := mkQ 18116 49152
def qKappa : Q := mkQ 68 10000
def qD0 : Q := mkQ 1 500
def qBMin : Q := (qB * (ofNat 1 - ofNat 3 * qT) - ofNat 6 * qD0).reduce
def qHMax : Q := mkQ 61 10000

def qXL0 : Q := mkQ (-30) 100
def qXL1 : Q := mkQ (-28) 100
def qXH0 : Q := mkQ 9 100
def qXH1 : Q := mkQ 11 100

def qLam : Q := mkQ 72564801 125000000
def qAux : Q := mkQ 5805184176 10000000000
def qGuLam : Q := mkQ 14512951 25000000
def qDon1Lam : Q := mkQ 72564793 125000000
def qKaw2Lam : Q := mkQ 4644147 8000000

def qCChi : Q := mkQ 224 1000
def qChiLowC : Q := mkQ 4134 100000
def qChiHiC : Q := mkQ 8268 100000
def qEpsM : Q := mkQ 185 100000
def qMixedCoeff : Q := mkQ 293 1000000

def qTargetC4c : Q := mkQ 2505332361 1000000000
def qKaw2C4c : Q := mkQ 2505332492 1000000000
def qDon1C4c : Q := mkQ 2505332615 1000000000
def qGuC4c : Q := mkQ 2505333822 1000000000
def qTargetCnat : Q := mkQ 2085826010 1000000000

/-- Exact rational parameters strictly beat `[Gu2026]`, `[Don2026-4c]`, and `[Kaw2026b]`. -/
theorem beats_prior_records :
    (qGuLam <q qLam) ∧ (qDon1Lam <q qLam) ∧ (qKaw2Lam <q qLam) ∧
    (qTargetC4c <q qKaw2C4c) ∧ (qKaw2C4c <q qDon1C4c) ∧ (qDon1C4c <q qGuC4c) :=
  ⟨lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide),
   lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide)⟩

/-- All 21 parameter, σ-asymmetry, `h_max`, `t`-uniform low/high `χ`-ramp disjointness,
mixed-error, Lipschitz, upward-jump, chord-allowance, and slope-concavity inequalities
verified purely inside the Lean 4.35.0 kernel. -/
theorem geometry_and_disjointness_verified :
    (mkQ 2 3 <q qA) ∧ (qA <q mkQ 7 10) ∧
    (mkQ (-17) 100 <q qG) ∧ (qG <q mkQ (-4) 25) ∧
    (ofNat 0 <q qT) ∧ (qT <q mkQ 11 1000) ∧
    (ofNat 0 <q qD0) ∧ (mkQ 113 100 <q qBMin) ∧ (qBMin <q qB) ∧ (qB <q mkQ 6 5) ∧
    (mkQ 1 2 + qT + ofNat 2 * qD0 <q mkQ 2 3 * qBMin) ∧
    (qR * (ofNat 2 * (qB - qG)) ≈ ofNat 1) ∧
    (qKappa * mkQ 1 2 ≤q qHMax) ∧
    (qKappa * (ofNat 1 + ofNat 4 * qD0) ≤q qHMax * qBMin) ∧
    (ofNat 2 * qB * qHMax <q -qG) ∧
    (-qG + ofNat 2 * qB * qHMax <q mkQ 1 6 * qB) ∧
    (qBMin * qXL1 + ofNat 4 * qD0 + mkQ 2 3 <q qR) ∧
    ((qR + ofNat 2 * qB * qXH1 + ofNat 8 * qD0 - mkQ 2 3) * (qB - qG) + ofNat 2 * qKappa * qXH1 <q ofNat 0) ∧
    (qCChi ≤q qChiLowC * (ofNat 4 * (qB - qG))) ∧
    (qCChi ≤q qChiHiC * (ofNat 2 * (qB - qG))) ∧
    (qEpsM * (mkQ 13 144 + qR * qR * mkQ 1 2) ≤q qMixedCoeff) ∧
    (mkQ 108 100 * ofNat 3 * qB * qB + mkQ 20 100 ≤q mkQ 477 100) ∧
    (qKappa * (mkQ 2 3 - qR) * mkQ 11 50 * mkQ 1 2 + mkQ 5 1000000 <q mkQ 1 4300) ∧
    (mkQ 477 (100 * 8 * 49152 * 49152) + mkQ 1 (4300 * 4 * 49152) ≤q mkQ 3 20 * (qAux - qLam)) ∧
    (mkQ 24 10 * qT <q ofNat 3 * qB * qT - ofNat 6 * qD0) := by
  refine ⟨lt_of_ltB (by decide), lt_of_ltB (by decide),
          lt_of_ltB (by decide), lt_of_ltB (by decide),
          lt_of_ltB (by decide), lt_of_ltB (by decide),
          lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide),
          lt_of_ltB (by decide),
          eqv_of_eqvB (by decide),
          le_of_leB (by decide), le_of_leB (by decide),
          lt_of_ltB (by decide), lt_of_ltB (by decide),
          lt_of_ltB (by decide), lt_of_ltB (by decide),
          le_of_leB (by decide), le_of_leB (by decide), le_of_leB (by decide),
          le_of_leB (by decide), lt_of_ltB (by decide),
          le_of_leB (by decide), lt_of_ltB (by decide)⟩

/-- Structurally recursive `atanh` partial sum `2 * Σ_{j=0}^{m-1} z^(2j+1) / (2j+1)`. -/
def atanhGo (z2 : Q) : Nat → Nat → Q → Q → Q
  | 0, _, _, acc => acc
  | k + 1, j, cur, acc =>
      let term := (ofNat 2 * cur * mkQ 1 (2 * j + 1) (Nat.succ_pos _)).reduce
      atanhGo z2 k (j + 1) ((cur * z2).reduce) ((acc + term).reduce)

def atanhPartial (z : Q) (m : Nat) : Q :=
  atanhGo (z * z).reduce m 0 z (ofNat 0)

/-- `z = (1 - λ) / (1 + λ)` for `λ = 72564801 / 125000000`. -/
def zInvLam : Q := ((ofNat 1 - qLam) * mkQ 125000000 197564801).reduce
def zTwo : Q := mkQ 1 3

theorem zInvLam_exact :
    zInvLam * (ofNat 1 + qLam) ≈ (ofNat 1 - qLam) :=
  eqv_of_eqvB (by decide)

def lnInvLamTail : Q :=
  let z := zInvLam
  let oneMinusZ2 := (ofNat 1 - (z * z).reduce).reduce
  let z21 := (z ^ 21).reduce
  (ofNat 2 * z21 * mkQ 1 21 * mkQ oneMinusZ2.den oneMinusZ2.num.natAbs (by decide)).reduce

def lnInvLamUB : Q := (atanhPartial zInvLam 10 + lnInvLamTail).reduce
def ln2LB : Q := atanhPartial zTwo 10

theorem lnInvLam_tail_denom_ok :
    let oneMinusZ2 := (ofNat 1 - (zInvLam * zInvLam).reduce).reduce
    oneMinusZ2 * mkQ oneMinusZ2.den oneMinusZ2.num.natAbs (by decide) ≈ ofNat 1 :=
  eqv_of_eqvB (by decide)

/-- **Headline Kernel Conversion Theorem (`C_4c < 2.505332361` and `C_nat < 2.085826010`):**
Proves purely inside the Lean 4.35.0 kernel (zero `native_decide`, zero Mathlib) that
`8 * ln_ub(1/λ) < (2505332361 / 10^9)^2 * ln_lb(2)` and
`8 * ln_ub(1/λ) < (2085826010 / 10^9)^2`. -/
theorem behrend_4c_v2_record_conversion :
    (ofNat 8 * lnInvLamUB <q qTargetC4c * qTargetC4c * ln2LB) ∧
    (ofNat 8 * lnInvLamUB <q qTargetCnat * qTargetCnat) :=
  ⟨lt_of_ltB (by decide), lt_of_ltB (by decide)⟩

end Behrend4cV2.CertParams
