module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
public import Behrend4cV2

/-!
# Statement-Only Contract (`Challenge.lean`) for the marked Behrend tower (v2)

The six statements concern integers and rational expressions. The historical
name of T5 identifies a numerical comparison with three fixed inputs.
-/

@[expose] public section

namespace Challenge

open Behrend4cV2.Q
open Behrend4cV2.CarryExclusion
open Behrend4cV2.CertParams

def T1_SigmaSurplusStmt : Prop :=
  ∀ a B t δ σ x : Int,
    let g := B - 2 * a
    let bt := B * (1 - 3 * t) - 6 * δ
    let z := x + σ * t
    let q2 := -(g * σ * t)
    let u2 := (bt - g) * x - 2 * σ * δ
    2 * a * z - (q2 + u2) = (B * t + 2 * δ) * (σ + 3 * x)

def T2_SigmaCase1AndCase2Stmt : Prop :=
  (∀ B g t δ σ₁ σ₂ σ₃ x₁ x₂ x₃ : Int,
    σ₁ + σ₂ + σ₃ = 0 → x₁ + x₂ + x₃ = 0 →
    (-(g * σ₁ * t) + -(g * σ₂ * t) + -(g * σ₃ * t) = 0) ∧
    ((B * t + 2 * δ) * (σ₁ + 3 * x₁) + (B * t + 2 * δ) * (σ₂ + 3 * x₂) +
      (B * t + 2 * δ) * (σ₃ + 3 * x₃) = 0)) ∧
  (∀ B t δ x : Int, 0 ≤ B → 0 ≤ t → 0 ≤ δ → 0 ≤ 1 + 3 * x →
    0 ≤ (B * t + 2 * δ) * (1 + 3 * x))

def T3_NoHighBranchAndChildrenStmt : Prop :=
  (∀ D q₁ q₂ q₃ p₁ p₂ p₃ y₁ y₂ y₃ : Int,
    0 ≤ q₁ + q₂ + q₃ → 0 ≤ p₁ + p₂ + p₃ →
    p₁ < y₁ → p₂ < y₂ → p₃ < y₃ →
    (q₁ + y₁) + (q₂ + y₂) + (q₃ + y₃) = D →
    (y₁ + y₂ + y₃ ≤ D) ∧ ¬(D + p₁ < y₁) ∧ ¬(D + p₂ < y₂) ∧ ¬(D + p₃ < y₃)) ∧
  (∀ g κ z₁ z₂ z₃ w₁ w₂ w₃ x₁ x₂ x₃ h'₁ h'₂ h'₃ : Int,
    z₁ + z₂ + z₃ = 0 → w₁ + w₂ + w₃ = 3 → 0 ≤ κ → x₁ + x₂ + x₃ ≤ 0 →
    (h'₁ = -(κ * x₁) ∨ (h'₁ = 0 ∧ 0 ≤ x₁)) →
    (h'₂ = -(κ * x₂) ∨ (h'₂ = 0 ∧ 0 ≤ x₂)) →
    (h'₃ = -(κ * x₃) ∨ (h'₃ = 0 ∧ 0 ≤ x₃)) →
    ((g * z₁ + 2 * w₁ - 2) + (g * z₂ + 2 * w₂ - 2) + (g * z₃ + 2 * w₃ - 2) = 0) ∧
    (0 ≤ h'₁ + h'₂ + h'₃))

def T4_MidpointCarryAndHeightGapStmt : Prop :=
  (∀ g κ q p z x yX yZ yY : Int,
    p < yX → p < yZ → yY < p + 9 → yX + yZ = 2 * yY - 12 →
    (p + 6 < yY) ∧ (yX < p + 6) ∧ (yZ < p + 6) ∧
    ((g * z + 2 * (q + yX) - 4) + (g * z + 2 * (q + yZ) - 4) + (-2 * (g * z) + 32 - 4 * (q + yY)) = 0) ∧
    (-(κ * x) + -(κ * x) + 2 * (κ * x) = 0)) ∧
  (∀ wX wY wZ : Int,
    wX + wZ = 2 * wY + 4 → -1 < wY →
    0 < wX * wX + wZ * wZ - 2 * (wY * wY))

def T5_WorldRecordConversionStmt : Prop :=
  (qGuLam <q qLam) ∧ (qDon1Lam <q qLam) ∧ (qKaw2Lam <q qLam) ∧
  (qTargetC4c <q qKaw2C4c) ∧
  (ofNat 8 * lnInvLamUB <q qTargetC4c * qTargetC4c * ln2LB) ∧
  (ofNat 8 * lnInvLamUB <q qTargetCnat * qTargetCnat)

def T6_GeometryAndDisjointnessStmt : Prop :=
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
  (mkQ 24 10 * qT <q ofNat 3 * qB * qT - ofNat 6 * qD0)

end Challenge
