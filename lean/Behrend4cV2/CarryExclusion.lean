module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
/-!
# Generalized σ-Asymmetric Carry-Exclusion & Height-Gap Theorems for Behrend 4c

Universal, zero-Mathlib Lean 4.35.0 formalization of the exact algebraic core of
Lemmas 1, 2, and 3 for the σ-asymmetric marked-row Behrend tower with arbitrary
nonnegative shift profile `δ(t) ≥ 0`:
1. **Generalized σ-Asymmetric Surplus Identity (Lemma 1):**
   For `g = B - 2a`, `b(t) = B(1 - 3t) - 6δ`, `z = x + σt`, `2q = -gσt`, and
   `2u_σ = (b(t) - g)x - 2σδ`, exact polynomial identity over `Int` (hence over `ℚ`, `ℝ`):
   `2 * a * z - (2 * q + 2 * u_σ) = (B * t + 2 * δ) * (σ + 3 * x)`.
   - Case 1 (`t₁ = t₂ = t₃ = t`, `δ₁ = δ₂ = δ₃ = δ`, `∑σᵢ = 0`, `∑xᵢ = 0`): exact cancellation `= 0`.
   - Case 2 (`σ = 1`, `B ≥ 0`, `t ≥ 0`, `δ ≥ 0`, `3x + 1 ≥ 0`): termwise nonnegative `≥ 0`.
2. **No-High-Branch Carry Exclusion & Low-Branch Child Invariants (Lemma 1).**
3. **Midpoint Carry Reduction (Lemma 2).**
4. **Height-Gap Positivity on Carry `w_X + w_Z - 2w_Y = 1` (Lemma 3).**
-/

@[expose] public section

namespace Behrend4cV2.CarryExclusion

/-- **Generalized σ-Asymmetric Surplus Identity (cleared of denominators by factor 2):**
For `g = B - 2a`, `bt = B*(1 - 3t) - 6δ`, `z = x + σt`, `q2 = -gσt`,
`u2 = (bt - g)*x - 2*σ*δ`, we have
`2*a*z - (q2 + u2) = (B*t + 2*δ) * (σ + 3*x)`.
Proved as an exact polynomial identity over `Int` (valid over any commutative ring `ℚ`, `ℝ`). -/
theorem lemma1_sigma_surplus_identity (a B t δ σ x : Int) :
    let g := B - 2 * a
    let bt := B * (1 - 3 * t) - 6 * δ
    let z := x + σ * t
    let q2 := -(g * σ * t)
    let u2 := (bt - g) * x - 2 * σ * δ
    2 * a * z - (q2 + u2) = (B * t + 2 * δ) * (σ + 3 * x) := by
  dsimp only
  have h1 : B * (1 - 3 * t) - 6 * δ - (B - 2 * a) = 2 * a - 3 * B * t - 6 * δ := by
    rw [Int.mul_sub, Int.mul_one]
    have hmul : B * (3 * t) = 3 * B * t := by
      rw [← Int.mul_assoc, Int.mul_comm B 3]
    rw [hmul]; omega
  rw [h1]
  have e1 : 2 * a * (x + σ * t) = 2 * a * x + 2 * a * σ * t := by
    rw [Int.mul_add, ← Int.mul_assoc (2 * a) σ t]
  have e2 : -((B - 2 * a) * σ * t) = 2 * a * σ * t - B * σ * t := by
    rw [Int.sub_mul, Int.sub_mul]; omega
  have e3 : (2 * a - 3 * B * t - 6 * δ) * x = 2 * a * x - 3 * B * t * x - 6 * δ * x := by
    rw [Int.sub_mul, Int.sub_mul]
  have e4 : (B * t + 2 * δ) * (σ + 3 * x) = B * σ * t + 3 * B * t * x + 2 * σ * δ + 6 * δ * x := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have c1 : B * t * σ = B * σ * t := Int.mul_right_comm B t σ
    have c2 : B * t * (3 * x) = 3 * B * t * x := by
      rw [← Int.mul_assoc, Int.mul_comm (B * t) 3, ← Int.mul_assoc, Int.mul_assoc 3 B t]
    have c3 : 2 * δ * σ = 2 * σ * δ := Int.mul_right_comm 2 δ σ
    have c4 : 2 * δ * (3 * x) = 6 * δ * x := by
      rw [← Int.mul_assoc, Int.mul_right_comm 2 δ 3]; rfl
    rw [c1, c2, c3, c4]; omega
  rw [e1, e2, e3, e4]
  omega

/-- **Lemma 1 (Case 2 Termwise Nonnegativity with σ-Asymmetry):**
If `B ≥ 0`, `t ≥ 0`, `δ ≥ 0`, `σ = 1`, and `1 + 3*x ≥ 0` (i.e. `x ≥ -1/3`), then
`(B * t + 2 * δ) * (1 + 3 * x) ≥ 0`. -/
theorem lemma1_sigma_case2_nonneg (B t δ x : Int)
    (hB : 0 ≤ B) (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hx : 0 ≤ 1 + 3 * x) :
    0 ≤ (B * t + 2 * δ) * (1 + 3 * x) :=
  Int.mul_nonneg (Int.add_nonneg (Int.mul_nonneg hB ht) (Int.mul_nonneg (by decide) hδ)) hx

/-- **Lemma 1 (Case 1 Exact Cancellation with σ-Asymmetry):**
When `t₁ = t₂ = t₃ = t`, `δ₁ = δ₂ = δ₃ = δ`, `σ₁ + σ₂ + σ₃ = 0`, and `x₁ + x₂ + x₃ = 0`,
both the angular shifts `q2ᵢ = -g*σᵢ*t` and the generalized surplus terms
`(B*t + 2*δ)*(σᵢ + 3*xᵢ)` sum identically to `0`. -/
theorem lemma1_sigma_case1_sum_zero (B g t δ σ₁ σ₂ σ₃ x₁ x₂ x₃ : Int)
    (hσ : σ₁ + σ₂ + σ₃ = 0) (hx : x₁ + x₂ + x₃ = 0) :
    (-(g * σ₁ * t) + -(g * σ₂ * t) + -(g * σ₃ * t) = 0) ∧
    ((B * t + 2 * δ) * (σ₁ + 3 * x₁) + (B * t + 2 * δ) * (σ₂ + 3 * x₂) +
      (B * t + 2 * δ) * (σ₃ + 3 * x₃) = 0) := by
  constructor
  · have hq : -(g * σ₁ * t) + -(g * σ₂ * t) + -(g * σ₃ * t) = -(g * (σ₁ + σ₂ + σ₃) * t) := by
      rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul]; omega
    rw [hq, hσ, Int.mul_zero, Int.zero_mul]; rfl
  · have hs : (B * t + 2 * δ) * (σ₁ + 3 * x₁) + (B * t + 2 * δ) * (σ₂ + 3 * x₂) +
              (B * t + 2 * δ) * (σ₃ + 3 * x₃) =
              (B * t + 2 * δ) * ((σ₁ + σ₂ + σ₃) + 3 * (x₁ + x₂ + x₃)) := by
      rw [← Int.mul_add, ← Int.mul_add]
      congr 1; omega
    rw [hs, hσ, hx]; simp

/-- **Lemma 1 (No-High-Branch Carry Exclusion):**
If `q₁+q₂+q₃ ≥ 0`, `p₁+p₂+p₃ ≥ 0`, `pᵢ < yᵢ`, and `(q₁+y₁)+(q₂+y₂)+(q₃+y₃) = D`,
then `y₁ + y₂ + y₃ ≤ D` and NO `i ∈ {1,2,3}` can take the high branch `yᵢ > D + pᵢ`. -/
theorem lemma1_no_high_branch (D q₁ q₂ q₃ p₁ p₂ p₃ y₁ y₂ y₃ : Int)
    (hq : 0 ≤ q₁ + q₂ + q₃)
    (hp : 0 ≤ p₁ + p₂ + p₃)
    (hy1 : p₁ < y₁) (hy2 : p₂ < y₂) (hy3 : p₃ < y₃)
    (hsum : (q₁ + y₁) + (q₂ + y₂) + (q₃ + y₃) = D) :
    (y₁ + y₂ + y₃ ≤ D) ∧ ¬(D + p₁ < y₁) ∧ ¬(D + p₂ < y₂) ∧ ¬(D + p₃ < y₃) := by
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **Lemma 1 (Low-Branch Child Invariants `∑z' = 0` and `∑h' ≥ 0`):**
With `1` scaled by `6` (`1/3 = 2`, `1/2 = 3`), three low-branch children satisfy `∑z'ᵢ = 0`
and `∑h'ᵢ ≥ 0` (including when `t'ᵢ > 0` zeroes `h'ᵢ`, since `xᵢ ≥ 0` implies `0 ≥ -κ*xᵢ`). -/
theorem lemma1_low_children_invariants (g κ z₁ z₂ z₃ w₁ w₂ w₃ x₁ x₂ x₃ h'₁ h'₂ h'₃ : Int)
    (hz : z₁ + z₂ + z₃ = 0)
    (hw : w₁ + w₂ + w₃ = 3)
    (hκ : 0 ≤ κ)
    (hx : x₁ + x₂ + x₃ ≤ 0)
    (hh1 : h'₁ = -(κ * x₁) ∨ (h'₁ = 0 ∧ 0 ≤ x₁))
    (hh2 : h'₂ = -(κ * x₂) ∨ (h'₂ = 0 ∧ 0 ≤ x₂))
    (hh3 : h'₃ = -(κ * x₃) ∨ (h'₃ = 0 ∧ 0 ≤ x₃)) :
    ((g * z₁ + 2 * w₁ - 2) + (g * z₂ + 2 * w₂ - 2) + (g * z₃ + 2 * w₃ - 2) = 0) ∧
    (0 ≤ h'₁ + h'₂ + h'₃) := by
  constructor
  · have hgz : g * z₁ + g * z₂ + g * z₃ = g * (z₁ + z₂ + z₃) := by
      rw [Int.mul_add, Int.mul_add]
    rw [hz, Int.mul_zero] at hgz
    omega
  · have bound : ∀ h' x : Int, (h' = -(κ * x) ∨ (h' = 0 ∧ 0 ≤ x)) → -(κ * x) ≤ h' := by
      intro h' x h
      cases h with
      | inl heq => rw [heq]; exact Int.le_refl _
      | inr h0 =>
        have hkx : 0 ≤ κ * x := Int.mul_nonneg hκ h0.2
        rw [h0.1]; omega
    have b1 := bound h'₁ x₁ hh1
    have b2 := bound h'₂ x₂ hh2
    have b3 := bound h'₃ x₃ hh3
    have hkx : κ * (x₁ + x₂ + x₃) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hκ hx
    have hdist : κ * x₁ + κ * x₂ + κ * x₃ = κ * (x₁ + x₂ + x₃) := by
      rw [Int.mul_add, Int.mul_add]
    omega

/-- **Lemma 2 (Midpoint Carry `w_X + w_Z = 2*w_Y - 1` Forces Low–High–Low and Zero-Sum Children):**
Scale `1` by `12` (`1/3 = 4`, `1/2 = 6`, `3/4 = 9`, `8/3 = 32`). -/
theorem lemma2_midpoint_carry (g κ q p z x yX yZ yY : Int)
    (hXlo : p < yX) (hZlo : p < yZ) (hYhi : yY < p + 9)
    (hcarry : yX + yZ = 2 * yY - 12) :
    (p + 6 < yY) ∧ (yX < p + 6) ∧ (yZ < p + 6) ∧
    ((g * z + 2 * (q + yX) - 4) + (g * z + 2 * (q + yZ) - 4) + (-2 * (g * z) + 32 - 4 * (q + yY)) = 0) ∧
    (-(κ * x) + -(κ * x) + 2 * (κ * x) = 0) := by
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- **Lemma 3 (Height-Gap Identity & Positivity on Carry `w_X + w_Z - 2*w_Y = 1`):**
Scale `1` by `4` (`1 = 4`, `-1/4 = -1`). -/
theorem lemma3_height_gap_pos (wX wY wZ : Int)
    (hcarry : wX + wZ = 2 * wY + 4) (hY : -1 < wY) :
    0 < wX * wX + wZ * wZ - 2 * (wY * wY) := by
  have hid : 2 * (wX * wX + wZ * wZ - 2 * (wY * wY)) =
             (wX - wZ) * (wX - wZ) + 16 * wY + 16 := by
    have hsq1 : (wX + wZ) * (wX + wZ) = wX * wX + 2 * (wX * wZ) + wZ * wZ := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm wZ wX]; omega
    have hsq2 : (wX - wZ) * (wX - wZ) = wX * wX - 2 * (wX * wZ) + wZ * wZ := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm wZ wX]; omega
    have hsumsq : 2 * (wX * wX + wZ * wZ) = (wX + wZ) * (wX + wZ) + (wX - wZ) * (wX - wZ) := by
      omega
    have hrhs : (wX + wZ) * (wX + wZ) = 4 * (wY * wY) + 16 * wY + 16 := by
      rw [hcarry, Int.add_mul, Int.mul_add, Int.mul_add]
      have h4 : 2 * wY * (2 * wY) = 4 * (wY * wY) := by
        have h22 : (4 : Int) = 2 * 2 := rfl
        rw [h22]; ac_rfl
      omega
    omega
  have hnonneg : 0 ≤ (wX - wZ) * (wX - wZ) := by
    by_cases h : 0 ≤ wX - wZ
    · exact Int.mul_nonneg h h
    · have hneg : wX - wZ ≤ 0 := by omega
      exact Int.mul_nonneg_of_nonpos_of_nonpos hneg hneg
  omega

end Behrend4cV2.CarryExclusion
