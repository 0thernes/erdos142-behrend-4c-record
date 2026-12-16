module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
/-!
# Exact Zero-Mathlib Rational Arithmetic (`Q`) for Behrend 4c (v2) Formalization
-/

@[expose] public section

namespace Behrend4cV2

/-- Raw rational representation `num / den` with positive denominator `den > 0`. -/
structure Q where
  num : Int
  den : Nat
  pos : 0 < den

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def mkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : Q := ⟨n, d, hd⟩

def add (x y : Q) : Q :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.pos y.pos⟩

def neg (x : Q) : Q :=
  ⟨-x.num, x.den, x.pos⟩

def sub (x y : Q) : Q :=
  ⟨x.num * y.den - y.num * x.den, x.den * y.den, Nat.mul_pos x.pos y.pos⟩

def mul (x y : Q) : Q :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.pos y.pos⟩

def pow (x : Q) : Nat → Q
  | 0 => ofNat 1
  | n + 1 => mul (pow x n) x

/-- Exact rational equality via cross-multiplication (sound without normalization). -/
def eqv (x y : Q) : Prop := x.num * y.den = y.num * x.den

/-- Exact rational `≤` via cross-multiplication (valid since both denominators are positive). -/
def le (x y : Q) : Prop := x.num * y.den ≤ y.num * x.den

/-- Exact rational `<` via cross-multiplication. -/
def lt (x y : Q) : Prop := x.num * y.den < y.num * x.den

/-- Exact integer-reduced rational (for fast arithmetic in Taylor series). -/
def reduce (x : Q) : Q :=
  let g := Nat.gcd x.num.natAbs x.den
  if hg : 0 < g then
    ⟨x.num / (g : Int), x.den / g, Nat.div_pos (Nat.le_of_dvd x.pos (Nat.gcd_dvd_right _ _)) hg⟩
  else x

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Pow Q Nat := ⟨pow⟩

infix:50 " ≈ " => eqv
infix:50 " ≤q " => le
infix:50 " <q " => lt

/-- Boolean decision procedures (soundness proved via kernel lemmas, zero `native_decide`). -/
def leB (x y : Q) : Bool := decide (x.num * (y.den : Int) ≤ y.num * (x.den : Int))
def ltB (x y : Q) : Bool := decide (x.num * (y.den : Int) < y.num * (x.den : Int))
def eqvB (x y : Q) : Bool := decide (x.num * (y.den : Int) = y.num * (x.den : Int))

theorem le_of_leB {x y : Q} (h : leB x y = true) : x ≤q y := by
  unfold le; exact of_decide_eq_true h

theorem lt_of_ltB {x y : Q} (h : ltB x y = true) : x <q y := by
  unfold lt; exact of_decide_eq_true h

theorem eqv_of_eqvB {x y : Q} (h : eqvB x y = true) : x ≈ y := by
  unfold eqv; exact of_decide_eq_true h

theorem eqv_refl (x : Q) : x ≈ x := rfl

theorem eqv_symm {x y : Q} (h : x ≈ y) : y ≈ x := h.symm

private theorem int_cast_pos {n : Nat} (h : 0 < n) : (0 : Int) < (n : Int) := by omega

theorem eqv_trans {x y z : Q} (h1 : x ≈ y) (h2 : y ≈ z) : x ≈ z := by
  unfold eqv at *
  have hy : (y.den : Int) ≠ 0 := by have := y.pos; omega
  have hmul : x.num * (z.den : Int) * (y.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by
    calc x.num * (z.den : Int) * (y.den : Int)
        = (x.num * (y.den : Int)) * (z.den : Int) := by rw [Int.mul_right_comm]
      _ = (y.num * (x.den : Int)) * (z.den : Int) := by rw [h1]
      _ = (y.num * (z.den : Int)) * (x.den : Int) := by rw [Int.mul_right_comm]
      _ = (z.num * (y.den : Int)) * (x.den : Int) := by rw [h2]
      _ = z.num * (x.den : Int) * (y.den : Int) := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hy hmul

theorem le_of_lt {x y : Q} (h : x <q y) : x ≤q y := Int.le_of_lt h

theorem le_trans {x y z : Q} (h1 : x ≤q y) (h2 : y ≤q z) : x ≤q z := by
  unfold le at *
  have hy : (0 : Int) < (y.den : Int) := int_cast_pos y.pos
  have hx : (0 : Int) < (x.den : Int) := int_cast_pos x.pos
  have hz : (0 : Int) < (z.den : Int) := int_cast_pos z.pos
  have m1 : x.num * (y.den : Int) * (z.den : Int) ≤ y.num * (x.den : Int) * (z.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hz)
  have m2 : y.num * (z.den : Int) * (x.den : Int) ≤ z.num * (y.den : Int) * (x.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hx)
  have hmul : x.num * (z.den : Int) * (y.den : Int) ≤ z.num * (x.den : Int) * (y.den : Int) := by
    calc x.num * (z.den : Int) * (y.den : Int)
        = x.num * (y.den : Int) * (z.den : Int) := by rw [Int.mul_right_comm]
      _ ≤ y.num * (x.den : Int) * (z.den : Int) := m1
      _ = y.num * (z.den : Int) * (x.den : Int) := by rw [Int.mul_right_comm]
      _ ≤ z.num * (y.den : Int) * (x.den : Int) := m2
      _ = z.num * (x.den : Int) * (y.den : Int) := by rw [Int.mul_right_comm]
  exact Int.le_of_mul_le_mul_right hmul hy

theorem lt_of_le_of_lt {x y z : Q} (h1 : x ≤q y) (h2 : y <q z) : x <q z := by
  unfold le lt at *
  have hy : (0 : Int) < (y.den : Int) := int_cast_pos y.pos
  have hx : (0 : Int) < (x.den : Int) := int_cast_pos x.pos
  have hz : (0 : Int) < (z.den : Int) := int_cast_pos z.pos
  have m1 : x.num * (y.den : Int) * (z.den : Int) ≤ y.num * (x.den : Int) * (z.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hz)
  have m2 : y.num * (z.den : Int) * (x.den : Int) < z.num * (y.den : Int) * (x.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 hx
  have hmul : x.num * (z.den : Int) * (y.den : Int) < z.num * (x.den : Int) * (y.den : Int) := by
    calc x.num * (z.den : Int) * (y.den : Int)
        = x.num * (y.den : Int) * (z.den : Int) := by rw [Int.mul_right_comm]
      _ ≤ y.num * (x.den : Int) * (z.den : Int) := m1
      _ = y.num * (z.den : Int) * (x.den : Int) := by rw [Int.mul_right_comm]
      _ < z.num * (y.den : Int) * (x.den : Int) := m2
      _ = z.num * (x.den : Int) * (y.den : Int) := by rw [Int.mul_right_comm]
  exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hy)

theorem lt_of_lt_of_le {x y z : Q} (h1 : x <q y) (h2 : y ≤q z) : x <q z := by
  unfold le lt at *
  have hy : (0 : Int) < (y.den : Int) := int_cast_pos y.pos
  have hx : (0 : Int) < (x.den : Int) := int_cast_pos x.pos
  have hz : (0 : Int) < (z.den : Int) := int_cast_pos z.pos
  have m1 : x.num * (y.den : Int) * (z.den : Int) < y.num * (x.den : Int) * (z.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 hz
  have m2 : y.num * (z.den : Int) * (x.den : Int) ≤ z.num * (y.den : Int) * (x.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hx)
  have hmul : x.num * (z.den : Int) * (y.den : Int) < z.num * (x.den : Int) * (y.den : Int) := by
    calc x.num * (z.den : Int) * (y.den : Int)
        = x.num * (y.den : Int) * (z.den : Int) := by rw [Int.mul_right_comm]
      _ < y.num * (x.den : Int) * (z.den : Int) := m1
      _ = y.num * (z.den : Int) * (x.den : Int) := by rw [Int.mul_right_comm]
      _ ≤ z.num * (y.den : Int) * (x.den : Int) := m2
      _ = z.num * (x.den : Int) * (y.den : Int) := by rw [Int.mul_right_comm]
  exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hy)

theorem reduce_eqv (x : Q) : x.reduce ≈ x := by
  unfold reduce eqv
  dsimp only
  by_cases hg : 0 < Nat.gcd x.num.natAbs x.den
  · simp only [hg, ↓reduceDIte]
    have hdvd1 : ((Nat.gcd x.num.natAbs x.den : Nat) : Int) ∣ x.num :=
      Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left x.num.natAbs x.den)
    have hdvd2 : Nat.gcd x.num.natAbs x.den ∣ x.den := Nat.gcd_dvd_right _ _
    have hmul1 : x.num / (Nat.gcd x.num.natAbs x.den : Int) * (Nat.gcd x.num.natAbs x.den : Int) = x.num :=
      Int.ediv_mul_cancel hdvd1
    have hmul2 : x.den / Nat.gcd x.num.natAbs x.den * Nat.gcd x.num.natAbs x.den = x.den :=
      Nat.div_mul_cancel hdvd2
    have hg0 : ((Nat.gcd x.num.natAbs x.den : Nat) : Int) ≠ 0 := by omega
    apply Int.eq_of_mul_eq_mul_right hg0
    calc (x.num / ↑(Nat.gcd x.num.natAbs x.den)) * ↑x.den * ↑(Nat.gcd x.num.natAbs x.den)
        = (x.num / ↑(Nat.gcd x.num.natAbs x.den) * ↑(Nat.gcd x.num.natAbs x.den)) * ↑x.den := by
            rw [Int.mul_right_comm]
      _ = x.num * ↑x.den := by rw [hmul1]
      _ = x.num * ↑(x.den / Nat.gcd x.num.natAbs x.den * Nat.gcd x.num.natAbs x.den) := by rw [hmul2]
      _ = x.num * (↑(x.den / Nat.gcd x.num.natAbs x.den) * ↑(Nat.gcd x.num.natAbs x.den)) := by
            rw [Int.natCast_mul]
      _ = x.num * ↑(x.den / Nat.gcd x.num.natAbs x.den) * ↑(Nat.gcd x.num.natAbs x.den) := by
            rw [Int.mul_assoc]
  · simp only [hg, ↓reduceDIte]

end Q
end Behrend4cV2
