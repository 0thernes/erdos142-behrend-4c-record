-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue
-- A counterexample to a proposed test, independent of the tower parameters.

namespace GridBoundary

/-- A negative quadratic with a perturbation invisible at the sampled sites. -/
def score (k : Nat) : Int :=
  let x : Int := k
  (-16 : Int) * x * x + (if k ≤ 8 then x * x * (8 - x) * (8 - x) else 0)

def second (k step : Nat) : Int :=
  score (k + 2 * step) - 2 * score (k + step) + score k

/-- All 39 centered differences on the 41 samples have the claimed sign. -/
theorem coarse : ∀ i : Fin 39, second (8 * i.val) 8 = -2048 := by
  decide

/-- At 0, 1, 2 the midpoint inequality goes in the opposite direction. -/
theorem missed : second 0 1 = 14 := by
  decide

/-- A positive-step midpoint test on this sample cannot control every midpoint. -/
theorem counterexample :
    (∀ i : Fin 39, second (8 * i.val) 8 < 0) ∧
    ¬ (∀ k : Nat, k + 2 ≤ 320 → second k 1 ≤ 0) := by
  constructor
  · intro i
    rw [coarse i]
    decide
  · intro h
    have hn := h 0 (by decide)
    rw [missed] at hn
    exact (by decide : ¬ ((14 : Int) ≤ 0)) hn

#print axioms coarse
#print axioms missed
#print axioms counterexample
end GridBoundary
