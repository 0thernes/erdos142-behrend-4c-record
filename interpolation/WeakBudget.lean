-- SPDX-License-Identifier: Apache-2.0
import Init.Data.Rat

/-!
# Exact scalar checks for the local marked-integral estimate

The two branches use σ = 1 and σ = −2. All divisions are in the rationals.
This file checks the constants, endpoint tests and arithmetic of the two
upper bounds. The differentiation and the passage from endpoint tests
to an interval are the analytic part of the paper.
-/

namespace LocalBudget

def a : Rat := -1/3
def h : Rat := 2/3
def r : Rat := 18116/49152
def B : Rat := 49152/41402
def g : Rat := B - 1/(2*r)
def T : Rat := 440*B/49152
def p : Rat := 12/1000 - 3*B*T
def κ : Rat := 68/10000
def rate : Rat := 72564801/125000000
def b (u : Rat) : Rat := B - 12/1000 + p*u
def s (σ u : Rat) : Rat := σ*(1-u)/250
def v (σ x : Rat) : Rat := p*x + σ/250
def probe (σ u : Rat) : Rat := h + b u * a - s σ u
def jump (u : Rat) : Rat := -g/(b u-g)

theorem constants :
    0 < rate ∧ 36/100 < r ∧ r < 37/100 ∧
    -17/100 < g ∧ g < -16/100 ∧
    -26/1000 < p ∧ p < -25/1000 := by decide +kernel

def proxy1 : Rat := 26759/100000 + 15180/300000
def proxy2 : Rat := -15180/100000 * g
def charge (z : Rat) : Rat :=
  (1292/1000 + 84/100*(61/10000 + a + g*z))/(4*rate)

theorem analyticConstants :
    0 < proxy1 ∧ 0 < proxy2 ∧
    κ/(4*rate)*(1+κ*(proxy1+proxy2)) < 3/1000 ∧
    0 < charge r ∧ charge (-41/100) < 1/2 ∧
    -1/2 < a + g*r ∧ a + g*(-41/100) < 5/6 ∧
    3*(3/1000) + 2*(45/100)*κ^2*(1/2)*(5/2) < 1/100 ∧
    (9/10)/2 + a*(3/1000) = 449/1000 ∧
    a*(3/1000) = -1/1000 ∧
    1 + (39:Rat)/100*(3/1000) < 1002/1000 := by decide +kernel

/-- The two fixed clipping heights and two moving switches occur in this order. -/
def Geometry (σ u capC capF : Rat) : Prop :=
  let j := (r - h + s σ u)/b u
  let c := s σ u/(b u - g)
  let k := (h - r + 2*s σ u)/(2*b u)
  let f := (1/2 + s σ u)/(b u - g)
  let e := (1/2 + s σ u)/b u
  1149/1000 < b u ∧ b u < 118/100 ∧
  0 < b u - g ∧ 0 < jump u ∧ jump u < 129/1000 ∧
  a < -30/100 ∧ -28/100 < j ∧ j < -1/100 ∧ -1/100 < c ∧ c < 1/100 ∧
  11/100 < k ∧ k < 36/100 ∧ 36/100 < f ∧ f < 39/100 ∧
  41/100 < e ∧ e < 44/100 ∧
  (0 < σ*c ∨ (c = 0 ∧ u = 1)) ∧
  -capC ≤ v σ c ∧ v σ c ≤ capC ∧ -capF < v σ f ∧ v σ f < capF ∧
  27/100 < probe σ u ∧ probe σ u < 284/1000 ∧
  -41/100 < a + g*f ∧ a + g*a < 0 ∧ r < -2*(a + g*a) ∧
  1/2 < h + g*c ∧ h + g*c < 68/100 ∧
  1/2 < h - 2*g*c ∧ h - 2*g*c < 82/100 ∧
  1/2 < h + g*f ∧ h + g*f < 68/100

theorem plusEndpoints :
    Geometry 1 0 (4/1000) (59/10000) ∧ Geometry 1 1 (4/1000) (59/10000) := by
  constructor <;> dsimp only [Geometry] <;> decide +kernel

theorem minusEndpoints :
    Geometry (-2) 0 (8/1000) (179/10000) ∧ Geometry (-2) 1 (8/1000) (179/10000) := by
  constructor <;> dsimp only [Geometry] <;> decide +kernel

/-- The value of the elementary square integral over [a, 0.44]. -/
def squareMass (σ : Rat) : Rat := ((v σ (44/100))^3 - (v σ a)^3)/(3*p)

theorem velocities :
    126/10000 < v 1 a ∧
    -62/100000 < v (-2) a ∧ v (-2) a < 62/100000 ∧
    0 < squareMass 1 ∧ squareMass 1 < 32/1000000 ∧
    0 < squareMass (-2) ∧ squareMass (-2) < 95/1000000 := by decide +kernel

def upper (left capC capF mass : Rat) : Rat :=
  left + 129/1000*(capC^2/2 + 1002/1000*capF^2) + mass/100

theorem budgets :
    upper (-449/1000*(126/10000)^2) (4/1000) (59/10000) (32/1000000) < -65/1000000 ∧
    upper (1/1000*(62/100000)^2) (8/1000) (179/10000) (95/1000000) < 47/1000000 ∧
    (2*(-65/1000000) + 47/1000000)/(4*rate) < -1/30000 ∧
    -1/30000 < 2*rate*p/1000 ∧
    5/1000000 < 83/1000000/(4*rate)+2*rate*p/1000 := by decide +kernel

end LocalBudget

#print axioms LocalBudget.constants
#print axioms LocalBudget.analyticConstants
#print axioms LocalBudget.plusEndpoints
#print axioms LocalBudget.minusEndpoints
#print axioms LocalBudget.velocities
#print axioms LocalBudget.budgets
