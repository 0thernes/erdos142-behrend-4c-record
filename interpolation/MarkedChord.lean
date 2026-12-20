import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Endpoint reduction for the weighted marked inequality

All functions are real. Differentiability is required only on the open interval.
The estimates on the weighted function are hypotheses, independent of this reduction.
-/

open Set Filter
open scoped Topology

namespace MarkedChord

/-- A continuous function with nonpositive second derivative on the open interval
is bounded below by the smaller of its endpoint values. -/
theorem min_le_of_deriv2_nonpos {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hc : ContinuousOn F (Icc a b))
    (hd : DifferentiableOn ℝ F (Ioo a b))
    (hd' : DifferentiableOn ℝ (deriv F) (Ioo a b))
    (h2 : ∀ x ∈ Ioo a b, deriv (deriv F) x ≤ 0)
    {x : ℝ} (hx : x ∈ Icc a b) : min (F a) (F b) ≤ F x := by
  have hconc : ConcaveOn ℝ (Icc a b) F := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc a b) hc
    · rwa [interior_Icc]
    · rwa [interior_Icc]
    · rw [interior_Icc]
      exact h2
  exact hconc.ge_on_segment (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
    (by rwa [segment_eq_Icc hab.le])

/-- Endpoint nonnegativity propagates across the whole closed interval. -/
theorem nonneg_of_deriv2_nonpos {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hc : ContinuousOn F (Icc a b))
    (hd : DifferentiableOn ℝ F (Ioo a b))
    (hd' : DifferentiableOn ℝ (deriv F) (Ioo a b))
    (h2 : ∀ x ∈ Ioo a b, deriv (deriv F) x ≤ 0)
    (ha : 0 ≤ F a) (hb : 0 ≤ F b) {x : ℝ} (hx : x ∈ Icc a b) : 0 ≤ F x :=
  (le_min ha hb).trans (min_le_of_deriv2_nonpos hab hc hd hd' h2 hx)

/-- Apply the interval bound to w(t) (G(t) - c H(t)) and cancel the positive weight.
There is no sign condition on c. -/
theorem weighted_chord {a b c : ℝ} (hab : a < b) {w G H : ℝ → ℝ}
    (hw : ∀ t ∈ Icc a b, 0 < w t)
    (hc : ContinuousOn (fun t => w t * (G t - c * H t)) (Icc a b))
    (hd : DifferentiableOn ℝ (fun t => w t * (G t - c * H t)) (Ioo a b))
    (hd' : DifferentiableOn ℝ (deriv (fun t => w t * (G t - c * H t))) (Ioo a b))
    (h2 : ∀ t ∈ Ioo a b, deriv (deriv (fun u => w u * (G u - c * H u))) t ≤ 0)
    (ha : c * H a ≤ G a) (hb : c * H b ≤ G b) {x : ℝ} (hx : x ∈ Icc a b) :
    c * H x ≤ G x := by
  have hp := nonneg_of_deriv2_nonpos hab hc hd hd' h2
    (mul_nonneg (hw a (left_mem_Icc.mpr hab.le)).le (sub_nonneg.mpr ha))
    (mul_nonneg (hw b (right_mem_Icc.mpr hab.le)).le (sub_nonneg.mpr hb)) hx
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hp (hw x hx))

/-- The product w(t) c H(t) has constant second derivative 2 c p d on any interval
where w and H have constant derivatives p and d. Values outside the piece are immaterial. -/
theorem affine_product_deriv2 {a b p d : ℝ} (c : ℝ) {w H : ℝ → ℝ}
    (hw : ∀ t ∈ Ioo a b, HasDerivAt w p t)
    (hH : ∀ t ∈ Ioo a b, HasDerivAt H d t)
    {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (deriv (fun t => w t * (c * H t))) (2 * c * p * d) x := by
  have h := (((hH x hx).const_mul c).const_mul p).add ((hw x hx).mul_const (c * d))
  rw [show 2 * c * p * d = p * (c * d) + p * (c * d) by ring]
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact ((hw y hy).mul ((hH y hy).const_mul c)).deriv

/-- The only second derivative to estimate here is that of the weighted F = w G.
The multiplicative weight is positive, and each target piece has constant slope.
No differentiability across adjoining pieces is assumed. -/
theorem weighted_affine_chord {a b c p d : ℝ} (hab : a < b) {w G H : ℝ → ℝ}
    (hpos : ∀ t ∈ Icc a b, 0 < w t)
    (hwc : ContinuousOn w (Icc a b)) (hHc : ContinuousOn H (Icc a b))
    (hw : ∀ t ∈ Ioo a b, HasDerivAt w p t) (hH : ∀ t ∈ Ioo a b, HasDerivAt H d t)
    (hFc : ContinuousOn (fun t => w t * G t) (Icc a b))
    (hF : DifferentiableOn ℝ (fun t => w t * G t) (Ioo a b))
    (hF' : DifferentiableOn ℝ (deriv (fun t => w t * G t)) (Ioo a b))
    (h2 : ∀ t ∈ Ioo a b, deriv (deriv (fun u => w u * G u)) t ≤ 2 * c * p * d)
    (ha : c * H a ≤ G a) (hb : c * H b ≤ G b) {x : ℝ} (hx : x ∈ Icc a b) :
    c * H x ≤ G x := by
  let F := fun u => w u * G u
  let T := fun u => w u * (c * H u)
  let R := fun u => F u - T u
  have hRc : ContinuousOn R (Icc a b) :=
    hFc.sub (hwc.mul (continuousOn_const.mul hHc))
  have hR (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt R (deriv F t - deriv T t) t := by
    have hT : DifferentiableAt ℝ T t :=
      ((hw t ht).mul ((hH t ht).const_mul c)).differentiableAt
    exact (hF.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt.sub hT.hasDerivAt
  have hR' (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (deriv R) (deriv (deriv F) t - 2 * c * p * d) t := by
    have h1 : HasDerivAt (deriv F) (deriv (deriv F) t) t :=
      (hF'.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    apply (h1.sub (affine_product_deriv2 c hw hH ht)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
    exact (hR y hy).deriv
  have hR2 (t : ℝ) (ht : t ∈ Ioo a b) : deriv (deriv R) t ≤ 0 := by
    rw [(hR' t ht).deriv]
    exact sub_nonpos.mpr (h2 t ht)
  have hr := nonneg_of_deriv2_nonpos hab hRc
    (fun t ht => (hR t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hR' t ht).differentiableAt.differentiableWithinAt) hR2
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_left ha (hpos a (left_mem_Icc.mpr hab.le)).le))
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hb (hpos b (right_mem_Icc.mpr hab.le)).le)) hx
  exact le_of_mul_le_mul_left (sub_nonneg.mp hr) (hpos x hx)

/-- The stated bounds on the two integrals imply a common upper bound for F''. -/
theorem curvature_bound {c D P M : ℝ}
    (hc : 0 < c) (hc' : c ≤ 59 / 100)
    (hD : D ≤ (2 * P + M) / (4 * c))
    (hP : P ≤ -64 / 10 ^ 6) (hM : M ≤ 25 / 10 ^ 6) :
    D ≤ -1 / 30000 := by
  refine hD.trans ((div_le_iff₀ (show 0 < 4 * c by linarith)).mpr ?_)
  linarith

/-- The target's weighted curvature is bounded below. A lower bound on d is unnecessary. -/
theorem target_bound {c p d : ℝ}
    (hc : 0 < c) (hc' : c ≤ 59 / 100)
    (hp : -26 / 1000 ≤ p) (hp' : p ≤ 0) (hd : d ≤ 1 / 1000) :
    -1 / 30000 ≤ 2 * c * p * d := by
  have hcp : 0 ≤ 2 * c := by linarith
  have h1 := mul_le_mul_of_nonneg_left hp hcp
  have h2 := mul_le_mul_of_nonpos_left hd (mul_nonpos_of_nonneg_of_nonpos hcp hp')
  linarith

/-- A common rational threshold compares the weighted and target curvatures. -/
theorem compare_curvatures {c p d D : ℝ}
    (hD : D ≤ -1 / 30000) (hT : -1 / 30000 ≤ 2 * c * p * d) :
    D ≤ 2 * c * p * d :=
  hD.trans hT

/-- A single marked piece. P and M represent the two second derivatives
from the integral estimate. Their bounds and the analytic comparison are hypotheses. -/
theorem marked_piece {a b c p d : ℝ} (hab : a < b) {w G H P M : ℝ → ℝ}
    (hc : 0 < c) (hc' : c ≤ 59 / 100)
    (hp : -26 / 1000 ≤ p) (hp' : p ≤ 0) (hd : d ≤ 1 / 1000)
    (hpos : ∀ t ∈ Icc a b, 0 < w t)
    (hwc : ContinuousOn w (Icc a b)) (hHc : ContinuousOn H (Icc a b))
    (hw : ∀ t ∈ Ioo a b, HasDerivAt w p t) (hH : ∀ t ∈ Ioo a b, HasDerivAt H d t)
    (hFc : ContinuousOn (fun t => w t * G t) (Icc a b))
    (hF : DifferentiableOn ℝ (fun t => w t * G t) (Ioo a b))
    (hF' : DifferentiableOn ℝ (deriv (fun t => w t * G t)) (Ioo a b))
    (h2 : ∀ t ∈ Ioo a b,
      deriv (deriv (fun u => w u * G u)) t ≤ (2 * P t + M t) / (4 * c))
    (hP : ∀ t ∈ Ioo a b, P t ≤ -64 / 10 ^ 6)
    (hM : ∀ t ∈ Ioo a b, M t ≤ 25 / 10 ^ 6)
    (ha : c * H a ≤ G a) (hb : c * H b ≤ G b) {x : ℝ} (hx : x ∈ Icc a b) :
    c * H x ≤ G x := by
  refine weighted_affine_chord hab hpos hwc hHc hw hH hFc hF hF' ?_ ha hb hx
  intro t ht
  exact compare_curvatures (curvature_bound hc hc' (h2 t ht) (hP t ht) (hM t ht))
    (target_bound hc hc' hp hp' hd)

end MarkedChord

#print axioms MarkedChord.min_le_of_deriv2_nonpos
#print axioms MarkedChord.nonneg_of_deriv2_nonpos
#print axioms MarkedChord.weighted_chord
#print axioms MarkedChord.affine_product_deriv2
#print axioms MarkedChord.weighted_affine_chord
#print axioms MarkedChord.curvature_bound
#print axioms MarkedChord.target_bound
#print axioms MarkedChord.compare_curvatures
#print axioms MarkedChord.marked_piece
