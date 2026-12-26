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

/-!
## Twenty intervals in the normalized variable

Here G takes the original time variable. The weighted function is
`u ↦ weight u * G (scale * u)`. The multiplier, the scale, the weight
and the grid are fixed by the marked operator. The estimates on the
integrals and the endpoint values of G remain hypotheses.
-/

namespace MarkedChord

noncomputable def rate : ℝ := 72564801 / 125000000

noncomputable def base : ℝ := 49152 / 41402

noncomputable def scale : ℝ := 440 * base / 49152

noncomputable def weight (u : ℝ) : ℝ := base * (1 - 3 * scale * u) - 12 / 1000 * (1 - u)

noncomputable def weightSlope : ℝ := -3 * base * scale + 12 / 1000

noncomputable def weighted (G : ℝ → ℝ) (u : ℝ) : ℝ := weight u * G (scale * u)

noncomputable def knot (j : ℕ) : ℝ := (j : ℝ) / 20

noncomputable def slope (A : ℕ → ℝ) (j : ℕ) : ℝ := 20 * (A (j + 1) - A j)

noncomputable def line (A : ℕ → ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  A j + slope A j * (u - knot j)

/-- H interpolates A on the twenty closed cells. This imposes no condition off [0,1]. -/
def Interpolates (A : ℕ → ℝ) (H : ℝ → ℝ) : Prop :=
  ∀ j : ℕ, j < 20 → ∀ u ∈ Icc (knot j) (knot (j + 1)), H u = line A j u

theorem weight_deriv (u : ℝ) : HasDerivAt weight weightSlope u := by
  have h := ((hasDerivAt_id' u).const_mul weightSlope).add_const (base - 12 / 1000)
  rw [mul_one] at h
  apply h.congr_of_eventuallyEq
  filter_upwards with y
  unfold weight weightSlope
  ring

theorem weight_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 < weight u := by
  unfold weight scale base
  linarith [hu.2]

theorem knot_step (j : ℕ) : knot (j + 1) = knot j + 1 / 20 := by
  simp only [knot, Nat.cast_add, Nat.cast_one, add_div]

/-- Every normalized time belongs to a closed cell. The induction includes u = 1. -/
theorem grid_cover {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ j : ℕ, j < 20 ∧ u ∈ Icc (knot j) (knot (j + 1)) := by
  have cover (n : ℕ) (hn : u ≤ knot (n + 1)) :
      ∃ j : ℕ, j < n + 1 ∧ u ∈ Icc (knot j) (knot (j + 1)) := by
    induction n with
    | zero => exact ⟨0, Nat.zero_lt_succ _, by simpa [knot] using hu.1, hn⟩
    | succ n ih =>
      rcases le_total u (knot (n + 1)) with hl | hr
      · obtain ⟨j, hj, hju⟩ := ih hl
        exact ⟨j, Nat.lt_succ_of_lt hj, hju⟩
      · exact ⟨n + 1, Nat.lt_succ_self _, hr, hn⟩
  exact cover 19 (by norm_num [knot]; exact hu.2)

theorem cell_bounds {j : ℕ} (hj : j < 20) :
    0 ≤ knot j ∧ knot j < knot (j + 1) ∧ knot (j + 1) ≤ 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg j) (by norm_num), ?_, ?_⟩
  · rw [knot_step]
    linarith
  · have h : ((j + 1 : ℕ) : ℝ) ≤ 20 := by exact_mod_cast (show j + 1 ≤ 20 from hj)
    unfold knot
    linarith

/-- Shifting the target line by δ/rate preserves its derivative. -/
theorem line_deriv (A : ℕ → ℝ) (j : ℕ) (δ u : ℝ) :
    HasDerivAt (fun x => line A j x + δ / rate) (slope A j) u := by
  have h := ((((hasDerivAt_id' u).sub_const (knot j)).const_mul (slope A j)).const_add
    (A j)).add_const (δ / rate)
  rw [mul_one] at h
  exact h

theorem line_shift (A : ℕ → ℝ) (j : ℕ) (δ u : ℝ) :
    rate * (line A j u + δ / rate) = rate * line A j u + δ := by
  rw [mul_add, mul_div_cancel₀ _ (show rate ≠ 0 by norm_num [rate])]

/-- A common additive surplus at the 21 knots propagates to every point of [0,1].
The sign of δ is arbitrary. No regularity of H beyond interpolation is required. -/
theorem marked_twenty {G H : ℝ → ℝ} {A : ℕ → ℝ} {δ : ℝ}
    (hI : Interpolates A H)
    (hs : ∀ j : ℕ, j < 20 → slope A j ≤ 1 / 1000)
    (hFc : ContinuousOn (weighted G) (Icc 0 1))
    (hF : DifferentiableOn ℝ (weighted G) (Ioo 0 1))
    (hF' : DifferentiableOn ℝ (deriv (weighted G)) (Ioo 0 1))
    (h2 : ∀ u ∈ Ioo (0 : ℝ) 1, deriv (deriv (weighted G)) u ≤ -1 / 30000)
    (hgrid : ∀ j : ℕ, j ≤ 20 → rate * A j + δ ≤ G (scale * knot j))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : rate * H u + δ ≤ G (scale * u) := by
  obtain ⟨j, hj, hju⟩ := grid_cover hu
  obtain ⟨hl, hlr, hr⟩ := cell_bounds hj
  have hclosed : Icc (knot j) (knot (j + 1)) ⊆ Icc (0 : ℝ) 1 :=
    fun _ hx => ⟨hl.trans hx.1, hx.2.trans hr⟩
  have hopen : Ioo (knot j) (knot (j + 1)) ⊆ Ioo (0 : ℝ) 1 :=
    fun _ hx => ⟨hl.trans_lt hx.1, hx.2.trans_le hr⟩
  have hlower := target_bound (c := rate) (p := weightSlope)
    (by norm_num [rate]) (by norm_num [rate])
    (by norm_num [weightSlope, scale, base]) (by norm_num [weightSlope, scale, base]) (hs j hj)
  rw [hI j hj u hju, ← line_shift]
  refine weighted_affine_chord (G := fun t => G (scale * t))
    (H := fun t => line A j t + δ / rate) (w := weight) (p := weightSlope)
    (d := slope A j) hlr (fun _ ht => weight_pos (hclosed ht))
    (fun t _ => (weight_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (line_deriv A j δ t).continuousAt.continuousWithinAt)
    (fun t _ => weight_deriv t) (fun t _ => line_deriv A j δ t)
    (hFc.mono hclosed) (hF.mono hopen) (hF'.mono hopen)
    (fun t ht => (h2 t (hopen ht)).trans hlower) ?_ ?_ hju
  · rw [line_shift, show line A j (knot j) = A j by simp [line]]
    exact hgrid j hj.le
  · have he : line A j (knot (j + 1)) = A (j + 1) := by
      unfold line slope
      rw [knot_step]
      ring
    rw [line_shift, he]
    exact hgrid (j + 1) hj

/-- Numerators n_(45277 + 22 j) from the v2 witness for 0 ≤ j ≤ 20.
Only those 21 entries are used. The file-to-table comparison is an external check. -/
def numerator : ℕ → ℕ
  | 0 => 21998319897927978
  | 1 => 21999083414249832
  | 2 => 21999175548280216
  | 3 => 21999262904816912
  | 4 => 21999345465970554
  | 5 => 21999423213780276
  | 6 => 21999496130213316
  | 7 => 21999564197164664
  | 8 => 21999627396456622
  | 9 => 21999685709838430
  | 10 => 21999739118985870
  | 11 => 21999787605500870
  | 12 => 21999831150911086
  | 13 => 21999869736669506
  | 14 => 21999903344154010
  | 15 => 21999931954667040
  | 16 => 21999955549435072
  | 17 => 21999974109608308
  | 18 => 21999987616260170
  | 19 => 21999996050386926
  | 20 => 22000000000000000
  | _ => 0

noncomputable def height (j : ℕ) : ℝ := (numerator j : ℝ) / (22 * 10 ^ 15)

/-- Check all twenty adjacent differences using the kernel and rescale to u. -/
theorem height_slope (j : ℕ) (hj : j < 20) : slope height j ≤ 1 / 1000 := by
  have htable : ∀ i : Fin 20,
      numerator (i.val + 1) ≤ numerator i.val + 1100000000000 := by decide
  have hd : numerator (j + 1) ≤ numerator j + 1100000000000 := htable ⟨j, hj⟩
  have h : (numerator (j + 1) : ℝ) ≤ (numerator j : ℝ) + 1100000000000 :=
    by exact_mod_cast hd
  unfold slope height
  linarith

/-- The archived knot heights, with a uniform additive surplus δ. -/
theorem marked_witness {G H : ℝ → ℝ} {δ : ℝ}
    (hI : Interpolates height H)
    (hFc : ContinuousOn (weighted G) (Icc 0 1))
    (hF : DifferentiableOn ℝ (weighted G) (Ioo 0 1))
    (hF' : DifferentiableOn ℝ (deriv (weighted G)) (Ioo 0 1))
    (h2 : ∀ u ∈ Ioo (0 : ℝ) 1, deriv (deriv (weighted G)) u ≤ -1 / 30000)
    (hgrid : ∀ j : ℕ, j ≤ 20 → rate * height j + δ ≤ G (scale * knot j))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : rate * H u + δ ≤ G (scale * u) :=
  marked_twenty hI height_slope hFc hF hF' h2 hgrid hu

/-- Apply the two analytic contributions of the paper to all twenty intervals. -/
theorem marked_witness_of_budgets {G H P M : ℝ → ℝ} {δ : ℝ}
    (hI : Interpolates height H)
    (hFc : ContinuousOn (weighted G) (Icc 0 1))
    (hF : DifferentiableOn ℝ (weighted G) (Ioo 0 1))
    (hF' : DifferentiableOn ℝ (deriv (weighted G)) (Ioo 0 1))
    (h2 : ∀ u ∈ Ioo (0 : ℝ) 1,
      deriv (deriv (weighted G)) u ≤ (2 * P u + M u) / (4 * rate))
    (hP : ∀ u ∈ Ioo (0 : ℝ) 1, P u ≤ -64 / 10 ^ 6)
    (hM : ∀ u ∈ Ioo (0 : ℝ) 1, M u ≤ 25 / 10 ^ 6)
    (hgrid : ∀ j : ℕ, j ≤ 20 → rate * height j + δ ≤ G (scale * knot j))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : rate * H u + δ ≤ G (scale * u) := by
  refine marked_witness hI hFc hF hF' ?_ hgrid hu
  intro t ht
  exact curvature_bound (by norm_num [rate]) (by norm_num [rate])
    (h2 t ht) (hP t ht) (hM t ht)

/-- Interpolation recovers every knot, including the final right endpoint. -/
theorem Interpolates.at_knot {A : ℕ → ℝ} {H : ℝ → ℝ} (hI : Interpolates A H)
    (j : ℕ) (hj : j ≤ 20) : H (knot j) = A j := by
  rcases lt_or_eq_of_le hj with hj' | rfl
  · rw [hI j hj' _ (left_mem_Icc.mpr (cell_bounds hj').2.1.le)]
    simp [line]
  · have hj' : 19 < (20 : ℕ) := by decide
    rw [hI 19 hj' _ (right_mem_Icc.mpr (cell_bounds hj').2.1.le)]
    unfold line slope
    rw [knot_step]
    change A 19 + 20 * (A 20 - A 19) * (knot 19 + 1 / 20 - knot 19) = A 20
    ring

/-- All stored knot heights lie in [9/10,1]. -/
theorem height_range (j : ℕ) (hj : j ≤ 20) : 9 / 10 ≤ height j ∧ height j ≤ 1 := by
  have htable : ∀ i : Fin 21, 19800000000000000 ≤ numerator i.val ∧
      numerator i.val ≤ 22000000000000000 := by decide
  obtain ⟨hl, hr⟩ := htable ⟨j, Nat.lt_succ_of_le hj⟩
  have hl' : (19800000000000000 : ℝ) ≤ (numerator j : ℝ) := by exact_mod_cast hl
  have hr' : (numerator j : ℝ) ≤ (22000000000000000 : ℝ) := by exact_mod_cast hr
  unfold height
  constructor <;> linarith

/-- The interpolated target is a positive denominator everywhere, including knots. -/
theorem Interpolates.height_bounds {H : ℝ → ℝ} (hI : Interpolates height H)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 < H u ∧ H u ≤ 1 := by
  obtain ⟨j, hj, hju⟩ := grid_cover hu
  let t := 20 * (u - knot j)
  have ht : 0 ≤ t := by dsimp [t]; linarith [hju.1]
  have ht' : 0 ≤ 1 - t := by dsimp [t]; linarith [hju.2, knot_step j]
  have hh : H u = (1 - t) * height j + t * height (j + 1) := by
    rw [hI j hj u hju]
    unfold line slope
    dsimp [t]
    ring
  obtain ⟨hl, hl'⟩ := height_range j hj.le
  obtain ⟨hr, hr'⟩ := height_range (j + 1) hj
  rw [hh]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl ht', mul_le_mul_of_nonneg_left hr ht]
  · linarith only [mul_le_mul_of_nonneg_left hl' ht', mul_le_mul_of_nonneg_left hr' ht]

/-- Propagate a decreasing affine margin. Adding η(1-u)/rate to the target
reduces every slope, so the same curvature comparison applies. -/
theorem marked_tilt {G H : ℝ → ℝ} {δ η : ℝ}
    (hI : Interpolates height H)
    (hFc : ContinuousOn (weighted G) (Icc 0 1))
    (hF : DifferentiableOn ℝ (weighted G) (Ioo 0 1))
    (hF' : DifferentiableOn ℝ (deriv (weighted G)) (Ioo 0 1))
    (h2 : ∀ u ∈ Ioo (0 : ℝ) 1, deriv (deriv (weighted G)) u ≤ -1 / 30000)
    (hη : 0 ≤ η)
    (hgrid : ∀ j : ℕ, j ≤ 20 → rate * height j + δ + η * (1 - knot j) ≤ G (scale * knot j))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    rate * H u + δ + η * (1 - u) ≤ G (scale * u) := by
  let q := η / rate
  let A := fun j => height j + q * (1 - knot j)
  let K := fun v => H v + q * (1 - v)
  have hq : 0 ≤ q := div_nonneg hη (by norm_num [rate])
  have hs (j : ℕ) : slope A j = slope height j - q := by
    unfold slope
    dsimp [A]
    rw [knot_step]
    ring
  have hk : Interpolates A K := by
    intro j hj v hv
    change H v + q * (1 - v) = A j + slope A j * (v - knot j)
    rw [hs, hI j hj v hv]
    unfold line
    dsimp [A]
    ring
  have hs' (j : ℕ) (hj : j < 20) : slope A j ≤ 1 / 1000 := by
    rw [hs]
    exact (sub_le_self _ hq).trans (height_slope j hj)
  have shift (z v : ℝ) :
      rate * (z + q * (1 - v)) + δ = rate * z + δ + η * (1 - v) := by
    have hmul : rate * q = η := mul_div_cancel₀ _ (by norm_num [rate])
    rw [mul_add, ← mul_assoc rate q, hmul]
    ring
  have hknot (j : ℕ) (hj : j ≤ 20) : rate * A j + δ ≤ G (scale * knot j) := by
    dsimp [A]
    rw [shift]
    exact hgrid j hj
  rw [← shift]
  exact marked_twenty hk hs' hFc hF hF' h2 hknot hu

/-- The reduced fractions produced by the moment and cellwise evaluators.
The analytic connection to G is explicit in the samples hypothesis. -/
noncomputable def sample : ℕ → ℝ
  | 0 => 197251747979225947232561892370155708787531361145906638067503942644820458089170876235696431458827939858851617724795330511792837498712229222570303 / 339801162231960217066615681788125446892806126103275337164204842309729562448882337133202048772416733634513788785788140675898986725376000000000000
  | 1 => 32166519638635392922715272648138944440342492969838214416936632913139191403192849318365877018196531135747137583096435815674675235000898091597636826709150046727338296590470296749522510402698039894817035709643749981097371 / 55412297880747891466507786903670817384026525786678067316313280502307933773533677220122872632305390192394740246562046900885644426808715106276740152844590589104978436320017608840316939534685754510497598668800000000000000
  | 2 => 5550454676782567160749763150542808934019296700830951684265306884480130927396836296094903957848742166825742497612745179585748094833043791417679405734994882855124179723008027944105474429999960718596852388471575313 / 9561561626160619097027247206818187181668326985871194535275581682078957885060835256222984597428638015055274769154701231540117250251258121571321257576476165637837266445063211897561298692830065904844800000000000000
  | 3 => 174593031166263449910726657525922516941392286842345012988639369856621519148323939959590731498676185582368160907707227072803123656710315768642699794145955038234134615356322485163620086975060909638310980892343456233331 / 300763720319524174211935133188798719210100382583030961317345078052495250282552604192203690609955740350897533633803942801677199997663664055826278434326542360280435507024055893587459938256578709631585484800000000000000
  | 4 => 33894920351543860488068301295625493884023473156689443301453708838009906589678334620201874685048028653453417095382964870575346589593033337593531666594823316762578847078887845507798487967746694029064202614705709823 / 58389066381000009953212430071240695510158643271906405936617841008326992154089569661163336935627801798815457866037812356600509494590297779806719651665632622183978885015970335512332093479834216090828800000000000000
  | 5 => 13875542624259673388301741629126692983681298132631499819050759016964210309211776146876547316425150177371775070553963956679885274845511483735586747782505950205596251247883520659971889098158284858612579612609740244023 / 23902611592096233803494976758515483439250530671911854055317293779231854153266817360786839971600956763869745928242935993783816234277784036837701356729963407134262017530952954481035112762025862707934134272000000000000
  | 6 => 280225786225166952081016284497635355848975178574965856974370576798895860301655864383092709542286859678026049333898804582184562069967662451714171574500026505969364404245976389523561702904956911060613724322592981913 / 482727494474965234772563566612646270601830059252130473136083724014862558343956666561746612883501311974523376146413089882423014867357886547533276864615862082571859387212464965979865559097302651712307200000000000000
  | 7 => 65960445962008289615599631771656922945550973627703351795257278145877306760630886017361704419793646554227697584837095503732217720209807260402359688150829403813155519377268713212398338064099409925219217797572595031033539 / 113625597151650555387837566360024654050070204891343073733716590711271681993068197728149552216105118795681604639823970100332027651715482041919777942082135630606459334609568150866294139581790610818591579176960000000000000
  | 8 => 1618799199024616159764299681828840428304089660220381987326050921357493736097673027333992183674872744709909888514400418781412494077842265762781697080484193412866647100808008418987492011826481986838006735105917703072849 / 2788587835775351098721280009777469631116641262838586663846658305841302742252293207070724890770579155522950111028088861553400724150355073640046944460386394860504665403340108751219250997617359450220055756800000000000000
  | 9 => 7388328682903006299836596613103824965481717498982505457484316898032791423888313378801747258213723858162668229920029116390783797689971864691469328846665413006075266177460786793259648478173792188419763175420758697382837 / 12727303604292487286101313247022818841606673445514047193118209427487019035496490690872161251232641240057021141801011246504273947787624848577417544822509391257300627658885482430834808939472253890361661849600000000000000
  | 10 => 726187964782782980811566875965361324778090532578372667698545836016751836390768401107138279379788899450369625747853243048559013743585263840093343018122157555590602451967159519428629471407185011712699193504569161 / 1250944924106654123731508960186094229422566407731227398585136767108223398094683594573169314589171548863562862086398417168698816261192004292367754501134104563294909985297746294071031176140580689281024000000000000
  | 11 => 6488672522475035932769421709848951372401635486916094680202155575423489450696479045509615497740943887605062653592495570674241177389641184771982168388928644409456214758517369001403177702107564808775934290210699535149018021 / 11177483599709959626718321064425902816236094158432944964539254214336608804492569357916097147510017413502209949259605256925607435271540836015630394029783910468696053148722872290267284418462232616424020797030400000000000000
  | 12 => 5780053234337290889501446051277487919684195262401913897608196388460482049780541676866656704356855773670940054938595704196311159525975369266309009408501290721130535077788136794583320081123728112034126822395997 / 9956785787679299239028283513099217175669030729034768810544285473839835205108786551345252399036887391621377502341606516995696843206932641700844532499841640902777492145120321287945766113333844377600000000000000
  | 13 => 23195702131956049745829767244890621727862251952127587292699664192924744873616487449200527062401536361649105357349711916174651494105785077568870636229862801876828624125886452518743026561597575582207650431155823 / 39957111618800895855405666183579634451103398650781427932124929581379242194329940171213015677003402621132320377810224608741384802988363107678631623715729319096575470281184418240977908688814562344960000000000000
  | 14 => 198416888805684471590771651809801026631293859488495246825624431862653581480168477324991040836005788190625741894186597893665461247840297490296275035736285119179755382326796672436941761866322722313742489944385295206038539 / 341794079638488098784806372631627385528678029002226758763064941727694006989571799065593658570729729742271194441699432327949589419348770813497477103006246170712889835465021241583109372184428518554412567756800000000000000
  | 15 => 26562756734100087442546134687862109254160093757785682040872537814932672790795155714476066893928744426662772333924003109104658087362187127024920381866408032668974368265349440851842500305144767937184497563969447739 / 45757098793764356471190325510050494534459893538334729351897536830573587197269584203662218168764814756074583981466170808976488163517751086812018488701956369797985270391425197379090849061603899024080896000000000000
  | 16 => 4319044915125594832199956479462138441285118346764769147368616430336888264411446942786962305187482220603259737182976396751894652845809722048076733538336128720401709835597178031713376612100996267735782419661327707 / 7439994082658320800999531011222498796803056849882622201444360826105867100878198161748614422803339791480090137922678294707277149990569479272496897429476124650214820236149753219908201208594817246822400000000000000
  | 17 => 2485026355790445322950111741220552571054799888463188391716140365026502375625917698270091716757090490063336656482350917455620271032425901674606293450374077554096658732325174133423815392296778873879660928813018599075878653 / 4280706996027600137636484673921346940903856852543443187969487681910618533036625380317280406963088330949459422009682522412305878355573473885964059097121970541022100866203871253881344278799874323902071759175680000000000000
  | 18 => 4116696551121922689574124737320053211922468418782296282131419611870511261117985609436036488679173610918648973347716506497067331180234144253062262405584954822299038369886764782469812243104680833400077043754022384803 / 7091418111764558524630394153339224295418757304044700390933059620861708591903860338805818902000459382297341426041002783665122834702729501838757902224240507392721060983813769498949561615118264083205324800000000000000
  | 19 => 907079180346481965860928828637414652783600480863536584081973183302712717959062714583285544058195734442331097937885180070411629029472426734241726985302322653826874192994446242021087468001404951117229196186137336472657379 / 1562533255087254769949100157706375762433754050129815470797048120719530830619978968317145614994009706037369826395710167168727946841841122757205901040233575763003020958560908424110669819178727698190841361203200000000000000
  | 20 => 64979601834965825709532711646053412153557536806729215712383059930405155912799950907553173935893234680024175773142392900626967659336241983358660640158708280253171644043 / 111933749050952995160652816745280266789668416974603016594190466013191251421656028917120388293216718033860636571414775418325970203546574089272428039503872000000000000000
  | _ => 0

noncomputable def margin : ℝ := sample 20 - rate

/-- The slope parameter forced by contact at 1/20 with the endpoint fixed. -/
noncomputable def tilt : ℝ := (sample 1 - rate * height 1 - margin) * 20 / 19

theorem margin_bin :
    3076380659810094 / 10 ^ 25 < margin ∧ margin < 3076380659810095 / 10 ^ 25 := by
  norm_num [margin, sample, rate]

theorem tilt_bin :
    167429493069290730 / 10 ^ 25 < tilt ∧ tilt < 167429493069290731 / 10 ^ 25 := by
  norm_num [tilt, margin, sample, rate, height, numerator]

/- This is a finite calculation in the real numbers with exact rational constants. -/
set_option maxHeartbeats 6000000 in
theorem table_tilt (j : ℕ) (hj : j ≤ 20) :
    rate * height j + margin + tilt * (1 - knot j) ≤ sample j := by
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [sample, margin, tilt, rate, height, numerator, knot]

/-- The endpoint equality and the equality at 1/20 leave no room for a larger tilt. -/
theorem tilt_contact {G H : ℝ → ℝ} (hI : Interpolates height H)
    (samples : ∀ j : ℕ, j ≤ 20 → G (scale * knot j) = sample j) :
    H 1 = 1 ∧ G scale = sample 20 ∧
    G (scale * knot 1) - rate * H (knot 1) = margin + tilt * (1 - knot 1) := by
  have h := hI.at_knot 20 (by decide)
  have g := samples 20 (by decide)
  rw [show knot 20 = 1 by norm_num [knot]] at h g
  rw [mul_one] at g
  refine ⟨h.trans (by norm_num [height, numerator]), g, ?_⟩
  rw [hI.at_knot 1 (by decide), samples 1 (by decide)]
  norm_num [knot, tilt]
  ring

theorem tilt_optimal {G H : ℝ → ℝ} (hI : Interpolates height H)
    (samples : ∀ j : ℕ, j ≤ 20 → G (scale * knot j) = sample j)
    {c : ℝ} (h : ∀ u ∈ Icc (0 : ℝ) 1,
      margin + c * (1 - u) ≤ G (scale * u) - rate * H u) : c ≤ tilt := by
  have he := (tilt_contact hI samples).2.2
  have hi := h (knot 1) (by constructor <;> norm_num [knot])
  rw [he] at hi
  exact le_of_mul_le_mul_right (le_of_add_le_add_left hi) (by norm_num [knot])

/-- Simultaneous exact extrema and the best affine tilt for the fixed operator.
The hypotheses separate calculus from the finite table and the theorem. -/
theorem sharp_minima {G H : ℝ → ℝ}
    (hI : Interpolates height H)
    (hFc : ContinuousOn (weighted G) (Icc 0 1))
    (hF : DifferentiableOn ℝ (weighted G) (Ioo 0 1))
    (hF' : DifferentiableOn ℝ (deriv (weighted G)) (Ioo 0 1))
    (h2 : ∀ u ∈ Ioo (0 : ℝ) 1, deriv (deriv (weighted G)) u ≤ -1 / 30000)
    (samples : ∀ j : ℕ, j ≤ 20 → G (scale * knot j) = sample j)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    margin + tilt * (1 - u) ≤ G (scale * u) - rate * H u ∧
    0 < H u ∧
    sample 20 ≤ G (scale * u) / H u ∧
    (G (scale * u) - rate * H u = margin ↔ u = 1) ∧
    (G (scale * u) / H u = sample 20 ↔ u = 1) := by
  have ht : 0 < tilt := by linarith only [tilt_bin.1]
  have hm : 0 < margin := by linarith only [margin_bin.1]
  have hgrid (j : ℕ) (hj : j ≤ 20) :
      rate * height j + margin + tilt * (1 - knot j) ≤ G (scale * knot j) := by
    rw [samples j hj]
    exact table_tilt j hj
  have hb := marked_tilt hI hFc hF hF' h2 ht.le hgrid hu
  obtain ⟨hp, hle⟩ := hI.height_bounds hu
  have hv : sample 20 * H u ≤ rate * H u + margin := by
    have h := mul_le_mul_of_nonneg_left hle hm.le
    unfold margin at h ⊢
    linarith only [h]
  have hnon := mul_nonneg ht.le (sub_nonneg.mpr hu.2)
  have strict (hlt : u < 1) : rate * H u + margin < G (scale * u) := by
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos ht (sub_pos.mpr hlt))) hb
  obtain ⟨hone, ge, _⟩ := tilt_contact hI samples
  refine ⟨by linarith only [hb], hp, (le_div_iff₀ hp).mpr ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact hv.trans ((le_add_of_nonneg_right hnon).trans hb)
  · intro h
    rcases lt_or_eq_of_le hu.2 with hlt | heq
    · linarith only [strict hlt, h]
    · exact heq
  · rintro rfl
    rw [mul_one, hone, mul_one, ge]
    rfl
  · intro h
    rcases lt_or_eq_of_le hu.2 with hlt | heq
    · exact False.elim ((ne_of_gt ((lt_div_iff₀ hp).mpr (hv.trans_lt (strict hlt)))) h)
    · exact heq
  · rintro rfl
    rw [mul_one, hone, div_one, ge]

end MarkedChord

#print axioms MarkedChord.weight_deriv
#print axioms MarkedChord.weight_pos
#print axioms MarkedChord.knot_step
#print axioms MarkedChord.grid_cover
#print axioms MarkedChord.cell_bounds
#print axioms MarkedChord.line_deriv
#print axioms MarkedChord.line_shift
#print axioms MarkedChord.marked_twenty
#print axioms MarkedChord.height_slope
#print axioms MarkedChord.marked_witness
#print axioms MarkedChord.marked_witness_of_budgets
#print axioms MarkedChord.Interpolates.at_knot
#print axioms MarkedChord.height_range
#print axioms MarkedChord.Interpolates.height_bounds
#print axioms MarkedChord.marked_tilt
#print axioms MarkedChord.margin_bin
#print axioms MarkedChord.tilt_bin
#print axioms MarkedChord.table_tilt
#print axioms MarkedChord.tilt_contact
#print axioms MarkedChord.tilt_optimal
#print axioms MarkedChord.sharp_minima
