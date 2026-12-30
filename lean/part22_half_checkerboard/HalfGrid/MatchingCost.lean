-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
public import HalfGrid.Reference
public import HalfGrid.Taylor
public import HalfGrid.Boundary
@[expose] public section
namespace HalfGrid

noncomputable section
open Finset

/-- Energy change from the reference sites to the particles, at one displacement. -/
def matchSum {C τ : ℝ} {L : ℕ} {D : Finset G} {n : G → ℕ}
    (P : RefData C τ L D n) (a : ℝ) (v : G) : ℝ :=
  ∑ d ∈ matchingStarts D n v,
    (gauss a (P.w d v) - gauss a (P.zSite (d+v) - P.zSite d))

/-- For large rates, the entire segment is separated from the origin, so the
first derivative estimate can be summed absolutely. -/
theorem matching_large (C : ℝ) (hC : 0 < C) :
    ∃ g : G → ℝ, (∀ v, 0 ≤ g v) ∧ Summable g ∧
      ∀ a : ℝ, 1 ≤ a → ∀ {τ : ℝ} {L : ℕ} {D : Finset G} {n : G → ℕ}
        (P : RefData C τ L D n), 0 < τ → τ ≤ 1/100 → 0 < L → τ*L ≤ 1 →
        τ + 1/(L : ℝ) ≤ refThreshold C → FS (countR n) →
        ∀ v ≠ 0, |matchSum P a v| ≤ g v *
          (Real.exp (-1.6*a) * (defect D roots labels n + coordBoundary D)) := by
  obtain ⟨K, c, hK, hc, h⟩ := gauss_matching_large
  refine ⟨fun v => K * (20 + 2*C) * ((1 + ‖embed v‖)^2 * Real.exp (-c * ‖embed v‖^2)),
    fun _ => by positivity, (summable_gauss_poly c hc 2).mul_left _, ?_⟩
  intro a ha τ L D n P hτ hτ₁ hL hτL hs hn v hv
  have hSum := P.sum_norm_ell_le hC hτ hL hτL hn (matchingStarts D n v) v
    (fun _ hd => mem_matchingStarts.mp hd)
  let A := K * Real.exp (-1.6*a) * Real.exp (-c * ‖embed v‖^2)
  have hA : 0 ≤ A := by unfold A; positivity
  unfold matchSum
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ A * ∑ d ∈ matchingStarts D n v, ‖P.ell d v‖ := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd, he, hm⟩ := mem_matchingStarts.mp hd
      have hseg := P.segment_separation hC hτ hτ₁ hL hs hv hd he hm
      rw [abs_sub_comm, ← P.w_add_ell]
      exact h a ha (P.w d v) (embed v) (P.ell d v)
        (fun t ht => (hseg t ht).2) (fun t ht => (hseg t ht).1)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hSum hA).trans_eq (by unfold A; ring)

variable {C τ : ℝ} {L : ℕ} {D : Finset G} {n : G → ℕ}

/-- The nonmatching term and the frame drift have complementary small factors. -/
private theorem linear_cost_le (hC : 0 < C) (hτ : 0 < τ) (L : ℕ) (v : G)
    {B J J₀ : ℝ} (hB : 0 ≤ B) (hJ₀ : 0 ≤ J₀) (hJ : J₀ ≤ J) :
    B + 2 * coordLength v / L * (6 * (1 + coordLength v) * J₀) +
      2*C * (τ * L) * (1 + ‖embed v‖)^2 * J ≤
    (4800 + 2*C) * (1 + ‖embed v‖)^2 * ((1/(L : ℝ) + τ*L) * J + B) := by
  let R := 1 + ‖embed v‖
  have hc : coordLength v ≤ 20 * ‖embed v‖ := coord_le_norm v
  have h₁ : coordLength v ≤ 20 * R := by unfold R; linarith only [hc]
  have h₂ : 1 + coordLength v ≤ 20 * R := by unfold R; linarith only [hc]
  have h₀ := coordLength_nonneg v
  have hJ' := hJ₀.trans hJ
  have hK : 1 ≤ (4800 + 2*C) * R^2 :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hC])
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  calc
    _ ≤ B + 2 * (20 * R) / L * (6 * (20 * R) * J) +
        2*C * (τ * L) * R^2 * J := by gcongr
    _ = B + 4800 * R^2 * (1/(L : ℝ) * J) + 2*C * R^2 * (τ*L * J) := by ring
    _ ≤ (4800 + 2*C) * R^2 * B + (4800 + 2*C) * R^2 * (1/(L : ℝ) * J) +
        (4800 + 2*C) * R^2 * (τ*L * J) := by
      refine add_le_add (add_le_add (le_mul_of_one_le_left hB hK) ?_) ?_
      · gcongr
        exact le_add_of_nonneg_right (by positivity)
      · gcongr
        exact le_add_of_nonneg_left (by norm_num)
    _ = _ := by unfold R; ring

/-- Pull the averaged label change back to one fixed frame before summing.
Only the drift of the residuals needs an absolute bound. -/
private theorem matching_frame_linear (P : RefData C τ L D n) (hC : 0 < C) (hτ : 0 < τ)
    (hL : 0 < L) (hn : FS (countR n)) (v : G) (U : E) :
    |∑ d ∈ matchingStarts D n v, inner ℝ (P.O d U) (P.ell d v)| ≤
      ‖U‖ * ((4800 + 2*C) * (1 + ‖embed v‖)^2 *
        ((1/(L : ℝ) + τ*L) * (defect D roots labels n + coordBoundary D) +
          outsideError D (raw D n) L v)) := by
  let s := raw D n
  let T := matchingStarts D n v
  let drift (d : G) := P.O d (boxResidual L s (d+v)) - P.O (d+v) (boxResidual L s (d+v))
  have heq : (∑ d ∈ T, inner ℝ (P.O d U) (P.ell d v)) =
      (∑ d ∈ T, inner ℝ U (boxAvg L s (d+v) - boxAvg L s d)) +
      ∑ d ∈ T, inner ℝ (P.O d U) (drift d) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨hd, he, hm⟩ := mem_matchingStarts.mp hd
    rw [P.ell_eq hd he hm, inner_add_right, LinearIsometryEquiv.inner_map_map]
  have hd : |∑ d ∈ T, inner ℝ (P.O d U) (drift d)| ≤ ‖U‖ * ∑ d ∈ T, ‖drift d‖ := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
    simpa only [LinearIsometryEquiv.norm_map] using abs_real_inner_le_norm (P.O d U) (drift d)
  rw [heq]
  refine (abs_add_le _ _).trans ((add_le_add
    (matching_linear_bound D n hn s (raw_finite D n) (norm_raw_le D n) hL v U)
    (hd.trans (mul_le_mul_of_nonneg_left (P.sum_norm_drift_le hC hτ hL hn T v)
      (norm_nonneg U)))).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (linear_cost_le hC hτ L v (outsideError_nonneg _ _ _ _)
    (PairBound.defect_nonneg _ _ _ _) (le_add_of_nonneg_right (coordBoundary_nonneg _)))
    (norm_nonneg U)

/-- One factor of the quadratic remainder can be estimated uniformly and
the other summed, giving a fourth-degree polynomial in the displacement. -/
private theorem matching_quadratic (P : RefData C τ L D n) (hC : 0 < C) (hτ : 0 < τ)
    (hL : 0 < L) (hτL : τ*L ≤ 1) (hn : FS (countR n)) (v : G) :
    ∑ d ∈ matchingStarts D n v, (‖P.w d v - P.O d (embed v)‖ * ‖P.ell d v‖ + ‖P.ell d v‖^2) ≤
      refBound C * (20 + 2*C) * (1 + ‖embed v‖)^4 *
        ((1/(L : ℝ) + τ*L) * (defect D roots labels n + coordBoundary D) +
          outsideError D (raw D n) L v) := by
  have hb := refBound_pos hC
  let B := refBound C * (τ + 1/(L : ℝ)) * (1 + ‖embed v‖)^2
  have hB : 0 ≤ B := by unfold B; positivity
  have hSum := P.sum_norm_ell_le hC hτ hL hτL hn (matchingStarts D n v) v
    (fun _ hd => mem_matchingStarts.mp hd)
  calc
    _ ≤ B * ∑ d ∈ matchingStarts D n v, ‖P.ell d v‖ := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd, he, hm⟩ := mem_matchingStarts.mp hd
      rw [pow_two, ← add_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      refine (add_le_add (P.w_error hC hτ hd he hm) (P.ell_sup hC hτ hL hd he hm)).trans ?_
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      unfold refBound
      linarith only [hτ, show 0 ≤ C * (1/(L : ℝ)) by positivity]
    _ ≤ refBound C * (20 + 2*C) * (1 + ‖embed v‖)^4 *
        ((τ + 1/(L : ℝ)) * (defect D roots labels n + coordBoundary D)) :=
      (mul_le_mul_of_nonneg_left hSum hB).trans_eq (by unfold B; ring)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg ?_ (outsideError_nonneg _ _ _ _))
        (by positivity)
      apply mul_le_mul_of_nonneg_right _ (add_nonneg (PairBound.defect_nonneg _ _ _ _)
        (coordBoundary_nonneg D))
      rw [add_comm τ]
      exact add_le_add le_rfl (le_mul_of_one_le_right hτ.le
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hL.ne'))

private theorem matching_gradient {l u a : ℝ} (hl : 0 < l) (ha : a ∈ Set.Icc l u)
    (P : RefData C τ L D n) (hC : 0 < C) (hτ : 0 < τ) (hL : 0 < L)
    (hn : FS (countR n)) (v : G) :
    |∑ d ∈ matchingStarts D n v,
      inner ℝ (P.O d ((-2 * a * gauss a (embed v)) • embed v)) (P.ell d v)| ≤
      2*u * (4800 + 2*C) * ((1 + ‖embed v‖)^3 * Real.exp (-l * ‖embed v‖^2)) *
        ((1/(L : ℝ) + τ*L) * (defect D roots labels n + coordBoundary D) +
          outsideError D (raw D n) L v) := by
  have ha₀ := hl.trans_le ha.1
  have hu := ha₀.trans_le ha.2
  have hU : ‖(-2 * a * gauss a (embed v)) • embed v‖ ≤
      2*u * Real.exp (-l * ‖embed v‖^2) * (1 + ‖embed v‖) := by
    rw [norm_smul, Real.norm_eq_abs, neg_mul, neg_mul, abs_neg, gauss,
      abs_of_nonneg (by positivity)]
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg ha.1) (sq_nonneg ‖embed v‖))
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha.2 (by norm_num)) hexp
      (by positivity) (by positivity)) (le_add_of_nonneg_left zero_le_one)
      (norm_nonneg _) (by positivity)
  have hJ := PairBound.defect_nonneg D roots labels n
  have hD := coordBoundary_nonneg D
  have hB := outsideError_nonneg D (raw D n) L v
  refine (matching_frame_linear P hC hτ hL hn v _).trans ?_
  exact (mul_le_mul_of_nonneg_right hU (by positivity)).trans_eq (by ring)

/-- On a compact interval of rates, cancellation in the linear term leaves
a small multiple of the defect and a separately weighted boundary error. -/
theorem matching_compact (C l u : ℝ) (hC : 0 < C) (hl : 0 < l) (hu : l ≤ u) :
    ∃ g : G → ℝ, (∀ v, 0 ≤ g v) ∧ Summable g ∧
      ∀ a ∈ Set.Icc l u, ∀ {τ : ℝ} {L : ℕ} {D : Finset G} {n : G → ℕ}
        (P : RefData C τ L D n), 0 < τ → τ ≤ 1/100 → 0 < L → τ*L ≤ 1 →
        τ + 1/(L : ℝ) ≤ refThreshold C → FS (countR n) →
        ∀ v ≠ 0, |matchSum P a v| ≤ g v *
          ((1/(L : ℝ) + τ*L) * (defect D roots labels n + coordBoundary D) +
            outsideError D (raw D n) L v) := by
  obtain ⟨K, c, hK, hc, h⟩ := gauss_matching_compact hl hu
  have hu₀ := hl.trans_le hu
  have hb := refBound_pos hC
  refine ⟨fun v =>
    K * refBound C * (20 + 2*C) * ((1 + ‖embed v‖)^4 * Real.exp (-c * ‖embed v‖^2)) +
    2*u * (4800 + 2*C) * ((1 + ‖embed v‖)^3 * Real.exp (-l * ‖embed v‖^2)),
    fun _ => by positivity,
    ((summable_gauss_poly c hc 4).mul_left _).add ((summable_gauss_poly l hl 3).mul_left _), ?_⟩
  intro a ha τ L D n P hτ hτ₁ hL hτL hs hn v hv
  let U := (-2 * a * gauss a (embed v)) • embed v
  let lin (d : G) := inner ℝ (P.O d U) (P.ell d v)
  let diff (d : G) := gauss a (P.zSite (d+v) - P.zSite d) - gauss a (P.w d v)
  let T := matchingStarts D n v
  have heq : -matchSum P a v = (∑ d ∈ T, (diff d - lin d)) + ∑ d ∈ T, lin d := by
    rw [sum_sub_distrib, sub_add_cancel, matchSum, ← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => neg_sub _ _
  rw [← abs_neg, heq, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ (matching_gradient hl ha P hC hτ hL hn v))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ K * Real.exp (-c * ‖embed v‖^2) *
        ∑ d ∈ T, (‖P.w d v - P.O d (embed v)‖ * ‖P.ell d v‖ + ‖P.ell d v‖^2) := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd, he, hm⟩ := mem_matchingStarts.mp hd
      have hw := (P.w_separation hC hτ hτ₁ hL hs hv hd he hm).2
      have hseg := P.segment_separation hC hτ hτ₁ hL hs hv hd he hm
      have ht := h a ha (P.w d v) (P.O d (embed v)) (P.ell d v)
        (by rw [LinearIsometryEquiv.norm_map]; exact hw)
        (fun t ht => by rw [LinearIsometryEquiv.norm_map]; exact (hseg t ht).2)
      simpa only [diff, lin, U, gauss, P.w_add_ell, map_smul, LinearIsometryEquiv.norm_map] using ht
    _ ≤ _ := (mul_le_mul_of_nonneg_left (matching_quadratic P hC hτ hL hτL hn v)
      (by positivity)).trans_eq (by ring)

end
end HalfGrid
