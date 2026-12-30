-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.GapData

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

/-- An affine phase that is within four tolerances at enough pairs cannot
have an appreciable slope across the sampling ball. The nearby pair for a
shift of ten tolerances would give an impossible nearest integer. -/
theorem bound_slope {R r : ℝ} (hR : 0 < R) (hr : 0 < r) {b : E4}
    (hb : ‖b‖ * r ≤ eta) (f : E4 → ℝ)
    (hf : ∀ s t, f s - f t = ⟪b,s-t⟫)
    (hp : ∀ w : E4, ‖w‖ ≤ R / 4 → ∃ s t, ‖s-(t+w)‖ < r ∧
      Near 0.000004 (f s) ∧ Near 0.000004 (f t)) :
    ‖b‖ * R < 0.00004 := by
  by_contra! h
  have hb0 : 0 < ‖b‖ := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hR.le]
  let w := (0.00001 / ‖b‖ ^ 2 : ℝ) • b
  have hwn : ‖w‖ ≤ R/4 := by
    rw [show w = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h hb0.le]
  have hw : ⟪b,w⟫ = 0.00001 := by
    unfold w
    rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (by positivity)]
  obtain ⟨s,t,hd,hs,ht⟩ := hp w hwn
  have ht' : |f s - f t - 0.00001| ≤ eta := by
    rw [hf, ← hw, ← inner_sub_right, sub_sub]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hd.le hb0.le).trans hb)
  obtain ⟨n, hn⟩ := hs.sub ht
  have hn' : 0 < (n : ℝ) ∧ (n : ℝ) < 1 := by
    unfold eta at ht'
    constructor <;> linarith only [abs_le.mp ht',abs_le.mp hn]
  have : 0 < n ∧ n < 1 := by exact_mod_cast hn'
  omega

theorem endpoint_near {b p t : E4} {R : ℝ} (hb : ‖b‖ * R < 0.00004)
    (hd : ‖p-t‖ ≤ 2*R) (f : E4 → ℝ) (hf : ∀ s t, f s - f t = ⟪b,s-t⟫)
    (ht : Near 0.000004 (f t)) {z : ℝ} (hz : Near 0.000002 z) :
    Near 0.0001 (f p + z) := by
  have hdiff : Near 0.00008 (f p - f t) := by
    refine ⟨0, ?_⟩
    rw [Int.cast_zero, sub_zero, hf]
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith only [hb, mul_le_mul_of_nonneg_left hd (norm_nonneg b)]
  obtain ⟨n, hn⟩ := (hdiff.add ht).add hz
  rw [sub_add_cancel] at hn
  exact ⟨n, hn.trans (by norm_num)⟩

end Periodic
