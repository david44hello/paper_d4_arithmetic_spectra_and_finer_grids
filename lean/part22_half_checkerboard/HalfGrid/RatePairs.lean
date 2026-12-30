-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
public import HalfGrid.Blocks
@[expose] public section
namespace HalfGrid

/-- The two labels can shorten the distance between cell centers by at most two. -/
theorem origin_distance {I : Type} (b : I → G) (i j : I) :
    ‖embed (cellOf (b j) - cellOf (b i))‖ - 2 ≤ ‖originSite b j - originSite b i‖ := by
  have h (k : I) : ‖(1 / 2 : ℝ) • embed (labelOf (b k))‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith only [label_norm_le (labelOf (b k)).property]
  rw [embed_sub, originSite_cell, originSite_cell, add_sub_add_comm]
  refine le_trans (sub_le_sub_left ?_ _) (norm_sub_le_norm_add _ _)
  exact (norm_sub_le _ _).trans ((add_le_add (h j) (h i)).trans (by norm_num))

/-- Absorb the squared radius in the rate derivative using half of the decay,
then allow a loss of two in the radius. -/
private theorem rate_derivative_bound {l t R r : ℝ} (hl : 0 < l) (ht : l ≤ t)
    (hR : 0 ≤ R) (hr : R - 2 ≤ r) :
    r ^ 2 * Real.exp (-t * r ^ 2) ≤
      2 / l * Real.exp (2 * l) * Real.exp (-(l / 4) * R ^ 2) := by
  have h : r ^ 2 ≤ 2 / l * Real.exp (l / 2 * r ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    linarith only [Real.add_one_le_exp (l / 2 * r ^ 2)]
  have hsq : R ^ 2 ≤ 2 * r ^ 2 + 8 := by
    linarith only [pow_le_pow_left₀ hR (sub_le_iff_le_add.mp hr) 2, sq_nonneg (r - 2)]
  calc
    _ ≤ 2 / l * Real.exp (l / 2 * r ^ 2) * Real.exp (-t * r ^ 2) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ ≤ 2 / l * Real.exp (-(l / 2) * r ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg r)]
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      linarith only [mul_le_mul_of_nonneg_left hsq hl.le]

/-- Uniform Lipschitz control in the rate, with a summable first moment
in the displacement between cells. -/
theorem rate_pair (l : ℝ) (hl : 0 < l) :
    ∃ g : G → ℝ, (∀ v, 0 ≤ g v) ∧
      Summable (fun v => (1 + ‖embed v‖) * g v) ∧
      ∀ a b : ℝ, l ≤ a → l ≤ b → ∀ (v : G) (p : E),
        ‖embed v‖ - 2 ≤ ‖p‖ →
        |gauss a p - gauss b p| ≤ g v * |a - b| := by
  refine ⟨fun v => 2 / l * Real.exp (2 * l) * Real.exp (-(l / 4) * ‖embed v‖ ^ 2),
    fun _ => by positivity, ?_, ?_⟩
  · refine ((summable_gauss_poly (l / 4) (by positivity) 1).mul_left
      (2 / l * Real.exp (2 * l))).congr fun v => ?_
    rw [pow_one, mul_left_comm]
  · intro a b ha hb v p hp
    let f : ℝ → ℝ := fun t => gauss t p
    let d : ℝ → ℝ := fun t => -(‖p‖ ^ 2 * Real.exp (-t * ‖p‖ ^ 2))
    have hd (t : ℝ) : HasDerivAt f (d t) t := by
      dsimp only [f, d, gauss]
      refine ((hasDerivAt_id' t).neg.mul_const (‖p‖ ^ 2)).exp.congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
    have hbound (t : ℝ) (ht : t ∈ Set.Ici l) :
        ‖d t‖ ≤ 2 / l * Real.exp (2 * l) * Real.exp (-(l / 4) * ‖embed v‖ ^ 2) := by
      dsimp only [d]
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact rate_derivative_bound hl ht (norm_nonneg _) hp
    simpa only [f, Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f) (f' := d) (s := Set.Ici l) (x := b) (y := a)
        (fun t _ => (hd t).hasDerivWithinAt) hbound (convex_Ici _) hb ha

end HalfGrid
