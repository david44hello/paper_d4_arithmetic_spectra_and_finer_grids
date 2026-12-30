-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Plancherel
@[expose] public section

namespace HalfGrid

open MeasureTheory UnitAddTorus

private theorem integrable_kernel_term (f : G → ℝ) (hf : FS f) (v : G) (c : ℝ) :
    Integrable (fun t => c * (mFourier v t).re * ‖hat f t‖ ^ 2) := by
  have hc := continuous_hat f hf
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

private theorem integral_kernel_term (f : G → ℝ) (hf : FS f) (v : G) (c : ℝ) :
    (∫ t, c * (mFourier v t).re * ‖hat f t‖ ^ 2) =
      c * (∑ᶠ x, f x * f (x + v)) := by
  simp_rw [mul_assoc, integral_const_mul, parseval_shift f hf]

/-- An absolutely summable series of real parts of characters acts by weighted
autocorrelation. -/
theorem kernel_integral_series (f : G → ℝ) (hf : FS f) (b : G → ℝ) (hb : Summable b) :
    (∫ t, (∑' v : G, b v * (mFourier v t).re) * ‖hat f t‖ ^ 2) =
      ∑' v : G, b v * (∑ᶠ x, f x * f (x + v)) := by
  let F (v : G) (t : Tor) := b v * (mFourier v t).re * ‖hat f t‖ ^ 2
  have hi (v : G) : Integrable (F v) := integrable_kernel_term f hf v (b v)
  have hs : Summable (fun v => ∫ t, ‖F v t‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      ?_ (hb.abs.mul_right (sq f))
    intro v
    rw [parseval f hf, ← integral_const_mul]
    have hc := continuous_hat f hf
    refine integral_mono (hi v).norm
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)) ?_
    intro t
    have h : |(mFourier v t).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans ((mFourier v).norm_coe_le_norm t |>.trans_eq mFourier_norm)
    simp only [F, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) h) (sq_nonneg _)
  simp_rw [← tsum_mul_right]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  exact tsum_congr fun v => integral_kernel_term f hf v (b v)

/-- The pointwise series identity suffices for an arbitrary multiplier. -/
theorem kernel_integral_fun (f : G → ℝ) (hf : FS f) (b : G → ℝ) (hb : Summable b)
    (R : Tor → ℝ) (hR : ∀ t, R t = ∑' v : G, b v * (mFourier v t).re) :
    (∫ t, R t * ‖hat f t‖ ^ 2) = ∑' v : G, b v * (∑ᶠ x, f x * f (x + v)) := by
  simp_rw [hR]
  exact kernel_integral_series f hf b hb

theorem kernel_integral (f : G → ℝ) (hf : FS f) (b : G → ℝ) (hb : Summable b)
    (R : C(Tor, ℝ)) (hR : ∀ t, R t = ∑' v : G, b v * (mFourier v t).re) :
    spectral R f = ∑' v : G, b v * (∑ᶠ x, f x * f (x + v)) :=
  kernel_integral_fun f hf b hb R hR

/-- Group the ordered pairs in a finite window by displacement. The kernel need
not be summable, since only differences of points in the window contribute. -/
theorem kernel_physical_sum (f : G → ℝ) (W : Finset G) (hW : Function.support f ⊆ W)
    (b : G → ℝ) :
    (∑ x ∈ W, ∑ y ∈ W, f x * f y * b (y - x)) =
      ∑' v : G, b v * (∑ᶠ x, f x * f (x + v)) := by
  have hcorr (v : G) : (∑ᶠ x, f x * f (x + v)) = ∑ x ∈ W, f x * f (x + v) := by
    apply finsum_eq_sum_of_support_subset
    exact fun x hx => hW fun h => hx (by simp [h])
  simp_rw [hcorr, Finset.mul_sum]
  symm
  apply HasSum.tsum_eq
  apply hasSum_sum
  intro x _
  have hrow : HasSum (fun y => f x * f y * b (y - x))
      (∑ y ∈ W, f x * f y * b (y - x)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro y hy
    have h : f y = 0 := by_contra fun h => hy (hW h)
    simp [h]
  have hshift := (Equiv.addLeft x).hasSum_iff.mpr hrow
  change HasSum (fun v => f x * f (x + v) * b (x + v - x)) _ at hshift
  simpa only [add_sub_cancel_left, mul_comm _ (b _)] using hshift

theorem kernel_physical_sum_product (f : G → ℝ) (W : Finset G) (hW : Function.support f ⊆ W)
    (b : G → ℝ) :
    (∑ p ∈ W ×ˢ W, f p.1 * f p.2 * b (p.2 - p.1)) =
      ∑' v : G, b v * (∑ᶠ x, f x * f (x + v)) := by
  rw [Finset.sum_product]
  exact kernel_physical_sum f W hW b

/-- The weighted finite shell integral is a sum of shifted correlations. -/
theorem shell_integral (f : G → ℝ) (hf : FS f) (S : Finset G) (w : G → ℝ) :
    (∫ t, (∑ v ∈ S, w v * (mFourier v t).re) * ‖hat f t‖ ^ 2) =
      ∑ v ∈ S, w v * (∑ᶠ x, f x * f (x + v)) := by
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun v _ => integrable_kernel_term f hf v (w v))]
  exact Finset.sum_congr rfl fun v _ => integral_kernel_term f hf v (w v)

theorem shell_integral_nonneg (n : G → ℕ) (hn : FS (countR n)) (S : Finset G)
    (w : G → ℝ) (hw : ∀ v ∈ S, 0 ≤ w v) :
    0 ≤ ∫ t, (∑ v ∈ S, w v * (mFourier v t).re) * ‖hat (countR n) t‖ ^ 2 := by
  rw [shell_integral _ hn]
  exact Finset.sum_nonneg fun v hv => mul_nonneg (hw v hv)
    (finsum_nonneg fun x => mul_nonneg (Nat.cast_nonneg (n x)) (Nat.cast_nonneg (n (x + v))))

end HalfGrid
