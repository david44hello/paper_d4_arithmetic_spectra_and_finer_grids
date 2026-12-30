-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
@[expose] public section

namespace HalfGrid

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate

private theorem hat_eq_sum (f : G → ℝ) (hf : FS f) (t : Tor) :
    hat f t = ∑ x ∈ hf.toFinset, (f x : ℂ) * mFourier x t := by
  apply finsum_eq_sum_of_support_subset
  intro x hx
  exact hf.mem_toFinset.mpr fun h => hx (by simp [h])

theorem continuous_hat (f : G → ℝ) (hf : FS f) : Continuous (hat f) := by
  rw [funext (hat_eq_sum f hf)]
  fun_prop

-- On each circle of period one, volume is the Haar probability used by mFourierLp.
private theorem integral_character_pair (x y : G) :
    (∫ t : Tor, mFourier y t * conj (mFourier x t)) = if x = y then 1 else 0 := by
  have hv : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  change (∫ t, mFourier y t * conj (mFourier x t) ∂Measure.pi
    (fun _ : Fin 4 => (volume : Measure UnitAddCircle))) = _
  simp_rw [hv]
  simpa only [ContinuousMap.inner_toLp] using!
    (orthonormal_iff_ite.mp orthonormal_mFourier) x y

private theorem integral_character_hat (f : G → ℝ) (hf : FS f) (y : G) :
    (∫ t, mFourier y t * conj (hat f t)) = (f y : ℂ) := by
  simp_rw [hat_eq_sum f hf, map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum,
    mul_left_comm (mFourier y _) (Complex.ofReal _)]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, integral_character_pair, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', hf.mem_toFinset, Function.mem_support]
    split
    · rfl
    · simp_all
  · intro x _
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

private theorem integral_shift (f : G → ℝ) (hf : FS f) (v : G) :
    (∫ t, mFourier v t * hat f t * conj (hat f t)) =
      ((∑ᶠ x, f x * f (x + v) : ℝ) : ℂ) := by
  have hexp (t : Tor) : mFourier v t * hat f t =
      ∑ x ∈ hf.toFinset, (f x : ℂ) * mFourier (x + v) t := by
    rw [hat_eq_sum f hf, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [mFourier_add]
    ac_rfl
  have hs : Function.support (fun x => f x * f (x + v)) ⊆ hf.toFinset :=
    fun x hx => hf.mem_toFinset.mpr fun h => hx (by simp [h])
  rw [finsum_eq_sum_of_support_subset _ hs, Complex.ofReal_sum]
  simp_rw [hexp, Finset.sum_mul, mul_assoc (Complex.ofReal _)]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, integral_character_hat f hf, Complex.ofReal_mul]
  · intro x _
    have h := continuous_hat f hf
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

/-- A displacement in the autocorrelation gives a character in the energy integral. -/
theorem parseval_shift (f : G → ℝ) (hf : FS f) (v : G) :
    (∑ᶠ x, f x * f (x + v)) = ∫ t, (mFourier v t).re * ‖hat f t‖ ^ 2 := by
  have h := continuous_hat f hf
  have hi : Integrable (fun t => mFourier v t * hat f t * conj (hat f t)) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  calc
    _ = (∫ t, mFourier v t * hat f t * conj (hat f t)).re := by
      rw [integral_shift f hf, Complex.ofReal_re]
    _ = ∫ t, (mFourier v t * hat f t * conj (hat f t)).re := (integral_re hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with t
      rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem parseval (f : G → ℝ) (hf : FS f) :
    sq f = ∫ t, ‖hat f t‖ ^ 2 := by
  simpa [sq, pow_two, mFourier_zero] using parseval_shift f hf 0

private theorem fs_translate {f : G → ℝ} (hf : FS f) (v : G) :
    Function.HasFiniteSupport (fun x => f (x + v)) :=
  Function.HasFiniteSupport.fun_comp_of_injective (Equiv.addRight v).injective hf

private theorem fs_term {f : G → ℝ} (hf : FS f) (t : Tor) :
    Function.HasFiniteSupport (fun x => (f x : ℂ) * mFourier x t) := by
  change Function.HasFiniteSupport f at hf
  exact (hf.fun_comp Complex.ofReal_zero).mul_left (fun x => mFourier x t)

-- Forward translation produces the conjugate character for the positive Fourier sign.
private theorem hat_translate (f : G → ℝ) (v : G) (t : Tor) :
    hat (fun x => f (x + v)) t = conj (mFourier v t) * hat f t := by
  unfold hat
  rw [mul_finsum]
  refine finsum_eq_of_bijective (· + v) (Equiv.addRight v).bijective fun x => ?_
  rw [← mFourier_neg, mul_left_comm, ← mFourier_add, add_comm (-v), add_neg_cancel_right]

private theorem fs_difference {f : G → ℝ} (hf : FS f) (v : G) : FS (delta v f) :=
  (fs_translate hf v).sub hf

private theorem norm_sq_hat_delta (f : G → ℝ) (hf : FS f) (r : G) (t : Tor) :
    ‖hat (delta (r + r) f) t‖ ^ 2 = z r t * ‖hat f t‖ ^ 2 := by
  have heq : hat (delta (r + r) f) t =
      conj (mFourier (r + r) t - 1) * hat f t := by
    conv_lhs => unfold hat delta
    simp_rw [Complex.ofReal_sub, sub_mul]
    rw [finsum_sub_distrib (fs_term (fs_translate hf (r + r)) t) (fs_term hf t)]
    change hat (fun x => f (x + (r + r))) t - hat f t = _
    rw [hat_translate, map_sub, map_one, sub_mul, one_mul]
  rw [heq, norm_mul, Complex.norm_conj, mul_pow, z]

theorem parseval_first (f : G → ℝ) (hf : FS f) (r : G) :
    sq (delta (r + r) f) = ∫ t, z r t * ‖hat f t‖ ^ 2 := by
  rw [parseval _ (fs_difference hf _)]
  simp_rw [norm_sq_hat_delta f hf]

theorem parseval_second (f : G → ℝ) (hf : FS f) (r : G) :
    sq (delta (r + r) (delta (r + r) f)) = ∫ t, (z r t) ^ 2 * ‖hat f t‖ ^ 2 := by
  rw [parseval_first _ (fs_difference hf _)]
  simp_rw [norm_sq_hat_delta f hf, pow_two (z r _), mul_assoc]

private theorem hat_box (f : G → ℝ) (hf : FS f) (H : Finset G) (t : Tor) :
    hat (boxSum H f) t = conj (∑ h ∈ H, mFourier h t) * hat f t := by
  conv_lhs => unfold hat boxSum
  simp_rw [Complex.ofReal_sum, Finset.sum_mul]
  rw [finsum_sum_comm H (fun x h => (f (x + h) : ℂ) * mFourier x t)
    (fun h _ => fs_term (fs_translate hf h) t)]
  change (∑ h ∈ H, hat (fun x => f (x + h)) t) = _
  simp_rw [hat_translate, map_sum, Finset.sum_mul]

theorem parseval_box (f : G → ℝ) (hf : FS f) (H : Finset G) :
    sq (boxSum H f) = ∫ t, cellSymbol H t * ‖hat f t‖ ^ 2 := by
  have hb : FS (boxSum H f) :=
    Function.HasFiniteSupport.sum (f := fun h x => f (x + h)) (fs_translate hf) H
  rw [parseval _ hb]
  simp_rw [hat_box f hf, norm_mul, Complex.norm_conj, mul_pow, cellSymbol]

end HalfGrid
