-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import OddGrids.Base
public import OddGrids.Stationary
public import OddGrids.Lists
public import OddGrids.Gaussian

/-! # Fourier series of the periodized Gaussian on the checkerboard torus -/

@[expose] public section
noncomputable section
namespace OddGrids

open Real FourierTransform
open scoped InnerProductSpace SchwartzMap ContDiff

/-- Majorize the polynomial by an exponential and complete the square. -/
private lemma gaussian_weight_bound {a : ℝ} (ha : 0 < a) (k : ℕ) (x : E4) :
    (1 + ‖x‖)^k * exp (-a * ‖x‖^2) ≤ exp ((k : ℝ)^2 / (4 * a)) := by
  have h : 1 + ‖x‖ ≤ exp ‖x‖ := by rw [add_comm]; exact add_one_le_exp _
  calc
    _ ≤ (exp ‖x‖)^k * exp (-a * ‖x‖^2) := by gcongr
    _ = exp (k * ‖x‖ + -a * ‖x‖^2) := by rw [exp_add, exp_natCast_mul]
    _ ≤ _ := by
      rw [exp_le_exp, le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg ((k : ℝ) - 2 * a * ‖x‖)]

/-- Every derivative of the exponential is the exponential itself. The derivatives
of its quadratic argument contribute only a polynomial factor. -/
private def realGaussian (a : ℝ) (ha : 0 < a) : 𝓢(E4, ℝ) where
  toFun x := exp (-a * ‖x‖^2)
  smooth' := contDiff_exp.comp (contDiff_const.mul (Function.hasTemperateGrowth_norm_sq E4).1)
  decay' k n := by
    let q : E4 → ℝ := fun x => -a * ‖x‖^2
    have hq : Function.HasTemperateGrowth q :=
      (Function.HasTemperateGrowth.const (-a)).mul (Function.hasTemperateGrowth_norm_sq E4)
    obtain ⟨d, C, hC, hd⟩ := hq.norm_iteratedFDeriv_le_uniform n
    refine ⟨(n.factorial : ℝ) * (1 + C)^n * exp (((k + d * n : ℕ) : ℝ)^2 / (4 * a)),
      fun x => ?_⟩
    have he : ∀ i ≤ n, ‖iteratedFDeriv ℝ i exp (q x)‖ ≤ exp (q x) := by
      intro i _
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
        iter_deriv_exp, norm_of_nonneg (exp_nonneg _)]
    have hp : ∀ i, 1 ≤ i → i ≤ n →
        ‖iteratedFDeriv ℝ i q x‖ ≤ ((1 + C) * (1 + ‖x‖)^d)^i := by
      intro i hi hin
      refine (hd i hin x).trans (le_trans ?_ (le_self_pow₀ ?_ (Nat.ne_of_gt hi)))
      · gcongr
        linarith
      · exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by simp))
    have hder := norm_iteratedFDeriv_comp_le contDiff_exp hq.1 (mod_cast le_top) x he hp
    calc
      _ ≤ (1 + ‖x‖)^k * (n.factorial * exp (q x) * ((1 + C) * (1 + ‖x‖)^d)^n) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) (by linarith) k) hder
          (norm_nonneg _) (by positivity)
      _ = (n.factorial : ℝ) * (1 + C)^n * ((1 + ‖x‖)^(k + d * n) * exp (q x)) := by
        rw [pow_add, pow_mul, mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (gaussian_weight_bound ha (k + d * n) x) (by positivity)

private def complexGaussian (a : ℝ) (ha : 0 < a) : 𝓢(E4, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM (realGaussian a ha)

private lemma complexGaussian_apply (a : ℝ) (ha : 0 < a) (x : E4) :
    complexGaussian a ha x = (exp (-a * ‖x‖^2) : ℂ) := rfl

private lemma fourier_complexGaussian (a : ℝ) (ha : 0 < a) (y : E4) :
    (𝓕 (complexGaussian a ha)) y =
      (((π / a)^2 * exp (-(π^2 / a) * ‖y‖^2) : ℝ) : ℂ) := by
  have hf : (complexGaussian a ha : E4 → ℂ) =
      fun x : E4 => Complex.exp (-(a : ℂ) * (‖x‖ : ℂ)^2) := by
    funext x
    rw [complexGaussian_apply, Complex.ofReal_exp]
    push_cast
    rfl
  have hdim : (Module.finrank ℝ E4 / 2 : ℂ) = ((2 : ℕ) : ℂ) := by
    norm_num [E4, finrank_euclideanSpace]
  rw [SchwartzMap.fourier_coe, hf,
    fourier_gaussian_innerProductSpace (show 0 < (a : ℂ).re from ha), hdim,
    Complex.cpow_natCast, Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  congr 2
  ring

private lemma phase_eq (v t : E4) :
    combPhase v t = Complex.exp (((-(2 * π * ⟪v,t⟫_ℝ) : ℝ) : ℂ) * Complex.I) := by
  unfold combPhase
  push_cast
  congr 1
  ring

/-- Restrict the unshifted Gaussian on the dual lattice to the checkerboard.
The phase has norm one. -/
private lemma summable_phase (a : ℝ) (ha : 0 < a) (t : E4) :
    Summable (fun v : D4 => combPhase v.val t * (exp (-a * ‖v.val‖^2) : ℂ)) := by
  have hDP : D4 ⊆ P4 := by
    rintro x ⟨z, hz, _⟩
    exact Or.inl ⟨z, hz⟩
  have h := (gaussian_facts.series 0 a ha).comp_injective (Set.inclusion_injective hDP)
  refine h.of_norm_bounded fun v => ?_
  rw [norm_mul, phase_eq, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    norm_of_nonneg (exp_nonneg _), Function.comp_apply, zero_add]

/-- The real Fourier series of the periodized Gaussian, with cycle frequencies. -/
theorem kernel_series (poisson : CombPoisson) (b : ℝ) (hb : 0 < b) (t : E4) :
    HasSum (fun v : D4 => Real.exp (-(Real.pi^2 / b) * ‖v.val‖^2) * wave v.val t)
      (factor b * V b t) := by
  let a := π^2 / b
  have ha : 0 < a := by unfold a; positivity
  have h₁ : π / a = b / π := by unfold a; field_simp
  have h₂ : π^2 / a = b := by unfold a; field_simp
  have hrefl (x : E4) : IsometryEquiv.refl E4 x = x := rfl
  have h₀ (v : E4) : combPhase v 0 = 1 := by simp [combPhase]
  have h := poisson (IsometryEquiv.refl E4) 1 one_pos t (complexGaussian a ha)
  simp only [hrefl, one_smul, combFreq, inv_one, sub_zero, h₀,
    one_mul, Complex.ofReal_one, one_pow, div_one, fourier_complexGaussian, h₁, h₂,
    complexGaussian_apply] at h
  have hr := Complex.hasSum_re h
  simp only [Complex.ofReal_re, two_mul, Complex.add_re] at hr
  have heq := hr.unique ((gaussian_facts.series t b hb).hasSum.mul_left ((b / π)^2))
  have hs := Complex.hasSum_re (summable_phase a ha t).hasSum
  have hsum : (∑' v : D4, combPhase v.val t * (exp (-a * ‖v.val‖^2) : ℂ)).re =
      factor b * V b t := by
    unfold factor V
    linarith only [heq]
  rw [hsum] at hs
  refine hs.congr_fun fun v => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    phase_eq, Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_comm]
  rfl

end OddGrids
