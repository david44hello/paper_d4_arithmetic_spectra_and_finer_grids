-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Base
public import OddGrids.Lists
public import OddGrids.Boxes

@[expose] public section
noncomputable section
namespace OddGrids
open Real MeasureTheory
open scoped InnerProductSpace ENNReal Classical

/-- The squared Fourier amplitude of the list, divided by its length, against H, taken to be Haar in the application. -/
def spectrum {k : ℕ} (H : Measure E4) (s : Sample k) : Measure E4 :=
  H.withDensity fun t => ENNReal.ofReal
    ((s.N : ℝ)⁻¹ * ∑ i, ∑ j, wave (s.x j - s.x i) t)

variable {k : ℕ} {H : Measure E4}

private lemma diff_mem (s : Sample k) (i j : Fin s.N) : s.x j - s.x i ∈ D4 := by
  obtain ⟨x, hx, ex⟩ := s.mem j
  obtain ⟨y, hy, ey⟩ := s.mem i
  refine ⟨fun r => x r - y r, fun r => ?_, ?_⟩
  · simp [hx, hy]
  · rw [Finset.sum_sub_distrib]
    exact ex.sub ey

private lemma weight_nonneg (s : Sample k) (t : E4) :
    0 ≤ (s.N : ℝ)⁻¹ * ∑ i, ∑ j, wave (s.x j - s.x i) t := by
  have hsub (x y : E4) :
      wave (x - y) t = wave x t * wave y t + sine x t * sine y t := by
    rw [wave, inner_sub_left, mul_sub, Real.cos_sub]
    rfl
  have hsq : (∑ i, ∑ j, wave (s.x j - s.x i) t) =
      (∑ i, wave (s.x i) t)^2 + (∑ i, sine (s.x i) t)^2 := by
    simp only [hsub, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sq]
  rw [hsq]
  positivity

private lemma wave_bound (v t : E4) : ‖wave v t‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

private lemma wave_meas (v : E4) : AEStronglyMeasurable (wave v) H := by
  unfold wave
  fun_prop

private lemma wave_integrable [IsFiniteMeasure H] (v : E4) : Integrable (wave v) H :=
  Integrable.of_bound (wave_meas v) 1 (ae_of_all _ (wave_bound v))

private lemma sine_integrable [IsFiniteMeasure H] (v : E4) : Integrable (sine v) H := by
  unfold sine
  refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

private lemma weight_integrable [IsFiniteMeasure H] (s : Sample k) :
    Integrable (fun t => (s.N : ℝ)⁻¹ * ∑ i, ∑ j, wave (s.x j - s.x i) t) H := by
  apply Integrable.const_mul
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    wave_integrable (s.x j - s.x i)

/-- Test the spectrum by taking one integral against H for each ordered pair. -/
private lemma integral_spectrum [IsFiniteMeasure H] (s : Sample k)
    {f : E4 → ℝ} (hf : Integrable f H) :
    (∫ t, f t ∂spectrum H s) =
      (s.N : ℝ)⁻¹ * ∑ i, ∑ j, ∫ t, f t * wave (s.x j - s.x i) t ∂H := by
  have hmul (i j : Fin s.N) :
      Integrable (fun t => f t * wave (s.x j - s.x i) t) H :=
    hf.mul_bdd (wave_meas _) (ae_of_all _ (wave_bound _))
  rw [spectrum, integral_withDensity_eq_integral_toReal_smul₀
    (weight_integrable (H := H) s).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weight_nonneg s _), smul_eq_mul, mul_assoc,
    Finset.sum_mul, mul_comm (wave _ _) (f _)]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => hmul i j)]
  simp_rw [integral_finsetSum _ (fun j _ => hmul _ j)]

private lemma spectrum_coeff (hH : HaarData H) (s : Sample k) (v : E4) (hv : v ∈ D4) :
    coeff (spectrum H s) v = pair s.N s.x v := by
  have := hH.prob
  -- The two terms of cosine orthogonality give the same count by pair reversal.
  have hswap : (∑ i, ∑ j, if s.x j - s.x i = -v then (1 : ℝ) else 0) =
      ∑ i, ∑ j, if s.x j - s.x i = v then (1 : ℝ) else 0 := by
    have flip (x y : E4) : x - y = -v ↔ y - x = v := by
      rw [← neg_eq_iff_eq_neg, neg_sub]
    rw [Finset.sum_comm]
    simp only [flip]
  have hcc (i j : Fin s.N) := hH.cc v hv _ (diff_mem s i j)
  change (∫ t, wave v t ∂spectrum H s) = _
  rw [integral_spectrum s (wave_integrable v), pair]
  simp only [hcc, ← Finset.sum_div, Finset.sum_add_distrib, hswap, add_self_div_two]

private lemma gaussian_scale (hk : 0 < (k : ℝ)) {a : ℝ} (ha : 0 < a) (x y : E4) :
    exp (-(π^2 / dualRate k a) * ‖x - y‖^2) =
      exp (-a * ‖site k x - site k y‖^2) := by
  unfold site dualRate
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hk.le]
  congr 1
  have := Real.pi_pos
  field_simp

private lemma spectrum_energy (hH : HaarData H) (hG : GaussianFacts) (hk : Allowed k)
    (s : Sample k) (a : ℝ) (ha : 0 < a) :
    factor (dualRate k a) * (∫ t, V (dualRate k a) t ∂spectrum H s) = 1 + s.energy a := by
  have := hH.prob
  have hk' : 0 < (k : ℝ) := by rcases hk with rfl | rfl <;> norm_num
  have hb : 0 < dualRate k a := by unfold dualRate; positivity
  let g (i j : Fin s.N) := exp (-a * ‖site k (s.x j) - site k (s.x i)‖^2)
  have hterm (i j : Fin s.N) :
      (∫ t, (factor (dualRate k a) * V (dualRate k a) t) * wave (s.x j - s.x i) t ∂H) =
        g i j := by
    rw [hH.poisson _ hb _ (diff_mem s i j)]
    exact gaussian_scale hk' ha _ _
  -- Remove only the diagonal of occurrence indices, retaining coincident pairs.
  have hrow (i : Fin s.N) : (∑ j, g i j) = 1 + ∑ j ∈ Finset.univ.erase i, g i j := by
    rw [← Finset.add_sum_erase _ (g i) (Finset.mem_univ i)]
    simp [g]
  have hN : (s.N : ℝ) ≠ 0 := by exact_mod_cast s.pos.ne'
  rw [← integral_const_mul, integral_spectrum s ((hG.integrable _ hb H inferInstance).const_mul _)]
  simp only [hterm, hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, mul_add, inv_mul_cancel₀ hN, Sample.energy]
  rfl

theorem spectrum_facts {H : Measure E4} (hH : HaarData H) (hG : GaussianFacts)
    {k : ℕ} (hk : Allowed k) (s : Sample k) :
    IsFiniteMeasure (spectrum H s) ∧ Reduced (spectrum H s) ∧
    (∀ v ∈ D4, coeff (spectrum H s) v = pair s.N s.x v ∧
      (∫ t, sine v t ∂spectrum H s) = 0) ∧
    (∀ a : ℝ, 0 < a → factor (dualRate k a) * (∫ t, V (dualRate k a) t ∂spectrum H s) =
      1 + s.energy a) := by
  have := hH.prob
  refine ⟨isFiniteMeasure_withDensity_ofReal (weight_integrable (H := H) s).2,
    (withDensity_absolutelyContinuous H _).ae_le hH.reduced, ?_, spectrum_energy hH hG hk s⟩
  intro v hv
  refine ⟨spectrum_coeff hH s v hv, ?_⟩
  have hsc (i j : Fin s.N) := hH.sc v hv _ (diff_mem s i j)
  rw [integral_spectrum s (sine_integrable v)]
  simp [hsc]

end OddGrids
