-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Base

@[expose] public section
noncomputable section
namespace OddGrids

open Real MeasureTheory
open scoped InnerProductSpace ENNReal

/-- Apply the probability bound after adding mass c at the origin and normalizing. -/
private lemma atom_normalize {k : ℕ} {b : ℝ} (bound : ProbBound k b)
    (μ : Measure E4) [IsFiniteMeasure μ] (hred : Reduced μ) (hc : PositiveCoeffs μ)
    (hi : Integrable (V b) μ) {c : ℝ} (hc0 : 0 ≤ c) (ht : 0 < μ.real Set.univ + c)
    (hp : p k * (μ.real Set.univ + c) ≤ μ.real {0} + c) :
    J k b * (μ.real Set.univ + c) ≤ (∫ t, V b t ∂μ) + c * V b 0 := by
  let T := μ.real Set.univ + c
  let ν := ENNReal.ofReal T⁻¹ • (μ + ENNReal.ofReal c • Measure.dirac (0 : E4))
  have hinv : 0 ≤ T⁻¹ := inv_nonneg.mpr ht.le
  have mass (s : Set E4) (hs : 0 ∈ s) : ν.real s = (μ.real s + c) / T := by
    have hd : (Measure.dirac (0 : E4)).real s = 1 := by
      simp [Measure.real, Measure.dirac_apply_of_mem hs]
    have hfin : (ENNReal.ofReal c • Measure.dirac (0 : E4)) s ≠ ∞ := by
      simp [Measure.dirac_apply_of_mem hs]
    unfold ν
    rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hinv,
      measureReal_add_apply (measure_ne_top μ s) hfin,
      measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hc0, hd, mul_one, div_eq_inv_mul]
  have prob : IsProbabilityMeasure ν := by
    rw [isProbabilityMeasure_iff_real, mass Set.univ (Set.mem_univ _)]
    exact div_self ht.ne'
  have zero : p k ≤ ν.real {0} := by
    rw [mass {0} (Set.mem_singleton _)]
    exact (le_div_iff₀ ht).mpr hp
  have red : Reduced ν := by
    unfold Reduced ν
    apply Measure.ae_smul_measure
    refine ae_add_measure_iff.mpr ⟨hred, Measure.ae_smul_measure ?_ _⟩
    simp [ae_dirac_eq]
  have avg {f : E4 → ℝ} (hf : Integrable f μ) :
      (∫ t, f t ∂ν) = ((∫ t, f t ∂μ) + c * f 0) / T := by
    have hd : Integrable f (ENNReal.ofReal c • Measure.dirac (0 : E4)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    unfold ν
    rw [integral_smul_measure, ENNReal.toReal_ofReal hinv, integral_add_measure hf hd,
      integral_smul_measure, ENNReal.toReal_ofReal hc0, integral_dirac, smul_eq_mul,
      smul_eq_mul, div_eq_inv_mul]
  have pos : PositiveCoeffs ν := by
    intro v hv
    obtain ⟨hcos, hsin⟩ := hc v hv
    have hθ : Continuous (fun t : E4 => 2 * π * ⟪v, t⟫_ℝ) := by fun_prop
    have ic : Integrable (fun t : E4 => cos (2 * π * ⟪v, t⟫_ℝ)) μ :=
      Integrable.of_bound (continuous_cos.comp hθ).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun t => by simpa using abs_cos_le_one (2 * π * ⟪v, t⟫_ℝ))
    have is : Integrable (fun t : E4 => sin (2 * π * ⟪v, t⟫_ℝ)) μ :=
      Integrable.of_bound (continuous_sin.comp hθ).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun t => by simpa using abs_sin_le_one (2 * π * ⟪v, t⟫_ℝ))
    constructor
    · rw [coeff, avg ic]
      simp only [inner_zero_right, mul_zero, cos_zero, mul_one]
      exact div_nonneg (add_nonneg hcos hc0) ht.le
    · rw [avg is, hsin]
      simp
  have h := (bound ν prob red pos zero).1
  rw [avg hi] at h
  exact (le_div_iff₀ ht).mp h

/-- Equation (2) of §2, including the equality conditions for the bound by J. -/
theorem atom_bound {k : ℕ} (hk : Allowed k) {b : ℝ} (hb : 0 < b) (bound : ProbBound k b)
    (hstrict : V b 0 < m k * J k b) (μ : Measure E4) [IsFiniteMeasure μ]
    (hred : Reduced μ) (hc : PositiveCoeffs μ) (hp : p k ≤ μ.real {0})
    (hm : 1 ≤ μ.real Set.univ) (hi : Integrable (V b) μ) :
    J k b + (μ.real Set.univ - 1) * (m k * J k b - V b 0) / (m k - 1) ≤ (∫ t, V b t ∂μ) ∧
    J k b ≤ (∫ t, V b t ∂μ) ∧
    ((∫ t, V b t ∂μ) = J k b → μ.real Set.univ = 1 ∧ μ.real {0} = p k ∧
      ∀ᵐ t ∂μ, Torsion k t) := by
  -- Positivity of b is needed upstream to supply bound, hstrict and hi.
  have _ := hb
  have hmk : 1 < m k := by rcases hk with rfl | rfl <;> norm_num [m]
  have hd := sub_pos.mpr hmk
  let M := μ.real Set.univ
  let c := (M - 1) / (m k - 1)
  have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.mpr hm) hd.le
  have ht : 0 < M + c := add_pos_of_pos_of_nonneg (lt_of_lt_of_le zero_lt_one hm) hc0
  -- This choice of c makes the new mass threshold exactly p + c.
  have balance : M + c = 1 + c * m k := by
    have he : c * (m k - 1) = M - 1 := div_mul_cancel₀ _ hd.ne'
    linarith only [he]
  have hp' : p k * (M + c) ≤ μ.real {0} + c := by
    have hpm : p k * m k = 1 := one_div_mul_cancel (zero_lt_one.trans hmk).ne'
    rw [balance, mul_add, mul_one, mul_left_comm, hpm, mul_one]
    exact add_le_add hp le_rfl
  have h := atom_normalize bound μ hred hc hi hc0 ht hp'
  change J k b * (M + c) ≤ _ at h
  rw [balance] at h
  have hbound : J k b + c * (m k * J k b - V b 0) ≤ (∫ t, V b t ∂μ) := by
    linarith only [h]
  have hs := sub_pos.mpr hstrict
  refine ⟨?_, (le_add_of_nonneg_right (mul_nonneg hc0 hs.le)).trans hbound, ?_⟩
  · rw [mul_div_right_comm]
    exact hbound
  · intro heq
    have hM : μ.real Set.univ = 1 := by
      apply le_antisymm _ hm
      by_contra! hgt
      have hcp : 0 < c := div_pos (sub_pos.mpr hgt) hd
      exact (lt_add_of_pos_right (J k b) (mul_pos hcp hs)).not_ge (hbound.trans_eq heq)
    exact ⟨hM, (bound μ (isProbabilityMeasure_iff_real.mpr hM) hred hc hp).2 heq⟩

end OddGrids
