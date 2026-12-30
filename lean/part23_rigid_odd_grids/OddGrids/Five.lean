-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Base
public import OddGrids.Lists
public import OddGrids.Theta

@[expose] public section
noncomputable section
namespace OddGrids
open Real MeasureTheory Filter
open scoped Classical

/-- Reserve one unit of the exponent for a uniformly bounded periodic sum. -/
theorem uniform_far (G : GaussianFacts) {k : ℕ} (hk : Allowed k) :
    ∃ C : ℝ, ∀ b ≥ (1 : ℝ), ∀ t, Far k t → V b t ≤ C * exp (-b / (k : ℝ)) := by
  obtain ⟨A, hA⟩ := G.bounded 1 one_pos
  have hk' : 1 / (k : ℝ) ≤ 1 := by rcases hk with rfl | rfl <;> norm_num
  refine ⟨A * exp 1, ?_⟩
  intro b hb t ht
  calc
    V b t ≤ V 1 t * exp (1 + -b / (k : ℝ)) := by
      unfold V
      rw [← tsum_mul_right]
      refine (G.series t b (zero_lt_one.trans_le hb)).tsum_le_tsum ?_
        ((G.series t 1 one_pos).mul_right _)
      intro w
      rw [← exp_add, exp_le_exp]
      have h := mul_le_mul_of_nonneg_left (ht w w.property) (sub_nonneg.mpr hb)
      simp only [div_eq_mul_inv] at h hk' ⊢
      linarith
    _ ≤ A * exp (1 + -b / (k : ℝ)) := mul_le_mul_of_nonneg_right (hA t) (exp_pos _).le
    _ = A * exp 1 * exp (-b / (k : ℝ)) := by rw [exp_add, mul_assoc]

/-- The collision penalty is strictly positive on both grids by comparing
the two checkerboard sums term by term at their different rates. -/
theorem strict_penalty {k : ℕ} (hk : Allowed k) (b : ℝ) (hb : 0 < b) :
    V b 0 < m k * J k b := by
  have hm : 0 < m k := by rcases hk with rfl|rfl <;> norm_num [m]
  have hlo : 0 < b / (2*k) := by rcases hk with rfl|rfl <;> positivity
  have hlt : b / (2*k) < b / 2 := by
    rcases hk with rfl|rfl <;> norm_num <;> linarith
  have hE : energyD4 (b/2) < energyD4 (b/(2*k)) := by
    let v : D4Nonzero := ⟨intVec (fun _ => 1), ⟨fun _ => 1, by simp [intVec],
      by norm_num⟩, by
        intro h
        have h0 := congrArg (fun x : E4 => x 0) h
        norm_num [intVec] at h0⟩
    have h (w : D4Nonzero) :
        exp (-(b/2) * ‖w.val‖^2) < exp (-(b/(2*k)) * ‖w.val‖^2) :=
      exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hlt)
        (sq_pos_of_pos (norm_pos_iff.mpr w.property.2)))
    exact (energy_summable _ (by positivity : 0 < b/2)).tsum_lt_tsum
      (fun w => (h w).le) (h v) (energy_summable _ hlo)
  rw [V_zero b hb, J, p, ← mul_assoc, mul_one_div_cancel hm.ne', one_mul]
  exact add_lt_add_right hE _

private lemma excess_le (G : GaussianFacts) (μ : Measure E4)
    [IsProbabilityMeasure μ] (hp : μ.real {0} = p 5)
    (hg : ∀ᵐ t ∂μ, t = 0 ∨ Far 5 t) {b B : ℝ} (hb : 0 < b)
    (hB : 0 ≤ B) (hfar : ∀ t, Far 5 t → V b t ≤ B) :
    (∫ t, V b t ∂μ) - J 5 b ≤ B := by
  have hJ : p 5 * V b 0 ≤ J 5 b := by
    have h := strict_penalty (k := 5) (Or.inr rfl) b hb
    norm_num [p, m] at h ⊢
    linarith
  have hv := G.integrable b hb μ inferInstance
  have hs : MeasurableSet ({0} : Set E4) := measurableSet_singleton _
  have hi := hv.indicator hs
  apply sub_le_iff_le_add.mpr
  calc
    (∫ t, V b t ∂μ) ≤ ∫ t, B + ({0} : Set E4).indicator (V b) t ∂μ := by
      apply integral_mono_ae hv ((integrable_const B).add hi)
      filter_upwards [hg] with t ht
      change V b t ≤ B + ({0} : Set E4).indicator (V b) t
      by_cases h : t = 0
      · simp [h, hB]
      · simpa [h] using hfar t (ht.resolve_left h)
    _ = B + p 5 * V b 0 := by
      rw [integral_add (integrable_const B) hi, integral_indicator hs, integral_singleton, hp]
      simp [smul_eq_mul]
    _ ≤ B + J 5 b := by gcongr

private lemma slope_zero {x C : ℝ} (hx : 0 ≤ x)
    (h : ∀ b : ℝ, 44 ≤ b → 1 / 5000 * b * exp (-b / 5) * x ≤ C * exp (-b / 5)) :
    x = 0 := by
  by_contra hne
  have hx' := lt_of_le_of_ne hx (Ne.symm hne)
  obtain ⟨b, hb⟩ := exists_gt (max 44 (5000 * C / x))
  obtain ⟨hb₁, hb₂⟩ := max_lt_iff.mp hb
  have hle := h b hb₁.le
  rw [mul_right_comm _ (exp _) x] at hle
  have hsmall := le_of_mul_le_mul_right hle (exp_pos _)
  linarith only [hsmall, (div_lt_iff₀ hx').mp hb₂]

/-- At the exact gap, the extra factor of `b` in R's lower bound forces
its nonnegative defect to vanish almost everywhere. -/
theorem five_torsion (G : GaussianFacts) (R : FiveR) (μ : Measure E4) [IsProbabilityMeasure μ]
    (hr : Reduced μ) (hc : PositiveCoeffs μ) (hp : μ.real {0} = p 5)
    (hg : ∀ᵐ t ∂μ, t = 0 ∨ Far 5 t) : ∀ᵐ t ∂μ, Torsion 5 t := by
  obtain ⟨d, hd, hi, hz, hR⟩ := R.stability
  obtain ⟨C, hC⟩ := uniform_far G (k := 5) (Or.inr rfl)
  have hzero : (∫ t, d t ∂μ) = 0 := by
    apply slope_zero (C := |C|) (integral_nonneg hd)
    intro b hb
    have hb' : 1 ≤ b := by linarith
    refine (hR b hb μ inferInstance hr hc hp).trans
      (excess_le G μ hp hg (zero_lt_one.trans_le hb') (by positivity) ?_)
    intro t ht
    have h := hC b hb' t ht
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le)
  have hae := (integral_eq_zero_iff_of_nonneg hd (hi μ inferInstance)).mp hzero
  filter_upwards [hae] with t ht
  exact hz t ht

end OddGrids
