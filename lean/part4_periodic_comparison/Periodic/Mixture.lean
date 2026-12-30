-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

noncomputable section

namespace Periodic

open MeasureTheory
open scoped ENNReal

variable {μ : Measure {a : ℝ // 0 < a}}
    {f g : {a : ℝ // 0 < a} → ℝ≥0∞} {rigid : Prop}

/-- Pointwise comparison passes to arbitrary positive mixtures. -/
theorem positive_mixture_mono (hle : ∀ a, g a ≤ f a) :
    (∫⁻ a, g a ∂μ) ≤ (∫⁻ a, f a ∂μ) :=
  lintegral_mono hle

/- Measurability of g alone is insufficient for rigidity.
For Lebesgue measure restricted to (0,1), take g = 0 and enumerate
the rational translates of a Vitali transversal by n : ℕ. Give f
the value 1/(n+1) on translate n. Every positive superlevel set has
inner measure zero, so f is everywhere positive with lower integral
zero. Almost-everywhere measurability of f suffices below. -/

/-- The positive mixture assertion of Theorem 1. Equality of the finite
mixture energies gives equality at some positive rate. -/
theorem positive_mixture_transfer (hμ : μ ≠ 0)
    (hf : AEMeasurable f μ) (hfin : (∫⁻ a, g a ∂μ) ≠ ∞)
    (hle : ∀ a, g a ≤ f a)
    (heq : ∀ a, f a = g a → rigid) :
    (∫⁻ a, g a ∂μ) ≤ (∫⁻ a, f a ∂μ) ∧
      ((∫⁻ a, f a ∂μ) = (∫⁻ a, g a ∂μ) → rigid) := by
  refine ⟨positive_mixture_mono hle, fun h => ?_⟩
  haveI : (ae μ).NeBot := ae_neBot.mpr hμ
  have hae : ∀ᵐ a ∂μ, g a = f a :=
    ae_eq_of_ae_le_of_lintegral_le
      (Filter.Eventually.of_forall hle) hfin hf h.le
  obtain ⟨a, ha⟩ := hae.exists
  exact heq a ha.symm

/-- Countable Gaussian sums are measurable in the positive rate,
including when the sum can be infinite. The values of `d₂` represent
squared distances. -/
theorem measurable_gaussian_tsum {ι : Type*} [Countable ι] (d₂ : ι → ℝ) :
    Measurable (fun a : {a : ℝ // 0 < a} =>
      ∑' i, ENNReal.ofReal (Real.exp (-a.val * d₂ i))) := by
  refine Measurable.tsum fun i => ?_
  fun_prop

end Periodic

end
