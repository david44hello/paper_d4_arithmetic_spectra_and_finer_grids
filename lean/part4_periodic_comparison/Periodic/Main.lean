-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Observation
public import Periodic.Recovery

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

/-- Theorem 2. At density one half and charge at most 1.8, recover at least
1−250d for d ≤ 10⁻¹⁰, and all occurrences on one grid for J ≤ 0.005 at the covering radius. -/
theorem theorem2 (ham : SecondCovolume) (hak : UnitRootClassification)
    (X : Cell) (hh : X.Half) (hc : X.Charged) :
    (X.d ≤ 1 / 10^10 → X.Retained (1-250*X.d)) ∧
    (∀ r : ℝ, X.IsRadius r → X.J r > 0.005 ∨ (X.InGrid ∧ X.J r = 0)) := by
  have hobs := X.observation hh ham hak
  refine ⟨X.recovery hh (X.polar_facts hh) hobs hc, ?_⟩
  intro r hr
  rcases lt_or_ge 0.005 (X.J r) with hj | hj
  · exact Or.inl hj
  · have hg := X.step_recovery hr.1 (X.polar_facts hh) hobs hc hj
    exact Or.inr ⟨hg,X.J_zero r hg⟩

/-- Theorem 1. At density one half and J ≤ 0.005 at the covering radius,
comparison is rigid at every positive rate and for nonzero positive mixtures
of finite benchmark energy. Single-rate loss needs no step bound, with 500 for d ≤ 10⁻¹⁰. -/
theorem theorem1 (ham : SecondCovolume) (hak : UnitRootClassification)
    (hc : CompetitiveCharge) (ha : ExactGridComparison) (ht : TranslatedTheta)
    (X : Cell) (hh : X.Half) :
    (∀ r : ℝ, X.IsRadius r → X.J r ≤ 0.005 → X.Comparison ∧ X.MixtureComparison) ∧
    (∀ a : ℝ, 0 < a →
      checkerEnergy a - 10^10 * X.d * thetaD a ≤ X.energy a ∧
      (X.d ≤ 1 / 10^10 → checkerEnergy a - 500 * X.d * thetaD a ≤ X.energy a)) := by
  have hobs := X.observation hh ham hak
  exact ⟨fun _ hr => X.step_comparison hh hc ha
    (X.step_recovery hr.1 (X.polar_facts hh) hobs),
    X.linear_loss hh hc ht (X.periodization hh) (X.recovery hh (X.polar_facts hh) hobs)⟩

end Periodic
