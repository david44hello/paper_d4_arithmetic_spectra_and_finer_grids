-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.LocalEstimate
public import Periodic.TestWeight

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

open MeasureTheory

theorem population_bound : PopulationBound := by
  intro g hn hg c hc hlo
  let C := 2/c^2
  have hC : 0 < C := by unfold C; positivity
  refine ⟨1 + 3^8*C,?_⟩
  intro X ε u
  have hi (v : E4) : IntegrableOn (X.discrepancyAt g v) Cell.unitCube := by
    apply IntegrableOn.mono_set
      ((X.continuous_discrepancyAt g v).continuousOn.integrableOn_compact
        (isCompact_closedBall (0:E4) 2))
    exact fun x hx => mem_closedBall_zero_iff.mpr (Cell.cube_norm_le hx)
  exact X.cubeCost_le g hC
    (X.cubeOcc_card_sq_le g hc hn hlo hg (X.summable_schwartz_shifted g) hi)
    (X.probe_integrable g) ε u

theorem Cell.cost_nonnegative (X : Cell) (ε : ℝ) : 0 ≤ X.badWeight ε + X.S ε := by
  apply add_nonneg
  · unfold badWeight shiftMean
    exact div_nonneg (integral_nonneg fun _ => by split <;> positivity) (cellVol_pos _).le
  · unfold S shiftMean
    refine div_nonneg (div_nonneg (integral_nonneg ?_) (cellVol_pos _).le) (by norm_num)
    intro u
    dsimp only [Pi.zero_apply]
    split
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl

/-- Theorem 3. The obstruction holds for translation-bounded noncheckerboards
at the unit gap. The periodic estimate uses density one half, a positive rate
and sufficiently large T at the matching tolerance from G. -/
theorem theorem3 (ham : SecondCovolume) (hak : UnitRootClassification)
    (ha : Cloud.Separation) (hc : Cloud.GapCompact) (hk : Cloud.TinyBall)
    (ht : TestFamily) (hp : PeriodicParseval) (hP : PeriodicPoisson)
    (hAJ : FixedTest) (hG : SignedKernels) :
    ∃ c C T₀ ε : ℝ, 0 < c ∧ 0 < C ∧ 0 < T₀ ∧ 0 < ε ∧
      (∀ X : Cloud, X.TranslationBounded → X.UnitGap → ¬ X.Rigid →
        ∀ center : ℝ → E4, c ≤ X.d center) ∧
      (∀ X : Cell, X.Half → ∀ a : ℝ, 0 < a → T₀ ≤ Real.pi^2 / a →
        c * (X.badWeight ε + X.S ε) - C * X.d ≤ X.Δ a) := by
  obtain ⟨c₁,h₁,hgap⟩ := Cloud.uniform_obstruction ha hc hk
  obtain ⟨ε,he,c₂,C,T₀,h₂,hC,hT,hdef⟩ :=
    periodic_inequality ham hak ha hc hk ht hp population_bound hP hAJ hG
  refine ⟨min c₁ c₂,C,T₀,ε,lt_min h₁ h₂,hC,hT,he,?_,?_⟩
  · exact fun X ht hg hn y => (min_le_left _ _).trans (hgap X ht hg hn y)
  intro X hh a ha h
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (X.cost_nonnegative ε)) le_rfl) (hdef X hh a ha h)

end Periodic
