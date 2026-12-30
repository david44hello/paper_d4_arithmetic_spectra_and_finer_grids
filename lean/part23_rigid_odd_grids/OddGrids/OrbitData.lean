-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Stationary
public import OddGrids.Fejer
public import OddGrids.Lists

@[expose] public section
noncomputable section
namespace OddGrids
open Real MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal Classical

open FourierTransform
open scoped SchwartzMap

/-- A stationary probability on binary arrays in the orbit closure. -/
structure OrbitLaw (s : ℝ) (X : Config) (g : E4 ≃ᵢ E4) where
  ρ : Measure (E4 → ℝ)
  prob : IsProbabilityMeasure ρ
  binary : ∀ᵐ a ∂ρ, ∀ v ∈ D4, a v = 0 ∨ a v = 1
  stationary : ∀ u ∈ D4, MeasurePreserving (fun (a : E4 → ℝ) v => a (v + u)) ρ ρ
  orbit : ∀ᵐ a ∂ρ, ∃ (Y : Config) (t : ℕ → E4),
    Config.Vague (fun n => X.translate (t n)) Y ∧ Y.UnitGap ∧
    ∃ e : Y.Site ≃ {v : E4 // v ∈ D4 ∧ a v = 1},
      ∀ i, Y.pos i = g (s • (e i).val)

/-- A Poisson summation formula on the physical grid with a character twist. -/
def TwistedComb : Prop :=
  ∀ s : ℝ, 0 < s → ∀ (t : E4) (f : 𝓢(E4, ℂ)),
    HasSum (fun v : D4 => combPhase v.val t * (𝓕 f) (s • v.val))
      ((1 / (2 * (s:ℂ)^4)) * ∑' w : P4, f (s⁻¹ • (w.val - t)))

/-- The unit gap tested from any grid label in grid orientation. -/
def ArrayGap (s : ℝ) (a : E4 → ℝ) : Prop :=
  ∀ u ∈ D4, ∀ f : 𝓢(E4, ℂ), HasCompactSupport f → tsupport f ⊆ Metric.ball (0 : E4) 1 →
    HasSum (fun v : D4 => (a (u + v.val) : ℂ) * (𝓕 f) (s • v.val))
      ((1/2 : ℂ) * f 0)

end OddGrids
