-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Lists
public import OddGrids.Boxes

@[expose] public section
noncomputable section
namespace OddGrids
open Real MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal Classical

/-- For dense lists in expanding balls with energy converging to the minimum
at a fixed positive rate, there is a subsequence on which the normalized count
of pairs separated by each k-fold lattice vector tends to one. -/
def EqualityPairs (k : ℕ) : Prop :=
  ∀ s : ℕ → Sample k, Tendsto (fun n => (s n).radius) atTop atTop → Dense s →
    ∀ a : ℝ, 0 < a → Tendsto (fun n => (s n).energy a) atTop (𝓝 (energyD4 a)) →
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ v ∈ D4,
      Tendsto (fun n => pair (s (φ n)).N (s (φ n)).x ((k : ℝ) • v)) atTop (𝓝 1)

/-- Oriented period action preserving multiplicities. -/
def HasPeriods (k : ℕ) (X : Config) : Prop :=
  ∃ g : E4 ≃ᵢ E4, ∀ v ∈ D4, ∃ e : X.Site ≃ X.Site,
    ∀ i, g.symm (X.pos (e i)) = g.symm (X.pos i) + Real.sqrt (k : ℝ) • v

end OddGrids
