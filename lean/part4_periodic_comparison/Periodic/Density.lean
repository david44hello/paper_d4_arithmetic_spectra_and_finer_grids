-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.CountAsymptotic
public import Periodic.Convolution
public import Periodic.CountBounds
public import Periodic.Cross
public import Periodic.BinsGeo

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

open MeasureTheory
namespace Cloud

/-- The common low-frequency probability kernel of AA Section 2. -/
def LowPass : Prop :=
  ∃ g : E4 → ℝ, Measurable g ∧ Integrable g ∧ (∀ z, 0 ≤ g z) ∧ (∫ z, g z) = 1 ∧
    ∀ X : Cloud, X.TranslationBounded → X.UnitGap →
      ∀ y, HasSum (fun i => g (y - X.pos i)) rho

/-- Only convergence of the common density is needed. Truncation of the
kernel gives both sides without rates of convergence for the tail. -/
theorem density_of_filter (h : LowPass) : CommonDensity := by
  obtain ⟨g,hm,hi,hn,hp,hg⟩ := h
  apply common_density_of_sandwich
  intro δ hδ hδ'
  obtain ⟨T,hT,hT'⟩ := g_tail g hi hp δ hδ
  refine ⟨T,hT,fun X ht hx => X.count_sandwich g hi hn hp ?_ hδ.le hδ' hT hT'⟩
  exact fun R hr x => (X.count_convolution g hm hn (hg X ht hx) R hr x).2

/-- Uniform obstruction in one open ball. -/
def Obstruction (L : ℝ) : Prop :=
  ∀ X : Cloud, X.TranslationBounded → X.UnitGap → ¬ X.Rigid →
    ∀ y, X.LocalFailure L y

theorem gap_defect (hd : CommonDensity) {L₀ : ℝ} (hL : 0 < L₀) (ho : Obstruction L₀) :
    ∃ c : ℝ, 0 < c ∧
      ∀ X : Cloud, X.TranslationBounded → X.UnitGap → ¬ X.Rigid →
        ∀ center : ℝ → E4, c ≤ X.d center := by
  obtain ⟨M,hM⟩ := hd.exists_count_bound L₀
  obtain ⟨r,hr,hcounts⟩ := hd.exists_comparable_counts
  obtain ⟨c₀,k,hc,hk⟩ := bin_from_cross M L₀ (eta / (2*r)) hL (by unfold eta; positivity)
  apply theorem3_1 (k := k) hc
  · exact fun X ht hg => X.growth_of_density (hd.uniformDensity X ht hg)
  intro X ht hg hn
  obtain ⟨hcomp,hpos⟩ := hcounts X ht hg
  have hden := hd.uniformDensity X ht hg
  exact hk X hden (hM X ht hg) (ho X ht hg hn)
    (X.cross_for_close hden L₀ hr hcomp hpos)

end Cloud
end Periodic
