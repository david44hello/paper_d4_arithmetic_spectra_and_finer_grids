-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Defect
public import Periodic.Event
public import Periodic.OffGrid
public import Periodic.Main

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

open MeasureTheory

/-- The conclusion of the periodic part of Theorem 3 at a fixed G tolerance. -/
def PeriodicDefect (ε : ℝ) :=
  ∃ c C T₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < T₀ ∧
    ∀ X : Cell, X.Half → ∀ a : ℝ, 0 < a → T₀ ≤ Real.pi^2 / a →
      c * (X.badWeight ε + X.S ε) - C * X.d ≤ X.Δ a

def LowCharge (r : ℝ) :=
  ∃ β : ℝ, 0 < β ∧ ∀ X : Cell, X.Half → X.Bstar r ≤ β → X.Charged

def SignedEstimate (ε r : ℝ) :=
  ∃ c₁ C₁ c₂ c₃ T₁ : ℝ, 0 < c₁ ∧ 0 ≤ C₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
    ∀ X : Cell, X.Half → ∀ a : ℝ, 0 < a → T₁ ≤ Real.pi^2 / a →
      c₁ * X.S ε - C₁ * X.badWeight ε +
        c₂ * Real.exp (c₃ * (Real.pi^2 / a)) * X.Bstar r ≤ X.Δ a

def LocalEstimate (ε L₀ r : ℝ) :=
  ∃ C₂ K : ℝ, 0 < C₂ ∧ 0 < K ∧ ∀ X : Cell, X.Half →
    X.badWeight ε ≤ C₂ * (X.Bstar r + X.prF L₀) ∧
      X.prClosePair L₀ ≤ K * X.Bstar r

theorem absorb (ham : SecondCovolume) (hak : UnitRootClassification)
    {ε L₀ r : ℝ} (hcharge : LowCharge r)
    (hs : SignedEstimate ε r) (hl : LocalEstimate ε L₀ r) : PeriodicDefect ε := by
  obtain ⟨β,hβ,hc⟩ := hcharge
  obtain ⟨c₁,C₁,c₂,c₃,T₁,h₁,h₁',h₂,h₃,hG⟩ := hs
  obtain ⟨C₂,K,h₂',hK,hlocal⟩ := hl
  let V := 125 * volume.real (Cell.eventBall L₀)
  have hV : 0 ≤ V := mul_nonneg (by norm_num) measureReal_nonneg
  let ι := {X : Cell // X.Half}
  obtain ⟨c,C,T₀,hcc,hC,hT,hbound⟩ := periodic_defect_absorption.{0}
    T₁ (K + V) h₁ h₁' h₂ h₃ h₂'.le hβ (by positivity : (0:ℝ) < 1 / 10^10)
  have hsmall (Y : ι) (hb : Y.val.Bstar r ≤ β) (hd : Y.val.d ≤ 1/10^10) :
      Y.val.prF L₀ ≤ (K+V)*(Y.val.Bstar r + Y.val.d) := by
    have ht := (theorem2 ham hak Y.val Y.property (hc _ Y.property hb)).1 hd
    obtain ⟨L,z,hz⟩ := Y.val.offgrid_bound L₀ Y.property ht
    change Y.val.prOffGrid L₀ L z ≤ V * Y.val.d at hz
    have hnn : 0 ≤ Y.val.d := Y.val.defect_nn _
    linarith only [Y.val.prF_union L₀ L z, hz, (hlocal _ Y.property).2,
      mul_nonneg hV (Y.val.Bstar_nonneg r), mul_nonneg hK.le hnn]
  refine ⟨c,C,T₀,hcc,hC,hT,?_⟩
  intro X hh a _ ha
  exact hbound (ι := ι) (fun Y => Y.val.badWeight ε) (fun Y => Y.val.S ε)
    (fun Y => Y.val.Bstar r) (fun Y => Y.val.d) (fun Y => Y.val.prF L₀) (fun Y => Y.val.Δ)
    (fun Y => Y.val.Bstar_nonneg _) (fun Y => Y.val.defect_nn _)
    (fun Y => Y.val.prF_le_one _) (fun Y => (hlocal _ Y.property).1) hsmall
    (fun Y => hG _ Y.property) ⟨X,hh⟩ a ha

end Periodic
