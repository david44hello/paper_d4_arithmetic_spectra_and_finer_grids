-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

public import Periodic.Estimate
public import Periodic.AJfreq
public import Periodic.AJphysical

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

open MeasureTheory
open scoped FourierTransform

theorem low_charge_of_test (hp : PeriodicPoisson) (ht : FixedTest) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ r, s ≤ r → LowCharge r := by
  obtain ⟨g,m,hm,hn,h0,h1,hneg,hgap⟩ := ht
  have hcont : Continuous (ftReal g) := (𝓕 g).continuous.re
  obtain ⟨s,hs,hs1,hg⟩ := Cell.exists_nonpos_radius (ftReal g) hcont hneg
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E4) s).bddAbove_image hcont.continuousOn
  let B := max 0 M
  have hall (x : E4) : ftReal g x ≤ B := by
    rcases le_total s ‖x‖ with h | h
    · exact (hg x h).trans (le_max_left _ _)
    · exact (hM (Set.mem_image_of_mem _ (mem_closedBall_zero_iff.mpr h))).trans (le_max_right _ _)
  obtain ⟨β,hβ,hc⟩ := aj_small_B_charge B hm hgap
  refine ⟨s,hs,hs1,fun r hr => ⟨β,hβ,?_⟩⟩
  intro X hh hx
  obtain ⟨ha,hb,he⟩ := hp X hh g
  apply hc _ _ _ (X.Bstar_nonneg r) hx
  have hu := X.low_modes_upper (ftReal g) (r := r) (fun v hv => hg v (hr.trans hv))
    hall hb ((X.finite_dualPeriod r).subset fun v h => ⟨h.1,h.2.2⟩)
  change (∑' v, mode X (ftReal g) v) ≤ B * X.Bstar r at hu
  have h := X.charge_lower (fun x => (g x).re) m hm h0 h1 hn ha
  rw [he] at h
  linarith only [hu,h]

theorem signed_estimate (hg : SignedKernels) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < 1 → SignedEstimate ε r := by
  obtain ⟨ε,c,C,he,hc,hC,h⟩ := hg
  refine ⟨ε,he,?_⟩
  intro r hr hr'
  obtain ⟨b,T₁,hb,hb'⟩ := h r hr hr'
  refine ⟨c,C,1/2,b,T₁,hc,hC,by norm_num,hb,?_⟩
  intro X hh a ha hT
  obtain ⟨g,hn,hv,hD,hX⟩ := hb' a ha hT
  obtain ⟨hs,hsm,hF⟩ := hX X hh
  have hl := X.residual_lower (residual g a) hn hv hsm
  change Real.exp (b * (Real.pi^2 / a)) * X.Bstar r ≤ ∑' v, mode X (residual g a) v at hl
  simp only [Cell.Δ, thetaD] at hD hF ⊢
  linarith only [hs,hD,hF,hl]

end Periodic
