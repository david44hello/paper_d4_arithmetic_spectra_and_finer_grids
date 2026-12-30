-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Reciprocal

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

/-- An admissible test controls large populations through a weighted
discrepancy. This condition will be used only for the first test. -/
def PopulationBound : Prop :=
  ∀ g : SchwartzMap E4 ℂ, (∀ y, 0 ≤ (g y).re) → (∫ y, g y) = 1 →
    ∀ c : ℝ, 0 < c → (∀ y : E4, ‖y‖ ≤ 3 → c ≤ (g y).re) →
      ∃ C : ℝ, ∀ (X : Cell) (ε : ℝ) (u : E4),
        X.cubeCost ε u ≤ C * (1 + X.probe g u)

/-- Estimate (6) and the corresponding close-pair bound, with a common
frequency radius less than one. -/
theorem cube_estimate (ha : Cloud.Separation) (hc : Cloud.GapCompact)
    (hk : Cloud.TinyBall) (ht : TestFamily) (hp : PeriodicParseval)
    (hpop : PopulationBound) {ε : ℝ} (he : 0 < ε) :
    ∃ L r : ℝ, r < 1 ∧ ∀ s, r ≤ s → LocalEstimate ε L s := by
  obtain ⟨L,hL,ho⟩ := Cloud.one_ball ha hc hk
  obtain ⟨g,hdet,hgap,hn,hi,c,hc',hlo⟩ := ht
  obtain ⟨C,hC⟩ := hpop (g 0) hn hi c hc' hlo
  obtain ⟨k,hk',K,hK,hb⟩ := cubeCost_le_finite_probes g ε L (C := C)
    (by
      intro u hf hz
      obtain ⟨φ,Y,_,hty,hgy,hm⟩ := hdet u hz
      have hno := Cell.no_failure_limit hm hL (fun n => hf (φ n))
      have hy : Y.Rigid := by
        by_contra h
        exact hno (ho Y hty hgy h _)
      obtain ⟨n,hgood⟩ := (Cell.good_of_limit hm hy he).exists
      refine ⟨φ n, ?_⟩
      exact ite_eq_right (not_not.mpr hgood))
    (fun x => hC _ _ _)
  obtain ⟨r,D,hr,hD,hb'⟩ := finite_control hp g hgap
    (fun X => X.cubeCost ε) (fun X => X.F L)
    (fun X u => by unfold Cell.cubeCost; split <;> positivity)
    (fun X => X.measurableSet_F L) (by
      refine ⟨k,hk',K,hK,?_⟩
      intro X hh u
      simpa only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply] using hb (⟨X,hh⟩,u))
  obtain ⟨l,hl,K',hK',hcross⟩ := closePair_le_finite_probes g L (by
    intro u hz
    obtain ⟨φ,Y,_,hty,hgy,hm⟩ := hdet u hz
    obtain ⟨n,h⟩ := (Cell.no_close_limit hm hL (ha Y hty hgy)).exists
    exact ⟨φ n,h⟩)
  obtain ⟨r',D',hr',hD',hcross'⟩ := finite_control hp g hgap
    (fun X u => if X.closePair L u then 1 else 0) (fun _ _ => False)
    (fun _ _ => by split <;> norm_num) (fun _ => by simp) (by
      refine ⟨l,hl,K',hK',?_⟩
      intro X hh u
      simpa using hcross (⟨X,hh⟩,u))
  refine ⟨L,max r r',max_lt hr hr',?_⟩
  intro s hs
  refine ⟨D,D',hD,hD',?_⟩
  intro X hh
  have hz : X.shiftProb (fun _ => False) = 0 := by simp [Cell.shiftProb,Cell.shiftMean]
  have hprob := hcross' X hh
  rw [hz,add_zero] at hprob
  exact ⟨(hb' X hh).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (X.Bstar_mono (le_trans (le_max_left _ _) hs)) _) hD.le),
    hprob.trans (mul_le_mul_of_nonneg_left
      (X.Bstar_mono (le_trans (le_max_right _ _) hs)) hD'.le)⟩

theorem periodic_inequality (ham : SecondCovolume) (hak : UnitRootClassification)
    (ha : Cloud.Separation) (hc : Cloud.GapCompact) (hk : Cloud.TinyBall)
    (ht : TestFamily) (hp : PeriodicParseval) (hpop : PopulationBound)
    (hP : PeriodicPoisson) (hAJ : FixedTest) (hG : SignedKernels) :
    ∃ ε : ℝ, 0 < ε ∧ PeriodicDefect ε := by
  obtain ⟨ε,he,hS⟩ := signed_estimate hG
  obtain ⟨L,r,hr,h⟩ := cube_estimate ha hc hk ht hp hpop he
  obtain ⟨s,hs,hs',hch⟩ := low_charge_of_test hP hAJ
  exact ⟨ε,he,absorb ham hak (hch _ (le_max_right r s))
    (hS _ (lt_max_of_lt_right hs) (max_lt hr hs')) (h (max r s) (le_max_left _ _))⟩

end Periodic
