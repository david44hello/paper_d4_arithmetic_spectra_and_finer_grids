-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

public import Periodic.Closure
public import Periodic.Clique
public import Periodic.Contacts
public import Periodic.Same
public import Periodic.PolarGrid
public import Periodic.Generation

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

namespace Cell
variable (X : Cell)

theorem observation (hh : X.Half) (ham : SecondCovolume) (hak : UnitRootClassification)
    (hc : X.Charged) : X.Observation := by
  intro T hf hi
  let H := generated (X.slice T)
  obtain ⟨hk,hd,hsp⟩ := X.generated_lattice hf hi
  letI : DiscreteTopology H := hd
  obtain ⟨hfin, hcard⟩ := X.quotient_covolume (H := H) hk
  letI : Finite (X.Residue H) := hfin
  letI : Fintype (X.Residue H) := Fintype.ofFinite _
  obtain ⟨q,hq⟩ := X.generated_residues hf
  have hM := Nat.cast_pos (α := ℝ) |>.mpr X.pos
  have hV : ZLattice.covolume H.toIntSubmodule ≠ 0 := by
    intro he
    rw [he, mul_zero] at hcard
    exact (cellVol_pos X.b).ne hcard
  have counts : QuotientCounts (X.retainedCount T q) X.m
      (ZLattice.covolume H.toIntSubmodule) (X.fraction T) (X.contacts 0) := by
    refine ⟨?_,?_,X.same_contacts T H q hq⟩
    · rw [← Nat.card_eq_fintype_card, eq_div_iff hV]
      exact hcard.trans hh
    · rw [X.sum_retainedCount, fraction, div_mul_cancel₀ _ hM.ne']
  have hvol := counts.covolume_lt_sqrt_five (X.contacts_nonneg 1) hc hf
  by_cases hu : ∃ v ∈ H, ‖v‖ = 1
  · rcases hak H hd hsp hi hu with ⟨L,hL⟩ | ⟨k,m,V,v,hr,hv,he,hdi⟩
    · refine ⟨L, ?_⟩
      rintro z ⟨n,hn,_⟩
      exact hL z fun i => ⟨n i, hn i⟩
    · let w := fun a i => X.project H (v a i)
      have hsum : ∑ a, cliquePairs (X.retainedCount T q) (w a) ≤
          (X.m : ℝ) * X.contacts 1 := by
        rw [X.clique_eq T q w]
        refine le_trans (le_of_eq ?_) (X.simplex_contacts T H q hq v he hdi)
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun e _ => ?_
        have hw : simplexDiff w e = X.project H (simplexDiff v e) := (map_sub _ _ _).symm
        by_cases h : q j - q i = X.project H (simplexDiff v e) <;> simp [hw,h]
      exact (hr.excluded_of_quotient counts hv w hsum (X.contacts_nonneg 0)
        (X.contacts_nonneg 1) hc hf).elim
  · apply ham H hd hsp hi hvol
    intro v hv hn
    obtain ⟨n,he⟩ := hi v hv
    have hpos := norm_pos_iff.mpr hn
    have hp : 0 < n := by
      exact_mod_cast (show (0:ℝ) < (n:ℝ) from he ▸ sq_pos_of_pos hpos)
    have hne : n ≠ 1 := by
      intro h
      rw [h, Int.cast_one] at he
      exact hu ⟨v,hv,by nlinarith⟩
    rw [he]
    exact_mod_cast (show 2 ≤ n by omega)

theorem polar_facts (hh : X.Half) (hi : X.Integral) : X.PolarFacts := by
  refine ⟨X.finite_ambient hi,?_,fun z => (X.annihilator hi z).mp⟩
  rw [X.card_ambient hh hi]
  push_cast
  exact le_rfl

end Cell
end Periodic
