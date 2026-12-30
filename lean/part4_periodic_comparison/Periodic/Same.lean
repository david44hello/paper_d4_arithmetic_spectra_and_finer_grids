-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.Charge
public import Periodic.Coordinates
public import Periodic.OccCounts

@[expose] public section
noncomputable section

namespace Periodic

open Finset
open scoped Classical

namespace Cell

theorem same_contacts (X : Cell) (T : Finset (Fin X.m))
    (H : AddSubgroup E4) [Fintype (X.Residue H)]
    (q : Fin X.m → X.Residue H)
    (hq : ∀ i ∈ T, ∀ j ∈ T, ∀ z : H,
      q j - q i = X.project H z ↔ X.rep j - X.rep i - z.val ∈ X.K) :
    (∑ x, (X.retainedCount T q x : ℝ) * ((X.retainedCount T q x : ℝ) - 1)) ≤
      X.contacts 0 * X.m := by
  have hp := X.sum_retainedCount_pairs T q
    (fun z => if z = 0 then (1 : ℝ) else 0)
  simp only [sub_eq_zero, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq] at hp
  have hd : (T.card : ℝ) =
      ∑ i ∈ T, ∑ j ∈ T, if i = j then (1 : ℝ) else 0 := by
    calc
      _ = ∑ _i ∈ T, (1 : ℝ) := by simp
      _ = _ := sum_congr rfl fun i hi => by simp [hi]
  let S := (T ×ˢ T).filter
    (fun p => p.1 ≠ p.2 ∧ X.repClass p.1 = X.repClass p.2)
  have hS : S ⊆ X.collisions := by
    intro p h
    simp only [S, collisions, mem_filter] at h ⊢
    exact ⟨by simp, h.2⟩
  have hm : (X.m : ℝ) ≠ 0 := by exact_mod_cast X.pos.ne'
  rw [X.contacts_zero_eq_collisions, div_mul_cancel₀ _ hm]
  refine le_trans (le_of_eq ?_) (Nat.cast_le.mpr (card_le_card hS))
  unfold S
  simp only [mul_sub, mul_one, sum_sub_distrib]
  rw [hp, X.sum_retainedCount T q, hd, ← sum_sub_distrib,
    natCast_card_filter, sum_product]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have he : q i = q j ↔ X.repClass i = X.repClass j := by
    simpa only [map_zero, sub_eq_zero, AddSubgroup.coe_zero, sub_zero,
      X.repClass_eq_iff] using hq j hj i hi 0
  by_cases hij : i = j <;> simp [hij, he]

end Cell
end Periodic

end
