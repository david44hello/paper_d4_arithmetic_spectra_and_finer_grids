-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.Charge
public import Periodic.Coordinates
public import Periodic.Blocks

@[expose] public section
noncomputable section
namespace Periodic

open Finset
open scoped Classical

namespace Cell

theorem simplex_contacts (X : Cell) (T : Finset (Fin X.m))
    (H : AddSubgroup E4) (q : Fin X.m → X.Residue H)
    (hq : ∀ i ∈ T, ∀ j ∈ T, ∀ z : H,
      q j - q i = X.project H z ↔ X.rep j - X.rep i - z.val ∈ X.K)
    {m k : ℕ} (v : Fin m → Fin k → H)
    (hu : ∀ e ∈ simplexEdges m k, ‖(simplexDiff v e).val‖ = 1)
    (hd : Set.InjOn (simplexDiff v) (simplexEdges m k : Set _)) :
    (∑ i ∈ T, ∑ j ∈ T, ∑ e ∈ simplexEdges m k,
      (if q j - q i = X.project H (simplexDiff v e) then (1 : ℝ) else 0)) ≤
      (X.m : ℝ) * X.contacts 1 := by
  let B (i j : Fin X.m) :=
    (finite_near X.b (X.rep i - X.rep j) 1).toFinset
  have hB (i j : Fin X.m) (n : Index) (h : ‖X.rep i - X.pt j n‖ = 1) :
      n ∈ B i j := by
    unfold B
    rw [Set.Finite.mem_toFinset]
    change ‖per X.b n - (X.rep i - X.rep j)‖ ≤ 1
    rw [norm_sub_rev, sub_sub]
    exact h.le
  let C (i j : Fin X.m) := (B i j).filter fun n =>
    ¬ (i = j ∧ n = 0) ∧ ‖X.rep i - X.pt j n‖ = 1
  have htotal : (X.m : ℝ) * X.contacts 1 =
      ∑ i, ∑ j, ((C i j).card : ℝ) := by
    have hm : (X.m : ℝ) ≠ 0 := by exact_mod_cast X.pos.ne'
    rw [contacts, mul_div_cancel₀ _ hm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold C
    rw [natCast_card_filter]
    refine tsum_eq_sum fun n hn => ?_
    apply ite_eq_right
    intro h
    exact hn (hB i j n h.2)
  rw [htotal]
  calc
    _ ≤ ∑ i ∈ T, ∑ j ∈ T, ((C i j).card : ℝ) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      let S := (simplexEdges m k).filter fun e =>
        q j - q i = X.project H (simplexDiff v e)
      have hlift : ∀ e ∈ S, ∃ n : Index,
          X.pt j n - X.rep i = (simplexDiff v e).val := by
        intro e he
        have hp := (hq i hi j hj (simplexDiff v e)).mp (mem_filter.mp he).2
        obtain ⟨n, hn⟩ := (mem_span_iff_per X.b _).mp (X.K.neg_mem hp)
        refine ⟨n, ?_⟩
        rw [pt, ← hn]
        abel
      choose! f hf using hlift
      have hinj : Set.InjOn f (S : Set _) := by
        intro e he d hd' hed
        apply hd (mem_filter.mp he).1 (mem_filter.mp hd').1
        apply Subtype.ext
        rw [← hf e he, ← hf d hd', hed]
      rw [← natCast_card_filter, Nat.cast_le]
      change S.card ≤ (C i j).card
      rw [← card_image_of_injOn hinj]
      apply card_le_card
      intro n hn
      obtain ⟨e, he, rfl⟩ := mem_image.mp hn
      have hunit : ‖X.rep i - X.pt j (f e)‖ = 1 := by
        rw [norm_sub_rev, hf e he, hu e (mem_filter.mp he).1]
      refine mem_filter.mpr ⟨hB i j _ hunit, ?_, hunit⟩
      rintro ⟨rfl, h0⟩
      simp [h0, pt, per] at hunit
    _ ≤ ∑ i ∈ T, ∑ j, ((C i j).card : ℝ) :=
      sum_le_sum fun i _ =>
        sum_le_sum_of_subset_of_nonneg (subset_univ T)
          fun j _ _ => Nat.cast_nonneg _
    _ ≤ _ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ T)
        fun i _ _ => sum_nonneg fun j _ => Nat.cast_nonneg _

end Cell
end Periodic

end
