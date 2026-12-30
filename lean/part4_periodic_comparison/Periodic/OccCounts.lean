-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.Geometry
public import Periodic.Blocks

@[expose] public section
noncomputable section
namespace Periodic

open Finset
open scoped Classical Pointwise

namespace Cell
variable (X : Cell)

def repClass (i : Fin X.m) : E4 ⧸ X.K :=
  QuotientAddGroup.mk' X.K (X.rep i)

lemma repClass_eq_iff (i j : Fin X.m) :
    X.repClass i = X.repClass j ↔ X.rep i - X.rep j ∈ X.K := by
  simp only [repClass, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem]

def collisions : Finset (Fin X.m × Fin X.m) :=
  (univ ×ˢ univ : Finset (Fin X.m × Fin X.m)).filter
    (fun p => p.1 ≠ p.2 ∧ X.repClass p.1 = X.repClass p.2)

lemma contacts_nonneg (s : ℝ) : 0 ≤ X.contacts s := by
  unfold contacts
  refine div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    tsum_nonneg fun k => ?_) (by positivity)
  split <;> norm_num

private lemma zero_contact_pair (i j : Fin X.m) :
    (∑' k : Index, if ¬ (i = j ∧ k = 0) ∧ ‖X.rep i - X.pt j k‖ = 0
      then (1 : ℝ) else 0) =
    if i ≠ j ∧ X.repClass i = X.repClass j then 1 else 0 := by
  simp only [norm_eq_zero, pt, ← sub_sub, sub_eq_zero]
  by_cases h : X.repClass i = X.repClass j
  · obtain ⟨k, hk⟩ := (mem_span_iff_per X.b _).mp ((X.repClass_eq_iff i j).mp h)
    rw [tsum_eq_single k]
    · by_cases hij : i = j
      · have hk0 : k = 0 := by
          apply per_injective X.b
          rw [← hk, hij]
          simp [per]
        simp [hij, hk0]
      · simp [hij, hk, h]
    · intro l hl
      apply ite_eq_right
      intro he
      exact hl (per_injective X.b (he.2.symm.trans hk))
  · have hn (k : Index) : X.rep i - X.rep j ≠ per X.b k := by
      intro hk
      apply h
      rw [repClass_eq_iff, hk]
      exact X.per_mem k
    simp [hn, h]

/-- Each ordered pair of distinct indices in the same period class
contributes exactly one contact at distance zero. -/
theorem contacts_zero_eq_collisions :
    X.contacts 0 = (X.collisions.card : ℝ) / X.m := by
  rw [contacts, collisions, Finset.natCast_card_filter, Finset.sum_product]
  simp only [X.zero_contact_pair]

theorem card_image_repClass (hc : X.Charged) (T : Finset (Fin X.m))
    (hT : 0.995 ≤ X.fraction T) :
    0.895 * (X.m : ℝ) ≤ ((T.image X.repClass).card : ℝ) := by
  have hm : 0 < (X.m : ℝ) := Nat.cast_pos.mpr X.pos
  have hC : X.contacts 0 ≤ 0.2 := by
    unfold Charged at hc
    norm_num at hc ⊢
    linarith only [hc, X.contacts_nonneg 1]
  rw [X.contacts_zero_eq_collisions, div_le_iff₀ hm] at hC
  rw [fraction, le_div_iff₀ hm] at hT
  have hn : 2 * (T.card - (T.image X.repClass).card) ≤ X.collisions.card := by
    refine (two_mul_excess_le_collisions X.repClass T).trans (card_le_card ?_)
    intro p hp
    simpa only [collisions, mem_filter] using hp
  have hr : 2 * ((T.card : ℝ) - (T.image X.repClass).card) ≤
      (X.collisions.card : ℝ) := by
    rw [← Nat.cast_sub Finset.card_image_le]
    exact_mod_cast hn
  norm_num at hT hC ⊢
  linarith only [hT, hC, hr]

theorem card_sub_image_repClass (hc : X.Charged) (T : Finset (Fin X.m))
    (hT : 0.995 ≤ X.fraction T) :
    0.895 * (X.m : ℝ) ≤
      ((T.image X.repClass - T.image X.repClass).card : ℝ) :=
  (X.card_image_repClass hc T hT).trans
    (Nat.cast_le.mpr Finset.card_le_card_sub_self)

end Cell
end Periodic

end
