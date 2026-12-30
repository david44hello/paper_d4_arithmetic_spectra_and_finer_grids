-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

noncomputable section

namespace Periodic

open scoped Pointwise

-- Natural scalars denote repeated pointwise addition.
attribute [local instance 1100] Finset.nsmul

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private theorem card_le_of_outside_sumset {A : Finset G} (h0 : 0 ∈ A)
    (hsym : ∀ a ∈ A, -a ∈ A) {x : G}
    (hx : x ∈ AddSubgroup.closure (A : Set G)) (k : ℕ)
    (hout : x ∉ (3 * k) • A) :
    k * A.card ≤ ((3 * k) • A).card := by
  have mono : Monotone (fun i : ℕ => i • A) :=
    nsmul_left_monotone (Finset.zero_subset.mpr h0)
  have step (i : ℕ) (hi : x ∉ (i + 3) • A) :
      (i • A).card + A.card ≤ ((i + 3) • A).card := by
    -- Stability at radius i + 1 would capture the generated subgroup.
    have hstrict : ¬ ((i + 1) • A + A ⊆ (i + 1) • A) := by
      intro hs
      refine hi (mono (show i + 1 ≤ i + 3 by omega) ?_)
      exact AddSubgroup.closure_induction_right (s := (A : Set G))
        (p := fun y _ => y ∈ (i + 1) • A)
        (Finset.zero_mem_nsmul h0)
        (fun _ _ a ha ih => hs (Finset.add_mem_add ih (show a ∈ A from ha)))
        (fun _ _ a ha ih => hs (Finset.add_mem_add ih (hsym a ha))) hx
    obtain ⟨y, hy, hy'⟩ := Finset.not_subset.mp hstrict
    -- The translate y + A misses the ball of radius i.
    have hd : Disjoint (i • A) (({y} : Finset G) + A) := by
      refine Finset.disjoint_left.mpr ?_
      intro z hz hz'
      obtain ⟨b, hb, a, ha, rfl⟩ := Finset.mem_add.mp hz'
      obtain rfl := Finset.mem_singleton.mp hb
      apply hy'
      rw [succ_nsmul]
      simpa only [add_assoc, add_neg_cancel, add_zero] using
        Finset.add_mem_add hz (hsym a ha)
    have hsub : i • A ∪ (({y} : Finset G) + A) ⊆ (i + 3) • A := by
      refine Finset.union_subset (mono (Nat.le_add_right i 3)) ?_
      rw [succ_nsmul A (i + 2), succ_nsmul A (i + 1)]
      exact Finset.add_subset_add_right (Finset.singleton_subset_iff.mpr hy)
    simpa only [Finset.card_union_of_disjoint hd, Finset.card_singleton_add] using
      Finset.card_le_card hsub
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ] at hout
    rw [Nat.succ_mul, Nat.mul_succ]
    have hk : x ∉ (3 * k) • A :=
      fun h => hout (mono (Nat.le_add_right (3 * k) 3) h)
    exact (Nat.add_le_add (ih hk) (le_refl A.card)).trans (step (3 * k) hout)

/-- Section 3. The cardinality bounds force every element of the generated
subgroup to be a sum of at most 300 elements of A. -/
theorem bounded_number_of_sums (A : Finset G) {m : ℝ}
    (h0 : 0 ∈ A) (hsym : ∀ a ∈ A, -a ∈ A)
    (hA : 0.895 * m ≤ (A.card : ℝ))
    (h300 : (((300 : ℕ) • A).card : ℝ) < 79 * m) :
    (AddSubgroup.closure (A : Set G) : Set G) ⊆ ↑((300 : ℕ) • A) := by
  intro x hx
  change x ∈ (300 : ℕ) • A
  by_contra hout
  have hg : 100 * A.card ≤ ((300 : ℕ) • A).card :=
    card_le_of_outside_sumset h0 hsym hx 100 hout
  have hg' : 100 * (A.card : ℝ) ≤ (((300 : ℕ) • A).card : ℝ) := by
    exact_mod_cast hg
  have ha : 0 ≤ (A.card : ℝ) := by positivity
  linarith only [hA, h300, hg', ha]

end Periodic

end
