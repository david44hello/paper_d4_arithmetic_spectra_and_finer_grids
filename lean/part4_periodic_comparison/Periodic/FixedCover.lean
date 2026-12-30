-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.Matching
public import Periodic.Bin

@[expose] public section
noncomputable section
namespace Periodic

open scoped Classical

namespace Cloud

theorem nearby_good (X : Cloud) (x : E4) (R r : ℝ)
    (hR : 0 < R) (hr : 0 < r) (hsmall : r ≤ R / 12)
    (hi : (X.count R x : ℝ) / 7 ≤ X.count (2 * R / 3) x)
    (hn : 0 < X.count R x)
    (hloc : ∀ y z, X.count r y ≤ 2 * X.count r z)
    (hpos : ∀ y, 0 < X.count r y)
    (S : Finset X.ι) (hS : S ⊆ X.window R x)
    (hsize : (0.96 : ℝ) * X.count R x ≤ S.card)
    (w : E4) (hw : ‖w‖ ≤ R / 4) :
    ∃ i ∈ S, ∃ j ∈ S, ‖X.pos j - (X.pos i + w)‖ < r := by
  by_contra hno
  let A := X.window (2 * R / 3) x ∩ S
  let B := X.window R x \ S
  have hu : X.window (2 * R / 3) x ∪ S ⊆ X.window R x := by
    refine Finset.union_subset ?_ hS
    intro i hi'
    rw [X.mem_window, Metric.mem_ball] at hi' ⊢
    linarith only [hi', hR]
  have hA : (X.count (2 * R / 3) x : ℝ) + S.card ≤
      (X.count R x : ℝ) + A.card := by
    unfold count
    rw [← Nat.cast_add, ← Finset.card_union_add_card_inter, Nat.cast_add]
    exact add_le_add (Nat.cast_le.mpr (Finset.card_le_card hu)) le_rfl
  have hB : (B.card : ℝ) + S.card = (X.count R x : ℝ) := by
    unfold B count
    rw [← Nat.cast_add, Finset.card_sdiff_of_subset hS,
      Nat.sub_add_cancel (Finset.card_le_card hS)]
  have hbig : 2 * (B.card : ℝ) < (A.card : ℝ) := by
    have hn' : 0 < (X.count R x : ℝ) := Nat.cast_pos.mpr hn
    norm_num at hsize
    linarith only [hi, hn', hsize, hA, hB]
  have hex : ∃ n : ℕ, ∃ y : E4, X.count r y = n := ⟨_, x, rfl⟩
  obtain ⟨z, hz⟩ := Nat.find_spec hex
  have hmin (y : E4) : X.count r z ≤ X.count r y := by
    rw [hz]
    exact Nat.find_min' hex ⟨y, rfl⟩
  let P (i j : X.ι) := ‖X.pos j - (X.pos i + w)‖ < r
  have hleft (i : X.ι) (hia : i ∈ A) :
      X.count r z ≤ (B.filter (P i)).card := by
    obtain ⟨hi', hiS⟩ := Finset.mem_inter.mp hia
    rw [X.mem_window, Metric.mem_ball] at hi'
    refine (hmin (X.pos i + w)).trans ?_
    unfold count
    apply Finset.card_le_card
    intro j hj
    rw [X.mem_window, Metric.mem_ball] at hj
    have hjR : j ∈ X.window R x := by
      rw [X.mem_window, Metric.mem_ball]
      have hs : dist (X.pos i + w) (X.pos i) = ‖w‖ := by
        rw [dist_eq_norm, add_sub_cancel_left]
      linarith only [dist_triangle (X.pos j) (X.pos i + w) x,
        dist_triangle (X.pos i + w) (X.pos i) x,
        hj, hi', hs, hw, hsmall, hr]
    rw [dist_eq_norm] at hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hjR, fun hjS => hno ⟨i, hiS, j, hjS, hj⟩⟩, hj⟩
  have hright (j : X.ι) :
      (A.filter fun i => P i j).card ≤ 2 * X.count r z := by
    refine le_trans ?_ (hloc (X.pos j - w) z)
    unfold count
    apply Finset.card_le_card
    intro i hi'
    rw [X.mem_window, Metric.mem_ball, dist_eq_norm, norm_sub_rev,
      show X.pos j - w - X.pos i = X.pos j - (X.pos i + w) by abel]
    exact (Finset.mem_filter.mp hi').2
  have hm : 0 < (X.count r z : ℝ) := Nat.cast_pos.mpr (hpos z)
  refine (not_le_of_gt (mul_lt_mul_of_pos_right hbig hm)) ?_
  calc
    (A.card : ℝ) * X.count r z = ∑ _i ∈ A, (X.count r z : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ A, ((B.filter (P i)).card : ℝ) :=
      Finset.sum_le_sum fun i hi' => Nat.cast_le.mpr (hleft i hi')
    _ = ∑ j ∈ B, ((A.filter fun i => P i j).card : ℝ) := by
      simp only [Finset.natCast_card_filter]
      exact Finset.sum_comm
    _ ≤ ∑ _j ∈ B, (2 : ℝ) * X.count r z := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact_mod_cast hright j
    _ = 2 * (B.card : ℝ) * X.count r z := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring

end Cloud
end Periodic

end
