-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

public import Mathlib
public import Periodic.CubeData
public import Periodic.Summable
public import Periodic.OccCounts

@[expose] public section
noncomputable section
namespace Periodic

open scoped Classical

namespace Cell

theorem charge_lower (X : Cell) (g : E4 → ℝ) (m : ℝ) (hm : 0 < m)
    (h0 : 9 * m ≤ g 0)
    (h1 : ∀ x : E4, ‖x‖ = 1 → 2 * m ≤ g x)
    (hn : ∀ x, 0 ≤ g x)
    (hs : ∀ z : E4, Summable (fun n : Index => g (z - per X.b n))) :
    g 0 + m * (9 * X.contacts 0 + 2 * X.contacts 1) ≤ X.rowSum g := by
  let c (s : ℝ) (i j : Fin X.m) (k : Index) : ℝ :=
    if ¬ (i = j ∧ k = 0) ∧ ‖X.rep i - X.pt j k‖ = s then 1 else 0
  have hc (s : ℝ) (i j : Fin X.m) : Summable (c s i j) := by
    let B := (finite_near X.b (X.rep i - X.rep j) s).toFinset
    have h (k : Index) (hk : k ∉ B) : c s i j k = 0 := by
      unfold c
      apply ite_eq_right
      intro he
      apply hk
      unfold B
      rw [Set.Finite.mem_toFinset]
      change ‖per X.b k - (X.rep i - X.rep j)‖ ≤ s
      rw [norm_sub_rev, sub_sub]
      exact he.2.le
    exact (hasSum_sum_of_ne_finset_zero h).summable
  have hpair (i j : Fin X.m) :
      (if i = j then g 0 else 0) +
        m * (9 * (∑' k, c 0 i j k) + 2 * (∑' k, c 1 i j k)) ≤
        ∑' k : Index, g (X.rep i - X.pt j k) := by
    let d (k : Index) := if i = j ∧ k = 0 then g 0 else 0
    have hd : HasSum d (if i = j then g 0 else 0) := by
      have h (k : Index) (hk : k ∉ ({0} : Finset Index)) : d k = 0 := by
        simp only [Finset.mem_singleton] at hk
        simp [d, hk]
      simpa [d] using hasSum_sum_of_ne_finset_zero h
    have hg : Summable (fun k : Index => g (X.rep i - X.pt j k)) := by
      simpa only [pt, ← sub_sub] using hs (X.rep i - X.rep j)
    have hw := (((hc 0 i j).hasSum.mul_left 9).add
      ((hc 1 i j).hasSum.mul_left 2)).mul_left m
    refine hasSum_le ?_ (hd.add hw) hg.hasSum
    intro k
    change d k + m * (9 * c 0 i j k + 2 * c 1 i j k) ≤
      g (X.rep i - X.pt j k)
    by_cases h : i = j ∧ k = 0
    · obtain ⟨rfl, rfl⟩ := h
      simp [d, c, pt, per]
    simp only [d, c, ite_eq_right h, and_iff_right h, zero_add]
    by_cases hz : ‖X.rep i - X.pt j k‖ = 0
    · simpa [norm_eq_zero.mp hz, mul_comm m] using h0
    by_cases hu : ‖X.rep i - X.pt j k‖ = 1
    · simpa [hu, mul_comm m] using h1 _ hu
    · simpa only [ite_eq_right hz, ite_eq_right hu, mul_zero, add_zero] using
        hn (X.rep i - X.pt j k)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hpair i j
  have hdiag : (∑ i : Fin X.m, ∑ j : Fin X.m,
      if i = j then g 0 else 0) = g 0 * (X.m : ℝ) := by
    simp [nsmul_eq_mul, mul_comm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hdiag] at hsum
  have hM : 0 < (X.m : ℝ) := Nat.cast_pos.mpr X.pos
  unfold rowSum
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hsum hM.le)
  rw [add_div, mul_div_cancel_right₀ _ hM.ne']
  simp only [contacts, c, mul_div_assoc, add_div]

end Cell
end Periodic

end
