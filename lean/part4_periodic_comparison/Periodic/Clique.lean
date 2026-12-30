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

theorem clique_eq (X : Cell) {G : Type} [AddCommGroup G] [Fintype G]
    (T : Finset (Fin X.m)) (q : Fin X.m → G) {m k : ℕ}
    (v : Fin m → Fin k → G) :
    (∑ a, cliquePairs (X.retainedCount T q) (v a)) =
      ∑ i ∈ T, ∑ j ∈ T, ∑ e ∈ simplexEdges m k,
        if q j - q i = simplexDiff v e then (1 : ℝ) else 0 := by
  let n := X.retainedCount T q
  have edge (u w : G) :
      (∑ i ∈ T, ∑ j ∈ T, if q j - q i = w - u then (1 : ℝ) else 0) =
        ∑ t : G, (n (t + u) : ℝ) * n (t + w) := by
    have h := X.sum_retainedCount_pairs T q
      (fun z => if -z = w - u then 1 else 0)
    simp only [neg_sub] at h
    rw [← h]
    simp only [sub_eq_iff_eq_add, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq']
    refine (Equiv.sum_comp (Equiv.addRight u)
      (fun x => (n x : ℝ) * n (w - u + x))).symm.trans ?_
    refine sum_congr rfl fun t _ => ?_
    change (n (t + u) : ℝ) * n (w - u + (t + u)) = _
    rw [show w - u + (t + u) = t + w by abel]
  calc
    _ = ∑ e ∈ simplexEdges m k, ∑ i ∈ T, ∑ j ∈ T,
        if q j - q i = simplexDiff v e then (1 : ℝ) else 0 := by
      simp only [cliquePairs, simplexEdges, sum_filter, Fintype.sum_prod_type,
        simplexDiff]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      have hi : univ.erase i = univ.filter (fun j => i ≠ j) := by
        ext j
        simp [ne_comm]
      rw [sum_comm, hi, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      split
      · exact (edge (v a i) (v a j)).symm
      · rfl
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

end Cell
end Periodic

end
