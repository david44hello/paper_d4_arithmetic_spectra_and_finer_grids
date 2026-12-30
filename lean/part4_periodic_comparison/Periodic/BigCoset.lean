-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Quantize
public import Periodic.Modes

@[expose] public section
noncomputable section
namespace Periodic
open scoped Classical RealInnerProductSpace

namespace Cell

theorem exists_paired_of_power (X : Cell) (T : Finset (Fin X.m))
    (hp : X.PolarSlice T) [Fintype (X.spanA T)]
    (havg : (∑ g : X.spanA T, X.power T g.val) =
      (Fintype.card (X.spanA T) : ℝ) * ∑ i ∈ T, ∑ j ∈ T,
        (if (∀ v, X.proj v ∈ X.spanA T →
          Whole (dot2 v (X.rep i - X.rep j))) then (1 : ℝ) else 0))
    (hl : ∀ g ∈ X.spanA T, 0.996 * (X.m : ℝ)^2 ≤ X.power T g) :
    ∃ Z ⊆ T, 0.995 ≤ X.fraction Z ∧
      ∀ v ∈ diffSet (X.slice T), Paired (X.slice Z) v := by
  let R (i j : Fin X.m) : Prop :=
    ∀ v, X.proj v ∈ X.spanA T → Whole (dot2 v (X.rep i - X.rep j))
  let row (i : Fin X.m) := T.filter (R i)
  have hm : 0 < (X.m : ℝ) := Nat.cast_pos.mpr X.pos
  have hG : 0 < (Fintype.card (X.spanA T) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hs : (∑ _g : X.spanA T, 0.996 * (X.m : ℝ)^2) ≤
      ∑ g : X.spanA T, X.power T g.val :=
    Finset.sum_le_sum fun g _ => hl g.val g.property
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, havg] at hs
  have hsum : 0.996 * (X.m : ℝ)^2 ≤ ∑ i ∈ T, ((row i).card : ℝ) := by
    simpa only [Finset.sum_boole, row, R] using le_of_mul_le_mul_left hs hG
  have hT : T.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hsum
    exact (not_lt_of_ge hsum) (mul_pos (by norm_num) (pow_pos hm _))
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image T (fun j => (row j).card) hT
  refine ⟨row i, Finset.filter_subset _ _, ?_, ?_⟩
  · have hc : (T.card : ℝ) ≤ X.m :=
      Nat.cast_le.mpr (by simpa only [Fintype.card_fin] using Finset.card_le_univ T)
    rw [fraction, le_div_iff₀ hm]
    refine le_of_mul_le_mul_left ?_ hm
    calc
      _ = 0.995 * (X.m : ℝ)^2 := by ring
      _ ≤ 0.996 * (X.m : ℝ)^2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      _ ≤ ∑ j ∈ T, ((row j).card : ℝ) := hsum
      _ ≤ ∑ _j ∈ T, ((row i).card : ℝ) :=
        Finset.sum_le_sum fun j hj => Nat.cast_le.mpr (hi j hj)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
  · intro v hv
    have hv' : X.proj v ∈ X.spanA T :=
      AddSubgroup.subset_closure ((X.mem_A_iff T _).mpr ⟨v, hv, rfl⟩)
    have hw (x : E4) (hx : x ∈ X.slice (row i)) :
        Whole (dot2 v (X.rep i - x)) := by
      obtain ⟨j, hj, hx⟩ := hx
      have hij : R i j := (Finset.mem_filter.mp hj).2
      rw [show X.rep i - x = (X.rep i - X.rep j) - (x - X.rep j) by abel,
        dot2, inner_sub_right, mul_sub]
      exact (hij v hv').sub (hp v hv _ hx)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [show x - y = (X.rep i - y) - (X.rep i - x) by abel,
      dot2, inner_sub_right, mul_sub]
    exact (hw y hy).sub (hw x hx)

end Cell
end Periodic
end
