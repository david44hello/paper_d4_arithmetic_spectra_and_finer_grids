-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Quantize
public import Periodic.Budget

@[expose] public section
noncomputable section
namespace Periodic

open Filter
open scoped Classical Topology

namespace Cell

theorem row_limit (X : Cell) :
    ∃ (R : ℕ → ℝ) (u : Fin X.m → ℝ), Tendsto R atTop atTop ∧
      (∀ i, 0 ≤ u i) ∧ rowMean u = X.d ∧
      ∀ i, Tendsto (fun n => X.row (Absolute eta) i (R n)) atTop (𝓝 (u i)) := by
  let f (R : ℝ) (i : Fin X.m) := X.row (Absolute eta) i R
  have hm : 0 < (X.m : ℝ) := Nat.cast_pos.mpr X.pos
  have hn (R : ℝ) (i : Fin X.m) : 0 ≤ f R i := by
    unfold f row
    refine div_nonneg (mul_nonneg ?_ hm.le) (sq_nonneg _)
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      Finset.sum_nonneg fun l _ => ?_
    split <;> norm_num
  have hmean (R : ℝ) : (∑ i, f R i) / X.m = X.rate (Absolute eta) R :=
    X.mean_row (Absolute eta) R
  have hnn (R : ℝ) : 0 ≤ X.rate (Absolute eta) R := by
    rw [← hmean]
    exact div_nonneg (Finset.sum_nonneg fun i _ => hn R i) hm.le
  obtain ⟨r, hr, htop⟩ := exists_seq_tendsto_liminf
    (f := atTop) (u := X.rate (Absolute eta))
    (isCoboundedUnder_ge_of_le (x := 1) atTop (X.rate_le_one (Absolute eta)))
    (isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall hnn))
  have hK : IsCompact (Set.Icc (0 : Fin X.m → ℝ) (fun _ => (X.m : ℝ))) :=
    isCompact_Icc
  have hbox (n : ℕ) :
      f (r n) ∈ Set.Icc (0 : Fin X.m → ℝ) (fun _ => (X.m : ℝ)) := by
    refine ⟨fun i => hn (r n) i, fun i => ?_⟩
    have h := X.rate_le_one (Absolute eta) (r n)
    rw [← hmean, div_le_one hm] at h
    exact (Finset.single_le_sum (f := f (r n)) (fun j _ => hn (r n) j)
      (Finset.mem_univ i)).trans h
  obtain ⟨u, hu, φ, hφ, ht⟩ := hK.tendsto_subseq (x := fun n => f (r n)) hbox
  have hi : ∀ i, Tendsto (fun n => f (r (φ n)) i) atTop (𝓝 (u i)) :=
    tendsto_pi_nhds.mp ht
  refine ⟨r ∘ φ, u, htop.comp hφ.tendsto_atTop, fun i => hu.1 i, ?_, hi⟩
  have havg : Tendsto (fun n => X.rate (Absolute eta) (r (φ n))) atTop
      (𝓝 (rowMean u)) := by
    simp only [← hmean, rowMean, Fintype.card_fin]
    exact (tendsto_finsetSum Finset.univ fun i _ => hi i).div_const (X.m : ℝ)
  exact tendsto_nhds_unique havg (hr.comp hφ.tendsto_atTop)

end Cell
end Periodic

end
