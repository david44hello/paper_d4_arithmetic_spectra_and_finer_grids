-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Budget

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

namespace Cell
variable (X : Cell)

private theorem window_ratio :
    Tendsto (fun R => ((classIdx X.b 0 R).card : ℝ) / X.pop R) atTop
      (𝓝 (1 / (X.m : ℝ))) := by
  have hp := div_pos ballVol_pos (cellVol_pos X.b)
  have hm : 0 < (X.m : ℝ) := by exact_mod_cast X.pos
  have h := (class_limit X.b 0 0).div (X.pop_limit 0) (mul_pos hm hp).ne'
  rw [show ballVol / cellVol X.b / (X.m * (ballVol / cellVol X.b)) =
     1 / (X.m : ℝ) by rw [mul_comm, ← div_div, div_self hp.ne']] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  simp only [add_zero]
  exact div_div_div_cancel_right₀ (by positivity : R^4 ≠ 0) _ _

private theorem finite_cover {ι : Type} [Fintype ι] (I : ι → Fin X.m) (u : ι → Index)
    (B : Finset (Fin X.m))
    (h : ∀ j ∈ B, ∀ v : Index, ∃ t, ¬ Absolute eta (X.pt (I t) (u t)) (X.pt j v)) (R : ℝ) :
    (B.card : ℝ) * (((classIdx X.b 0 R).card : ℝ) / X.pop R)^2 * X.m ≤
      ∑ t, X.commonRow (fun x y => Absolute eta (x + per X.b (u t))
        (y + per X.b 0)) (I t) R := by
  let A := classIdx X.b 0 R
  let f (t : ι) (j : Fin X.m) (k l : Index) : ℝ :=
    if Absolute eta (X.pt (I t) k + per X.b (u t)) (X.pt j l + per X.b 0)
    then 0 else 1
  have nn (t j k l) : 0 ≤ f t j k l := by unfold f; split <;> norm_num
  have hf (j : Fin X.m) (hj : j ∈ B) (k l : Index) : 1 ≤ ∑ t, f t j k l := by
    obtain ⟨t, ht⟩ := h j hj (l-k)
    have he : f t j k l = 1 := by
      unfold f
      apply ite_eq_right
      intro hp
      apply ht
      unfold Absolute at hp ⊢
      rw [show X.pt (I t) (u t) - X.pt j (l-k) =
        X.pt (I t) k + per X.b (u t) - (X.pt j l + per X.b 0) by
          simp only [pt, per_sub, show per X.b 0 = 0 by simp [per]]; abel]
      exact hp
    exact he.symm.le.trans (Finset.single_le_sum (f := fun s => f s j k l)
      (fun t _ => nn t j k l) (Finset.mem_univ t))
  have H : (B.card : ℝ) * A.card ^ 2 ≤
      ∑ t, ∑ j, ∑ k ∈ A, ∑ l ∈ A, f t j k l := by
    calc
      _ = ∑ _j ∈ B, ∑ _k ∈ A, ∑ _l ∈ A, (1:ℝ) := by simp [sq]
      _ ≤ ∑ j ∈ B, ∑ k ∈ A, ∑ l ∈ A, ∑ t, f t j k l :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k _ =>
          Finset.sum_le_sum fun l _ => hf j hj k l
      _ = ∑ t, ∑ j ∈ B, ∑ k ∈ A, ∑ l ∈ A, f t j k l := by
        rw [Finset.sum_comm (s := Finset.univ) (t := B)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm (s := Finset.univ) (t := A)]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun t _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun j _ _ =>
          Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => nn t j k l
  unfold commonRow
  rw [← Finset.sum_div, ← Finset.sum_mul, div_pow, ← mul_div_assoc, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right H (Nat.cast_nonneg _)) (sq_nonneg _)

theorem budget_of_limits (R : ℕ → ℝ) (u : Fin X.m → ℝ) (hR : Tendsto R atTop atTop)
    (hn : ∀ i, 0 ≤ u i) (hm : rowMean u = X.d)
    (hl : ∀ i, Tendsto (fun n => X.row (Absolute eta) i (R n)) atTop (𝓝 (u i))) :
    Nonempty X.Budget := by
  refine ⟨⟨u,hn,hm,?_⟩⟩
  intro ι inst I w B h
  have hsum (t : ι) : Tendsto (fun n => X.commonRow
      (fun x y => Absolute eta (x + per X.b (w t)) (y + per X.b 0)) (I t) (R n))
      atTop (𝓝 (u (I t))) := by
    have he := ((X.commonRow_shift_sub_row (Absolute eta) (I t) (w t) 0).comp hR).add (hl (I t))
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using he
  have hp : 0 < (X.m : ℝ) := by exact_mod_cast X.pos
  have ha := ((((X.window_ratio.comp hR).pow 2).const_mul (B.card : ℝ)).mul_const (X.m : ℝ))
  rw [show (B.card : ℝ) * (1 / (X.m : ℝ))^2 * X.m = X.fraction B by unfold fraction; field_simp] at ha
  exact le_of_tendsto_of_tendsto ha (tendsto_finsetSum Finset.univ fun t _ => hsum t)
    (Eventually.of_forall fun n => X.finite_cover I w B h (R n))

end Cell
end Periodic
