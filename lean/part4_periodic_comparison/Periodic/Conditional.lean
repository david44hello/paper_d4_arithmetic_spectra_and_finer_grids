-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Sample

@[expose] public section
noncomputable section
namespace Periodic

open Filter
open scoped Classical Topology

namespace Cell
variable (X : Cell)

def row (P : E4 → E4 → Prop) (i : Fin X.m) (R : ℝ) : ℝ :=
  (∑ j, ∑ k ∈ X.window R i, ∑ l ∈ X.window R j,
    if P (X.pt i k) (X.pt j l) then (0 : ℝ) else 1) * X.m / (X.pop R)^2

def commonRow (P : E4 → E4 → Prop) (i : Fin X.m) (R : ℝ) : ℝ :=
  (∑ j, ∑ k ∈ classIdx X.b 0 R, ∑ l ∈ classIdx X.b 0 R,
    if P (X.pt i k) (X.pt j l) then (0 : ℝ) else 1) * X.m / (X.pop R)^2

theorem mean_row (P : E4 → E4 → Prop) (R : ℝ) :
    (∑ i, X.row P i R) / X.m = X.rate P R := by
  have hm : (X.m : ℝ) ≠ 0 := by exact_mod_cast X.pos.ne'
  unfold row rate failures
  rw [← Finset.sum_div, ← Finset.sum_mul, div_right_comm,
    mul_div_assoc, div_self hm, mul_one]

private theorem class_enlarge {a A : E4} {c : ℝ}
    (ha : ‖A - a‖ ≤ c) (R : ℝ) :
    classIdx X.b a R ⊆ classIdx X.b A (R+c) := by
  intro k hk
  apply (mem_classIdx X.b).mpr
  rw [show A + per X.b k = (a + per X.b k) + (A - a) by abel]
  exact (norm_add_le _ _).trans_lt
    (add_lt_add_of_lt_of_le ((mem_classIdx X.b).mp hk) ha)

private theorem box_mono {s t S T : Finset Index}
    (hs : s ⊆ S) (ht : t ⊆ T)
    (f : Index → Index → ℝ) (hf : ∀ k l, 0 ≤ f k l) :
    (∑ k ∈ s, ∑ l ∈ t, f k l) ≤ ∑ k ∈ S, ∑ l ∈ T, f k l := by
  calc
    _ ≤ ∑ k ∈ s, ∑ l ∈ T, f k l :=
      Finset.sum_le_sum fun k _ =>
        Finset.sum_le_sum_of_subset_of_nonneg ht fun l _ _ => hf k l
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs fun k _ _ =>
      Finset.sum_nonneg fun l _ => hf k l

/-- Enlarging both windows by fixed amounts costs a vanishing fraction
of the ordered pairs. -/
private theorem box_error (f : Index → Index → ℝ)
    (hf : ∀ k l, 0 ≤ f k l ∧ f k l ≤ 1)
    (a b A B : E4) (c d : ℝ)
    (ha : ‖A - a‖ ≤ c) (hb : ‖B - b‖ ≤ d) :
    Tendsto (fun R =>
      ((∑ k ∈ classIdx X.b A (R+c), ∑ l ∈ classIdx X.b B (R+d), f k l) -
       (∑ k ∈ classIdx X.b a R, ∑ l ∈ classIdx X.b b R, f k l)) /
        (X.pop R)^2) atTop (𝓝 0) := by
  have hm : 0 < (X.m : ℝ) := by exact_mod_cast X.pos
  have hp := mul_pos hm (div_pos ballVol_pos (cellVol_pos X.b))
  have hc := ((class_limit X.b A c).mul (class_limit X.b B d)).sub
    ((class_limit X.b a 0).mul (class_limit X.b b 0))
  have h := hc.div ((X.pop_limit 0).pow 2) (pow_ne_zero 2 hp.ne')
  rw [sub_self, zero_div] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · refine Eventually.of_forall fun R => ?_
    exact div_nonneg (sub_nonneg.mpr
      (box_mono (X.class_enlarge ha R) (X.class_enlarge hb R)
        f (fun k l => (hf k l).1))) (sq_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simp only [Pi.div_apply, add_zero, sq, div_mul_div_comm, ← sub_div]
    rw [div_div_div_cancel_right₀ (by positivity : R^4 * R^4 ≠ 0)]
    refine div_le_div_of_nonneg_right ?_ (mul_self_nonneg _)
    have hg := box_mono (X.class_enlarge ha R) (X.class_enlarge hb R)
      (fun k l => 1 - f k l) (fun k l => sub_nonneg.mpr (hf k l).2)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hg
    linarith only [hg]

private theorem translated_class_sum (u : Index) (R : ℝ) (f : Index → ℝ) :
    (∑ k ∈ classIdx X.b (-per X.b u) R, f k) =
      ∑ k ∈ classIdx X.b 0 R, f (k + u) := by
  symm
  refine Finset.sum_bij (fun k _ => k + u) ?_
    (fun _ _ _ _ h => add_right_cancel h) ?_ (fun _ _ => rfl)
  · intro k hk
    rw [mem_classIdx, per_add, add_comm (per X.b k), ← add_assoc, neg_add_cancel]
    exact (mem_classIdx X.b).mp hk
  · intro k hk
    refine ⟨k - u, ?_, sub_add_cancel k u⟩
    rw [mem_classIdx, zero_add, per_sub, sub_eq_add_neg, add_comm]
    exact (mem_classIdx X.b).mp hk

/-- Section 3. The two translation indices may be shifted independently,
with the first representative held fixed. -/
theorem commonRow_shift_sub_row (P : E4 → E4 → Prop)
    (i : Fin X.m) (u v : Index) :
    Tendsto (fun R =>
      X.commonRow (fun x y => P (x + per X.b u) (y + per X.b v)) i R -
        X.row P i R) atTop (𝓝 0) := by
  let a := -per X.b u
  let b := -per X.b v
  let F (j : Fin X.m) (k l : Index) : ℝ :=
    if P (X.pt i k) (X.pt j l) then 0 else 1
  have hf (j : Fin X.m) (k l : Index) : 0 ≤ F j k l ∧ F j k l ≤ 1 := by
    dsimp only [F]
    split <;> norm_num
  have h (j : Fin X.m) :
      Tendsto (fun R =>
        ((∑ k ∈ classIdx X.b a R, ∑ l ∈ classIdx X.b b R, F j k l) -
         (∑ k ∈ X.window R i, ∑ l ∈ X.window R j, F j k l)) /
          (X.pop R)^2) atTop (𝓝 0) := by
    let c := ‖X.rep i - a‖
    let d := ‖X.rep j - b‖
    have h₁ := X.box_error (F j) (hf j) (X.rep i) (X.rep j)
      (X.rep i) (X.rep j) c d
      (by simpa only [sub_self, norm_zero] using norm_nonneg (X.rep i - a))
      (by simpa only [sub_self, norm_zero] using norm_nonneg (X.rep j - b))
    have h₂ := X.box_error (F j) (hf j) a b
      (X.rep i) (X.rep j) c d le_rfl le_rfl
    have hd := h₁.sub h₂
    rw [sub_self] at hd
    refine hd.congr' (Eventually.of_forall fun R => ?_)
    unfold window
    ring
  have ht := (tendsto_finsetSum Finset.univ fun j _ => h j).mul_const (X.m : ℝ)
  simp only [Finset.sum_const_zero, zero_mul] at ht
  refine ht.congr' (Eventually.of_forall fun R => ?_)
  simp only [a, b, X.translated_class_sum, F, commonRow, row, pt, per_add,
    add_assoc, ← Finset.sum_div, Finset.sum_sub_distrib]
  ring

theorem mean_commonRow_shift_sub_rate (P : E4 → E4 → Prop) (u v : Index) :
    Tendsto (fun R =>
      (∑ i, X.commonRow (fun x y => P (x + per X.b u) (y + per X.b v)) i R) /
        X.m - X.rate P R) atTop (𝓝 0) := by
  have h := (tendsto_finsetSum Finset.univ fun i _ =>
    X.commonRow_shift_sub_row P i u v).div_const (X.m : ℝ)
  simpa only [Finset.sum_sub_distrib, sub_div, mean_row, Finset.sum_const_zero,
    zero_div] using h

end Cell
end Periodic
