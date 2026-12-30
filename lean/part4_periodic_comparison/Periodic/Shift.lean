-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Sample

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

namespace Cell
variable (X : Cell)

private theorem two_windows (j : Fin X.m) (w : Index) (R : ℝ)
    (f : Index → ℝ) (hf : ∀ l, 0 ≤ f l) (hh : ∀ l, 1 ≤ f l + f (l+w)) :
    ((X.window (R + -‖per X.b w‖) j).card : ℝ) ≤ 2 * ∑ l ∈ X.window R j, f l := by
  let S := X.window (R + -‖per X.b w‖) j
  have hsub : S ⊆ X.window R j := by
    intro l hl
    apply (mem_classIdx X.b).mpr
    exact ((mem_classIdx X.b).mp hl).trans_le (by linarith [norm_nonneg (per X.b w)])
  have hsub' : S.image (· + w) ⊆ X.window R j := by
    intro l hl
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hl
    apply (mem_classIdx X.b).mpr
    rw [per_add, ← add_assoc]
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith [(mem_classIdx X.b).mp hk])
  calc
    _ = ∑ _l ∈ S, (1:ℝ) := by simp [S]
    _ ≤ ∑ l ∈ S, (f l + f (l+w)) := Finset.sum_le_sum fun l _ => hh l
    _ = (∑ l ∈ S, f l) + ∑ l ∈ S.image (· + w), f l := by
      rw [Finset.sum_add_distrib, Finset.sum_image (fun a _ b _ he => add_right_cancel he)]
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ => hf l)
        (Finset.sum_le_sum_of_subset_of_nonneg hsub' fun l _ _ => hf l)

theorem simultaneous (Pass : E4 → E4 → Prop) (h : X.defect Pass < 1/2)
    (v : E4) (hv : v ∈ X.K) :
    ∃ p y, X.Site p ∧ X.Site y ∧ Pass p y ∧ Pass p (y+v) := by
  obtain ⟨w, rfl⟩ := (mem_span_iff_per X.b v).mp hv
  by_contra hn
  let c := -‖per X.b w‖
  have lower (R : ℝ) : X.pop R * X.pop (R+c) ≤ 2 * X.failures Pass R := by
    unfold pop failures
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k _ => ?_
    apply X.two_windows j w R
    · intro l
      split <;> norm_num
    intro l
    have he : X.pt j (l+w) = X.pt j l + per X.b w := by rw [pt, pt, per_add, add_assoc]
    split
    · next hl =>
        rw [ite_eq_right (show ¬ Pass (X.pt i k) (X.pt j (l+w)) from fun hl' =>
          hn ⟨_, _, X.pt_site i k, X.pt_site j l, hl, he ▸ hl'⟩)]
        norm_num
    · split <;> norm_num
  have hm : 0 < (X.m : ℝ) := by exact_mod_cast X.pos
  have hp := mul_pos hm (div_pos ballVol_pos (cellVol_pos X.b))
  have ht : Tendsto (fun R => X.pop (R+c) / X.pop R) atTop (𝓝 1) := by
    have hr := (X.pop_limit c).div (X.pop_limit 0) hp.ne'
    rw [div_self hp.ne'] at hr
    refine hr.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    simp only [add_zero]
    exact div_div_div_cancel_right₀ (by positivity : R^4 ≠ 0) _ _
  obtain ⟨a, ha, ha'⟩ := exists_between h
  refine ha.not_ge (le_liminf_of_le (isCoboundedUnder_ge_of_le (x := 1) atTop
    (X.rate_le_one Pass)) ?_)
  filter_upwards [X.pop_pos, ht.eventually (lt_mem_nhds (show 2*a < 1 by linarith))]
    with R hR hb
  have hmul := (lt_div_iff₀ hR).mp hb
  unfold rate
  rw [le_div_iff₀ (sq_pos_of_pos hR)]
  nlinarith only [mul_lt_mul_of_pos_left hmul hR, lower R]

end Cell
end Periodic
