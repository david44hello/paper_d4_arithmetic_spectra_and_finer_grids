-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.Comparison
public import Periodic.Summable

@[expose] public section
noncomputable section
namespace Periodic

open MeasureTheory
open scoped Classical ENNReal

namespace Cell

def mixtureKernel (μ : Measure {a : ℝ // 0 < a}) (z : E4) : ℝ≥0∞ :=
  ∫⁻ a, ENNReal.ofReal (Real.exp (-a.val * ‖z‖ ^ 2)) ∂μ

variable (X : Cell)

theorem gaussian_rows_eq_energy {a : ℝ} (ha : 0 < a) :
    (∑ i, ∑ j, ∑' w : Index, if i = j ∧ w = 0 then (0 : ℝ≥0∞)
      else ENNReal.ofReal (Real.exp (-a * ‖X.rep i - X.pt j w‖ ^ 2))) /
      (X.m : ℝ≥0∞) = ENNReal.ofReal (X.energy a) := by
  let f (i j : Fin X.m) (w : Index) :=
    if i = j ∧ w = 0 then (0 : ℝ)
    else Real.exp (-a * ‖X.rep i - X.pt j w‖ ^ 2)
  have hn (i j : Fin X.m) (w : Index) : 0 ≤ f i j w := by
    unfold f
    split <;> positivity
  have hs (i j : Fin X.m) : Summable (f i j) := by
    refine Summable.of_norm_bounded
      (gaussian_summable X.b (X.rep i - X.rep j) ha) fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hn i j w)]
    simp only [f, pt, ← sub_sub]
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have ht (i j : Fin X.m) : 0 ≤ ∑' w, f i j w :=
    tsum_nonneg (hn i j)
  have hr (i : Fin X.m) : 0 ≤ ∑ j, ∑' w, f i j w :=
    Finset.sum_nonneg fun j _ => ht i j
  change _ = ENNReal.ofReal ((∑ i, ∑ j, ∑' w, f i j w) / (X.m : ℝ))
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr X.pos),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun i _ => hr i]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => ht i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (hn i j) (hs i j)]
  refine tsum_congr fun w => ?_
  by_cases h : i = j ∧ w = 0 <;> simp [f, h]

/-- Complete ordered rows omit exactly the original occurrence.
The identity holds for arbitrary positive measures, including infinite energy. -/
theorem mixture_rows_eq_mixture (μ : Measure {a : ℝ // 0 < a}) :
    (∑ i, ∑ j, ∑' w : Index, if i = j ∧ w = 0 then (0 : ℝ≥0∞)
      else mixtureKernel μ (X.rep i - X.pt j w)) /
      (X.m : ℝ≥0∞) = X.mixture μ := by
  let F (i j : Fin X.m) (w : Index) (a : {a : ℝ // 0 < a}) :=
    if i = j ∧ w = 0 then (0 : ℝ≥0∞)
    else ENNReal.ofReal (Real.exp (-a.val * ‖X.rep i - X.pt j w‖ ^ 2))
  have hF (i j : Fin X.m) (w : Index) : Measurable (F i j w) := by
    by_cases h : i = j ∧ w = 0 <;>
      simp only [F, h, ite_true, ite_false] <;> fun_prop
  have hS (i j : Fin X.m) : Measurable (fun a => ∑' w, F i j w a) :=
    Measurable.tsum (hF i j)
  have hR (i : Fin X.m) : Measurable (fun a => ∑ j, ∑' w, F i j w a) :=
    Finset.measurable_fun_sum _ fun j _ => hS i j
  have hE (a : {a : ℝ // 0 < a}) :
      ENNReal.ofReal (X.energy a.val) =
        (∑ i, ∑ j, ∑' w, F i j w a) / (X.m : ℝ≥0∞) :=
    (X.gaussian_rows_eq_energy a.property).symm
  simp only [mixture, hE, div_eq_mul_inv]
  have hM : Measurable (fun a => ∑ i, ∑ j, ∑' w, F i j w a) :=
    Finset.measurable_fun_sum _ fun i _ => hR i
  rw [lintegral_mul_const _ hM]
  congr 1
  rw [lintegral_finsetSum Finset.univ (fun i _ => hR i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum Finset.univ (fun j _ => hS i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_tsum fun w => (hF i j w).aemeasurable]
  refine tsum_congr fun w => ?_
  by_cases h : i = j ∧ w = 0 <;> simp [F, h, mixtureKernel]

end Cell
end Periodic

end
