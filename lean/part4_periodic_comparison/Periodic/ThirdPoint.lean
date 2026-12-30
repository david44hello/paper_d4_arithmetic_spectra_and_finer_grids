-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Quantize
public import Periodic.Comparison
public import Periodic.Residues

@[expose] public section
noncomputable section
namespace Periodic

open Filter
open scoped Classical Topology

namespace Cell

def StepIn (X : Cell) (R r t : ℝ) (p y : E4) : Prop :=
  ∀ z, X.Site z → ‖z‖ < R → ‖z-p‖ ≤ 2*r →
    Near t (‖z-y‖^2 - ‖p-y‖^2)

variable (X : Cell) {r : ℝ}

theorem stepIn_iff {R t : ℝ} {p y : E4} (hp : ‖p‖ < R - 2*r) :
    X.StepIn R r t p y ↔ X.Step r t p y := by
  refine ⟨fun h z hz hd => h z hz ?_ hd, fun h z hz _ => h z hz⟩
  linarith only [norm_sub_norm_le z p, hp, hd]

theorem stepIn_rate_bounds (R t : ℝ) (hr : 0 ≤ r) :
    0 ≤ X.rate (X.Step r t) R - X.rate (X.StepIn R r t) R ∧
    X.rate (X.Step r t) R - X.rate (X.StepIn R r t) R ≤
      (X.pop R - X.pop (R - 2*r)) / X.pop R := by
  by_cases hR : X.pop R = 0
  · simp [rate, hR]
  simp only [rate, ← sub_div]
  constructor
  · refine div_nonneg (sub_nonneg.mpr ?_) (sq_nonneg _)
    unfold failures
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    by_cases h : X.Step r t (X.pt i k) (X.pt j l)
    · have hi : X.StepIn R r t (X.pt i k) (X.pt j l) := fun z hz _ => h z hz
      simp [h, hi]
    · rw [ite_eq_right h]
      split <;> norm_num
  · rw [← mul_div_mul_right (X.pop R - X.pop (R - 2*r)) (X.pop R) hR,
      ← sq (X.pop R)]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    unfold failures pop
    simp only [← Finset.sum_sub_distrib]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hs : X.window (R - 2*r) i ⊆ X.window R i := by
      intro k hk
      apply (mem_classIdx X.b).mpr
      exact ((mem_classIdx X.b).mp hk).trans_le (by linarith)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_sdiff hs]
    refine (add_le_of_nonpos_right ?_).trans ?_
    · refine Finset.sum_nonpos fun k hk => Finset.sum_nonpos fun l _ => ?_
      have hp : ‖X.pt i k‖ < R - 2*r := (mem_classIdx X.b).mp hk
      simp [X.stepIn_iff (t := t) (y := X.pt j l) hp]
    · calc
        _ ≤ ∑ _k ∈ X.window R i \ X.window (R - 2*r) i,
              ∑ _l ∈ X.window R j, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
            split <;> split <;> norm_num
        _ = _ := by
          simp [Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs)]

theorem stepIn_rate_difference (t : ℝ) (hr : 0 ≤ r) :
    Tendsto (fun R => X.rate (X.Step r t) R - X.rate (X.StepIn R r t) R)
      atTop (𝓝 0) := by
  have hm : 0 < (X.m : ℝ) := Nat.cast_pos.mpr X.pos
  have hp := mul_pos hm (div_pos ballVol_pos (cellVol_pos X.b))
  have hb : Tendsto (fun R => (X.pop R - X.pop (R - 2*r)) / X.pop R)
      atTop (𝓝 0) := by
    have h := ((X.pop_limit 0).sub (X.pop_limit (-(2*r)))).div
      (X.pop_limit 0) hp.ne'
    rw [sub_self, zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simp only [Pi.div_apply, Pi.sub_apply, add_zero, ← sub_eq_add_neg, ← sub_div]
    exact div_div_div_cancel_right₀ (by positivity : R^4 ≠ 0) _ _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun R => (X.stepIn_rate_bounds R t hr).1)
    (fun R => (X.stepIn_rate_bounds R t hr).2)

/-- Restricting the third site to the sampling ball preserves the lower limit. -/
theorem liminf_stepIn (t : ℝ) (hr : 0 ≤ r) :
    liminf (fun R => X.rate (X.StepIn R r t) R) atTop =
      X.defect (X.Step r t) := by
  let g (R : ℝ) := X.rate (X.StepIn R r t) R
  have hd : Tendsto (X.rate (X.Step r t) - g) atTop (𝓝 0) :=
    X.stepIn_rate_difference t hr
  have hg : IsBoundedUnder (· ≥ ·) atTop g := by
    refine isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun R => ?_)
    unfold g rate failures
    refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_) (sq_nonneg _)
    split <;> norm_num
  have hc : IsCoboundedUnder (· ≥ ·) atTop g :=
    isCoboundedUnder_ge_of_le (x := 1) atTop fun R => X.rate_le_one (X.StepIn R r t) R
  have h₁ := le_liminf_add hd.isBoundedUnder_ge hd.isBoundedUnder_le hg hc
  have h₂ := liminf_add_le hd.isBoundedUnder_ge hd.isBoundedUnder_le hg hc
  rw [hd.liminf_eq, zero_add, sub_add_cancel] at h₁
  rw [hd.limsup_eq, zero_add, sub_add_cancel] at h₂
  exact le_antisymm h₁ h₂

theorem J_eq_liminf_stepIn (hr : 0 ≤ r) :
    X.J r = liminf (fun R => X.rate (X.StepIn R r (eta/2)) R) atTop :=
  (X.liminf_stepIn (eta/2) hr).symm

end Cell
end Periodic
