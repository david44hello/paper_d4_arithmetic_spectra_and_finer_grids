-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Quantize

@[expose] public section
noncomputable section
namespace Periodic

open Filter
open scoped Classical Topology ENNReal

namespace Cell

def freq (X : Cell) (i j : Fin X.m) (w : Index) (R : ℝ) : ℝ :=
  (((X.window R i).filter fun n => n+w ∈ X.window R j).card : ℝ) / X.pop R

variable (X : Cell)

/-- Ordered pairs of distinct occurrences inside the ball, normalized per site.
The real reciprocal gives zero for an empty ball. -/
def ballRows (k : E4 → ℝ≥0∞) (R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / X.pop R) *
    (∑ i, ∑ j, ∑ n ∈ X.window R i, ∑ l ∈ X.window R j,
      if (i,n) ≠ (j,l) then k (X.pt i n - X.pt j l) else 0)

theorem ballRows_eq (k : E4 → ℝ≥0∞) (R : ℝ) :
    X.ballRows k R =
      ∑ i, ∑ j, ∑' w : Index, ENNReal.ofReal (X.freq i j w R) *
        (if i = j ∧ w = 0 then 0 else k (X.rep i - X.pt j w)) := by
  have hc (A : Finset Index) :
      ENNReal.ofReal ((A.card : ℝ) / X.pop R) =
        ∑ _n ∈ A, ENNReal.ofReal (1 / X.pop R) := by
    rw [Finset.sum_const, nsmul_eq_mul, one_div, div_eq_mul_inv,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp only [ballRows, freq, hc, Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← (Equiv.subRight n).tsum_eq]
  simp only [Equiv.subRight_apply, add_sub_cancel]
  symm
  refine (tsum_eq_sum (s := X.window R j) ?_).trans ?_
  · intro l hl
    simp only [ite_eq_right hl, zero_mul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hd : X.pt i n - X.pt j l = X.rep i - X.pt j (l-n) := by
      simp only [pt, per_sub]
      abel
    have he : (i,n) = (j,l) ↔ i = j ∧ l-n = 0 := by
      rw [Prod.mk.injEq, sub_eq_zero, @eq_comm _ l n]
    by_cases h : (i,n) = (j,l)
    · rw [ite_eq_left hl, ite_eq_left (he.mp h), ite_eq_right (not_not.mpr h)]
    · rw [ite_eq_left hl, ite_eq_right (mt he.mpr h), ite_eq_left h, hd]

/-- Complete rows averaged over the indexed representatives. -/
def fullRows (k : E4 → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ i, ∑ j, ∑' w : Index,
    if i = j ∧ w = 0 then 0 else k (X.rep i - X.pt j w)) / X.m

private theorem weighted_rows_limit (i j : Fin X.m) (f : Index → ℝ≥0∞) :
    Tendsto (fun R => ∑' w, ENNReal.ofReal (X.freq i j w R) * f w)
      atTop (𝓝 (ENNReal.ofReal (1 / (X.m : ℝ)) * ∑' w, f w)) := by
  have hpop (R : ℝ) : 0 ≤ X.pop R := by
    unfold pop
    exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  let u (R : ℝ) := ((X.window R i).card : ℝ) / X.pop R
  have hu : Tendsto u atTop (𝓝 (1 / (X.m : ℝ))) := by
    simpa only [u, add_zero] using X.weight_limit i 0
  have hub (w : Index) (R : ℝ) : X.freq i j w R ≤ u R := by
    dsimp only [freq, u]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (hpop R)
  have hf (w : Index) :
      Tendsto (X.freq i j w) atTop (𝓝 (1 / (X.m : ℝ))) := by
    let v := X.pt j w - X.rep i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (X.weight_limit i (-‖v‖)) hu ?_ (hub w)
    intro R
    unfold freq
    refine div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hpop R)
    intro n hn
    have hn' := (mem_classIdx X.b).mp hn
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · apply (mem_classIdx X.b).mpr
      exact hn'.trans_le (by linarith [norm_nonneg v])
    · apply (mem_classIdx X.b).mpr
      rw [show X.rep j + per X.b (n+w) = X.rep i + per X.b n + v by
        simp only [v, pt, per_add]
        abel]
      exact lt_of_le_of_lt (norm_add_le _ _) (by linarith only [hn'])
  have hm : 0 < (X.m : ℝ) := Nat.cast_pos.mpr X.pos
  have hp : ENNReal.ofReal (1 / (X.m : ℝ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rw [← ENNReal.tsum_mul_left, ENNReal.tsum_eq_iSup_sum] at ha
    obtain ⟨s, hs⟩ := lt_iSup_iff.mp ha
    have ht := tendsto_finsetSum s fun w _ =>
      ENNReal.Tendsto.mul_const (b := f w)
        (ENNReal.tendsto_ofReal (hf w)) (Or.inl hp)
    filter_upwards [(tendsto_order.mp ht).1 a hs] with R hR
    exact hR.trans_le (ENNReal.sum_le_tsum s)
  · have ht := ENNReal.Tendsto.mul_const (b := ∑' w, f w)
      (ENNReal.tendsto_ofReal hu) (Or.inl hp)
    filter_upwards [(tendsto_order.mp ht).2 b hb] with R hR
    refine lt_of_le_of_lt ?_ hR
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun w =>
      mul_le_mul_left (ENNReal.ofReal_le_ofReal (hub w R)) _

/-- The growing-ball average converges to the complete-row energy,
including when the latter is infinite. -/
theorem ballRows_limit (k : E4 → ℝ≥0∞) :
    Tendsto (X.ballRows k) atTop (𝓝 (X.fullRows k)) := by
  have hm : 0 < (X.m : ℝ) := Nat.cast_pos.mpr X.pos
  have hc : (X.m : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (X.m : ℝ)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hm, ENNReal.ofReal_natCast]
  simp only [fullRows, ENNReal.div_eq_inv_mul, hc, Finset.mul_sum]
  refine (tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ =>
      X.weighted_rows_limit i j (fun w =>
        if i = j ∧ w = 0 then 0 else k (X.rep i - X.pt j w))).congr' ?_
  exact Eventually.of_forall fun R => (X.ballRows_eq k R).symm

end Cell
end Periodic

end
