-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.GapData

@[expose] public section
noncomputable section
namespace Periodic

open MeasureTheory
open scoped Classical

namespace Cloud

theorem count_sandwich (X : Cloud) (g : E4 → ℝ)
    (hg : Integrable g) (hnn : ∀ z, 0 ≤ g z)
    (prob : (∫ z, g z) = 1)
    (hconv : ∀ R : ℝ, 0 ≤ R → ∀ x : E4,
      Integrable (fun z => g z * (X.count R (x - z) : ℝ)) ∧
      (∫ z, g z * (X.count R (x - z) : ℝ)) = rho * (R ^ 4 * ballVol))
    {δ T : ℝ} (_hδ₀ : 0 ≤ δ) (hδ : δ < 1) (hT : 0 < T)
    (hmass : 1 - δ ≤ ∫ z in Metric.ball (0 : E4) T, g z) :
    ∀ R : ℝ, T < R → ∀ x : E4,
      (1 - δ) * (X.count R x : ℝ) ≤ rho * ((R + T) ^ 4 * ballVol) ∧
      rho * ((R - T) ^ 4 * ballVol) ≤
        (X.count R x : ℝ) + δ * (rho * (R ^ 4 * ballVol) / (1 - δ)) := by
  let B := Metric.ball (0 : E4) T
  have hB : MeasurableSet B := measurableSet_ball
  change 1 - δ ≤ ∫ z in B, g z at hmass
  rw [← integral_indicator hB] at hmass
  have hnear (x z : E4) (hz : z ∈ B) : dist x (x - z) < T := by
    rw [dist_eq_norm, sub_sub_cancel]
    exact mem_ball_zero_iff.mp hz
  have hshift (r : ℝ) (x y : E4) (h : dist x y < T) :
      (X.count r x : ℝ) ≤ (X.count (r + T) y : ℝ) := by
    rw [Nat.cast_le]
    unfold count
    refine Finset.card_le_card ?_
    intro i hi
    rw [X.mem_window, Metric.mem_ball] at hi ⊢
    exact (dist_triangle (X.pos i) x y).trans_lt (add_lt_add hi h)
  have upper (r : ℝ) (hr : 0 ≤ r) (y : E4) :
      (1 - δ) * (X.count r y : ℝ) ≤ rho * ((r + T) ^ 4 * ballVol) := by
    obtain ⟨hi, he⟩ := hconv (r + T) (add_nonneg hr hT.le) y
    refine (mul_le_mul_of_nonneg_right hmass (Nat.cast_nonneg (X.count r y))).trans ?_
    rw [← integral_mul_const, ← he]
    refine integral_mono ?_ hi ?_
    · exact (hg.indicator hB).mul_const _
    intro z
    dsimp only
    by_cases hz : z ∈ B
    · rw [Set.indicator_of_mem hz]
      exact mul_le_mul_of_nonneg_left (hshift r y (y - z) (hnear y z hz)) (hnn z)
    · rw [Set.indicator_of_notMem hz, zero_mul]
      exact mul_nonneg (hnn z) (Nat.cast_nonneg _)
  intro R hR x
  refine ⟨upper R (hT.trans hR).le x, ?_⟩
  have hr : 0 ≤ R - T := sub_nonneg.mpr hR.le
  obtain ⟨hi, he⟩ := hconv (R - T) hr x
  let M := rho * (R ^ 4 * ballVol) / (1 - δ)
  have hu (y : E4) : (X.count (R - T) y : ℝ) ≤ M := by
    unfold M
    rw [le_div_iff₀ (sub_pos.mpr hδ), mul_comm]
    simpa only [sub_add_cancel] using upper (R - T) hr y
  have hM : 0 ≤ M := (Nat.cast_nonneg (X.count (R - T) x)).trans (hu x)
  have htail : (∫ z, g z - B.indicator g z) ≤ δ := by
    rw [integral_sub hg (hg.indicator hB), prob]
    linarith only [hmass]
  have hc : Integrable (fun z => g z * (X.count R x : ℝ)) := hg.mul_const _
  have ht : Integrable (fun z => (g z - B.indicator g z) * M) :=
    (hg.sub (hg.indicator hB)).mul_const M
  calc
    _ = (∫ z, g z * (X.count (R - T) (x - z) : ℝ)) := he.symm
    _ ≤ (∫ z, g z * (X.count R x : ℝ) + (g z - B.indicator g z) * M) := by
      refine integral_mono hi ?_ ?_
      · exact hc.add ht
      intro z
      dsimp only
      by_cases hz : z ∈ B
      · rw [Set.indicator_of_mem hz, sub_self, zero_mul, add_zero]
        have hs := hshift (R - T) (x - z) x (by
          rw [dist_comm]
          exact hnear x z hz)
        rw [sub_add_cancel] at hs
        exact mul_le_mul_of_nonneg_left hs (hnn z)
      · rw [Set.indicator_of_notMem hz, sub_zero]
        exact (mul_le_mul_of_nonneg_left (hu (x - z)) (hnn z)).trans
          (le_add_of_nonneg_left (mul_nonneg (hnn z) (Nat.cast_nonneg _)))
    _ ≤ _ := by
      rw [integral_add hc ht, integral_mul_const, integral_mul_const, prob, one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right htail hM)

end Cloud
end Periodic
end
