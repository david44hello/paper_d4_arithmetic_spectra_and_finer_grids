-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.Probes

@[expose] public section
noncomputable section
namespace Periodic

open Filter MeasureTheory
open scoped Classical Topology

namespace Cell

theorem finite_probe_expectation (X : Cell) {f : E4 → ℝ}
    (hf : ∀ x, 0 ≤ f x) (A : E4 → Prop)
    (hA : MeasurableSet {x | A x})
    (Z : ℕ → E4 → ℝ) (D : ℕ → ℝ) (k : ℕ) (B K : ℝ) (hK : 0 < K)
    (hi : ∀ i < k, IntegrableOn (Z i) (ZSpan.fundamentalDomain X.b))
    (he : ∀ i < k, X.shiftMean (Z i) ≤ D i * B)
    (hu : ∀ x, f x ≤ K * ((if A x then (1 : ℝ) else 0) +
      ∑ i ∈ Finset.range k, Z i x)) :
    X.shiftMean f ≤ K * (X.shiftProb A + (∑ i ∈ Finset.range k, D i) * B) := by
  have ha := X.integrable_shiftIndicator hA
  have hz : ∀ i ∈ Finset.range k,
      Integrable (Z i) (volume.restrict (ZSpan.fundamentalDomain X.b)) :=
    fun i h => (hi i (Finset.mem_range.mp h)).integrable
  have hs := integrable_finsetSum (Finset.range k) (f := Z) hz
  calc
    X.shiftMean f ≤ X.shiftMean (fun x => K * ((if A x then 1 else 0) +
        ∑ i ∈ Finset.range k, Z i x)) := by
      unfold shiftMean
      refine div_le_div_of_nonneg_right ?_ (cellVol_pos X.b).le
      exact integral_mono_of_nonneg (Eventually.of_forall hf)
        ((ha.add hs).const_mul K) (Eventually.of_forall hu)
    _ = K * (X.shiftProb A + ∑ i ∈ Finset.range k, X.shiftMean (Z i)) := by
      unfold shiftProb shiftMean
      rw [integral_const_mul, integral_add ha hs,
        integral_finsetSum (Finset.range k) hz, mul_div_assoc, add_div,
        Finset.sum_div]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (Finset.sum_le_sum fun i h => he i (Finset.mem_range.mp h))) hK.le

/-- Near any shift, no new occurrence enters the closed cube window. -/
private theorem eventually_cubeWindow_subset (X : Cell) (u : E4) :
    ∀ᶠ v in 𝓝 u, ∀ o : X.Occ,
      X.shifted v o ∈ cubeWindow → X.shifted u o ∈ cubeWindow := by
  let S := {o : X.Occ | X.posAt o ∈ Metric.ball (-u) 24}
  have hS : S.Finite := X.asCloud.finite_ball 24 (-u)
  have hc : IsClosed cubeWindow :=
    isClosed_le (Metric.continuous_infDist_pt unitCube) continuous_const
  have hs : ∀ᶠ v in 𝓝 u, ∀ o ∈ S,
      X.shifted v o ∈ cubeWindow → X.shifted u o ∈ cubeWindow := by
    rw [eventually_all_finite hS]
    intro o _
    rw [eventually_imp_distrib_right]
    have ht : Continuous (fun v => X.shifted v o) := by
      unfold shifted
      fun_prop
    exact fun h => hc.mem_of_frequently_of_tendsto h (ht.tendsto u)
  filter_upwards [hs, Metric.ball_mem_nhds u zero_lt_one] with v hv hd
  intro o ho
  refine hv o ?_ ho
  change Metric.infDist (X.shifted v o) unitCube ≤ 20 at ho
  obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff unitCube_nonempty).mp
    (ho.trans_lt (show (20 : ℝ) < 21 by norm_num))
  change dist (X.posAt o) (-u) < 24
  rw [dist_eq_norm, sub_neg_eq_add]
  have ht := dist_triangle4 (X.posAt o + u) (X.posAt o + v) y 0
  simp only [dist_zero_right, dist_add_left] at ht
  rw [dist_comm u v] at ht
  unfold shifted at hxy
  linarith only [ht, Metric.mem_ball.mp hd, hxy, cube_norm_le hy]

theorem isOpen_goodCube (X : Cell) (ε : ℝ) :
    IsOpen {u | X.goodCube ε u} := by
  rw [isOpen_iff_eventually]
  rintro u ⟨L, c, M, h₁, h₂, he, hx, hz⟩
  have hM : ∀ᶠ v in 𝓝 u, ∀ p ∈ M,
      ‖X.shifted v p.1 - (c + L p.2.val)‖ < ε := by
    rw [eventually_all_finset]
    intro p hp
    have hc : Continuous (fun v =>
        ‖X.shifted v p.1 - (c + L p.2.val)‖) := by
      unfold shifted
      fun_prop
    exact (hc.tendsto u).eventually (gt_mem_nhds (he p hp))
  filter_upwards [hM, X.eventually_cubeWindow_subset u] with v hv hs
  exact ⟨L, c, M, h₁, h₂, hv, fun o ho => hx o (hs o ho), hz⟩

theorem measurableSet_goodCube (X : Cell) (ε : ℝ) :
    MeasurableSet {u | X.goodCube ε u} :=
  (X.isOpen_goodCube ε).measurableSet

theorem measurableSet_badCube (X : Cell) (ε : ℝ) :
    MeasurableSet {u | X.badCube ε u} :=
  (X.measurableSet_goodCube ε).compl

end Cell
end Periodic
end
