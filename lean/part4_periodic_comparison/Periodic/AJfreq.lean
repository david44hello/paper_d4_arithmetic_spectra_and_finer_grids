-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.CubeData

@[expose] public section
noncomputable section
namespace Periodic

namespace Cell

theorem exists_nonpos_radius (G : E4 → ℝ) (hG : Continuous G)
    (hneg : ∀ v, 1 ≤ ‖v‖ → G v < 0) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ v, r ≤ ‖v‖ → G v ≤ 0 := by
  let s : Set E4 := {v | 0 ≤ G v}
  have hlt (v : E4) (hv : v ∈ s) : ‖v‖ < 1 :=
    lt_of_not_ge fun h => (hneg v h).not_ge hv
  have hc : IsCompact s :=
    (isCompact_closedBall (0 : E4) 1).of_isClosed_subset
      (isClosed_le continuous_const hG)
      (fun v hv => mem_closedBall_zero_iff.mpr (hlt v hv).le)
  by_cases hs : s.Nonempty
  · obtain ⟨u, hu, hmax⟩ := hc.exists_isMaxOn hs continuous_norm.continuousOn
    obtain ⟨r, hr, hr1⟩ := exists_between (hlt u hu)
    refine ⟨r, (norm_nonneg u).trans_lt hr, hr1, fun v hv => ?_⟩
    exact le_of_not_gt fun hp =>
      (hr.trans_le hv).not_ge (hmax (show v ∈ s from hp.le))
  · exact ⟨1 / 2, by norm_num, by norm_num, fun v _ =>
      le_of_not_gt fun hp => hs ⟨v, hp.le⟩⟩

theorem low_modes_upper (X : Cell) {r M : ℝ} (G : E4 → ℝ)
    (h : ∀ v, r ≤ ‖v‖ → G v ≤ 0) (hm : ∀ v, G v ≤ M)
    (hs : Summable (fun v : {v : E4 // X.dualPeriod v ∧ v ≠ 0} =>
      G v.val * ‖X.amplitude v.val‖ ^ 2))
    (hf : Set.Finite {v : E4 | X.dualPeriod v ∧ 0 < ‖v‖ ∧ ‖v‖ ≤ r}) :
    (∑' v : {v : E4 // X.dualPeriod v ∧ v ≠ 0},
      G v.val * ‖X.amplitude v.val‖ ^ 2) ≤ M * X.Bstar r := by
  let A : Set E4 := {v | X.dualPeriod v ∧ v ≠ 0}
  let B : Set E4 := {v | X.dualPeriod v ∧ 0 < ‖v‖ ∧ ‖v‖ ≤ r}
  let f (v : E4) := G v * ‖X.amplitude v‖ ^ 2
  let g (v : E4) := M * ‖X.amplitude v‖ ^ 2
  letI : Fintype ↥B := hf.fintype
  have hA : HasSum (A.indicator f) (∑' v : A, f v.val) := by
    rw [← hasSum_subtype_iff_indicator]
    exact hs.hasSum
  have hB : HasSum (B.indicator g) (∑' v : B, g v.val) := by
    rw [← hasSum_subtype_iff_indicator]
    exact Summable.of_finite.hasSum
  rw [Bstar, ← tsum_mul_left]
  refine hasSum_le (fun v => ?_) hA hB
  by_cases hv : v ∈ B
  · have ha : v ∈ A := ⟨hv.1, norm_pos_iff.mp hv.2.1⟩
    rw [Set.indicator_of_mem ha, Set.indicator_of_mem hv]
    exact mul_le_mul_of_nonneg_right (hm v) (sq_nonneg _)
  rw [Set.indicator_of_notMem hv]
  by_cases ha : v ∈ A
  · have hr : r < ‖v‖ :=
      lt_of_not_ge fun hle => hv ⟨ha.1, norm_pos_iff.mpr ha.2, hle⟩
    rw [Set.indicator_of_mem ha]
    exact mul_nonpos_of_nonpos_of_nonneg (h v hr.le) (sq_nonneg _)
  · simp only [Set.indicator_of_notMem ha, le_refl]

end Cell
end Periodic
end
