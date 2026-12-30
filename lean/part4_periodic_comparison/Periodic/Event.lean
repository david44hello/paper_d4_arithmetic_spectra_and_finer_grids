-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.CubeData

@[expose] public section
noncomputable section
namespace Periodic

open MeasureTheory
open scoped Classical

namespace Cell

private theorem measurableSet_shifted_eventBall (X : Cell) (L₀ : ℝ) (o : X.Occ) :
    MeasurableSet {s | X.shifted s o ∈ eventBall L₀} :=
  (measurable_const_add (X.posAt o))
    (show MeasurableSet (eventBall L₀) from measurableSet_closedBall)

theorem measurableSet_localPair (X : Cell) (L₀ : ℝ) (P : ℝ → Prop) :
    MeasurableSet {s | X.localPair L₀ s P} := by
  simp only [localPair, Set.ofPred_exists, Set.ofPred_and]
  refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => ?_
  exact (MeasurableSet.const (p ≠ q)).inter
    ((X.measurableSet_shifted_eventBall L₀ p).inter
      ((X.measurableSet_shifted_eventBall L₀ q).inter (MeasurableSet.const _)))

theorem measurableSet_F (X : Cell) (L₀ : ℝ) :
    MeasurableSet {s | X.F L₀ s} := by
  unfold F
  exact X.measurableSet_localPair L₀ _

theorem measurableSet_closePair (X : Cell) (L₀ : ℝ) :
    MeasurableSet {s | X.closePair L₀ s} := by
  unfold closePair
  exact X.measurableSet_localPair L₀ _

theorem measurableSet_offGrid (X : Cell) (L₀ : ℝ) (L : Rotation) (c : E4) :
    MeasurableSet {s | X.offGrid L₀ L c s} := by
  simp only [offGrid, Set.ofPred_exists, Set.ofPred_and]
  refine MeasurableSet.iUnion fun o => ?_
  exact (X.measurableSet_shifted_eventBall L₀ o).inter (MeasurableSet.const _)

private theorem integrable_cell_one (X : Cell) :
    Integrable (fun _ : E4 => (1 : ℝ))
      (volume.restrict (ZSpan.fundamentalDomain X.b)) :=
  integrableOn_const (μ := volume) (C := (1 : ℝ))
    (ZSpan.fundamentalDomain_isBounded X.b).measure_lt_top.ne

theorem integrable_shiftIndicator (X : Cell) {A : E4 → Prop}
    (hA : MeasurableSet {s | A s}) :
    Integrable (fun s => if A s then (1 : ℝ) else 0)
      (volume.restrict (ZSpan.fundamentalDomain X.b)) := by
  have he : (fun s => if A s then (1 : ℝ) else 0) =
      Set.indicator {s | A s} (fun _ => (1 : ℝ)) := by
    funext s
    by_cases hs : A s <;> simp [Set.indicator, hs]
  rw [he]
  exact X.integrable_cell_one.indicator hA

theorem prF_union (X : Cell) (L₀ : ℝ) (L : Rotation) (c : E4) :
    X.prF L₀ ≤ X.prClosePair L₀ + X.prOffGrid L₀ L c := by
  have hf := X.integrable_shiftIndicator (X.measurableSet_F L₀)
  have hc := X.integrable_shiftIndicator (X.measurableSet_closePair L₀)
  have ho := X.integrable_shiftIndicator (X.measurableSet_offGrid L₀ L c)
  unfold prF prClosePair prOffGrid shiftProb shiftMean
  rw [← add_div, ← integral_add hc ho]
  refine div_le_div_of_nonneg_right (integral_mono hf (hc.add ho) ?_)
    (cellVol_pos X.b).le
  intro s
  change (if X.F L₀ s then (1 : ℝ) else 0) ≤
    (if X.closePair L₀ s then 1 else 0) + (if X.offGrid L₀ L c s then 1 else 0)
  have h := X.F_imp_closePair_or_offGrid L₀ L c s
  split_ifs <;> norm_num <;> tauto

theorem prF_le_one (X : Cell) (L₀ : ℝ) : X.prF L₀ ≤ 1 := by
  have hf := X.integrable_shiftIndicator (X.measurableSet_F L₀)
  have h := integral_mono hf X.integrable_cell_one
    (fun s => by by_cases hs : X.F L₀ s <;> simp [hs])
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  unfold prF shiftProb shiftMean
  exact (div_le_one (cellVol_pos X.b)).mpr h

end Cell
end Periodic
end
