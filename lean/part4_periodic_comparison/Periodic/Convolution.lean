-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.GapData

@[expose] public section
noncomputable section
namespace Periodic

open Filter MeasureTheory
open scoped Classical ENNReal

namespace Cloud

theorem count_convolution (X : Cloud) (g : E4 → ℝ)
    (hmeas : Measurable g) (hnn : ∀ z, 0 ≤ g z)
    (hconv : ∀ y, HasSum (fun i => g (y - X.pos i)) rho)
    (R : ℝ) (hR : 0 ≤ R) (x : E4) :
    HasFiniteIntegral (fun z => g z * (X.count R (x - z) : ℝ)) volume ∧
    Integrable (fun z => g z * (X.count R (x - z) : ℝ)) volume ∧
    (∫ z, g z * (X.count R (x - z) : ℝ)) = rho * (R ^ 4 * ballVol) := by
  letI : Countable X.ι := X.countable
  let f (z : E4) := g z * (X.count R (x - z) : ℝ)
  let F (i : X.ι) := (Metric.ball x R).indicator
    (fun y => ENNReal.ofReal (g (y - X.pos i)))
  have hF (i : X.ι) : Measurable (F i) :=
    (hmeas.comp (measurable_sub_const (X.pos i))).ennreal_ofReal.indicator
      measurableSet_ball
  have hT (i : X.ι) : Measurable (fun z => F i (X.pos i + z)) :=
    (hF i).comp (measurable_const_add _)
  have hcount (z : E4) :
      (∑' i, F i (X.pos i + z)) = ENNReal.ofReal (f z) := by
    have hm (i : X.ι) :
        i ∈ X.window R (x - z) ↔ X.pos i + z ∈ Metric.ball x R := by
      simp only [mem_window, Metric.mem_ball, dist_sub_eq_dist_add_right]
    calc
      _ = ∑ i ∈ X.window R (x - z), F i (X.pos i + z) := by
        refine tsum_eq_sum fun i hi => ?_
        exact Set.indicator_of_notMem (mt (hm i).mpr hi) _
      _ = ∑ _i ∈ X.window R (x - z), ENNReal.ofReal (g z) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [F, Set.indicator_of_mem ((hm i).mp hi), add_sub_cancel_left]
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, f, count,
          ENNReal.ofReal_mul (hnn z), ENNReal.ofReal_natCast, mul_comm]
  have hsum (y : E4) :
      (∑' i, F i y) =
        (Metric.ball x R).indicator (fun _ => ENNReal.ofReal rho) y := by
    by_cases hy : y ∈ Metric.ball x R
    · simp only [F, Set.indicator_of_mem hy]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun i => hnn (y - X.pos i)) (hconv y).summable, (hconv y).tsum_eq]
    · simp only [F, Set.indicator_of_notMem hy, tsum_zero]
  have hlin : (∫⁻ z, ENNReal.ofReal (f z)) =
      ENNReal.ofReal rho * volume (Metric.ball x R) := by
    calc
      _ = ∫⁻ z, ∑' i, F i (X.pos i + z) :=
        lintegral_congr fun z => (hcount z).symm
      _ = ∑' i, ∫⁻ z, F i (X.pos i + z) :=
        lintegral_tsum fun i => (hT i).aemeasurable
      _ = ∑' i, ∫⁻ y, F i y :=
        tsum_congr fun i => lintegral_add_left_eq_self (F i) (X.pos i)
      _ = ∫⁻ y, ∑' i, F i y :=
        (lintegral_tsum fun i => (hF i).aemeasurable).symm
      _ = _ := by
        rw [lintegral_congr hsum, lintegral_indicator_const measurableSet_ball]
  have hf0 (z : E4) : 0 ≤ f z := mul_nonneg (hnn z) (Nat.cast_nonneg _)
  have hf : Measurable f := by
    have hm : Measurable (fun z => ∑' i, F i (X.pos i + z)) :=
      Measurable.tsum hT
    have he (z : E4) : (∑' i, F i (X.pos i + z)).toReal = f z := by
      rw [hcount, ENNReal.toReal_ofReal (hf0 z)]
    simpa only [he] using hm.ennreal_toReal
  have hnonneg : 0 ≤ᵐ[volume] f := Eventually.of_forall hf0
  have hfin : HasFiniteIntegral f volume := by
    rw [hasFiniteIntegral_iff_ofReal hnonneg, hlin]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  refine ⟨hfin, ⟨hf.aestronglyMeasurable, hfin⟩, ?_⟩
  change (∫ z, f z) = _
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hf.aestronglyMeasurable,
    hlin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show 0 ≤ rho by norm_num [rho]),
    volume_ball_real x hR]

end Cloud
end Periodic
end
