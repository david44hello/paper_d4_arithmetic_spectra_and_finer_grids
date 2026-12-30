-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.Probes

@[expose] public section
noncomputable section
namespace Periodic

open MeasureTheory

namespace Cell

theorem probe_weight_integrable :
    Integrable (fun y : E4 => (1 + ‖y‖)⁻¹ ^ 8) := by
  have hd : (Module.finrank ℝ E4 : ℝ) < ((8 : ℕ) : ℝ) := by
    norm_num [E4]
  refine (integrable_one_add_norm (μ := volume) hd).congr ?_
  filter_upwards with y
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

variable (X : Cell) (g : SchwartzMap E4 ℂ)

theorem discrepancy_measurable :
    Measurable (fun p : E4 × E4 => X.discrepancyAt g p.1 p.2) := by
  have hs (i : X.Occ) :
      Measurable (fun p : E4 × E4 => g (p.2 - X.shifted p.1 i)) :=
    g.continuous.measurable.comp
      (measurable_snd.sub ((measurable_const_add (X.posAt i)).comp measurable_fst))
  have ht : Measurable (fun p : E4 × E4 =>
      ∑' i, g (p.2 - X.shifted p.1 i)) := Measurable.tsum hs
  unfold discrepancyAt
  exact (ht.sub_const ((1/2 : ℂ) * (∫ z, g z))).norm.pow_const (2 : ℕ)

theorem probe_average {B : ℝ}
    (hi : ∀ y, IntegrableOn (fun u => X.discrepancyAt g u y)
      (ZSpan.fundamentalDomain X.b))
    (hb : ∀ y, X.shiftMean (fun u => X.discrepancyAt g u y) ≤ B) :
    IntegrableOn (X.probe g) (ZSpan.fundamentalDomain X.b) ∧
      X.shiftMean (X.probe g) ≤ (∫ y : E4, (1 + ‖y‖)⁻¹ ^ 8) * B := by
  let μ : Measure E4 := volume.restrict (ZSpan.fundamentalDomain X.b)
  let w (y : E4) := (1 + ‖y‖)⁻¹ ^ 8
  let f (p : E4 × E4) := w p.1 * X.discrepancyAt g p.2 p.1
  change ∀ y, Integrable (fun u => X.discrepancyAt g u y) μ at hi
  unfold shiftMean at hb ⊢
  have hw : Measurable w := by
    unfold w
    fun_prop
  have hm : StronglyMeasurable f :=
    ((hw.comp measurable_fst).mul
      ((X.discrepancy_measurable g).comp measurable_swap)).stronglyMeasurable
  have h0 (p : E4 × E4) : 0 ≤ f p := by
    unfold f w discrepancyAt
    positivity
  have hmajor : Integrable (fun y => w y * (B * cellVol X.b)) :=
    probe_weight_integrable.mul_const _
  have hbound (y : E4) :
      (∫ u, f (y,u) ∂μ) ≤ w y * (B * cellVol X.b) := by
    change (∫ u, w y * X.discrepancyAt g u y ∂μ) ≤ _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (cellVol_pos X.b)).mp (hb y))
      (by unfold w; positivity)
  have hf : Integrable f ((volume : Measure E4).prod μ) := by
    refine (integrable_prod_iff (μ := volume) (ν := μ)
      hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y => (hi y).const_mul (w y), ?_⟩
    simp_rw [Real.norm_of_nonneg (h0 _)]
    exact hmajor.mono_nonneg
      (hm.integral_prod_right' (ν := μ)).aestronglyMeasurable
      (ae_of_all _ fun y => integral_nonneg fun u => h0 (y,u))
      (ae_of_all _ hbound)
  refine ⟨hf.swap.integral_prod_left, (div_le_iff₀ (cellVol_pos X.b)).mpr ?_⟩
  calc
    (∫ u, X.probe g u ∂μ) = ∫ y, ∫ u, f (y,u) ∂μ :=
      integral_integral_swap (f := fun u y => f (y,u)) hf.swap
    _ ≤ ∫ y, w y * (B * cellVol X.b) :=
      integral_mono hf.integral_prod_left hmajor hbound
    _ = (∫ y, w y) * B * cellVol X.b := by
      rw [integral_mul_const, mul_assoc]

end Cell
end Periodic
end
