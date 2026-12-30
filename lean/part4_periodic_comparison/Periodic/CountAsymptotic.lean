-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.GapData

@[expose] public section
noncomputable section
namespace Periodic
namespace Cloud

open Filter MeasureTheory

theorem common_density_of_sandwich
    (hs : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ T : ℝ, 0 < T ∧
      ∀ X : Cloud, X.TranslationBounded → X.UnitGap →
      ∀ R : ℝ, T < R → ∀ x : E4,
        (1 - δ) * (X.count R x : ℝ) ≤ rho * ((R + T) ^ 4 * ballVol) ∧
        rho * ((R - T) ^ 4 * ballVol) ≤ (X.count R x : ℝ) +
          δ * (rho * (R ^ 4 * ballVol) / (1 - δ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
      ∀ X : Cloud, X.TranslationBounded → X.UnitGap →
      ∀ x : E4, |X.density R x - rho| < ε := by
  intro ε hε
  obtain ⟨δ, hd, hδ⟩ := exists_between
    (lt_min hε (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨hδε, hhalf⟩ := lt_min_iff.mp hδ
  have hd1 : δ < 1 := by linarith only [hhalf]
  have hpos := sub_pos.mpr hd1
  have herr : δ * rho < ε * (1 - δ) := by
    unfold rho
    linarith only [hδε, mul_lt_mul_of_pos_left hhalf hε]
  have hu : rho * 1 < (1 - δ) * (rho + ε) := by
    linarith only [herr]
  have hl : rho - ε + δ * (rho / (1 - δ)) < rho * 1 := by
    rw [← mul_div_assoc]
    linarith only [(div_lt_iff₀ hpos).mpr herr]
  obtain ⟨T, hT, h⟩ := hs δ hd hd1
  filter_upwards [eventually_gt_atTop T,
    ((shifted_ratio T).const_mul rho).eventually_lt_const hu,
    ((shifted_ratio (-T)).const_mul rho).eventually_const_lt hl]
    with R hR hU hL
  intro X ht hg x
  obtain ⟨u, l⟩ := h X ht hg R hR x
  have hv := mul_pos (pow_pos (hT.trans hR) 4) ballVol_pos
  have huR := div_le_div_of_nonneg_right u hv.le
  have hlR := div_le_div_of_nonneg_right l hv.le
  rw [mul_div_assoc, mul_div_assoc rho,
    mul_div_mul_right _ _ ballVol_pos.ne'] at huR
  rw [sub_eq_add_neg R T, mul_div_assoc rho,
    mul_div_mul_right _ _ ballVol_pos.ne', add_div, mul_div_assoc δ,
    div_right_comm, mul_div_cancel_right₀ _ hv.ne'] at hlR
  have h₁ := (mul_lt_mul_iff_right₀ hpos).mp (huR.trans_lt hU)
  have h₂ := lt_of_lt_of_le hL hlR
  rw [density, abs_lt]
  constructor <;> linarith only [h₁, h₂]

theorem g_tail (g : E4 → ℝ) (hg : Integrable g)
    (hp : (∫ z, g z) = 1) (δ : ℝ) (hd : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ 1 - δ ≤ ∫ z in Metric.ball (0 : E4) T, g z := by
  have hlim : Tendsto (fun T : ℝ => ∫ z in Metric.ball (0 : E4) T, g z)
      atTop (nhds (∫ z, g z)) :=
    (aecover_ball tendsto_id).integral_tendsto_of_countably_generated hg
  rw [hp] at hlim
  exact ((eventually_gt_atTop (0 : ℝ)).and
    (hlim.eventually_const_le (sub_lt_self 1 hd))).exists

end Cloud
end Periodic
end
