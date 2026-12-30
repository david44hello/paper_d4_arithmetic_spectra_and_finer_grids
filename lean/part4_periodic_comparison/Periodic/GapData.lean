-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

public import Mathlib
public import Periodic.Comparison
public import Periodic.Uniform

@[expose] public section
noncomputable section
namespace Periodic

open Filter MeasureTheory
open scoped Classical ENNReal FourierTransform

namespace Cloud

variable (X : Cloud)

theorem mem_window (R : ℝ) (x : E4) (i : X.ι) :
    i ∈ X.window R x ↔ X.pos i ∈ Metric.ball x R :=
  (X.finite_ball R x).mem_toFinset

theorem measure_ball (R : ℝ) (x : E4) :
    X.μ (Metric.ball x R) = (X.count R x : ℝ≥0∞) := by
  rw [μ, Measure.sum_apply _ measurableSet_ball]
  calc
    _ = ∑ i ∈ X.window R x, Measure.dirac (X.pos i) (Metric.ball x R) := by
      refine tsum_eq_sum fun i hi => ?_
      rw [Measure.dirac_apply,
        Set.indicator_of_notMem (mt (X.mem_window R x i).mpr hi)]
    _ = ∑ _i ∈ X.window R x, (1 : ℝ≥0∞) :=
      Finset.sum_congr rfl fun i hi =>
        Measure.dirac_apply_of_mem ((X.mem_window R x i).mp hi)
    _ = _ := by simp [count, nsmul_eq_mul]

theorem gap_hasSum (hg : X.UnitGap) (f : SchwartzMap E4 ℂ) (hf : GapTest f) :
    HasSum (fun i => f (X.pos i)) ((rho : ℂ) * (∫ x, f x)) := by
  obtain ⟨hi, he⟩ := hg f hf
  rw [← he]
  unfold μ at hi ⊢
  simpa only [integral_dirac] using hasSum_integral_measure hi

def density (R : ℝ) (x : E4) : ℝ :=
  (X.count R x : ℝ) / (R ^ 4 * ballVol)

def UniformDensity : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ x : E4,
    |X.density R x - rho| < ε

def UniformGrowth : Prop :=
  ∀ n : ℕ, ∀ᶠ R : ℝ in atTop, ∀ x : E4, n ≤ X.count R x

theorem growth_of_density (h : X.UniformDensity) : X.UniformGrowth := by
  intro n
  filter_upwards [h (1 / 4) (by norm_num), eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (4 * (n : ℝ) / ballVol)] with R hR h₁ hn
  intro x
  have hd : 1 / 4 ≤ X.density R x := by
    have hx := (abs_lt.mp (hR x)).1
    unfold rho at hx
    linarith only [hx]
  have hp : 0 < R := zero_lt_one.trans_le h₁
  unfold density at hd
  have hv := (le_div_iff₀ (mul_pos (pow_pos hp 4) ballVol_pos)).mp hd
  have hpow := mul_le_mul_of_nonneg_right
    (le_self_pow₀ h₁ (by decide : (4 : ℕ) ≠ 0)) ballVol_pos.le
  have hnx : (n : ℝ) ≤ (X.count R x : ℝ) := by
    linarith only [hv, hpow, (div_le_iff₀ ballVol_pos).mp hn]
  exact_mod_cast hnx

theorem failures_le (R : ℝ) (x : E4) :
    (X.failures R x : ℝ) ≤ (X.count R x : ℝ) ^ 2 := by
  rw [← Nat.cast_pow, Nat.cast_le]
  unfold failures count
  rw [sq, ← Finset.card_product]
  exact Finset.card_filter_le _ _

theorem fraction_nonneg (R : ℝ) (x : E4) : 0 ≤ X.fraction R x := by
  unfold fraction
  positivity

theorem fraction_le_one (R : ℝ) (x : E4) : X.fraction R x ≤ 1 := by
  unfold fraction
  by_cases h : (X.count R x : ℝ) = 0
  · simp [h]
  exact (div_le_one (sq_pos_of_ne_zero h)).mpr (X.failures_le R x)

theorem count_sq_mul_fraction (R : ℝ) (x : E4) :
    (X.count R x : ℝ) ^ 2 * X.fraction R x = (X.failures R x : ℝ) := by
  by_cases h : (X.count R x : ℝ) ^ 2 = 0
  · rw [h, zero_mul]
    exact le_antisymm (Nat.cast_nonneg _) ((X.failures_le R x).trans_eq h)
  unfold fraction
  exact mul_div_cancel₀ _ h

/-- The two counting inequalities from Section 6, with natural bin populations.
The radius threshold is uniform over centers. -/
def BinBound (c₀ : ℝ) (k : ℕ) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∀ x : E4, ∃ m : Fin k → ℕ,
    c₀ * (X.count R x : ℝ) ≤
      100 * (X.count R x : ℝ) * X.fraction R x + (∑ i, (m i : ℝ)) ∧
    ∀ i, (m i : ℝ) * ((m i : ℝ) - 1) / 2 ≤ (X.failures R x : ℝ)

theorem d_ge {c₀ : ℝ} {k : ℕ} (hc₀ : 0 < c₀)
    (hN : X.UniformGrowth) (hb : X.BinBound c₀ k) (center : ℝ → E4) :
    failureFloor c₀ k ≤ X.d center := by
  have h : ∀ᶠ R : ℝ in atTop, ∀ x : E4,
      BinEstimate c₀ k (X.count R x) (X.fraction R x) ∧
        X.fraction R x ≤ 1 := by
    unfold BinBound at hb
    filter_upwards [hb] with R hR
    intro x
    obtain ⟨m, hcover, hcross⟩ := hR x
    refine ⟨⟨X.fraction_nonneg R x, fun i => (m i : ℝ), hcover, ?_⟩,
      X.fraction_le_one R x⟩
    intro i
    exact ⟨Nat.cast_nonneg _,
      (hcross i).trans_eq (X.count_sq_mul_fraction R x).symm⟩
  have ht : Tendsto (fun R => X.count R (center R)) atTop atTop :=
    tendsto_atTop.2 fun n => (hN n).mono fun R hR => hR (center R)
  exact (movingBall_liminf (l := (atTop : Filter ℝ)) (k := k)
    (count := X.count) (frac := X.fraction) hc₀ h).2 center ht

end Cloud

/-- Theorem 3(1) conditional on uniform count growth and the geometric
bin inequalities. The lower bound is independent of the cloud and centers. -/
theorem theorem3_1 {c₀ : ℝ} {k : ℕ} (hc₀ : 0 < c₀)
    (hgrowth : ∀ X : Cloud, X.TranslationBounded → X.UnitGap → X.UniformGrowth)
    (hbins : ∀ X : Cloud, X.TranslationBounded → X.UnitGap → ¬ X.Rigid →
      X.BinBound c₀ k) :
    ∃ c : ℝ, 0 < c ∧
      ∀ X : Cloud, X.TranslationBounded → X.UnitGap → ¬ X.Rigid →
        ∀ center : ℝ → E4, c ≤ X.d center := by
  refine ⟨failureFloor c₀ k, failureFloor_pos hc₀ k, ?_⟩
  intro X ht hg hn center
  exact X.d_ge hc₀ (hgrowth X ht hg) (hbins X ht hg hn) center

end Periodic
end
