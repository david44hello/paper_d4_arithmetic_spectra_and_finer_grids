-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.Matching

@[expose] public section
noncomputable section
namespace Periodic

open Filter

namespace Cloud

def CommonDensity : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
    ∀ X : Cloud, X.TranslationBounded → X.UnitGap →
      ∀ x : E4, |X.density R x - rho| < ε

theorem CommonDensity.uniformDensity (h : CommonDensity) (X : Cloud)
    (ht : X.TranslationBounded) (hg : X.UnitGap) : X.UniformDensity := by
  intro ε hε
  exact (h ε hε).mono fun _ hR => hR X ht hg

private theorem count_bounds_of_density {X : Cloud} {R : ℝ} {x : E4}
    (hR : 0 < R) (h : |X.density R x - rho| < 1 / 16) :
    7 / 16 * (R ^ 4 * ballVol) < (X.count R x : ℝ) ∧
      (X.count R x : ℝ) < 9 / 16 * (R ^ 4 * ballVol) := by
  have hv := mul_pos (pow_pos hR 4) ballVol_pos
  unfold density rho at h
  rw [abs_lt] at h
  refine ⟨(lt_div_iff₀ hv).mp ?_, (div_lt_iff₀ hv).mp ?_⟩
  · linarith only [h.1]
  · linarith only [h.2]

theorem CommonDensity.exists_count_bound (h : CommonDensity) (L₀ : ℝ) :
    ∃ M : ℕ, ∀ X : Cloud, X.TranslationBounded → X.UnitGap →
      ∀ y : E4, X.count (L₀ / 2) y ≤ M := by
  obtain ⟨R, hd, hR, hL⟩ := ((h (1 / 16) (by norm_num)).and
    ((eventually_gt_atTop (0 : ℝ)).and
      (eventually_ge_atTop (L₀ / 2)))).exists
  obtain ⟨M, hM⟩ := exists_nat_gt (9 / 16 * (R ^ 4 * ballVol))
  refine ⟨M, ?_⟩
  intro X ht hg y
  have hsub : X.window (L₀ / 2) y ⊆ X.window R y := by
    intro i hi
    rw [X.mem_window, Metric.mem_ball] at hi ⊢
    exact hi.trans_le hL
  have hu := (count_bounds_of_density hR (hd X ht hg y)).2
  have hb : X.count R y ≤ M := by
    exact_mod_cast (hu.trans hM).le
  exact (Finset.card_le_card hsub).trans hb

theorem CommonDensity.exists_comparable_counts (h : CommonDensity) :
    ∃ r : ℝ, 0 < r ∧ ∀ X : Cloud, X.TranslationBounded → X.UnitGap →
      (∀ y z : E4, X.count r y ≤ 2 * X.count r z) ∧
      (∀ y : E4, 0 < X.count r y) := by
  obtain ⟨r, hd, hr⟩ := ((h (1 / 16) (by norm_num)).and
    (eventually_gt_atTop (0 : ℝ))).exists
  refine ⟨r, hr, ?_⟩
  intro X ht hg
  have hb (y : E4) := count_bounds_of_density hr (hd X ht hg y)
  have hv := mul_pos (pow_pos hr 4) ballVol_pos
  constructor
  · intro y z
    have hle : (X.count r y : ℝ) ≤ 2 * (X.count r z : ℝ) := by
      linarith only [(hb y).2, (hb z).1, hv]
    exact_mod_cast hle
  · intro y
    have hp : 0 < (X.count r y : ℝ) := by
      linarith only [(hb y).1, hv]
    exact_mod_cast hp

theorem inner_count_two_thirds (X : Cloud) (hd : X.UniformDensity) :
    ∀ᶠ R : ℝ in atTop, ∀ x : E4,
      (X.count R x : ℝ) / 7 ≤ (X.count (2 * R / 3) x : ℝ) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hd (1 / 16) (by norm_num))
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop (3 * A / 2),
    eventually_gt_atTop (0 : ℝ)] with R hR hRA hr
  intro x
  have hs : 0 < 2 * R / 3 := by positivity
  have hu := (count_bounds_of_density hr (hA R hR x)).2
  have hl := (count_bounds_of_density hs
    (hA (2 * R / 3) (by linarith only [hRA]) x)).1
  rw [show (2 * R / 3) ^ 4 = 16 / 81 * R ^ 4 by ring] at hl
  linarith only [hu, hl, mul_pos (pow_pos hr 4) ballVol_pos]

end Cloud
end Periodic
end
