-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.GapData

@[expose] public section
noncomputable section
namespace Periodic

open Filter MeasureTheory
open scoped Classical

theorem ballVol_eq_pi_sq_div_two : ballVol = Real.pi ^ 2 / 2 := by
  have hdim : Module.finrank ℝ E4 = 2 * 2 := by norm_num [E4]
  rw [ballVol, InnerProductSpace.volume_ball_of_dim_even (k := 2) hdim,
    ENNReal.ofReal_one, one_pow, one_mul, Nat.factorial_two, Nat.cast_ofNat,
    ENNReal.toReal_ofReal (by positivity)]

private theorem quarter_ball_count {ι : Type*} (s : Finset ι) (c : ι → E4)
    {R : ℝ} (hR : 0 < R)
    (hc : ∀ p ∈ s, ‖c p‖ < R - 1 / 4)
    (hs : ∀ p q, p ≠ q → 1 / 2 ≤ ‖c p - c q‖) :
    (s.card : ℝ) ≤ 256 * R ^ 4 := by
  let B (p : ι) := Metric.ball (c p) (1 / 4)
  have hd : (s : Set ι).PairwiseDisjoint B := by
    intro p _ q _ hpq
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    linarith only [hs p q hpq]
  have hsub : (⋃ p ∈ s, B p) ⊆ Metric.ball (0 : E4) R := by
    refine Set.iUnion₂_subset fun p hp => ?_
    apply Metric.ball_subset_ball'
    rw [dist_zero_right]
    linarith only [hc p hp]
  have hB (p : ι) : volume.real (B p) = (1 / 4 : ℝ) ^ 4 * ballVol :=
    volume_ball_real (c p) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have h := measureReal_mono (μ := volume) hsub measure_ball_ne_top
  rw [measureReal_biUnion_finset (μ := volume) hd (fun _ _ => measurableSet_ball)
      (fun _ _ => measure_ball_ne_top),
    Finset.sum_congr rfl (fun p _ => hB p), Finset.sum_const, nsmul_eq_mul,
    measureReal_def, volume_ball_real _ hR.le, ← mul_assoc,
    mul_le_mul_iff_left₀ ballVol_pos] at h
  linarith only [h]

namespace Cloud

/-- Section 6. The 110 disjoint translates at density one half cannot
have mutual separation at least one half throughout their union. -/
theorem pack110 (X : Cloud) (hinj : Function.Injective X.pos)
    (hd : X.UniformDensity) (o : E4) (a : Fin 110 → E4)
    (hdis : ∀ i j, i ≠ j →
      ∀ x ∈ Set.range (fun t => X.pos t - o),
      ∀ y ∈ Set.range (fun t => X.pos t - o), x + a i ≠ y + a j)
    (hsep : ∀ i j,
      ∀ x ∈ Set.range (fun t => X.pos t - o),
      ∀ y ∈ Set.range (fun t => X.pos t - o),
      x + a i ≠ y + a j → 1 / 2 ≤ ‖x + a i - (y + a j)‖) :
    False := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hd (1 / 100) (by norm_num))
  have hratio := (shifted_ratio (-(1 / 4))).eventually_const_lt
    (show (99 : ℝ) / 100 < 1 by norm_num)
  obtain ⟨R, hR, hRA, hv⟩ := ((eventually_gt_atTop (1 / 4 : ℝ)).and
    ((eventually_ge_atTop (A + 1 / 4)).and hratio)).exists
  have hR0 : 0 < R := lt_trans (by norm_num : (0 : ℝ) < 1 / 4) hR
  have hr : 0 < R - 1 / 4 := sub_pos.mpr hR
  change (99 : ℝ) / 100 < (R + -(1 / 4)) ^ 4 / R ^ 4 at hv
  rw [← sub_eq_add_neg, lt_div_iff₀ (pow_pos hR0 4)] at hv
  have hvol : 49 / 10 ≤ ballVol := by
    rw [ballVol_eq_pi_sq_div_two]
    nlinarith only [Real.pi_gt_d2, sq_nonneg (Real.pi - 3.14)]
  have hN (x : E4) :
      7 / 3 * R ^ 4 ≤ (X.count (R - 1 / 4) x : ℝ) := by
    have hx := (abs_lt.mp (hA (R - 1 / 4) (by linarith only [hRA]) x)).1
    unfold density rho at hx
    have hn : 49 / 100 * ((R - 1 / 4) ^ 4 * ballVol) <
        (X.count (R - 1 / 4) x : ℝ) :=
      (lt_div_iff₀ (mul_pos (pow_pos hr 4) ballVol_pos)).mp
        (by linarith only [hx])
    have hm := mul_le_mul_of_nonneg_left hvol (pow_pos hr 4).le
    linarith only [hn, hm, hv, pow_pos hR0 4]
  let S : Finset (Σ _ : Fin 110, X.ι) :=
    Finset.univ.sigma fun i => X.window (R - 1 / 4) (o - a i)
  let c (p : Σ _ : Fin 110, X.ι) := X.pos p.2 - o + a p.1
  have hlo : 110 * (7 / 3 * R ^ 4) ≤ (S.card : ℝ) := by
    simp only [S, Finset.card_sigma, Nat.cast_sum]
    calc
      _ = ∑ _i : Fin 110, 7 / 3 * R ^ 4 := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hN (o - a i)
  have hhi : (S.card : ℝ) ≤ 256 * R ^ 4 := by
    refine quarter_ball_count S c hR0 ?_ ?_
    · intro p hp
      have ht := (X.mem_window (R - 1 / 4) (o - a p.1) p.2).mp
        (Finset.mem_sigma.mp hp).2
      rw [Metric.mem_ball, dist_eq_norm, ← sub_add] at ht
      exact ht
    · rintro ⟨i, t⟩ ⟨j, u⟩ hne
      refine hsep i j (X.pos t - o) ⟨t, rfl⟩ (X.pos u - o) ⟨u, rfl⟩ ?_
      intro he
      have hij : i = j := by
        by_contra hij
        exact hdis i j hij _ ⟨t, rfl⟩ _ ⟨u, rfl⟩ he
      subst j
      have htu : t = u := hinj (sub_left_inj.mp (add_right_cancel he))
      exact hne (by rw [htu])
  linarith only [hlo, hhi, pow_pos hR0 4]

end Cloud
end Periodic
end
