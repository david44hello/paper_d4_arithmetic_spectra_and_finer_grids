-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.Probes

@[expose] public section
noncomputable section
namespace Periodic

open Filter
open scoped Classical

namespace Cell

private theorem event_norm_lt {L₀ : ℝ} {x : E4} (hx : x ∈ eventBall L₀) :
    ‖x‖ < ‖cubeCenter‖ + L₀ / 2 + 2 := by
  rw [eventBall, Metric.mem_closedBall, dist_eq_norm] at hx
  linarith only [hx, norm_le_norm_add_norm_sub' x cubeCenter]

private theorem matched_diff_lt {x y u p q : E4} {ε : ℝ}
    (hx : ‖x + u - p‖ < ε) (hy : ‖y + u - q‖ < ε) :
    dist (x - y) (p - q) < ε + ε := by
  rw [dist_eq_norm, show x - y - (p - q) =
    (x + u - p) - (y + u - q) by abel]
  exact (norm_sub_le _ _).trans_lt (add_lt_add hx hy)

variable {X : ℕ → Cell} {u : ℕ → E4} {Y : Cloud}

theorem no_failure_limit
    (h : Cloud.ConvergesOnBalls (fun n => (X n).asCloud) (fun n => -u n) Y)
    {L₀ : ℝ} (hL : 0 < L₀) (he : ∀ n, ¬ (X n).F L₀ (u n)) :
    ¬ Y.LocalFailure L₀ cubeCenter := by
  rintro ⟨i, hi, j, hj, hij, hbad⟩
  let d := ‖Y.pos i - Y.pos j‖ ^ 2
  have hd : 0.0001 < Metric.infDist d positiveInts := by
    have hr : 0.0001 < |d - (round d : ℝ)| :=
      lt_of_not_ge fun hle => hbad ⟨round d, hle⟩
    by_contra! hle
    obtain ⟨r, hr', hk⟩ :=
      (Metric.infDist_lt_iff positiveInts_nonempty).mp (hle.trans_lt hr)
    obtain ⟨k, -, rfl⟩ := hr'
    rw [Real.dist_eq] at hk
    exact (round_le d k).not_gt hk
  have hopen : IsOpen {v : E4 | 0.0001 < Metric.infDist (‖v‖ ^ 2) positiveInts} :=
    isOpen_lt continuous_const
      ((Metric.continuous_infDist_pt positiveInts).comp (continuous_norm.pow 2))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (Y.pos i - Y.pos j) hd
  let ε := min 1 (δ / 2)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hε₂ : ε + ε ≤ δ := by
    linarith only [show ε ≤ δ / 2 from min_le_right _ _]
  obtain ⟨n, hm⟩ :=
    (h (‖cubeCenter‖ + L₀ / 2 + 2) (by positivity) ε hε).exists
  simp only [Cloud.Matches, asCloud, sub_neg_eq_add] at hm
  obtain ⟨M, hinj, -, hnear, -, hcover⟩ := hm
  have partner (k : Y.ι) (hk : k ∈ Y.window (L₀ / 2) cubeCenter) :
      ∃ p : (X n).Occ, (p,k) ∈ M ∧ (X n).shifted (u n) p ∈ eventBall L₀ := by
    rw [Y.mem_window, Metric.mem_ball] at hk
    have hk' : Y.pos k ∈ eventBall L₀ := by
      rw [eventBall, Metric.mem_closedBall]
      linarith only [hk]
    obtain ⟨p, hp⟩ := hcover k (event_norm_lt hk')
    have hpk : dist ((X n).shifted (u n) p) (Y.pos k) < ε := by
      rw [dist_eq_norm, shifted]
      exact hnear (p,k) hp
    refine ⟨p, hp, ?_⟩
    rw [eventBall, Metric.mem_closedBall]
    linarith only [dist_triangle ((X n).shifted (u n) p) (Y.pos k) cubeCenter,
      hk, hpk, hε₁]
  obtain ⟨p, hpi, hp⟩ := partner i hi
  obtain ⟨q, hqj, hq⟩ := partner j hj
  have hpq : p ≠ q := by
    intro e
    have heq : (p,i) = (q,j) := hinj hpi hqj e
    exact hij (congrArg Prod.snd heq)
  have hdist : dist ((X n).posAt p - (X n).posAt q) (Y.pos i - Y.pos j) < δ :=
    (matched_diff_lt (hnear (p,i) hpi) (hnear (q,j) hqj)).trans_le hε₂
  exact he n ⟨p, q, hpq, hp, hq, hball (Metric.mem_ball.mpr hdist)⟩

theorem no_close_limit
    (h : Cloud.ConvergesOnBalls (fun n => (X n).asCloud) (fun n => -u n) Y)
    {L₀ : ℝ} (hL : 0 < L₀)
    (hs : ∀ i j : Y.ι, i ≠ j → 0.73 < ‖Y.pos i - Y.pos j‖) :
    ∀ᶠ n in atTop, ¬ (X n).closePair L₀ (u n) := by
  filter_upwards [h (‖cubeCenter‖ + L₀ / 2 + 2) (by positivity)
    0.01 (by norm_num)] with n hm
  simp only [Cloud.Matches, asCloud, sub_neg_eq_add] at hm
  obtain ⟨M, -, hinj, hnear, hcover, -⟩ := hm
  rintro ⟨p, q, hpq, hp, hq, hclose⟩
  obtain ⟨i, hi⟩ := hcover p (event_norm_lt hp)
  obtain ⟨j, hj⟩ := hcover q (event_norm_lt hq)
  have hij : i ≠ j := by
    intro e
    have heq : (p,i) = (q,j) := hinj hi hj e
    exact hpq (congrArg Prod.fst heq)
  have hdist : dist ((X n).posAt p - (X n).posAt q) (Y.pos i - Y.pos j) <
      0.01 + 0.01 :=
    matched_diff_lt (hnear (p,i) hi) (hnear (q,j) hj)
  rw [dist_comm, dist_eq_norm] at hdist
  change ‖(X n).posAt p - (X n).posAt q‖ ≤ 0.70 at hclose
  linarith only [hs i j hij, hclose, hdist,
    norm_le_norm_add_norm_sub' (Y.pos i - Y.pos j)
      ((X n).posAt p - (X n).posAt q)]

end Cell
end Periodic
end
