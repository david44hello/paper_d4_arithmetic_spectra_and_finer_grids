-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

public import Mathlib
public import Periodic.Matching
public import Periodic.OneBall

@[expose] public section
noncomputable section
namespace Periodic

open Filter
open scoped Classical

namespace Cloud

private theorem match_sq_bound {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ {x y c p q : E4}, ‖x - c‖ < R → ‖y - c‖ < R →
        ‖x - c - p‖ < ε → ‖y - c - q‖ < ε →
        |‖x - y‖ ^ 2 - ‖p - q‖ ^ 2| < δ := by
  let ε := min 1 (δ / (8 * R + 4))
  have h₁ : ε ≤ 1 := min_le_left _ _
  have h₂ : ε * (8 * R + 4) ≤ δ :=
    (le_div_iff₀ (by positivity : 0 < 8 * R + 4)).mp (min_le_right _ _)
  refine ⟨ε, by dsimp [ε]; positivity, h₁, ?_⟩
  intro x y c p q hx hy hp hq
  have hd : |‖x - y‖ - ‖p - q‖| < 2 * ε := by
    refine (abs_norm_sub_norm_le (x - y) (p - q)).trans_lt ?_
    rw [show x - y - (p - q) = (x - c - p) - (y - c - q) by abel, two_mul]
    exact (norm_sub_le _ _).trans_lt (add_lt_add hp hq)
  have hxy := (norm_sub_le (x - c) (y - c)).trans_lt (add_lt_add hx hy)
  rw [sub_sub_sub_cancel_right] at hxy
  have hs : ‖x - y‖ + ‖p - q‖ ≤ 4 * R + 2 := by
    linarith only [hxy, (abs_lt.mp hd).1, h₁]
  rw [show ‖x - y‖ ^ 2 - ‖p - q‖ ^ 2 =
      (‖x - y‖ - ‖p - q‖) * (‖x - y‖ + ‖p - q‖) by ring,
    abs_mul, abs_of_nonneg (show 0 ≤ ‖x - y‖ + ‖p - q‖ by positivity)]
  calc
    _ ≤ |‖x - y‖ - ‖p - q‖| * (4 * R + 2) :=
      mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    _ < 2 * ε * (4 * R + 2) := mul_lt_mul_of_pos_right hd (by positivity)
    _ = ε * (8 * R + 4) := by ring
    _ ≤ δ := h₂

variable {X : ℕ → Cloud} {c : ℕ → E4} {Y : Cloud}

/-- The absolute test on growing balls passes to every pair in the limit. -/
theorem match_limit (h : ConvergesOnBalls X c Y)
    (hf : ∀ n : ℕ, ¬ (X n).LocalFailure (2 * ((n : ℝ) + 1)) (c n)) :
    ∀ p q : Y.ι, Absolute 0.0001 (Y.pos p) (Y.pos q) := by
  intro p q
  let d := ‖Y.pos p - Y.pos q‖ ^ 2
  refine ⟨round d, ?_⟩
  change |d - (round d : ℝ)| ≤ 0.0001
  by_contra! hbad
  obtain ⟨R, hmax⟩ := exists_gt (max ‖Y.pos p‖ ‖Y.pos q‖)
  obtain ⟨hp, hq⟩ := max_lt_iff.mp hmax
  have hR : 0 < R := (norm_nonneg _).trans_lt hp
  obtain ⟨ε, hε, hε₁, hs⟩ :=
    match_sq_bound (show 0 < R + 1 by positivity) (sub_pos.mpr hbad)
  have hlarge : ∀ᶠ n : ℕ in atTop, R ≤ (n : ℝ) :=
    tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ)) R
  obtain ⟨n, hm, hn⟩ := ((h R hR ε hε).and hlarge).exists
  obtain ⟨M, -, -, he, -, hc⟩ := hm
  have partner (k : Y.ι) (hk : ‖Y.pos k‖ < R) :
      ∃ i ∈ (X n).window (2 * ((n : ℝ) + 1) / 2) (c n),
        ‖(X n).pos i - c n‖ < R + 1 ∧
        ‖(X n).pos i - c n - Y.pos k‖ < ε := by
    obtain ⟨i, hi⟩ := hc k hk
    have hi' : ‖(X n).pos i - c n - Y.pos k‖ < ε := he (i,k) hi
    have hb : ‖(X n).pos i - c n‖ < R + 1 := by
      linarith only [norm_le_norm_add_norm_sub' ((X n).pos i - c n) (Y.pos k),
        hk, hi', hε₁]
    refine ⟨i, ?_, hb, hi'⟩
    rw [mem_window, Metric.mem_ball, dist_eq_norm]
    linarith only [hb, hn]
  obtain ⟨i, hi, hbi, hei⟩ := partner p hp
  obtain ⟨j, hj, hbj, hej⟩ := partner q hq
  have hpass : Absolute 0.0001 ((X n).pos i) ((X n).pos j) := by
    by_cases hij : i = j
    · subst j
      exact ⟨0, by norm_num⟩
    · by_contra hfail
      exact hf n ⟨i, hi, j, hj, hij, hfail⟩
  obtain ⟨k, hk⟩ := hpass
  have hd := hs hbi hbj hei hej
  apply (round_le d k).not_gt
  rw [abs_lt]
  constructor <;> linarith only [abs_lt.mp hd, abs_le.mp hk]

/-- Integral squared distances in the limit give the tighter absolute
test throughout every fixed window eventually. -/
theorem match_approx (h : ConvergesOnBalls X c Y)
    (hY : ∀ p q : Y.ι, Whole (‖Y.pos p - Y.pos q‖ ^ 2))
    (R : ℝ) (hR : 0 < R) :
    ∀ᶠ n in atTop, ∀ i ∈ (X n).window R (c n),
      ∀ j ∈ (X n).window R (c n),
        Absolute (1 / 10 ^ 10) ((X n).pos i) ((X n).pos j) := by
  obtain ⟨ε, hε, -, hs⟩ :=
    match_sq_bound hR (show (0 : ℝ) < 1 / 10 ^ 10 by positivity)
  filter_upwards [h R hR ε hε] with n hm
  obtain ⟨M, -, -, he, hc, -⟩ := hm
  intro i hi j hj
  rw [mem_window, Metric.mem_ball, dist_eq_norm] at hi hj
  obtain ⟨p, hp⟩ := hc i hi
  obtain ⟨q, hq⟩ := hc j hj
  obtain ⟨k, hk⟩ := hY p q
  refine ⟨k, ?_⟩
  rw [← hk]
  exact (hs hi hj (he (i,p) hp) (he (j,q) hq)).le

end Cloud
end Periodic
end
