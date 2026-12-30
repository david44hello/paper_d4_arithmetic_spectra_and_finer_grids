-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Section 4a: Two-Pass Convexity Proof of `t < 75`

Proves the complete analytic two-pass convexity argument of §4:
- Pass 1: `t < 100` (using `X < 0.104`, `b < 0.037`)
- Pass 2: `t < 75` (using `X < (100/750)² < 0.018`, `b < 0.0447`).

All convexity bounds on `b + 1/(T √(3b))`, `c + 1/(4T²bc)`, and `3b/4 + 1/(3T²b²)`
are proved via exact algebraic `ring` identities with zero calculus dependencies.
-/

@[expose] public section
noncomputable section

namespace AllOrdersGap.Sec4Convexity

open Real

/-! ## 1. Three Elementary Algebraic Convexity Lemmas (zero calculus) -/

/-- Exact convexity of `s ↦ 1/s` with respect to `b = s²`: on `[b₁, b₀]`,
`1/√b ≤ ((b₀ - b)/√b₁ + (b - b₁)/√b₀) / (b₀ - b₁)`. -/
lemma inv_sqrt_le_lin {b b₁ b₀ : ℝ} (hb₁ : 0 < b₁) (hb : b₁ ≤ b) (hb₀ : b ≤ b₀)
    (hlt : b₁ < b₀) :
    1 / Real.sqrt b ≤
      ((b₀ - b) / Real.sqrt b₁ + (b - b₁) / Real.sqrt b₀) / (b₀ - b₁) := by
  set s := Real.sqrt b
  set s₁ := Real.sqrt b₁
  set s₀ := Real.sqrt b₀
  have hs₁ : 0 < s₁ := Real.sqrt_pos.mpr hb₁
  have hs : 0 < s := Real.sqrt_pos.mpr (lt_of_lt_of_le hb₁ hb)
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr (lt_of_lt_of_le hb₁ (le_trans hb hb₀))
  have hs₁_le : s₁ ≤ s := Real.sqrt_le_sqrt hb
  have hs_le₀ : s ≤ s₀ := Real.sqrt_le_sqrt hb₀
  have hs₁_lt₀ : s₁ < s₀ := Real.sqrt_lt_sqrt hb₁.le hlt
  have hsq : s ^ 2 = b := Real.sq_sqrt (lt_of_lt_of_le hb₁ hb).le
  have hsq₁ : s₁ ^ 2 = b₁ := Real.sq_sqrt hb₁.le
  have hsq₀ : s₀ ^ 2 = b₀ := Real.sq_sqrt (lt_of_lt_of_le hb₁ (le_trans hb hb₀)).le
  rw [le_div_iff₀ (sub_pos.mpr hlt), div_mul_eq_mul_div, div_le_iff₀ hs]
  have hden : 0 < s₁ * s₀ := mul_pos hs₁ hs₀
  suffices h : (b₀ - b₁) * (s₁ * s₀) ≤ ((b₀ - b) * s₀ + (b - b₁) * s₁) * s by
    have hmul : ((b₀ - b) / s₁ + (b - b₁) / s₀) * s * (s₁ * s₀) =
        ((b₀ - b) * s₀ + (b - b₁) * s₁) * s := by field_simp
    nlinarith
  rw [← hsq, ← hsq₁, ← hsq₀]
  have hid : ((s₀ ^ 2 - s ^ 2) * s₀ + (s ^ 2 - s₁ ^ 2) * s₁) * s -
      (s₀ ^ 2 - s₁ ^ 2) * (s₁ * s₀) =
      (s - s₁) * (s₀ - s) * (s₀ - s₁) * (s + s₀ + s₁) := by ring
  have hnn : 0 ≤ (s - s₁) * (s₀ - s) * (s₀ - s₁) * (s + s₀ + s₁) := by
    have h1 : 0 ≤ s - s₁ := sub_nonneg.mpr hs₁_le
    have h2 : 0 ≤ s₀ - s := sub_nonneg.mpr hs_le₀
    have h3 : 0 ≤ s₀ - s₁ := sub_nonneg.mpr hs₁_lt₀.le
    have h4 : 0 ≤ s + s₀ + s₁ := by linarith
    positivity
  linarith

/-- Endpoint bound for `α * b + β / √b` on `[b₁, b₀]` (`β ≥ 0`). -/
lemma lin_plus_inv_sqrt_lt {α β b b₁ b₀ M : ℝ}
    (hβ : 0 ≤ β) (hb₁ : 0 < b₁) (hb : b₁ ≤ b) (hb₀ : b ≤ b₀) (hlt : b₁ < b₀)
    (h1 : α * b₁ + β / Real.sqrt b₁ < M)
    (h0 : α * b₀ + β / Real.sqrt b₀ < M) :
    α * b + β / Real.sqrt b < M := by
  have hconv := inv_sqrt_le_lin hb₁ hb hb₀ hlt
  have hmul : β / Real.sqrt b ≤
      β * (((b₀ - b) / Real.sqrt b₁ + (b - b₁) / Real.sqrt b₀) / (b₀ - b₁)) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hconv hβ
  have hlin : α * b = ((b₀ - b) * (α * b₁) + (b - b₁) * (α * b₀)) / (b₀ - b₁) := by
    field_simp [(sub_pos.mpr hlt).ne']
    ring
  have hcomb : α * b + β / Real.sqrt b ≤
      ((b₀ - b) * (α * b₁ + β / Real.sqrt b₁) +
       (b - b₁) * (α * b₀ + β / Real.sqrt b₀)) / (b₀ - b₁) := by
    have hrhs : ((b₀ - b) * (α * b₁) + (b - b₁) * (α * b₀)) / (b₀ - b₁) +
        β * (((b₀ - b) / Real.sqrt b₁ + (b - b₁) / Real.sqrt b₀) / (b₀ - b₁)) =
        ((b₀ - b) * (α * b₁ + β / Real.sqrt b₁) +
         (b - b₁) * (α * b₀ + β / Real.sqrt b₀)) / (b₀ - b₁) := by
      field_simp [(sub_pos.mpr hlt).ne']
      ring
    linarith
  have hstrict : ((b₀ - b) * (α * b₁ + β / Real.sqrt b₁) +
      (b - b₁) * (α * b₀ + β / Real.sqrt b₀)) / (b₀ - b₁) < M := by
    rw [div_lt_iff₀ (sub_pos.mpr hlt)]
    have hA : 0 ≤ b₀ - b := sub_nonneg.mpr hb₀
    have hB : 0 ≤ b - b₁ := sub_nonneg.mpr hb
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · have hBpos : 0 < b - b₁ := by linarith
      nlinarith
    · nlinarith
  linarith

/-- Endpoint bound for `α * b + β / b²` on `[b₁, b₀]` (`β ≥ 0`). -/
lemma lin_plus_inv_sq_lt {α β b b₁ b₀ M : ℝ}
    (hβ : 0 ≤ β) (hb₁ : 0 < b₁) (hb : b₁ ≤ b) (hb₀ : b ≤ b₀) (hlt : b₁ < b₀)
    (h1 : α * b₁ + β / b₁ ^ 2 < M)
    (h0 : α * b₀ + β / b₀ ^ 2 < M) :
    α * b + β / b ^ 2 < M := by
  have hb_pos : 0 < b := lt_of_lt_of_le hb₁ hb
  have hb₀_pos : 0 < b₀ := lt_of_lt_of_le hb₁ (le_trans hb hb₀)
  have hconv : 1 / b ^ 2 ≤ ((b₀ - b) / b₁ ^ 2 + (b - b₁) / b₀ ^ 2) / (b₀ - b₁) := by
    rw [le_div_iff₀ (sub_pos.mpr hlt), div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hb_pos)]
    suffices h : (b₀ - b₁) * (b₁ ^ 2 * b₀ ^ 2) ≤
        ((b₀ - b) * b₀ ^ 2 + (b - b₁) * b₁ ^ 2) * b ^ 2 by
      have hmul : ((b₀ - b) / b₁ ^ 2 + (b - b₁) / b₀ ^ 2) * b ^ 2 * (b₁ ^ 2 * b₀ ^ 2) =
          ((b₀ - b) * b₀ ^ 2 + (b - b₁) * b₁ ^ 2) * b ^ 2 := by field_simp
      nlinarith [mul_pos (sq_pos_of_pos hb₁) (sq_pos_of_pos hb₀_pos)]
    have hid : ((b₀ - b) * b₀ ^ 2 + (b - b₁) * b₁ ^ 2) * b ^ 2 -
        (b₀ - b₁) * (b₁ ^ 2 * b₀ ^ 2) =
        (b - b₁) * (b₀ - b) * (b₀ - b₁) * (b * (b₀ + b₁) + b₀ * b₁) := by ring
    have hnn : 0 ≤ (b - b₁) * (b₀ - b) * (b₀ - b₁) * (b * (b₀ + b₁) + b₀ * b₁) := by
      have h1 : 0 ≤ b - b₁ := sub_nonneg.mpr hb
      have h2 : 0 ≤ b₀ - b := sub_nonneg.mpr hb₀
      have h3 : 0 ≤ b₀ - b₁ := sub_nonneg.mpr hlt.le
      have h4 : 0 ≤ b * (b₀ + b₁) + b₀ * b₁ := by positivity
      positivity
    linarith
  have hcomb : α * b + β / b ^ 2 ≤
      ((b₀ - b) * (α * b₁ + β / b₁ ^ 2) + (b - b₁) * (α * b₀ + β / b₀ ^ 2)) / (b₀ - b₁) := by
    have hmul : β / b ^ 2 ≤ β * (((b₀ - b) / b₁ ^ 2 + (b - b₁) / b₀ ^ 2) / (b₀ - b₁)) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hconv hβ
    have hlin : α * b = ((b₀ - b) * (α * b₁) + (b - b₁) * (α * b₀)) / (b₀ - b₁) := by
      field_simp [(sub_pos.mpr hlt).ne']; ring
    have hrhs : ((b₀ - b) * (α * b₁) + (b - b₁) * (α * b₀)) / (b₀ - b₁) +
        β * (((b₀ - b) / b₁ ^ 2 + (b - b₁) / b₀ ^ 2) / (b₀ - b₁)) =
        ((b₀ - b) * (α * b₁ + β / b₁ ^ 2) + (b - b₁) * (α * b₀ + β / b₀ ^ 2)) / (b₀ - b₁) := by
      field_simp [(sub_pos.mpr hlt).ne']; ring
    linarith
  have hstrict : ((b₀ - b) * (α * b₁ + β / b₁ ^ 2) +
      (b - b₁) * (α * b₀ + β / b₀ ^ 2)) / (b₀ - b₁) < M := by
    rw [div_lt_iff₀ (sub_pos.mpr hlt)]
    have hA : 0 ≤ b₀ - b := sub_nonneg.mpr hb₀
    have hB : 0 ≤ b - b₁ := sub_nonneg.mpr hb
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · have hBpos : 0 < b - b₁ := by linarith
      nlinarith
    · nlinarith
  linarith

/-- Endpoint bound for `c + β / c` on `[c₁, c₀]` (`β ≥ 0`). -/
lemma id_plus_inv_le_max {β c c₁ c₀ : ℝ}
    (hβ : 0 ≤ β) (hc₁ : 0 < c₁) (hc : c₁ ≤ c) (hc₀ : c ≤ c₀) :
    c + β / c ≤ max (c₁ + β / c₁) (c₀ + β / c₀) := by
  have hc_pos : 0 < c := lt_of_lt_of_le hc₁ hc
  have hc₀_pos : 0 < c₀ := lt_of_lt_of_le hc₁ (le_trans hc hc₀)
  rcases eq_or_lt_of_le (le_trans hc hc₀) with heq | hlt
  · have hcc₁ : c = c₁ := le_antisymm (heq ▸ hc₀) hc
    rw [hcc₁]; exact le_max_left _ _
  · have hconv : 1 / c ≤ ((c₀ - c) / c₁ + (c - c₁) / c₀) / (c₀ - c₁) := by
      rw [le_div_iff₀ (sub_pos.mpr hlt), div_mul_eq_mul_div, div_le_iff₀ hc_pos]
      suffices h : (c₀ - c₁) * (c₁ * c₀) ≤ ((c₀ - c) * c₀ + (c - c₁) * c₁) * c by
        have hmul : ((c₀ - c) / c₁ + (c - c₁) / c₀) * c * (c₁ * c₀) =
            ((c₀ - c) * c₀ + (c - c₁) * c₁) * c := by field_simp
        nlinarith [mul_pos hc₁ hc₀_pos]
      have hid : ((c₀ - c) * c₀ + (c - c₁) * c₁) * c - (c₀ - c₁) * (c₁ * c₀) =
          (c - c₁) * (c₀ - c) * (c₀ - c₁) := by ring
      have hnn : 0 ≤ (c - c₁) * (c₀ - c) * (c₀ - c₁) := by
        have h1 : 0 ≤ c - c₁ := sub_nonneg.mpr hc
        have h2 : 0 ≤ c₀ - c := sub_nonneg.mpr hc₀
        have h3 : 0 ≤ c₀ - c₁ := sub_nonneg.mpr hlt.le
        positivity
      linarith
    have hmul : β / c ≤ β * (((c₀ - c) / c₁ + (c - c₁) / c₀) / (c₀ - c₁)) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hconv hβ
    have hcomb : c + β / c ≤
        ((c₀ - c) * (c₁ + β / c₁) + (c - c₁) * (c₀ + β / c₀)) / (c₀ - c₁) := by
      have hlin : c = ((c₀ - c) * c₁ + (c - c₁) * c₀) / (c₀ - c₁) := by
        field_simp [(sub_pos.mpr hlt).ne']; ring
      have hrhs : ((c₀ - c) * c₁ + (c - c₁) * c₀) / (c₀ - c₁) +
          β * (((c₀ - c) / c₁ + (c - c₁) / c₀) / (c₀ - c₁)) =
          ((c₀ - c) * (c₁ + β / c₁) + (c - c₁) * (c₀ + β / c₀)) / (c₀ - c₁) := by
        field_simp [(sub_pos.mpr hlt).ne']; ring
      linarith
    refine hcomb.trans ?_
    rw [div_le_iff₀ (sub_pos.mpr hlt)]
    have h1 := le_max_left (c₁ + β / c₁) (c₀ + β / c₀)
    have h2 := le_max_right (c₁ + β / c₁) (c₀ + β / c₀)
    nlinarith [sub_nonneg.mpr hc₀, sub_nonneg.mpr hc]

/-! ## 2. Split Case Lemmas for `B = 1`, `B = 2`, `B = 3` -/

private lemma sqrt3_gt : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
  rw [lt_sqrt (by norm_num)]; norm_num

private lemma pass_B1 {b c d t X T X₀ b₀ : ℝ} {C E : ℕ}
    (hparams : (T = 100 ∧ X₀ = 104 / 1000 ∧ b₀ = 37 / 1000) ∨
               (T = 75 ∧ X₀ = 18 / 1000 ∧ b₀ = 447 / 10000))
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (ht : T ≤ t)
    (hX_lt : X < X₀) (hX_b : X ≤ 16 * b / 3) (hb_lt : b < b₀)
    (hbcd : b * c * d = 1 / (4 * t ^ 2)) (hc_lo : 3 * b / 4 ≤ c) (hd_lo : 3 * c / 4 ≤ d)
    (hC : 1 ≤ C) (hE : 1 ≤ E) (hCE : 1 + C + E = 5)
    (hcost2 : X + b ≥ 7 / 90)
    (hcost4 : X + b + (C : ℝ) ^ 2 * c + (E : ℝ) ^ 2 * d ≥ 1 / 2)
    (hB1_area : t ^ 2 * b ≥ 3 * 35 ^ 2 / 4) : False := by
  rcases hparams with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have ht_pos : 0 < t := by linarith
    have hcd : c * d ≤ 1 / (3 * 35 ^ 2) := by
      have h1 : c * d = 1 / (4 * (t ^ 2 * b)) := by
        have : 4 * (t ^ 2 * b) ≠ 0 := by positivity
        field_simp at hbcd ⊢; linarith
      rw [h1]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hb_lo : 12 / 1000 < b := by linarith
    have hc_lo' : 9 / 1000 < c := by linarith
    have hd_hi : d < 31 / 1000 := by
      have : (9 / 1000 : ℝ) * d < c * d := mul_lt_mul_of_pos_right hc_lo' hd
      linarith
    have hc_lt : c < 20 / 1000 := by
      have hsq : c ^ 2 ≤ (2 / 105 : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hCE_sq : (C : ℝ) ^ 2 + (E : ℝ) ^ 2 ≤ 10 := by
      have : (C = 1 ∧ E = 3) ∨ (C = 2 ∧ E = 2) ∨ (C = 3 ∧ E = 1) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    nlinarith [sq_nonneg (C : ℝ), sq_nonneg (E : ℝ)]
  · linarith

private lemma pass_B2 {b c d X T X₀ b₀ : ℝ} {C E : ℕ}
    (hparams : (T = 100 ∧ X₀ = 104 / 1000 ∧ b₀ = 37 / 1000) ∨
               (T = 75 ∧ X₀ = 18 / 1000 ∧ b₀ = 447 / 10000))
    (hb : 0 < b) (hc : 0 < c)
    (hX_lt : X < X₀) (hX_b : X ≤ 16 * b / 3) (hb_lt : b < b₀)
    (hc_lo : 3 * b / 4 ≤ c)
    (hc_T : c ≤ 1 / (T * Real.sqrt (3 * b)))
    (hd_T : d ≤ 1 / (4 * T ^ 2 * b * c))
    (hC : 1 ≤ C) (hE : 1 ≤ E) (hCE : 2 + C + E = 5)
    (hcost2 : X + 4 * b ≥ 7 / 90)
    (hcost3 : X + 4 * b + (C : ℝ) ^ 2 * c ≥ if E = 1 then 1 / 4 else 21 / 50)
    (hcost4 : X + 4 * b + (C : ℝ) ^ 2 * c + (E : ℝ) ^ 2 * d ≥ 1 / 2) : False := by
  have hsqrt3 := sqrt3_gt
  have hmul : Real.sqrt (3 * b) = Real.sqrt 3 * Real.sqrt b := Real.sqrt_mul (by norm_num) b
  rw [hmul] at hc_T
  have hX4b4c : X + 4 * b + 4 * c < 21 / 50 ∧
      (T = 100 → X + 4 * b + 4 * c < 394 / 1000) ∧
      (T = 75 → X + 4 * b + 4 * c < 344 / 1000) := by
    rcases hparams with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hb_lo : (1 / 120 : ℝ) ≤ b := by linarith
      have hs1 : (912 / 10000 : ℝ) < Real.sqrt (1 / 120) := by rw [lt_sqrt (by norm_num)]; norm_num
      have hs2 : (1923 / 10000 : ℝ) < Real.sqrt (37 / 1000) := by rw [lt_sqrt (by norm_num)]; norm_num
      have h1 : 4 * (1 / 120 : ℝ) + (4 / (100 * Real.sqrt 3)) / Real.sqrt (1 / 120) < 290 / 1000 := by
        have hden : 100 * (1732 / 1000 : ℝ) * (912 / 10000) < (100 * Real.sqrt 3) * Real.sqrt (1 / 120) := by
          nlinarith
        rw [div_div, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
        linarith
      have h0 : 4 * (37 / 1000 : ℝ) + (4 / (100 * Real.sqrt 3)) / Real.sqrt (37 / 1000) < 290 / 1000 := by
        have hden : 100 * (1732 / 1000 : ℝ) * (1923 / 10000) < (100 * Real.sqrt 3) * Real.sqrt (37 / 1000) := by
          nlinarith
        rw [div_div, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
        linarith
      have hconv := lin_plus_inv_sqrt_lt (α := 4) (β := 4 / (100 * Real.sqrt 3))
        (by positivity) (by norm_num) hb_lo hb_lt.le (by norm_num) h1 h0
      have h4c : 4 * c ≤ (4 / (100 * Real.sqrt 3)) / Real.sqrt b := by
        rw [div_div]; linarith [show 4 * (1 / (100 * (Real.sqrt 3 * Real.sqrt b))) =
          4 / (100 * Real.sqrt 3 * Real.sqrt b) by ring]
      exact ⟨by linarith, fun _ => by linarith, fun h => by norm_num at h⟩
    · have hb_lo : (149 / 10000 : ℝ) ≤ b := by linarith
      have hs1 : (1220 / 10000 : ℝ) < Real.sqrt (149 / 10000) := by rw [lt_sqrt (by norm_num)]; norm_num
      have hs2 : (2114 / 10000 : ℝ) < Real.sqrt (447 / 10000) := by rw [lt_sqrt (by norm_num)]; norm_num
      have h1 : 4 * (149 / 10000 : ℝ) + (4 / (75 * Real.sqrt 3)) / Real.sqrt (149 / 10000) < 326 / 1000 := by
        have hden : 75 * (1732 / 1000 : ℝ) * (1220 / 10000) < (75 * Real.sqrt 3) * Real.sqrt (149 / 10000) := by
          nlinarith
        rw [div_div, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
        linarith
      have h0 : 4 * (447 / 10000 : ℝ) + (4 / (75 * Real.sqrt 3)) / Real.sqrt (447 / 10000) < 326 / 1000 := by
        have hden : 75 * (1732 / 1000 : ℝ) * (2114 / 10000) < (75 * Real.sqrt 3) * Real.sqrt (447 / 10000) := by
          nlinarith
        rw [div_div, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
        linarith
      have hconv := lin_plus_inv_sqrt_lt (α := 4) (β := 4 / (75 * Real.sqrt 3))
        (by positivity) (by norm_num) hb_lo hb_lt.le (by norm_num) h1 h0
      have h4c : 4 * c ≤ (4 / (75 * Real.sqrt 3)) / Real.sqrt b := by
        rw [div_div]; linarith [show 4 * (1 / (75 * (Real.sqrt 3 * Real.sqrt b))) =
          4 / (75 * Real.sqrt 3 * Real.sqrt b) by ring]
      exact ⟨by linarith, fun h => by norm_num at h, fun _ => by linarith⟩
  have hCE_cases : (C = 1 ∧ E = 2) ∨ (C = 2 ∧ E = 1) := by omega
  rcases hCE_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [Nat.cast_one, one_pow, one_mul, (by decide : ¬ (2 = 1)), ↓reduceIte] at hcost3
    linarith [hX4b4c.1]
  · simp only [Nat.cast_ofNat, Nat.cast_one, one_pow, one_mul, ↓reduceIte] at hcost3 hcost4
    have hb_lo : (1 / 120 : ℝ) ≤ b := by linarith
    have hc_cost : (1 / 16 : ℝ) - 7 * b / 3 ≤ c := by linarith
    have hbc : (3 / 10000 : ℝ) < b * c := by
      by_cases hsw : b ≤ 3 / 148
      · have hquad : (3 / 10000 : ℝ) < b * (1 / 16 - 7 * b / 3) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hb_lo) (sub_nonneg.mpr hsw)]
        nlinarith
      · push Not at hsw
        nlinarith
    rcases hparams with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hd_lt : d < 84 / 1000 := by
        refine lt_of_le_of_lt hd_T ?_
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      linarith [hX4b4c.2.1 rfl]
    · have hd_lt : d < 149 / 1000 := by
        refine lt_of_le_of_lt hd_T ?_
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      linarith [hX4b4c.2.2 rfl]

private lemma pass_B3_step1 {b c X T X₀ b₁ : ℝ}
    (hparams : (T = 100 ∧ X₀ = 104 / 1000 ∧ b₁ = 135 / 10000) ∨
               (T = 75 ∧ X₀ = 18 / 1000 ∧ b₁ = 19 / 1000))
    (hb : 0 < b) (hX_lt : X < X₀) (hX_b : X ≤ 16 * b / 3)
    (hc_T : c ≤ 1 / (T * Real.sqrt (3 * b)))
    (hcost2 : X + 9 * b ≥ 1 / 36)
    (hcost3 : X + 9 * b + c ≥ 1 / 4) : b₁ ≤ b := by
  have hb_lo : (19 / 10000 : ℝ) < b := by linarith
  have hsqrt3 := sqrt3_gt
  have hmul : Real.sqrt (3 * b) = Real.sqrt 3 * Real.sqrt b := Real.sqrt_mul (by norm_num) b
  rw [hmul] at hc_T
  by_contra hlt_b1
  push Not at hlt_b1
  rcases hparams with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hsq1 : (4358 / 100000 : ℝ) < Real.sqrt (19 / 10000) := by rw [lt_sqrt (by norm_num)]; norm_num
    have hsq2 : (11618 / 100000 : ℝ) < Real.sqrt (135 / 10000) := by rw [lt_sqrt (by norm_num)]; norm_num
    have h1 : (43 / 3 : ℝ) * (19 / 10000) + (1 / (100 * Real.sqrt 3)) / Real.sqrt (19 / 10000) < 245 / 1000 := by
      have hden : 100 * (1732 / 1000 : ℝ) * (4358 / 100000) < (100 * Real.sqrt 3) * Real.sqrt (19 / 10000) := by
        nlinarith
      rw [div_div, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
      linarith
    have h0 : (43 / 3 : ℝ) * (135 / 10000) + (1 / (100 * Real.sqrt 3)) / Real.sqrt (135 / 10000) < 245 / 1000 := by
      have hden : 100 * (1732 / 1000 : ℝ) * (11618 / 100000) < (100 * Real.sqrt 3) * Real.sqrt (135 / 10000) := by
        nlinarith
      rw [div_div, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
      linarith
    have hconv := lin_plus_inv_sqrt_lt (α := 43 / 3) (β := 1 / (100 * Real.sqrt 3))
      (by positivity) (by norm_num) hb_lo.le hlt_b1.le (by norm_num) h1 h0
    have hc' : c ≤ (1 / (100 * Real.sqrt 3)) / Real.sqrt b := by
      rw [div_div]; simpa [mul_assoc] using hc_T
    linarith
  · have hsq1 : (4358 / 100000 : ℝ) < Real.sqrt (19 / 10000) := by rw [lt_sqrt (by norm_num)]; norm_num
    have hsq2 : (13784 / 100000 : ℝ) < Real.sqrt (19 / 1000) := by rw [lt_sqrt (by norm_num)]; norm_num
    have h1 : (9 : ℝ) * (19 / 10000) + (1 / (75 * Real.sqrt 3)) / Real.sqrt (19 / 10000) < 227 / 1000 := by
      have hden : 75 * (1732 / 1000 : ℝ) * (4358 / 100000) < (75 * Real.sqrt 3) * Real.sqrt (19 / 10000) := by
        nlinarith
      rw [div_div, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
      linarith
    have h0 : (9 : ℝ) * (19 / 1000) + (1 / (75 * Real.sqrt 3)) / Real.sqrt (19 / 1000) < 227 / 1000 := by
      have hden : 75 * (1732 / 1000 : ℝ) * (13784 / 100000) < (75 * Real.sqrt 3) * Real.sqrt (19 / 1000) := by
        nlinarith
      rw [div_div, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
      linarith
    have hconv := lin_plus_inv_sqrt_lt (α := 9) (β := 1 / (75 * Real.sqrt 3))
      (by positivity) (by norm_num) hb_lo.le hlt_b1.le (by norm_num) h1 h0
    have hc' : c ≤ (1 / (75 * Real.sqrt 3)) / Real.sqrt b := by
      rw [div_div]; simpa [mul_assoc] using hc_T
    linarith

private lemma pass_B3_step2 {b c d X T X₀ b₀ b₁ : ℝ}
    (hparams : (T = 100 ∧ X₀ = 104 / 1000 ∧ b₀ = 37 / 1000 ∧ b₁ = 135 / 10000) ∨
               (T = 75 ∧ X₀ = 18 / 1000 ∧ b₀ = 447 / 10000 ∧ b₁ = 19 / 1000))
    (hb : 0 < b) (hX_lt : X < X₀) (hb_ge : b₁ ≤ b) (hb_lt : b < b₀)
    (hc_lo : 3 * b / 4 ≤ c)
    (hc_T : c ≤ 1 / (T * Real.sqrt (3 * b)))
    (hd_T : d ≤ 1 / (4 * T ^ 2 * b * c))
    (hcost4 : X + 9 * b + c + d ≥ 1 / 2) : False := by
  have hT_pos : 0 < T := by rcases hparams with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hcd_max : c + d ≤ max (3 * b / 4 + 1 / (3 * T ^ 2 * b ^ 2)) (7 / (4 * T * Real.sqrt (3 * b))) := by
    have h1 : c + d ≤ c + (1 / (4 * T ^ 2 * b)) / c := by
      rw [div_div]; linarith
    have h2 := id_plus_inv_le_max (β := 1 / (4 * T ^ 2 * b)) (by positivity)
      (by positivity : (0 : ℝ) < 3 * b / 4) hc_lo hc_T
    have hleft : 3 * b / 4 + (1 / (4 * T ^ 2 * b)) / (3 * b / 4) =
        3 * b / 4 + 1 / (3 * T ^ 2 * b ^ 2) := by
      field_simp
    have hright : 1 / (T * Real.sqrt (3 * b)) + (1 / (4 * T ^ 2 * b)) / (1 / (T * Real.sqrt (3 * b))) =
        7 / (4 * T * Real.sqrt (3 * b)) := by
      have hsq : Real.sqrt (3 * b) ^ 2 = 3 * b := Real.sq_sqrt (by positivity)
      have hspos : Real.sqrt (3 * b) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hspos, hT_pos.ne', hb.ne']
      nlinarith [hsq]
    rw [hleft, hright] at h2
    linarith
  have hsqrt3 := sqrt3_gt
  rcases le_max_iff.mp hcd_max with hbr1 | hbr2
  · rcases hparams with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have h1 : (39 / 4 : ℝ) * (135 / 10000) + (1 / (3 * 100 ^ 2 : ℝ)) / (135 / 10000) ^ 2 < 391 / 1000 := by
        norm_num
      have h0 : (39 / 4 : ℝ) * (37 / 1000) + (1 / (3 * 100 ^ 2 : ℝ)) / (37 / 1000) ^ 2 < 391 / 1000 := by
        norm_num
      have hconv := lin_plus_inv_sq_lt (α := 39 / 4) (β := 1 / (3 * 100 ^ 2))
        (by positivity) (by norm_num) hb_ge hb_lt.le (by norm_num) h1 h0
      have heq : (1 / (3 * 100 ^ 2 : ℝ)) / b ^ 2 = 1 / (3 * 100 ^ 2 * b ^ 2) := by rw [div_div]
      linarith
    · have h1 : (39 / 4 : ℝ) * (19 / 1000) + (1 / (3 * 75 ^ 2 : ℝ)) / (19 / 1000) ^ 2 < 472 / 1000 := by
        norm_num
      have h0 : (39 / 4 : ℝ) * (447 / 10000) + (1 / (3 * 75 ^ 2 : ℝ)) / (447 / 10000) ^ 2 < 472 / 1000 := by
        norm_num
      have hconv := lin_plus_inv_sq_lt (α := 39 / 4) (β := 1 / (3 * 75 ^ 2))
        (by positivity) (by norm_num) hb_ge hb_lt.le (by norm_num) h1 h0
      have heq : (1 / (3 * 75 ^ 2 : ℝ)) / b ^ 2 = 1 / (3 * 75 ^ 2 * b ^ 2) := by rw [div_div]
      linarith
  · have hmul : Real.sqrt (3 * b) = Real.sqrt 3 * Real.sqrt b := Real.sqrt_mul (by norm_num) b
    rw [hmul] at hbr2
    rcases hparams with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hsq1 : (11618 / 100000 : ℝ) < Real.sqrt (135 / 10000) := by rw [lt_sqrt (by norm_num)]; norm_num
      have hsq2 : (19235 / 100000 : ℝ) < Real.sqrt (37 / 1000) := by rw [lt_sqrt (by norm_num)]; norm_num
      have h1 : (9 : ℝ) * (135 / 10000) + (7 / (400 * Real.sqrt 3)) / Real.sqrt (135 / 10000) < 391 / 1000 := by
        have hden : 400 * (1732 / 1000 : ℝ) * (11618 / 100000) < (400 * Real.sqrt 3) * Real.sqrt (135 / 10000) := by
          nlinarith
        rw [div_div, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
        linarith
      have h0 : (9 : ℝ) * (37 / 1000) + (7 / (400 * Real.sqrt 3)) / Real.sqrt (37 / 1000) < 391 / 1000 := by
        have hden : 400 * (1732 / 1000 : ℝ) * (19235 / 100000) < (400 * Real.sqrt 3) * Real.sqrt (37 / 1000) := by
          nlinarith
        rw [div_div, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
        linarith
      have hconv := lin_plus_inv_sqrt_lt (α := 9) (β := 7 / (400 * Real.sqrt 3))
        (by positivity) (by norm_num) hb_ge hb_lt.le (by norm_num) h1 h0
      have heq : (7 / (400 * Real.sqrt 3)) / Real.sqrt b =
          7 / (4 * 100 * (Real.sqrt 3 * Real.sqrt b)) := by ring
      linarith
    · have hsq1 : (13784 / 100000 : ℝ) < Real.sqrt (19 / 1000) := by rw [lt_sqrt (by norm_num)]; norm_num
      have hsq2 : (21142 / 100000 : ℝ) < Real.sqrt (447 / 10000) := by rw [lt_sqrt (by norm_num)]; norm_num
      have h1 : (9 : ℝ) * (19 / 1000) + (7 / (300 * Real.sqrt 3)) / Real.sqrt (19 / 1000) < 472 / 1000 := by
        have hden : 300 * (1732 / 1000 : ℝ) * (13784 / 100000) < (300 * Real.sqrt 3) * Real.sqrt (19 / 1000) := by
          nlinarith
        rw [div_div, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
        linarith
      have h0 : (9 : ℝ) * (447 / 10000) + (7 / (300 * Real.sqrt 3)) / Real.sqrt (447 / 10000) < 472 / 1000 := by
        have hden : 300 * (1732 / 1000 : ℝ) * (21142 / 100000) < (300 * Real.sqrt 3) * Real.sqrt (447 / 10000) := by
          nlinarith
        rw [div_div, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
        linarith
      have hconv := lin_plus_inv_sqrt_lt (α := 9) (β := 7 / (300 * Real.sqrt 3))
        (by positivity) (by norm_num) hb_ge hb_lt.le (by norm_num) h1 h0
      have heq : (7 / (300 * Real.sqrt 3)) / Real.sqrt b =
          7 / (4 * 75 * (Real.sqrt 3 * Real.sqrt b)) := by ring
      linarith

/-- One pass of the §4 convexity contradiction (`T = 100` or `T = 75`). -/
theorem pass_contradiction
    {b c d t X T X₀ b₀ b₁ : ℝ} {B C E : ℕ}
    (hparams : (T = 100 ∧ X₀ = 104 / 1000 ∧ b₀ = 37 / 1000 ∧ b₁ = 135 / 10000) ∨
               (T = 75 ∧ X₀ = 18 / 1000 ∧ b₀ = 447 / 10000 ∧ b₁ = 19 / 1000))
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (ht : T ≤ t)
    (hX_lt : X < X₀) (hX_b : X ≤ 16 * b / 3) (hb_lt : b < b₀)
    (hbcd : b * c * d = 1 / (4 * t ^ 2))
    (hc_lo : 3 * b / 4 ≤ c) (hc_hi : c ≤ 1 / (t * Real.sqrt (3 * b))) (hd_lo : 3 * c / 4 ≤ d)
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hE : 1 ≤ E) (hBCE : B + C + E = 5)
    (hcost2 : X + (B : ℝ) ^ 2 * b ≥ if B = 3 then 1 / 36 else 7 / 90)
    (hcost3 : X + (B : ℝ) ^ 2 * b + (C : ℝ) ^ 2 * c ≥ if E = 1 then 1 / 4 else 21 / 50)
    (hcost4 : X + (B : ℝ) ^ 2 * b + (C : ℝ) ^ 2 * c + (E : ℝ) ^ 2 * d ≥ 1 / 2)
    (hB1_area : B = 1 → t ^ 2 * b ≥ 3 * 35 ^ 2 / 4) : False := by
  have hT_pos : 0 < T := by rcases hparams with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have ht_pos : 0 < t := lt_of_lt_of_le hT_pos ht
  have hc_T : c ≤ 1 / (T * Real.sqrt (3 * b)) := by
    refine hc_hi.trans ?_
    exact one_div_le_one_div_of_le (mul_pos hT_pos (Real.sqrt_pos.mpr (by positivity)))
      (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _))
  have hd_T : d ≤ 1 / (4 * T ^ 2 * b * c) := by
    have hd_eq : d = 1 / (4 * t ^ 2 * b * c) := by
      have h1 : 4 * t ^ 2 * b * c ≠ 0 := by positivity
      field_simp [h1] at hbcd ⊢; linarith
    rw [hd_eq]
    have hT2 : T ^ 2 ≤ t ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_pos hb hc])
  have hB_cases : B = 1 ∨ B = 2 ∨ B = 3 := by omega
  rcases hB_cases with rfl | rfl | rfl
  · simp only [Nat.cast_one, one_pow, one_mul, (by decide : ¬ (1 = 3)), ↓reduceIte] at hcost2 hcost4
    exact pass_B1 (hparams.imp (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) (fun h => ⟨h.1, h.2.1, h.2.2.1⟩))
      hb hc hd ht hX_lt hX_b hb_lt hbcd hc_lo hd_lo hC hE hBCE hcost2 hcost4 (hB1_area rfl)
  · simp only [Nat.cast_ofNat, (by decide : ¬ (2 = 3)), ↓reduceIte] at hcost2 hcost3 hcost4
    have h4b : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h4b] at hcost2 hcost3 hcost4
    exact pass_B2 (hparams.imp (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) (fun h => ⟨h.1, h.2.1, h.2.2.1⟩))
      hb hc hX_lt hX_b hb_lt hc_lo hc_T hd_T hC hE hBCE hcost2 hcost3 hcost4
  · have hC1 : C = 1 := by omega
    have hE1 : E = 1 := by omega
    subst hC1; subst hE1
    simp only [Nat.cast_ofNat, Nat.cast_one, one_pow, one_mul, ↓reduceIte] at hcost2 hcost3 hcost4
    have h9b : (3 : ℝ) ^ 2 = 9 := by norm_num
    rw [h9b] at hcost2 hcost3 hcost4
    have hb_ge := pass_B3_step1
      (hparams.imp (fun h => ⟨h.1, h.2.1, h.2.2.2⟩) (fun h => ⟨h.1, h.2.1, h.2.2.2⟩))
      hb hX_lt hX_b hc_T hcost2 hcost3
    exact pass_B3_step2 hparams hb hX_lt hb_ge hb_lt hc_lo hc_T hd_T hcost4

/-- **Main §4a theorem (two-pass convexity):** proves `t = N √a < 75`. -/
theorem two_pass_t_lt_75
    {a b c d N A : ℝ} {B C E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hA : A = 1 ∨ A = 2)
    (hN : (A = 2 ∧ 1500 ≤ N) ∨ (A = 1 ∧ 880 ≤ N))
    (ha_min : a ≤ 1 / Real.sqrt N)
    (hdet : 4 * N ^ 2 * (a * b * c * d) = 1)
    (hb_min : b ^ 3 ≤ 1 / (2 * (N ^ 2 * a)))
    (hb_lo : 3 * a / 4 ≤ b)
    (hc_lo : 3 * b / 4 ≤ c)
    (hc_hi : c ^ 2 ≤ 1 / (3 * (N ^ 2 * a) * b))
    (hd_lo : 3 * c / 4 ≤ d)
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hE : 1 ≤ E) (hBCE : B + C + E = 5)
    (hcost2 : A ^ 2 * a + (B : ℝ) ^ 2 * b ≥ if B = 3 then 1 / 36 else 7 / 90)
    (hcost3 : A ^ 2 * a + (B : ℝ) ^ 2 * b + (C : ℝ) ^ 2 * c ≥ if E = 1 then 1 / 4 else 21 / 50)
    (hcost4 : A ^ 2 * a + (B : ℝ) ^ 2 * b + (C : ℝ) ^ 2 * c + (E : ℝ) ^ 2 * d ≥ 1 / 2)
    (hB1_area : B = 1 → N ^ 2 * a * b ≥ 3 * 35 ^ 2 / 4) :
    N * Real.sqrt a < 75 := by
  set t := N * Real.sqrt a
  set X := A ^ 2 * a
  have hN_pos : 0 < N := by rcases hN with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  have ht_sq : t ^ 2 = N ^ 2 * a := by rw [mul_pow, Real.sq_sqrt ha.le]
  have hbcd : b * c * d = 1 / (4 * t ^ 2) := by
    rw [ht_sq]
    have : 4 * (N ^ 2 * a) ≠ 0 := by positivity
    field_simp; linarith
  have hc_hi' : c ≤ 1 / (t * Real.sqrt (3 * b)) := by
    have hsq : c ^ 2 ≤ (1 / (t * Real.sqrt (3 * b))) ^ 2 := by
      rw [div_pow, one_pow, mul_pow, ht_sq, Real.sq_sqrt (by positivity)]
      simpa [mul_assoc, mul_left_comm, mul_comm] using hc_hi
    have hrhs_pos : 0 ≤ 1 / (t * Real.sqrt (3 * b)) := by positivity
    nlinarith [sq_nonneg (c - 1 / (t * Real.sqrt (3 * b)))]
  have hX_b : X ≤ 16 * b / 3 := by rcases hA with rfl | rfl <;> nlinarith
  have hX_104 : X < 104 / 1000 := by
    rcases hN with ⟨rfl, h1500⟩ | ⟨rfl, h880⟩
    · have hs : (3872 / 100 : ℝ) < Real.sqrt N := by rw [lt_sqrt (by norm_num)]; linarith
      have ha_lt : a < 1 / (3872 / 100) := lt_of_le_of_lt ha_min (one_div_lt_one_div_of_lt (by norm_num) hs)
      dsimp only [X]; linarith
    · have hs : (2966 / 100 : ℝ) < Real.sqrt N := by rw [lt_sqrt (by norm_num)]; linarith
      have ha_lt : a < 1 / (2966 / 100) := lt_of_le_of_lt ha_min (one_div_lt_one_div_of_lt (by norm_num) hs)
      dsimp only [X]; linarith
  have hB1' : B = 1 → t ^ 2 * b ≥ 3 * 35 ^ 2 / 4 := by intro h1; rw [ht_sq]; exact hB1_area h1
  -- Pass 1: prove t < 100
  have ht_lt_100 : t < 100 := by
    by_contra hge
    push Not at hge
    have hb_lt_037 : b < 37 / 1000 := by
      have hb3 : b ^ 3 ≤ 1 / (2 * 100 ^ 2) := by
        refine hb_min.trans ?_
        rw [← ht_sq]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h37 : (1 / (2 * 100 ^ 2) : ℝ) < (37 / 1000) ^ 3 := by norm_num
      have hdiff : b ^ 3 < (37 / 1000 : ℝ) ^ 3 := lt_of_le_of_lt hb3 h37
      by_contra hbge
      push Not at hbge
      have : (37 / 1000 : ℝ) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by norm_num) hbge 3
      linarith
    exact pass_contradiction (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      hb hc hd hge hX_104 hX_b hb_lt_037 hbcd hc_lo hc_hi' hd_lo
      hB hC hE hBCE hcost2 hcost3 hcost4 hB1'
  -- Pass 2: use X < (100/750)² < 0.018 and prove t < 75
  have hN_750A : 750 * A ≤ N := by rcases hN with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> linarith
  have hX_018 : X < 18 / 1000 := by
    have hA_pos : 0 < A := by rcases hA with rfl | rfl <;> norm_num
    have hX_eq : X = (A / N) ^ 2 * t ^ 2 := by dsimp only [X]; rw [ht_sq]; field_simp [hN_pos.ne']
    have hAN : A / N ≤ 1 / 750 := by rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith
    have ht2_lt : t ^ 2 < 100 ^ 2 := by nlinarith [mul_pos hN_pos (Real.sqrt_pos.mpr ha)]
    have hsq_le : (A / N) ^ 2 ≤ (1 / 750 : ℝ) ^ 2 := by nlinarith [div_pos hA_pos hN_pos]
    rw [hX_eq]
    nlinarith [sq_nonneg (A / N)]
  by_contra hge75
  push Not at hge75
  have hb_lt_0447 : b < 447 / 10000 := by
    have hb3 : b ^ 3 ≤ 1 / (2 * 75 ^ 2) := by
      refine hb_min.trans ?_
      rw [← ht_sq]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h447 : (1 / (2 * 75 ^ 2) : ℝ) < (447 / 10000) ^ 3 := by norm_num
    have hdiff : b ^ 3 < (447 / 10000 : ℝ) ^ 3 := lt_of_le_of_lt hb3 h447
    by_contra hbge
    push Not at hbge
    have : (447 / 10000 : ℝ) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by norm_num) hbge 3
    linarith
  exact pass_contradiction (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
    hb hc hd hge75 hX_018 hX_b hb_lt_0447 hbcd hc_lo hc_hi' hd_lo
    hB hC hE hBCE hcost2 hcost3 hcost4 hB1'

end AllOrdersGap.Sec4Convexity
