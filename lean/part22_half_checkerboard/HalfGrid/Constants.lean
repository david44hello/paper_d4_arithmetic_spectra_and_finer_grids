-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
@[expose] public section

namespace HalfGrid

open Filter
open scoped Topology

/-- The gap between the large-rate exponents absorbs both fixed constants. -/
theorem large_cutoff (C B a₀ : ℝ) (hC : 0 < C) (hB : 0 < B) :
    ∃ a₁ : ℝ, 1 ≤ a₁ ∧ a₀ ≤ a₁ ∧ ∀ a : ℝ, a₁ ≤ a →
      C * Real.exp (-1.6 * a) < Real.exp (-1.56 * a) / B := by
  refine ⟨max (max 1 a₀) (25 * Real.log (C * B) + 1),
    le_max_of_le_left (le_max_left ..), le_max_of_le_left (le_max_right ..), ?_⟩
  intro a ha
  rw [lt_div_iff₀ hB, mul_right_comm, ← lt_div_iff₀ (Real.exp_pos _),
    ← Real.exp_sub, ← Real.log_lt_iff_lt_exp (mul_pos hC hB)]
  linarith only [(max_le_iff.mp ha).2]

/-- Choosing τ = (1/L)/L makes both terms in the error coefficient equal. -/
theorem choose_scale (C δ t : ℝ) (hC : 0 < C) (hδ : 0 < δ) (ht : 0 < t) :
    ∃ (L : ℕ) (τ : ℝ), 0 < L ∧ 0 < τ ∧ τ * L ≤ 1 ∧ τ + 1 / (L : ℝ) ≤ t ∧
      C * (1 / (L : ℝ) + τ * L) < δ := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt
    (lt_min (half_pos ht) (half_pos (div_pos hδ hC)))
  let L := n + 1
  have hL : 1 ≤ (L : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hL' : 0 < (L : ℝ) := zero_lt_one.trans_le hL
  have hsmall : 1 / (L : ℝ) < min (t / 2) (δ / C / 2) := by simpa [L] using hn
  obtain ⟨ht', hδ'⟩ := lt_min_iff.mp hsmall
  have hu : 0 < 1 / (L : ℝ) := one_div_pos.mpr hL'
  refine ⟨L, 1 / (L : ℝ) / L, Nat.succ_pos n, div_pos hu hL', ?_, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ hL'.ne']
    exact div_le_self zero_le_one hL
  · linarith only [div_le_self hu.le hL, ht']
  · rw [div_mul_cancel₀ _ hL'.ne', ← lt_div_iff₀' hC]
    linarith only [hδ']

/-- Split the tolerance between the reference lower bound and the total error. -/
private theorem passage (N J Z Y err : ℝ → ℝ) (T d : ℝ)
    (hN : ∀ᶠ r in atTop, 0 < N r)
    (herr : Tendsto err atTop (𝓝 0))
    (hz : ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop, (T - η) * N r ≤ Z r)
    (hy : ∀ᶠ r in atTop, Z r + d * J r ≤ Y r + err r * N r) :
    ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop, T + d * (J r / N r) - η ≤ Y r / N r := by
  intro η hη
  filter_upwards [hN, hz (η / 2) (half_pos hη), hy, herr.eventually_lt_const (half_pos hη)]
    with r hn hz' hy' he
  rw [le_div_iff₀ hn, sub_mul, add_mul, mul_assoc d, div_mul_cancel₀ _ hn.ne']
  linarith only [hz', hy', mul_le_mul_of_nonneg_right he.le hn.le]

/-- Transfer the ideal energy bound using the comparison of changes on a compact rate interval. -/
theorem compact_passage (N J Z Z₀ Y Y₀ B e f : ℝ → ℝ) (T δ k : ℝ)
    (hN : ∀ᶠ r in atTop, 0 < N r)
    (he : Tendsto e atTop (𝓝 0))
    (hf : Tendsto f atTop (𝓝 0))
    (hb : Tendsto (fun r => B r / N r) atTop (𝓝 0))
    (hz : ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop, (T - η) * N r ≤ Z r)
    (hz₀ : ∀ r, Z₀ r ≤ T * N r)
    (hy₀ : ∀ᶠ r in atTop, N r * T + δ * J r ≤ Y₀ r + N r * e r)
    (hy : ∀ r, |Y r - Y₀ r - (Z r - Z₀ r)| ≤ k * (J r + B r) + f r * N r) :
    ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop, T + (δ - k) * (J r / N r) - η ≤ Y r / N r := by
  refine passage N J Z Y (fun r => e r + f r + k * (B r / N r)) T (δ - k) hN ?_ hz ?_
  · simpa using (he.add hf).add (hb.const_mul k)
  · filter_upwards [hN, hy₀] with r hn hy₀'
    rw [add_mul, mul_assoc k, div_mul_cancel₀ _ hn.ne']
    linarith only [hy₀', hz₀ r, (abs_le.mp (hy r)).1]

/-- At large rates the short pairs pay for the defect, up to the boundary and count errors. -/
theorem large_passage (N J Z Y M B e Q : ℝ → ℝ) (T p k C : ℝ)
    (hp : 0 < p) (hC : 0 < C)
    (hN : ∀ᶠ r in atTop, 0 < N r)
    (he : Tendsto e atTop (𝓝 0))
    (hq : Tendsto (fun r => Q r / N r) atTop (𝓝 1))
    (hb : Tendsto (fun r => B r / N r) atTop (𝓝 0))
    (hz : ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop, (T - η) * N r ≤ Z r)
    (hm : ∀ᶠ r in atTop, J r ≤ C * M r + N r * e r)
    (hy : ∀ r, Z r + p * M r + (Q r - N r) ≤ Y r + k * (J r + B r)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop, T + (p / C - k) * (J r / N r) - η ≤ Y r / N r := by
  refine passage N J Z Y (fun r => p / C * e r + k * (B r / N r) + (1 - Q r / N r))
    T (p / C - k) hN ?_ hz ?_
  · simpa using ((he.const_mul (p / C)).add (hb.const_mul k)).add
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hq)
  · filter_upwards [hN, hm] with r hn hm'
    have hcost := mul_le_mul_of_nonneg_left hm' (div_pos hp hC).le
    rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hC.ne'] at hcost
    rw [add_mul, add_mul, mul_assoc k, div_mul_cancel₀ _ hn.ne',
      sub_mul (1 : ℝ), div_mul_cancel₀ _ hn.ne']
    linarith only [hcost, hy r]

end HalfGrid
