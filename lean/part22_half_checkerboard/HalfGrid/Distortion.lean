-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
public import HalfGrid.Taylor
public import HalfGrid.Gaussian
public import HalfGrid.Occupations
@[expose] public section
namespace HalfGrid

private theorem pair_length_gap {x y p q : E} {δ : ℝ}
    (hp : ‖p - x‖ ≤ δ) (hq : ‖q - y‖ ≤ δ) :
    |‖q - p‖ - ‖y - x‖| ≤ 2 * δ := by
  have h := dist_dist_dist_le q p y x
  rw [Real.dist_eq] at h
  simp only [dist_eq_norm] at h
  rw [two_mul]
  exact h.trans (add_le_add hq hp)

/-- The distortion of the map and the two endpoint errors add at the level of lengths. -/
private theorem moved_pair_length_gap {τ : ℝ} {F : E → E}
    (hF : ∀ x y : E, (1 - τ) * ‖x - y‖ ≤ ‖F x - F y‖ ∧ ‖F x - F y‖ ≤ (1 + τ) * ‖x - y‖)
    {x y p q : E} (hp : ‖p - F x‖ ≤ τ) (hq : ‖q - F y‖ ≤ τ) :
    |‖q - p‖ - ‖y - x‖| ≤ τ * (2 + ‖y - x‖) := by
  obtain ⟨hl, hu⟩ := abs_le.mp (pair_length_gap hp hq)
  obtain ⟨hl', hu'⟩ := hF y x
  exact abs_le.mpr ⟨by linarith only [hl, hl'], by linarith only [hu, hu']⟩

private theorem half_embed_sub_cell_le (x : G) :
    ‖(1 / 2 : ℝ) • embed x - embed (cellOf x)‖ ≤ 1 := by
  have h := congrArg embed (cellOf_add_labelOf x)
  rw [embed_add, embed_add, ← two_smul ℝ] at h
  rw [h, smul_add, smul_smul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
    one_smul, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith only [label_norm_le (labelOf x).property]

/-- A polynomial bound on the radial error gives a summable bound on the
Gaussian error, with one extra power for the count of pairs at each displacement. -/
private theorem gauss_pair_weight {l u C : ℝ} (hl : 0 < l) (hu : l ≤ u)
    (hC : 0 < C) (b : ℝ) (k : ℕ) :
    ∃ g : G → ℝ, (∀ v, 0 ≤ g v) ∧ Summable (fun v => (1 + ‖embed v‖) * g v) ∧
      ∀ a ∈ Set.Icc l u, ∀ (v : G) (σ : ℝ) (p q : E),
        ‖embed v‖ / 2 - b ≤ ‖p‖ → ‖embed v‖ / 2 - b ≤ ‖q‖ →
        |‖p‖ - ‖q‖| ≤ C * σ * (1 + ‖embed v‖) ^ k →
        |gauss a p - gauss a q| ≤ g v * σ := by
  obtain ⟨K, c, hK, hc, h⟩ := gauss_two_radii_compact_shift hl hu b
  refine ⟨fun v => K * C * ((1 + ‖embed v‖) ^ k * Real.exp (-c * ‖embed v‖ ^ 2)),
    fun _ => by positivity, ?_, ?_⟩
  · refine ((summable_gauss_poly c hc (k + 1)).mul_left (K * C)).congr fun v => ?_
    rw [pow_succ]
    ring
  · intro a ha v σ p q hp hq hgap
    refine (h a ha ‖embed v‖ ‖p‖ ‖q‖ (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) hp hq).trans ?_
    refine (mul_le_mul_of_nonneg_left hgap (by positivity :
      0 ≤ K * Real.exp (-c * ‖embed v‖ ^ 2))).trans_eq ?_
    ring

/-- On a compact rate interval, moving a pair of half-grid sites costs at most
the tolerance times a weight indexed by the displacement of their cells.
This includes two occurrences in the same cell. -/
theorem gauss_moved_pair_compact {l u : ℝ} (hl : 0 < l) (hu : l ≤ u) :
    ∃ g : G → ℝ, (∀ v, 0 ≤ g v) ∧ Summable (fun v => (1 + ‖embed v‖) * g v) ∧
      ∀ a ∈ Set.Icc l u, ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 100 → ∀ F : E → E,
        (∀ x y : E, (1 - τ) * ‖x - y‖ ≤ ‖F x - F y‖ ∧ ‖F x - F y‖ ≤ (1 + τ) * ‖x - y‖) →
        ∀ (x y : G) (p q : E),
          ‖p - F ((1 / 2 : ℝ) • embed x)‖ ≤ τ → ‖q - F ((1 / 2 : ℝ) • embed y)‖ ≤ τ →
          |gauss a (q - p) - gauss a ((1 / 2 : ℝ) • embed y - (1 / 2 : ℝ) • embed x)| ≤
            g (cellOf y - cellOf x) * τ := by
  obtain ⟨g, hg, hsum, h⟩ := gauss_pair_weight hl hu (by norm_num : (0 : ℝ) < 4) 2 1
  refine ⟨g, hg, hsum, ?_⟩
  intro a ha τ hτ hsmall F hF x y p q hp hq
  let R := ‖embed (cellOf y - cellOf x)‖
  let s := ‖(1 / 2 : ℝ) • embed y - (1 / 2 : ℝ) • embed x‖
  have hR : 0 ≤ R := norm_nonneg _
  have hs : 0 ≤ s := norm_nonneg _
  have hcell : |s - R| ≤ 2 * 1 := by
    unfold R
    rw [embed_sub]
    exact pair_length_gap (half_embed_sub_cell_le x) (half_embed_sub_cell_le y)
  obtain ⟨hlower, hupper⟩ := abs_le.mp hcell
  have herr : |‖q - p‖ - s| ≤ τ * (2 + s) := moved_pair_length_gap hF hp hq
  refine h a ha (cellOf y - cellOf x) τ _ _ ?_ ?_ ?_
  · have hscale := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ 2 + s)
    linarith only [(abs_le.mp herr).1, hscale, hlower, hR]
  · linarith only [hlower, hR]
  · rw [pow_one, mul_comm 4 τ, mul_assoc]
    exact herr.trans (mul_le_mul_of_nonneg_left (by linarith only [hupper, hR]) hτ.le)

/-- A quadratic bound for the length error of a reference increment gives a
uniform Gaussian error estimate on every compact interval of positive rates. -/
theorem gauss_reference_pair_compact {l u C : ℝ} (hl : 0 < l) (hu : l ≤ u) (hC : 0 < C) :
    ∃ g : G → ℝ, (∀ v, 0 ≤ g v) ∧ Summable (fun v => (1 + ‖embed v‖) * g v) ∧
      ∀ a ∈ Set.Icc l u, ∀ (v : G) (σ : ℝ), 0 ≤ σ → ∀ p : E,
        ‖embed v‖ / 2 ≤ ‖p‖ → |‖p‖ - ‖embed v‖| ≤ C * σ * (1 + ‖embed v‖) ^ 2 →
        |gauss a p - gauss a (embed v)| ≤ g v * σ := by
  obtain ⟨g, hg, hsum, h⟩ := gauss_pair_weight hl hu hC 0 2
  refine ⟨g, hg, hsum, ?_⟩
  intro a ha v σ _hσ p hp hgap
  exact h a ha v σ p (embed v) (by rwa [sub_zero])
    (by rw [sub_zero]; exact half_le_self (norm_nonneg _)) hgap

/-- Collisions and pairs in the first three ideal shells retain a common
lower bound on their Gaussian contributions after motion. -/
theorem gauss_short_pair_lower {a τ : ℝ} (ha : 1 ≤ a) (hτ : 0 < τ) (hsmall : τ ≤ 1 / 1000)
    {F : E → E}
    (hF : ∀ x y : E, (1 - τ) * ‖x - y‖ ≤ ‖F x - F y‖ ∧ ‖F x - F y‖ ≤ (1 + τ) * ‖x - y‖)
    {x y : G} {p q : E}
    (hp : ‖p - F ((1 / 2 : ℝ) • embed x)‖ ≤ τ)
    (hq : ‖q - F ((1 / 2 : ℝ) • embed y)‖ ≤ τ)
    (hxy : ‖embed (y - x)‖ ^ 2 ≤ 6) :
    Real.exp (-1.56 * a) ≤ gauss a (q - p) := by
  have hideal : ‖(1 / 2 : ℝ) • embed y - (1 / 2 : ℝ) • embed x‖ ≤ 1.23 := by
    rw [← smul_sub, ← embed_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    apply (sq_le_sq₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 1.23)).mp
    linarith only [hxy]
  have hmoved : ‖q - p‖ ≤ 1.24 := by
    linarith only [(abs_le.mp (moved_pair_length_gap hF hp hq)).2, hideal,
      mul_le_mul_of_nonneg_left hideal hτ.le, hsmall]
  have hsq : ‖q - p‖ ^ 2 ≤ 1.56 :=
    (pow_le_pow_left₀ (norm_nonneg _) hmoved 2).trans (by norm_num)
  rw [gauss, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hsq (zero_le_one.trans ha)]

/-- For separated pairs, split the decay into a uniform exponential in the
rate and a summable Gaussian in the cell displacement. -/
theorem gauss_pair_large_upper {a : ℝ} (ha : 1 ≤ a) {v : G} {p : E}
    (hmin : 1.35 ≤ ‖p‖) (hv : ‖embed v‖ / 2 ≤ ‖p‖) :
    gauss a p ≤ Real.exp (-1.6 * a) * Real.exp (-(1 / 100 : ℝ) * ‖embed v‖ ^ 2) := by
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.35) hmin 2
  have hv' := pow_le_pow_left₀ (by positivity : 0 ≤ ‖embed v‖ / 2) hv 2
  rw [gauss, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hsq (zero_le_one.trans ha),
    mul_le_mul_of_nonneg_right ha (sq_nonneg ‖p‖), hv', ha]

end HalfGrid
