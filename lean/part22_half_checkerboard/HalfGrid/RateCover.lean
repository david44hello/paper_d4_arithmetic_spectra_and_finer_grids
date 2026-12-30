-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
@[expose] public section

namespace HalfGrid

/-- Each center spends at most half its gain on the distance penalty.
A finite subcover gives a uniform positive remainder without any regularity of `g`. -/
theorem uniform_gain (l u B : ℝ) (hl : 0 < l) (hu : l ≤ u) (hb : 0 < B)
    (g : ℝ → ℝ) (hg : ∀ b ∈ Set.Icc l u, 0 < g b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Set.Icc l u, ∃ b ∈ Set.Icc l u, δ + B * |a - b| ≤ g b := by
  have hB : 0 < 2 * B := mul_pos zero_lt_two hb
  obtain ⟨s, hs, hcover⟩ := (isCompact_Icc (a := l) (b := u)).elim_nhds_subcover
    (fun b => Metric.ball b (g b / (2 * B)))
    (fun b h => Metric.ball_mem_nhds b (div_pos (hg b h) hB))
  obtain ⟨b₀, hb₀, _⟩ := Set.mem_iUnion₂.mp (hcover (Set.left_mem_Icc.mpr hu))
  obtain ⟨c, hc, hmin⟩ := s.exists_min_image g ⟨b₀, hb₀⟩
  refine ⟨min l (g c / 2), lt_min hl (half_pos (hg c (hs c hc))), ?_⟩
  intro a ha
  obtain ⟨b, hbs, hab⟩ := Set.mem_iUnion₂.mp (hcover ha)
  refine ⟨b, hs b hbs, ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ hB] at hab
  linarith only [hab, hmin b hbs, min_le_right l (g c / 2)]

/-- A summable real coefficient sequence defines a continuous cosine series on the torus. -/
theorem kernel_continuous (b : G → ℝ) (hb : Summable b) :
    Continuous (fun t : Tor => ∑' v : G, b v * (UnitAddTorus.mFourier v t).re) := by
  refine continuous_tsum (f := fun v t => b v * (UnitAddTorus.mFourier v t).re) ?_ hb.abs ?_
  · intro v
    exact continuous_const.mul (Complex.continuous_re.comp (UnitAddTorus.mFourier v).continuous)
  · intro v t
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    exact (Complex.abs_re_le_norm _).trans
      (((UnitAddTorus.mFourier v).norm_coe_le_norm t).trans_eq UnitAddTorus.mFourier_norm)

end HalfGrid
