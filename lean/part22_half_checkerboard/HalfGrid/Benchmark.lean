-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
public import HalfGrid.LocalB
public import HalfGrid.Windows
@[expose] public section

namespace HalfGrid
noncomputable section
open Filter
open scoped Topology Classical

/-- Each occurrence contributes exactly one diagonal term to the full list energy. -/
theorem Config.finiteEnergy_eq_listEnergy_div_sub_one (X : Config) (a r : ℝ)
    (hw : (X.window r).Nonempty) :
    X.finiteEnergy a r = listEnergy a (X.window r) X.pos / (X.window r).card - 1 := by
  have hc : ((X.window r).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hw).ne'
  let K (i j : X.Site) := Real.exp (-a * ‖X.pos i - X.pos j‖ ^ 2)
  have hrow (i : X.Site) (hi : i ∈ X.window r) :
      (∑ j ∈ (X.window r).erase i, K i j) = (∑ j ∈ X.window r, K i j) - 1 := by
    rw [Finset.sum_erase_eq_sub hi]
    simp [K]
  rw [Config.finiteEnergy, ← div_eq_inv_mul, Finset.sum_congr rfl hrow,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_div, div_self hc,
    listEnergy, Finset.sum_comm (s := X.window r) (t := X.window r)]

/-- Checkerboard windows in root coordinates. -/
abbrev checkerboardBall (r : ℝ) : Finset G := checkerboard.window r

theorem mem_checkerboardBall {d : G} {r : ℝ} :
    d ∈ checkerboardBall r ↔ ‖embed d‖ < r :=
  Config.mem_window (X := checkerboard)

/-- A fixed translation can leave a checkerboard ball only from its outer strip. -/
theorem checkerboard_boundary_tendsto (v : G) :
    Tendsto (fun r => (((checkerboardBall r).filter fun d =>
      d + v ∉ checkerboardBall r).card : ℝ) / (checkerboardBall r).card)
      atTop (𝓝 0) := by
  refine strip_subset_div_tendsto (A := checkerboardBall)
    checkerboard_density checkerboard.window_mono (norm_nonneg (embed v)) ?_
    checkerboard_density (by norm_num)
  intro r d hd
  obtain ⟨hd, hv⟩ := Finset.mem_filter.mp hd
  refine Finset.mem_sdiff.mpr ⟨hd, fun hi => hv (mem_checkerboardBall.mpr ?_)⟩
  rw [embed_add]
  exact (norm_add_le _ _).trans_lt (lt_sub_iff_add_lt.mp (mem_checkerboardBall.mp hi))

/-- The normalized ordered energy of distinct sites converges along all ball radii. -/
theorem tendsto_checkerboard_finiteEnergy (a : ℝ) (ha : 0 < a) :
    Tendsto (checkerboard.finiteEnergy a) atTop (𝓝 (theta a - 1)) := by
  have ht := tendsto_listEnergy_embed a ha checkerboardBall checkerboard_density
    checkerboard_boundary_tendsto
  refine (ht.sub_const 1).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  refine (checkerboard.finiteEnergy_eq_listEnergy_div_sub_one a r ?_).symm
  exact ⟨(0 : G), mem_checkerboardBall.mpr (by simpa using hr)⟩

/-- The undeformed checkerboard attains the Gaussian energy benchmark. -/
theorem checkerboard_energy (a : ℝ) (ha : 0 < a) :
    checkerboard.energy a = ENNReal.ofReal (theta a - 1) :=
  (ENNReal.tendsto_ofReal (tendsto_checkerboard_finiteEnergy a ha)).liminf_eq

end
end HalfGrid
