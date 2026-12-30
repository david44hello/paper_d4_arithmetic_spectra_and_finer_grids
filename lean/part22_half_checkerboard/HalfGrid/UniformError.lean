-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Uniform
@[expose] public section
namespace HalfGrid
noncomputable section
open Filter
open scoped Topology

private theorem theta_cont {a : ℝ} (ha : 0 < a) : ContinuousAt theta a := by
  have hc : ContinuousOn theta (Set.Ici (a / 2)) := by
    refine continuousOn_tsum (f := fun v : G => fun x : ℝ =>
      Real.exp (-x * ‖embed v‖^2)) (fun v => by fun_prop) (summable_gauss _ (half_pos ha)) ?_
    intro v x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hx) (sq_nonneg _))
  exact hc.continuousAt (Ici_mem_nhds (half_lt_self ha))

private theorem decreasing_ideal (m : G → ℕ) (hf : FS (countR m)) {a b : ℝ} (hab : a ≤ b) :
    form (siteKernel b) (countR m) ≤ form (siteKernel a) (countR m) := by
  have he (c : ℝ) : form (siteKernel c) (countR m) =
      ∑ x ∈ hf.toFinset, ∑ y ∈ hf.toFinset, countR m x * countR m y * siteKernel c (y-x) :=
    (kernel_physical_sum _ _ (by rw [hf.coe_toFinset]) _).symm
  rw [he, he]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg (Nat.cast_nonneg (m x)) (Nat.cast_nonneg (m y)))
  exact mul_le_mul_of_nonneg_right (neg_le_neg (div_le_div_of_nonneg_right hab (by norm_num)))
    (sq_nonneg _)

/-- Uniform form of (1). For every relative error budget, a single radius
threshold works for all rates in the compact interval on the given windows. -/
theorem compact_defect_uniform (p : PointwiseInput) (l u : ℝ) (hl : 0 < l) (hu : l ≤ u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D n, Admissible D n → ∀ η : ℝ, 0 < η →
      ∀ᶠ r in atTop, ∀ a ∈ Set.Icc l u,
        size (D r) * theta a + δ * J (D r) (n r) ≤
          form (siteKernel a) (countR (n r)) + size (D r) * η := by
  obtain ⟨δ, hδ, h⟩ := compact_defect p l (u+1) hl (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro D n hd η hη
  let P (s : Set ℝ) := ∀ᶠ r in atTop, ∀ a ∈ s,
    size (D r) * theta a + δ * J (D r) (n r) ≤
      form (siteKernel a) (countR (n r)) + size (D r) * η
  refine isCompact_Icc.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ _ ha => (Set.notMem_empty _ ha).elim
  · intro s t hst ht
    exact ht.mono fun _ hr a ha => hr a (hst ha)
  · intro s t hs ht
    exact (hs.and ht).mono fun _ hr a ha => ha.elim (hr.1 a) (hr.2 a)
  · intro a ha
    obtain ⟨ρ,hρ,hcont⟩ := Metric.continuousAt_iff.mp (theta_cont (hl.trans_le ha.1))
      (η/4) (by positivity)
    let b := a + min (ρ/2) (1/2)
    have h1 : a < b := lt_add_of_pos_right _ (by positivity)
    have h2 : dist b a < ρ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h1)]
      dsimp [b]
      linarith [min_le_left (ρ/2) (1/2)]
    have hb : b ∈ Set.Icc l (u+1) := by
      refine ⟨ha.1.trans h1.le, ?_⟩
      dsimp [b]
      linarith [ha.2, min_le_right (ρ/2) (1/2)]
    obtain ⟨e,he,hy⟩ := h b hb D n hd
    refine ⟨Metric.ball a ρ ∩ Set.Iio b,
      mem_nhdsWithin_of_mem_nhds (inter_mem (Metric.ball_mem_nhds _ hρ) (gt_mem_nhds h1)), ?_⟩
    filter_upwards [hd.pos, hy, he.eventually (gt_mem_nhds (half_pos hη))] with r hr hyr her
    intro c hc
    have hc' := hcont (Metric.mem_ball.mp hc.1)
    have hb' := hcont h2
    rw [Real.dist_eq, abs_lt] at hc' hb'
    have hgap : theta c + e r ≤ theta b + η := by linarith
    have hcost := decreasing_ideal (n r) (hd.fs r) (show c ≤ b from le_of_lt hc.2)
    linarith only [hyr, hcost, mul_le_mul_of_nonneg_left hgap hr.le]

end
end HalfGrid
