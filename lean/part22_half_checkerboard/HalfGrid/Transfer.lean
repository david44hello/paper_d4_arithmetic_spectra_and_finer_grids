-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
public import HalfGrid.Config
public import HalfGrid.Gaussian
public import HalfGrid.Periodic
@[expose] public section

namespace HalfGrid
noncomputable section
open Filter
open scoped Classical Topology ENNReal

/-- Irregular occurrences in the window, counted with multiplicity. -/
def badCount (X : Config) (ε r : ℝ) : ℝ :=
  ((X.window r).filter fun i => ¬ Regular ε X i).card

/-- Restore discarded occurrences by positivity. The full diagonal contributes
one per occurrence, even when several occurrences have the same position. -/
theorem restore_window (X : Config) (a r : ℝ) (Y : Finset X.Site)
    (hY : Y ⊆ X.window r) (hw : 0 < ((X.window r).card : ℝ)) :
    (∑ i ∈ Y, ∑ j ∈ Y, Real.exp (-a * ‖X.pos j - X.pos i‖ ^ 2)) /
      (X.window r).card ≤ X.finiteEnergy a r + 1 := by
  let K (i j : X.Site) := Real.exp (-a * ‖X.pos i - X.pos j‖ ^ 2)
  have hdiag : (∑ i ∈ X.window r, ∑ j ∈ X.window r, K i j) =
      (∑ i ∈ X.window r, ∑ j ∈ (X.window r).erase i, K i j) + (X.window r).card := by
    calc
      _ = ∑ i ∈ X.window r, ((∑ j ∈ (X.window r).erase i, K i j) + K i i) :=
        Finset.sum_congr rfl fun i hi => (Finset.sum_erase_add _ (K i) hi).symm
      _ = _ := by simp [Finset.sum_add_distrib, K]
  rw [Finset.sum_comm (s := Y) (t := Y)]
  calc
    _ ≤ (∑ i ∈ X.window r, ∑ j ∈ X.window r, K i j) / (X.window r).card := by
      apply div_le_div_of_nonneg_right _ hw.le
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hY fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
      exact Finset.sum_le_sum fun _ _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hY fun _ _ _ => (Real.exp_pos _).le
    _ = _ := by
      rw [hdiag, add_div, div_self hw.ne', div_eq_inv_mul]
      rfl

/-- Normalize a lower bound for the retained list by the full window count.
Only the constant term needs convergence of the ratio to one. For the
nonnegative defect it suffices that the ratio eventually exceeds one half. -/
theorem restore_normalize (X : Config) (a : ℝ) (Y : ℝ → Finset X.Site)
    (hY : ∀ᶠ r in atTop, Y r ⊆ X.window r) (N : ℝ → ℝ)
    (hN : ∀ᶠ r in atTop, 0 < N r)
    (hratio : Tendsto (fun r => N r / (X.window r).card) atTop (𝓝 1))
    (J : ℝ → ℝ) (hj : ∀ r, 0 ≤ J r) (c : ℝ) (hc : 0 < c)
    (he : ∀ δ : ℝ, 0 < δ → ∀ᶠ r in atTop,
      (theta a + c * J r - δ) * N r ≤
        ∑ i ∈ Y r, ∑ j ∈ Y r, Real.exp (-a * ‖X.pos j - X.pos i‖ ^ 2)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ r in atTop,
      theta a - 1 + c / 2 * J r - δ ≤ X.finiteEnergy a r := by
  intro δ hδ
  have ht := hratio.const_mul (theta a - δ / 2)
  rw [mul_one] at ht
  have hl : theta a - δ < theta a - δ / 2 := by linarith
  filter_upwards [hY, hN, hratio.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)),
    ht.eventually (lt_mem_nhds hl), he _ (half_pos hδ)] with r hy hn hq ht' he'
  have hw := (div_pos_iff_of_pos_left hn).mp ((by norm_num : (0 : ℝ) < 1 / 2).trans hq)
  have hbound := (div_le_div_of_nonneg_right he' hw.le).trans (restore_window X a r _ hy hw)
  rw [mul_div_assoc] at hbound
  have hcJ := mul_le_mul_of_nonneg_left hq.le (mul_nonneg hc.le (hj r))
  linarith only [ht', hcJ, hbound]

/-- The comparison passes to the extended lower limit even for infinite energy.
In the equality case, the same sequence of radii makes both the defect and the
proportion of irregular occurrences tend to zero. -/
theorem transfer (X : Config) (hX : X.HasDensity (1 / 2)) (a ε : ℝ) (ha : 0 < a)
    (hB : PeriodicB ε) (J : ℝ → ℝ) (hj : ∀ r, 0 ≤ J r)
    (c C : ℝ) (hc : 0 < c)
    (he : ∀ δ : ℝ, 0 < δ → ∀ᶠ r in atTop,
      theta a - 1 + c * J r - δ ≤ X.finiteEnergy a r)
    (hir : ∀ δ : ℝ, 0 < δ → ∀ᶠ r in atTop,
      badCount X ε r / (X.window r).card ≤ C * J r + δ) :
    Conclusion X a := by
  constructor
  · by_cases ht : X.energy a = ∞
    · rw [ht]
      exact le_top
    rw [ENNReal.ofReal_le_iff_le_toReal ht]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    rw [← sub_le_iff_le_add, ← ENNReal.ofReal_le_iff_le_toReal ht]
    apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [he δ hδ] with r hr
    exact ENNReal.ofReal_le_ofReal
      (by linarith only [hr, mul_nonneg hc.le (hj r)])
  intro hp heq
  refine hB a ha X hX hp ?_ heq
  have hθ : 0 ≤ theta a - 1 := by
    apply sub_nonneg.mpr
    simpa [theta] using (summable_gauss a ha).le_tsum 0 (fun _ _ => (Real.exp_pos _).le)
  obtain ⟨R, hlim, hR⟩ := exists_seq_tendsto_liminf (f := atTop)
    (u := fun r : ℝ => ENNReal.ofReal (X.finiteEnergy a r))
  unfold Config.energy at heq
  rw [heq] at hlim
  have hJ : Tendsto (fun k => J (R k)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun _ hb => Eventually.of_forall fun _ => hb.trans_le (hj _), ?_⟩
    intro b hb
    have hδ := half_pos (mul_pos hc hb)
    have hlt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hθ).2 (lt_add_of_pos_right _ hδ)
    filter_upwards [hR.eventually (he _ hδ), hlim.eventually (gt_mem_nhds hlt)] with k hk hu
    have hu' := (ENNReal.ofReal_lt_ofReal_iff'.mp hu).1
    apply (mul_lt_mul_iff_right₀ hc).mp
    linarith only [hk, hu']
  apply periodic_regular X hp ε R hR
  change Tendsto (fun k => badCount X ε (R k) / (X.window (R k)).card) atTop (𝓝 0)
  have hC := hJ.const_mul C
  rw [mul_zero] at hC
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact Eventually.of_forall fun k => hb.trans_le (by unfold badCount; positivity)
  · intro b hb
    filter_upwards [hR.eventually (hir _ (half_pos hb)),
      hC.eventually (gt_mem_nhds (half_pos hb))] with k hk hu
    linarith only [hk, hu]

end
end HalfGrid
