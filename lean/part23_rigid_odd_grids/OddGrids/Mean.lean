-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Base
public import OddGrids.OrbitData

@[expose] public section
noncomputable section
namespace OddGrids
open Filter FourierTransform
open scoped SchwartzMap Topology ContDiff Classical

/-! ## Box means at a unit Fourier gap -/

-- Twice every dual coordinate is integral, so the half-unit ball suffices.
private lemma dual_small {x : E4} (hx : x ∈ P4) (h : ‖x‖ < 1 / 2) : x = 0 := by
  ext i
  obtain ⟨z, hz⟩ : ∃ z : ℤ, 2 * x i = (z : ℝ) := by
    rcases hx with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact ⟨2 * u i, by simp [hu]⟩
    · refine ⟨2 * u i + 1, ?_⟩
      rw [hu]
      push_cast
      ring
  have hzi : |(z : ℝ)| < 1 := by
    rw [← hz, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.norm_eq_abs]
    linarith [PiLp.norm_apply_le x i]
  have he : z = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hzi)
  rw [he, Int.cast_zero] at hz
  change x i = 0
  linarith

private lemma origin_test {s : ℝ} (hs : 0 < s) :
    ∃ f : 𝓢(E4, ℂ), HasCompactSupport f ∧ tsupport f ⊆ Metric.ball (0 : E4) 1 ∧
      f 0 = 1 ∧ (∑' w : P4, f (s⁻¹ • w.val)) = 1 := by
  let r := min 1 s⁻¹ / 4
  have hr : 0 < r := by unfold r; positivity
  let b : ContDiffBump (0 : E4) := ⟨r / 2, r, by positivity, by linarith⟩
  let F := Complex.ofReal ∘ b
  have hF : HasCompactSupport F := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hC : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hS : tsupport F ⊆ Metric.closedBall 0 r :=
    (tsupport_comp_subset Complex.ofReal_zero _).trans b.tsupport_eq.subset
  have h0 : F 0 = 1 := by
    change Complex.ofReal (b 0) = _
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), Complex.ofReal_one]
  refine ⟨hF.toSchwartzMap hC, hF, hS.trans ?_, h0, ?_⟩
  · exact Metric.closedBall_subset_ball (by unfold r; linarith [min_le_left (1 : ℝ) s⁻¹])
  · let z : P4 := ⟨0, Or.inl ⟨fun _ => 0, by simp⟩⟩
    change (∑' w : P4, F (s⁻¹ • w.val)) = 1
    rw [tsum_eq_single z]
    · simpa [z] using h0
    intro w hw
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hm := Metric.mem_closedBall.mp (hS h)
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)] at hm
    apply hw
    apply Subtype.ext
    apply dual_small w.property
    apply lt_of_mul_lt_mul_left _ (inv_pos.mpr hs).le
    unfold r at hm
    linarith [min_le_right (1 : ℝ) s⁻¹, inv_pos.mpr hs]

-- The same real kernel tests every lattice translate and the full comb.
private lemma mean_kernel (tw : TwistedComb) {s : ℝ} (hs : 0 < s) {a : E4 → ℝ}
    (hgap : ArrayGap s a) :
    ∃ K : D4 → ℝ, HasSum K (1 / (2 * s^4)) ∧
      ∀ u ∈ D4, HasSum (fun v : D4 => a (u + v.val) * K v) (1 / 2) := by
  obtain ⟨f, hc, hf, h0, hd⟩ := origin_test hs
  refine ⟨fun v => ((𝓕 f) (s • v.val)).re, ?_, ?_⟩
  · have h : HasSum (fun v : D4 => (𝓕 f) (s • v.val)) ((1 / (2 * s^4) : ℝ) : ℂ) := by
      simpa [combPhase, hd] using tw s hs 0 f
    exact Complex.hasSum_re h
  · intro u hu
    have h : HasSum (fun v : D4 => (a (u + v.val) : ℂ) * (𝓕 f) (s • v.val))
        ((1 / 2 : ℝ) : ℂ) := by
      simpa [h0] using hgap u hu f hc hf
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using Complex.hasSum_re h

private lemma mean_average {a : E4 → ℝ} {K : D4 → ℝ}
    (ht : ∀ u ∈ D4, HasSum (fun v : D4 => a (u + v.val) * K v) (1 / 2)) (n : ℕ) :
    HasSum (fun v : D4 => empirical (fejerBox n) (fun u => a (u + v.val)) * K v) (1 / 2) := by
  have hc : ((fejerBox n).card : ℝ) ≠ 0 := by
    exact_mod_cast (fejerBox_nonempty n).card_pos.ne'
  have h := hasSum_sum (s := fejerBox n)
    (f := fun u (v : D4) => a (u + v.val) * K v) (a := fun _ => (1 / 2 : ℝ))
    (fun u hu => ht u (mem_fejerBox.mp hu).1)
  have hm := h.mul_left ((fejerBox n).card : ℝ)⁻¹
  rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hc] at hm
  simpa only [empirical, mul_assoc, Finset.sum_mul] using hm

private lemma mean_diff_bound {a : E4 → ℝ} (ha : ∀ v ∈ D4, a v = 0 ∨ a v = 1)
    (n : ℕ) (v : D4) :
    |empirical (fejerBox n) (fun u => a (u + v.val)) - empirical (fejerBox n) a| ≤ 1 := by
  have hc : (0 : ℝ) < (fejerBox n).card := by
    exact_mod_cast (fejerBox_nonempty n).card_pos
  rw [empirical, empirical, ← mul_sub, ← Finset.sum_sub_distrib, ← div_eq_inv_mul,
    abs_div, abs_of_pos hc, div_le_iff₀ hc, one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (u : E4) (hu : u ∈ fejerBox n) : |a (u + v.val) - a u| ≤ 1 := by
    have hD := (mem_fejerBox.mp hu).1
    have huv : u + v.val ∈ D4 := by
      obtain ⟨z, hz, ez⟩ := hD
      obtain ⟨w, hw, ew⟩ := v.property
      exact ⟨z + w, by simp [hz, hw], by simpa [Finset.sum_add_distrib] using ez.add ew⟩
    rcases ha _ huv with h₁ | h₁ <;> rcases ha _ hD with h₂ | h₂ <;> norm_num [h₁, h₂]
  simpa using Finset.sum_le_sum h

/-- The unit gap determines the mean occupation on expanding lattice balls
at any positive grid spacing. -/
theorem gap_mean (tw : TwistedComb) {s : ℝ} (hs : 0 < s) (a : E4 → ℝ)
    (ha : ∀ v ∈ D4, a v = 0 ∨ a v = 1) (hgap : ArrayGap s a) :
    Tendsto (fun n => empirical (fejerBox n) a) atTop (𝓝 (s^4)) := by
  obtain ⟨K, hK, ht⟩ := mean_kernel tw hs hgap
  -- Each fixed shift has vanishing effect, and binarity bounds its cost by |K v|.
  let err (n : ℕ) (v : D4) :=
    (empirical (fejerBox n) (fun u => a (u + v.val)) - empirical (fejerBox n) a) * K v
  have hpt (v : D4) : Tendsto (fun n => err n v) atTop (𝓝 0) := by
    have h := tendsto_fejerBox_shift v.property (fun _ => a) (by
      intro _ u hu
      rcases ha u hu with h | h <;> simp [h])
    simpa only [err, empirical, ← mul_sub, div_eq_inv_mul, zero_mul] using h.mul_const (K v)
  have hb : ∀ᶠ n in atTop, ∀ v : D4, ‖err n v‖ ≤ |K v| := by
    refine Eventually.of_forall fun n v => ?_
    unfold err
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (mean_diff_bound ha n v)
  have hlim := tendsto_tsum_of_dominated_convergence (f := err) (g := fun _ => (0 : ℝ))
    hK.summable.abs hpt hb
  -- Subtract the unshifted mean times the full comb from the averaged gap.
  have he (n : ℕ) : (∑' v, err n v) = 1 / 2 - empirical (fejerBox n) a * (1 / (2 * s^4)) := by
    simpa only [err, sub_mul] using
      ((mean_average ht n).sub (hK.mul_left (empirical (fejerBox n) a))).tsum_eq
  simp only [he, tsum_zero] at hlim
  have hne : (1 / (2 * s^4) : ℝ) ≠ 0 := by positivity
  have hscale : (1 / 2 : ℝ) / (1 / (2 * s^4)) = s^4 := by
    rw [one_div (2 * s^4), div_inv_eq_mul]
    ring
  have h := (hlim.const_sub (1 / 2 : ℝ)).div_const (1 / (2 * s^4))
  rw [sub_zero, hscale] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  rw [sub_sub_cancel, mul_div_cancel_right₀ _ hne]

end OddGrids
