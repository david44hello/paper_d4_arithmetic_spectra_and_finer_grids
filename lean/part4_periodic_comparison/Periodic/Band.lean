-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.GapData
public import Periodic.OneBall

@[expose] public section
noncomputable section
namespace Periodic

open MeasureTheory
open scoped Real RealInnerProductSpace FourierTransform

namespace Cloud

/-- The two Fourier tests for spectral exclusion, independent of the cloud. -/
def SpectralTestInput : Prop :=
  ∀ w : E4, 0 < ‖w‖ → ‖w‖ < 1 / 2 → ∀ o : E4,
    ∃ (g : SchwartzMap E4 ℝ) (f : SchwartzMap E4 ℂ),
      (∀ x, 0 ≤ g x) ∧ (∫ x, g x) = 1 ∧
      GapTest (g.postcompCLM Complex.ofRealCLM) ∧ GapTest f ∧
      (∫ x, f x) = 0 ∧
      ∀ x, f x = (g x : ℂ) *
        Complex.exp (Complex.ofReal (2 * π * dot2 w (x - o)) * Complex.I)

private theorem spectral_cos_pos {s : ℝ} (hs : Near 0.24 s) :
    0 < Real.cos (2 * π * s) := by
  obtain ⟨n, hn⟩ := hs
  have ht : |2 * π * (s - n)| < π / 2 := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    refine (mul_le_mul_of_nonneg_left hn Real.two_pi_pos.le).trans_lt ?_
    linarith only [Real.pi_pos]
  rw [← Real.cos_sub_int_mul_two_pi (2 * π * s) n,
    mul_comm (n : ℝ) (2 * π), ← mul_sub]
  exact Real.cos_pos_of_mem_Ioo (abs_lt.mp ht)

/-- At the unit gap, for 0 < ‖w‖ < 1/2, some doubled phase misses by more
than 0.24 cycles, for any origin and with the specified test input. -/
theorem spectral_exclusion (X : Cloud) (hgap : X.UnitGap)
    (h : SpectralTestInput) (o : E4) :
    ∀ w : E4, 0 < ‖w‖ → ‖w‖ < 1 / 2 →
      ∃ t ∈ Set.range (fun i => X.pos i - o), ¬ Near 0.24 (dot2 w t) := by
  intro w hw hw'
  obtain ⟨g, f, hg, hg1, hgt, hft, hf0, hmod⟩ := h w hw hw' o
  have hs := X.gap_hasSum hgap _ hgt
  change HasSum (fun i => (g (X.pos i) : ℂ))
    ((rho : ℂ) * (∫ x, (g x : ℂ))) at hs
  rw [integral_complex_ofReal, hg1, Complex.ofReal_one, mul_one] at hs
  have hsg : HasSum (fun i => g (X.pos i)) rho :=
    Complex.hasSum_ofReal.mp hs
  obtain ⟨i, hi⟩ : ∃ i, 0 < g (X.pos i) := by
    by_contra! hn
    have hρ : rho ≤ 0 := hasSum_le hn hsg hasSum_zero
    norm_num [rho] at hρ
  have hsf := Complex.hasSum_re (X.gap_hasSum hgap f hft)
  rw [hf0, mul_zero, Complex.zero_re] at hsf
  simp only [hmod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at hsf
  by_contra! hn
  have hc (j : X.ι) :
      0 < Real.cos (2 * π * dot2 w (X.pos j - o)) :=
    spectral_cos_pos (hn _ ⟨j, rfl⟩)
  exact (mul_pos hi (hc i)).not_ge
    (le_hasSum hsf i fun j _ => mul_nonneg (hg _) (hc j).le)

/-! Construction of the Fourier tests by modulation and Plancherel. -/

private def modulate (g : SchwartzMap E4 ℂ) (v : E4) :
    SchwartzMap E4 ℂ :=
  𝓕⁻ ((𝓕 g).compSubConstCLM ℂ v)

private theorem fourier_modulate (g : SchwartzMap E4 ℂ) (v ξ : E4) :
    𝓕 (modulate g v) ξ = 𝓕 g (ξ - v) := by
  rw [modulate, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.compSubConstCLM_apply]

private theorem modulate_apply (g : SchwartzMap E4 ℂ) (v x : E4) :
    modulate g v x =
      Complex.exp (Complex.ofReal (2 * π * ⟪v, x⟫) * Complex.I) • g x := by
  have aux (k : SchwartzMap E4 ℂ) :
      𝓕⁻ (k.compSubConstCLM ℂ v) x =
        Complex.exp (Complex.ofReal (2 * π * ⟪v, x⟫) * Complex.I) • 𝓕⁻ k x := by
    simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    rw [← integral_smul, ← integral_add_right_eq_self _ v]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right,
      inner_add_left, add_comm ⟪y, x⟫, mul_add, Complex.ofReal_add,
      add_mul, Complex.exp_add, smul_smul]
  simpa only [modulate, FourierTransform.fourierInv_fourier_eq] using aux (𝓕 g)

/-- The transform of a squared modulus is a frequency autocorrelation. -/
private theorem fourier_scaled_norm_sq (q : SchwartzMap E4 ℂ)
    (a : ℝ) (ξ : E4) :
    𝓕 (fun x : E4 => Complex.ofReal (a * ‖q x‖ ^ 2)) ξ =
      (a : ℂ) * (∫ y, inner ℂ (𝓕 q y) (𝓕 q (y + ξ))) := by
  have hp := SchwartzMap.integral_inner_fourier_fourier q (modulate q (-ξ))
  simp only [fourier_modulate, sub_neg_eq_add] at hp
  rw [hp, Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have he : 2 * π * ⟪-ξ, x⟫ = -2 * π * ⟪x, ξ⟫ := by
    rw [inner_neg_left, real_inner_comm x ξ]
    ring
  dsimp only
  rw [modulate_apply, he, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul a,
    Complex.ofReal_pow, smul_eq_mul]
  exact mul_left_comm _ _ _

/-- AA §2. A nonnegative Schwartz probability with arbitrarily small
Fourier support, obtained from a smooth bump of half the bandwidth. -/
theorem exists_spectral_kernel (r : ℝ) (hr : 0 < r) :
    ∃ g : SchwartzMap E4 ℝ, (∀ x, 0 ≤ g x) ∧ (∫ x, g x) = 1 ∧
      ∀ ξ : E4, r ≤ ‖ξ‖ →
        𝓕 (g.postcompCLM Complex.ofRealCLM) ξ = 0 := by
  obtain ⟨u, hu, huc, hud, -, hu0⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤)
      (Metric.ball_mem_nhds (0 : E4) (half_pos hr))
  let ψ := (huc.toSchwartzMap hud).postcompCLM Complex.ofRealCLM
  let q : SchwartzMap E4 ℂ := 𝓕⁻ ψ
  have hq : 𝓕 q = ψ := FourierTransform.fourier_fourierInv_eq ψ
  have hcut (y : E4) (hy : r / 2 ≤ ‖y‖) : 𝓕 q y = 0 := by
    rw [hq]
    change (u y : ℂ) = 0
    rw [Complex.ofReal_eq_zero]
    apply image_eq_zero_of_notMem_tsupport
    intro hy'
    have hb := hu hy'
    rw [Metric.mem_ball, dist_zero_right] at hb
    exact hy.not_gt hb
  let A : ℝ := ∫ x, ‖q x‖ ^ 2
  have hA : 0 < A := by
    unfold A
    rw [← SchwartzMap.integral_norm_sq_fourier q, hq]
    refine integral_pos_of_integrable_nonneg_ne_zero
      (f := fun x => ‖ψ x‖ ^ 2) (x := (0 : E4))
      (by fun_prop) (ψ.memLp 2 (by norm_num) volume).norm.integrable_sq
      (fun x => sq_nonneg _) ?_
    change ‖(u 0 : ℂ)‖ ^ 2 ≠ 0
    simp [hu0]
  let K : SchwartzMap E4 ℝ := SchwartzMap.pairing (innerSL ℝ) q q
  let g := A⁻¹ • K
  have hg (x : E4) : g x = A⁻¹ * ‖q x‖ ^ 2 := by
    change A⁻¹ * ⟪q x, q x⟫ = _
    rw [real_inner_self_eq_norm_sq]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x
    rw [hg]
    exact mul_nonneg (inv_nonneg.mpr hA.le) (sq_nonneg _)
  · simp_rw [hg]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hA.ne'
  · intro ξ hξ
    have hz (y : E4) : inner ℂ (𝓕 q y) (𝓕 q (y + ξ)) = 0 := by
      rcases le_total (r / 2) ‖y‖ with hy | hy
      · rw [hcut y hy, inner_zero_left]
      have ht := norm_sub_le (y + ξ) y
      rw [add_sub_cancel_left] at ht
      rw [hcut (y + ξ) (by linarith only [hξ, hy, ht]), inner_zero_right]
    change 𝓕 (fun x : E4 => Complex.ofReal (g x)) ξ = 0
    simp_rw [hg]
    rw [fourier_scaled_norm_sq]
    simp only [hz, integral_zero, mul_zero]

theorem gapTest_of_vanish {f : SchwartzMap E4 ℂ} {r : ℝ}
    (hr : r < 1) (hf : ∀ ξ : E4, r ≤ ‖ξ‖ → 𝓕 f ξ = 0) :
    GapTest f := by
  have hs : tsupport (𝓕 (f : E4 → ℂ)) ⊆ Metric.closedBall (0 : E4) r := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro ξ hξ
    change 𝓕 f ξ ≠ 0 at hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun h => hξ (hf ξ h.le)
  exact ⟨(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (Metric.closedBall_subset_ball hr)⟩

/-- Both tests exist because a sufficiently small frequency ball about
`2 • w` lies inside the unit ball and avoids the origin. -/
theorem spectral_test_input : SpectralTestInput := by
  intro w hw hw' o
  let v := (2 : ℝ) • w
  have hv : ‖v‖ = 2 * ‖w‖ := by
    simp only [v, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hv0 : 0 < ‖v‖ := by linarith only [hv, hw]
  have hv1 : ‖v‖ < 1 := by linarith only [hv, hw']
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hv0 (sub_pos.mpr hv1))
  obtain ⟨hsmall, hinside⟩ := lt_min_iff.mp hr'
  obtain ⟨g, hg, hg1, hs⟩ := exists_spectral_kernel r hr
  let G := g.postcompCLM Complex.ofRealCLM
  change ∀ ξ : E4, r ≤ ‖ξ‖ → 𝓕 G ξ = 0 at hs
  let c := Complex.exp (-(Complex.ofReal (2 * π * dot2 w o) * Complex.I))
  let f := c • modulate G v
  have hf (ξ : E4) : 𝓕 f ξ = c * 𝓕 G (ξ - v) := by
    simp only [f, FourierTransform.fourier_smul, smul_apply,
      fourier_modulate, smul_eq_mul]
  refine ⟨g, f, hg, hg1, gapTest_of_vanish (hsmall.trans hv1) hs,
    ?_, ?_, ?_⟩
  · apply gapTest_of_vanish (r := r + ‖v‖) (by linarith only [hinside])
    intro ξ hξ
    rw [hf, hs (ξ - v) (by linarith only [hξ, norm_sub_norm_le ξ v]), mul_zero]
  · have h0 := hf 0
    rw [zero_sub, hs (-v) (by simpa only [norm_neg] using hsmall.le),
      mul_zero, SchwartzMap.fourier_coe, Real.fourier_eq'] at h0
    simpa using h0
  · intro x
    have he : dot2 w (x - o) = ⟪v, x⟫ - dot2 w o := by
      simp only [v, dot2, real_inner_smul_left, inner_sub_right, mul_sub]
    rw [he, mul_sub, Complex.ofReal_sub, sub_mul, sub_eq_add_neg, Complex.exp_add]
    simp only [f, smul_apply, modulate_apply, smul_eq_mul, G,
      SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, c]
    ring

end Cloud
end Periodic
end
