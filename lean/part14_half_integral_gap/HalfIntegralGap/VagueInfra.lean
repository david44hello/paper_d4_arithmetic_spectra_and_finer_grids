-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HalfIntegralGap.Statements
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.PSeries

/-!
# Vague Convergence, Compactness, and Regularity Infrastructure

Self-contained vague-convergence, uniform unit-gap count bound, Schwartz Fourier-limit
theorems, `D₄` neighbor geometry, and eventual regularity window theorem for
`HalfIntegralGap.Config`.
-/

@[expose] public section
noncomputable section

namespace HalfIntegralGap.VagueInfra

open Real Filter MeasureTheory FourierTransform
open scoped InnerProductSpace SchwartzMap ContDiff Topology Classical

lemma mem_window {X : Config} {r : ℝ} {i : X.Site} :
    i ∈ X.window r ↔ ‖X.pos i‖ < r := by
  simp [Config.window]

/-- Rigidly transform a configuration by an isometry `g : E4 ≃ᵢ E4`. -/
def Config.mapIso (X : Config) (g : E4 ≃ᵢ E4) : Config where
  Site := X.Site
  pos i := g (X.pos i)
  finite r := by
    refine (X.finite (r + ‖g 0‖)).subset fun i hi => ?_
    change ‖g (X.pos i)‖ < r at hi
    change ‖X.pos i‖ < r + ‖g 0‖
    have h1 : ‖X.pos i‖ = dist (g (X.pos i)) (g 0) := by
      rw [g.dist_eq, dist_zero_right]
    have h2 : dist (g (X.pos i)) (g 0) ≤ ‖g (X.pos i)‖ + ‖g 0‖ := by
      rw [dist_eq_norm]; exact norm_sub_le _ _
    linarith

lemma rigid_iff_translate {X : Config} (t : E4) : (X.translate t).Rigid ↔ X.Rigid := by
  constructor
  · rintro ⟨g, e, he⟩
    refine ⟨g.trans (IsometryEquiv.addRight (-t)), e, fun i => ?_⟩
    have hi := he i
    change X.pos i + t = g (e i : E4) at hi
    simp only [IsometryEquiv.trans_apply, IsometryEquiv.addRight_apply]
    exact eq_add_neg_of_add_eq hi
  · rintro ⟨g, e, he⟩
    refine ⟨g.trans (IsometryEquiv.addRight t), e, fun i => ?_⟩
    change X.pos i + t = g (e i : E4) + t
    rw [he i]

lemma rigid_iff_mapIso {X : Config} (g₀ : E4 ≃ᵢ E4) : (Config.mapIso X g₀).Rigid ↔ X.Rigid := by
  constructor
  · rintro ⟨g, e, he⟩
    refine ⟨g.trans g₀.symm, e, fun i => ?_⟩
    have hi : g₀ (X.pos i) = g (e i : E4) := he i
    simp only [IsometryEquiv.trans_apply]
    exact (g₀.symm_apply_eq.mpr hi.symm).symm
  · rintro ⟨g, e, he⟩
    refine ⟨g.trans g₀, e, fun i => ?_⟩
    change g₀ (X.pos i) = g₀ (g (e i : E4))
    rw [he i]

lemma window_card_le_of_equiv {X Y : Config} (e : X.Site ≃ Y.Site) (r : ℝ)
    (h : ∀ i : X.Site, ‖X.pos i‖ < r → ‖Y.pos (e i)‖ < r) :
    (X.window r).card ≤ (Y.window r).card := by
  refine Finset.card_le_card_of_injOn e (fun i hi => ?_) (fun _ _ _ _ h' => e.injective h')
  rw [Finset.mem_coe, mem_window] at hi ⊢
  exact h i hi

lemma translationBounded_translate {X : Config} (h : X.TranslationBounded) (t : E4) :
    (X.translate t).TranslationBounded := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun s => ?_⟩
  have hcard : (((X.translate t).translate s).window 1).card ≤
      ((X.translate (t + s)).window 1).card :=
    window_card_le_of_equiv (X := (X.translate t).translate s) (Y := X.translate (t + s))
      (Equiv.refl X.Site) 1 fun i hi => by
      change ‖X.pos i + t + s‖ < 1 at hi
      change ‖X.pos i + (t + s)‖ < 1
      rwa [← add_assoc]
  exact hcard.trans (hN (t + s))

lemma translationBounded_mapIso {X : Config} (h : X.TranslationBounded) (g₀ : E4 ≃ᵢ E4) :
    (Config.mapIso X g₀).TranslationBounded := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun t => ?_⟩
  let t' : E4 := -g₀.symm (-t)
  have hcard : (((Config.mapIso X g₀).translate t).window 1).card ≤
      ((X.translate t').window 1).card :=
    window_card_le_of_equiv (X := (Config.mapIso X g₀).translate t) (Y := X.translate t')
      (Equiv.refl X.Site) 1 fun i hi => by
      change ‖g₀ (X.pos i) + t‖ < 1 at hi
      change ‖X.pos i + -g₀.symm (-t)‖ < 1
      have h1 : ‖X.pos i + -g₀.symm (-t)‖ = dist (X.pos i) (g₀.symm (-t)) := by
        rw [dist_eq_norm, sub_eq_add_neg]
      rw [h1, ← g₀.dist_eq, IsometryEquiv.apply_symm_apply, dist_eq_norm, sub_neg_eq_add]
      exact hi
  exact hcard.trans (hN t')

lemma unitGap_translate {X : Config} (h : X.UnitGap) (t : E4) :
    (X.translate t).UnitGap := by
  intro f hc hs
  let m : E4 → ℂ := fun y =>
    Complex.exp (((-2 * π * ⟪t, y⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hm : ContDiff ℝ ∞ m := by
    have hi : ContDiff ℝ ∞ (fun y : E4 => ⟪t, y⟫_ℝ) := (innerSL ℝ t).contDiff
    have hp : ContDiff ℝ ∞ (fun y : E4 => -2 * π * ⟪t, y⟫_ℝ) := contDiff_const.mul hi
    have hz : ContDiff ℝ ∞ (fun y : E4 => ((-2 * π * ⟪t, y⟫_ℝ : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hp
    exact (hz.mul contDiff_const).cexp
  let g : E4 → ℂ := fun y => m y * f y
  have hg : tsupport g ⊆ tsupport f := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro y hy
    change m y * f y ≠ 0 at hy
    exact subset_tsupport f (right_ne_zero_of_mul hy)
  have hk : HasCompactSupport g :=
    IsCompact.of_isClosed_subset hc.isCompact (isClosed_tsupport g) hg
  let ψ : 𝓢(E4, ℂ) :=
    HasCompactSupport.toSchwartzMap (f := g) hk (hm.mul (f.smooth ⊤))
  have hψ (y : E4) : ψ y = m y * f y := rfl
  have hzero : ψ 0 = f 0 := by simp [hψ, m]
  have hshift (x : E4) : (𝓕 ψ) x = (𝓕 f) (x + t) := by
    rw [SchwartzMap.fourier_coe ψ, SchwartzMap.fourier_coe f, Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hty : ⟪t, y⟫_ℝ = ⟪y, t⟫_ℝ := real_inner_comm _ _
    simp only [hψ, m, smul_eq_mul, inner_add_right, hty]
    rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add,
      mul_assoc (Complex.exp _) (Complex.exp _)]
  have hsum := h ψ hk (hg.trans hs)
  change HasSum (fun i : X.Site => (𝓕 f) (X.pos i + t)) ((1 / 2 : ℂ) * f 0)
  simpa only [hshift, hzero] using hsum

lemma unitGap_mapLinearIso {X : Config} (h : X.UnitGap) (O : E4 ≃ₗᵢ[ℝ] E4) :
    (Config.mapIso X O.toIsometryEquiv).UnitGap := by
  intro f hc hs
  let g : E4 → ℂ := fun y => f (O y)
  have hg_cont : ContDiff ℝ ∞ g := (f.smooth ⊤).comp O.toContinuousLinearEquiv.contDiff
  have htsupp : tsupport g = O ⁻¹' tsupport f := by
    change closure (Function.support (f ∘ O)) = O ⁻¹' closure (Function.support f)
    rw [Function.support_comp_eq_preimage]
    exact (O.toHomeomorph.preimage_closure (Function.support f)).symm
  have hg_compact : HasCompactSupport g := by
    rw [HasCompactSupport, htsupp]
    exact O.toHomeomorph.isCompact_preimage.mpr hc.isCompact
  have hg_supp : tsupport g ⊆ Metric.ball (0 : E4) 1 := by
    rw [htsupp]
    intro y hy
    have h1 := hs hy
    simpa [Metric.mem_ball, dist_zero_right, O.norm_map] using h1
  let ψ : 𝓢(E4, ℂ) := HasCompactSupport.toSchwartzMap (f := g) hg_compact hg_cont
  have hψ0 : ψ 0 = f 0 := by simp [ψ, g]
  have hshift (x : E4) : (𝓕 ψ) x = (𝓕 f) (O x) := by
    rw [SchwartzMap.fourier_coe ψ, SchwartzMap.fourier_coe f, Real.fourier_eq', Real.fourier_eq']
    have hmp : MeasurePreserving O.toHomeomorph.toMeasurableEquiv volume volume :=
      O.measurePreserving
    rw [← hmp.integral_comp' (g := fun z =>
      Complex.exp (((-2 * π * ⟪z, O x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f z)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hOy : O.toHomeomorph.toMeasurableEquiv y = O y := rfl
    simp only [ψ, g, HasCompactSupport.toSchwartzMap_toFun, hOy, O.inner_map_map]
  have hsum := h ψ hg_compact hg_supp
  change HasSum (fun i : X.Site => (𝓕 f) (O (X.pos i))) ((1 / 2 : ℂ) * f 0)
  simpa only [hshift, hψ0] using hsum

lemma vague_translate {X : ℕ → Config} {Y : Config}
    (h : Config.Vague X Y) (t : E4) :
    Config.Vague (fun n => (X n).translate t) (Y.translate t) := by
  intro f hf hfc
  let g : E4 → ℝ := fun x => f (x + t)
  have hg : Continuous g := hf.comp (continuous_id.add continuous_const)
  have hgc : HasCompactSupport g := by
    obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_ball (0 : E4)
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (R + ‖t‖)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    dsimp only [g]
    apply image_eq_zero_of_notMem_tsupport
    intro hxt
    have hlt := Metric.mem_ball.mp (hR hxt)
    rw [dist_zero_right] at hlt
    have htri := norm_add_le (x + t) (-t)
    simp only [add_neg_cancel_right, norm_neg] at htri
    linarith
  exact h g hg hgc

/-! ## 1. Uniform Local Count Bound from `UnitGap` -/

private def radialBumpSchwartz (b : ContDiffBump (0 : ℝ)) : 𝓢(E4, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ : E4 => ((b (‖ξ‖ ^ 2) : ℝ) : ℂ))
    (by
      rw [HasCompactSupport]
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) (Real.sqrt b.rOut))
        (isClosed_tsupport _) ?_
      refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
      simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hξ
      have hlt : ‖ξ‖ ^ 2 < b.rOut := by
        by_contra hge; push Not at hge
        exact hξ (b.zero_of_le_dist (by simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg ‖ξ‖)] using hge))
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact (Real.le_sqrt_of_sq_le hlt.le))
    (Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (Function.hasTemperateGrowth_norm_sq E4).1))

private def probeCut : ContDiffBump (0 : ℝ) :=
  { rIn := (1 / 200 : ℝ) ^ 2
    rOut := (1 / 100 : ℝ) ^ 2
    rIn_pos := by norm_num
    rIn_lt_rOut := by norm_num }

private def probeBump : 𝓢(E4, ℂ) := radialBumpSchwartz probeCut

private lemma probeBump_apply (y : E4) :
    probeBump y = ((probeCut (‖y‖ ^ 2) : ℝ) : ℂ) := rfl

private lemma probeBump_zero (y : E4) (hy : 1 / 100 ≤ ‖y‖) : probeBump y = 0 := by
  rw [probeBump_apply, Complex.ofReal_eq_zero]
  apply probeCut.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖y‖)]
  exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 100) hy 2

private lemma probeBump_mass_pos : 0 < ∫ y : E4, (probeBump y).re := by
  have hcont : Continuous (fun y : E4 => (probeBump y).re) :=
    Complex.continuous_re.comp probeBump.continuous
  refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : E4)) hcont
    (probeBump.integrable (μ := volume)).re ?_ ?_
  · intro y; change 0 ≤ (probeBump y).re; rw [probeBump_apply, Complex.ofReal_re]; exact probeCut.nonneg
  · have hzero : probeCut 0 = 1 :=
      probeCut.one_of_mem_closedBall (Metric.mem_closedBall_self probeCut.rIn_pos.le)
    change (probeBump 0).re ≠ 0; simp [probeBump_apply, hzero]

private lemma probeBump_fourier_im (x : E4) : ((𝓕 probeBump) x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul, probeBump_apply, norm_neg, inner_neg_left,
    map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  simp only [mul_neg, neg_mul, Complex.ofReal_neg, neg_neg]

private lemma probeBump_fourier_lower (x : E4) (hx : ‖x‖ ≤ 5) :
    Real.cos (π / 4) * (∫ y : E4, (probeBump y).re) ≤ ((𝓕 probeBump) x).re := by
  let H : E4 → ℂ := fun y =>
    Complex.exp (((-2 * π * ⟪y, x⟫_ℝ : ℝ) : ℂ) * Complex.I) * probeBump y
  have hH : Integrable H := by
    refine (probeBump.integrable (μ := volume)).norm.mono' ?_
      (Filter.Eventually.of_forall fun y => ?_)
    · exact ((Continuous.cexp (by fun_prop)).mul probeBump.continuous).aestronglyMeasurable
    · dsimp only [H]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hre : ((𝓕 probeBump) x).re = ∫ y : E4, (H y).re := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    exact (ContinuousLinearMap.integral_comp_comm Complex.reCLM hH).symm
  rw [hre, ← integral_const_mul]
  refine integral_mono ((probeBump.integrable (μ := volume)).re.const_mul (Real.cos (π / 4))) hH.re ?_
  intro y
  by_cases hy : 1 / 100 ≤ ‖y‖
  · simp [H, probeBump_zero y hy]
  · have hy' : ‖y‖ ≤ 1 / 100 := (lt_of_not_ge hy).le
    have hcos : Real.cos (π / 4) ≤ Real.cos (-2 * π * ⟪y, x⟫_ℝ) := by
      have hi : |⟪y, x⟫_ℝ| ≤ 1 / 100 * 5 :=
        (abs_real_inner_le_norm y x).trans (mul_le_mul hy' hx (norm_nonneg x) (by norm_num))
      rw [← Real.cos_abs (-2 * π * ⟪y, x⟫_ℝ)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
      calc 2 * π * |⟪y, x⟫_ℝ| ≤ 2 * π * (1 / 100 * 5) := mul_le_mul_of_nonneg_left hi (by positivity)
        _ ≤ π / 4 := by linarith [Real.pi_pos]
    simp only [H, Complex.mul_re, Complex.exp_ofReal_mul_I_re, probeBump_apply,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right hcos probeCut.nonneg

private def probeSquare : 𝓢(E4, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) probeBump probeBump

private lemma probeSquare_support : tsupport probeSquare ⊆ Metric.closedBall (0 : E4) (1 / 50) := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hxnorm
  apply hx
  unfold probeSquare
  rw [SchwartzMap.convolution_apply]
  have hzero : ∀ y : E4, probeBump y * probeBump (x - y) = 0 := fun y => by
    by_cases hy : 1 / 100 ≤ ‖y‖
    · rw [probeBump_zero y hy, zero_mul]
    · have hy' : ‖y‖ < 1 / 100 := lt_of_not_ge hy
      have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa only [sub_add_cancel] using norm_add_le (x - y) y
      rw [probeBump_zero (x - y) (by linarith), mul_zero]
  have hzero' : (fun y : E4 => probeBump y * probeBump (x - y)) = 0 := funext hzero
  change (∫ y : E4, probeBump y * probeBump (x - y)) = 0
  rw [hzero']; exact integral_zero _ _

private lemma probeSquare_fourier (x : E4) : ((𝓕 probeSquare) x).re = ((𝓕 probeBump) x).re ^ 2 := by
  unfold probeSquare
  rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
  change ((𝓕 probeBump) x * (𝓕 probeBump) x).re = _
  rw [Complex.mul_re, probeBump_fourier_im x, zero_mul, sub_zero, sq]

/-- Uniform window-3 count bound for ALL unit-gap configurations (§7). -/
theorem unitGap_window3_bound :
    ∃ N : ℕ, ∀ X : Config, X.UnitGap → ∀ t : E4, ((X.translate t).window 3).card ≤ N := by
  let a : ℝ := Real.cos (π / 4) * (∫ y : E4, (probeBump y).re)
  have hcos : 0 < Real.cos (π / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hc : 0 < a ^ 2 := pow_pos (mul_pos hcos probeBump_mass_pos) 2
  have hk : HasCompactSupport probeSquare :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) (1 / 50))
      (isClosed_tsupport _) probeSquare_support
  have hs : tsupport probeSquare ⊆ Metric.ball (0 : E4) 1 :=
    probeSquare_support.trans (Metric.closedBall_subset_ball (by norm_num))
  let val : ℂ := (1 / 2 : ℂ) * probeSquare 0
  obtain ⟨N, hN⟩ := exists_nat_gt (val.re / (a ^ 2))
  refine ⟨N, fun X hX t => ?_⟩
  let Y : Config := X.translate t
  let W : Finset Y.Site := Y.window 3
  have hsum : HasSum (fun i : Y.Site => (𝓕 probeSquare) (Y.pos i)) val :=
    (unitGap_translate hX t) probeSquare hk hs
  have hbound : (W.card : ℝ) * a ^ 2 ≤ val.re := by
    refine ge_of_tendsto ((Complex.continuous_re.tendsto val).comp hsum) ?_
    filter_upwards [eventually_ge_atTop W] with s hWs
    have hre : (∑ i ∈ s, (𝓕 probeSquare) (Y.pos i)).re =
        ∑ i ∈ s, ((𝓕 probeSquare) (Y.pos i)).re := map_sum Complex.reCLM _ s
    change (W.card : ℝ) * a ^ 2 ≤ (∑ i ∈ s, (𝓕 probeSquare) (Y.pos i)).re
    rw [hre]
    have h1 : (W.card : ℝ) * a ^ 2 ≤ ∑ i ∈ W, ((𝓕 probeSquare) (Y.pos i)).re := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [probeSquare_fourier]
      have hi' : ‖Y.pos i‖ ≤ 5 := (mem_window.mp hi).le.trans (by norm_num)
      exact pow_le_pow_left₀ (mul_pos hcos probeBump_mass_pos).le (probeBump_fourier_lower _ hi') 2
    have h2 : ∑ i ∈ W, ((𝓕 probeSquare) (Y.pos i)).re ≤ ∑ i ∈ s, ((𝓕 probeSquare) (Y.pos i)).re :=
      Finset.sum_le_sum_of_subset_of_nonneg hWs fun i _ _ => by
        rw [probeSquare_fourier]; exact sq_nonneg _
    exact h1.trans h2
  exact_mod_cast ((le_div_iff₀ hc).mpr hbound).trans hN.le

/-! ## 2. Polynomial Window Growth, Vague Compactness, and Schwartz Gap Limit -/

theorem window_growth_of_unit_bound {M : ℕ} {X : Config}
    (hM : ∀ t : E4, ((X.translate t).window 3).card ≤ M) :
    ∀ j : ℕ, ((X.window j).card : ℝ) ≤ (16 * ((M : ℝ) + 1)) * (1 + (j : ℝ)) ^ (4 : ℕ) := by
  intro j
  let bins : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(j : ℤ)) (j : ℤ)
  let W : (Fin 4 → ℤ) → Finset X.Site := fun z => (X.translate (-(intVec z))).window 3
  have hbins : bins.card = (2 * j + 1) ^ 4 := by
    unfold bins; rw [Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; omega
  have hcover : X.window j ⊆ bins.biUnion W := by
    intro a ha
    have ha' : ‖X.pos a‖ < (j : ℝ) := mem_window.mp ha
    let z : Fin 4 → ℤ := fun i => ⌊X.pos a i⌋
    have hz : z ∈ bins := by
      simp only [bins, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have hcoord : |X.pos a i| ≤ ‖X.pos a‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X.pos a) i
      obtain ⟨hlo, hhi⟩ := abs_lt.mp (hcoord.trans_lt ha')
      exact ⟨Int.le_floor.mpr (by exact_mod_cast hlo.le),
        le_of_lt (Int.floor_lt.mpr (by exact_mod_cast hhi))⟩
    have hdist : ‖X.pos a - intVec z‖ < 3 := by
      have hsq : ‖X.pos a - intVec z‖ ^ 2 ≤ 4 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin 4, ‖(X.pos a - intVec z) i‖ ^ 2
            ≤ ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
              rw [Real.norm_eq_abs, sq_abs]
              have h0 : 0 ≤ X.pos a i - (⌊X.pos a i⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le _)
              have h1 : X.pos a i - (⌊X.pos a i⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one (X.pos a i)]
              change (X.pos a i - (⌊X.pos a i⌋ : ℝ)) ^ 2 ≤ 1
              nlinarith
          _ = 4 := by simp
      nlinarith [norm_nonneg (X.pos a - intVec z)]
    refine Finset.mem_biUnion.mpr ⟨z, hz, mem_window.mpr ?_⟩
    simpa [Config.translate, sub_eq_add_neg] using hdist
  have hcount : (X.window j).card ≤ ∑ z ∈ bins, (W z).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hbins_le : (bins.card : ℝ) ≤ (2 * (1 + (j : ℝ))) ^ 4 := by
    rw [hbins]; push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith) 4
  calc ((X.window j).card : ℝ)
      ≤ ∑ z ∈ bins, ((W z).card : ℝ) := by rw [← Nat.cast_sum]; exact_mod_cast hcount
    _ ≤ ∑ _z ∈ bins, ((M : ℝ) + 1) := Finset.sum_le_sum fun z _ => by
        have hWz : (W z).card ≤ M := hM (-(intVec z))
        exact_mod_cast (hWz.trans (Nat.le_succ M))
    _ = (bins.card : ℝ) * ((M : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (1 + (j : ℝ))) ^ 4 * ((M : ℝ) + 1) := mul_le_mul_of_nonneg_right hbins_le (by positivity)
    _ = (16 * ((M : ℝ) + 1)) * (1 + (j : ℝ)) ^ 4 := by ring

theorem window_bound_limit {Y : ℕ → Config} {Z : Config}
    (h : Config.Vague Y Z) (r : ℝ) {B : ℝ}
    (hB : ∀ᶠ (n : ℕ) in atTop, (((Y n).window (r + 1)).card : ℝ) ≤ B) :
    ((Z.window r).card : ℝ) ≤ B := by
  let g : E4 → ℝ := fun x => max 0 (min 1 (r + 1 - ‖x‖))
  have hg : Continuous g :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hg0 (x : E4) (hx : r + 1 ≤ ‖x‖) : g x = 0 :=
    max_eq_left ((min_le_right (1 : ℝ) (r + 1 - ‖x‖)).trans (sub_nonpos.mpr hx))
  have hg1 (x : E4) (hx : ‖x‖ < r) : g x = 1 := by
    dsimp only [g]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (r + 1)) ?_
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact hg0 x (lt_of_not_ge hx).le
  have hcard (W : Config) : ((W.window r).card : ℝ) ≤ ∑' i : W.Site, g (W.pos i) := by
    have hsub : W.window r ⊆ W.window (r + 1) := fun i hi =>
      mem_window.mpr (lt_add_of_lt_of_nonneg (mem_window.mp hi) zero_le_one)
    calc ((W.window r).card : ℝ) = ∑ _i ∈ W.window r, (1 : ℝ) := by simp
      _ = ∑ i ∈ W.window r, g (W.pos i) := Finset.sum_congr rfl fun i hi => (hg1 _ (mem_window.mp hi)).symm
      _ ≤ ∑ i ∈ W.window (r + 1), g (W.pos i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => le_max_left _ _
      _ = ∑' i : W.Site, g (W.pos i) :=
          (tsum_eq_sum fun i hi => hg0 _ (le_of_not_gt fun hi' => hi (mem_window.mpr hi'))).symm
  refine (hcard Z).trans (le_of_tendsto (h g hg hgc) ?_)
  filter_upwards [hB] with n hn
  refine le_trans ?_ hn
  rw [tsum_eq_sum (s := (Y n).window (r + 1)) (fun i hi => hg0 _ (le_of_not_gt fun h' => hi (mem_window.mpr h')))]
  calc ∑ i ∈ (Y n).window (r + 1), g ((Y n).pos i)
      ≤ ∑ _i ∈ (Y n).window (r + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => max_le zero_le_one (min_le_left _ _)
    _ = (((Y n).window (r + 1)).card : ℝ) := by simp

/-! ## 3. Vague Compactness for Counting Configurations -/

private abbrev SlotIdx := ℕ × ℕ
private abbrev SlotEntry := Bool × E4
private abbrev SlotFamily := SlotIdx → SlotEntry
private abbrev SlotLive (F : SlotFamily) := {i : SlotIdx // (F i).1 = true}

private def SlotRepresents (F : SlotFamily) (X : Config) : Prop :=
  ∃ e : SlotLive F ≃ X.Site, ∀ i : SlotLive F, X.pos (e i) = (F i.val).2

private structure SlotValid (N : ℕ → ℕ) (F : SlotFamily) : Prop where
  upper : ∀ i : SlotIdx, ‖(F i).2‖ ≤ (i.1 : ℝ)
  rank : ∀ i : SlotIdx, (F i).1 = true → i.2 < N i.1
  far : ∀ i : SlotIdx, (F i).1 = true → (i.1 : ℝ) ≤ ‖(F i).2‖ + 1

private def slotFront (N : ℕ → ℕ) (M : ℕ) : Finset SlotIdx :=
  (Finset.range M).biUnion fun j => (Finset.range (N j)).image fun k => (j, k)

private def onSlot (F : SlotFamily) (f : E4 → ℝ) (i : SlotIdx) : ℝ :=
  if (F i).1 = true then f (F i).2 else 0

theorem vague_compact_counting {X : ℕ → Config}
    (hn : ∀ j : ℕ, ∃ N : ℕ, ∀ k, ((X k).window (j : ℝ)).card ≤ N) :
    ∃ (s : ℕ → ℕ) (Y : Config), StrictMono s ∧ Config.Vague (X ∘ s) Y := by
  choose N hN using hn
  have hencode (k : ℕ) : ∃ F : SlotFamily, SlotValid N F ∧ SlotRepresents F (X k) := by
    have hex (i : (X k).Site) : ∃ j : ℕ, ‖(X k).pos i‖ < (j : ℝ) := exists_nat_gt _
    let r (i : (X k).Site) : ℕ := Nat.find (hex i)
    have hr (i : (X k).Site) : ‖(X k).pos i‖ < (r i : ℝ) := Nat.find_spec (hex i)
    let number (j : ℕ) : ↥((X k).window j) ≃ Fin ((X k).window j).card :=
      Fintype.equivFinOfCardEq (Fintype.card_coe _)
    let label (i : (X k).Site) : SlotIdx :=
      (r i, (number (r i) ⟨i, mem_window.mpr (hr i)⟩).val)
    have hinj : Function.Injective label := by
      intro i₁ i₂ h
      have h1 : r i₁ = r i₂ := congrArg Prod.fst h
      have h2 : (number (r i₁) ⟨i₁, mem_window.mpr (hr i₁)⟩).val =
          (number (r i₂) ⟨i₂, mem_window.mpr (hr i₂)⟩).val := congrArg Prod.snd h
      have haux : ∀ (j₁ j₂ : ℕ) (e : j₁ = j₂) (x₁ : ↥((X k).window j₁)) (x₂ : ↥((X k).window j₂)),
          (number j₁ x₁).val = (number j₂ x₂).val → x₁.1 = x₂.1 := by
        rintro j _ rfl x₁ x₂ hv
        exact congrArg Subtype.val ((number j).injective (Fin.ext hv))
      exact haux _ _ h1 _ _ h2
    let F : SlotFamily := fun a =>
      if h : ∃ i : (X k).Site, label i = a then (true, (X k).pos h.choose) else (false, 0)
    have hon (i : (X k).Site) : F (label i) = (true, (X k).pos i) := by
      have h : ∃ j, label j = label i := ⟨i, rfl⟩
      simp only [F, h, ↓reduceDIte, hinj h.choose_spec]
    have ho (a : SlotIdx) (ha : (F a).1 = true) : ∃ i, label i = a := by
      by_contra h; simp [F, h] at ha
    refine ⟨F, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro a
      by_cases h : ∃ i, label i = a
      · obtain ⟨i, rfl⟩ := h; rw [hon]; exact (hr i).le
      · simp [F, h]
    · intro a ha
      obtain ⟨i, rfl⟩ := ho a ha
      exact ((number (r i) _).isLt).trans_le (hN (r i) k)
    · intro a ha
      obtain ⟨i, rfl⟩ := ho a ha
      rw [hon]
      change ((r i : ℕ) : ℝ) ≤ ‖(X k).pos i‖ + 1
      cases he : r i with
      | zero => rw [Nat.cast_zero]; exact add_nonneg (norm_nonneg _) zero_le_one
      | succ j =>
        have hj : (j : ℝ) ≤ ‖(X k).pos i‖ := by
          apply le_of_not_gt; intro hlt
          have hle : r i ≤ j := Nat.find_min' (hex i) hlt
          omega
        rw [Nat.cast_succ]; linarith
    · let g : (X k).Site → SlotLive F := fun i => ⟨label i, by rw [hon]⟩
      have hbij : Function.Bijective g :=
        ⟨fun _ _ h => hinj (congrArg Subtype.val h),
         fun a => let ⟨i, hi⟩ := ho a.1 a.2; ⟨i, Subtype.ext hi⟩⟩
      let e := Equiv.ofBijective g hbij
      refine ⟨e.symm, fun a => ?_⟩
      obtain ⟨i, rfl⟩ := e.surjective a
      rw [Equiv.symm_apply_apply]; change (X k).pos i = (F (label i)).2; rw [hon]
  choose F hF hr using hencode
  have hcomp : IsCompact {G : SlotFamily | ∀ i : SlotIdx, ‖(G i).2‖ ≤ (i.1 : ℝ)} := by
    have he : {G : SlotFamily | ∀ i : SlotIdx, ‖(G i).2‖ ≤ (i.1 : ℝ)} =
        Set.univ.pi (fun i : SlotIdx => Set.univ ×ˢ Metric.closedBall (0 : E4) (i.1 : ℝ)) := by
      ext G; simp [Set.mem_pi, Metric.mem_closedBall]
    rw [he]
    exact isCompact_univ_pi fun _ => isCompact_univ.prod (isCompact_closedBall _ _)
  obtain ⟨G, hG_ub, s, hs_mono, ht⟩ := hcomp.tendsto_subseq (x := F) (fun k => (hF k).upper)
  have hlive_ev (i : SlotIdx) : ∀ᶠ (n : ℕ) in atTop, (F (s n) i).1 = (G i).1 :=
    ((continuous_fst.tendsto _).comp (tendsto_pi_nhds.mp ht i)).eventually
      ((isOpen_discrete {(G i).1}).eventually_mem (Set.mem_singleton _))
  have hpos_lim (i : SlotIdx) : Tendsto (fun n => (F (s n) i).2) atTop (𝓝 (G i).2) :=
    (continuous_snd.tendsto _).comp (tendsto_pi_nhds.mp ht i)
  have hG : SlotValid N G := by
    refine ⟨hG_ub, fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨n, hn⟩ := ((hlive_ev i).mono fun n (h : (F (s n) i).1 = (G i).1) =>
        show (F (s n) i).1 = true by rw [h, hi]).exists
      exact (hF (s n)).rank i hn
    · exact ge_of_tendsto ((hpos_lim i).norm.add_const 1)
        ((hlive_ev i).mono fun n (h : (F (s n) i).1 = (G i).1) =>
          (hF (s n)).far i (by rw [h, hi]))
  have hYfin (r : ℝ) : {i : SlotLive G | ‖(G i.val).2‖ < r}.Finite := by
    obtain ⟨M, hM⟩ := exists_nat_gt (r + 1)
    refine ((slotFront N M).finite_toSet.preimage Subtype.val_injective.injOn).subset fun i hi => ?_
    change i.val ∈ slotFront N M
    have hltM : i.1.1 < M := by
      have hfar := hG.far i.1 i.2
      have hnorm : ‖(G i.1).2‖ < r := hi
      exact_mod_cast (show (i.1.1 : ℝ) < (M : ℝ) by linarith)
    exact Finset.mem_biUnion.mpr ⟨i.1.1, Finset.mem_range.mpr hltM,
      Finset.mem_image.mpr ⟨i.1.2, Finset.mem_range.mpr (hG.rank i.1 i.2), rfl⟩⟩
  let Y : Config := ⟨SlotLive G, fun i => (G i.val).2, hYfin⟩
  have hYrep : SlotRepresents G Y := ⟨Equiv.refl _, fun _ => rfl⟩
  have hwin_sum {H : SlotFamily} {W : Config} (hH : SlotValid N H) (hW : SlotRepresents H W)
      {f : E4 → ℝ} {M : ℕ} (hf : ∀ x : E4, f x ≠ 0 → ‖x‖ + 1 < (M : ℝ)) :
      (∑' i : W.Site, f (W.pos i)) = ∑ i ∈ slotFront N M, onSlot H f i := by
    obtain ⟨e, he⟩ := hW
    rw [← e.tsum_eq (fun i => f (W.pos i))]; simp_rw [he]
    have hsub : (∑' i : SlotLive H, f (H i.val).2) = ∑' i : SlotIdx, onSlot H f i := by
      refine (tsum_subtype {i : SlotIdx | (H i).1 = true} (fun i => f (H i).2)).trans ?_
      refine tsum_congr fun i => by by_cases hi : (H i).1 = true <;> simp [Set.indicator, onSlot, hi]
    rw [hsub]
    refine tsum_eq_sum fun i hi => ?_
    unfold onSlot; split
    · rename_i hact; by_contra hn0
      exact hi (Finset.mem_biUnion.mpr ⟨i.1,
        Finset.mem_range.mpr (by exact_mod_cast (hH.far i hact).trans_lt (hf _ hn0)),
        Finset.mem_image.mpr ⟨i.2, Finset.mem_range.mpr (hH.rank i hact), rfl⟩⟩)
    · rfl
  refine ⟨s, Y, hs_mono, fun f hc hk => ?_⟩
  obtain ⟨R, hR⟩ := hk.isCompact.isBounded.subset_ball (0 : E4)
  obtain ⟨M, hM⟩ := exists_nat_gt (R + 1)
  have hm (x : E4) (hx : f x ≠ 0) : ‖x‖ + 1 < (M : ℝ) := by
    have he := hR (subset_tsupport _ hx); rw [Metric.mem_ball, dist_zero_right] at he; linarith
  rw [hwin_sum hG hYrep hm]
  have hlim : Tendsto (fun n => ∑ i ∈ slotFront N M, onSlot (F (s n)) f i) atTop
      (𝓝 (∑ i ∈ slotFront N M, onSlot G f i)) := by
    have hterm : ∀ i ∈ slotFront N M, Tendsto (fun n => onSlot (F (s n)) f i) atTop (𝓝 (onSlot G f i)) := by
      intro i _
      by_cases hi : (G i).1 = true
      · have hp : Tendsto (fun n => f (F (s n) i).2) atTop (𝓝 (f (G i).2)) :=
          (hc.tendsto _).comp (hpos_lim i)
        simp only [onSlot, hi, ↓reduceIte]
        refine hp.congr' ?_
        filter_upwards [hlive_ev i] with n hn
        simp [hn, hi]
      · simp only [onSlot, hi]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlive_ev i] with n hn
        simp [hn, hi]
    revert hterm
    induction (slotFront N M) using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro hterm_ins
      simp only [Finset.sum_insert ha]
      exact (hterm_ins a (Finset.mem_insert_self a t)).add
        (ih fun i hi => hterm_ins i (Finset.mem_insert_of_mem hi))
  exact hlim.congr fun n => (hwin_sum (hF (s n)) (hr (s n)) hm).symm

/-! ## 4. Schwartz Vague Limit & `unitGap_vague_compact` -/

private def schwartzWeight (f : 𝓢(E4, ℂ)) (x : E4) : ℝ := (1 + ‖x‖) * ‖f x‖

private lemma schwartz_sq_series : Summable (fun j : ℕ => (1 : ℝ) / (1 + (j : ℝ)) ^ 2) := by
  have hs : Summable (fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2) := by
    simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  exact ((summable_nat_add_iff 1 (f := fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2)).mpr hs).congr fun j => by
    simp only [Nat.cast_add, Nat.cast_one, add_comm]

theorem schwartz_vague_limit {X : ℕ → Config} {Y : Config}
    (hv : Config.Vague X Y) {C : ℝ} {d : ℕ} (hC : 0 < C)
    (hX : ∀ (n j : ℕ), (((X n).window j).card : ℝ) ≤ C * (1 + j) ^ d)
    (hY : ∀ j : ℕ, ((Y.window j).card : ℝ) ≤ C * (1 + j) ^ d)
    (f : 𝓢(E4, ℂ)) :
    Summable (fun i : Y.Site => f (Y.pos i)) ∧
      Tendsto (fun n => ∑' i : (X n).Site, f ((X n).pos i)) atTop
        (𝓝 (∑' i : Y.Site, f (Y.pos i))) := by
  let B : ℝ := (2 : ℝ) ^ (d + 3) *
    ((Finset.Iic (d + 3, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  have hdec (x : E4) : (1 + ‖x‖) ^ (d + 2) * schwartzWeight f x ≤ B := by
    unfold schwartzWeight B; rw [← mul_assoc, ← pow_succ]
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (d + 3, 0)) (k := d + 3) (n := 0)
        le_rfl le_rfl f x)
  have hB : 0 ≤ B := le_trans (by unfold schwartzWeight; positivity) (hdec 0)
  let q : ℕ → ℝ := fun j => (C * 2 ^ d * B) * (1 / (1 + (j : ℝ)) ^ 2)
  have hq : Summable q := schwartz_sq_series.mul_left (C * 2 ^ d * B)
  let M : ℝ := (∑' j : ℕ, q j) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (tsum_nonneg fun j => by unfold q; positivity) zero_lt_one
  have hbound : ∀ W : Config, (∀ j : ℕ, ((W.window j).card : ℝ) ≤ C * (1 + j) ^ d) →
      ∀ s : Finset W.Site, (∑ i ∈ s, schwartzWeight f (W.pos i)) ≤ M := by
    intro W hW s
    let k : W.Site → ℕ := fun i => ⌊‖W.pos i‖⌋₊
    rw [← Finset.sum_fiberwise_of_maps_to (g := k) (fun i hi => Finset.mem_image_of_mem k hi)]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_)
      ((hq.sum_le_tsum (s.image k) (fun j _ => by unfold q; positivity)).trans
        (le_add_of_nonneg_right zero_le_one))
    let sf := s.filter (fun i => k i = j)
    have hsub : sf ⊆ W.window ((j + 1 : ℕ) : ℝ) := fun i hi => by
      rw [mem_window, Nat.cast_add, Nat.cast_one, ← (Finset.mem_filter.mp hi).2]
      exact Nat.lt_floor_add_one _
    have hcard : (sf.card : ℝ) ≤ C * (2 * (1 + (j : ℝ))) ^ d := by
      have h1 : (sf.card : ℝ) ≤ ((W.window ((j + 1 : ℕ) : ℝ)).card : ℝ) :=
        by exact_mod_cast Finset.card_le_card hsub
      refine (h1.trans (hW (j + 1))).trans ?_
      push_cast; refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d) hC.le
    calc ∑ i ∈ sf, schwartzWeight f (W.pos i)
        ≤ ∑ _i ∈ sf, B / (1 + (j : ℝ)) ^ (d + 2) := Finset.sum_le_sum fun i hi => by
          have hj : (j : ℝ) ≤ ‖W.pos i‖ := by rw [← (Finset.mem_filter.mp hi).2]; exact Nat.floor_le (norm_nonneg _)
          have hp : (1 + (j : ℝ)) ^ (d + 2) ≤ (1 + ‖W.pos i‖) ^ (d + 2) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
          rw [le_div_iff₀ (by positivity), mul_comm]
          exact le_trans (mul_le_mul_of_nonneg_right hp (by unfold schwartzWeight; positivity)) (hdec _)
      _ = (sf.card : ℝ) * (B / (1 + (j : ℝ)) ^ (d + 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C * (2 * (1 + (j : ℝ))) ^ d) * (B / (1 + (j : ℝ)) ^ (d + 2)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = q j := by
          unfold q; have hp : (0 : ℝ) < 1 + (j : ℝ) := by positivity
          rw [mul_pow, pow_add]; field_simp [hp.ne']
  have hs (W : Config) (hW : ∀ j : ℕ, ((W.window j).card : ℝ) ≤ C * (1 + j) ^ d) :
      Summable (fun i : W.Site => f (W.pos i)) := by
    refine Summable.of_norm (summable_of_sum_le (fun _ => norm_nonneg _) (c := M) fun s => ?_)
    exact (Finset.sum_le_sum fun i _ => by
      unfold schwartzWeight; rw [add_mul, one_mul]
      exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans (hbound W hW s)
  refine ⟨hs Y hY, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have hε3 : 0 < ε / 3 := by positivity
  let a : ℝ := (ε / 3) / M
  have ha : 0 < a := div_pos hε3 hM
  have haM : a * M = ε / 3 := div_mul_cancel₀ _ hM.ne'
  let χ : E4 → ℝ := fun x => max 0 (1 - a * ‖x‖)
  have hχ : Continuous χ := continuous_const.max (continuous_const.sub (continuous_const.mul continuous_norm))
  let g : E4 → ℂ := fun x => χ x • f x
  have hg : Continuous g := hχ.smul f.continuous
  have hz (x : E4) (hx : 1 / a ≤ ‖x‖) : g x = 0 := by
    have hax : 1 ≤ ‖x‖ * a := (div_le_iff₀ ha).mp hx
    have : χ x = 0 := max_eq_left (by linarith)
    simp [g, this]
  have herr (x : E4) : dist (f x) (g x) ≤ a * schwartzWeight f x := by
    have hup : χ x ≤ 1 := max_le zero_le_one (sub_le_self 1 (mul_nonneg ha.le (norm_nonneg x)))
    have hlo : 1 - a * ‖x‖ ≤ χ x := le_max_right 0 _
    calc dist (f x) (χ x • f x) = ‖((1 : ℝ) - χ x) • f x‖ := by rw [dist_eq_norm, sub_smul, one_smul]
      _ = (1 - χ x) * ‖f x‖ := by rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hup)]
      _ ≤ (a * (1 + ‖x‖)) * ‖f x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = a * schwartzWeight f x := mul_assoc _ _ _
  have hsum_g (W : Config) : Summable (fun i : W.Site => g (W.pos i)) :=
    summable_of_ne_finset_zero (s := W.window (1 / a)) fun i hi =>
      hz _ (le_of_not_gt fun h => hi (mem_window.mpr h))
  have hdist (W : Config) (hW : ∀ j : ℕ, ((W.window j).card : ℝ) ≤ C * (1 + j) ^ d) :
      dist (∑' i : W.Site, f (W.pos i)) (∑' i : W.Site, g (W.pos i)) ≤ ε / 3 := by
    refine le_of_tendsto_of_tendsto ((hs W hW).hasSum.dist (hsum_g W).hasSum) tendsto_const_nhds
      (Eventually.of_forall fun s => ?_)
    calc dist (∑ i ∈ s, f (W.pos i)) (∑ i ∈ s, g (W.pos i))
        ≤ ∑ i ∈ s, a * schwartzWeight f (W.pos i) := dist_sum_sum_le_of_le s fun i _ => herr _
      _ = a * ∑ i ∈ s, schwartzWeight f (W.pos i) := by rw [Finset.mul_sum]
      _ ≤ a * M := mul_le_mul_of_nonneg_left (hbound W hW s) ha.le
      _ = ε / 3 := haM
  have hk (p : ℂ → ℝ) (hp : p 0 = 0) : HasCompactSupport (fun x : E4 => p (g x)) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (1 / a)) ?_
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact (congrArg p (hz x (lt_of_not_ge hx).le)).trans hp
  have hlim : Tendsto (fun n => ∑' i : (X n).Site, g ((X n).pos i)) atTop
      (𝓝 (∑' i : Y.Site, g (Y.pos i))) := by
    have hre : Tendsto (fun n => (∑' i : (X n).Site, g ((X n).pos i)).re) atTop
        (𝓝 (∑' i : Y.Site, g (Y.pos i)).re) := by
      simp_rw [Complex.re_tsum (hsum_g _)]
      exact hv (fun x => (g x).re) (Complex.continuous_re.comp hg) (hk Complex.re rfl)
    have him : Tendsto (fun n => (∑' i : (X n).Site, g ((X n).pos i)).im) atTop
        (𝓝 (∑' i : Y.Site, g (Y.pos i)).im) := by
      simp_rw [Complex.im_tsum (hsum_g _)]
      exact hv (fun x => (g x).im) (Complex.continuous_im.comp hg) (hk Complex.im rfl)
    have hr' := (Complex.continuous_ofReal.tendsto _).comp hre
    have hi' := (Complex.continuous_ofReal.tendsto _).comp him
    simpa only [Function.comp_def, Complex.re_add_im] using
      hr'.add (hi'.mul (tendsto_const_nhds (x := Complex.I)))
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε / 3) hε3] with n hn
  have hlast : dist (∑' i : Y.Site, g (Y.pos i)) (∑' i : Y.Site, f (Y.pos i)) ≤ ε / 3 := by
    rw [dist_comm]; exact hdist Y hY
  have htri1 := dist_triangle (∑' i : (X n).Site, f ((X n).pos i))
    (∑' i : (X n).Site, g ((X n).pos i)) (∑' i : Y.Site, f (Y.pos i))
  have htri2 := dist_triangle (∑' i : (X n).Site, g ((X n).pos i))
    (∑' i : Y.Site, g (Y.pos i)) (∑' i : Y.Site, f (Y.pos i))
  linarith [hdist (X n) (hX n)]

theorem unitGap_vague_compact {X : ℕ → Config} (hgap : ∀ n, (X n).UnitGap) :
    ∃ (s : ℕ → ℕ) (Y : Config), StrictMono s ∧ Config.Vague (X ∘ s) Y ∧
      Y.TranslationBounded ∧ Y.UnitGap := by
  obtain ⟨M, hM⟩ := unitGap_window3_bound
  have hgr (n j : ℕ) : (((X n).window j).card : ℝ) ≤ (16 * ((M : ℝ) + 1)) * (1 + (j : ℝ)) ^ 4 :=
    window_growth_of_unit_bound (hM (X n) (hgap n)) j
  have hbdd (j : ℕ) : ∃ L : ℕ, ∀ k, ((X k).window (j : ℝ)).card ≤ L := by
    obtain ⟨L, hL⟩ := exists_nat_gt ((16 * ((M : ℝ) + 1)) * (1 + (j : ℝ)) ^ 4)
    exact ⟨L, fun k => by exact_mod_cast (hgr k j).trans hL.le⟩
  obtain ⟨s, Y, hs, hv⟩ := vague_compact_counting hbdd
  refine ⟨s, Y, hs, hv, ?_, ?_⟩
  · refine ⟨M, fun t => ?_⟩
    suffices (((Y.translate t).window 1).card : ℝ) ≤ M by exact_mod_cast this
    apply window_bound_limit (vague_translate hv t)
    filter_upwards with k
    have hcard : (((X (s k)).translate t).window (1 + 1)).card ≤
        (((X (s k)).translate t).window 3).card :=
      Finset.card_le_card fun _ hi => mem_window.mpr ((mem_window.mp hi).trans (by norm_num))
    exact_mod_cast hcard.trans (hM (X (s k)) (hgap (s k)) t)
  · intro f hk hsupp
    let C : ℝ := 16 * ((M : ℝ) + 1) * 2 ^ 4
    have hC : 0 < C := by positivity
    have hX' (k j : ℕ) : (((X (s k)).window j).card : ℝ) ≤ C * (1 + (j : ℝ)) ^ 4 := by
      refine (hgr (s k) j).trans ?_
      dsimp only [C]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 + (j : ℝ) by positivity) 4]
    have hY' (j : ℕ) : ((Y.window j).card : ℝ) ≤ C * (1 + (j : ℝ)) ^ 4 := by
      apply window_bound_limit hv
      filter_upwards with k
      have hb := hgr (s k) (j + 1)
      rw [Nat.cast_add, Nat.cast_one] at hb
      refine hb.trans ?_
      dsimp only [C]
      have h1 : (1 + ((j : ℝ) + 1)) ^ 4 ≤ (2 * (1 + (j : ℝ))) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 4
      rw [mul_pow] at h1
      have hpos : (0 : ℝ) < 16 * ((M : ℝ) + 1) := by positivity
      nlinarith
    obtain ⟨hsum, hlim⟩ := schwartz_vague_limit hv hC hX' hY' (𝓕 f)
    have hconst : ∀ k, (∑' i : ((X ∘ s) k).Site, (𝓕 f) (((X ∘ s) k).pos i)) = (1 / 2 : ℂ) * f 0 :=
      fun k => (hgap (s k) f hk hsupp).tsum_eq
    simp_rw [hconst] at hlim
    rw [← tendsto_nhds_unique hlim tendsto_const_nhds]
    exact hsum.hasSum

/-! ## 5. Vague Site Approximation and Eventual `D₄` Regularity Window -/

lemma vague_eventually_near_site {X : ℕ → Config} {Y : Config}
    (hv : Config.Vague X Y) (j : Y.Site) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ (n : ℕ) in atTop, ∃ i : (X n).Site, dist ((X n).pos i) (Y.pos j) < η := by
  let y₀ : E4 := Y.pos j
  let f : E4 → ℝ := fun x => max 0 (1 - dist x y₀ / η)
  have hf_cont : Continuous f :=
    continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const η))
  have hf_nn : ∀ x : E4, 0 ≤ f x := fun x => le_max_left _ _
  have hf_zero : ∀ x : E4, η ≤ dist x y₀ → f x = 0 := by
    intro x hx
    have h1 : 1 ≤ dist x y₀ / η := (one_le_div hη).mpr hx
    exact max_eq_left (by linarith)
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall y₀ η) ?_
    intro x hx; rw [Metric.mem_closedBall] at hx
    exact hf_zero x (le_of_not_ge hx)
  have hf_y0 : f y₀ = 1 := by
    dsimp only [f]; rw [dist_self, zero_div, sub_zero, max_eq_right zero_le_one]
  have hY_ge1 : (1 : ℝ) ≤ ∑' k : Y.Site, f (Y.pos k) := by
    have hfin : (Function.support fun k : Y.Site => f (Y.pos k)).Finite := by
      refine (Y.finite (‖y₀‖ + η + 1)).subset fun k hk => ?_
      change ‖Y.pos k‖ < ‖y₀‖ + η + 1
      have hlt : dist (Y.pos k) y₀ < η := by
        by_contra hge; exact hk (hf_zero (Y.pos k) (le_of_not_gt hge))
      have htri := dist_triangle (Y.pos k) y₀ 0
      simp only [dist_zero_right] at htri; linarith
    have hsum : Summable (fun k : Y.Site => f (Y.pos k)) :=
      summable_of_ne_finset_zero (s := hfin.toFinset) fun k hk => by
        by_contra hne; exact hk (hfin.mem_toFinset.mpr hne)
    linarith [hsum.le_tsum j (fun k _ => hf_nn (Y.pos k)), hf_y0]
  have hev : ∀ᶠ (n : ℕ) in atTop, (0 : ℝ) < ∑' i : (X n).Site, f ((X n).pos i) :=
    (hv f hf_cont hf_supp).eventually (lt_mem_nhds (lt_of_lt_of_le zero_lt_one hY_ge1))
  filter_upwards [hev] with n hn
  by_contra hnone; push Not at hnone
  have hall0 : ∀ i : (X n).Site, f ((X n).pos i) = 0 := fun i => hf_zero _ (hnone i)
  simp only [hall0, tsum_zero] at hn
  exact lt_irrefl 0 hn

lemma D4_neighbor_geometry (u : D4) :
    (∀ v : D4, v ≠ u → (2 : ℝ) ≤ dist (u : E4) (v : E4) ^ 2) ∧
    ∃ F : Finset D4, F.card = 24 ∧ u ∉ F ∧ ∀ v ∈ F, dist (u : E4) (v : E4) ^ 2 = 2 := by
  obtain ⟨zu, hzu, huev⟩ := u.2
  constructor
  · intro v hne
    obtain ⟨zv, hzv, hvev⟩ := v.2
    have hdiff_ne : ∃ i : Fin 4, zu i ≠ zv i := by
      by_contra hall; push Not at hall
      apply hne; ext i; rw [hzv i, hzu i, hall i]
    have hdiff_ev : Even (∑ i : Fin 4, (zu i - zv i)) := by
      simp only [Finset.sum_sub_distrib]; exact huev.sub hvev
    have hsum_sq_ge2 : (2 : ℤ) ≤ ∑ i : Fin 4, (zu i - zv i) ^ 2 := by
      obtain ⟨i₀, hi₀⟩ := hdiff_ne
      have hne0 : zu i₀ - zv i₀ ≠ 0 := sub_ne_zero.mpr hi₀
      have hsq_pos : (1 : ℤ) ≤ (zu i₀ - zv i₀) ^ 2 := by
        have habs := Int.one_le_abs hne0
        nlinarith [sq_abs (zu i₀ - zv i₀)]
      have hsq_ge1 : (1 : ℤ) ≤ ∑ i : Fin 4, (zu i - zv i) ^ 2 :=
        hsq_pos.trans (Finset.single_le_sum (f := fun i => (zu i - zv i) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ i₀))
      have hpar : (∑ i : Fin 4, (zu i - zv i) ^ 2) % 2 = 0 := by
        have h1 : ∀ a : ℤ, (a ^ 2) % 2 = a % 2 := fun a => by
          rcases Int.emod_two_eq_zero_or_one a with h | h <;> simp [sq, Int.mul_emod, h]
        have h2 : (∑ i : Fin 4, (zu i - zv i) ^ 2) % 2 = (∑ i : Fin 4, (zu i - zv i)) % 2 := by
          simp only [Fin.sum_univ_four]
          have a0 := h1 (zu 0 - zv 0); have a1 := h1 (zu 1 - zv 1)
          have a2 := h1 (zu 2 - zv 2); have a3 := h1 (zu 3 - zv 3)
          omega
        rw [h2, Int.even_iff.mp hdiff_ev]
      omega
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    have heq : ∑ i : Fin 4, ‖((u : E4) - (v : E4)) i‖ ^ 2 =
        ((∑ i : Fin 4, (zu i - zv i) ^ 2 : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hzu i, hzv i]
    rw [heq]; exact_mod_cast hsum_sq_ge2
  · have hcard24 : d4Shell2Int.card = 24 := by decide
    have hroot_props : ∀ r ∈ d4Shell2Int, Even (∑ i : Fin 4, r i) ∧ (∑ i : Fin 4, r i ^ 2) = 2 := by
      intro r hr
      have h1 : (∑ i : Fin 4, r i) % 2 = 0 ∧ (∑ i : Fin 4, r i ^ 2) = 2 := by
        revert r hr; decide
      exact ⟨Int.even_iff.mpr h1.1, h1.2⟩
    let mkV (r : Fin 4 → ℤ) (hr : r ∈ d4Shell2Int) : D4 :=
      ⟨(u : E4) + intVec r, ⟨fun i => zu i + r i, fun i => by simp [hzu i, intVec], by
        simp only [Finset.sum_add_distrib]
        exact huev.add (hroot_props r hr).1⟩⟩
    let F : Finset D4 := d4Shell2Int.attach.image fun r => mkV r.1 r.2
    have hinj : Function.Injective fun r : {r // r ∈ d4Shell2Int} => mkV r.1 r.2 := by
      intro r₁ r₂ h
      ext i
      have h1 := congr_arg (fun x : D4 => (x : E4) i) h
      simp only [mkV, PiLp.add_apply, intVec] at h1
      have h2 : (r₁.1 i : ℝ) = (r₂.1 i : ℝ) := by linarith
      exact_mod_cast h2
    refine ⟨F, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hcard24]
    · intro huF
      obtain ⟨⟨r, hr⟩, _, hreq⟩ := Finset.mem_image.mp huF
      have h0 : intVec r = 0 := by
        have h1 := congr_arg Subtype.val hreq
        simp only [mkV] at h1
        exact add_eq_left.mp h1
      have hsq0 : ∑ i : Fin 4, r i ^ 2 = 0 := by
        have hzero : ∀ i : Fin 4, r i = 0 := fun i => by
          have := congr_arg (fun x : E4 => x i) h0
          simp only [intVec, PiLp.zero_apply] at this
          exact_mod_cast this
        simp [hzero]
      linarith [(hroot_props r hr).2]
    · intro v hvF
      obtain ⟨⟨r, hr⟩, _, rfl⟩ := Finset.mem_image.mp hvF
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
      have heq : ∑ i : Fin 4, ‖((u : E4) - ((u : E4) + intVec r)) i‖ ^ 2 =
          ((∑ i : Fin 4, r i ^ 2 : ℤ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [intVec, Real.norm_eq_abs]
      rw [heq, (hroot_props r hr).2]; norm_num

lemma vague_to_rigid_implies_eventually_window {X : ℕ → Config} {Y : Config}
    (hv : Config.Vague X Y) (hY : Y.Rigid) {e₀ r₀ : ℝ} (he₀ : 0 < e₀) (_hr₀ : 0 < r₀) :
    ∀ᶠ (n : ℕ) in atTop, Window (X n) e₀ r₀ 0 := by
  obtain ⟨gY, eY, heY⟩ := hY
  let badR : Finset ℝ := (Y.window (r₀ + 5)).image fun j => ‖Y.pos j‖
  have hex_Rbuf : ∃ Rbuf : ℝ, r₀ + 3 < Rbuf ∧ Rbuf < r₀ + 4 ∧ ∀ j : Y.Site, ‖Y.pos j‖ ≠ Rbuf := by
    have hinf : (Set.Ioo (r₀ + 3) (r₀ + 4)).Infinite := Set.Ioo_infinite (by linarith)
    obtain ⟨Rbuf, hR_in, hR_not⟩ := (hinf.sdiff badR.finite_toSet).nonempty
    refine ⟨Rbuf, hR_in.1, hR_in.2, fun j hj => hR_not ?_⟩
    refine Finset.mem_image.mpr ⟨j, mem_window.mpr ?_, hj⟩
    linarith [hR_in.2]
  obtain ⟨Rbuf, hR_lo, hR_hi, _⟩ := hex_Rbuf
  let FY : Finset Y.Site := Y.window Rbuf
  have hY_sep : ∀ j₁ j₂ : Y.Site, j₁ ≠ j₂ → Real.sqrt 2 ≤ dist (Y.pos j₁) (Y.pos j₂) := by
    intro j₁ j₂ hne
    have h2 := (D4_neighbor_geometry (eY j₁)).1 (eY j₂) (fun h => hne (eY.injective h.symm))
    rw [heY j₁, heY j₂, gY.dist_eq]
    have h1 : Real.sqrt 2 ^ 2 ≤ dist (eY j₁ : E4) (eY j₂ : E4) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; linarith
    nlinarith [Real.sqrt_nonneg 2, dist_nonneg (x := (eY j₁ : E4)) (y := (eY j₂ : E4))]
  let margin : ℝ :=
    if hne : FY.Nonempty then
      (FY.image fun j => Rbuf - ‖Y.pos j‖).min' (hne.image _)
    else 1
  have hmargin_pos : 0 < margin := by
    dsimp only [margin]
    split_ifs with hne
    · rw [Finset.lt_min'_iff]
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      linarith [mem_window.mp hj]
    · norm_num
  have hρ_exists : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧ ρ < margin / 2 ∧
      2 - e₀ ≤ (Real.sqrt 2 - 2 * ρ) ^ 2 ∧
      (Real.sqrt 2 + 2 * ρ) ^ 2 ≤ 2 + e₀ := by
    let ρ : ℝ := min (1 / 8) (min (margin / 4) (min (e₀ / 16) (1 / 16)))
    have hρ : 0 < ρ := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
    have hρ1 : ρ ≤ 1 / 8 := min_le_left _ _
    have hρm : ρ ≤ margin / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hρe : ρ ≤ e₀ / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hρ16 : ρ ≤ 1 / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsq2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine ⟨ρ, hρ, by linarith, by linarith, ?_, ?_⟩
    · nlinarith [hsq2, hsq2_sq, Real.sqrt_nonneg 2]
    · nlinarith [hsq2, hsq2_sq, Real.sqrt_nonneg 2]
  obtain ⟨ρ, hρ_pos, hρ_lt, hρ_marg, hρ_lo, hρ_hi⟩ := hρ_exists
  have hball_one : ∀ j ∈ FY, ∀ᶠ (n : ℕ) in atTop,
      (∃ i : (X n).Site, dist ((X n).pos i) (Y.pos j) < ρ) ∧
      (∀ i₁ i₂ : (X n).Site, dist ((X n).pos i₁) (Y.pos j) < ρ →
        dist ((X n).pos i₂) (Y.pos j) < ρ → i₁ = i₂) := by
    intro j hj
    have hnear := vague_eventually_near_site hv j hρ_pos
    let y := Y.pos j
    let fhi : E4 → ℝ := fun x => max 0 (min 1 (2 - dist x y / ρ))
    have hfhi_cont : Continuous fhi :=
      continuous_const.max (continuous_const.min (continuous_const.sub ((continuous_id.dist continuous_const).div_const ρ)))
    have hfhi_zero : ∀ x, 2 * ρ ≤ dist x y → fhi x = 0 := fun x hx => by
      have : 2 ≤ dist x y / ρ := (le_div_iff₀ hρ_pos).mpr (by linarith)
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    have hfhi_one : ∀ x, dist x y ≤ ρ → fhi x = 1 := fun x hx => by
      have : dist x y / ρ ≤ 1 := (div_le_one hρ_pos).mpr hx
      dsimp only [fhi]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have hfhi_supp : HasCompactSupport fhi :=
      HasCompactSupport.intro (isCompact_closedBall y (2 * ρ)) fun x hx =>
        hfhi_zero x (le_of_not_ge (Metric.mem_closedBall.not.mp hx))
    have hfhi_Y : (∑' k : Y.Site, fhi (Y.pos k)) = 1 := by
      rw [tsum_eq_single j]
      · exact hfhi_one y (by simpa using hρ_pos.le)
      · intro k hkj
        apply hfhi_zero
        have hsep := hY_sep k j hkj
        have hsq2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
    have hev_lt2 : ∀ᶠ (n : ℕ) in atTop, (∑' i : (X n).Site, fhi ((X n).pos i)) < 2 := by
      have hlim := hv fhi hfhi_cont hfhi_supp
      rw [hfhi_Y] at hlim
      exact hlim.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hnear, hev_lt2] with n hn_ex hn_lt2
    refine ⟨hn_ex, fun i₁ i₂ h1 h2 => ?_⟩
    by_contra hne
    have hfin : (Function.support fun i : (X n).Site => fhi ((X n).pos i)).Finite := by
      refine ((X n).finite (‖y‖ + 2 * ρ + 1)).subset fun i hi => ?_
      change ‖(X n).pos i‖ < ‖y‖ + 2 * ρ + 1
      have hlt : dist ((X n).pos i) y < 2 * ρ := by
        by_contra hge; exact hi (hfhi_zero _ (le_of_not_gt hge))
      have htri := dist_triangle ((X n).pos i) y 0
      simp only [dist_zero_right] at htri; linarith
    have hsum : Summable fun i : (X n).Site => fhi ((X n).pos i) :=
      summable_of_ne_finset_zero (s := hfin.toFinset) fun i hi => by
        by_contra h; exact hi (hfin.mem_toFinset.mpr h)
    have hge2 : (2 : ℝ) ≤ ∑' i : (X n).Site, fhi ((X n).pos i) := by
      calc (2 : ℝ) = fhi ((X n).pos i₁) + fhi ((X n).pos i₂) := by
            rw [hfhi_one _ h1.le, hfhi_one _ h2.le]; norm_num
        _ = ∑ i ∈ ({i₁, i₂} : Finset (X n).Site), fhi ((X n).pos i) := by
            rw [Finset.sum_pair hne]
        _ ≤ ∑' i : (X n).Site, fhi ((X n).pos i) :=
            hsum.sum_le_tsum _ (fun i _ => le_max_left _ _)
    linarith
  have htotal_le : ∀ᶠ (n : ℕ) in atTop,
      ((X n).window (Rbuf - ρ / 2)).card ≤ FY.card := by
    let g : E4 → ℝ := fun x => max 0 (min 1 ((Rbuf - ‖x‖) / (ρ / 2)))
    have hg_cont : Continuous g :=
      continuous_const.max (continuous_const.min ((continuous_const.sub continuous_norm).div_const _))
    have hg_zero : ∀ x, Rbuf ≤ ‖x‖ → g x = 0 := fun x hx =>
      max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
    have hg_one : ∀ x, ‖x‖ ≤ Rbuf - ρ / 2 → g x = 1 := fun x hx => by
      have : 1 ≤ (Rbuf - ‖x‖) / (ρ / 2) := (one_le_div (by positivity)).mpr (by linarith)
      dsimp only [g]; rw [min_eq_left this, max_eq_right zero_le_one]
    have hg_supp : HasCompactSupport g :=
      HasCompactSupport.intro (isCompact_closedBall (0 : E4) Rbuf) fun x hx => by
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        exact hg_zero x (le_of_not_ge hx)
    have hg_Y : (∑' j : Y.Site, g (Y.pos j)) = (FY.card : ℝ) := by
      rw [tsum_eq_sum (s := FY)]
      · calc ∑ j ∈ FY, g (Y.pos j) = ∑ _j ∈ FY, (1 : ℝ) := Finset.sum_congr rfl fun j hj => by
              apply hg_one
              have hle : margin ≤ Rbuf - ‖Y.pos j‖ := by
                have hne : FY.Nonempty := ⟨j, hj⟩
                dsimp only [margin]; simp only [hne, ↓reduceDIte]
                exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
              linarith
          _ = (FY.card : ℝ) := by simp
      · intro j hj
        apply hg_zero
        exact le_of_not_gt fun hlt => hj (mem_window.mpr hlt)
    have hlim := hv g hg_cont hg_supp
    rw [hg_Y] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds (by linarith : (FY.card : ℝ) < (FY.card : ℝ) + 1 / 2))] with n hn
    have hcard_le : (((X n).window (Rbuf - ρ / 2)).card : ℝ) ≤ ∑' i : (X n).Site, g ((X n).pos i) := by
      have hfin : (Function.support fun i : (X n).Site => g ((X n).pos i)).Finite :=
        ((X n).finite Rbuf).subset fun i hi => by
          by_contra hge; exact hi (hg_zero _ (le_of_not_gt hge))
      have hsum : Summable fun i : (X n).Site => g ((X n).pos i) :=
        summable_of_ne_finset_zero (s := hfin.toFinset) fun i hi => by
          by_contra h; exact hi (hfin.mem_toFinset.mpr h)
      calc (((X n).window (Rbuf - ρ / 2)).card : ℝ)
          = ∑ _i ∈ (X n).window (Rbuf - ρ / 2), (1 : ℝ) := by simp
        _ = ∑ i ∈ (X n).window (Rbuf - ρ / 2), g ((X n).pos i) :=
            Finset.sum_congr rfl fun i hi => (hg_one _ (mem_window.mp hi).le).symm
        _ ≤ ∑' i : (X n).Site, g ((X n).pos i) := hsum.sum_le_tsum _ (fun i _ => le_max_left _ _)
    have hlt : (((X n).window (Rbuf - ρ / 2)).card : ℝ) < (FY.card : ℝ) + 1 / 2 := lt_of_le_of_lt hcard_le hn
    have hnat : ((X n).window (Rbuf - ρ / 2)).card < FY.card + 1 := by
      exact_mod_cast (by push_cast; linarith : (((X n).window (Rbuf - ρ / 2)).card : ℝ) < ((FY.card + 1 : ℕ) : ℝ))
    omega
  have hall_FY : ∀ᶠ (n : ℕ) in atTop, ∀ j ∈ FY,
      (∃ i : (X n).Site, dist ((X n).pos i) (Y.pos j) < ρ) ∧
      (∀ i₁ i₂ : (X n).Site, dist ((X n).pos i₁) (Y.pos j) < ρ →
        dist ((X n).pos i₂) (Y.pos j) < ρ → i₁ = i₂) := by
    revert hball_one
    induction FY using Finset.induction_on with
    | empty => intro _; exact Eventually.of_forall fun _ _ h => (Finset.notMem_empty _ h).elim
    | @insert a s ha ih =>
      intro hball_ins
      have h1 := hball_ins a (Finset.mem_insert_self a s)
      have h2 := ih (fun j hj => hball_ins j (Finset.mem_insert_of_mem hj))
      filter_upwards [h1, h2] with n ha' hs' j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact ha'
      · exact hs' j hjs
  filter_upwards [hall_FY, htotal_le] with n hmatch hcard_le
  let partner (j : FY) : (X n).Site := (hmatch j.1 j.2).1.choose
  have hpartner_dist (j : FY) : dist ((X n).pos (partner j)) (Y.pos j.1) < ρ :=
    (hmatch j.1 j.2).1.choose_spec
  have hpartner_in (j : FY) : partner j ∈ (X n).window (Rbuf - ρ / 2) := by
    rw [mem_window]
    have hle : margin ≤ Rbuf - ‖Y.pos j.1‖ := by
      have hne : FY.Nonempty := ⟨j.1, j.2⟩
      dsimp only [margin]; simp only [hne, ↓reduceDIte]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j.1, j.2, rfl⟩)
    have htri := dist_triangle ((X n).pos (partner j)) (Y.pos j.1) 0
    simp only [dist_zero_right] at htri
    linarith [hpartner_dist j]
  have hpartner_inj : Function.Injective partner := by
    intro j₁ j₂ heq
    by_contra hne
    have hsep := hY_sep j₁.1 j₂.1 (fun h => hne (Subtype.ext h))
    have h1 := hpartner_dist j₁
    have h2 := hpartner_dist j₂
    rw [heq] at h1
    have htri := dist_triangle (Y.pos j₁.1) ((X n).pos (partner j₂)) (Y.pos j₂.1)
    have h1' : dist (Y.pos j₁.1) ((X n).pos (partner j₂)) < ρ := by rwa [dist_comm]
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hpartner_surj : ∀ i ∈ (X n).window (Rbuf - ρ / 2), ∃ j : FY, partner j = i := by
    let img : Finset (X n).Site := Finset.univ.image partner
    have himg_sub : img ⊆ (X n).window (Rbuf - ρ / 2) := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact hpartner_in j
    have himg_card : img.card = FY.card := by
      rw [Finset.card_image_of_injective _ hpartner_inj, Finset.card_univ, Fintype.card_coe]
    have heq_set : img = (X n).window (Rbuf - ρ / 2) :=
      Finset.eq_of_subset_of_card_le himg_sub (by omega)
    intro i hi
    rw [← heq_set] at hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨j, rfl⟩
  intro i hi
  rw [dist_zero_right] at hi
  have hi_win : i ∈ (X n).window (Rbuf - ρ / 2) := mem_window.mpr (by linarith)
  obtain ⟨j, rfl⟩ := hpartner_surj i hi_win
  constructor
  · intro k hne
    by_cases hk : k ∈ (X n).window (Rbuf - ρ / 2)
    · obtain ⟨j', rfl⟩ := hpartner_surj k hk
      have hjj' : j.1 ≠ j'.1 := fun h => hne (by rw [Subtype.ext h])
      have hsep := hY_sep j.1 j'.1 hjj'
      have htri1 := dist_triangle (Y.pos j.1) ((X n).pos (partner j)) (Y.pos j'.1)
      have htri2 := dist_triangle ((X n).pos (partner j)) ((X n).pos (partner j')) (Y.pos j'.1)
      have hj1 : dist (Y.pos j.1) ((X n).pos (partner j)) < ρ := by
        rw [dist_comm]; exact hpartner_dist j
      have hdist_ge : Real.sqrt 2 - 2 * ρ ≤ dist ((X n).pos (partner j)) ((X n).pos (partner j')) := by
        linarith [hj1, hpartner_dist j']
      have hnn : 0 ≤ Real.sqrt 2 - 2 * ρ := by
        have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      exact hρ_lo.trans (pow_le_pow_left₀ hnn hdist_ge 2)
    · have hk_out : Rbuf - ρ / 2 ≤ ‖(X n).pos k‖ := le_of_not_gt fun h => hk (mem_window.mpr h)
      have htri := dist_triangle ((X n).pos k) ((X n).pos (partner j)) 0
      simp only [dist_zero_right] at htri
      rw [dist_comm] at htri
      have hdist_ge2 : (2 : ℝ) ≤ dist ((X n).pos (partner j)) ((X n).pos k) := by linarith
      have hsq : (2 : ℝ) ≤ dist ((X n).pos (partner j)) ((X n).pos k) ^ 2 := by nlinarith
      linarith
  · obtain ⟨FD, hFD_card, hj_not, hFD_dist⟩ := (D4_neighbor_geometry (eY j.1)).2
    have hnb_in_FY : ∀ u ∈ FD, eY.symm u ∈ FY := by
      intro u hu
      rw [mem_window]
      have hdY : dist (Y.pos j.1) (Y.pos (eY.symm u)) = Real.sqrt 2 := by
        rw [heY j.1, heY (eY.symm u), Equiv.apply_symm_apply, gY.dist_eq]
        have hsq := hFD_dist u hu
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith [dist_nonneg (x := (eY j.1 : E4)) (y := (u : E4)), Real.sqrt_nonneg 2]
      have hsq2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have htri1 := dist_triangle (Y.pos (eY.symm u)) (Y.pos j.1) 0
      have htri2 := dist_triangle (Y.pos j.1) ((X n).pos (partner j)) 0
      simp only [dist_zero_right] at htri1 htri2
      rw [dist_comm (Y.pos (eY.symm u))] at htri1
      rw [dist_comm (Y.pos j.1)] at htri2
      linarith [hpartner_dist j]
    let FX : Finset (X n).Site := FD.attach.image fun u => partner ⟨eY.symm u.1, hnb_in_FY u.1 u.2⟩
    have hFX_inj : Function.Injective fun u : {u // u ∈ FD} => partner ⟨eY.symm u.1, hnb_in_FY u.1 u.2⟩ := by
      intro u₁ u₂ h
      have h1 := congr_arg Subtype.val (hpartner_inj h)
      exact Subtype.ext (eY.symm.injective h1)
    refine ⟨FX, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hFX_inj, Finset.card_attach, hFD_card]
    · intro hmem
      obtain ⟨⟨u, hu⟩, _, heq⟩ := Finset.mem_image.mp hmem
      have h1 := congr_arg Subtype.val (hpartner_inj heq)
      have : u = eY j.1 := by rw [← h1, Equiv.apply_symm_apply]
      exact hj_not (this ▸ hu)
    · intro k hk
      obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp hk
      have hdY : dist (Y.pos j.1) (Y.pos (eY.symm u)) = Real.sqrt 2 := by
        rw [heY j.1, heY (eY.symm u), Equiv.apply_symm_apply, gY.dist_eq]
        have hsq := hFD_dist u hu
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith [dist_nonneg (x := (eY j.1 : E4)) (y := (u : E4)), Real.sqrt_nonneg 2]
      have htri1 := dist_triangle ((X n).pos (partner j)) (Y.pos j.1) ((X n).pos (partner ⟨eY.symm u, hnb_in_FY u hu⟩))
      have htri2 := dist_triangle (Y.pos j.1) (Y.pos (eY.symm u)) ((X n).pos (partner ⟨eY.symm u, hnb_in_FY u hu⟩))
      rw [dist_comm (Y.pos (eY.symm u))] at htri2
      have hdist_le : dist ((X n).pos (partner j)) ((X n).pos (partner ⟨eY.symm u, hnb_in_FY u hu⟩)) ≤
          Real.sqrt 2 + 2 * ρ := by
        linarith [hpartner_dist j, hpartner_dist ⟨eY.symm u, hnb_in_FY u hu⟩]
      exact (pow_le_pow_left₀ dist_nonneg hdist_le 2).trans hρ_hi

end HalfIntegralGap.VagueInfra
