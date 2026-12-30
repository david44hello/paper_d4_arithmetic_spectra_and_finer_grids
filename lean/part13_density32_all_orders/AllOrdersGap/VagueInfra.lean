-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Statements
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.PSeries

/-!
# Vague Convergence and Schwartz-Gap Compactness Infrastructure

The compactness proof for counting measures under the unit gap uses a
uniform count bound and convergence on Schwartz tests. It adapts arguments
from the companion developments for G and H and is used in the proof of
rigidity from one approximate patch.
-/

@[expose] public section
noncomputable section

namespace AllOrdersGap.VagueInfra

open Real Filter MeasureTheory FourierTransform
open scoped InnerProductSpace SchwartzMap ContDiff Topology Classical

lemma mem_window {X : Config} {r : ℝ} {i : X.Site} :
    i ∈ X.window r ↔ ‖X.pos i‖ < r := by
  simp [Config.window]

/-- Rigidly rotate/isometrically transform a configuration by `g : E4 ≃ᵢ E4`. -/
def _root_.AllOrdersGap.Config.mapIso (X : Config) (g : E4 ≃ᵢ E4) : Config where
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
    (X.mapIso O.toIsometryEquiv).UnitGap := by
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
    have hmp : MeasurePreserving O volume volume := O.measurePreserving
    rw [← hmp.integral_comp O.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z => Complex.exp (((-2 * π * ⟪z, O x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f z)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change Complex.exp (((-2 * π * ⟪y, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f (O y) =
      Complex.exp (((-2 * π * ⟪O y, O x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f (O y)
    rw [O.inner_map_map]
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
    change f (x + t) = 0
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
  change (∫ y : E4, probeBump y * probeBump (x - y)) = 0
  simp only [hzero, integral_zero]

private lemma probeSquare_fourier (x : E4) : ((𝓕 probeSquare) x).re = ((𝓕 probeBump) x).re ^ 2 := by
  unfold probeSquare
  rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
  change ((𝓕 probeBump) x * (𝓕 probeBump) x).re = _
  rw [Complex.mul_re, probeBump_fourier_im x, zero_mul, sub_zero, sq]

/-- Uniform window-3 count bound for ALL unit-gap configurations (§6). -/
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
        have hMz := hM (-(intVec z))
        have hle : (W z).card ≤ M + 1 := hMz.trans (Nat.le_succ M)
        exact_mod_cast hle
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
    have decode (j j' : ℕ) (x : ↥((X k).window j)) (y : ↥((X k).window j'))
        (h : (j, (number j x).val) = (j', (number j' y).val)) : x.val = y.val := by
      have hjk : j = j' := congrArg Prod.fst h
      subst j'
      exact congrArg Subtype.val ((number j).injective (Fin.ext (congrArg Prod.snd h)))
    have hinj : Function.Injective label := fun i₁ i₂ h => decode (r i₁) (r i₂) _ _ h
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
      change (r i : ℝ) ≤ ‖(F (label i)).2‖ + 1
      rw [hon]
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
    · obtain ⟨n, hn⟩ := ((hlive_ev i).mono fun n (h : (F (s n) i).1 = (G i).1) => h.trans hi).exists
      exact (hF (s n)).rank i hn
    · exact ge_of_tendsto ((hpos_lim i).norm.add_const 1)
        ((hlive_ev i).mono fun n (hn : (F (s n) i).1 = (G i).1) => (hF (s n)).far i (hn.trans hi))
  have hYfin (r : ℝ) : {i : SlotLive G | ‖(G i.val).2‖ < r}.Finite := by
    obtain ⟨M, hM⟩ := exists_nat_gt (r + 1)
    refine ((slotFront N M).finite_toSet.preimage Subtype.val_injective.injOn).subset fun i hi => ?_
    change i.val ∈ slotFront N M
    have hi' : ‖(G i.1).2‖ < r := hi
    have hltM : (i.1.1 : ℝ) < (M : ℝ) := (hG.far i.1 i.2).trans_lt (by linarith)
    exact Finset.mem_biUnion.mpr ⟨i.1.1,
      Finset.mem_range.mpr (by exact_mod_cast hltM),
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
    have hpt : ∀ i ∈ slotFront N M, Tendsto (fun n => onSlot (F (s n)) f i) atTop (𝓝 (onSlot G f i)) := by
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
    exact Finset.induction_on (slotFront N M) (by simp)
      (fun a t hat ih hpt' => by
        simp only [Finset.sum_insert hat]
        exact (hpt' a (Finset.mem_insert_self a t)).add
          (ih fun i hi => hpt' i (Finset.mem_insert_of_mem hi))) hpt
  exact hlim.congr fun n => (hwin_sum (hF (s n)) (hr (s n)) hm).symm

/-! ## 4. Schwartz Vague Limit & `unitGap_vague_compact` -/

private def schwartzWeight (f : 𝓢(E4, ℂ)) (x : E4) : ℝ := (1 + ‖x‖) * ‖f x‖

private lemma schwartz_sq_series : Summable (fun j : ℕ => (1 : ℝ) / (1 + (j : ℝ)) ^ 2) := by
  have hs : Summable (fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2) := by
    simpa only [Real.rpow_natCast] using (Real.summable_one_div_nat_rpow (p := ((2 : ℕ) : ℝ))).mpr (by norm_num)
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
    have hadd := hr'.add (hi'.mul (tendsto_const_nhds (x := Complex.I)))
    have heq : (fun n : ℕ => ((Complex.ofReal ∘ fun n => (∑' i : (X n).Site, g ((X n).pos i)).re) n +
        (Complex.ofReal ∘ fun n => (∑' i : (X n).Site, g ((X n).pos i)).im) n * Complex.I)) =
        (fun n : ℕ => ∑' i : (X n).Site, g ((X n).pos i)) := by
      funext n; exact Complex.re_add_im _
    simpa only [heq, Complex.re_add_im] using hadd
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε / 3) hε3] with n hn
  have hlast : dist (∑' i : Y.Site, g (Y.pos i)) (∑' i : Y.Site, f (Y.pos i)) ≤ ε / 3 := by
    rw [dist_comm]; exact hdist Y hY
  have htri1 := dist_triangle (∑' i : (X n).Site, f ((X n).pos i))
    (∑' i : (X n).Site, g ((X n).pos i)) (∑' i : Y.Site, f (Y.pos i))
  have htri2 := dist_triangle (∑' i : (X n).Site, g ((X n).pos i))
    (∑' i : Y.Site, g (Y.pos i)) (∑' i : Y.Site, f (Y.pos i))
  linarith [hdist (X n) (hX n)]

/-- **Main compactness theorem for `UnitGap` sequences (§6 `One patch`):**
Every sequence `X : ℕ → Config` with `∀ n, (X n).UnitGap` has a vaguely convergent
subsequence to a `TranslationBounded` configuration `Y` with `Y.UnitGap`. -/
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
    have hconst : ∀ k, (∑' i : (X (s k)).Site, (𝓕 f) ((X (s k)).pos i)) = (1 / 2 : ℂ) * f 0 :=
      fun k => (hgap (s k) f hk hsupp).tsum_eq
    have hlim' : Tendsto (fun _ : ℕ => (1 / 2 : ℂ) * f 0) atTop (𝓝 (∑' i : Y.Site, (𝓕 f) (Y.pos i))) :=
      hlim.congr hconst
    rw [← tendsto_nhds_unique hlim' tendsto_const_nhds]
    exact hsum.hasSum

end AllOrdersGap.VagueInfra
