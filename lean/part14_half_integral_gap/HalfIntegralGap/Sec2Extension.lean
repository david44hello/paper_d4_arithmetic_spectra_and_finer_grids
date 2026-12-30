-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HalfIntegralGap.Statements
public import HalfIntegralGap.LatticeCommon
public import HalfIntegralGap.VagueInfra
public import HalfIntegralGap.Sec2Discriminant
public import HalfIntegralGap.Sec3Covol11_13
public import HalfIntegralGap.Sec4PrimeDenom
public import HalfIntegralGap.Sec4Covol3
public import HalfIntegralGap.Sec5Covol5_7
public import HalfIntegralGap.Sec6TwoShell
public import HalfIntegralGap.Sec6GapClass
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.PSeries
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Section 2 (Part 1) & Global Exact Half-Integrality Rigidity (`ExactHalfIntStmt`)

Proves:
1. `sec2_integral_extension`: From a translation-bounded unit-gap `AllHalfInt` configuration `X`
   (using `AA_UnitGapSimple`, `AQ_FiniteAlphabetSpectrum`, and `isolated_origin_rational`),
   after translating one site to `0`, there exists a maximal even integral rank-4 lattice `M`
   with basis `b` and integer covolume `1 ≤ d ≤ 32` (`det G = d²`) such that:
   - `X` (translated) lies on `M / 2` with binary occupation array `a : ℤ⁴ → ℤ`;
   - `HasIsolatedOriginMass a (d / 32)` and `ArrayHasUnitGapForBasis b hb.1 a`;
   - `∀ w ∈ dualLattice b, w ≠ 0 → 1 ≤ ‖2 • w‖²`;
   - If `d < 32`, the unoccupied sites of `M / 2` form a translation-bounded counting measure
     `Z` with `ScaledUnitGap Z (16 / d - 1 / 2)`.
2. `exact_half_int_rigidity`: Combines `sec2_integral_extension` with §§2–6 to prove
   `ExactHalfIntStmt`!
-/

@[expose] public section
noncomputable section

namespace HalfIntegralGap.Sec2Extension

open Real MeasureTheory Filter FourierTransform HalfIntegralGap.LatticeCommon
open HalfIntegralGap.VagueInfra HalfIntegralGap.Sec2Discriminant
open HalfIntegralGap.Sec3Covol11_13 HalfIntegralGap.Sec4PrimeDenom
open HalfIntegralGap.Sec4Covol3 HalfIntegralGap.Sec5Covol5_7
open HalfIntegralGap.Sec6TwoShell HalfIntegralGap.Sec6GapClass
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical

/-! ## Part 1: Compactly Supported Smooth Radial Bumps and Positive-Fourier Probe -/

private def mkRadialBump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : ℝ) :=
  { rIn := (r / 4) ^ 2
    rOut := (r / 2) ^ 2
    rIn_pos := by positivity
    rIn_lt_rOut := by nlinarith }

private def bumpAt (r : ℝ) (hr : 0 < r) : 𝓢(E4, ℂ) :=
  let b := mkRadialBump r hr
  HasCompactSupport.toSchwartzMap
    (f := fun ξ : E4 => ((b (‖ξ‖ ^ 2) : ℝ) : ℂ))
    (by
      rw [HasCompactSupport]
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) (r / 2))
        (isClosed_tsupport _) ?_
      refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
      simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hξ
      have hlt : ‖ξ‖ ^ 2 < b.rOut := by
        by_contra hge; push Not at hge
        exact hξ (b.zero_of_le_dist (by simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg ‖ξ‖)] using hge))
      simp only [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖ξ‖ ^ 2 < (r / 2) ^ 2 := hlt
      nlinarith [norm_nonneg ξ])
    (Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (Function.hasTemperateGrowth_norm_sq E4).1))

private lemma bumpAt_apply (r : ℝ) (hr : 0 < r) (ξ : E4) :
    bumpAt r hr ξ = ((mkRadialBump r hr (‖ξ‖ ^ 2) : ℝ) : ℂ) := rfl

private lemma bumpAt_zero (r : ℝ) (hr : 0 < r) : bumpAt r hr 0 = 1 := by
  rw [bumpAt_apply, norm_zero, zero_pow two_ne_zero]
  have h1 : mkRadialBump r hr 0 = 1 :=
    (mkRadialBump r hr).one_of_mem_closedBall (Metric.mem_closedBall_self (mkRadialBump r hr).rIn_pos.le)
  simp [h1]

private lemma bumpAt_eq_zero_of_le (r : ℝ) (hr : 0 < r) {ξ : E4} (hξ : r / 2 ≤ ‖ξ‖) :
    bumpAt r hr ξ = 0 := by
  rw [bumpAt_apply, Complex.ofReal_eq_zero]
  apply (mkRadialBump r hr).zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖ξ‖)]
  exact pow_le_pow_left₀ (by positivity) hξ 2

private lemma bumpAt_tsupport_subset_closedBall (r : ℝ) (hr : 0 < r) :
    tsupport (bumpAt r hr) ⊆ Metric.closedBall (0 : E4) (r / 2) := by
  refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  exact hξ (bumpAt_eq_zero_of_le r hr hgt.le)

private lemma bumpAt_tsupport_subset_ball (r : ℝ) (hr : 0 < r) :
    tsupport (bumpAt r hr) ⊆ Metric.ball (0 : E4) r :=
  (bumpAt_tsupport_subset_closedBall r hr).trans (Metric.closedBall_subset_ball (by linarith))

private lemma bumpAt_hasCompactSupport (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (bumpAt r hr) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) (r / 2))
    (isClosed_tsupport _) (bumpAt_tsupport_subset_closedBall r hr)

private lemma bumpAt_fourier_im (r : ℝ) (hr : 0 < r) (x : E4) :
    ((𝓕 (bumpAt r hr)) x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul, bumpAt_apply, norm_neg, inner_neg_left,
    map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  simp only [mul_neg, neg_mul, Complex.ofReal_neg, neg_neg]

private def rawPosBump : 𝓢(E4, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ)
    (bumpAt (1 / 2) (by norm_num)) (bumpAt (1 / 2) (by norm_num))

private lemma rawPosBump_tsupport :
    tsupport rawPosBump ⊆ Metric.closedBall (0 : E4) (1 / 2) := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hxnorm
  apply hx
  unfold rawPosBump
  rw [SchwartzMap.convolution_apply]
  have hzero : ∀ y : E4, bumpAt (1 / 2) (by norm_num) y *
      bumpAt (1 / 2) (by norm_num) (x - y) = 0 := fun y => by
    by_cases hy : (1 / 2 : ℝ) / 2 ≤ ‖y‖
    · rw [bumpAt_eq_zero_of_le (1 / 2) (by norm_num) hy, zero_mul]
    · have hy' : ‖y‖ < (1 / 2 : ℝ) / 2 := lt_of_not_ge hy
      have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x - y) y
      rw [bumpAt_eq_zero_of_le (1 / 2) (by norm_num) (ξ := x - y) (by linarith), mul_zero]
  change (∫ y : E4, bumpAt (1 / 2) (by norm_num) y *
      bumpAt (1 / 2) (by norm_num) (x - y)) = 0
  simp_rw [hzero]; exact integral_zero _ _

private lemma rawPosBump_zero_pos :
    (rawPosBump 0).im = 0 ∧ 0 < (rawPosBump 0).re := by
  unfold rawPosBump
  rw [SchwartzMap.convolution_apply, MeasureTheory.convolution_def]
  have hterm : ∀ y : E4,
      (ContinuousLinearMap.mul ℂ ℂ) (bumpAt (1 / 2) (by norm_num) y)
        (bumpAt (1 / 2) (by norm_num) (0 - y)) =
      (((mkRadialBump (1 / 2) (by norm_num) (‖y‖ ^ 2) : ℝ) ^ 2 : ℝ) : ℂ) := fun y => by
    change bumpAt (1 / 2) (by norm_num) y * bumpAt (1 / 2) (by norm_num) (0 - y) = _
    rw [zero_sub, bumpAt_apply, bumpAt_apply, norm_neg, ← Complex.ofReal_mul, ← sq]
  have hint_eq : (∫ y : E4, (ContinuousLinearMap.mul ℂ ℂ) (bumpAt (1 / 2) (by norm_num) y)
        (bumpAt (1 / 2) (by norm_num) (0 - y))) =
      ∫ y : E4, (((mkRadialBump (1 / 2) (by norm_num) (‖y‖ ^ 2) : ℝ) ^ 2 : ℝ) : ℂ) :=
    integral_congr_ae (Eventually.of_forall hterm)
  rw [hint_eq]
  have hcast : (∫ y : E4, (((mkRadialBump (1 / 2) (by norm_num) (‖y‖ ^ 2) : ℝ) ^ 2 : ℝ) : ℂ)) =
      ((∫ y : E4, (mkRadialBump (1 / 2) (by norm_num) (‖y‖ ^ 2) : ℝ) ^ 2 : ℝ) : ℂ) := by
    exact integral_ofReal
  rw [hcast, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have hcont : Continuous (fun y : E4 => (mkRadialBump (1 / 2) (by norm_num) (‖y‖ ^ 2) : ℝ) ^ 2) := by
    have hc : Continuous (fun y : E4 => mkRadialBump (1 / 2) (by norm_num) (‖y‖ ^ 2)) :=
      (mkRadialBump (1 / 2) (by norm_num)).continuous.comp (continuous_norm.pow 2)
    exact hc.pow 2
  have hint : Integrable (fun y : E4 => (mkRadialBump (1 / 2) (by norm_num) (‖y‖ ^ 2) : ℝ) ^ 2) := by
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (1 / 4)) fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have h0 := bumpAt_eq_zero_of_le (1 / 2) (by norm_num) (by linarith : (1 / 2 : ℝ) / 2 ≤ ‖y‖)
    rw [bumpAt_apply, Complex.ofReal_eq_zero] at h0
    rw [h0]; norm_num
  refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : E4)) hcont hint
    (fun y => sq_nonneg _) ?_
  have h1 : mkRadialBump (1 / 2) (by norm_num) (‖(0 : E4)‖ ^ 2) = 1 := by
    rw [norm_zero, zero_pow two_ne_zero]
    exact (mkRadialBump (1 / 2) (by norm_num)).one_of_mem_closedBall
      (Metric.mem_closedBall_self (mkRadialBump (1 / 2) (by norm_num)).rIn_pos.le)
  rw [h1]; norm_num

private lemma rawPosBump_fourier_nonneg (x : E4) :
    0 ≤ ((𝓕 rawPosBump) x).re := by
  unfold rawPosBump
  rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
  change 0 ≤ ((𝓕 (bumpAt (1 / 2) (by norm_num))) x *
      (𝓕 (bumpAt (1 / 2) (by norm_num))) x).re
  rw [Complex.mul_re, bumpAt_fourier_im _ _ x, zero_mul, sub_zero, ← sq]
  exact sq_nonneg _

/-! ## Part 2: Lattice, Even-Integrality, PID Sublattice Basis, and Maximal Extension -/

private lemma even_norm_sq_of_evenBasis {b : Fin 4 → E4} (hb : EvenIntegralBasis b)
    {v : E4} (hv : v ∈ latticeSpan b) : ∃ k : ℤ, ‖v‖ ^ 2 = 2 * (k : ℝ) := by
  choose GZ hGZ using hb.2.2
  have hdiag : ∀ i : Fin 4, ∃ d : ℤ, ⟪b i, b i⟫_ℝ = 2 * (d : ℝ) := fun i => by
    obtain ⟨d, hd⟩ := hb.2.1 i; exact ⟨d, by rw [real_inner_self_eq_norm_sq, hd]⟩
  choose DZ hDZ using hdiag
  obtain ⟨n, rfl⟩ := hv
  unfold latticeShift
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine ⟨(∑ i : Fin 4, n i ^ 2 * DZ i) +
      (n 0 * n 1 * GZ 0 1 + n 0 * n 2 * GZ 0 2 + n 0 * n 3 * GZ 0 3 +
       n 1 * n 2 * GZ 1 2 + n 1 * n 3 * GZ 1 3 + n 2 * n 3 * GZ 2 3), ?_⟩
  simp only [Fin.sum_univ_four, hGZ]
  have hGsym : ∀ i j : Fin 4, GZ i j = GZ j i := fun i j => by
    have h1 := hGZ i j; have h2 := hGZ j i; rw [real_inner_comm] at h2
    exact_mod_cast (h1.symm.trans h2)
  have hD : ∀ i : Fin 4, (GZ i i : ℝ) = 2 * (DZ i : ℝ) := fun i => by linarith [hGZ i i, hDZ i]
  push_cast
  rw [show (GZ 1 0 : ℝ) = GZ 0 1 by exact_mod_cast (hGsym 0 1).symm,
      show (GZ 2 0 : ℝ) = GZ 0 2 by exact_mod_cast (hGsym 0 2).symm,
      show (GZ 3 0 : ℝ) = GZ 0 3 by exact_mod_cast (hGsym 0 3).symm,
      show (GZ 2 1 : ℝ) = GZ 1 2 by exact_mod_cast (hGsym 1 2).symm,
      show (GZ 3 1 : ℝ) = GZ 1 3 by exact_mod_cast (hGsym 1 3).symm,
      show (GZ 3 2 : ℝ) = GZ 2 3 by exact_mod_cast (hGsym 2 3).symm,
      hD 0, hD 1, hD 2, hD 3]
  ring

private lemma int_inner_of_evenBasis {b : Fin 4 → E4} (hb : EvenIntegralBasis b)
    {u v : E4} (hu : u ∈ latticeSpan b) (hv : v ∈ latticeSpan b) :
    ∃ m : ℤ, ⟪u, v⟫_ℝ = (m : ℝ) := by
  choose GZ hGZ using hb.2.2
  obtain ⟨nu, rfl⟩ := hu; obtain ⟨nv, rfl⟩ := hv
  refine ⟨∑ i : Fin 4, ∑ j : Fin 4, nu i * nv j * GZ i j, ?_⟩
  unfold latticeShift
  rw [sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, hGZ, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma zsmul_eq_real_smul (k : ℤ) (v : E4) : k • v = (k : ℝ) • v := by
  ext i; simp [zsmul_eq_mul]

private lemma latticeShift_single (b : Fin 4 → E4) (i : Fin 4) :
    latticeShift b (Pi.single i 1) = b i := by
  unfold latticeShift
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma latticeSpan_eq_zspan (b : Fin 4 → E4) :
    latticeSpan b = (Submodule.span ℤ (Set.range b) : Set E4) := by
  ext v
  constructor
  · rintro ⟨n, rfl⟩
    unfold latticeShift
    refine Submodule.sum_mem _ fun i _ => ?_
    have hmem : b i ∈ Submodule.span ℤ (Set.range b) := Submodule.subset_span ⟨i, rfl⟩
    rw [← zsmul_eq_real_smul]
    exact Submodule.smul_mem _ (n i) hmem
  · intro hv
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨n, rfl⟩ := hv
    refine ⟨n, ?_⟩
    unfold latticeShift
    refine Finset.sum_congr rfl fun i _ => zsmul_eq_real_smul (n i) (b i)

private lemma linearIndependent_int_of_real {b : Fin 4 → E4} (hb : LinearIndependent ℝ b) :
    LinearIndependent ℤ b := by
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro g hg i
  have hg' : ∑ j : Fin 4, (g j : ℝ) • b j = 0 := by
    simpa only [zsmul_eq_real_smul] using hg
  exact_mod_cast hb (fun j => (g j : ℝ)) hg' i

/-- Any `ℤ`-submodule `N` of `E4` sandwiched between a rank-4 lattice `y` and a discrete
ambient lattice `O = span_ℤ(w)` has an `ℝ`-linearly independent `ℤ`-basis of cardinality 4. -/
private lemma basis_of_rank4_sublattice
    {y w : Fin 4 → E4} (hy : LinearIndependent ℝ y) (hw : LinearIndependent ℝ w)
    (N : Submodule ℤ E4)
    (hyN : ∀ j : Fin 4, y j ∈ N)
    (hNw : N ≤ Submodule.span ℤ (Set.range w)) :
    ∃ b : Fin 4 → E4, LinearIndependent ℝ b ∧ latticeSpan b = (N : Set E4) := by
  let O : Submodule ℤ E4 := Submodule.span ℤ (Set.range w)
  have hwZ : LinearIndependent ℤ w := linearIndependent_int_of_real hw
  let bO : Module.Basis (Fin 4) ℤ O := Module.Basis.span hwZ
  let N' : Submodule ℤ O := N.comap O.subtype
  obtain ⟨n, snf⟩ := N'.smithNormalForm bO
  have hn_le : n ≤ 4 := by
    have hcard := Fintype.card_le_of_injective snf.f snf.f.injective
    simpa using hcard
  let v : Fin n → E4 := fun i => ((snf.bN i : O) : E4)
  have hv_mem : ∀ i : Fin n, v i ∈ N := fun i => (snf.bN i).2
  have hv_zspan : Submodule.span ℤ (Set.range v) = N := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩; exact hv_mem i
    · intro x hx
      let xO : O := ⟨x, hNw hx⟩
      let xN' : N' := ⟨xO, hx⟩
      have hrep := snf.bN.sum_repr xN'
      have hx_eq : x = ∑ i : Fin n, (snf.bN.repr xN' i) • v i := by
        let incl : N' →ₗ[ℤ] E4 := O.subtype.comp N'.subtype
        have h1 := congrArg incl hrep
        rw [map_sum] at h1
        simp only [map_smul] at h1
        exact h1.symm
      rw [hx_eq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hv_rspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    have hy_top : Submodule.span ℝ (Set.range y) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hy, Fintype.card_fin, finrank_euclideanSpace_fin]
    rw [eq_top_iff, ← hy_top, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hj : y j ∈ Submodule.span ℤ (Set.range v) := hv_zspan.symm ▸ hyN j
    rw [Submodule.mem_span_range_iff_exists_fun] at hj
    obtain ⟨c, hc⟩ := hj
    rw [← hc]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [zsmul_eq_real_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hn_ge : 4 ≤ n := by
    have h1 := finrank_span_le_card (R := ℝ) (Set.range v)
    rw [hv_rspan, finrank_top, finrank_euclideanSpace_fin] at h1
    have h2 : (Set.range v).toFinset.card ≤ n := by
      have hsub : (Set.range v).toFinset = Finset.univ.image v := by ext z; simp
      rw [hsub]
      exact Finset.card_image_le.trans (by simp)
    exact h1.trans h2
  have hn_eq : n = 4 := le_antisymm hn_le hn_ge
  subst hn_eq
  have hv_li : LinearIndependent ℝ v := by
    exact linearIndependent_of_top_le_span_of_card_eq_finrank hv_rspan.ge (by simp)
  refine ⟨v, hv_li, ?_⟩
  rw [latticeSpan_eq_zspan, hv_zspan]

private lemma basisMatrix_dual_transpose_mul (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) :
    (basisMatrix (dualBasis b hb))ᵀ * basisMatrix b = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, basisMatrix, Matrix.of_apply,
    Matrix.one_apply]
  have h1 : ∑ k : Fin 4, dualBasis b hb i k * b j k = ⟪dualBasis b hb i, b j⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h1, dualBasis_inner b hb i j]

private lemma basisMatrix_dual_det (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) :
    (basisMatrix (dualBasis b hb)).det = (basisMatrix b).det⁻¹ := by
  have h := congrArg Matrix.det (basisMatrix_dual_transpose_mul b hb)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact eq_inv_of_mul_eq_one_left h

private lemma abs_basisMatrix_det_sq (b : Fin 4 → E4) :
    |(basisMatrix b).det| ^ 2 = (gramMatrix b).det := by
  rw [sq_abs, gramMatrix_eq_transpose_mul, Matrix.det_mul, Matrix.det_transpose, sq]

private lemma det_map_intCast (M : Matrix (Fin 4) (Fin 4) ℤ) :
    (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) :=
  (RingHom.map_det (Int.castRingHom ℝ) M).symm

/-- Strong descent on integer covolume `d_L ≤ 32`: every even integral rank-4 lattice `L`
with integer covolume `1 ≤ d_L ≤ 32` extends to a `MaximalEvenLattice` `M ⊇ L` with integer
covolume `1 ≤ d ≤ d_L ≤ 32`. -/
private lemma maximal_even_extension :
    ∀ dL : ℕ, 1 ≤ dL → dL ≤ 32 →
      ∀ bL : Fin 4 → E4, EvenIntegralBasis bL → (gramMatrix bL).det = (dL : ℝ) ^ 2 →
      ∃ (bM : Fin 4 → E4) (_hM : MaximalEvenLattice bM) (d : ℕ),
        1 ≤ d ∧ d ≤ 32 ∧ (gramMatrix bM).det = (d : ℝ) ^ 2 ∧
        latticeSpan bL ⊆ latticeSpan bM := by
  intro dL
  induction dL using Nat.strong_induction_on with
  | ind dL ih =>
    intro hd1 hd32 bL hbL hdetL
    by_cases hmax : MaximalEvenLattice bL
    · exact ⟨bL, hmax, dL, hd1, hd32, hdetL, Set.Subset.rfl⟩
    · unfold MaximalEvenLattice at hmax
      push Not at hmax
      obtain ⟨w, hw_dual, ⟨mw, hw_sq⟩, hw_not⟩ := hmax hbL
      -- Form L' = span_ℤ(insert w (range bL)) ⊆ dualLattice bL
      let N : Submodule ℤ E4 := Submodule.span ℤ (insert w (Set.range bL))
      have hbL_le_dual : ∀ j : Fin 4, bL j ∈ dualLattice bL := fun j i => by
        obtain ⟨m, hm⟩ := hbL.2.2 j i; exact ⟨m, hm⟩
      have hN_le : N ≤ Submodule.span ℤ (Set.range (dualBasis bL hbL.1)) := by
        rw [Submodule.span_le]
        intro v hv
        rw [← latticeSpan_eq_zspan, dualBasis_span_eq_dualLattice bL hbL.1]
        rcases hv with rfl | ⟨j, rfl⟩
        · exact hw_dual
        · exact hbL_le_dual j
      have hbL_mem_N : ∀ j : Fin 4, bL j ∈ N := fun j =>
        Submodule.subset_span (Set.mem_insert_of_mem w ⟨j, rfl⟩)
      obtain ⟨bL', hbL'_li, hbL'_span⟩ :=
        basis_of_rank4_sublattice hbL.1 (dualBasis_linearIndependent bL hbL.1) N hbL_mem_N hN_le
      -- Every element of N has integer inner products and even integer squared norm
      have hN_int : ∀ u ∈ N, ∀ v ∈ N, ∃ m : ℤ, ⟪u, v⟫_ℝ = (m : ℝ) := by
        intro u hu
        refine Submodule.span_induction (p := fun u _ => ∀ v ∈ N, ∃ m : ℤ, ⟪u, v⟫_ℝ = (m : ℝ))
          ?_ ?_ ?_ ?_ hu
        · intro x hx v hv
          refine Submodule.span_induction (p := fun v _ => ∃ m : ℤ, ⟪x, v⟫_ℝ = (m : ℝ))
            ?_ ?_ ?_ ?_ hv
          · intro y hy
            rcases hx with rfl | ⟨i, rfl⟩ <;> rcases hy with rfl | ⟨j, rfl⟩
            · exact ⟨2 * mw, by rw [real_inner_self_eq_norm_sq, hw_sq]; push_cast; ring⟩
            · exact hw_dual j
            · obtain ⟨m, hm⟩ := hw_dual i; exact ⟨m, by rw [real_inner_comm, hm]⟩
            · exact hbL.2.2 i j
          · exact ⟨0, by simp⟩
          · intro y₁ y₂ _ _ ⟨m₁, h₁⟩ ⟨m₂, h₂⟩
            exact ⟨m₁ + m₂, by rw [inner_add_right, h₁, h₂]; push_cast; ring⟩
          · intro a y _ ⟨m, hm⟩
            exact ⟨a * m, by rw [zsmul_eq_real_smul, real_inner_smul_right, hm]; push_cast; ring⟩
        · intro v _; exact ⟨0, by simp⟩
        · intro u₁ u₂ _ _ h₁ h₂ v hv
          obtain ⟨m₁, hm₁⟩ := h₁ v hv; obtain ⟨m₂, hm₂⟩ := h₂ v hv
          exact ⟨m₁ + m₂, by rw [inner_add_left, hm₁, hm₂]; push_cast; ring⟩
        · intro a u _ hu v hv
          obtain ⟨m, hm⟩ := hu v hv
          exact ⟨a * m, by rw [zsmul_eq_real_smul, real_inner_smul_left, hm]; push_cast; ring⟩
      have hN_even : ∀ u ∈ N, ∃ m : ℤ, ‖u‖ ^ 2 = 2 * (m : ℝ) := by
        intro u hu
        refine Submodule.span_induction (p := fun u _ => ∃ m : ℤ, ‖u‖ ^ 2 = 2 * (m : ℝ))
          ?_ ?_ ?_ ?_ hu
        · intro x hx
          rcases hx with rfl | ⟨i, rfl⟩
          · exact ⟨mw, hw_sq⟩
          · exact hbL.2.1 i
        · exact ⟨0, by simp⟩
        · intro u₁ u₂ hu₁ hu₂ ⟨m₁, h₁⟩ ⟨m₂, h₂⟩
          obtain ⟨m₁₂, h₁₂⟩ := hN_int u₁ hu₁ u₂ hu₂
          refine ⟨m₁ + m₂ + m₁₂, ?_⟩
          rw [norm_add_sq_real, h₁, h₂, h₁₂]; push_cast; ring
        · intro a u _ ⟨m, hm⟩
          refine ⟨a ^ 2 * m, ?_⟩
          rw [zsmul_eq_real_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hm]
          push_cast; ring
      have hbL'_mem : ∀ i : Fin 4, bL' i ∈ N := fun i => by
        rw [← SetLike.mem_coe, ← hbL'_span]
        exact ⟨Pi.single i 1, (latticeShift_single bL' i).symm⟩
      have hbL'_even : EvenIntegralBasis bL' :=
        ⟨hbL'_li, fun i => hN_even _ (hbL'_mem i), fun i j => hN_int _ (hbL'_mem i) _ (hbL'_mem j)⟩
      -- Express bL in terms of bL': basisMatrix bL = basisMatrix bL' * C
      have hsub : latticeSpan bL ⊆ latticeSpan bL' := by
        rw [latticeSpan_eq_zspan, hbL'_span]
        intro x hx
        exact Submodule.span_mono (Set.subset_insert w (Set.range bL)) hx
      have hcol : ∀ j : Fin 4, ∃ c : Fin 4 → ℤ, bL j = latticeShift bL' c := fun j => by
        have : bL j ∈ latticeSpan bL' := hsub ⟨Pi.single j 1, (latticeShift_single bL j).symm⟩
        exact this
      choose col hcol using hcol
      let C : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => col j i
      have hmat : basisMatrix bL = basisMatrix bL' * C.map (Int.cast : ℤ → ℝ) := by
        ext k j
        simp only [basisMatrix, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, C]
        have hj := congr_fun (congrArg (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)) (hcol j)) k
        unfold latticeShift at hj
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
        change (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)) (bL j) k = _
        rw [hj]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hdet_rel : (gramMatrix bL).det = (gramMatrix bL').det * (C.det : ℝ) ^ 2 := by
        rw [gramMatrix_eq_transpose_mul, gramMatrix_eq_transpose_mul,
          Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_transpose,
          hmat, Matrix.det_mul, det_map_intCast C]
        ring
      -- Integer determinant of gramMatrix bL'
      choose G'Z_fn hG'Z using hbL'_even.2.2
      let G'Z : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of G'Z_fn
      have hG'_eq : gramMatrix bL' = G'Z.map (Int.cast : ℤ → ℝ) := by ext i j; exact hG'Z i j
      have hdet'_int : (gramMatrix bL').det = (G'Z.det : ℝ) := by
        rw [hG'_eq, det_map_intCast G'Z]
      have hG'_pos : 0 < G'Z.det := by
        have hpos : (0 : ℝ) < (G'Z.det : ℝ) := hdet'_int ▸ gramMatrix_det_pos bL' hbL'_li
        exact_mod_cast hpos
      have hC_ne : C.det ≠ 0 := by
        intro h0
        rw [h0, Int.cast_zero, zero_pow two_ne_zero, mul_zero] at hdet_rel
        exact (gramMatrix_det_pos bL hbL.1).ne' hdet_rel
      -- Show |C.det| ≠ 1 (otherwise C is unimodular and bL' ⊆ span_ℤ(bL), contradicting w ∉ span_ℤ(bL))
      have hC_abs_ne_one : C.det.natAbs ≠ 1 := by
        intro h1
        have hC_pm : C.det = 1 ∨ C.det = -1 := Int.natAbs_eq_iff.mp h1
        let D : Matrix (Fin 4) (Fin 4) ℤ := C.det • C.adjugate
        have hCD : C * D = 1 := by
          dsimp only [D]
          rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
          rcases hC_pm with hc | hc <;> simp [hc]
        have hCD_real : C.map (Int.cast : ℤ → ℝ) * D.map (Int.cast : ℤ → ℝ) = 1 := by
          have hmul : (C * D).map (Int.cast : ℤ → ℝ) =
              C.map (Int.cast : ℤ → ℝ) * D.map (Int.cast : ℤ → ℝ) :=
            (Int.castRingHom ℝ).mapMatrix.map_mul C D
          have hone : (1 : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
            ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
          rw [← hmul, hCD, hone]
        have hmat_inv : basisMatrix bL' = basisMatrix bL * D.map (Int.cast : ℤ → ℝ) := by
          rw [hmat, Matrix.mul_assoc, hCD_real, Matrix.mul_one]
        have hbL'_in_L : ∀ i : Fin 4, bL' i ∈ latticeSpan bL := fun i => by
          refine ⟨fun j => D j i, ?_⟩
          ext k
          have hk := congr_fun (congr_fun hmat_inv k) i
          simp only [basisMatrix, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply] at hk
          have hrhs : (latticeShift bL fun j => D j i) k = ∑ j : Fin 4, (D j i : ℝ) * (bL j) k := by
            change (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)) (latticeShift bL fun j => D j i) k = _
            unfold latticeShift
            simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rfl
          change (bL' i) k = (latticeShift bL fun j => D j i) k
          rw [hk, hrhs]
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        have hw_in_L' : w ∈ latticeSpan bL' := by
          rw [hbL'_span]; exact Submodule.subset_span (Set.mem_insert w _)
        have hw_in_L : w ∈ latticeSpan bL := by
          rw [latticeSpan_eq_zspan] at hbL'_in_L ⊢
          rw [latticeSpan_eq_zspan] at hw_in_L'
          exact (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hbL'_in_L i)) hw_in_L'
        exact hw_not hw_in_L
      have hC_ge2 : 2 ≤ C.det.natAbs := by
        have hpos : 0 < C.det.natAbs := Int.natAbs_pos.mpr hC_ne
        omega
      -- In ℕ: dL ^ 2 = g * c ^ 2, so c ∣ dL and g = (dL / c) ^ 2
      let c : ℕ := C.det.natAbs
      let g : ℕ := G'Z.det.toNat
      have hg_cast : (g : ℤ) = G'Z.det := Int.toNat_of_nonneg hG'_pos.le
      have hnat_eq : dL ^ 2 = g * c ^ 2 := by
        have hz : ((dL : ℤ) ^ 2 : ℝ) = ((G'Z.det * C.det ^ 2 : ℤ) : ℝ) := by
          rw [Int.cast_natCast, Int.cast_mul, Int.cast_pow, ← hdetL, ← hdet'_int]
          exact hdet_rel
        have hz' : (dL : ℤ) ^ 2 = G'Z.det * C.det ^ 2 := by exact_mod_cast hz
        have hnat_z : ((dL ^ 2 : ℕ) : ℤ) = ((g * c ^ 2 : ℕ) : ℤ) := by
          push_cast [hg_cast, c]
          rw [sq_abs]; exact hz'
        exact_mod_cast hnat_z
      have hc_dvd : c ∣ dL :=
        (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨g, by rw [hnat_eq, mul_comm]⟩
      obtain ⟨d', hd'⟩ := hc_dvd
      have hd'_pos : 1 ≤ d' := by
        by_contra h0; push Not at h0
        have : d' = 0 := by omega
        subst this; simp at hd'; omega
      have hc2 : 2 ≤ c := hC_ge2
      have hd'_lt : d' < dL := by nlinarith
      have hd'_le32 : d' ≤ 32 := le_trans hd'_lt.le hd32
      have hg_sq : g = d' ^ 2 := by
        have h1 : c ^ 2 * d' ^ 2 = c ^ 2 * g := by
          calc c ^ 2 * d' ^ 2 = (c * d') ^ 2 := by ring
            _ = dL ^ 2 := by rw [hd']
            _ = g * c ^ 2 := hnat_eq
            _ = c ^ 2 * g := by ring
        have hc2_pos : 0 < c ^ 2 := by positivity
        exact (Nat.mul_left_cancel hc2_pos h1).symm
      have hdetL' : (gramMatrix bL').det = (d' : ℝ) ^ 2 := by
        rw [hdet'_int, ← hg_cast, hg_sq]; push_cast; rfl
      obtain ⟨bM, hM, d, hdM1, hdM32, hdetM, hsubM⟩ :=
        ih d' hd'_lt hd'_pos hd'_le32 bL' hbL'_even hdetL'
      exact ⟨bM, hM, d, hdM1, hdM32, hdetM, hsub.trans hsubM⟩

/-! ## Part 3: Coordinate Change `T_neg`, Periodization, and 4D Poisson Summation -/

/-- The negated dual-basis coordinate map `y ↦ ∑ j, (-2 * y j) • b*_j`. -/
private def T_neg (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) : (Fin 4 → ℝ) ≃ₗ[ℝ] E4 :=
  LinearEquiv.ofLinearMap
    { toFun := fun y => ∑ j : Fin 4, (-2 * y j) • dualBasis b hb j
      map_add' := fun y₁ y₂ => by
        simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun j _ => by ring_nf }
    { toFun := fun ξ j => (-1 / 2 : ℝ) * ⟪ξ, b j⟫_ℝ
      map_add' := fun ξ₁ ξ₂ => by ext j; simp [inner_add_left, mul_add]
      map_smul' := fun r ξ => by ext j; simp [real_inner_smul_left]; ring }
    (LinearMap.ext fun ξ => by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      let diff : E4 := (∑ j : Fin 4, (-2 * ((-1 / 2 : ℝ) * ⟪ξ, b j⟫_ℝ)) • dualBasis b hb j) - ξ
      have hdiff0 : ∀ k : Fin 4, ⟪diff, b k⟫_ℝ = 0 := fun k => by
        dsimp only [diff]
        rw [inner_sub_left, sum_inner]
        simp only [real_inner_smul_left, dualBasis_inner, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have hspan : Submodule.span ℝ (Set.range b) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hb, Fintype.card_fin, finrank_euclideanSpace_fin]
      have hmem : diff ∈ Submodule.span ℝ (Set.range b) := hspan ▸ Submodule.mem_top
      have h0 : ⟪diff, diff⟫_ℝ = 0 := by
        refine Submodule.span_induction (p := fun x _ => ⟪diff, x⟫_ℝ = 0) ?_ ?_ ?_ ?_ hmem
        · rintro _ ⟨k, rfl⟩; exact hdiff0 k
        · exact inner_zero_right diff
        · intro u v _ _ hu hv; rw [inner_add_right, hu, hv, add_zero]
        · intro r u _ hu; rw [real_inner_smul_right, hu, mul_zero]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0))
    (LinearMap.ext fun y => by
      ext j
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      rw [sum_inner]
      simp only [real_inner_smul_left, dualBasis_inner, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring)

private lemma T_neg_apply (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) (y : Fin 4 → ℝ) :
    T_neg b hb y = ∑ j : Fin 4, (-2 * y j) • dualBasis b hb j := rfl

private lemma T_neg_symm_apply (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) (ξ : E4) (j : Fin 4) :
    (T_neg b hb).symm ξ j = (-1 / 2 : ℝ) * ⟪ξ, b j⟫_ℝ := rfl

private lemma T_neg_inner_half_shift (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (y : Fin 4 → ℝ) (v : Fin 4 → ℤ) :
    ⟪T_neg b hb y, (1 / 2 : ℝ) • latticeShift b v⟫_ℝ = - ∑ j : Fin 4, (v j : ℝ) * y j := by
  rw [T_neg_apply, real_inner_smul_right]
  unfold latticeShift
  rw [sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, dualBasis_inner,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma integral_comp_T_neg (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) (F : E4 → ℂ) :
    (∫ z : Fin 4 → ℝ, F (T_neg b hb z)) =
      (|(basisMatrix b).det| / 16 : ℝ) • ∫ ξ : E4, F ξ := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toLinearMap.comp (T_neg b hb).toLinearMap
  have hL_mat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4)) L =
      (-2 : ℝ) • basisMatrix (dualBasis b hb) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, L,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, T_neg_apply, Matrix.smul_apply,
      basisMatrix, Matrix.of_apply, smul_eq_mul]
    have hsum : ∑ k : Fin 4, (-2 * (Pi.single j (1 : ℝ) : Fin 4 → ℝ) k) • dualBasis b hb k =
        (-2 : ℝ) • dualBasis b hb j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hsum]
    simp [WithLp.linearEquiv]
  have hL_det : LinearMap.det L = 16 * (basisMatrix b).det⁻¹ := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 4)), hL_mat, Matrix.det_smul,
      Fintype.card_fin, basisMatrix_dual_det b hb]
    norm_num
  have hL_det_ne : LinearMap.det L ≠ 0 := by
    rw [hL_det]
    exact mul_ne_zero (by norm_num) (inv_ne_zero (basisMatrix_det_ne_zero b hb))
  let eL : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) :=
    (LinearEquiv.ofLinearMap L
      ((T_neg b hb).symm.toLinearMap.comp (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap)
      (LinearMap.ext fun x => by simp [L])
      (LinearMap.ext fun x => by simp [L])).toContinuousLinearEquiv
  have hmap : Measure.map eL volume =
      ENNReal.ofReal |(LinearMap.det L)⁻¹| • (volume : Measure (Fin 4 → ℝ)) := by
    simpa [eL] using Measure.map_linearMap_addHaar_eq_smul_addHaar
      (μ := (volume : Measure (Fin 4 → ℝ))) hL_det_ne
  have h1 : (∫ z : Fin 4 → ℝ, F (T_neg b hb z)) =
      ∫ z : Fin 4 → ℝ, F (MeasurableEquiv.toLp 2 (Fin 4 → ℝ) (eL z)) := rfl
  rw [h1]
  have h2 : (∫ z : Fin 4 → ℝ, F (MeasurableEquiv.toLp 2 (Fin 4 → ℝ) (eL z))) =
      ∫ x : Fin 4 → ℝ, F (MeasurableEquiv.toLp 2 (Fin 4 → ℝ) x) ∂(Measure.map eL volume) :=
    (integral_map_equiv eL.toHomeomorph.toMeasurableEquiv
      (fun x => F (MeasurableEquiv.toLp 2 (Fin 4 → ℝ) x))).symm
  rw [h2, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]
  have h3 : (∫ x : Fin 4 → ℝ, F (MeasurableEquiv.toLp 2 (Fin 4 → ℝ) x)) = ∫ ξ : E4, F ξ :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).symm.integral_comp' (g := F)
  rw [h3, hL_det]
  congr 1
  rw [mul_inv, inv_inv, abs_mul, abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  ring

/-- Periodization of a compactly supported Schwartz function `g : 𝓢(E4, ℂ)` along `2 M*`. -/
private def periodize (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) (g : 𝓢(E4, ℂ))
    (y : Fin 4 → ℝ) : ℂ :=
  ∑' m : Fin 4 → ℤ, g (T_neg b hb (fun i => y i + (m i : ℝ)))

private lemma periodize_periodic (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) (g : 𝓢(E4, ℂ))
    (y : Fin 4 → ℝ) (k : Fin 4 → ℤ) :
    periodize b hb g (fun i => y i + (k i : ℝ)) = periodize b hb g y := by
  unfold periodize
  let e : (Fin 4 → ℤ) ≃ (Fin 4 → ℤ) := Equiv.addLeft k
  rw [← e.tsum_eq (fun m => g (T_neg b hb (fun i => y i + (m i : ℝ))))]
  refine tsum_congr fun m => ?_
  congr 2; ext i; dsimp [e]; push_cast; ring

private lemma periodize_eq_finset_sum_on_ball (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (g : 𝓢(E4, ℂ)) (hg : HasCompactSupport g) (R₀ : ℝ) :
    ∃ S : Finset (Fin 4 → ℤ),
      ∀ y : Fin 4 → ℝ, (∀ i, |y i| ≤ R₀) →
        (∀ m ∉ S, g (T_neg b hb (fun i => y i + (m i : ℝ))) = 0) ∧
        periodize b hb g y = ∑ m ∈ S, g (T_neg b hb (fun i => y i + (m i : ℝ))) := by
  let eT : (Fin 4 → ℝ) ≃L[ℝ] E4 := (T_neg b hb).toContinuousLinearEquiv
  have hK : IsCompact (eT ⁻¹' tsupport g) :=
    eT.toHomeomorph.isCompact_preimage.mpr hg.isCompact
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Fin 4 → ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt (|R| + |R₀| + 2)
  let S : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(N : ℤ)) (N : ℤ)
  refine ⟨S, fun y hy => ?_⟩
  have hzero : ∀ m ∉ S, g (T_neg b hb (fun i => y i + (m i : ℝ))) = 0 := by
    intro m hm
    by_contra hne
    have hmem : (fun i => y i + (m i : ℝ)) ∈ eT ⁻¹' tsupport g :=
      subset_tsupport g hne
    have hlt := Metric.mem_ball.mp (hR hmem)
    rw [dist_zero_right] at hlt
    apply hm
    simp only [S, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hi : |y i + (m i : ℝ)| < R :=
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun j => y j + (m j : ℝ)) i :
        |y i + (m i : ℝ)| ≤ ‖fun j => y j + (m j : ℝ)‖).trans_lt hlt
    have hm_abs : |(m i : ℝ)| ≤ (N : ℝ) := by
      have htri : |(m i : ℝ)| ≤ |y i + (m i : ℝ)| + |y i| := by
        have := abs_sub_le (y i + (m i : ℝ)) (y i) 0
        have h1 : |(m i : ℝ)| = |(y i + (m i : ℝ)) - y i| := by ring_nf
        rw [h1]
        exact (abs_sub _ _).trans (by linarith)
      have hR_le : R ≤ |R| := le_abs_self R
      have hR0_le : R₀ ≤ |R₀| := le_abs_self R₀
      linarith [hy i]
    constructor
    · have h1 : ((-(N : ℤ) : ℤ) : ℝ) ≤ (m i : ℝ) := by push_cast; exact (abs_le.mp hm_abs).1
      exact_mod_cast h1
    · have h2 : (m i : ℝ) ≤ ((N : ℤ) : ℝ) := by push_cast; exact (abs_le.mp hm_abs).2
      exact_mod_cast h2
  exact ⟨hzero, tsum_eq_sum hzero⟩

private lemma periodize_smoothPeriodic (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (g : 𝓢(E4, ℂ)) (hg : HasCompactSupport g) :
    SmoothPeriodic (periodize b hb g) := by
  refine ⟨?_, periodize_periodic b hb g⟩
  rw [contDiff_iff_contDiffAt]
  intro y₀
  let R₀ : ℝ := (∑ i : Fin 4, |y₀ i|) + 1
  obtain ⟨S, hS⟩ := periodize_eq_finset_sum_on_ball b hb g hg R₀
  let U : Set (Fin 4 → ℝ) := {y | ∀ i : Fin 4, |y i - y₀ i| < 1}
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ i : Fin 4, {y : Fin 4 → ℝ | |y i - y₀ i| < 1} := by ext y; simp [U]
    rw [hU_eq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
  have hy₀_mem : y₀ ∈ U := fun i => by simp
  have heq : periodize b hb g =ᶠ[𝓝 y₀]
      fun y => ∑ m ∈ S, g (T_neg b hb (fun i => y i + (m i : ℝ))) := by
    filter_upwards [hU_open.mem_nhds hy₀_mem] with y hy
    refine (hS y fun i => ?_).2
    have h1 : |y i| ≤ |y i - y₀ i| + |y₀ i| := by
      have := abs_add_le (y i - y₀ i) (y₀ i); simpa using this
    have h2 : |y₀ i| ≤ ∑ j : Fin 4, |y₀ j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (y₀ j)) (Finset.mem_univ i)
    linarith [hy i]
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hcd : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => ∑ m ∈ S, g (T_neg b hb (fun i => y i + (m i : ℝ)))) := by
    refine ContDiff.sum fun m _ => ?_
    have hshift : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => (fun i => y i + (m i : ℝ))) :=
      contDiff_pi.mpr fun i => (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i).add contDiff_const
    exact (g.smooth ⊤).comp ((T_neg b hb).toContinuousLinearEquiv.contDiff.comp hshift)
  exact hcd.contDiffAt

private lemma unitCube_ae_eq_Ico :
    (Set.univ.pi fun _ : Fin 4 => Set.Ico (0 : ℝ) 1) =ᵐ[volume] unitCube 4 := by
  unfold unitCube
  have h1 : ∀ i ∈ (Set.univ : Set (Fin 4)),
      (Set.Ico (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Icc (0 : ℝ) 1 := fun _ _ => Ico_ae_eq_Icc
  exact Measure.ae_eq_set_pi h1

private lemma unitCube_ae_eq_Ioc :
    (Set.univ.pi fun _ : Fin 4 => Set.Ioc (0 : ℝ) 1) =ᵐ[volume] unitCube 4 := by
  unfold unitCube
  have h1 : ∀ i ∈ (Set.univ : Set (Fin 4)),
      (Set.Ioc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Icc (0 : ℝ) 1 := fun _ _ => Ioc_ae_eq_Icc
  exact Measure.ae_eq_set_pi h1

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  revert hf
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a t ha ih =>
    intro hf
    simp only [Finset.sum_insert ha]
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have ht_int : Integrable (fun x => ∑ i ∈ t, f i x) μ := by
      have hsub : ∀ i ∈ t, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      clear ha ha_int ih hf
      induction t using Finset.induction_on with
      | empty => simp
      | @insert b u hb ihu =>
        simp only [Finset.sum_insert hb]
        exact (hsub b (Finset.mem_insert_self b u)).add
          (ihu fun i hi => hsub i (Finset.mem_insert_of_mem hi))
    rw [integral_add ha_int ht_int, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Tile `ℝ⁴` by `[0, 1)⁴ + m` (`m ∈ S`) to unfold a finite periodization integral into an
integral over all of `ℝ⁴`. -/
private lemma integral_finset_tiling (S : Finset (Fin 4 → ℤ)) (F : (Fin 4 → ℝ) → ℂ)
    (hF_int : Integrable F volume)
    (hF_zero : ∀ y : Fin 4 → ℝ, (∀ i, y i ∈ Set.Ico (0 : ℝ) 1) →
      ∀ m ∉ S, F (fun i => y i + (m i : ℝ)) = 0) :
    (∑ m ∈ S, ∫ y in Set.univ.pi (fun _ : Fin 4 => Set.Ico (0 : ℝ) 1),
        F (fun i => y i + (m i : ℝ))) = ∫ z : Fin 4 → ℝ, F z := by
  let Q0 : Set (Fin 4 → ℝ) := Set.univ.pi fun _ : Fin 4 => Set.Ico (0 : ℝ) 1
  let Q : (Fin 4 → ℤ) → Set (Fin 4 → ℝ) := fun m =>
    (fun y : Fin 4 → ℝ => fun i => y i + (m i : ℝ)) '' Q0
  have hQ0_meas : MeasurableSet Q0 := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hQ_meas : ∀ m : Fin 4 → ℤ, MeasurableSet (Q m) := fun m => by
    let mR : Fin 4 → ℝ := fun i => (m i : ℝ)
    have : Q m = (fun z : Fin 4 → ℝ => z - mR) ⁻¹' Q0 := by
      ext z; simp only [Q, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩; convert hy using 1; ext i; simp [mR]
      · intro hz; refine ⟨z - mR, hz, ?_⟩; ext i; simp [mR]
    rw [this]; exact (measurable_sub_const mR) hQ0_meas
  have hterm : ∀ m ∈ S, (∫ y in Q0, F (fun i => y i + (m i : ℝ))) = ∫ z in Q m, F z := by
    intro m _
    let mR : Fin 4 → ℝ := fun i => (m i : ℝ)
    rw [← integral_indicator hQ0_meas, ← integral_indicator (hQ_meas m),
      ← integral_add_right_eq_self ((Q m).indicator F) mR]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Q0
    · have hym : y + mR ∈ Q m := ⟨y, hy, rfl⟩
      simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hym]; rfl
    · have hym : y + mR ∉ Q m := by
        rintro ⟨y', hy', heq⟩
        have : y' = y := by ext i; have := congr_fun heq i; dsimp [mR] at this; linarith
        exact hy (this ▸ hy')
      simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hym]
  rw [Finset.sum_congr rfl hterm]
  have hQ_disj : Set.PairwiseDisjoint (S : Set (Fin 4 → ℤ)) Q := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
    apply hne; ext i
    have hi := congr_fun heq i
    have h1 := hy₁ i (Set.mem_univ i)
    have h2 := hy₂ i (Set.mem_univ i)
    have hlt : |(m₁ i : ℝ) - (m₂ i : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hsub : (m₁ i - m₂ i : ℤ) = 0 := by
      have hlt' : |((m₁ i - m₂ i : ℤ) : ℝ)| < 1 := by push_cast; exact hlt
      have hltZ : |m₁ i - m₂ i| < 1 := by exact_mod_cast hlt'
      exact Int.abs_lt_one_iff.mp hltZ
    omega
  rw [← integral_biUnion_finset S (fun m _ => hQ_meas m) hQ_disj (fun m _ => hF_int.integrableOn)]
  rw [← integral_indicator (Finset.measurableSet_biUnion S fun m _ => hQ_meas m)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ ⋃ m ∈ S, Q m
  · exact Set.indicator_of_mem hz F
  · rw [Set.indicator_of_notMem hz]
    let m : Fin 4 → ℤ := fun i => ⌊z i⌋
    let y : Fin 4 → ℝ := fun i => z i - (m i : ℝ)
    have hyQ0 : ∀ i : Fin 4, y i ∈ Set.Ico (0 : ℝ) 1 := fun i =>
      ⟨sub_nonneg.mpr (Int.floor_le (z i)), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (z i))⟩
    have hz_eq : (fun i => y i + (m i : ℝ)) = z := by ext i; dsimp [y]; ring
    have hm_not : m ∉ S := fun hm => hz (Set.mem_biUnion hm ⟨y, fun i _ => hyQ0 i, hz_eq⟩)
    rw [← hz_eq, hF_zero y hyQ0 m hm_not]

private lemma integral_T_neg_fourier (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (g : 𝓢(E4, ℂ)) (v : Fin 4 → ℤ) :
    (∫ z : Fin 4 → ℝ, g (T_neg b hb z) *
        Complex.exp (2 * π * Complex.I * ∑ i : Fin 4, (v i : ℂ) * (z i : ℂ))) =
      ((|(basisMatrix b).det| / 16 : ℝ) : ℂ) * (𝓕 g) ((1 / 2 : ℝ) • latticeShift b v) := by
  let G : E4 → ℂ := fun ξ =>
    Complex.exp (((-2 * π * ⟪ξ, (1 / 2 : ℝ) • latticeShift b v⟫_ℝ : ℝ) : ℂ) * Complex.I) • g ξ
  have hFG : ∀ z : Fin 4 → ℝ,
      g (T_neg b hb z) * Complex.exp (2 * π * Complex.I * ∑ i : Fin 4, (v i : ℂ) * (z i : ℂ)) =
      G (T_neg b hb z) := fun z => by
    dsimp only [G]
    rw [smul_eq_mul, mul_comm, T_neg_inner_half_shift b hb z v]
    congr 1; congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_sum,
      Complex.ofReal_intCast]
    ring
  have h1 : (∫ z : Fin 4 → ℝ, g (T_neg b hb z) *
        Complex.exp (2 * π * Complex.I * ∑ i : Fin 4, (v i : ℂ) * (z i : ℂ))) =
      ∫ z : Fin 4 → ℝ, G (T_neg b hb z) :=
    integral_congr_ae (Eventually.of_forall hFG)
  have h2 : (∫ z : Fin 4 → ℝ, G (T_neg b hb z)) =
      (|(basisMatrix b).det| / 16 : ℝ) • ∫ ξ : E4, G ξ :=
    integral_comp_T_neg b hb G
  have h3 : (∫ ξ : E4, G ξ) = (𝓕 g) ((1 / 2 : ℝ) • latticeShift b v) := by
    rw [SchwartzMap.fourier_coe g, Real.fourier_eq']
  rw [h1, h2, h3, Complex.real_smul]

private lemma integral_unitCube_eq_of_finset_sum
    (S : Finset (Fin 4 → ℤ)) (H F : (Fin 4 → ℝ) → ℂ)
    (hF_int : Integrable F volume)
    (hcongr : Set.EqOn H (fun y => ∑ m ∈ S, F (fun i => y i + (m i : ℝ)))
      (Set.univ.pi fun _ : Fin 4 => Set.Ico (0 : ℝ) 1))
    (hF_zero : ∀ y : Fin 4 → ℝ, (∀ i, y i ∈ Set.Ico (0 : ℝ) 1) →
      ∀ m ∉ S, F (fun i => y i + (m i : ℝ)) = 0) :
    (∫ x in unitCube 4, H x) = ∫ z : Fin 4 → ℝ, F z := by
  let Q0 : Set (Fin 4 → ℝ) := Set.univ.pi fun _ : Fin 4 => Set.Ico (0 : ℝ) 1
  have hF_shift_int : ∀ m : Fin 4 → ℤ,
      Integrable (fun y : Fin 4 → ℝ => F (fun i => y i + (m i : ℝ))) volume := fun m => by
    have heq : (fun y : Fin 4 → ℝ => F (fun i => y i + (m i : ℝ))) =
        (fun y : Fin 4 → ℝ => F (y + fun i => (m i : ℝ))) := by
      funext y; congr 1
    rw [heq]
    exact hF_int.comp_add_right (fun i => (m i : ℝ))
  calc (∫ x in unitCube 4, H x)
      = ∫ y in Q0, H y := (setIntegral_congr_set unitCube_ae_eq_Ico).symm
    _ = ∫ y in Q0, ∑ m ∈ S, F (fun i => y i + (m i : ℝ)) :=
        setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ico) hcongr
    _ = ∑ m ∈ S, ∫ y in Q0, F (fun i => y i + (m i : ℝ)) :=
        integral_sum_finset (μ := volume.restrict Q0) S
          (fun (m : Fin 4 → ℤ) (y : Fin 4 → ℝ) => F (fun i => y i + (m i : ℝ))) fun m _ =>
          (hF_shift_int m).integrableOn
    _ = ∫ z : Fin 4 → ℝ, F z := integral_finset_tiling S F hF_int hF_zero

/-- **Master Fourier Identity:** The `(-v)`-th torus Fourier coefficient of `periodize b hb g`
equals `(vol(L) / 16) * (𝓕 g) ((1/2) • latticeShift b v)`. -/
private lemma torusFourierCoeff_periodize (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (g : 𝓢(E4, ℂ)) (hg : HasCompactSupport g) (v : Fin 4 → ℤ) :
    torusFourierCoeff (periodize b hb g) (-v) =
      ((|(basisMatrix b).det| / 16 : ℝ) : ℂ) * (𝓕 g) ((1 / 2 : ℝ) • latticeShift b v) := by
  unfold torusFourierCoeff
  obtain ⟨S, hS⟩ := periodize_eq_finset_sum_on_ball b hb g hg 2
  let F : (Fin 4 → ℝ) → ℂ := fun z =>
    g (T_neg b hb z) * Complex.exp (2 * π * Complex.I * ∑ i : Fin 4, (v i : ℂ) * (z i : ℂ))
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun z : Fin 4 → ℝ => g (T_neg b hb z)) :=
      g.continuous.comp (T_neg b hb).toContinuousLinearEquiv.continuous
    have h2 : Continuous (fun z : Fin 4 → ℝ =>
        Complex.exp (2 * π * Complex.I * ∑ i : Fin 4, (v i : ℂ) * (z i : ℂ))) := by
      have hterm_c : ∀ i : Fin 4, Continuous (fun z : Fin 4 → ℝ => (v i : ℂ) * (z i : ℂ)) :=
        fun i => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i))
      have hsum_c : Continuous (fun z : Fin 4 → ℝ => ∑ i : Fin 4, (v i : ℂ) * (z i : ℂ)) := by
        simp_rw [Fin.sum_univ_four]
        exact (((hterm_c 0).add (hterm_c 1)).add (hterm_c 2)).add (hterm_c 3)
      exact Complex.continuous_exp.comp (continuous_const.mul hsum_c)
    exact h1.mul h2
  have hF_supp : HasCompactSupport F := by
    let eT : (Fin 4 → ℝ) ≃L[ℝ] E4 := (T_neg b hb).toContinuousLinearEquiv
    have hK : IsCompact (eT ⁻¹' tsupport g) :=
      eT.toHomeomorph.isCompact_preimage.mpr hg.isCompact
    refine HasCompactSupport.intro hK fun z hz => ?_
    have hgz : g (T_neg b hb z) = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [F, hgz]
  have hF_int : Integrable F volume := hF_cont.integrable_of_hasCompactSupport hF_supp
  have hcongr : Set.EqOn
      (fun y : Fin 4 → ℝ => periodize b hb g y *
        Complex.exp (-2 * π * Complex.I * ∑ i : Fin 4, ((-v) i : ℂ) * (y i : ℂ)))
      (fun y : Fin 4 → ℝ => ∑ m ∈ S, F (fun i => y i + (m i : ℝ)))
      (Set.univ.pi fun _ : Fin 4 => Set.Ico (0 : ℝ) 1) := by
    intro y hy
    dsimp only
    have hy_bd : ∀ i, |y i| ≤ 2 := fun i => by
      have hi := hy i (Set.mem_univ i)
      rw [abs_of_nonneg hi.1]; linarith [hi.2]
    rw [(hS y hy_bd).2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [F]
    congr 1
    have hexp_eq : -2 * π * Complex.I * ∑ i : Fin 4, ((-v) i : ℂ) * (y i : ℂ) =
        2 * π * Complex.I * ∑ i : Fin 4, (v i : ℂ) * (y i : ℂ) := by
      simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]; ring
    rw [hexp_eq]
    have hshift : 2 * π * Complex.I * ∑ i : Fin 4, (v i : ℂ) * ((y i + (m i : ℝ) : ℝ) : ℂ) =
        2 * π * Complex.I * ∑ i : Fin 4, (v i : ℂ) * (y i : ℂ) +
        ((∑ i : Fin 4, v i * m i : ℤ) : ℂ) * (2 * π * Complex.I) := by
      simp only [Complex.ofReal_add, Complex.ofReal_intCast, mul_add, Finset.sum_add_distrib,
        Int.cast_sum, Int.cast_mul]
      ring
    rw [hshift, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hzero : ∀ y : Fin 4 → ℝ, (∀ i, y i ∈ Set.Ico (0 : ℝ) 1) →
      ∀ m ∉ S, F (fun i => y i + (m i : ℝ)) = 0 := fun y hy m hm => by
    have hy_bd : ∀ i, |y i| ≤ 2 := fun i => by rw [abs_of_nonneg (hy i).1]; linarith [(hy i).2]
    simp [F, (hS y hy_bd).1 m hm]
  exact (integral_unitCube_eq_of_finset_sum S _ F hF_int hcongr hzero).trans
    (integral_T_neg_fourier b hb g v)

private lemma summable_int_inv_one_add_sq :
    Summable (fun k : ℤ => (1 : ℝ) / (1 + |(k : ℝ)|) ^ 2) := by
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / (1 + (n : ℝ)) ^ 2) := by
    have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
      simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    exact ((summable_nat_add_iff 1 (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)).mpr hs).congr fun n => by
      simp only [Nat.cast_add, Nat.cast_one, add_comm]
  refine summable_of_sum_le (fun _ => by positivity)
    (c := 2 * ∑' n : ℕ, (1 : ℝ) / (1 + (n : ℝ)) ^ 2) fun s => ?_
  let sPos := s.filter (fun k : ℤ => 0 ≤ k)
  let sNeg := s.filter (fun k : ℤ => k < 0)
  have hsplit : ∑ k ∈ s, (1 : ℝ) / (1 + |(k : ℝ)|) ^ 2 =
      (∑ k ∈ sPos, (1 : ℝ) / (1 + |(k : ℝ)|) ^ 2) +
      (∑ k ∈ sNeg, (1 : ℝ) / (1 + |(k : ℝ)|) ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun k : ℤ => 0 ≤ k)]
    congr 1; refine Finset.sum_congr (by ext k; simp [sNeg]) fun _ _ => rfl
  have hpos_le : ∑ k ∈ sPos, (1 : ℝ) / (1 + |(k : ℝ)|) ^ 2 ≤
      ∑' n : ℕ, (1 : ℝ) / (1 + (n : ℝ)) ^ 2 := by
    have himg : ∑ k ∈ sPos, (1 : ℝ) / (1 + |(k : ℝ)|) ^ 2 =
        ∑ n ∈ sPos.image Int.natAbs, (1 : ℝ) / (1 + (n : ℝ)) ^ 2 := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k _ => by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      · intro a ha b hb h; simp only [sPos, Finset.mem_coe, Finset.mem_filter] at ha hb; omega
    rw [himg]
    exact hnat.sum_le_tsum _ fun _ _ => by positivity
  have hneg_le : ∑ k ∈ sNeg, (1 : ℝ) / (1 + |(k : ℝ)|) ^ 2 ≤
      ∑' n : ℕ, (1 : ℝ) / (1 + (n : ℝ)) ^ 2 := by
    have himg : ∑ k ∈ sNeg, (1 : ℝ) / (1 + |(k : ℝ)|) ^ 2 =
        ∑ n ∈ sNeg.image Int.natAbs, (1 : ℝ) / (1 + (n : ℝ)) ^ 2 := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k _ => by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      · intro a ha b hb h; simp only [sNeg, Finset.mem_coe, Finset.mem_filter] at ha hb; omega
    rw [himg]
    exact hnat.sum_le_tsum _ fun _ _ => by positivity
  linarith

private lemma summable_z4_prod_inv_sq :
    Summable (fun n : Fin 4 → ℤ => ∏ i : Fin 4, (1 : ℝ) / (1 + |(n i : ℝ)|) ^ 2) := by
  have h1 := summable_int_inv_one_add_sq
  have h2 : Summable (fun p : ℤ × ℤ => ((1 : ℝ) / (1 + |(p.1 : ℝ)|) ^ 2) *
      ((1 : ℝ) / (1 + |(p.2 : ℝ)|) ^ 2)) := h1.mul_of_nonneg h1 (fun _ => by positivity) (fun _ => by positivity)
  have h4 : Summable (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
      (((1 : ℝ) / (1 + |(p.1.1 : ℝ)|) ^ 2) * ((1 : ℝ) / (1 + |(p.1.2 : ℝ)|) ^ 2)) *
      (((1 : ℝ) / (1 + |(p.2.1 : ℝ)|) ^ 2) * ((1 : ℝ) / (1 + |(p.2.2 : ℝ)|) ^ 2))) :=
    h2.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)
  let e : (Fin 4 → ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) :=
    { toFun := fun n => ((n 0, n 1), (n 2, n 3))
      invFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
      left_inv := fun n => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => rfl }
  refine (e.summable_iff.mpr h4).congr fun n => ?_
  simp only [Fin.prod_univ_four, e, Equiv.coe_fn_mk, Function.comp_apply]
  ring

/-- Any Schwartz function on `E4` is summable over any full-rank half-lattice `(1/2) • L`. -/
private lemma summable_schwartz_half_lattice (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (F : 𝓢(E4, ℂ)) :
    Summable (fun n : Fin 4 → ℤ => F ((1 / 2 : ℝ) • latticeShift b n)) := by
  let bstar := dualBasis b hb
  let Cstar : ℝ := (∑ i : Fin 4, 2 * ‖bstar i‖) + 1
  have hCstar_pos : 0 < Cstar := by
    have : 0 ≤ ∑ i : Fin 4, 2 * ‖bstar i‖ := Finset.sum_nonneg fun i _ => by positivity
    linarith
  have hcoord : ∀ (n : Fin 4 → ℤ) (i : Fin 4),
      |(n i : ℝ)| ≤ 2 * ‖bstar i‖ * ‖(1 / 2 : ℝ) • latticeShift b n‖ := fun n i => by
    have hin : ⟪bstar i, (1 / 2 : ℝ) • latticeShift b n⟫_ℝ = (1 / 2 : ℝ) * (n i : ℝ) := by
      rw [real_inner_smul_right]; unfold latticeShift; rw [inner_sum]
      simp only [real_inner_smul_right, bstar, dualBasis_inner, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hcs := abs_real_inner_le_norm (bstar i) ((1 / 2 : ℝ) • latticeShift b n)
    rw [hin, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hcs
    linarith
  have hprod_le : ∀ n : Fin 4 → ℤ,
      ∏ i : Fin 4, (1 + |(n i : ℝ)|) ^ 2 ≤ (Cstar * (1 + ‖(1 / 2 : ℝ) • latticeShift b n‖)) ^ 8 := by
    intro n
    have hfactor : ∀ i : Fin 4,
        (1 + |(n i : ℝ)|) ^ 2 ≤ (Cstar * (1 + ‖(1 / 2 : ℝ) • latticeShift b n‖)) ^ 2 := fun i => by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have hbi : 2 * ‖bstar i‖ ≤ Cstar := by
        have hle := Finset.single_le_sum (f := fun j : Fin 4 => 2 * ‖bstar j‖)
          (fun j _ => by positivity) (Finset.mem_univ i)
        linarith
      have h1 : 1 ≤ Cstar := by
        have : 0 ≤ ∑ j : Fin 4, 2 * ‖bstar j‖ := Finset.sum_nonneg fun j _ => by positivity
        linarith
      calc 1 + |(n i : ℝ)| ≤ 1 + 2 * ‖bstar i‖ * ‖(1 / 2 : ℝ) • latticeShift b n‖ := by linarith [hcoord n i]
        _ ≤ Cstar + Cstar * ‖(1 / 2 : ℝ) • latticeShift b n‖ := by
            nlinarith [norm_nonneg ((1 / 2 : ℝ) • latticeShift b n)]
        _ = Cstar * (1 + ‖(1 / 2 : ℝ) • latticeShift b n‖) := by ring
    let M : ℝ := (Cstar * (1 + ‖(1 / 2 : ℝ) • latticeShift b n‖)) ^ 2
    have hM_nn : 0 ≤ M := sq_nonneg _
    have h0 : (1 + |(n 0 : ℝ)|) ^ 2 ≤ M := hfactor 0
    have h1 : (1 + |(n 1 : ℝ)|) ^ 2 ≤ M := hfactor 1
    have h2 : (1 + |(n 2 : ℝ)|) ^ 2 ≤ M := hfactor 2
    have h3 : (1 + |(n 3 : ℝ)|) ^ 2 ≤ M := hfactor 3
    have h01 : (1 + |(n 0 : ℝ)|) ^ 2 * (1 + |(n 1 : ℝ)|) ^ 2 ≤ M * M :=
      mul_le_mul h0 h1 (sq_nonneg _) hM_nn
    have h23 : (1 + |(n 2 : ℝ)|) ^ 2 * (1 + |(n 3 : ℝ)|) ^ 2 ≤ M * M :=
      mul_le_mul h2 h3 (sq_nonneg _) hM_nn
    have hall : ((1 + |(n 0 : ℝ)|) ^ 2 * (1 + |(n 1 : ℝ)|) ^ 2) *
        ((1 + |(n 2 : ℝ)|) ^ 2 * (1 + |(n 3 : ℝ)|) ^ 2) ≤ (M * M) * (M * M) :=
      mul_le_mul h01 h23 (by positivity) (by positivity)
    rw [Fin.prod_univ_four]
    have hgoal : (M * M) * (M * M) = (Cstar * (1 + ‖(1 / 2 : ℝ) • latticeShift b n‖)) ^ 8 := by
      dsimp only [M]; ring
    linarith
  let B : ℝ := (2 : ℝ) ^ 8 * ((Finset.Iic (8, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) F
  have hdec : ∀ x : E4, (1 + ‖x‖) ^ 8 * ‖F x‖ ≤ B := fun x => by
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (8, 0)) (k := 8) (n := 0)
        le_rfl le_rfl F x)
  have hB_nn : 0 ≤ B := le_trans (by positivity) (hdec 0)
  refine Summable.of_norm_bounded (g := fun n : Fin 4 → ℤ =>
      (Cstar ^ 8 * B) * ∏ i : Fin 4, (1 : ℝ) / (1 + |(n i : ℝ)|) ^ 2)
    (summable_z4_prod_inv_sq.mul_left _) fun n => ?_
  have hprod_pos : 0 < ∏ i : Fin 4, (1 + |(n i : ℝ)|) ^ 2 :=
    Finset.prod_pos fun i _ => by positivity
  have hprod_inv : ∏ i : Fin 4, (1 : ℝ) / (1 + |(n i : ℝ)|) ^ 2 =
      (∏ i : Fin 4, (1 + |(n i : ℝ)|) ^ 2)⁻¹ := by
    simp only [one_div, Finset.prod_inv_distrib]
  rw [hprod_inv, ← div_eq_mul_inv, le_div_iff₀ hprod_pos]
  calc ‖F ((1 / 2 : ℝ) • latticeShift b n)‖ * ∏ i : Fin 4, (1 + |(n i : ℝ)|) ^ 2
      ≤ ‖F ((1 / 2 : ℝ) • latticeShift b n)‖ *
          (Cstar * (1 + ‖(1 / 2 : ℝ) • latticeShift b n‖)) ^ 8 :=
        mul_le_mul_of_nonneg_left (hprod_le n) (norm_nonneg _)
    _ = Cstar ^ 8 * ((1 + ‖(1 / 2 : ℝ) • latticeShift b n‖) ^ 8 *
          ‖F ((1 / 2 : ℝ) • latticeShift b n)‖) := by ring
    _ ≤ Cstar ^ 8 * B := mul_le_mul_of_nonneg_left (hdec _) (by positivity)

/-- **4D Poisson Summation on `M / 2`:** When `min(2M*) ≥ 1`, any compactly supported
Schwartz function `f` supported in the open unit ball satisfies
`∑_{n ∈ ℤ⁴} (𝓕 f)((1/2) • latticeShift b n) = (16 / vol(M)) * f(0)`. -/
private theorem poisson_half_lattice
    (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (hdual : ∀ w ∈ dualLattice b, w ≠ 0 → (1 : ℝ) ≤ ‖(2 : ℝ) • w‖ ^ 2)
    (f : 𝓢(E4, ℂ)) (hf_supp : HasCompactSupport f) (hf_ball : tsupport f ⊆ Metric.ball (0 : E4) 1) :
    HasSum (fun n : Fin 4 → ℤ => (𝓕 f) ((1 / 2 : ℝ) • latticeShift b n))
      (((16 / |(basisMatrix b).det| : ℝ) : ℂ) * f 0) := by
  let φ : (Fin 4 → ℝ) → ℂ := periodize b hb f
  have hφ_sp : SmoothPeriodic φ := periodize_smoothPeriodic b hb f hf_supp
  -- Lift φ to a continuous function Φ on UnitAddTorus (Fin 4)
  let Φfun : UnitAddTorus (Fin 4) → ℂ := fun z =>
    φ (fun i => (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ))
  have hΦ_coe : ∀ y : Fin 4 → ℝ, Φfun (fun i => (y i : AddCircle (1 : ℝ))) = φ y := by
    intro y
    have hdiff : ∀ i : Fin 4, ∃ m : ℤ,
        (AddCircle.equivIco (1 : ℝ) 0 (y i : AddCircle (1 : ℝ)) : ℝ) = y i + (m : ℝ) := fun i => by
      have heq : (((AddCircle.equivIco (1 : ℝ) 0 (y i : AddCircle (1 : ℝ)) : ℝ) : AddCircle (1 : ℝ))) =
          (y i : AddCircle (1 : ℝ)) := AddCircle.coe_equivIco
      rw [QuotientAddGroup.eq] at heq
      rcases AddSubgroup.mem_zmultiples_iff.mp heq with ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg] at hk ⊢
      linarith
    choose m hm using hdiff
    have hfun : (fun i : Fin 4 => (AddCircle.equivIco (1 : ℝ) 0 (y i : AddCircle (1 : ℝ)) : ℝ)) =
        (fun i : Fin 4 => y i + (m i : ℝ)) := funext hm
    dsimp only [Φfun]; rw [hfun, hφ_sp.2 y m]
  have hΦ_cont : Continuous Φfun := by
    rw [continuous_iff_continuousAt]
    intro z
    have hrep : ∀ i : Fin 4, ∃ y : ℝ, (y : AddCircle (1 : ℝ)) = z i :=
      fun i => QuotientAddGroup.mk_surjective (z i)
    choose y hy using hrep
    let a : Fin 4 → ℝ := fun i => y i - 1 / 2
    have hne : ∀ i : Fin 4, z i ≠ (a i : AddCircle (1 : ℝ)) := fun i h => by
      rw [← hy i, QuotientAddGroup.eq] at h
      rcases AddSubgroup.mem_zmultiples_iff.mp h with ⟨k, hk⟩
      simp only [zsmul_eq_mul, mul_one, a] at hk
      have hk2 : (2 * k : ℤ) = -1 := by
        have : ((2 * k : ℤ) : ℝ) = (-1 : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    have hΦ_eq_a : Φfun = fun w : UnitAddTorus (Fin 4) =>
        φ (fun i => (AddCircle.equivIco (1 : ℝ) (a i) (w i) : ℝ)) := by
      ext w
      have hw : ∀ i : Fin 4, ∃ x : ℝ, (x : AddCircle (1 : ℝ)) = w i :=
        fun i => QuotientAddGroup.mk_surjective (w i)
      choose x hx using hw
      have hw_eq : w = fun i => (x i : AddCircle (1 : ℝ)) := funext fun i => (hx i).symm
      rw [hw_eq, hΦ_coe x]
      have hdiff : ∀ i : Fin 4, ∃ m : ℤ,
          (AddCircle.equivIco (1 : ℝ) (a i) (x i : AddCircle (1 : ℝ)) : ℝ) = x i + (m : ℝ) := fun i => by
        have heq : (((AddCircle.equivIco (1 : ℝ) (a i) (x i : AddCircle (1 : ℝ)) : ℝ) : AddCircle (1 : ℝ))) =
            (x i : AddCircle (1 : ℝ)) := AddCircle.coe_equivIco
        rw [QuotientAddGroup.eq] at heq
        rcases AddSubgroup.mem_zmultiples_iff.mp heq with ⟨k, hk⟩
        refine ⟨-k, ?_⟩
        simp only [zsmul_eq_mul, mul_one, Int.cast_neg] at hk ⊢; linarith
      choose m hm using hdiff
      have hfun : (fun i : Fin 4 => (AddCircle.equivIco (1 : ℝ) (a i) (x i : AddCircle (1 : ℝ)) : ℝ)) =
          (fun i : Fin 4 => x i + (m i : ℝ)) := funext hm
      rw [hfun, hφ_sp.2 x m]
    rw [hΦ_eq_a]
    refine hφ_sp.1.continuous.continuousAt.comp ?_
    refine continuousAt_pi.mpr fun i => ?_
    have hci : ContinuousAt (fun x : AddCircle (1 : ℝ) =>
        (AddCircle.equivIco (1 : ℝ) (a i) x : ℝ)) (z i) :=
      continuousAt_subtypeVal.comp (AddCircle.continuousAt_equivIco (1 : ℝ) (a i) (hne i))
    exact ContinuousAt.comp (f := fun w : UnitAddTorus (Fin 4) => w i) hci
      (continuous_apply i).continuousAt
  let Φ : C(UnitAddTorus (Fin 4), ℂ) := ⟨Φfun, hΦ_cont⟩
  -- Compute mFourierCoeff Φ (-n) = (vol / 16) * (𝓕 f) ((1/2) • latticeShift b n)
  have hcoeff : ∀ n : Fin 4 → ℤ,
      UnitAddTorus.mFourierCoeff Φ n =
        ((|(basisMatrix b).det| / 16 : ℝ) : ℂ) * (𝓕 f) ((1 / 2 : ℝ) • latticeShift b (-n)) := by
    intro n
    rw [UnitAddTorus.mFourierCoeff_eq_integral Φ n 0]
    have hset : {x : Fin 4 → ℝ | ∀ i : Fin 4, x i ∈ Set.Ioc ((0 : Fin 4 → ℝ) i) ((0 : Fin 4 → ℝ) i + 1)} =
        Set.univ.pi fun _ : Fin 4 => Set.Ioc (0 : ℝ) 1 := by
      ext x; simp
    rw [hset, setIntegral_congr_set unitCube_ae_eq_Ioc]
    have hint_eq : ∀ x : Fin 4 → ℝ,
        UnitAddTorus.mFourier (-n) (fun i => (x i : AddCircle (1 : ℝ))) •
          Φ (fun i => (x i : AddCircle (1 : ℝ))) =
        φ x * Complex.exp (-2 * π * Complex.I * ∑ i : Fin 4, (n i : ℂ) * (x i : ℂ)) := fun x => by
      change (∏ i : Fin 4, AddCircle.fourier ((-n) i) (x i : AddCircle (1 : ℝ))) *
          Φfun (fun i => (x i : AddCircle (1 : ℝ))) = _
      rw [hΦ_coe x, mul_comm]
      congr 1
      simp only [Pi.neg_apply, AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one,
        ← Complex.exp_sum, Int.cast_neg]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hint_eq]
    have htc := torusFourierCoeff_periodize b hb f hf_supp (-n)
    rw [neg_neg] at htc
    exact htc
  -- Summability of mFourierCoeff Φ
  have hsumm : Summable (UnitAddTorus.mFourierCoeff Φ) := by
    have h1 := summable_schwartz_half_lattice b hb (𝓕 f)
    have h2 : Summable (fun n : Fin 4 → ℤ => (𝓕 f) ((1 / 2 : ℝ) • latticeShift b (-n))) :=
      (Equiv.neg (Fin 4 → ℤ)).summable_iff.mpr h1
    exact (h2.mul_left (((|(basisMatrix b).det| / 16 : ℝ) : ℂ))).congr fun n => (hcoeff n).symm
  -- Apply multivariate Fourier series convergence at 0
  have hseries := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsumm 0
  have hΦ0 : Φ 0 = f 0 := by
    have h0 : Φfun 0 = φ 0 := by
      have harg : (0 : UnitAddTorus (Fin 4)) = fun i => (((0 : Fin 4 → ℝ) i) : AddCircle (1 : ℝ)) := by
        ext i; simp
      rw [harg, hΦ_coe 0]
    change Φfun 0 = f 0
    rw [h0]
    dsimp only [φ, periodize]
    rw [tsum_eq_single (0 : Fin 4 → ℤ)]
    · simp [T_neg_apply]
    · intro m hm
      have hw : latticeShift (dualBasis b hb) m ∈ dualLattice b := by
        rw [← dualBasis_span_eq_dualLattice b hb]; exact ⟨m, rfl⟩
      have hw0 : latticeShift (dualBasis b hb) m ≠ 0 := by
        intro h0
        apply hm; ext i
        have hli := (Fintype.linearIndependent_iff.mp (dualBasis_linearIndependent b hb))
          (fun j => (m j : ℝ)) h0 i
        exact_mod_cast hli
      have hge1 := hdual _ hw hw0
      have hTeq : T_neg b hb (fun i => (0 : Fin 4 → ℝ) i + (m i : ℝ)) =
          -((2 : ℝ) • latticeShift (dualBasis b hb) m) := by
        rw [T_neg_apply]; unfold latticeShift
        rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by
          simp only [Pi.zero_apply, zero_add, neg_mul, neg_smul, smul_smul]
      rw [hTeq]
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hlt := Metric.mem_ball.mp (hf_ball hmem)
      rw [dist_zero_right, norm_neg] at hlt
      nlinarith [norm_nonneg ((2 : ℝ) • latticeShift (dualBasis b hb) m)]
  have hseries' : HasSum (fun n : Fin 4 → ℤ => UnitAddTorus.mFourierCoeff Φ (-n)) (f 0) := by
    have hmf : ∀ n : Fin 4 → ℤ,
        UnitAddTorus.mFourierCoeff Φ n • UnitAddTorus.mFourier n 0 =
        UnitAddTorus.mFourierCoeff Φ n := fun n => by
      have : UnitAddTorus.mFourier n (0 : UnitAddTorus (Fin 4)) = 1 := by
        simp [UnitAddTorus.mFourier]
      rw [this, smul_eq_mul, mul_one]
    simp_rw [hmf, hΦ0] at hseries
    exact (Equiv.neg (Fin 4 → ℤ)).hasSum_iff.mpr hseries
  have hvol_pos : (0 : ℝ) < |(basisMatrix b).det| := abs_pos.mpr (basisMatrix_det_ne_zero b hb)
  have hscaled := hseries'.mul_left (((16 / |(basisMatrix b).det| : ℝ) : ℂ))
  refine hscaled.congr_fun fun n => ?_
  rw [hcoeff (-n), neg_neg, ← mul_assoc]
  have hcancel : (((16 / |(basisMatrix b).det| : ℝ) : ℂ) * ((|(basisMatrix b).det| / 16 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_mul]; norm_cast; field_simp [hvol_pos.ne']
  rw [hcancel, one_mul]

/-! ## Part 4: Binary Occupation Array Properties on Any Lattice Containing `2 X₀` -/

private def occArray (X₀ : Config) (b : Fin 4 → E4) : (Fin 4 → ℤ) → ℤ :=
  fun n => if ∃ i : X₀.Site, X₀.pos i = (1 / 2 : ℝ) • latticeShift b n then 1 else 0

private lemma half_latticeShift_injective (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) :
    Function.Injective (fun n : Fin 4 → ℤ => (1 / 2 : ℝ) • latticeShift b n) := by
  intro n₁ n₂ h
  have h1 : latticeShift b n₁ = latticeShift b n₂ := smul_right_injective E4 (by norm_num) h
  have hdiff : ∑ i : Fin 4, ((n₁ i : ℝ) - (n₂ i : ℝ)) • b i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h1
  ext i
  have hi := Fintype.linearIndependent_iff.mp hb (fun j => (n₁ j : ℝ) - (n₂ j : ℝ)) hdiff i
  exact_mod_cast sub_eq_zero.mp hi

private lemma arrayPairing_periodize
    (X₀ : Config) (hX₀_inj : Function.Injective X₀.pos)
    (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (hsupp : ∀ i : X₀.Site, ∃ v ∈ latticeSpan b, X₀.pos i = (1 / 2 : ℝ) • v)
    (g : 𝓢(E4, ℂ)) (hg : HasCompactSupport g) :
    arrayPairing (occArray X₀ b) (periodize b hb g) =
      ((|(basisMatrix b).det| / 16 : ℝ) : ℂ) * ∑' i : X₀.Site, (𝓕 g) (X₀.pos i) := by
  unfold arrayPairing
  simp_rw [torusFourierCoeff_periodize b hb g hg]
  have hcoord : ∀ i : X₀.Site, ∃ n : Fin 4 → ℤ, X₀.pos i = (1 / 2 : ℝ) • latticeShift b n := fun i => by
    obtain ⟨v, ⟨n, rfl⟩, hv⟩ := hsupp i; exact ⟨n, hv⟩
  choose idx hidx using hcoord
  have hidx_inj : Function.Injective idx := fun i₁ i₂ h =>
    hX₀_inj (by rw [hidx i₁, hidx i₂, h])
  have hrange : ∀ n : Fin 4 → ℤ,
      (occArray X₀ b n : ℂ) * (((|(basisMatrix b).det| / 16 : ℝ) : ℂ) *
        (𝓕 g) ((1 / 2 : ℝ) • latticeShift b n)) =
      (Set.range idx).indicator
        (fun n => ((|(basisMatrix b).det| / 16 : ℝ) : ℂ) * (𝓕 g) ((1 / 2 : ℝ) • latticeShift b n))
        n := fun n => by
    by_cases hmem : n ∈ Set.range idx
    · obtain ⟨i, rfl⟩ := hmem
      have hex : ∃ j : X₀.Site, X₀.pos j = (1 / 2 : ℝ) • latticeShift b (idx i) := ⟨i, hidx i⟩
      have hocc : occArray X₀ b (idx i) = 1 := ite_eq_left_iff.mpr fun h => (h hex).elim
      rw [Set.indicator_of_mem (Set.mem_range_self i), hocc, Int.cast_one, one_mul]
    · have hnex : ¬ ∃ j : X₀.Site, X₀.pos j = (1 / 2 : ℝ) • latticeShift b n := by
        rintro ⟨j, hj⟩
        have heq : idx j = n := half_latticeShift_injective b hb (by
          change (1 / 2 : ℝ) • latticeShift b (idx j) = (1 / 2 : ℝ) • latticeShift b n
          rw [← hidx j, hj])
        exact hmem ⟨j, heq⟩
      have hocc : occArray X₀ b n = 0 := ite_eq_right_iff.mpr fun h => (hnex h).elim
      rw [Set.indicator_of_notMem hmem, hocc, Int.cast_zero, zero_mul]
  simp_rw [hrange]
  have hts := tsum_subtype (Set.range idx)
    (fun n => ((|(basisMatrix b).det| / 16 : ℝ) : ℂ) * (𝓕 g) ((1 / 2 : ℝ) • latticeShift b n))
  rw [← hts]
  let e : X₀.Site ≃ Set.range idx := Equiv.ofInjective idx hidx_inj
  rw [← e.tsum_eq]
  rw [← tsum_mul_left]
  refine tsum_congr fun i => ?_
  change _ * (𝓕 g) ((1 / 2 : ℝ) • latticeShift b (idx i)) = _
  rw [← hidx i]

/-- Lift a `SmoothPeriodic` function `φ` supported in `B_∞(x, r) + ℤ⁴` (`0 < r < 1/4`) to a
compactly supported Schwartz function `g : 𝓢(E4, ℂ)` supported inside `T_neg(B_∞(x - m, r))`
whose periodization equals `φ`. -/
private lemma lift_smoothPeriodic_local
    (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (x : Fin 4 → ℝ) (m : Fin 4 → ℤ) (r : ℝ) (hr0 : 0 < r) (hr4 : r < 1 / 4)
    (φ : (Fin 4 → ℝ) → ℂ) (hφ_sp : SmoothPeriodic φ)
    (hφ_supp : ∀ y : Fin 4 → ℝ, φ y ≠ 0 → ∃ k : Fin 4 → ℤ, ∀ i, |y i - (x i + (k i : ℝ))| < r) :
    ∃ g : 𝓢(E4, ℂ),
      HasCompactSupport g ∧
      tsupport g ⊆ T_neg b hb '' {y : Fin 4 → ℝ | ∀ i : Fin 4, |y i - (x i - (m i : ℝ))| ≤ r} ∧
      periodize b hb g = φ ∧
      (∀ y : Fin 4 → ℝ, (∀ i, |y i - (x i - (m i : ℝ))| < r) → g (T_neg b hb y) = φ y) ∧
      (∀ y : Fin 4 → ℝ, (∃ i, r < |y i - (x i - (m i : ℝ))|) → g (T_neg b hb y) = 0) := by
  let boxOpen : Set (Fin 4 → ℝ) := {y | ∀ i : Fin 4, |y i - (x i - (m i : ℝ))| < r}
  let boxClosed : Set (Fin 4 → ℝ) := {y | ∀ i : Fin 4, |y i - (x i - (m i : ℝ))| ≤ r}
  let raw : E4 → ℂ := fun ξ =>
    if ∀ i : Fin 4, |(T_neg b hb).symm ξ i - (x i - (m i : ℝ))| < r then
      φ ((T_neg b hb).symm ξ)
    else 0
  have hraw_smooth : ContDiff ℝ ∞ raw := by
    rw [contDiff_iff_contDiffAt]
    intro ξ₀
    let y₀ := (T_neg b hb).symm ξ₀
    by_cases hbig : ∃ i : Fin 4, r < |y₀ i - (x i - (m i : ℝ))|
    · obtain ⟨i₀, hi₀⟩ := hbig
      let U : Set E4 := {ξ | r < |(T_neg b hb).symm ξ i₀ - (x i₀ - (m i₀ : ℝ))|}
      have hU_open : IsOpen U :=
        isOpen_lt continuous_const
          (((continuous_apply i₀).comp (T_neg b hb).symm.toContinuousLinearEquiv.continuous).sub
            continuous_const).abs
      have heq : raw =ᶠ[𝓝 ξ₀] fun _ => (0 : ℂ) := by
        filter_upwards [hU_open.mem_nhds hi₀] with ξ hξ
        have hnot : ¬ ∀ i : Fin 4, |(T_neg b hb).symm ξ i - (x i - (m i : ℝ))| < r :=
          fun hall => not_lt.mpr (hall i₀).le hξ
        simp [raw, hnot]
      exact contDiffAt_const.congr_of_eventuallyEq heq
    · push Not at hbig
      let δ : ℝ := r / 2
      let U : Set E4 := {ξ | ∀ i : Fin 4, |(T_neg b hb).symm ξ i - (x i - (m i : ℝ))| < r + δ}
      have hU_open : IsOpen U := by
        have hU_eq : U = ⋂ i : Fin 4,
            {ξ : E4 | |(T_neg b hb).symm ξ i - (x i - (m i : ℝ))| < r + δ} := by
          ext ξ; simp [U]
        rw [hU_eq]
        exact isOpen_iInter_of_finite fun i =>
          isOpen_lt
            (((continuous_apply i).comp (T_neg b hb).symm.toContinuousLinearEquiv.continuous).sub
              continuous_const).abs
            continuous_const
      have hξ₀_mem : ξ₀ ∈ U := fun i => by dsimp only [δ]; linarith [hbig i]
      have heq : raw =ᶠ[𝓝 ξ₀] fun ξ => φ ((T_neg b hb).symm ξ) := by
        filter_upwards [hU_open.mem_nhds hξ₀_mem] with ξ hξ
        by_cases hin : ∀ i : Fin 4, |(T_neg b hb).symm ξ i - (x i - (m i : ℝ))| < r
        · simp [raw, hin]
        · simp only [raw, hin, ↓reduceIte]
          symm
          by_contra hne
          obtain ⟨k, hk⟩ := hφ_supp ((T_neg b hb).symm ξ) hne
          have hkm : ∀ i : Fin 4, k i = -m i := fun i => by
            have h1 := hξ i
            have h2 := hk i
            have hdiff : |((k i + m i : ℤ) : ℝ)| < 1 := by
              have hident : ((k i + m i : ℤ) : ℝ) =
                  ((T_neg b hb).symm ξ i - (x i - (m i : ℝ))) -
                  ((T_neg b hb).symm ξ i - (x i + (k i : ℝ))) := by push_cast; ring
              rw [hident]
              calc |((T_neg b hb).symm ξ i - (x i - (m i : ℝ))) -
                      ((T_neg b hb).symm ξ i - (x i + (k i : ℝ)))|
                  ≤ |(T_neg b hb).symm ξ i - (x i - (m i : ℝ))| +
                      |(T_neg b hb).symm ξ i - (x i + (k i : ℝ))| := abs_sub _ _
                _ < (r + δ) + r := add_lt_add h1 h2
                _ < 1 := by dsimp [δ]; linarith
            have hZ : |k i + m i| < 1 := by exact_mod_cast hdiff
            have h0 : k i + m i = 0 := Int.abs_lt_one_iff.mp hZ
            omega
          apply hin; intro i
          have := hk i
          rw [hkm i, Int.cast_neg, ← sub_eq_add_neg] at this
          exact this
      have hcd : ContDiff ℝ ∞ (fun ξ : E4 => φ ((T_neg b hb).symm ξ)) :=
        hφ_sp.1.comp (T_neg b hb).symm.toContinuousLinearEquiv.contDiff
      exact hcd.contDiffAt.congr_of_eventuallyEq heq
  have hbox_compact : IsCompact boxClosed := by
    have heq : boxClosed = Set.univ.pi fun i : Fin 4 =>
        Set.Icc ((x i - (m i : ℝ)) - r) ((x i - (m i : ℝ)) + r) := by
      ext y
      simp only [boxClosed, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
        forall_true_left, abs_le]
      constructor <;> intro h i <;> constructor <;> linarith [(h i).1, (h i).2]
    rw [heq]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hK_compact : IsCompact (T_neg b hb '' boxClosed) :=
    hbox_compact.image (T_neg b hb).toContinuousLinearEquiv.continuous
  have htsupp : tsupport raw ⊆ T_neg b hb '' boxClosed := by
    refine closure_minimal (fun ξ hξ => ?_) hK_compact.isClosed
    have hin : ∀ i : Fin 4, |(T_neg b hb).symm ξ i - (x i - (m i : ℝ))| < r := by
      by_contra hnot; exact hξ (by simp [raw, hnot])
    exact ⟨(T_neg b hb).symm ξ, fun i => (hin i).le, (T_neg b hb).apply_symm_apply ξ⟩
  have hcompact : HasCompactSupport raw :=
    IsCompact.of_isClosed_subset hK_compact (isClosed_tsupport raw) htsupp
  let g : 𝓢(E4, ℂ) := HasCompactSupport.toSchwartzMap hcompact hraw_smooth
  refine ⟨g, hcompact, htsupp, ?_, ?_, ?_⟩
  · ext y
    unfold periodize
    by_cases hφ0 : φ y = 0
    · rw [hφ0]
      have hall : ∀ k : Fin 4 → ℤ, g (T_neg b hb (fun i => y i + (k i : ℝ))) = 0 := fun k => by
        change raw (T_neg b hb (fun i => y i + (k i : ℝ))) = 0
        dsimp only [raw]
        rw [LinearEquiv.symm_apply_apply]
        split_ifs
        · rw [hφ_sp.2 y k, hφ0]
        · rfl
      simp [hall]
    · obtain ⟨k₀, hk₀⟩ := hφ_supp y hφ0
      let k1 : Fin 4 → ℤ := fun i => -(k₀ i + m i)
      rw [tsum_eq_single k1]
      · change raw (T_neg b hb (fun i => y i + (k1 i : ℝ))) = φ y
        dsimp only [raw]
        rw [LinearEquiv.symm_apply_apply]
        have hin : ∀ i : Fin 4, |(y i + (k1 i : ℝ)) - (x i - (m i : ℝ))| < r := fun i => by
          have : (y i + (k1 i : ℝ)) - (x i - (m i : ℝ)) = y i - (x i + (k₀ i : ℝ)) := by
            dsimp [k1]; push_cast; ring
          rw [this]; exact hk₀ i
        rw [ite_eq_left_iff.mpr fun h => (h hin).elim, hφ_sp.2 y k1]
      · intro k hk
        change raw (T_neg b hb (fun i => y i + (k i : ℝ))) = 0
        dsimp only [raw]
        rw [LinearEquiv.symm_apply_apply]
        have hnot : ¬ ∀ i : Fin 4, |(y i + (k i : ℝ)) - (x i - (m i : ℝ))| < r := by
          intro hin
          apply hk; ext i
          have h1 := hin i; have h2 := hk₀ i
          have hdiff : |((k i + k₀ i + m i : ℤ) : ℝ)| < 1 := by
            have hident : ((k i + k₀ i + m i : ℤ) : ℝ) =
                ((y i + (k i : ℝ)) - (x i - (m i : ℝ))) - (y i - (x i + (k₀ i : ℝ))) := by
              push_cast; ring
            rw [hident]
            calc |((y i + (k i : ℝ)) - (x i - (m i : ℝ))) - (y i - (x i + (k₀ i : ℝ)))|
                ≤ |(y i + (k i : ℝ)) - (x i - (m i : ℝ))| + |y i - (x i + (k₀ i : ℝ))| :=
                  abs_sub _ _
              _ < r + r := add_lt_add h1 h2
              _ < 1 := by linarith
          have hZ : |k i + k₀ i + m i| < 1 := by exact_mod_cast hdiff
          have h0 : k i + k₀ i + m i = 0 := Int.abs_lt_one_iff.mp hZ
          dsimp [k1]; omega
        rw [ite_eq_right_iff.mpr fun h => (hnot h).elim]
  · intro y hy
    change raw (T_neg b hb y) = φ y
    dsimp only [raw]; rw [LinearEquiv.symm_apply_apply, ite_eq_left_iff.mpr fun h => (h hy).elim]
  · intro y ⟨i₀, hi₀⟩
    change raw (T_neg b hb y) = 0
    dsimp only [raw]; rw [LinearEquiv.symm_apply_apply]
    rw [ite_eq_right_iff.mpr fun hall => (not_lt.mpr (hall i₀).le hi₀).elim]

/-- **Step 3 Unified Consequences:** For any full-rank lattice `L` (basis `b`) containing `2 X₀`,
its binary occupation array `a = occArray X₀ b` satisfies:
1. `∀ w ∈ dualLattice b, w ≠ 0 → 1 ≤ ‖2 • w‖^2`;
2. `HasIsolatedOriginMass a (|(basisMatrix b).det| / 32)`;
3. `ArrayHasUnitGapForBasis b hb a`. -/
private lemma array_props_of_lattice
    (X₀ : Config) (hX₀_inj : Function.Injective X₀.pos) (hX₀_Gap : X₀.UnitGap)
    (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (hsupp : ∀ i : X₀.Site, ∃ v ∈ latticeSpan b, X₀.pos i = (1 / 2 : ℝ) • v) :
    (∀ w ∈ dualLattice b, w ≠ 0 → (1 : ℝ) ≤ ‖(2 : ℝ) • w‖ ^ 2) ∧
    HasIsolatedOriginMass (occArray X₀ b) (|(basisMatrix b).det| / 32) ∧
    ArrayHasUnitGapForBasis b hb (occArray X₀ b) := by
  let a := occArray X₀ b
  let vol : ℝ := |(basisMatrix b).det|
  have hvol_pos : 0 < vol := abs_pos.mpr (basisMatrix_det_ne_zero b hb)
  -- (a) Minimum of 2L* is ≥ 1
  have hdual : ∀ w ∈ dualLattice b, w ≠ 0 → (1 : ℝ) ≤ ‖(2 : ℝ) • w‖ ^ 2 := by
    intro w hw hw0
    by_contra hlt; push Not at hlt
    have hnorm_lt : ‖(2 : ℝ) • w‖ < 1 := by nlinarith [norm_nonneg ((2 : ℝ) • w)]
    have hnorm_pos : 0 < ‖(2 : ℝ) • w‖ := norm_pos_iff.mpr (smul_ne_zero two_ne_zero hw0)
    let r : ℝ := min ((1 - ‖(2 : ℝ) • w‖) / 2) (‖(2 : ℝ) • w‖ / 2)
    have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
    let g₁ : 𝓢(E4, ℂ) := bumpAt r hr_pos
    have hg₁_supp : HasCompactSupport g₁ := bumpAt_hasCompactSupport r hr_pos
    have hg₁_ball : tsupport g₁ ⊆ Metric.ball (0 : E4) 1 :=
      (bumpAt_tsupport_subset_ball r hr_pos).trans
        (Metric.ball_subset_ball (by have := min_le_left ((1 - ‖(2 : ℝ) • w‖) / 2) (‖(2 : ℝ) • w‖ / 2); linarith))
    -- Express 2 • w = T_neg b hb k for some k ∈ ℤ⁴
    rw [← dualBasis_span_eq_dualLattice b hb] at hw
    obtain ⟨m, rfl⟩ := hw
    let k : Fin 4 → ℤ := fun i => -m i
    have hTk : T_neg b hb (fun i => (k i : ℝ)) = (2 : ℝ) • latticeShift (dualBasis b hb) m := by
      rw [T_neg_apply]; unfold latticeShift
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => by
        dsimp [k]; rw [Int.cast_neg, smul_smul]; ring_nf
    -- Shifted bump g₂ ξ = g₁ (ξ + (2 : ℝ) • w)
    let w2 : E4 := (2 : ℝ) • latticeShift (dualBasis b hb) m
    have hg₂_smooth : ContDiff ℝ ∞ (fun ξ : E4 => g₁ (ξ + w2)) :=
      (g₁.smooth ⊤).comp (contDiff_id.add contDiff_const)
    have hg₂_tsupp : tsupport (fun ξ : E4 => g₁ (ξ + w2)) ⊆ Metric.closedBall (-w2) (r / 2) := by
      refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
      have hmem : ξ + w2 ∈ tsupport g₁ := subset_tsupport g₁ hξ
      have hle := Metric.mem_closedBall.mp (bumpAt_tsupport_subset_closedBall r hr_pos hmem)
      rw [dist_zero_right] at hle
      rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]; exact hle
    have hg₂_compact : HasCompactSupport (fun ξ : E4 => g₁ (ξ + w2)) :=
      IsCompact.of_isClosed_subset (isCompact_closedBall (-w2) (r / 2))
        (isClosed_tsupport _) hg₂_tsupp
    let g₂ : 𝓢(E4, ℂ) := HasCompactSupport.toSchwartzMap hg₂_compact hg₂_smooth
    have hg₂_ball : tsupport g₂ ⊆ Metric.ball (0 : E4) 1 := by
      refine hg₂_tsupp.trans fun ξ hξ => ?_
      rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add] at hξ
      rw [Metric.mem_ball, dist_zero_right]
      have htri : ‖ξ‖ ≤ ‖ξ + w2‖ + ‖w2‖ := by
        simpa only [add_sub_cancel_right] using norm_sub_le (ξ + w2) w2
      have hr1 : r ≤ (1 - ‖w2‖) / 2 := min_le_left _ _
      linarith
    -- periodize g₂ = periodize g₁
    have hper_eq : periodize b hb g₂ = periodize b hb g₁ := by
      ext y; unfold periodize
      have hshift : ∀ n : Fin 4 → ℤ,
          g₂ (T_neg b hb (fun i => y i + (n i : ℝ))) =
          g₁ (T_neg b hb (fun i => y i + ((n + k) i : ℝ))) := fun n => by
        change g₁ (T_neg b hb (fun i => y i + (n i : ℝ)) + w2) = _
        dsimp only [w2]
        rw [← hTk, ← map_add]
        congr 2; ext i; simp [add_assoc]
      simp_rw [hshift]
      exact (Equiv.addRight k).tsum_eq (fun n => g₁ (T_neg b hb (fun i => y i + (n i : ℝ))))
    -- Evaluate arrayPairing both ways!
    have hval1 : arrayPairing a (periodize b hb g₁) = ((vol / 32 : ℝ) : ℂ) := by
      rw [arrayPairing_periodize X₀ hX₀_inj b hb hsupp g₁ hg₁_supp,
        (hX₀_Gap g₁ hg₁_supp hg₁_ball).tsum_eq, bumpAt_zero r hr_pos, mul_one]
      dsimp only [vol]; push_cast; ring
    have hval2 : arrayPairing a (periodize b hb g₂) = 0 := by
      rw [arrayPairing_periodize X₀ hX₀_inj b hb hsupp g₂ hg₂_compact,
        (hX₀_Gap g₂ hg₂_compact hg₂_ball).tsum_eq]
      have hg₂0 : g₂ 0 = 0 := by
        change g₁ (0 + w2) = 0
        rw [zero_add]
        have hr2 : r / 2 ≤ ‖w2‖ := by
          have := min_le_right ((1 - ‖w2‖) / 2) (‖w2‖ / 2); linarith
        exact bumpAt_eq_zero_of_le r hr_pos hr2
      simp [hg₂0]
    rw [hper_eq, hval1] at hval2
    have : (vol / 32 : ℝ) = 0 := by exact_mod_cast hval2
    linarith
  -- Bound on ‖T_neg y‖ in terms of max_i |y i|
  let M : ℝ := (∑ i : Fin 4, 2 * ‖dualBasis b hb i‖) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : Fin 4, 2 * ‖dualBasis b hb i‖ := Finset.sum_nonneg fun i _ => by positivity
    linarith
  have hT_le : ∀ (y : Fin 4 → ℝ) (ρ : ℝ), (∀ i, |y i| ≤ ρ) → ‖T_neg b hb y‖ ≤ M * ρ := by
    intro y ρ hy
    have hρ_nn : 0 ≤ ρ := (abs_nonneg (y 0)).trans (hy 0)
    rw [T_neg_apply]
    calc ‖∑ j : Fin 4, (-2 * y j) • dualBasis b hb j‖
        ≤ ∑ j : Fin 4, ‖(-2 * y j) • dualBasis b hb j‖ := norm_sum_le _ _
      _ = ∑ j : Fin 4, (2 * ‖dualBasis b hb j‖) * |y j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring
      _ ≤ ∑ j : Fin 4, (2 * ‖dualBasis b hb j‖) * ρ :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy j) (by positivity)
      _ = (∑ j : Fin 4, 2 * ‖dualBasis b hb j‖) * ρ := by rw [← Finset.sum_mul]
      _ ≤ M * ρ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hρ_nn
  -- (b) HasIsolatedOriginMass a (vol / 32)
  have hIso : HasIsolatedOriginMass a (vol / 32) := by
    let r : ℝ := min (1 / 8) (1 / (2 * M))
    have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
    have hr4 : r < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨r, hr0, fun φ hφ_sp hφ_supp => ?_⟩
    have hφ_supp' : ∀ y : Fin 4 → ℝ, φ y ≠ 0 →
        ∃ k : Fin 4 → ℤ, ∀ i, |y i - ((0 : Fin 4 → ℝ) i + (k i : ℝ))| < r := fun y hy => by
      simpa using hφ_supp y hy
    obtain ⟨g, hg_comp, hg_supp, hper, hg_in, _⟩ :=
      lift_smoothPeriodic_local b hb 0 0 r hr0 hr4 φ hφ_sp hφ_supp'
    have hg_ball : tsupport g ⊆ Metric.ball (0 : E4) 1 := by
      refine hg_supp.trans ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hy' : ∀ i, |y i| ≤ r := fun i => by simpa using hy i
      have hrM : M * r ≤ 1 / 2 := by
        have h1 : r ≤ 1 / (2 * M) := min_le_right _ _
        calc M * r ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left h1 hM_pos.le
          _ = 1 / 2 := by field_simp [hM_pos.ne']
      exact (hT_le y r hy').trans_lt (by linarith)
    have hg0 : g 0 = φ 0 := by
      have h0 := hg_in 0 (fun i => by simpa using hr0)
      simpa [map_zero] using h0
    conv_lhs => rw [← hper]
    rw [arrayPairing_periodize X₀ hX₀_inj b hb hsupp g hg_comp,
      (hX₀_Gap g hg_comp hg_ball).tsum_eq, hg0, ← mul_assoc]
    congr 1
    dsimp only [vol]; push_cast; ring
  -- (c) ArrayHasUnitGapForBasis b hb a
  have hAGap : ArrayHasUnitGapForBasis b hb a := by
    intro x hx_supp hx_notInt m
    by_contra hlt; push Not at hlt
    let ξ₀ : E4 := T_neg b hb (fun i => x i - (m i : ℝ))
    have hnorm_eq : ‖ξ₀‖ = ‖∑ i : Fin 4, (2 * (x i - (m i : ℝ))) • dualBasis b hb i‖ := by
      have hneg : ξ₀ = -(∑ i : Fin 4, (2 * (x i - (m i : ℝ))) • dualBasis b hb i) := by
        dsimp only [ξ₀]; rw [T_neg_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [neg_mul, neg_smul]
      rw [hneg, norm_neg]
    have hξ₀_lt : ‖ξ₀‖ < 1 := by
      rw [hnorm_eq]; nlinarith [norm_nonneg (∑ i : Fin 4, (2 * (x i - (m i : ℝ))) • dualBasis b hb i)]
    obtain ⟨i₀, hi₀⟩ := hx_notInt
    have hcoord_pos : 0 < |x i₀ - (m i₀ : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (hi₀ (m i₀)))
    let r : ℝ := min (min (1 / 8) ((1 - ‖ξ₀‖) / (2 * M))) (|x i₀ - (m i₀ : ℝ)| / 2)
    have hr0 : 0 < r := lt_min (lt_min (by norm_num) (by positivity)) (by linarith)
    have hr4 : r < 1 / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
    apply hx_supp
    refine ⟨r, hr0, fun φ hφ_sp hφ_supp => ?_⟩
    obtain ⟨g, hg_comp, hg_supp, hper, _, hg_out⟩ :=
      lift_smoothPeriodic_local b hb x m r hr0 hr4 φ hφ_sp hφ_supp
    have hg_ball : tsupport g ⊆ Metric.ball (0 : E4) 1 := by
      refine hg_supp.trans ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hdecomp : T_neg b hb y = ξ₀ + T_neg b hb (fun i => y i - (x i - (m i : ℝ))) := by
        dsimp only [ξ₀]; rw [← map_add]; congr 1; ext i; simp only [Pi.add_apply]; ring
      rw [hdecomp]
      have hle := hT_le (fun i => y i - (x i - (m i : ℝ))) r hy
      have hrM : M * r ≤ (1 - ‖ξ₀‖) / 2 := by
        have h1 : r ≤ (1 - ‖ξ₀‖) / (2 * M) := (min_le_left _ _).trans (min_le_right _ _)
        calc M * r ≤ M * ((1 - ‖ξ₀‖) / (2 * M)) := mul_le_mul_of_nonneg_left h1 hM_pos.le
          _ = (1 - ‖ξ₀‖) / 2 := by field_simp [hM_pos.ne']
      calc ‖ξ₀ + T_neg b hb (fun i => y i - (x i - (m i : ℝ)))‖
          ≤ ‖ξ₀‖ + ‖T_neg b hb (fun i => y i - (x i - (m i : ℝ)))‖ := norm_add_le _ _
        _ ≤ ‖ξ₀‖ + M * r := by linarith
        _ < 1 := by linarith
    have hg0 : g 0 = 0 := by
      have h0 := hg_out 0 ⟨i₀, by
        simp only [Pi.zero_apply, zero_sub, abs_neg]
        have : r ≤ |x i₀ - (m i₀ : ℝ)| / 2 := min_le_right _ _
        linarith⟩
      simpa [map_zero] using h0
    rw [← hper, arrayPairing_periodize X₀ hX₀_inj b hb hsupp g hg_comp,
      (hX₀_Gap g hg_comp hg_ball).tsum_eq, hg0, mul_zero, mul_zero]
  exact ⟨hdual, hIso, hAGap⟩

/-! ## Part 5: Main Extension Theorem (`sec2_integral_extension`) -/

/-- **§2.1 Maximal even integral lattice extension:** Any translation-bounded unit-gap
`AllHalfInt` configuration translates into `M / 2` for a maximal even integral lattice `M`
of integer covolume `1 ≤ d ≤ 32` with the stated binary array, gap, and unoccupied-site
properties. -/
theorem sec2_integral_extension
    (hAA : AA_UnitGapSimple)
    (hAQ : AQ_FiniteAlphabetSpectrum)
    (X : Config) (hTB : X.TranslationBounded) (hGap : X.UnitGap) (hHalf : AllHalfInt X) :
    ∃ (t₀ : E4) (b : Fin 4 → E4) (hM : MaximalEvenLattice b) (d : ℕ),
      1 ≤ d ∧ d ≤ 32 ∧ (gramMatrix b).det = (d : ℝ) ^ 2 ∧
      (∀ i : X.Site, ∃ v ∈ latticeSpan b, X.pos i - t₀ = (1 / 2 : ℝ) • v) ∧
      (∀ w ∈ dualLattice b, w ≠ 0 → (1 : ℝ) ≤ ‖(2 : ℝ) • w‖ ^ 2) ∧
      (∃ a : (Fin 4 → ℤ) → ℤ,
        (∃ B : ℕ, ∀ v, |a v| ≤ (B : ℤ)) ∧
        HasIsolatedOriginMass a ((d : ℝ) / 32) ∧
        ArrayHasUnitGapForBasis b hM.1.1 a) ∧
      (d < 32 → ∃ Z : Config, Z.TranslationBounded ∧ ScaledUnitGap Z (16 / (d : ℝ) - 1 / 2)) := by
  -- Step 1: Nonemptiness & translating a site i₀ to 0
  have hne : Nonempty X.Site := by
    by_contra hemp
    have : IsEmpty X.Site := not_nonempty_iff.mp hemp
    have hsum := hGap (bumpAt 1 zero_lt_one) (bumpAt_hasCompactSupport 1 zero_lt_one)
      (bumpAt_tsupport_subset_ball 1 zero_lt_one)
    rw [bumpAt_zero 1 zero_lt_one, mul_one] at hsum
    have h0 := hsum.unique (hasSum_zero.congr_fun fun i => (IsEmpty.false i).elim)
    norm_num at h0
  obtain ⟨i₀⟩ := hne
  let t₀ : E4 := X.pos i₀
  let X₀ : Config := X.translate (-t₀)
  have hX₀_TB : X₀.TranslationBounded := translationBounded_translate hTB (-t₀)
  have hX₀_Gap : X₀.UnitGap := unitGap_translate hGap (-t₀)
  have hX₀_inj : Function.Injective X₀.pos := hAA X₀ hX₀_TB hX₀_Gap
  have hX₀_i₀ : X₀.pos i₀ = 0 := by change X.pos i₀ + (-X.pos i₀) = 0; simp
  have hX₀_half : AllHalfInt X₀ := fun i j => by
    change ∃ m : ℤ, ‖(X.pos i + -t₀) - (X.pos j + -t₀)‖ ^ 2 = (m : ℝ) / 2
    simpa only [add_sub_add_right_eq_sub] using hHalf i j
  -- Step 2: Even integral lattice K = ⟨2 X₀⟩
  have hgen_even : ∀ i : X₀.Site, ∃ m : ℤ, ‖(2 : ℝ) • X₀.pos i‖ ^ 2 = 2 * (m : ℝ) := fun i => by
    obtain ⟨m, hm⟩ := hX₀_half i i₀
    rw [hX₀_i₀, sub_zero] at hm
    refine ⟨m, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow, hm]; ring
  have hgen_inner : ∀ i j : X₀.Site, ∃ m : ℤ,
      ⟪(2 : ℝ) • X₀.pos i, (2 : ℝ) • X₀.pos j⟫_ℝ = (m : ℝ) := fun i j => by
    obtain ⟨mi, hmi⟩ := hgen_even i
    obtain ⟨mj, hmj⟩ := hgen_even j
    obtain ⟨mij, hmij⟩ := hX₀_half i j
    have hdiff_sq : ‖(2 : ℝ) • X₀.pos i - (2 : ℝ) • X₀.pos j‖ ^ 2 = 2 * (mij : ℝ) := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow, hmij]
      ring
    have hpol := norm_sub_sq_real ((2 : ℝ) • X₀.pos i) ((2 : ℝ) • X₀.pos j)
    refine ⟨mi + mj - mij, ?_⟩
    push_cast; linarith
  -- X₀ spans ℝ⁴ (otherwise shift a bump in frequency along an orthogonal unit vector u)
  have hspan_top : Submodule.span ℝ (Set.range (fun i : X₀.Site => (2 : ℝ) • X₀.pos i)) = ⊤ := by
    by_contra hne_top
    let S := Submodule.span ℝ (Set.range (fun i : X₀.Site => (2 : ℝ) • X₀.pos i))
    have horth_ne : Sᗮ ≠ ⊥ := by
      intro hbot
      have htop : S = ⊤ := by
        rw [← Submodule.orthogonal_orthogonal S, hbot, Submodule.bot_orthogonal_eq_top]
      exact hne_top htop
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    let u₀ : E4 := ‖u‖⁻¹ • u
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hu_ne),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
    have hu₀_orth : ∀ i : X₀.Site, ⟪u₀, X₀.pos i⟫_ℝ = 0 := fun i => by
      have h1 : ⟪(2 : ℝ) • X₀.pos i, u⟫_ℝ = 0 :=
        hu_mem _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [real_inner_smul_left, real_inner_comm] at h1
      have h2 : ⟪u, X₀.pos i⟫_ℝ = 0 := by linarith
      dsimp only [u₀]; rw [real_inner_smul_left, h2, mul_zero]
    let f : 𝓢(E4, ℂ) := bumpAt (1 / 4) (by norm_num)
    let shift : E4 := (1 / 2 : ℝ) • u₀
    have hshift_norm : ‖shift‖ = 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hu₀_norm, mul_one]
    have hg_smooth : ContDiff ℝ ∞ (fun y : E4 => f (y - shift)) :=
      (f.smooth ⊤).comp (contDiff_id.sub contDiff_const)
    have hg_tsupp : tsupport (fun y : E4 => f (y - shift)) ⊆ Metric.closedBall shift (1 / 8) := by
      refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
      have hmem := bumpAt_tsupport_subset_closedBall (1 / 4) (by norm_num) (subset_tsupport f hy)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith
    have hg_comp : HasCompactSupport (fun y : E4 => f (y - shift)) :=
      IsCompact.of_isClosed_subset (isCompact_closedBall shift (1 / 8)) (isClosed_tsupport _) hg_tsupp
    let g : 𝓢(E4, ℂ) := HasCompactSupport.toSchwartzMap hg_comp hg_smooth
    have hg_ball : tsupport g ⊆ Metric.ball (0 : E4) 1 := by
      refine hg_tsupp.trans fun y hy => ?_
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      rw [Metric.mem_ball, dist_zero_right]
      have htri : ‖y‖ ≤ ‖y - shift‖ + ‖shift‖ := by
        simpa only [sub_add_cancel] using norm_add_le (y - shift) shift
      linarith
    have hg0 : g 0 = 0 := by
      change f (0 - shift) = 0
      rw [zero_sub]
      refine bumpAt_eq_zero_of_le (1 / 4) (by norm_num) ?_
      rw [norm_neg, hshift_norm]; norm_num
    have hFg_eq : ∀ i : X₀.Site, (𝓕 g) (X₀.pos i) = (𝓕 f) (X₀.pos i) := fun i => by
      rw [SchwartzMap.fourier_coe g, SchwartzMap.fourier_coe f, Real.fourier_eq', Real.fourier_eq']
      simp only [g, HasCompactSupport.toSchwartzMap_toFun]
      rw [← integral_sub_right_eq_self (f := fun y : E4 =>
          Complex.exp (((-2 * π * ⟪y, X₀.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I) • f (y - shift)) (-shift)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [sub_neg_eq_add, add_sub_cancel_right]
      have hin : ⟪y + shift, X₀.pos i⟫_ℝ = ⟪y, X₀.pos i⟫_ℝ := by
        rw [inner_add_left]; dsimp only [shift]
        rw [real_inner_smul_left, hu₀_orth i, mul_zero, add_zero]
      rw [hin]
    have hsum_f := hX₀_Gap f (bumpAt_hasCompactSupport (1 / 4) (by norm_num))
      ((bumpAt_tsupport_subset_ball (1 / 4) (by norm_num)).trans (Metric.ball_subset_ball (by norm_num)))
    have hsum_g := hX₀_Gap g hg_comp hg_ball
    rw [bumpAt_zero] at hsum_f
    rw [hg0, mul_zero] at hsum_g
    have hsum_eq : (1 / 2 : ℂ) * 1 = 0 := hsum_f.unique (hsum_g.congr_fun fun i => (hFg_eq i).symm)
    norm_num at hsum_eq
  -- Pick 4 linearly independent sites y_j = 2 • X₀.pos (idx j)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent ℝ (Set.range (fun i : X₀.Site => (2 : ℝ) • X₀.pos i))
  have : Finite s := hs_li.finite
  let : Fintype s := Fintype.ofFinite s
  have hs_card : Fintype.card s = 4 := by
    have h1 := finrank_span_eq_card hs_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span, hspan_top,
      finrank_top, finrank_euclideanSpace_fin] at h1
    exact h1.symm
  let e_s : Fin 4 ≃ s := (Fintype.equivFinOfCardEq hs_card).symm
  let y : Fin 4 → E4 := fun j => (e_s j : E4)
  have hy_li : LinearIndependent ℝ y := hs_li.comp e_s e_s.injective
  have hy_range : ∀ j : Fin 4, ∃ i : X₀.Site, (2 : ℝ) • X₀.pos i = y j := fun j =>
    hs_sub (e_s j).2
  choose idx_y hidx_y using hy_range
  -- K = span_ℤ(range (fun i => 2 • X₀.pos i)) ≤ dualLattice y
  let K : Submodule ℤ E4 := Submodule.span ℤ (Set.range (fun i : X₀.Site => (2 : ℝ) • X₀.pos i))
  have hK_le : K ≤ Submodule.span ℤ (Set.range (dualBasis y hy_li)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change (2 : ℝ) • X₀.pos i ∈ (Submodule.span ℤ (Set.range (dualBasis y hy_li)) : Set E4)
    rw [← latticeSpan_eq_zspan, dualBasis_span_eq_dualLattice y hy_li]
    intro j
    rw [← hidx_y j]
    exact hgen_inner i (idx_y j)
  have hy_mem_K : ∀ j : Fin 4, y j ∈ K := fun j =>
    Submodule.subset_span ⟨idx_y j, hidx_y j⟩
  obtain ⟨bK, hbK_li, hbK_span⟩ :=
    basis_of_rank4_sublattice hy_li (dualBasis_linearIndependent y hy_li) K hy_mem_K hK_le
  -- K is even integral
  have hK_int : ∀ u ∈ K, ∀ v ∈ K, ∃ m : ℤ, ⟪u, v⟫_ℝ = (m : ℝ) := by
    intro u hu
    refine Submodule.span_induction (p := fun u _ => ∀ v ∈ K, ∃ m : ℤ, ⟪u, v⟫_ℝ = (m : ℝ))
      ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, rfl⟩ v hv
      refine Submodule.span_induction (p := fun v _ => ∃ m : ℤ, ⟪(2 : ℝ) • X₀.pos i, v⟫_ℝ = (m : ℝ))
        ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨j, rfl⟩; exact hgen_inner i j
      · exact ⟨0, by simp⟩
      · intro v₁ v₂ _ _ ⟨m₁, h₁⟩ ⟨m₂, h₂⟩
        exact ⟨m₁ + m₂, by rw [inner_add_right, h₁, h₂]; push_cast; ring⟩
      · intro c v _ ⟨m, hm⟩
        exact ⟨c * m, by rw [zsmul_eq_real_smul, real_inner_smul_right, hm]; push_cast; ring⟩
    · intro v _; exact ⟨0, by simp⟩
    · intro u₁ u₂ _ _ h₁ h₂ v hv
      obtain ⟨m₁, hm₁⟩ := h₁ v hv; obtain ⟨m₂, hm₂⟩ := h₂ v hv
      exact ⟨m₁ + m₂, by rw [inner_add_left, hm₁, hm₂]; push_cast; ring⟩
    · intro c u _ hu v hv
      obtain ⟨m, hm⟩ := hu v hv
      exact ⟨c * m, by rw [zsmul_eq_real_smul, real_inner_smul_left, hm]; push_cast; ring⟩
  have hK_even : ∀ u ∈ K, ∃ m : ℤ, ‖u‖ ^ 2 = 2 * (m : ℝ) := by
    intro u hu
    refine Submodule.span_induction (p := fun u _ => ∃ m : ℤ, ‖u‖ ^ 2 = 2 * (m : ℝ))
      ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, rfl⟩; exact hgen_even i
    · exact ⟨0, by simp⟩
    · intro u₁ u₂ hu₁ hu₂ ⟨m₁, h₁⟩ ⟨m₂, h₂⟩
      obtain ⟨m₁₂, h₁₂⟩ := hK_int u₁ hu₁ u₂ hu₂
      refine ⟨m₁ + m₂ + m₁₂, ?_⟩
      rw [norm_add_sq_real, h₁, h₂, h₁₂]; push_cast; ring
    · intro c u _ ⟨m, hm⟩
      refine ⟨c ^ 2 * m, ?_⟩
      rw [zsmul_eq_real_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hm]
      push_cast; ring
  have hbK_mem : ∀ j : Fin 4, bK j ∈ K := fun j => by
    rw [← SetLike.mem_coe, ← hbK_span]; exact ⟨Pi.single j 1, (latticeShift_single bK j).symm⟩
  have hbK_even : EvenIntegralBasis bK :=
    ⟨hbK_li, fun j => hK_even _ (hbK_mem j), fun i j => hK_int _ (hbK_mem i) _ (hbK_mem j)⟩
  have hsuppK : ∀ i : X₀.Site, ∃ v ∈ latticeSpan bK, X₀.pos i = (1 / 2 : ℝ) • v := fun i => by
    refine ⟨(2 : ℝ) • X₀.pos i, ?_, by rw [smul_smul]; norm_num⟩
    rw [hbK_span]; exact Submodule.subset_span ⟨i, rfl⟩
  -- Step 3 applied to K: rationality, integrality, and vol(K) ≤ 32
  obtain ⟨hdualK, hIsoK, _⟩ := array_props_of_lattice X₀ hX₀_inj hX₀_Gap bK hbK_li hsuppK
  have haK_bdd : ∃ B : ℕ, ∀ v, |occArray X₀ bK v| ≤ (B : ℤ) :=
    ⟨1, fun v => by unfold occArray; split_ifs <;> norm_num⟩
  obtain ⟨hSuppK, _⟩ := hAQ 4 (occArray X₀ bK) haK_bdd
  obtain ⟨qK, hqK⟩ := isolated_origin_rational 4 (occArray X₀ bK)
    (|(basisMatrix bK).det| / 32) haK_bdd hSuppK hIsoK
  -- vol(K) = 32 * qK ∈ ℚ and vol(K)^2 = (gramMatrix bK).det ∈ ℤ ⟹ vol(K) ∈ ℕ
  let rK : ℚ := 32 * qK
  have hrK_eq : (rK : ℝ) = |(basisMatrix bK).det| := by
    dsimp only [rK]; push_cast; rw [hqK]; ring
  have hvolK_pos : 0 < |(basisMatrix bK).det| := abs_pos.mpr (basisMatrix_det_ne_zero bK hbK_li)
  have hrK_pos : 0 < rK := by exact_mod_cast (hrK_eq.symm ▸ hvolK_pos)
  choose GKZ_fn hGKZ using hbK_even.2.2
  let GKZ : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of GKZ_fn
  have hGK_det : (gramMatrix bK).det = (GKZ.det : ℝ) := by
    have h1 : gramMatrix bK = GKZ.map (Int.cast : ℤ → ℝ) := by ext i j; exact hGKZ i j
    rw [h1, det_map_intCast GKZ]
  have hrK_sq : rK ^ 2 = (GKZ.det : ℚ) := by
    have hreal : ((rK ^ 2 : ℚ) : ℝ) = ((GKZ.det : ℚ) : ℝ) := by
      simp only [Rat.cast_pow, Rat.cast_intCast, hrK_eq, abs_basisMatrix_det_sq, hGK_det]
    exact_mod_cast hreal
  have hrK_den : rK.den = 1 := by
    have hmul : (rK.num : ℚ) ^ 2 = (GKZ.det : ℚ) * (rK.den : ℚ) ^ 2 := by
      have hne : (rK.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr rK.den_nz
      have hq : rK = (rK.num : ℚ) / (rK.den : ℚ) := (Rat.num_div_den rK).symm
      rw [hq, div_pow, div_eq_iff (pow_ne_zero 2 hne)] at hrK_sq
      exact hrK_sq
    have hmulZ : rK.num ^ 2 = GKZ.det * (rK.den : ℤ) ^ 2 := by exact_mod_cast hmul
    have hdvdZ : (rK.den : ℤ) ∣ rK.num ^ 2 := ⟨GKZ.det * rK.den, by linarith⟩
    have hdvdN : rK.den ∣ rK.num.natAbs ^ 2 := by
      have h1 : (rK.den : ℤ) ∣ ((rK.num.natAbs ^ 2 : ℕ) : ℤ) := by
        simpa [Int.natAbs_sq] using hdvdZ
      exact_mod_cast h1
    have hcop : Nat.Coprime rK.den (rK.num.natAbs ^ 2) := (rK.reduced.symm).pow_right 2
    exact Nat.dvd_one.mp (hcop.dvd_of_dvd_mul_right (by simpa using hdvdN))
  let dK : ℕ := rK.num.toNat
  have hrK_num_pos : 0 < rK.num := Rat.num_pos.mpr hrK_pos
  have hdK_eq : (dK : ℝ) = |(basisMatrix bK).det| := by
    rw [← hrK_eq]
    have h1 : rK = (rK.num : ℚ) := by
      have := (Rat.num_div_den rK).symm; rw [hrK_den] at this; simpa using this
    rw [h1]
    have h2 : (dK : ℤ) = rK.num := Int.toNat_of_nonneg hrK_num_pos.le
    rw [← h2]; norm_cast
  have hdK_pos : 1 ≤ dK := by omega
  have hdetK : (gramMatrix bK).det = (dK : ℝ) ^ 2 := by
    rw [← abs_basisMatrix_det_sq, hdK_eq]
  -- Prove dK ≤ 32 using Poisson summation on rawPosBump!
  have hdK_le32 : dK ≤ 32 := by
    have hraw_comp : HasCompactSupport rawPosBump :=
      IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) (1 / 2))
        (isClosed_tsupport _) rawPosBump_tsupport
    have hraw_ball : tsupport rawPosBump ⊆ Metric.ball (0 : E4) 1 :=
      rawPosBump_tsupport.trans (Metric.closedBall_subset_ball (by norm_num))
    have hsum_lat := poisson_half_lattice bK hbK_li hdualK rawPosBump hraw_comp hraw_ball
    have hsum_X := hX₀_Gap rawPosBump hraw_comp hraw_ball
    have hre_lat : HasSum (fun n : Fin 4 → ℤ =>
        ((𝓕 rawPosBump) ((1 / 2 : ℝ) • latticeShift bK n)).re)
        ((16 / (dK : ℝ)) * (rawPosBump 0).re) := by
      have h1 := Complex.reCLM.hasSum hsum_lat
      have heq : Complex.reCLM (((16 / |(basisMatrix bK).det| : ℝ) : ℂ) * rawPosBump 0) =
          (16 / (dK : ℝ)) * (rawPosBump 0).re := by
        change (((16 / |(basisMatrix bK).det| : ℝ) : ℂ) * rawPosBump 0).re = _
        rw [← hdK_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rwa [heq] at h1
    have hre_X : HasSum (fun i : X₀.Site => ((𝓕 rawPosBump) (X₀.pos i)).re)
        ((1 / 2 : ℝ) * (rawPosBump 0).re) := by
      have h1 := Complex.reCLM.hasSum hsum_X
      have heq : Complex.reCLM ((1 / 2 : ℂ) * rawPosBump 0) =
          (1 / 2 : ℝ) * (rawPosBump 0).re := by
        change ((1 / 2 : ℂ) * rawPosBump 0).re = _
        have hhalf_c : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
        rw [hhalf_c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rwa [heq] at h1
    have hcoord : ∀ i : X₀.Site, ∃ n : Fin 4 → ℤ, X₀.pos i = (1 / 2 : ℝ) • latticeShift bK n := fun i => by
      obtain ⟨v, ⟨n, rfl⟩, hv⟩ := hsuppK i; exact ⟨n, hv⟩
    choose idx hidx using hcoord
    have hidx_inj : Function.Injective idx := fun i₁ i₂ h =>
      hX₀_inj (by rw [hidx i₁, hidx i₂, h])
    have hle : (1 / 2 : ℝ) * (rawPosBump 0).re ≤ (16 / (dK : ℝ)) * (rawPosBump 0).re := by
      refine le_of_tendsto hre_X (Eventually.of_forall fun s => ?_)
      have himg : ∑ i ∈ s, ((𝓕 rawPosBump) (X₀.pos i)).re =
          ∑ n ∈ s.image idx, ((𝓕 rawPosBump) ((1 / 2 : ℝ) • latticeShift bK n)).re := by
        rw [Finset.sum_image (fun i₁ _ i₂ _ h => hidx_inj h)]
        refine Finset.sum_congr rfl fun i _ => by rw [hidx i]
      rw [himg]
      exact sum_le_hasSum (s.image idx) (fun n _ => rawPosBump_fourier_nonneg _) hre_lat
    have hval_pos : 0 < (rawPosBump 0).re := rawPosBump_zero_pos.2
    have hdiv_le : (1 / 2 : ℝ) ≤ 16 / (dK : ℝ) := le_of_mul_le_mul_right hle hval_pos
    have hdK_real_pos : (0 : ℝ) < (dK : ℝ) := by positivity
    rw [le_div_iff₀ hdK_real_pos] at hdiv_le
    have : (dK : ℝ) ≤ 32 := by linarith
    exact_mod_cast this
  -- Step 4: Maximal even integral lattice extension M ⊇ K
  obtain ⟨bM, hM, d, hd1, hd32, hdetM, hK_sub_M⟩ :=
    maximal_even_extension dK hdK_pos hdK_le32 bK hbK_even hdetK
  have hvolM : |(basisMatrix bM).det| = (d : ℝ) := by
    have hsq : |(basisMatrix bM).det| ^ 2 = (d : ℝ) ^ 2 := by
      rw [abs_basisMatrix_det_sq, hdetM]
    nlinarith [abs_nonneg (basisMatrix bM).det, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hsuppM_X₀ : ∀ i : X₀.Site, ∃ v ∈ latticeSpan bM, X₀.pos i = (1 / 2 : ℝ) • v := fun i => by
    obtain ⟨v, hvK, hv⟩ := hsuppK i
    exact ⟨v, hK_sub_M hvK, hv⟩
  have hsuppM : ∀ i : X.Site, ∃ v ∈ latticeSpan bM, X.pos i - t₀ = (1 / 2 : ℝ) • v := fun i => by
    obtain ⟨v, hv, hpos⟩ := hsuppM_X₀ i
    refine ⟨v, hv, ?_⟩
    simpa [X₀, Config.translate, sub_eq_add_neg] using hpos
  -- Step 3 applied to M
  obtain ⟨hdualM, hIsoM, hAGapM⟩ := array_props_of_lattice X₀ hX₀_inj hX₀_Gap bM hM.1.1 hsuppM_X₀
  rw [hvolM] at hIsoM
  have haM_bdd : ∃ B : ℕ, ∀ v, |occArray X₀ bM v| ≤ (B : ℤ) :=
    ⟨1, fun v => by unfold occArray; split_ifs <;> norm_num⟩
  -- Step 5: Unoccupied sites Z when d < 32
  refine ⟨t₀, bM, hM, d, hd1, hd32, hdetM, hsuppM, hdualM, ⟨occArray X₀ bM, haM_bdd, hIsoM, hAGapM⟩, ?_⟩
  intro _hd_lt32
  let aM := occArray X₀ bM
  let bstarM := dualBasis bM hM.1.1
  let R0 : ℕ := Nat.ceil (∑ j : Fin 4, 2 * ‖bstarM j‖) + 2
  have hR0 : ∀ j : Fin 4, 2 * ‖bstarM j‖ ≤ (R0 : ℝ) := fun j => by
    have h1 : 2 * ‖bstarM j‖ ≤ ∑ k : Fin 4, 2 * ‖bstarM k‖ :=
      Finset.single_le_sum (f := fun k : Fin 4 => 2 * ‖bstarM k‖)
        (fun k _ => by positivity) (Finset.mem_univ j)
    have h2 := Nat.le_ceil (∑ k : Fin 4, 2 * ‖bstarM k‖)
    dsimp only [R0]; push_cast; linarith
  have hbox : ∀ (t : E4) (r : ℝ),
      let R : ℕ := Nat.ceil (max 0 r * (R0 : ℝ)) + 2
      let α : Fin 4 → ℝ := fun j => -2 * ⟪bstarM j, t⟫_ℝ
      let B : Finset (Fin 4 → ℤ) :=
        Fintype.piFinset fun j : Fin 4 => Finset.Icc (⌊α j⌋ - (R : ℤ)) (⌊α j⌋ + (R : ℤ))
      ∀ n : Fin 4 → ℤ, ‖(1 / 2 : ℝ) • latticeShift bM n + t‖ < r → n ∈ B := by
    intro t r R α B n hn
    simp only [B, Fintype.mem_piFinset, Finset.mem_Icc]
    intro j
    have hin : ⟪bstarM j, (1 / 2 : ℝ) • latticeShift bM n + t⟫_ℝ =
        (1 / 2 : ℝ) * ((n j : ℝ) - α j) := by
      rw [inner_add_right, real_inner_smul_right]; unfold latticeShift; rw [inner_sum]
      simp only [real_inner_smul_right, bstarM, dualBasis_inner, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, α]
      ring
    have hcs := abs_real_inner_le_norm (bstarM j) ((1 / 2 : ℝ) • latticeShift bM n + t)
    rw [hin, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hcs
    have hr_le : ‖(1 / 2 : ℝ) • latticeShift bM n + t‖ ≤ max 0 r := hn.le.trans (le_max_right 0 r)
    have habs : |(n j : ℝ) - α j| ≤ max 0 r * (R0 : ℝ) := by
      have h1 : |(n j : ℝ) - α j| ≤ 2 * ‖bstarM j‖ * ‖(1 / 2 : ℝ) • latticeShift bM n + t‖ := by linarith
      have h2 : 2 * ‖bstarM j‖ * ‖(1 / 2 : ℝ) • latticeShift bM n + t‖ ≤ (R0 : ℝ) * max 0 r :=
        mul_le_mul (hR0 j) hr_le (norm_nonneg _) (by positivity)
      linarith
    have hceil := Nat.le_ceil (max 0 r * (R0 : ℝ))
    have hfl1 := Int.floor_le (α j)
    have hfl2 := Int.lt_floor_add_one (α j)
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs
    constructor
    · have : ((⌊α j⌋ - (R : ℤ) : ℤ) : ℝ) ≤ (n j : ℝ) := by
        dsimp only [R]; push_cast; linarith
      exact_mod_cast this
    · have : (n j : ℝ) ≤ ((⌊α j⌋ + (R : ℤ) : ℤ) : ℝ) := by
        dsimp only [R]; push_cast; linarith
      exact_mod_cast this
  let Z : Config :=
    { Site := {n : Fin 4 → ℤ // aM n = 0}
      pos := fun n => (1 / 2 : ℝ) • latticeShift bM n.1
      finite := fun r => by
        let R : ℕ := Nat.ceil (max 0 r * (R0 : ℝ)) + 2
        let α : Fin 4 → ℝ := fun j => -2 * ⟪bstarM j, (0 : E4)⟫_ℝ
        let B : Finset (Fin 4 → ℤ) :=
          Fintype.piFinset fun j : Fin 4 => Finset.Icc (⌊α j⌋ - (R : ℤ)) (⌊α j⌋ + (R : ℤ))
        refine (B.finite_toSet.preimage Subtype.val_injective.injOn).subset fun n hn => ?_
        exact hbox 0 r n.1 (by simpa using hn) }
  have hZ_TB : Z.TranslationBounded := by
    let R1 : ℕ := Nat.ceil (max 0 (1 : ℝ) * (R0 : ℝ)) + 2
    refine ⟨(2 * R1 + 1) ^ 4, fun t => ?_⟩
    let α : Fin 4 → ℝ := fun j => -2 * ⟪bstarM j, t⟫_ℝ
    let B : Finset (Fin 4 → ℤ) :=
      Fintype.piFinset fun j : Fin 4 => Finset.Icc (⌊α j⌋ - (R1 : ℤ)) (⌊α j⌋ + (R1 : ℤ))
    have hB_card : B.card = (2 * R1 + 1) ^ 4 := by
      have hcard_j : ∀ j : Fin 4,
          (Finset.Icc (⌊α j⌋ - (R1 : ℤ)) (⌊α j⌋ + (R1 : ℤ))).card = 2 * R1 + 1 := fun j => by
        rw [Int.card_Icc]; omega
      simp [B, Fintype.card_piFinset, hcard_j]
    rw [← hB_card]
    refine Finset.card_le_card_of_injOn Subtype.val (fun n hn => ?_)
      (fun _ _ _ _ h => Subtype.ext h)
    rw [Finset.mem_coe, mem_window] at hn
    exact Finset.mem_coe.mpr (hbox t 1 n.1 hn)
  have hZ_Gap : ScaledUnitGap Z (16 / (d : ℝ) - 1 / 2) := by
    intro f hf_supp hf_ball
    have hsum_all := poisson_half_lattice bM hM.1.1 hdualM f hf_supp hf_ball
    rw [hvolM] at hsum_all
    have hsum_X := hX₀_Gap f hf_supp hf_ball
    have hcoord : ∀ i : X₀.Site, ∃ n : Fin 4 → ℤ, X₀.pos i = (1 / 2 : ℝ) • latticeShift bM n := fun i => by
      obtain ⟨v, ⟨n, rfl⟩, hv⟩ := hsuppM_X₀ i; exact ⟨n, hv⟩
    choose idx hidx using hcoord
    have hidx_inj : Function.Injective idx := fun i₁ i₂ h =>
      hX₀_inj (by rw [hidx i₁, hidx i₂, h])
    let P : Set (Fin 4 → ℤ) := {n | aM n = 0}
    have hP_compl : Pᶜ = Set.range idx := by
      ext n
      change (aM n ≠ 0) ↔ n ∈ Set.range idx
      constructor
      · intro h
        have hex : ∃ i : X₀.Site, X₀.pos i = (1 / 2 : ℝ) • latticeShift bM n := by
          by_contra hnex
          have h0 : aM n = 0 := ite_eq_right_iff.mpr fun h' => (hnex h').elim
          exact h h0
        obtain ⟨i, hi⟩ := hex
        refine ⟨i, half_latticeShift_injective bM hM.1.1 ?_⟩
        change (1 / 2 : ℝ) • latticeShift bM (idx i) = (1 / 2 : ℝ) • latticeShift bM n
        rw [← hidx i, hi]
      · rintro ⟨i, rfl⟩
        have hex : ∃ j : X₀.Site, X₀.pos j = (1 / 2 : ℝ) • latticeShift bM (idx i) := ⟨i, hidx i⟩
        have h1 : aM (idx i) = 1 := ite_eq_left_iff.mpr fun h' => (h' hex).elim
        rw [h1]; norm_num
    let F : (Fin 4 → ℤ) → ℂ := fun n => (𝓕 f) ((1 / 2 : ℝ) • latticeShift bM n)
    have hF_summ : Summable F := hsum_all.summable
    have hP_summ : Summable (fun n : P => F n.1) := hF_summ.subtype (· ∈ P)
    have hPc_val : (∑' n : ↥Pᶜ, F n.1) = (1 / 2 : ℂ) * f 0 := by
      have hto : ∀ i : X₀.Site, idx i ∈ Pᶜ := fun i => by rw [hP_compl]; exact Set.mem_range_self i
      have hfrom : ∀ n : ↥Pᶜ, ∃ a : X₀.Site, idx a = n.1 := fun n =>
        Set.mem_range.mp (hP_compl ▸ n.2)
      let e : X₀.Site ≃ ↥Pᶜ :=
        { toFun := fun i => ⟨idx i, hto i⟩
          invFun := fun n => (hfrom n).choose
          left_inv := fun i => hidx_inj (hfrom ⟨idx i, hto i⟩).choose_spec
          right_inv := fun n => Subtype.ext (hfrom n).choose_spec }
      have he_val : ∀ i : X₀.Site, (e i).1 = idx i := fun _ => rfl
      rw [← e.tsum_eq]
      have heq : ∀ i : X₀.Site, F (e i).1 = (𝓕 f) (X₀.pos i) := fun i => by
        rw [he_val i]
        dsimp only [F]
        rw [← hidx i]
      simp_rw [heq]
      exact hsum_X.tsum_eq
    have hsplit : (∑' n : P, F n.1) + (∑' n : ↥Pᶜ, F n.1) = ∑' n, F n := by
      rw [tsum_subtype P F, tsum_subtype Pᶜ F, ← (hF_summ.indicator P).tsum_add (hF_summ.indicator Pᶜ)]
      refine tsum_congr fun n => ?_
      by_cases hn : n ∈ P <;> simp [hn]
    have hZ_tsum : (∑' n : Z.Site, (𝓕 f) (Z.pos n)) =
        (((16 / (d : ℝ) - 1 / 2 : ℝ) : ℂ) * f 0) := by
      change (∑' n : P, F n.1) = _
      have h1 : (∑' n : P, F n.1) = (∑' n, F n) - (∑' n : ↥Pᶜ, F n.1) :=
        eq_sub_of_add_eq hsplit
      rw [h1, hsum_all.tsum_eq, hPc_val]
      push_cast; ring
    rw [← hZ_tsum]
    exact hP_summ.hasSum
  exact ⟨Z, hZ_TB, hZ_Gap⟩

/-! ## Part 6: Global Exact Half-Integrality Rigidity (`exact_half_int_rigidity`) -/

/-- **Global Exact Half-Integrality Rigidity (§§2–6):** Every translation-bounded
unit-gap counting measure with all squared distances in `(1/2)ℤ` is a rigid copy of `D₄`. -/
theorem exact_half_int_rigidity
    (hG : G_LatticeMinBounds)
    (hH : H_OneBallRigidity)
    (hAA : AA_UnitGapSimple)
    (hAQ : AQ_FiniteAlphabetSpectrum)
    (hAK : AK_RootLatticeStructure) :
    ExactHalfIntStmt := by
  intro X hTB hGap hHalf
  obtain ⟨t₀, b, hM, d, hd1, hd32, hdet, hsupp, hdual, ⟨a, hB, hIso, hAGap⟩, hunocc⟩ :=
    sec2_integral_extension hAA hAQ X hTB hGap hHalf
  obtain ⟨hd_mem, hprime_elem⟩ := sec2_finite_quad_classification b hM d hd1 hd32 hdet
  obtain ⟨hno17, hD4_2, hmin11_13⟩ := sec2_hermite_primes hG b hM hdual
  -- Case split on the 12 possible covolumes d ∈ {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 30, 31}
  have hcases : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13 ∨ d = 17 ∨ 19 ≤ d := by
    fin_cases hd_mem <;> simp
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hd19
  · -- d = 2: M = O '' D4, so O.symm(X) lies on a translate of D/2 -> §6 Gap Classification!
    have hdet4 : (gramMatrix b).det = 4 := by rw [hdet]; norm_num
    obtain ⟨O, hOD4⟩ := hD4_2 hdet4
    let X' : Config := Config.mapIso X O.symm.toIsometryEquiv
    have hX'_TB : X'.TranslationBounded := translationBounded_mapIso hTB O.symm.toIsometryEquiv
    have hX'_Gap : X'.UnitGap := unitGap_mapLinearIso hGap O.symm
    have hX'_Half : X'.OnHalfD4Translate := by
      refine ⟨O.symm t₀, fun i => ?_⟩
      obtain ⟨v, hv, hpos⟩ := hsupp i
      rw [hOD4] at hv
      obtain ⟨u, huD4, rfl⟩ := hv
      refine ⟨u, huD4, ?_⟩
      change O.symm (X.pos i) - O.symm t₀ = (1 / 2 : ℝ) • u
      rw [← map_sub, hpos, map_smul, LinearIsometryEquiv.symm_apply_apply]
    have hX'_rigid : X'.Rigid :=
      halfD4_gap_classification two_shell_lemma hAA hH X' hX'_TB hX'_Gap hX'_Half
    exact (rigid_iff_mapIso O.symm.toIsometryEquiv).mp hX'_rigid
  · -- d = 3: excluded by §4
    have hdet9 : (gramMatrix b).det = 9 := by rw [hdet]; norm_num
    have hIso' : HasIsolatedOriginMass a (3 / 32) := by simpa using hIso
    exact (sec4_covol3_excluded hG hAK hAQ prime_denominator_lemma b hM.1 hdet9 a hB hIso' hAGap).elim
  · -- d = 5: excluded by §5
    have hdet25 : (gramMatrix b).det = 25 := by rw [hdet]; norm_num
    have hIso' : HasIsolatedOriginMass a (5 / 32) := by simpa using hIso
    have helem5 := hprime_elem (by norm_num) (by decide)
    exact (sec5_covol5_excluded hG hAK hAQ prime_denominator_lemma b hM.1 hdet25 helem5 a hB hIso' hAGap).elim
  · -- d = 7: excluded by §5
    have hdet49 : (gramMatrix b).det = 49 := by rw [hdet]; norm_num
    have hIso' : HasIsolatedOriginMass a (7 / 32) := by simpa using hIso
    have helem7 := hprime_elem (by norm_num) (by decide)
    exact (sec5_covol7_excluded hG hAQ prime_denominator_lemma b hM.1 hdet49 helem7 a hB hIso' hAGap).elim
  · -- d = 11: excluded by §3 covering radius
    have hdet121 : (gramMatrix b).det = 121 := by rw [hdet]; norm_num
    have hIso' : HasIsolatedOriginMass a (11 / 32) := by simpa using hIso
    have helem11 := hprime_elem (by norm_num) (by decide)
    have hmin11 := hmin11_13 11 (Or.inl rfl) hdet helem11
    exact (sec3_covol11_excluded hG b hM.1 hdet121 helem11 hmin11 a hB hIso' hAGap).elim
  · -- d = 13: excluded by §3 Proposition (Gram det 52 impossible)
    have helem13 := hprime_elem (by norm_num) (by decide)
    have hmin13 := hmin11_13 13 (Or.inr rfl) hdet helem13
    -- Pass to H = √13 M* with basis bH i = √13 • b*_i
    exfalso
    let bstar := dualBasis b hM.1.1
    let bH : Fin 4 → E4 := fun i => Real.sqrt 13 • bstar i
    have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    have hs13_pos : (0 : ℝ) < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
    have hbH_li : LinearIndependent ℝ bH := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc' : ∑ j : Fin 4, (c j * Real.sqrt 13) • bstar j = 0 := by
        simpa only [bH, smul_smul] using hc
      have h0 := Fintype.linearIndependent_iff.mp (dualBasis_linearIndependent b hM.1.1)
        (fun j => c j * Real.sqrt 13) hc' i
      exact (mul_eq_zero.mp h0).resolve_right hs13_pos.ne'
    have hbstar_mem : ∀ i : Fin 4, bstar i ∈ dualLattice b := fun i => by
      rw [← dualBasis_span_eq_dualLattice b hM.1.1]
      exact ⟨Pi.single i 1, (latticeShift_single bstar i).symm⟩
    have hbH_inner : ∀ i j : Fin 4, ∃ m : ℤ, ⟪bH i, bH j⟫_ℝ = (m : ℝ) := fun i j => by
      obtain ⟨c, hc⟩ := helem13 (bstar i) (hbstar_mem i)
      have hc' : (13 : ℝ) • bstar i = latticeShift b c := by
        simpa only [Nat.cast_ofNat] using hc
      refine ⟨c j, ?_⟩
      have h1 : ⟪bH i, bH j⟫_ℝ = ⟪(13 : ℝ) • bstar i, bstar j⟫_ℝ := by
        dsimp only [bH]
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left]
        have : Real.sqrt 13 * (Real.sqrt 13 * ⟪bstar i, bstar j⟫_ℝ) =
            Real.sqrt 13 ^ 2 * ⟪bstar i, bstar j⟫_ℝ := by ring
        rw [this, hsq13]
      rw [h1, hc']; unfold latticeShift; rw [sum_inner]
      rw [Finset.sum_eq_single j]
      · rw [real_inner_smul_left, real_inner_comm, dualBasis_inner]; simp
      · intro k _ hkj; rw [real_inner_smul_left, real_inner_comm, dualBasis_inner]; simp [Ne.symm hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hbH_even : EvenIntegralBasis bH := by
      refine ⟨hbH_li, fun i => ?_, hbH_inner⟩
      obtain ⟨m, hm⟩ := hbH_inner i i
      rw [real_inner_self_eq_norm_sq] at hm
      obtain ⟨k, hk⟩ := even_norm_sq_of_evenBasis hM.1 (helem13 (bstar i) (hbstar_mem i))
      have hk' : ‖(13 : ℝ) • bstar i‖ ^ 2 = 2 * (k : ℝ) := by
        simpa only [Nat.cast_ofNat] using hk
      have h13 : (13 : ℝ) * ‖bH i‖ ^ 2 = ‖(13 : ℝ) • bstar i‖ ^ 2 := by
        dsimp only [bH]
        rw [norm_smul, norm_smul, mul_pow, mul_pow,
          Real.norm_of_nonneg hs13_pos.le, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 13),
          hsq13]
        ring
      have hZ : (13 * m : ℤ) = 2 * k := by
        have hR : ((13 * m : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hR
      refine ⟨k - 6 * m, ?_⟩
      have hm_eq : m = 2 * (k - 6 * m) := by omega
      rw [hm]; exact_mod_cast hm_eq
    have hbH_det : (gramMatrix bH).det = 169 := by
      have hG : gramMatrix bH = (13 : ℝ) • (gramMatrix b)⁻¹ := by
        ext i j
        change ⟪bH i, bH j⟫_ℝ = 13 * (gramMatrix b)⁻¹ i j
        dsimp only [bH]
        rw [real_inner_smul_left, real_inner_smul_right]
        have hinv := congr_fun (congr_fun (gramMatrix_dualBasis b hM.1.1) i) j
        change ⟪bstar i, bstar j⟫_ℝ = (gramMatrix b)⁻¹ i j at hinv
        rw [hinv]
        have : Real.sqrt 13 * (Real.sqrt 13 * (gramMatrix b)⁻¹ i j) =
            Real.sqrt 13 ^ 2 * (gramMatrix b)⁻¹ i j := by ring
        rw [this, hsq13]
      rw [hG, Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, hdet]
      norm_num
    have hbH_min : ∀ n : Fin 4 → ℤ, n ≠ 0 → (4 : ℝ) ≤ ‖latticeShift bH n‖ ^ 2 := by
      intro n hn
      have hshift : latticeShift bH n = Real.sqrt 13 • latticeShift bstar n := by
        unfold latticeShift; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => by dsimp [bH]; rw [smul_comm]
      rw [hshift]
      have hw_mem : latticeShift bstar n ∈ dualLattice b := by
        rw [← dualBasis_span_eq_dualLattice b hM.1.1]; exact ⟨n, rfl⟩
      have hw_ne : latticeShift bstar n ≠ 0 := by
        intro h0; apply hn; ext j
        exact_mod_cast Fintype.linearIndependent_iff.mp (dualBasis_linearIndependent b hM.1.1)
          (fun k => (n k : ℝ)) h0 j
      exact hmin13 _ hw_mem hw_ne
    have hbH_elem : ∀ w ∈ dualLattice bH, (13 : ℝ) • w ∈ latticeSpan bH := by
      intro w hw
      let u : E4 := Real.sqrt 13 • w
      have hu_dual_star : ∀ j : Fin 4, ∃ m : ℤ, ⟪u, bstar j⟫_ℝ = (m : ℝ) := fun j => by
        obtain ⟨m, hm⟩ := hw j
        refine ⟨m, ?_⟩
        dsimp only [u, bH] at hm ⊢
        rw [real_inner_smul_left]; rw [real_inner_smul_right] at hm; exact hm
      choose c hc using hu_dual_star
      have hu_eq : u = latticeShift b c := by
        let diff : E4 := u - latticeShift b c
        have hdiff0 : ∀ j : Fin 4, ⟪diff, bstar j⟫_ℝ = 0 := fun j => by
          dsimp only [diff]; rw [inner_sub_left, hc j]; unfold latticeShift; rw [sum_inner]
          have hsum : ∑ i : Fin 4, ⟪(c i : ℝ) • b i, bstar j⟫_ℝ = (c j : ℝ) := by
            rw [Finset.sum_eq_single j]
            · rw [real_inner_smul_left, real_inner_comm, dualBasis_inner]; simp
            · intro k _ hkj; rw [real_inner_smul_left, real_inner_comm, dualBasis_inner]; simp [Ne.symm hkj]
            · intro hj; exact (hj (Finset.mem_univ j)).elim
          rw [hsum, sub_self]
        have hspan : Submodule.span ℝ (Set.range bstar) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [finrank_span_eq_card (dualBasis_linearIndependent b hM.1.1), Fintype.card_fin,
            finrank_euclideanSpace_fin]
        have hmem : diff ∈ Submodule.span ℝ (Set.range bstar) := hspan ▸ Submodule.mem_top
        have h0 : ⟪diff, diff⟫_ℝ = 0 := by
          refine Submodule.span_induction (p := fun x _ => ⟪diff, x⟫_ℝ = 0) ?_ ?_ ?_ ?_ hmem
          · rintro _ ⟨j, rfl⟩; exact hdiff0 j
          · exact inner_zero_right diff
          · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
          · intro r x _ hx; rw [real_inner_smul_right, hx, mul_zero]
        exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
      have hu_dual : u ∈ dualLattice b := fun j => by
        rw [hu_eq]
        exact int_inner_of_evenBasis hM.1 ⟨c, rfl⟩ ⟨Pi.single j 1, (latticeShift_single b j).symm⟩
      rw [← dualBasis_span_eq_dualLattice b hM.1.1] at hu_dual
      obtain ⟨m, hm⟩ := hu_dual
      refine ⟨m, ?_⟩
      have h13w : (13 : ℝ) • w = Real.sqrt 13 • u := by
        dsimp only [u]; rw [smul_smul, ← sq, hsq13]
      rw [h13w, hm]
      unfold latticeShift; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => by dsimp [bH]; rw [smul_comm]
    exact (sec3_proposition hG).1 bH hbH_even hbH_det hbH_min hbH_elem
  · -- d = 17: excluded by §2.3 Hermite bound
    have hdet289 : (gramMatrix b).det = 289 := by rw [hdet]; norm_num
    have helem17 := hprime_elem (by norm_num) (by decide)
    exact (hno17 hdet289 helem17).elim
  · -- d ≥ 19 (and d ≤ 31 since d ∈ {19, 23, 29, 30, 31}): excluded by unoccupied-sites density bound!
    have hd_lt32 : d < 32 := by
      have : d ≠ 32 := by intro h32; subst h32; simp at hd_mem
      omega
    obtain ⟨Z, hZ_TB, hZ_Gap⟩ := hunocc hd_lt32
    have hσ_pos : 0 < 16 / (d : ℝ) - 1 / 2 := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hd_lt : (d : ℝ) < 32 := by exact_mod_cast hd_lt32
      rw [sub_pos, lt_div_iff₀ hd_pos]; linarith
    have hlb := sec2_unoccupied_density_bound Z (16 / (d : ℝ) - 1 / 2) hσ_pos hZ_TB hZ_Gap
    have hub := pi_sq_div_27_gt d hd19
    linarith

end HalfIntegralGap.Sec2Extension
