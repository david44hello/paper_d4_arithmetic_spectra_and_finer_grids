-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HalfIntegralGap.Statements
public import HalfIntegralGap.VagueInfra
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Section 6 (Part 2): Gap Classification on the Half Checkerboard `D / 2`

Proves `halfD4_gap_classification` (§6, "Gap classification"):
From `TwoShellLemmaStmt`, `AA_UnitGapSimple`, and `H_OneBallRigidity`,
any translation-bounded counting measure on a translate of `D / 2` with the unit Fourier
gap is a rigid copy of `D₄` (proved directly via band-limited Schwartz spectral weights,
Parseval on the shifted torus, the Two-Shell compactness squeeze, and `VagueInfra`).
-/

@[expose] public section
noncomputable section

namespace HalfIntegralGap.Sec6GapClass

open Real MeasureTheory Filter HalfIntegralGap.VagueInfra
open scoped InnerProductSpace Topology ENNReal Classical

private lemma intVec_mem_D4_of_shell2 {z : Fin 4 → ℤ} (hz : z ∈ d4Shell2Int) :
    intVec z ∈ D4 := by
  have hpar : (∑ i : Fin 4, z i) % 2 = 0 := by revert z hz; decide
  exact ⟨z, fun _ => rfl, Int.even_iff.mpr hpar⟩

private lemma intVec_mem_D4_of_shell4 {z : Fin 4 → ℤ} (hz : z ∈ d4Shell4Int) :
    intVec z ∈ D4 := by
  have hpar : (∑ i : Fin 4, z i) % 2 = 0 := by revert z hz; decide
  exact ⟨z, fun _ => rfl, Int.even_iff.mpr hpar⟩

private lemma FTwoShell_eq_cos_sum (hTwo : TwoShellLemmaStmt) (x : E4) :
    FTwoShell x =
      1 + (1 / 2 : ℝ) * ∑ z ∈ d4Shell2Int, Real.cos (2 * Real.pi * ⟪intVec z, x⟫_ℝ) +
          (1 / 8 : ℝ) * ∑ z ∈ d4Shell4Int, Real.cos (2 * Real.pi * ⟪intVec z, x⟫_ℝ) := by
  have hre := congr_arg Complex.re (hTwo.1 x)
  simp only [Complex.ofReal_re] at hre
  rw [← hre]
  unfold FTwoShellExp
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.div_ofNat_re,
    Complex.one_re, Complex.div_ofNat_im, Complex.one_im, zero_div, zero_mul, sub_zero,
    Complex.re_sum]
  congr 1
  · congr 1
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    have : (2 * Real.pi * Complex.I * (⟪intVec z, x⟫_ℝ : ℂ)) =
        (((2 * Real.pi * ⟪intVec z, x⟫_ℝ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  · congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    have : (2 * Real.pi * Complex.I * (⟪intVec z, x⟫_ℝ : ℂ)) =
        (((2 * Real.pi * ⟪intVec z, x⟫_ℝ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]

private lemma FTwoShell_periodic_P4 (hTwo : TwoShellLemmaStmt) (x w : E4) (hw : w ∈ P4) :
    FTwoShell (x + w) = FTwoShell x := by
  rw [FTwoShell_eq_cos_sum hTwo, FTwoShell_eq_cos_sum hTwo]
  have hinner_int : ∀ z : Fin 4 → ℤ, (∑ i : Fin 4, z i) % 2 = 0 →
      ∃ m : ℤ, ⟪intVec z, w⟫_ℝ = (m : ℝ) := by
    intro z hpar
    have hev : Even (∑ i : Fin 4, z i) := Int.even_iff.mpr hpar
    rcases hw with ⟨zw, hzw⟩ | ⟨zw, hzw⟩
    · refine ⟨∑ i : Fin 4, z i * zw i, ?_⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, intVec, hzw]
      push_cast; refine Finset.sum_congr rfl fun i _ => by ring
    · obtain ⟨k, hk⟩ := hev
      refine ⟨(∑ i : Fin 4, z i * zw i) + k, ?_⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, intVec, hzw]
      have hsum : (∑ i : Fin 4, (z i : ℝ)) = 2 * (k : ℝ) := by
        have : (∑ i : Fin 4, z i) = 2 * k := by omega
        exact_mod_cast this
      have hmul : ∑ i : Fin 4, ((zw i : ℝ) + 1 / 2) * (z i : ℝ) =
          (∑ i : Fin 4, (z i : ℝ) * (zw i : ℝ)) + (1 / 2) * (∑ i : Fin 4, (z i : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hmul, hsum]; push_cast; ring
  have hcos_eq : ∀ z : Fin 4 → ℤ, (∑ i : Fin 4, z i) % 2 = 0 →
      Real.cos (2 * Real.pi * ⟪intVec z, x + w⟫_ℝ) = Real.cos (2 * Real.pi * ⟪intVec z, x⟫_ℝ) := by
    intro z hpar
    obtain ⟨m, hm⟩ := hinner_int z hpar
    rw [inner_add_right, hm, mul_add]
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      Real.cos_add_int_mul_two_pi (2 * Real.pi * ⟪intVec z, x⟫_ℝ) m
  congr 1
  · congr 1
    congr 1
    refine Finset.sum_congr rfl fun z hz => hcos_eq z (by revert z hz; decide)
  · congr 1
    refine Finset.sum_congr rfl fun z hz => hcos_eq z (by revert z hz; decide)

private lemma FTwoShell_eq_16_on_P4 (hTwo : TwoShellLemmaStmt) (w : E4) (hw : w ∈ P4) :
    FTwoShell w = 16 := by
  have h := FTwoShell_periodic_P4 hTwo 0 w hw
  rw [zero_add, hTwo.2.1] at h
  exact h

private lemma FTwoShell_continuous : Continuous FTwoShell := by
  unfold FTwoShell
  have hci : ∀ i : Fin 4, Continuous (fun x : E4 => Real.cos (2 * Real.pi * x i)) := fun i =>
    Real.continuous_cos.comp (continuous_const.mul (PiLp.continuous_apply 2 (fun _ => ℝ) i))
  have h0 := hci 0; have h1 := hci 1; have h2 := hci 2; have h3 := hci 3
  have heq : (fun x : E4 =>
      1 / 2 * (∑ i : Fin 4, Real.cos (2 * Real.pi * x i) ^ 2) +
      2 * (∑ i : Fin 4, ∑ j : Fin 4,
        if i < j then Real.cos (2 * Real.pi * x i) * Real.cos (2 * Real.pi * x j) else 0) +
      2 * (∏ i : Fin 4, Real.cos (2 * Real.pi * x i))) =
      (fun x : E4 =>
        1 / 2 * (Real.cos (2 * Real.pi * x 0) ^ 2 + Real.cos (2 * Real.pi * x 1) ^ 2 +
          Real.cos (2 * Real.pi * x 2) ^ 2 + Real.cos (2 * Real.pi * x 3) ^ 2) +
        2 * (Real.cos (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1) +
          Real.cos (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 2) +
          Real.cos (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 3) +
          Real.cos (2 * Real.pi * x 1) * Real.cos (2 * Real.pi * x 2) +
          Real.cos (2 * Real.pi * x 1) * Real.cos (2 * Real.pi * x 3) +
          Real.cos (2 * Real.pi * x 2) * Real.cos (2 * Real.pi * x 3)) +
        2 * (Real.cos (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1) *
          Real.cos (2 * Real.pi * x 2) * Real.cos (2 * Real.pi * x 3))) := by
    ext x; simp only [Fin.sum_univ_four, Fin.prod_univ_four]; norm_num; ring
  rw [heq]; fun_prop

private lemma FTwoShell_abs_le (x : E4) : |FTwoShell x| ≤ 16 := by
  unfold FTwoShell
  have hc : ∀ i : Fin 4, |Real.cos (2 * Real.pi * x i)| ≤ 1 := fun i => Real.abs_cos_le_one _
  have h1 : |∑ i : Fin 4, Real.cos (2 * Real.pi * x i) ^ 2| ≤ 4 := by
    calc |∑ i : Fin 4, Real.cos (2 * Real.pi * x i) ^ 2|
        ≤ ∑ i : Fin 4, |Real.cos (2 * Real.pi * x i) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [abs_pow]; nlinarith [hc i, abs_nonneg (Real.cos (2 * Real.pi * x i))]
      _ = 4 := by norm_num
  have h2 : |∑ i : Fin 4, ∑ j : Fin 4,
      if i < j then Real.cos (2 * Real.pi * x i) * Real.cos (2 * Real.pi * x j) else 0| ≤ 6 := by
    calc |∑ i : Fin 4, ∑ j : Fin 4,
          if i < j then Real.cos (2 * Real.pi * x i) * Real.cos (2 * Real.pi * x j) else 0|
        ≤ ∑ i : Fin 4, ∑ j : Fin 4,
          |if i < j then Real.cos (2 * Real.pi * x i) * Real.cos (2 * Real.pi * x j) else 0| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, (if i < j then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            split_ifs
            · rw [abs_mul]; nlinarith [hc i, hc j, abs_nonneg (Real.cos (2 * Real.pi * x i)),
                abs_nonneg (Real.cos (2 * Real.pi * x j))]
            · simp
      _ = 6 := by simp only [Fin.sum_univ_four]; norm_num
  have h3 : |∏ i : Fin 4, Real.cos (2 * Real.pi * x i)| ≤ 1 := by
    rw [Finset.abs_prod, Fin.prod_univ_four]
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3' := hc 3
    have n0 := abs_nonneg (Real.cos (2 * Real.pi * x 0))
    have n1 := abs_nonneg (Real.cos (2 * Real.pi * x 1))
    have n2 := abs_nonneg (Real.cos (2 * Real.pi * x 2))
    have n3 := abs_nonneg (Real.cos (2 * Real.pi * x 3))
    have p01 : |Real.cos (2 * Real.pi * x 0)| * |Real.cos (2 * Real.pi * x 1)| ≤ 1 := by nlinarith
    have p23 : |Real.cos (2 * Real.pi * x 2)| * |Real.cos (2 * Real.pi * x 3)| ≤ 1 := by nlinarith
    nlinarith [mul_nonneg n0 n1, mul_nonneg n2 n3]
  calc |1 / 2 * ∑ i : Fin 4, Real.cos (2 * Real.pi * x i) ^ 2 +
        2 * ∑ i : Fin 4, ∑ j : Fin 4,
          (if i < j then Real.cos (2 * Real.pi * x i) * Real.cos (2 * Real.pi * x j) else 0) +
        2 * ∏ i : Fin 4, Real.cos (2 * Real.pi * x i)|
      ≤ |1 / 2 * ∑ i : Fin 4, Real.cos (2 * Real.pi * x i) ^ 2| +
        |2 * ∑ i : Fin 4, ∑ j : Fin 4,
          (if i < j then Real.cos (2 * Real.pi * x i) * Real.cos (2 * Real.pi * x j) else 0)| +
        |2 * ∏ i : Fin 4, Real.cos (2 * Real.pi * x i)| := by
          have := abs_add_le
            (1 / 2 * ∑ i : Fin 4, Real.cos (2 * Real.pi * x i) ^ 2 +
              2 * ∑ i : Fin 4, ∑ j : Fin 4,
                (if i < j then Real.cos (2 * Real.pi * x i) * Real.cos (2 * Real.pi * x j) else 0))
            (2 * ∏ i : Fin 4, Real.cos (2 * Real.pi * x i))
          have := abs_add_le
            (1 / 2 * ∑ i : Fin 4, Real.cos (2 * Real.pi * x i) ^ 2)
            (2 * ∑ i : Fin 4, ∑ j : Fin 4,
              (if i < j then Real.cos (2 * Real.pi * x i) * Real.cos (2 * Real.pi * x j) else 0))
          linarith
    _ = 1 / 2 * |∑ i : Fin 4, Real.cos (2 * Real.pi * x i) ^ 2| +
        2 * |∑ i : Fin 4, ∑ j : Fin 4,
          (if i < j then Real.cos (2 * Real.pi * x i) * Real.cos (2 * Real.pi * x j) else 0)| +
        2 * |∏ i : Fin 4, Real.cos (2 * Real.pi * x i)| := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 1 / 2 * 4 + 2 * 6 + 2 * 1 := by linarith
    _ = 16 := by norm_num

private lemma P4_measurable : MeasurableSet P4 := by
  have hcount : P4.Countable := by
    have h1 : {x : E4 | ∃ z : Fin 4 → ℤ, ∀ i, x i = (z i : ℝ)} =
        Set.range (fun z : Fin 4 → ℤ => intVec z) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨z, hz⟩; exact ⟨z, by ext i; exact (hz i).symm⟩
      · rintro ⟨z, rfl⟩; exact ⟨z, fun _ => rfl⟩
    have h2 : {x : E4 | ∃ z : Fin 4 → ℤ, ∀ i, x i = (z i : ℝ) + 1 / 2} =
        Set.range (fun z : Fin 4 → ℤ => WithLp.toLp 2 (fun i => (z i : ℝ) + 1 / 2)) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨z, hz⟩; exact ⟨z, by ext i; exact (hz i).symm⟩
      · rintro ⟨z, rfl⟩; exact ⟨z, fun _ => rfl⟩
    have hunion : P4 = {x : E4 | ∃ z : Fin 4 → ℤ, ∀ i, x i = (z i : ℝ)} ∪
        {x : E4 | ∃ z : Fin 4 → ℤ, ∀ i, x i = (z i : ℝ) + 1 / 2} := rfl
    rw [hunion, h1, h2]
    exact (Set.countable_range _).union (Set.countable_range _)
  exact hcount.measurableSet

/-! ## Band-Limited Spectral Proof of Half-Checkerboard Gap Classification -/

section NoAR

open FourierTransform
open scoped SchwartzMap ContDiff

/-! ### Helper: `P4` / `D4` inner product integrality -/

private lemma inner_intVec_P4_int {z : Fin 4 → ℤ} (hev : Even (∑ i : Fin 4, z i))
    {w : E4} (hw : w ∈ P4) : ∃ m : ℤ, ⟪intVec z, w⟫_ℝ = (m : ℝ) := by
  rcases hw with ⟨zw, hzw⟩ | ⟨zw, hzw⟩
  · refine ⟨∑ i : Fin 4, z i * zw i, ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, intVec, hzw]
    push_cast; refine Finset.sum_congr rfl fun i _ => by ring
  · obtain ⟨k, hk⟩ := hev
    refine ⟨(∑ i : Fin 4, z i * zw i) + k, ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, intVec, hzw]
    have hsum : (∑ i : Fin 4, (z i : ℝ)) = 2 * (k : ℝ) := by
      have : (∑ i : Fin 4, z i) = 2 * k := by omega
      exact_mod_cast this
    have hmul : ∑ i : Fin 4, ((zw i : ℝ) + 1 / 2) * (z i : ℝ) =
        (∑ i : Fin 4, (z i : ℝ) * (zw i : ℝ)) + (1 / 2) * (∑ i : Fin 4, (z i : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul, hsum]; push_cast; ring

/-! ### Step 1: Band-limited nonnegative Schwartz weight `w_R` -/

private def bCut : ContDiffBump (0 : ℝ) :=
  { rIn := (1 / 32 : ℝ) ^ 2
    rOut := (1 / 16 : ℝ) ^ 2
    rIn_pos := by norm_num
    rIn_lt_rOut := by norm_num }

private def b₀ : 𝓢(E4, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ : E4 => ((bCut (‖ξ‖ ^ 2) : ℝ) : ℂ))
    (by
      rw [HasCompactSupport]
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) (1 / 16))
        (isClosed_tsupport _) ?_
      refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
      simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hξ
      have hlt : ‖ξ‖ ^ 2 < bCut.rOut := by
        by_contra hge; push Not at hge
        exact hξ (bCut.zero_of_le_dist (by simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg ‖ξ‖)] using hge))
      simp only [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖ξ‖ ^ 2 < (1 / 16 : ℝ) ^ 2 := hlt
      nlinarith [norm_nonneg ξ])
    (Complex.ofRealCLM.contDiff.comp (bCut.contDiff.comp (Function.hasTemperateGrowth_norm_sq E4).1))

private lemma b₀_apply (ξ : E4) : b₀ ξ = ((bCut (‖ξ‖ ^ 2) : ℝ) : ℂ) := rfl

private lemma b₀_neg (ξ : E4) : b₀ (-ξ) = b₀ ξ := by
  simp [b₀_apply]

private lemma b₀_zero_of_le {ξ : E4} (hξ : 1 / 16 ≤ ‖ξ‖) : b₀ ξ = 0 := by
  rw [b₀_apply, Complex.ofReal_eq_zero]
  apply bCut.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖ξ‖)]
  exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 16) hξ 2

private lemma b₀_at_zero : b₀ 0 = 1 := by
  rw [b₀_apply, norm_zero, zero_pow two_ne_zero]
  have h1 : bCut 0 = 1 :=
    bCut.one_of_mem_closedBall (Metric.mem_closedBall_self bCut.rIn_pos.le)
  simp [h1]

private lemma b₀_fourier_im (x : E4) : ((𝓕 b₀) x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul, b₀_apply, norm_neg, inner_neg_left,
    map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  simp only [mul_neg, neg_mul, Complex.ofReal_neg, neg_neg]

private def g₀ : 𝓢(E4, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) b₀ b₀

private lemma g₀_zero_of_le {ξ : E4} (hξ : 1 / 8 ≤ ‖ξ‖) : g₀ ξ = 0 := by
  unfold g₀
  rw [SchwartzMap.convolution_apply]
  have hzero : ∀ y : E4, b₀ y * b₀ (ξ - y) = 0 := fun y => by
    by_cases hy : 1 / 16 ≤ ‖y‖
    · rw [b₀_zero_of_le hy, zero_mul]
    · have hy' : ‖y‖ < 1 / 16 := lt_of_not_ge hy
      have htri : ‖ξ‖ ≤ ‖ξ - y‖ + ‖y‖ := by simpa only [sub_add_cancel] using norm_add_le (ξ - y) y
      rw [b₀_zero_of_le (ξ := ξ - y) (by linarith), mul_zero]
  change (∫ y : E4, b₀ y * b₀ (ξ - y)) = 0
  simp_rw [hzero]; exact integral_zero _ _

private lemma g₀_tsupport : tsupport g₀ ⊆ Metric.closedBall (0 : E4) (1 / 8) := by
  refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  exact hξ (g₀_zero_of_le hgt.le)

private lemma g₀_neg (ξ : E4) : g₀ (-ξ) = g₀ ξ := by
  unfold g₀
  rw [SchwartzMap.convolution_apply, SchwartzMap.convolution_apply]
  change (∫ y : E4, b₀ y * b₀ (-ξ - y)) = ∫ y : E4, b₀ y * b₀ (ξ - y)
  conv_lhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [b₀_neg, show -ξ - -y = -(ξ - y) by abel, b₀_neg]

private lemma g₀_im (ξ : E4) : (g₀ ξ).im = 0 := by
  unfold g₀
  rw [SchwartzMap.convolution_apply]
  change Complex.imCLM (∫ y : E4, b₀ y * b₀ (ξ - y)) = 0
  have hint : Integrable (fun y : E4 => b₀ y * b₀ (ξ - y)) volume := by
    refine (b₀.integrable (μ := volume)).norm.mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact (b₀.continuous.mul (b₀.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · rw [norm_mul]
      have hle : ‖b₀ (ξ - y)‖ ≤ 1 := by
        rw [b₀_apply, Complex.norm_real, Real.norm_of_nonneg bCut.nonneg]
        exact bCut.le_one
      nlinarith [norm_nonneg (b₀ y)]
  rw [← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint]
  have hz : ∀ y : E4, Complex.imCLM (b₀ y * b₀ (ξ - y)) = 0 := fun y => by
    change (b₀ y * b₀ (ξ - y)).im = 0
    simp [b₀_apply]
  simp_rw [hz]; exact integral_zero _ _

private lemma g₀_re_nonneg (ξ : E4) : 0 ≤ (g₀ ξ).re := by
  unfold g₀
  rw [SchwartzMap.convolution_apply]
  change 0 ≤ Complex.reCLM (∫ y : E4, b₀ y * b₀ (ξ - y))
  have hint : Integrable (fun y : E4 => b₀ y * b₀ (ξ - y)) volume := by
    refine (b₀.integrable (μ := volume)).norm.mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact (b₀.continuous.mul (b₀.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · rw [norm_mul]
      have hle : ‖b₀ (ξ - y)‖ ≤ 1 := by
        rw [b₀_apply, Complex.norm_real, Real.norm_of_nonneg bCut.nonneg]
        exact bCut.le_one
      nlinarith [norm_nonneg (b₀ y)]
  rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  refine integral_nonneg fun y => ?_
  change 0 ≤ (b₀ y * b₀ (ξ - y)).re
  simp only [b₀_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg bCut.nonneg bCut.nonneg

private lemma g₀_eq_ofReal_re (ξ : E4) : g₀ ξ = ((g₀ ξ).re : ℂ) :=
  Complex.ext rfl (by simp [g₀_im])

private lemma g₀_zero_re_pos : 0 < (g₀ 0).re := by
  unfold g₀
  rw [SchwartzMap.convolution_apply]
  change 0 < Complex.reCLM (∫ y : E4, b₀ y * b₀ (0 - y))
  have hint : Integrable (fun y : E4 => b₀ y * b₀ (0 - y)) volume := by
    refine (b₀.integrable (μ := volume)).norm.mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact (b₀.continuous.mul (b₀.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · rw [norm_mul]
      have hle : ‖b₀ (0 - y)‖ ≤ 1 := by
        rw [b₀_apply, Complex.norm_real, Real.norm_of_nonneg bCut.nonneg]
        exact bCut.le_one
      nlinarith [norm_nonneg (b₀ y)]
  rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  have heq : (fun y : E4 => Complex.reCLM (b₀ y * b₀ (0 - y))) =
      fun y : E4 => bCut (‖y‖ ^ 2) ^ 2 := by
    ext y
    change (b₀ y * b₀ (0 - y)).re = _
    simp [b₀_apply, sq]
  rw [heq]
  have hcont : Continuous (fun y : E4 => bCut (‖y‖ ^ 2) ^ 2) :=
    (bCut.continuous.comp (continuous_norm.pow 2)).pow 2
  have hint' : Integrable (fun y : E4 => bCut (‖y‖ ^ 2) ^ 2) volume := by
    rw [← heq]; exact Complex.reCLM.integrable_comp hint
  refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : E4)) hcont hint'
    (fun y => sq_nonneg _) ?_
  have h1 : bCut 0 = 1 := bCut.one_of_mem_closedBall (Metric.mem_closedBall_self bCut.rIn_pos.le)
  simp [h1]

private lemma g₀_fourier_eq (x : E4) : (𝓕 g₀) x = ((𝓕 b₀) x) ^ 2 := by
  unfold g₀
  rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
  change (𝓕 b₀) x * (𝓕 b₀) x = _
  rw [sq]

private def w (x : E4) : ℝ := ((𝓕 g₀) x).re

private lemma w_eq_sq (x : E4) : w x = ((𝓕 b₀) x).re ^ 2 := by
  unfold w
  rw [g₀_fourier_eq, sq, Complex.mul_re, b₀_fourier_im, zero_mul, sub_zero, sq]

private lemma w_nonneg (x : E4) : 0 ≤ w x := by
  rw [w_eq_sq]; exact sq_nonneg _

private lemma w_ofReal (x : E4) : (w x : ℂ) = (𝓕 g₀) x := by
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    rw [g₀_fourier_eq, sq, Complex.mul_im, b₀_fourier_im]
    ring

private def h₀ : 𝓢(E4, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g₀ g₀

private lemma h₀_zero_of_le {ξ : E4} (hξ : 1 / 4 ≤ ‖ξ‖) : h₀ ξ = 0 := by
  unfold h₀
  rw [SchwartzMap.convolution_apply]
  have hzero : ∀ y : E4, g₀ y * g₀ (ξ - y) = 0 := fun y => by
    by_cases hy : 1 / 8 ≤ ‖y‖
    · rw [g₀_zero_of_le hy, zero_mul]
    · have hy' : ‖y‖ < 1 / 8 := lt_of_not_ge hy
      have htri : ‖ξ‖ ≤ ‖ξ - y‖ + ‖y‖ := by simpa only [sub_add_cancel] using norm_add_le (ξ - y) y
      rw [g₀_zero_of_le (ξ := ξ - y) (by linarith), mul_zero]
  change (∫ y : E4, g₀ y * g₀ (ξ - y)) = 0
  simp_rw [hzero]; exact integral_zero _ _

private lemma h₀_tsupport : tsupport h₀ ⊆ Metric.closedBall (0 : E4) (1 / 4) := by
  refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  exact hξ (h₀_zero_of_le hgt.le)

private lemma h₀_fourier_eq (x : E4) : (𝓕 h₀) x = ((w x ^ 2 : ℝ) : ℂ) := by
  unfold h₀
  rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
  change (𝓕 g₀) x * (𝓕 g₀) x = _
  rw [← w_ofReal, ← Complex.ofReal_mul, sq]

private def I₁ : ℝ := (g₀ 0).re
private def I₂ : ℝ := (h₀ 0).re

private lemma I₁_pos : 0 < I₁ := g₀_zero_re_pos

private lemma I₂_eq_integral : I₂ = ∫ y : E4, (g₀ y).re ^ 2 := by
  unfold I₂ h₀
  rw [SchwartzMap.convolution_apply]
  change Complex.reCLM (∫ y : E4, g₀ y * g₀ (0 - y)) = _
  have hint : Integrable (fun y : E4 => g₀ y * g₀ (0 - y)) volume := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) (1 / 8)).exists_bound_of_continuousOn
      g₀.continuous.continuousOn
    refine ((g₀.integrable (μ := volume)).norm.const_mul (max C 0)).mono' ?_
      (Eventually.of_forall fun y => ?_)
    · exact (g₀.continuous.mul (g₀.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · rw [norm_mul, mul_comm]
      by_cases hy : 1 / 8 ≤ ‖0 - y‖
      · rw [g₀_zero_of_le hy, norm_zero, zero_mul]; positivity
      · have hmem : 0 - y ∈ Metric.closedBall (0 : E4) (1 / 8) := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact (lt_of_not_ge hy).le
        exact mul_le_mul_of_nonneg_right ((hC (0 - y) hmem).trans (le_max_left _ _)) (norm_nonneg _)
  rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change (g₀ y * g₀ (0 - y)).re = (g₀ y).re ^ 2
  rw [zero_sub, g₀_neg, Complex.mul_re, g₀_im, mul_zero, sub_zero, sq]

private lemma I₂_pos : 0 < I₂ := by
  rw [I₂_eq_integral]
  have hcont : Continuous (fun y : E4 => (g₀ y).re ^ 2) :=
    (Complex.continuous_re.comp g₀.continuous).pow 2
  have hsupp : HasCompactSupport (fun y : E4 => (g₀ y).re ^ 2) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (1 / 8)) fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    rw [g₀_zero_of_le (le_of_not_ge hy)]; simp
  refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : E4)) hcont
    (hcont.integrable_of_hasCompactSupport hsupp) (fun y => sq_nonneg _) ?_
  exact pow_ne_zero 2 g₀_zero_re_pos.ne'

private lemma integral_fourier_schwartz (f : 𝓢(E4, ℂ)) : ∫ x : E4, (𝓕 f) x = f 0 := by
  have h := congr_arg (fun g : 𝓢(E4, ℂ) => g 0)
    (FourierTransform.fourierInv_fourier_eq (E := 𝓢(E4, ℂ)) (F := 𝓢(E4, ℂ)) f)
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
  simpa only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul] using h

private lemma integral_w_eq_I₁ : ∫ x : E4, w x = I₁ := by
  have h : Complex.reCLM (∫ x : E4, (𝓕 g₀) x) = I₁ :=
    congr_arg Complex.re (integral_fourier_schwartz g₀)
  have hint := (𝓕 g₀).integrable (μ := volume)
  rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint] at h
  exact h

private lemma integral_comp_smul_E4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : 0 < c) (F : E4 → E) :
    (∫ x : E4, F (c • x)) = (c ^ 4)⁻¹ • ∫ y : E4, F y := by
  let L : E4 →ₗ[ℝ] E4 := c • LinearMap.id
  have hL_det : LinearMap.det L = c ^ 4 := by
    change LinearMap.det (c • (LinearMap.id : E4 →ₗ[ℝ] E4)) = c ^ 4
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one,
      Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, Fintype.card_fin]
  have hL_det_ne : LinearMap.det L ≠ 0 := by rw [hL_det]; exact pow_ne_zero 4 hc.ne'
  let eL : E4 ≃L[ℝ] E4 :=
    (LinearEquiv.ofLinearMap L (c⁻¹ • LinearMap.id)
      (LinearMap.ext fun x => by simp [L, smul_smul, mul_inv_cancel₀ hc.ne'])
      (LinearMap.ext fun x => by simp [L, smul_smul, inv_mul_cancel₀ hc.ne'])).toContinuousLinearEquiv
  have hmap : Measure.map eL volume =
      ENNReal.ofReal |(LinearMap.det L)⁻¹| • (volume : Measure E4) := by
    simpa [eL] using Measure.map_linearMap_addHaar_eq_smul_addHaar
      (μ := (volume : Measure E4)) hL_det_ne
  have h1 : (∫ x : E4, F (c • x)) = ∫ x : E4, F (eL.toHomeomorph.toMeasurableEquiv x) := rfl
  rw [h1, ← integral_map_equiv eL.toHomeomorph.toMeasurableEquiv F]
  change (∫ y : E4, F y ∂(Measure.map (⇑eL) volume)) = _
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), hL_det,
    abs_of_pos (inv_pos.mpr (pow_pos hc 4))]

private def scaleCompactSchwartz (R : ℝ) (hR : 0 < R) (f : 𝓢(E4, ℂ)) {r : ℝ}
    (hf : tsupport f ⊆ Metric.closedBall (0 : E4) r) : 𝓢(E4, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ : E4 => (R ^ 4 : ℂ) * f (R • ξ))
    (by
      rw [HasCompactSupport]
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) (r / R))
        (isClosed_tsupport _) ?_
      refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
      simp only [Function.mem_support, ne_eq, mul_eq_zero] at hξ
      have hne : f (R • ξ) ≠ 0 := fun h0 => hξ (Or.inr h0)
      have hmem : R • ξ ∈ Metric.closedBall (0 : E4) r := hf (subset_tsupport f hne)
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le] at hmem
      rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hR]
      linarith)
    (contDiff_const.mul ((f.smooth ⊤).comp (ContDiff.const_smul R contDiff_id)))

private lemma scaleCompactSchwartz_apply (R : ℝ) (hR : 0 < R) (f : 𝓢(E4, ℂ)) {r : ℝ}
    (hf : tsupport f ⊆ Metric.closedBall (0 : E4) r) (ξ : E4) :
    scaleCompactSchwartz R hR f hf ξ = (R ^ 4 : ℂ) * f (R • ξ) := rfl

private lemma fourier_scaleCompactSchwartz (R : ℝ) (hR : 0 < R) (f : 𝓢(E4, ℂ)) {r : ℝ}
    (hf : tsupport f ⊆ Metric.closedBall (0 : E4) r) (x : E4) :
    (𝓕 (scaleCompactSchwartz R hR f hf)) x = (𝓕 f) ((1 / R) • x) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  have h1 : (fun ξ : E4 => Complex.exp (((-2 * π * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) •
      (scaleCompactSchwartz R hR f hf) ξ) =
      fun ξ : E4 => (R ^ 4 : ℂ) *
        (Complex.exp (((-2 * π * ⟪R • ξ, (1 / R) • x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f (R • ξ)) := by
    ext ξ
    rw [scaleCompactSchwartz_apply, smul_eq_mul, smul_eq_mul,
      real_inner_smul_left, real_inner_smul_right]
    have hmul : R * ((1 / R) * ⟪ξ, x⟫_ℝ) = ⟪ξ, x⟫_ℝ := by field_simp [hR.ne']
    rw [hmul]; ring
  rw [h1, integral_const_mul,
    integral_comp_smul_E4 R hR (F := fun v =>
      Complex.exp (((-2 * π * ⟪v, (1 / R) • x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f v)]
  rw [Complex.real_smul]
  have hR4 : (R ^ 4 : ℂ) ≠ 0 := pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr hR.ne')
  have hcancel : (R ^ 4 : ℂ) * (((R ^ 4)⁻¹ : ℝ) : ℂ) = 1 := by
    push_cast; exact mul_inv_cancel₀ hR4
  rw [← mul_assoc, hcancel, one_mul]

private def gR (R : ℝ) (hR : 0 < R) : 𝓢(E4, ℂ) :=
  scaleCompactSchwartz R hR g₀ g₀_tsupport

private def hR_fn (R : ℝ) (hR : 0 < R) : 𝓢(E4, ℂ) :=
  scaleCompactSchwartz R hR h₀ h₀_tsupport

private lemma gR_apply (R : ℝ) (hR : 0 < R) (ξ : E4) :
    gR R hR ξ = (R ^ 4 : ℂ) * g₀ (R • ξ) := rfl

private lemma hR_fn_apply (R : ℝ) (hR : 0 < R) (ξ : E4) :
    hR_fn R hR ξ = (R ^ 4 : ℂ) * h₀ (R • ξ) := rfl

private def wR (R : ℝ) (x : E4) : ℝ := w ((1 / R) • x)

private lemma wR_nonneg (R : ℝ) (x : E4) : 0 ≤ wR R x := w_nonneg _

private lemma wR_continuous (R : ℝ) : Continuous (wR R) :=
  Complex.continuous_re.comp ((𝓕 g₀).continuous.comp (continuous_const_smul (1 / R)))

private lemma fourier_gR (R : ℝ) (hR : 0 < R) (x : E4) :
    (𝓕 (gR R hR)) x = (wR R x : ℂ) := by
  unfold gR wR
  rw [fourier_scaleCompactSchwartz, w_ofReal]

private lemma fourier_hR_fn (R : ℝ) (hR : 0 < R) (x : E4) :
    (𝓕 (hR_fn R hR)) x = ((wR R x ^ 2 : ℝ) : ℂ) := by
  unfold hR_fn wR
  rw [fourier_scaleCompactSchwartz, h₀_fourier_eq]

private lemma gR_tsupport (R : ℝ) (hR : 0 < R) :
    tsupport (gR R hR) ⊆ Metric.closedBall (0 : E4) (1 / (8 * R)) := by
  refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
  simp only [Function.mem_support, ne_eq, gR_apply, mul_eq_zero] at hξ
  have hne : g₀ (R • ξ) ≠ 0 := fun h0 => hξ (Or.inr h0)
  have hmem := g₀_tsupport (subset_tsupport g₀ hne)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le] at hmem
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ (by positivity)]
  linarith

private lemma hR_fn_tsupport (R : ℝ) (hR : 0 < R) :
    tsupport (hR_fn R hR) ⊆ Metric.closedBall (0 : E4) (1 / (4 * R)) := by
  refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
  simp only [Function.mem_support, ne_eq, hR_fn_apply, mul_eq_zero] at hξ
  have hne : h₀ (R • ξ) ≠ 0 := fun h0 => hξ (Or.inr h0)
  have hmem := h₀_tsupport (subset_tsupport h₀ hne)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le] at hmem
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ (by positivity)]
  linarith

private lemma hasSum_wR_sq {X' : Config} (hGap : X'.UnitGap) (R : ℝ) (hR : 1 ≤ R) :
    HasSum (fun i : X'.Site => wR R (X'.pos i) ^ 2) ((R ^ 4 / 2) * I₂) := by
  have hRpos : 0 < R := by linarith
  have hk : HasCompactSupport (hR_fn R hRpos) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) (1 / (4 * R)))
      (isClosed_tsupport _) (hR_fn_tsupport R hRpos)
  have hs : tsupport (hR_fn R hRpos) ⊆ Metric.ball (0 : E4) 1 :=
    (hR_fn_tsupport R hRpos).trans (Metric.closedBall_subset_ball (by
      rw [div_lt_one (by positivity)]; linarith))
  have hsum := hGap (hR_fn R hRpos) hk hs
  have hre : Tendsto (Complex.reCLM ∘ fun s : Finset X'.Site =>
      ∑ i ∈ s, (𝓕 (hR_fn R hRpos)) (X'.pos i)) atTop
      (𝓝 ((1 / 2 : ℂ) * hR_fn R hRpos 0).re) :=
    (Complex.reCLM.continuous.tendsto _).comp hsum
  have hval : ((1 / 2 : ℂ) * hR_fn R hRpos 0).re = (R ^ 4 / 2) * I₂ := by
    rw [hR_fn_apply, smul_zero]
    have hmul : ((1 / 2 : ℂ) * ((R ^ 4 : ℂ) * h₀ 0)) = (((R ^ 4 / 2 : ℝ) : ℂ) * h₀ 0) := by
      push_cast; ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  rw [hval] at hre
  refine hre.congr fun s => ?_
  simp only [Function.comp_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((𝓕 (hR_fn R hRpos)) (X'.pos i)).re = wR R (X'.pos i) ^ 2
  rw [fourier_hR_fn, Complex.ofReal_re]

/-! ### Summability of Schwartz functions over `ℤ⁴` -/

private lemma summable_int_inv_one_add_sq :
    Summable (fun n : ℤ => (1 : ℝ) / (1 + |(n : ℝ)|) ^ 2) := by
  have hnat : Summable (fun k : ℕ => (1 : ℝ) / (1 + (k : ℝ)) ^ 2) := by
    have hs : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) := by
      simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    exact ((summable_nat_add_iff 1 (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2)).mpr hs).congr
      fun k => by simp only [Nat.cast_add, Nat.cast_one, add_comm]
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact hnat.congr fun k => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  · exact hnat.congr fun k => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]

private lemma summable_int4_prod {g : ℤ → ℝ} (hg_nn : ∀ n, 0 ≤ g n) (hg : Summable g) :
    Summable (fun z : Fin 4 → ℤ => ∏ i : Fin 4, g (z i)) := by
  have h2 : Summable (fun p : ℤ × ℤ => g p.1 * g p.2) := hg.mul_of_nonneg hg hg_nn hg_nn
  have h4 : Summable (fun q : (ℤ × ℤ) × (ℤ × ℤ) => (g q.1.1 * g q.1.2) * (g q.2.1 * g q.2.2)) :=
    h2.mul_of_nonneg h2 (fun p => mul_nonneg (hg_nn _) (hg_nn _)) (fun p => mul_nonneg (hg_nn _) (hg_nn _))
  let e : (Fin 4 → ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) :=
    { toFun := fun z => ((z 0, z 1), (z 2, z 3))
      invFun := fun q i => match i with | 0 => q.1.1 | 1 => q.1.2 | 2 => q.2.1 | 3 => q.2.2
      left_inv := fun z => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  refine (e.summable_iff.mpr h4).congr fun z => ?_
  simp only [Function.comp_def, e, Equiv.coe_fn_mk, Fin.prod_univ_four]
  ring

private lemma summable_int4_inv_one_add_pow8 (c : ℝ) (hc : 0 < c) :
    Summable (fun z : Fin 4 → ℤ => (1 : ℝ) / (1 + c * ‖intVec z‖) ^ 8) := by
  have h1 : Summable (fun n : ℤ => (1 : ℝ) / (1 + c * |(n : ℝ)|) ^ 2) := by
    have hle : ∀ n : ℤ, (1 : ℝ) / (1 + c * |(n : ℝ)|) ^ 2 ≤
        (1 / min 1 c) ^ 2 * ((1 : ℝ) / (1 + |(n : ℝ)|) ^ 2) := fun n => by
      have hm : 0 < min 1 c := lt_min zero_lt_one hc
      have hden : min 1 c * (1 + |(n : ℝ)|) ≤ 1 + c * |(n : ℝ)| := by
        have h1' : min 1 c ≤ 1 := min_le_left _ _
        have h2' : min 1 c ≤ c := min_le_right _ _
        nlinarith [abs_nonneg (n : ℝ)]
      have hsq : (min 1 c) ^ 2 * (1 + |(n : ℝ)|) ^ 2 ≤ (1 + c * |(n : ℝ)|) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hden 2
      rw [one_div, one_div, one_div, inv_pow, ← mul_inv]
      exact inv_anti₀ (by positivity) hsq
    exact Summable.of_nonneg_of_le (fun _ => by positivity) hle
      (summable_int_inv_one_add_sq.mul_left _)
  have hprod := summable_int4_prod (fun _ => by positivity) h1
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun z => ?_) hprod
  have hcoord : ∀ i : Fin 4, (1 + c * |(z i : ℝ)|) ^ 2 ≤ (1 + c * ‖intVec z‖) ^ 2 := fun i => by
    apply pow_le_pow_left₀ (by positivity)
    have hi : |(z i : ℝ)| ≤ ‖intVec z‖ := by
      simpa [Real.norm_eq_abs, intVec] using PiLp.norm_apply_le (intVec z) i
    nlinarith
  have hprod_le : (∏ i : Fin 4, (1 + c * |(z i : ℝ)|) ^ 2) ≤ (1 + c * ‖intVec z‖) ^ 8 := by
    rw [Fin.prod_univ_four]
    have h0 := hcoord 0; have h1' := hcoord 1; have h2' := hcoord 2; have h3' := hcoord 3
    have p01 : (1 + c * |(z 0 : ℝ)|) ^ 2 * (1 + c * |(z 1 : ℝ)|) ^ 2 ≤
        (1 + c * ‖intVec z‖) ^ 2 * (1 + c * ‖intVec z‖) ^ 2 :=
      mul_le_mul h0 h1' (by positivity) (by positivity)
    have p23 : (1 + c * |(z 2 : ℝ)|) ^ 2 * (1 + c * |(z 3 : ℝ)|) ^ 2 ≤
        (1 + c * ‖intVec z‖) ^ 2 * (1 + c * ‖intVec z‖) ^ 2 :=
      mul_le_mul h2' h3' (by positivity) (by positivity)
    have p0123 := mul_le_mul p01 p23 (by positivity) (by positivity)
    linarith [show ((1 + c * ‖intVec z‖) ^ 2 * (1 + c * ‖intVec z‖) ^ 2) *
        ((1 + c * ‖intVec z‖) ^ 2 * (1 + c * ‖intVec z‖) ^ 2) = (1 + c * ‖intVec z‖) ^ 8 by ring]
  rw [Finset.prod_div_distrib, Finset.prod_const_one]
  exact one_div_le_one_div_of_le (Finset.prod_pos fun _ _ => by positivity) hprod_le

private lemma summable_wR_half_intVec (R : ℝ) (hR : 0 < R) :
    Summable (fun z : Fin 4 → ℤ => wR R ((1 / 2 : ℝ) • intVec z)) := by
  let f : 𝓢(E4, ℂ) := 𝓕 g₀
  let B : ℝ := (2 : ℝ) ^ 8 * ((Finset.Iic (8, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  have hdec (x : E4) : (1 + ‖x‖) ^ 8 * ‖f x‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (8, 0)) (k := 8) (n := 0)
        le_rfl le_rfl f x)
  have hB : 0 ≤ B := le_trans (by positivity) (hdec 0)
  have hsum := (summable_int4_inv_one_add_pow8 (1 / (2 * R)) (by positivity)).mul_left B
  refine Summable.of_nonneg_of_le (fun z => wR_nonneg R _) (fun z => ?_) hsum
  have hle : wR R ((1 / 2 : ℝ) • intVec z) ≤ ‖f ((1 / R) • ((1 / 2 : ℝ) • intVec z))‖ := by
    unfold wR w f
    exact Complex.re_le_norm _
  have hnorm : ‖(1 / R) • ((1 / 2 : ℝ) • intVec z)‖ = (1 / (2 * R)) * ‖intVec z‖ := by
    rw [smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    congr 1; ring
  have h1 := hdec ((1 / R) • ((1 / 2 : ℝ) • intVec z))
  rw [hnorm] at h1
  have hpos : 0 < (1 + (1 / (2 * R)) * ‖intVec z‖) ^ 8 := by positivity
  calc wR R ((1 / 2 : ℝ) • intVec z)
      ≤ ‖f ((1 / R) • ((1 / 2 : ℝ) • intVec z))‖ := hle
    _ ≤ B / (1 + (1 / (2 * R)) * ‖intVec z‖) ^ 8 := (le_div_iff₀ hpos).mpr (by linarith)
    _ = B * (1 / (1 + (1 / (2 * R)) * ‖intVec z‖) ^ 8) := by ring

/-! ### Step 2: Exponential sum `G_R`, power spectrum `S_R`, and pointwise Fourier-gap identity -/

private def ind (X' : Config) (z : Fin 4 → ℤ) : ℝ :=
  if (1 / 2 : ℝ) • intVec z ∈ Set.range X'.pos then 1 else 0

private def cR (X' : Config) (R : ℝ) (z : Fin 4 → ℤ) : ℝ :=
  wR R ((1 / 2 : ℝ) • intVec z) * ind X' z

private lemma ind_nonneg (X' : Config) (z : Fin 4 → ℤ) : 0 ≤ ind X' z := by
  unfold ind; split_ifs <;> norm_num

private lemma ind_le_one (X' : Config) (z : Fin 4 → ℤ) : ind X' z ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

private lemma ind_sq (X' : Config) (z : Fin 4 → ℤ) : ind X' z ^ 2 = ind X' z := by
  unfold ind; split_ifs <;> norm_num

private lemma cR_nonneg (X' : Config) (R : ℝ) (z : Fin 4 → ℤ) : 0 ≤ cR X' R z :=
  mul_nonneg (wR_nonneg R _) (ind_nonneg X' z)

private lemma cR_le_wR (X' : Config) (R : ℝ) (z : Fin 4 → ℤ) :
    cR X' R z ≤ wR R ((1 / 2 : ℝ) • intVec z) := by
  unfold cR
  have := ind_le_one X' z
  nlinarith [wR_nonneg R ((1 / 2 : ℝ) • intVec z)]

private lemma summable_cR (X' : Config) (R : ℝ) (hR : 0 < R) :
    Summable (fun z : Fin 4 → ℤ => cR X' R z) :=
  Summable.of_nonneg_of_le (cR_nonneg X' R) (cR_le_wR X' R) (summable_wR_half_intVec R hR)

private lemma intVec_injective : Function.Injective intVec := by
  intro z₁ z₂ h
  ext i
  have hi := congr_arg (fun x : E4 => x i) h
  simp only [intVec] at hi
  exact_mod_cast hi

private lemma half_intVec_injective : Function.Injective (fun z : Fin 4 → ℤ => (1 / 2 : ℝ) • intVec z) := by
  intro z₁ z₂ h
  apply intVec_injective
  exact smul_right_injective E4 (by norm_num : (1 / 2 : ℝ) ≠ 0) h

private lemma HalfD4_iff_exists_intVec (x : E4) :
    x ∈ HalfD4 ↔ ∃ z : Fin 4 → ℤ, Even (∑ i : Fin 4, z i) ∧ x = (1 / 2 : ℝ) • intVec z := by
  constructor
  · rintro ⟨v, ⟨z, hz, hev⟩, rfl⟩
    refine ⟨z, hev, ?_⟩
    congr 1; ext i; exact hz i
  · rintro ⟨z, hev, rfl⟩
    exact ⟨intVec z, ⟨z, fun _ => rfl, hev⟩, rfl⟩

private lemma ind_eq_zero_of_not_even {X' : Config} (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4)
    {z : Fin 4 → ℤ} (hodd : ¬ Even (∑ i : Fin 4, z i)) : ind X' z = 0 := by
  unfold ind
  refine ite_eq_right_iff.mpr ?_
  rintro ⟨i, hi⟩
  obtain ⟨z', hev', hz'⟩ := (HalfD4_iff_exists_intVec _).mp (hHalf i)
  have heq : z' = z := half_intVec_injective (hz'.symm.trans hi)
  exact (hodd (heq ▸ hev')).elim

private lemma tsum_site_eq_tsum_int {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {X' : Config} (hinj : Function.Injective X'.pos)
    (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4) (F : E4 → M) :
    (∑' i : X'.Site, F (X'.pos i)) =
      ∑' z : Fin 4 → ℤ, if (1 / 2 : ℝ) • intVec z ∈ Set.range X'.pos
        then F ((1 / 2 : ℝ) • intVec z) else 0 := by
  let S : Set (Fin 4 → ℤ) := {z | (1 / 2 : ℝ) • intVec z ∈ Set.range X'.pos}
  let toZ : X'.Site → S := fun i =>
    let h := (HalfD4_iff_exists_intVec _).mp (hHalf i)
    ⟨h.choose, ⟨i, h.choose_spec.2⟩⟩
  have htoZ_pos (i : X'.Site) : (1 / 2 : ℝ) • intVec (toZ i).1 = X'.pos i :=
    ((HalfD4_iff_exists_intVec _).mp (hHalf i)).choose_spec.2.symm
  have hbij : Function.Bijective toZ := by
    refine ⟨fun i₁ i₂ h => ?_, fun ⟨z, ⟨i, hi⟩⟩ => ⟨i, Subtype.ext ?_⟩⟩
    · apply hinj
      rw [← htoZ_pos i₁, ← htoZ_pos i₂, congr_arg Subtype.val h]
    · exact half_intVec_injective ((htoZ_pos i).trans hi)
  let e : X'.Site ≃ S := Equiv.ofBijective toZ hbij
  have hsum1 : (∑' i : X'.Site, F (X'.pos i)) = ∑' s : S, F ((1 / 2 : ℝ) • intVec s.1) := by
    rw [← e.tsum_eq (fun s : S => F ((1 / 2 : ℝ) • intVec s.1))]
    refine tsum_congr fun i => ?_
    change F (X'.pos i) = F ((1 / 2 : ℝ) • intVec (toZ i).1)
    rw [htoZ_pos i]
  rw [hsum1, tsum_subtype S (fun z => F ((1 / 2 : ℝ) • intVec z))]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ S <;> simp [Set.indicator, S]

private def GR (X' : Config) (R : ℝ) (x : E4) : ℂ :=
  ∑' i : X'.Site, (wR R (X'.pos i) : ℂ) *
    Complex.exp (-2 * π * Complex.I * (⟪(2 : ℝ) • x, X'.pos i⟫_ℝ : ℂ))

private def SR (X' : Config) (R : ℝ) (x : E4) : ℝ := ‖GR X' R x‖ ^ 2

private lemma GR_eq_tsum_cR {X' : Config} (hinj : Function.Injective X'.pos)
    (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4) (R : ℝ) (x : E4) :
    GR X' R x = ∑' z : Fin 4 → ℤ, (cR X' R z : ℂ) *
      Complex.exp (-2 * π * Complex.I * (⟪intVec z, x⟫_ℝ : ℂ)) := by
  unfold GR
  rw [tsum_site_eq_tsum_int hinj hHalf (F := fun u : E4 =>
    (wR R u : ℂ) * Complex.exp (-2 * π * Complex.I * (⟪(2 : ℝ) • x, u⟫_ℝ : ℂ)))]
  refine tsum_congr fun z => ?_
  unfold cR ind
  split_ifs with h
  · simp only [mul_one]
    congr 1; congr 1; congr 1
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]
    push_cast; ring
  · simp

private lemma GR_continuous {X' : Config} (hinj : Function.Injective X'.pos)
    (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4) (R : ℝ) (hR : 0 < R) :
    Continuous (GR X' R) := by
  have heq : GR X' R = fun x => ∑' z : Fin 4 → ℤ, (cR X' R z : ℂ) *
      Complex.exp (-2 * π * Complex.I * (⟪intVec z, x⟫_ℝ : ℂ)) :=
    funext (GR_eq_tsum_cR hinj hHalf R)
  rw [heq]
  refine continuous_tsum (fun z => ?_) (summable_cR X' R hR) (fun z x => ?_)
  · fun_prop
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cR_nonneg X' R z)]
    have hexp : (-2 * π * Complex.I * (⟪intVec z, x⟫_ℝ : ℂ)) =
        (((-2 * π * ⟪intVec z, x⟫_ℝ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma SR_continuous {X' : Config} (hinj : Function.Injective X'.pos)
    (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4) (R : ℝ) (hR : 0 < R) :
    Continuous (SR X' R) :=
  ((GR_continuous hinj hHalf R hR).norm).pow 2

private lemma GR_periodic_P4 {X' : Config} (hinj : Function.Injective X'.pos)
    (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4) (R : ℝ) (x p : E4) (hp : p ∈ P4) :
    GR X' R (x + p) = GR X' R x := by
  rw [GR_eq_tsum_cR hinj hHalf, GR_eq_tsum_cR hinj hHalf]
  refine tsum_congr fun z => ?_
  by_cases hev : Even (∑ i : Fin 4, z i)
  · obtain ⟨m, hm⟩ := inner_intVec_P4_int hev hp
    congr 1
    rw [inner_add_right, hm]
    have h1 : -2 * π * Complex.I * ((⟪intVec z, x⟫_ℝ + (m : ℝ) : ℝ) : ℂ) =
        -2 * π * Complex.I * (⟪intVec z, x⟫_ℝ : ℂ) + ((-m : ℤ) : ℂ) * (2 * π * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simp [cR, ind_eq_zero_of_not_even hHalf hev]

private lemma SR_periodic_P4 {X' : Config} (hinj : Function.Injective X'.pos)
    (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4) (R : ℝ) (x p : E4) (hp : p ∈ P4) :
    SR X' R (x + p) = SR X' R x := by
  unfold SR; rw [GR_periodic_P4 hinj hHalf R x p hp]

private lemma GR_eq_of_norm_lt {X' : Config} (hGap : X'.UnitGap)
    (R : ℝ) (hR : 4 ≤ R) {x : E4} (hx : ‖x‖ < 1 / 2 - 1 / (8 * R)) :
    GR X' R x = (1 / 2 : ℂ) * gR R (by linarith) ((2 : ℝ) • x) := by
  have hRpos : 0 < R := by linarith
  let φ : 𝓢(E4, ℂ) :=
    HasCompactSupport.toSchwartzMap
      (f := fun ξ : E4 => gR R hRpos (ξ - (2 : ℝ) • x))
      (by
        rw [HasCompactSupport]
        refine IsCompact.of_isClosed_subset
          (isCompact_closedBall ((2 : ℝ) • x) (1 / (8 * R))) (isClosed_tsupport _) ?_
        refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
        have hmem := gR_tsupport R hRpos (subset_tsupport (gR R hRpos) hξ)
        simpa [Metric.mem_closedBall, dist_eq_norm] using hmem)
      (((gR R hRpos).smooth ⊤).comp (contDiff_id.sub contDiff_const))
  have hφ_supp : tsupport φ ⊆ Metric.closedBall ((2 : ℝ) • x) (1 / (8 * R)) := by
    refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
    have hmem := gR_tsupport R hRpos (subset_tsupport (gR R hRpos) hξ)
    simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
  have hφ_ball : tsupport φ ⊆ Metric.ball (0 : E4) 1 := by
    intro ξ hξ
    have h1 := hφ_supp hξ
    rw [Metric.mem_closedBall, dist_eq_norm] at h1
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖ξ‖ ≤ ‖ξ - (2 : ℝ) • x‖ + ‖(2 : ℝ) • x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (ξ - (2 : ℝ) • x) ((2 : ℝ) • x)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
    have hinv : 0 < 1 / (8 * R) := by positivity
    linarith
  have hφ_cpt : HasCompactSupport φ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall ((2 : ℝ) • x) (1 / (8 * R)))
      (isClosed_tsupport _) hφ_supp
  have hφ_fourier : ∀ u : E4, (𝓕 φ) u =
      (wR R u : ℂ) * Complex.exp (-2 * π * Complex.I * (⟪(2 : ℝ) • x, u⟫_ℝ : ℂ)) := by
    intro u
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    have hshift : (∫ ξ : E4, Complex.exp (((-2 * π * ⟪ξ, u⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          gR R hRpos (ξ - (2 : ℝ) • x)) =
        ∫ η : E4, Complex.exp (((-2 * π * ⟪η + (2 : ℝ) • x, u⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          gR R hRpos η := by
      rw [← integral_add_right_eq_self (fun ξ : E4 =>
        Complex.exp (((-2 * π * ⟪ξ, u⟫_ℝ : ℝ) : ℂ) * Complex.I) • gR R hRpos (ξ - (2 : ℝ) • x))
        ((2 : ℝ) • x)]
      refine integral_congr_ae (Eventually.of_forall fun η => ?_)
      simp only [add_sub_cancel_right]
    change (∫ ξ : E4, Complex.exp (((-2 * π * ⟪ξ, u⟫_ℝ : ℝ) : ℂ) * Complex.I) •
      gR R hRpos (ξ - (2 : ℝ) • x)) = _
    rw [hshift]
    have hfactor : (fun η : E4 =>
        Complex.exp (((-2 * π * ⟪η + (2 : ℝ) • x, u⟫_ℝ : ℝ) : ℂ) * Complex.I) • gR R hRpos η) =
        fun η : E4 => Complex.exp (-2 * π * Complex.I * (⟪(2 : ℝ) • x, u⟫_ℝ : ℂ)) *
          (Complex.exp (((-2 * π * ⟪η, u⟫_ℝ : ℝ) : ℂ) * Complex.I) • gR R hRpos η) := by
      ext η
      rw [inner_add_left, smul_eq_mul, smul_eq_mul]
      have harg : ((-2 * π * (⟪η, u⟫_ℝ + ⟪(2 : ℝ) • x, u⟫_ℝ) : ℝ) : ℂ) * Complex.I =
          (-2 * π * Complex.I * (⟪(2 : ℝ) • x, u⟫_ℝ : ℂ)) +
          ((-2 * π * ⟪η, u⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_add]; ring
    rw [hfactor, integral_const_mul, ← Real.fourier_eq', ← SchwartzMap.fourier_coe, fourier_gR, mul_comm]
  have hsum := hGap φ hφ_cpt hφ_ball
  have htsum := hsum.tsum_eq
  simp_rw [hφ_fourier] at htsum
  change GR X' R x = (1 / 2 : ℂ) * gR R hRpos (0 - (2 : ℝ) • x) at htsum
  rw [htsum, zero_sub, gR_apply, gR_apply, smul_neg, g₀_neg]

private lemma SR_eq_of_norm_lt {X' : Config} (hGap : X'.UnitGap)
    (R : ℝ) (hR : 4 ≤ R) {x : E4} (hx : ‖x‖ < 1 / 2 - 1 / (8 * R)) :
    SR X' R x = (1 / 4 : ℝ) * R ^ 8 * (g₀ ((2 * R) • x)).re ^ 2 := by
  unfold SR
  rw [GR_eq_of_norm_lt hGap R hR hx, gR_apply, smul_smul, mul_comm R 2]
  have hg := g₀_eq_ofReal_re ((2 * R) • x)
  have h1 : (1 / 2 : ℂ) * ((R ^ 4 : ℂ) * g₀ ((2 * R) • x)) =
      (((1 / 2 * R ^ 4 * (g₀ ((2 * R) • x)).re : ℝ) : ℂ)) := by
    conv_lhs => rw [hg]
    push_cast; ring
  rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

private lemma SR_zero_of_annulus {X' : Config} (hGap : X'.UnitGap)
    (R : ℝ) (hR : 4 ≤ R) {x : E4} (hlo : 1 / (8 * R) ≤ ‖x‖)
    (hhi : ‖x‖ < 1 / 2 - 1 / (8 * R)) : SR X' R x = 0 := by
  rw [SR_eq_of_norm_lt hGap R hR hhi]
  have hnorm : 1 / 8 ≤ ‖(2 * R) • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    have hRpos : 0 < R := by linarith
    have h1 : (1 / (8 * R)) * (2 * R) = 1 / 4 := by field_simp [hRpos.ne']; ring
    nlinarith
  rw [g₀_zero_of_le hnorm]; simp

/-! ### Shifted fundamental cube `Qshift = [-1/4, 3/4)^4` and sets `U_R`, `K_R` -/

private def Qshift : Set E4 :=
  {x : E4 | ∀ i : Fin 4, x i ∈ Set.Ico (-1 / 4 : ℝ) (3 / 4)}

private def QshiftCl : Set E4 :=
  {x : E4 | ∀ i : Fin 4, x i ∈ Set.Icc (-1 / 4 : ℝ) (3 / 4)}

private def p1 : E4 := WithLp.toLp 2 (fun _ : Fin 4 => (1 / 2 : ℝ))

private lemma p1_mem_P4 : p1 ∈ P4 := by
  right; exact ⟨fun _ => 0, fun _ => by simp [p1]⟩

private lemma norm_p1 : ‖p1‖ = 1 := by
  have hsq : ‖p1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [p1]
    norm_num
  nlinarith [norm_nonneg p1]

private def UR (R : ℝ) : Set E4 :=
  Metric.ball (0 : E4) (1 / (8 * R)) ∪ Metric.ball p1 (1 / (8 * R))

private def KR (R : ℝ) : Set E4 :=
  {x ∈ Qshift | ∀ p ∈ P4, 1 / 2 - 1 / (8 * R) ≤ ‖x - p‖}

private lemma Qshift_measurable : MeasurableSet Qshift := by
  have heq : Qshift = ⋂ i : Fin 4, (fun x : E4 => x i) ⁻¹' Set.Ico (-1 / 4 : ℝ) (3 / 4) := by
    ext x; simp [Qshift]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    (PiLp.continuous_apply 2 (fun _ => ℝ) i).measurable measurableSet_Ico

private lemma UR_measurable (R : ℝ) : MeasurableSet (UR R) :=
  Metric.isOpen_ball.measurableSet.union Metric.isOpen_ball.measurableSet

private lemma KR_measurable (R : ℝ) : MeasurableSet (KR R) := by
  have hclosed : IsClosed {x : E4 | ∀ p ∈ P4, 1 / 2 - 1 / (8 * R) ≤ ‖x - p‖} := by
    have heq : {x : E4 | ∀ p ∈ P4, 1 / 2 - 1 / (8 * R) ≤ ‖x - p‖} =
        ⋂ p : P4, {x : E4 | 1 / 2 - 1 / (8 * R) ≤ ‖x - (p : E4)‖} := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun p =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  exact Qshift_measurable.inter hclosed.measurableSet

private lemma UR_subset_Qshift {R : ℝ} (hR : 4 ≤ R) : UR R ⊆ Qshift := by
  have hr : 1 / (8 * R) ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  rintro x (hx | hx) i
  · rw [Metric.mem_ball, dist_zero_right] at hx
    have hxi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hi : |x i| < 1 / 32 := hxi.trans_lt (hx.trans_le hr)
    obtain ⟨h1, h2⟩ := abs_lt.mp hi
    exact ⟨by linarith, by linarith⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hx
    have hi : |x i - 1 / 2| < 1 / 32 := by
      have := (PiLp.norm_apply_le (x - p1) i).trans_lt (hx.trans_le hr)
      simpa [Real.norm_eq_abs, p1] using this
    obtain ⟨h1, h2⟩ := abs_lt.mp hi
    exact ⟨by linarith, by linarith⟩

private lemma disjoint_balls_UR {R : ℝ} (hR : 4 ≤ R) :
    Disjoint (Metric.ball (0 : E4) (1 / (8 * R))) (Metric.ball p1 (1 / (8 * R))) := by
  rw [Set.disjoint_left]
  intro x h0 h1
  rw [Metric.mem_ball, dist_zero_right] at h0
  rw [Metric.mem_ball] at h1
  have hr : 1 / (8 * R) ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have htri : dist (0 : E4) p1 ≤ dist 0 x + dist x p1 := dist_triangle 0 x p1
  rw [dist_zero_left, dist_zero_left, norm_p1] at htri
  linarith

private lemma mem_UR_of_near_P4 {R : ℝ} (hR : 4 ≤ R) {x p : E4}
    (hx : x ∈ Qshift) (hp : p ∈ P4) (hd : ‖x - p‖ < 1 / (8 * R)) : x ∈ UR R := by
  have hr : 1 / (8 * R) ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hd32 : ‖x - p‖ < 1 / 32 := hd.trans_le hr
  have hcoord : ∀ i : Fin 4, -9 / 32 < p i ∧ p i < 25 / 32 := fun i => by
    have hi : |x i - p i| < 1 / 32 := by
      have := (PiLp.norm_apply_le (x - p) i).trans_lt hd32
      simpa [Real.norm_eq_abs] using this
    obtain ⟨h1, h2⟩ := abs_lt.mp hi
    obtain ⟨hx1, hx2⟩ := hx i
    exact ⟨by linarith, by linarith⟩
  rcases hp with ⟨z, hz⟩ | ⟨z, hz⟩
  · have hp0 : p = 0 := by
      ext i
      obtain ⟨h1, h2⟩ := hcoord i
      rw [hz i] at h1 h2
      have hlt1 : (-1 : ℤ) < z i := by
        have : ((-1 : ℤ) : ℝ) < (z i : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hlt2 : z i < (1 : ℤ) := by
        have : (z i : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have : z i = 0 := by omega
      simp [hz i, this]
    left; rw [Metric.mem_ball, dist_zero_right]; simpa [hp0] using hd
  · have hpp1 : p = p1 := by
      ext i
      obtain ⟨h1, h2⟩ := hcoord i
      rw [hz i] at h1 h2
      have hlt1 : (-1 : ℤ) < z i := by
        have : ((-1 : ℤ) : ℝ) < (z i : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hlt2 : z i < (1 : ℤ) := by
        have : (z i : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have : z i = 0 := by omega
      simp [hz i, this, p1]
    right; rw [Metric.mem_ball, dist_eq_norm]; simpa [hpp1] using hd

private lemma SR_zero_on_Qshift_sdiff_UR_KR {X' : Config} (hinj : Function.Injective X'.pos)
    (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4) (hGap : X'.UnitGap)
    (R : ℝ) (hR : 4 ≤ R) {x : E4} (hx : x ∈ Qshift \ (UR R ∪ KR R)) :
    SR X' R x = 0 := by
  obtain ⟨hxQ, hnot⟩ := hx
  have hnotU : x ∉ UR R := fun h => hnot (Or.inl h)
  have hnotK : x ∉ KR R := fun h => hnot (Or.inr h)
  have hex : ∃ p ∈ P4, ‖x - p‖ < 1 / 2 - 1 / (8 * R) := by
    by_contra hall; push Not at hall
    exact hnotK ⟨hxQ, hall⟩
  obtain ⟨p, hp, hlt⟩ := hex
  have hge : 1 / (8 * R) ≤ ‖x - p‖ := by
    by_contra hlt'; push Not at hlt'
    exact hnotU (mem_UR_of_near_P4 hR hxQ hp hlt')
  have hnegp : -p ∈ P4 := by
    rcases hp with ⟨z, hz⟩ | ⟨z, hz⟩
    · left; exact ⟨fun i => -z i, fun i => by simp [hz i]⟩
    · right; exact ⟨fun i => -z i - 1, fun i => by simp [hz i]; ring⟩
  have hper := SR_periodic_P4 hinj hHalf R x (-p) hnegp
  rw [← sub_eq_add_neg] at hper
  rw [← hper]
  exact SR_zero_of_annulus hGap R hR hge hlt

private lemma integral_SR_ball0 {X' : Config} (hGap : X'.UnitGap)
    (R : ℝ) (hR : 4 ≤ R) :
    ∫ x in Metric.ball (0 : E4) (1 / (8 * R)), SR X' R x = (R ^ 4 / 64) * I₂ := by
  have hRpos : 0 < R := by linarith
  have hcongr : Set.EqOn (SR X' R)
      (fun x => (1 / 4 : ℝ) * R ^ 8 * (g₀ ((2 * R) • x)).re ^ 2)
      (Metric.ball (0 : E4) (1 / (8 * R))) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hlt : ‖x‖ < 1 / 2 - 1 / (8 * R) := by
      have : 1 / (8 * R) ≤ 1 / 32 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    exact SR_eq_of_norm_lt hGap R hR hlt
  rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hcongr]
  have hzero_out : ∀ x : E4, x ∉ Metric.ball (0 : E4) (1 / (8 * R)) →
      (1 / 4 : ℝ) * R ^ 8 * (g₀ ((2 * R) • x)).re ^ 2 = 0 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hx
    have hnorm : 1 / 8 ≤ ‖(2 * R) • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      have h1 : (1 / (8 * R)) * (2 * R) = 1 / 4 := by field_simp [hRpos.ne']; ring
      nlinarith
    rw [g₀_zero_of_le hnorm]; simp
  rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  have hind : (Metric.ball (0 : E4) (1 / (8 * R))).indicator
      (fun x => (1 / 4 : ℝ) * R ^ 8 * (g₀ ((2 * R) • x)).re ^ 2) =
      fun x => (1 / 4 : ℝ) * R ^ 8 * (g₀ ((2 * R) • x)).re ^ 2 := by
    ext x
    by_cases hx : x ∈ Metric.ball (0 : E4) (1 / (8 * R))
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hzero_out x hx]
  rw [hind, integral_const_mul,
    integral_comp_smul_E4 (2 * R) (by positivity) (F := fun y : E4 => (g₀ y).re ^ 2),
    smul_eq_mul, ← I₂_eq_integral]
  have h2R : (2 * R) ^ 4 = 16 * R ^ 4 := by ring
  rw [h2R]
  field_simp [hRpos.ne']
  ring

private lemma integral_SR_UR {X' : Config} (hinj : Function.Injective X'.pos)
    (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4) (hGap : X'.UnitGap)
    (R : ℝ) (hR : 4 ≤ R) :
    ∫ x in UR R, SR X' R x = (R ^ 4 / 32) * I₂ := by
  have hRpos : 0 < R := by linarith
  have hcont := SR_continuous hinj hHalf R hRpos
  have hint0 : IntegrableOn (SR X' R) (Metric.ball (0 : E4) (1 / (8 * R))) volume :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  have hint1 : IntegrableOn (SR X' R) (Metric.ball p1 (1 / (8 * R))) volume :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  unfold UR
  rw [setIntegral_union (disjoint_balls_UR hR) Metric.isOpen_ball.measurableSet hint0 hint1]
  have hshift : ∫ x in Metric.ball p1 (1 / (8 * R)), SR X' R x =
      ∫ x in Metric.ball (0 : E4) (1 / (8 * R)), SR X' R x := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
        ← integral_indicator Metric.isOpen_ball.measurableSet,
        ← integral_add_right_eq_self ((Metric.ball p1 (1 / (8 * R))).indicator (SR X' R)) p1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    have hmem : x + p1 ∈ Metric.ball p1 (1 / (8 * R)) ↔ x ∈ Metric.ball (0 : E4) (1 / (8 * R)) := by
      simp [Metric.mem_ball, dist_eq_norm]
    by_cases hx : x ∈ Metric.ball (0 : E4) (1 / (8 * R))
    · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx,
        SR_periodic_P4 hinj hHalf R x p1 p1_mem_P4]
    · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]
  rw [hshift, integral_SR_ball0 hGap R hR]
  ring

private lemma Qshift_subset_closedBall : Qshift ⊆ Metric.closedBall (0 : E4) 2 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin 4, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          obtain ⟨h1, h2⟩ := hx i
          rw [Real.norm_eq_abs, sq_abs]
          nlinarith
      _ = 4 := by simp
  nlinarith [norm_nonneg x]

private lemma integrableOn_Qshift_of_continuous {f : E4 → ℝ} (hf : Continuous f) :
    IntegrableOn f Qshift volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E4) 2)).mono_set
    Qshift_subset_closedBall

private lemma disjoint_UR_KR {R : ℝ} (hR : 4 ≤ R) : Disjoint (UR R) (KR R) := by
  rw [Set.disjoint_left]
  intro x hxU hxK
  have hr : 1 / (8 * R) ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  rcases hxU with hx0 | hx1
  · rw [Metric.mem_ball, dist_zero_right] at hx0
    have h0P : (0 : E4) ∈ P4 := Or.inl ⟨fun _ => 0, fun _ => by simp⟩
    have hge := hxK.2 0 h0P
    simp only [sub_zero] at hge
    linarith
  · rw [Metric.mem_ball, dist_eq_norm] at hx1
    have hge := hxK.2 p1 p1_mem_P4
    linarith

private lemma integral_Qshift_split {X' : Config} (hinj : Function.Injective X'.pos)
    (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4) (hGap : X'.UnitGap)
    (R : ℝ) (hR : 4 ≤ R) {f : E4 → ℝ} (hf : Continuous f) :
    ∫ x in Qshift, SR X' R x * f x =
      (∫ x in UR R, SR X' R x * f x) + (∫ x in KR R, SR X' R x * f x) := by
  have hRpos : 0 < R := by linarith
  have hcont : Continuous (fun x => SR X' R x * f x) := (SR_continuous hinj hHalf R hRpos).mul hf
  have hintQ := integrableOn_Qshift_of_continuous hcont
  have hsub : UR R ∪ KR R ⊆ Qshift := Set.union_subset (UR_subset_Qshift hR) (fun _ h => h.1)
  have hmeasUK : MeasurableSet (UR R ∪ KR R) := (UR_measurable R).union (KR_measurable R)
  have hQeq : Qshift = (UR R ∪ KR R) ∪ (Qshift \ (UR R ∪ KR R)) :=
    (Set.union_sdiff_cancel hsub).symm
  have hintUK : IntegrableOn (fun x => SR X' R x * f x) (UR R ∪ KR R) volume :=
    hintQ.mono_set hsub
  have hintDiff : IntegrableOn (fun x => SR X' R x * f x) (Qshift \ (UR R ∪ KR R)) volume :=
    hintQ.mono_set Set.sdiff_subset
  conv_lhs => rw [hQeq]
  rw [setIntegral_union disjoint_sdiff_self_right (Qshift_measurable.diff hmeasUK) hintUK hintDiff]
  have hzero : ∫ x in Qshift \ (UR R ∪ KR R), SR X' R x * f x = 0 := by
    rw [setIntegral_congr_fun (Qshift_measurable.diff hmeasUK) (fun x hx => by
      rw [SR_zero_on_Qshift_sdiff_UR_KR hinj hHalf hGap R hR hx, zero_mul])]
    exact integral_zero _ _
  rw [hzero, add_zero,
    setIntegral_union (disjoint_UR_KR hR) (KR_measurable R)
      (hintUK.mono_set Set.subset_union_left) (hintUK.mono_set Set.subset_union_right)]

/-! ### Step 3: Orthogonality and Parseval on `Qshift` -/

private lemma e4_integral_prod_complex (f : Fin 4 → ℝ → ℂ) :
    (∫ x : E4, ∏ k : Fin 4, f k (x k)) = ∏ k : Fin 4, ∫ t : ℝ, f k t := by
  have hmp := PiLp.volume_preserving_toLp (Fin 4)
  rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding
    (fun x : E4 => ∏ k : Fin 4, f k (x k))]
  change (∫ x : Fin 4 → ℝ, ∏ k : Fin 4, f k (x k) ∂(Measure.pi fun _ : Fin 4 => volume)) = _
  exact integral_fintype_prod_eq_prod f

private lemma e4_integral_prod_real (f : Fin 4 → ℝ → ℝ) :
    (∫ x : E4, ∏ k : Fin 4, f k (x k)) = ∏ k : Fin 4, ∫ t : ℝ, f k t := by
  have hmp := PiLp.volume_preserving_toLp (Fin 4)
  rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding
    (fun x : E4 => ∏ k : Fin 4, f k (x k))]
  change (∫ x : Fin 4 → ℝ, ∏ k : Fin 4, f k (x k) ∂(Measure.pi fun _ : Fin 4 => volume)) = _
  exact integral_fintype_prod_eq_prod f

private lemma integral_exp_Ico_1d (k : ℤ) :
    (∫ t in Set.Ico (-1 / 4 : ℝ) (3 / 4),
      Complex.exp (2 * π * Complex.I * (k : ℂ) * (t : ℂ))) = if k = 0 then 1 else 0 := by
  rw [setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 3 / 4)]
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      ↓reduceIte]
    rw [Complex.real_smul, mul_one]; norm_num
  · simp only [hk, ↓reduceIte]
    let c : ℂ := 2 * π * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun t => c⁻¹ * Complex.exp (c * (t : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc (-1 / 4 : ℝ) (3 / 4),
        HasDerivAt F (Complex.exp (c * (t : ℂ))) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
        simpa only [mul_one] using h1.const_mul c
      have h3 : HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t := h2.cexp
      have h4 := h3.const_mul c⁻¹
      have hsimp : c⁻¹ * (Complex.exp (c * (t : ℂ)) * c) = Complex.exp (c * (t : ℂ)) := by
        rw [mul_comm (Complex.exp _) c, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      simpa only [F, hsimp] using h4
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume (-1 / 4) (3 / 4) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    change (∫ t in (-1 / 4 : ℝ)..(3 / 4), Complex.exp (c * (t : ℂ))) = 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    have hper : c * ((3 / 4 : ℝ) : ℂ) = c * ((-1 / 4 : ℝ) : ℂ) + (k : ℂ) * (2 * π * Complex.I) := by
      dsimp only [c]; push_cast; ring
    rw [hper, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]

private lemma integral_exp_Qshift (v : Fin 4 → ℤ) :
    (∫ x in Qshift, Complex.exp (2 * π * Complex.I * (⟪intVec v, x⟫_ℝ : ℂ))) =
      if v = 0 then 1 else 0 := by
  rw [← integral_indicator Qshift_measurable]
  let f : Fin 4 → ℝ → ℂ := fun k t =>
    (Set.Ico (-1 / 4 : ℝ) (3 / 4)).indicator
      (fun s => Complex.exp (2 * π * Complex.I * (v k : ℂ) * (s : ℂ))) t
  have hind : Qshift.indicator (fun x : E4 =>
        Complex.exp (2 * π * Complex.I * (⟪intVec v, x⟫_ℝ : ℂ))) =
      fun x : E4 => ∏ k : Fin 4, f k (x k) := by
    ext x
    by_cases hx : x ∈ Qshift
    · rw [Set.indicator_of_mem hx]
      have hprod : (∏ k : Fin 4, f k (x k)) =
          ∏ k : Fin 4, Complex.exp (2 * π * Complex.I * (v k : ℂ) * (x k : ℂ)) :=
        Finset.prod_congr rfl fun k _ => Set.indicator_of_mem (hx k) _
      rw [hprod, ← Complex.exp_sum]
      congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, intVec, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_intCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    · rw [Set.indicator_of_notMem hx]
      have hnot : ∃ k : Fin 4, x k ∉ Set.Ico (-1 / 4 : ℝ) (3 / 4) := by
        by_contra hall; push Not at hall; exact hx hall
      obtain ⟨k₀, hk₀⟩ := hnot
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (Set.indicator_of_notMem hk₀ _)
  rw [hind, e4_integral_prod_complex]
  have hterm : ∀ k : Fin 4, (∫ t : ℝ, f k t) = if v k = 0 then 1 else 0 := fun k => by
    dsimp only [f]
    rw [integral_indicator measurableSet_Ico]
    exact integral_exp_Ico_1d (v k)
  simp_rw [hterm]
  by_cases hv : v = 0
  · subst hv; simp
  · simp only [hv, ↓reduceIte]
    have hne : ∃ k : Fin 4, v k ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    obtain ⟨k₀, hk₀⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])

private lemma intVec_zero : intVec 0 = 0 := by
  ext i; simp [intVec]

private lemma volume_real_Qshift : volume.real Qshift = 1 := by
  have h1 := integral_exp_Qshift 0
  rw [intVec_zero] at h1
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, ↓reduceIte] at h1
  rw [setIntegral_const, Complex.real_smul, mul_one] at h1
  exact_mod_cast h1

private lemma SR_mul_exp_eq_tsum {X' : Config} (hinj : Function.Injective X'.pos)
    (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4) (R : ℝ) (hR : 0 < R) (zv : Fin 4 → ℤ) (x : E4) :
    (SR X' R x : ℂ) * Complex.exp (2 * π * Complex.I * (⟪intVec zv, x⟫_ℝ : ℂ)) =
    ∑' p : (Fin 4 → ℤ) × (Fin 4 → ℤ),
      ((cR X' R p.1 * cR X' R p.2 : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * (⟪intVec (p.2 - p.1 + zv), x⟫_ℝ : ℂ)) := by
  have hsc := summable_cR X' R hR
  have hnormSq : (SR X' R x : ℂ) = GR X' R x * starRingEnd ℂ (GR X' R x) := by
    unfold SR
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hnormSq, GR_eq_tsum_cR hinj hHalf]
  have hsum1 : Summable (fun z : Fin 4 → ℤ => (cR X' R z : ℂ) *
      Complex.exp (-2 * π * Complex.I * (⟪intVec z, x⟫_ℝ : ℂ))) := by
    refine Summable.of_norm (hsc.congr fun z => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cR_nonneg X' R z)]
    have hexp : (-2 * π * Complex.I * (⟪intVec z, x⟫_ℝ : ℂ)) =
        (((-2 * π * ⟪intVec z, x⟫_ℝ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hconj : starRingEnd ℂ (∑' z : Fin 4 → ℤ, (cR X' R z : ℂ) *
      Complex.exp (-2 * π * Complex.I * (⟪intVec z, x⟫_ℝ : ℂ))) =
      ∑' z : Fin 4 → ℤ, (cR X' R z : ℂ) *
        Complex.exp (2 * π * Complex.I * (⟪intVec z, x⟫_ℝ : ℂ)) := by
    rw [Complex.conj_tsum]
    refine tsum_congr fun z => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      neg_mul, mul_neg, neg_neg]
  have hsum2 : Summable (fun z : Fin 4 → ℤ => (cR X' R z : ℂ) *
      Complex.exp (2 * π * Complex.I * (⟪intVec z, x⟫_ℝ : ℂ))) := by
    refine Summable.of_norm (hsc.congr fun z => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cR_nonneg X' R z)]
    have hexp : (2 * π * Complex.I * (⟪intVec z, x⟫_ℝ : ℂ)) =
        (((2 * π * ⟪intVec z, x⟫_ℝ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hconj, tsum_mul_tsum_of_summable_norm hsum1.norm hsum2.norm, ← tsum_mul_right]
  refine tsum_congr fun p => ?_
  have hlin : ⟪intVec (p.2 - p.1 + zv), x⟫_ℝ =
      ⟪intVec p.2, x⟫_ℝ - ⟪intVec p.1, x⟫_ℝ + ⟪intVec zv, x⟫_ℝ := by
    have hvec : intVec (p.2 - p.1 + zv) = intVec p.2 - intVec p.1 + intVec zv := by
      ext i; simp [intVec]
    rw [hvec, inner_add_left, inner_sub_left]
  rw [hlin, Complex.ofReal_mul]
  have hexp_mul :
      Complex.exp (-2 * π * Complex.I * (⟪intVec p.1, x⟫_ℝ : ℂ)) *
      Complex.exp (2 * π * Complex.I * (⟪intVec p.2, x⟫_ℝ : ℂ)) *
      Complex.exp (2 * π * Complex.I * (⟪intVec zv, x⟫_ℝ : ℂ)) =
      Complex.exp (2 * π * Complex.I *
        ((⟪intVec p.2, x⟫_ℝ - ⟪intVec p.1, x⟫_ℝ + ⟪intVec zv, x⟫_ℝ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  calc ((cR X' R p.1 : ℂ) * Complex.exp (-2 * π * Complex.I * (⟪intVec p.1, x⟫_ℝ : ℂ)) *
        ((cR X' R p.2 : ℂ) * Complex.exp (2 * π * Complex.I * (⟪intVec p.2, x⟫_ℝ : ℂ)))) *
        Complex.exp (2 * π * Complex.I * (⟪intVec zv, x⟫_ℝ : ℂ))
      = (cR X' R p.1 : ℂ) * (cR X' R p.2 : ℂ) *
        (Complex.exp (-2 * π * Complex.I * (⟪intVec p.1, x⟫_ℝ : ℂ)) *
        Complex.exp (2 * π * Complex.I * (⟪intVec p.2, x⟫_ℝ : ℂ)) *
        Complex.exp (2 * π * Complex.I * (⟪intVec zv, x⟫_ℝ : ℂ))) := by ring
    _ = _ := by rw [hexp_mul]

private lemma parseval_Qshift_complex {X' : Config} (hinj : Function.Injective X'.pos)
    (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4) (R : ℝ) (hR : 0 < R) (zv : Fin 4 → ℤ) :
    (∫ x in Qshift, (SR X' R x : ℂ) *
        Complex.exp (2 * π * Complex.I * (⟪intVec zv, x⟫_ℝ : ℂ))) =
      ∑' z : Fin 4 → ℤ, ((cR X' R z * cR X' R (z + zv) : ℝ) : ℂ) := by
  have hsc := summable_cR X' R hR
  have hpair : Summable (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => cR X' R p.1 * cR X' R p.2) :=
    hsc.mul_of_nonneg hsc (cR_nonneg X' R) (cR_nonneg X' R)
  let μQ : Measure E4 := volume.restrict Qshift
  let F : ((Fin 4 → ℤ) × (Fin 4 → ℤ)) → E4 → ℂ := fun p x =>
    ((cR X' R p.1 * cR X' R p.2 : ℝ) : ℂ) *
      Complex.exp (2 * π * Complex.I * (⟪intVec (p.2 - p.1 + zv), x⟫_ℝ : ℂ))
  have hF_meas : ∀ p, AEStronglyMeasurable (F p) μQ := fun p => by
    have hcont : Continuous (F p) :=
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id))))
    exact hcont.aestronglyMeasurable
  have hF_norm : ∀ p (x : E4), ‖F p x‖ = cR X' R p.1 * cR X' R p.2 := fun p x => by
    dsimp only [F]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (cR_nonneg X' R p.1) (cR_nonneg X' R p.2))]
    have hexp : (2 * π * Complex.I * (⟪intVec (p.2 - p.1 + zv), x⟫_ℝ : ℂ)) =
        (((2 * π * ⟪intVec (p.2 - p.1 + zv), x⟫_ℝ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hvolQ : volume Qshift = 1 := by
    have hlt : volume Qshift ≠ ⊤ :=
      ((measure_mono Qshift_subset_closedBall).trans_lt measure_closedBall_lt_top).ne
    have hvr := volume_real_Qshift
    rw [Measure.real] at hvr
    rw [← ENNReal.ofReal_toReal hlt, hvr, ENNReal.ofReal_one]
  have hsum_lint : (∑' p, ∫⁻ x, ‖F p x‖ₑ ∂μQ) ≠ ⊤ := by
    have hterm : ∀ p, ∫⁻ x, ‖F p x‖ₑ ∂μQ = ENNReal.ofReal (cR X' R p.1 * cR X' R p.2) := fun p => by
      have heq : ∀ x, ‖F p x‖ₑ = ENNReal.ofReal (cR X' R p.1 * cR X' R p.2) := fun x => by
        rw [← eNorm_norm, hF_norm p x,
          Real.eNorm_eq_ofReal (mul_nonneg (cR_nonneg X' R p.1) (cR_nonneg X' R p.2))]
      simp_rw [heq]
      rw [lintegral_const, show μQ Set.univ = 1 by simp [μQ, hvolQ], mul_one]
    simp_rw [hterm]
    have hne : ENNReal.ofReal (∑' p : (Fin 4 → ℤ) × (Fin 4 → ℤ), cR X' R p.1 * cR X' R p.2) ≠ ⊤ :=
      ENNReal.ofReal_ne_top
    have hof := ENNReal.ofReal_tsum_of_nonneg
      (f := fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => cR X' R p.1 * cR X' R p.2)
      (fun p => mul_nonneg (cR_nonneg X' R p.1) (cR_nonneg X' R p.2)) hpair
    rw [← hof]
    exact hne
  have hint_eq : (∫ x in Qshift, (SR X' R x : ℂ) *
        Complex.exp (2 * π * Complex.I * (⟪intVec zv, x⟫_ℝ : ℂ))) =
      ∑' p : (Fin 4 → ℤ) × (Fin 4 → ℤ), ∫ x in Qshift, F p x := by
    rw [← integral_tsum hF_meas hsum_lint]
    exact integral_congr_ae (Eventually.of_forall (SR_mul_exp_eq_tsum hinj hHalf R hR zv))
  have hterm_int : ∀ p : (Fin 4 → ℤ) × (Fin 4 → ℤ),
      (∫ x in Qshift, F p x) =
        if p.2 = p.1 - zv then ((cR X' R p.1 * cR X' R p.2 : ℝ) : ℂ) else 0 := fun p => by
    dsimp only [F]
    rw [integral_const_mul, integral_exp_Qshift]
    have hiff : p.2 - p.1 + zv = 0 ↔ p.2 = p.1 - zv := by
      constructor
      · intro h; exact eq_sub_of_add_eq (sub_eq_zero.mp (by rw [← h]; abel))
      · intro h; rw [h]; abel
    simp only [hiff]
    split_ifs <;> simp
  rw [hint_eq]
  simp_rw [hterm_int]
  have hsum_pair : Summable (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) =>
      if p.2 = p.1 - zv then ((cR X' R p.1 * cR X' R p.2 : ℝ) : ℂ) else 0) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hpair
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (cR_nonneg X' R p.1) (cR_nonneg X' R p.2))]
    · rw [norm_zero]; exact mul_nonneg (cR_nonneg X' R p.1) (cR_nonneg X' R p.2)
  rw [hsum_pair.tsum_prod]
  have hinner : ∀ z : Fin 4 → ℤ,
      (∑' z' : Fin 4 → ℤ, if z' = z - zv then ((cR X' R z * cR X' R z' : ℝ) : ℂ) else 0) =
      ((cR X' R z * cR X' R (z - zv) : ℝ) : ℂ) := fun z => tsum_ite_eq (z - zv) _
  simp_rw [hinner]
  let e : (Fin 4 → ℤ) ≃ (Fin 4 → ℤ) := Equiv.addRight zv
  rw [← e.tsum_eq (fun z => ((cR X' R z * cR X' R (z - zv) : ℝ) : ℂ))]
  refine tsum_congr fun z => ?_
  simp only [e, Equiv.coe_addRight, add_sub_cancel_right]
  push_cast; ring

private lemma parseval_Qshift_cos {X' : Config} (hinj : Function.Injective X'.pos)
    (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4) (R : ℝ) (hR : 0 < R) (zv : Fin 4 → ℤ) :
    ∫ x in Qshift, SR X' R x * Real.cos (2 * π * ⟪intVec zv, x⟫_ℝ) =
      ∑' z : Fin 4 → ℤ, cR X' R z * cR X' R (z + zv) := by
  have hsc := summable_cR X' R hR
  have hre := congr_arg Complex.re (parseval_Qshift_complex hinj hHalf R hR zv)
  have hint_lhs : Integrable (fun x : E4 => (SR X' R x : ℂ) *
      Complex.exp (2 * π * Complex.I * (⟪intVec zv, x⟫_ℝ : ℂ))) (volume.restrict Qshift) := by
    have hcont : Continuous (fun x : E4 => (SR X' R x : ℂ) *
        Complex.exp (2 * π * Complex.I * (⟪intVec zv, x⟫_ℝ : ℂ))) :=
      (Complex.continuous_ofReal.comp (SR_continuous hinj hHalf R hR)).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E4) 2)).mono_set
      Qshift_subset_closedBall
  have hre_lhs : Complex.reCLM (∫ x in Qshift, (SR X' R x : ℂ) *
        Complex.exp (2 * π * Complex.I * (⟪intVec zv, x⟫_ℝ : ℂ))) =
      ∫ x in Qshift, SR X' R x * Real.cos (2 * π * ⟪intVec zv, x⟫_ℝ) := by
    rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_lhs]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ((SR X' R x : ℂ) * Complex.exp (2 * π * Complex.I * (⟪intVec zv, x⟫_ℝ : ℂ))).re = _
    have hexp : (2 * π * Complex.I * (⟪intVec zv, x⟫_ℝ : ℂ)) =
        (((2 * π * ⟪intVec zv, x⟫_ℝ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have hsum_rhs : Summable (fun z : Fin 4 → ℤ => cR X' R z * cR X' R (z + zv)) := by
    have hbd : ∃ M : ℝ, ∀ z, cR X' R z ≤ M :=
      ⟨∑' y, cR X' R y, fun z => hsc.le_tsum z (fun _ _ => cR_nonneg X' R _)⟩
    obtain ⟨M, hM⟩ := hbd
    refine Summable.of_nonneg_of_le (fun z => mul_nonneg (cR_nonneg X' R _) (cR_nonneg X' R _))
      (fun z => mul_le_mul_of_nonneg_left (hM (z + zv)) (cR_nonneg X' R z))
      (hsc.mul_right M)
  have hre_rhs : (∑' z : Fin 4 → ℤ, ((cR X' R z * cR X' R (z + zv) : ℝ) : ℂ)).re =
      ∑' z : Fin 4 → ℤ, cR X' R z * cR X' R (z + zv) := by
    rw [Complex.re_tsum (Complex.summable_ofReal.mpr hsum_rhs)]
    simp
  rw [← hre_lhs, ← hre_rhs]
  exact hre

private lemma integral_SR_Qshift {X' : Config} (hinj : Function.Injective X'.pos)
    (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4) (hGap : X'.UnitGap)
    (R : ℝ) (hR : 1 ≤ R) :
    ∫ x in Qshift, SR X' R x = (R ^ 4 / 2) * I₂ := by
  have hRpos : 0 < R := by linarith
  have h0 := parseval_Qshift_cos hinj hHalf R hRpos 0
  rw [intVec_zero] at h0
  simp only [inner_zero_left, mul_zero, Real.cos_zero, mul_one, add_zero] at h0
  have hsq : (∑' z : Fin 4 → ℤ, cR X' R z * cR X' R z) =
      ∑' i : X'.Site, wR R (X'.pos i) ^ 2 := by
    rw [tsum_site_eq_tsum_int hinj hHalf (F := fun u => wR R u ^ 2)]
    refine tsum_congr fun z => ?_
    unfold cR ind
    split_ifs <;> ring
  rw [h0, hsq, (hasSum_wR_sq hGap R hR).tsum_eq]

private lemma integral_SR_FTwoShell_ge {X' : Config} (hTwo : TwoShellLemmaStmt)
    (hinj : Function.Injective X'.pos) (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4)
    (hGap : X'.UnitGap) (R : ℝ) (hR : 1 ≤ R) :
    (R ^ 4 / 2) * I₂ ≤ ∫ x in Qshift, SR X' R x * FTwoShell x := by
  have hRpos : 0 < R := by linarith
  have hSR_cont := SR_continuous hinj hHalf R hRpos
  have hcos_int : ∀ z : Fin 4 → ℤ,
      IntegrableOn (fun x => SR X' R x * Real.cos (2 * π * ⟪intVec z, x⟫_ℝ)) Qshift volume := fun z =>
    integrableOn_Qshift_of_continuous
      (hSR_cont.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))))
  have hfin_int : ∀ s : Finset (Fin 4 → ℤ),
      IntegrableOn (fun x => ∑ z ∈ s, SR X' R x * Real.cos (2 * π * ⟪intVec z, x⟫_ℝ)) Qshift volume := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hcos_int a).add ih
  have hfin_sum : ∀ s : Finset (Fin 4 → ℤ),
      ∫ x in Qshift, (∑ z ∈ s, SR X' R x * Real.cos (2 * π * ⟪intVec z, x⟫_ℝ)) =
      ∑ z ∈ s, ∫ x in Qshift, SR X' R x * Real.cos (2 * π * ⟪intVec z, x⟫_ℝ) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hcos_int a) (hfin_int t), ih]
  have hpt : ∀ x : E4, SR X' R x * FTwoShell x =
      (SR X' R x + (1 / 2 : ℝ) * ∑ z ∈ d4Shell2Int, SR X' R x * Real.cos (2 * π * ⟪intVec z, x⟫_ℝ)) +
      (1 / 8 : ℝ) * ∑ z ∈ d4Shell4Int, SR X' R x * Real.cos (2 * π * ⟪intVec z, x⟫_ℝ) := fun x => by
    have h2 : SR X' R x * ((1 / 2 : ℝ) * ∑ z ∈ d4Shell2Int, Real.cos (2 * π * ⟪intVec z, x⟫_ℝ)) =
        (1 / 2 : ℝ) * ∑ z ∈ d4Shell2Int, SR X' R x * Real.cos (2 * π * ⟪intVec z, x⟫_ℝ) := by
      rw [mul_left_comm, Finset.mul_sum]
    have h4 : SR X' R x * ((1 / 8 : ℝ) * ∑ z ∈ d4Shell4Int, Real.cos (2 * π * ⟪intVec z, x⟫_ℝ)) =
        (1 / 8 : ℝ) * ∑ z ∈ d4Shell4Int, SR X' R x * Real.cos (2 * π * ⟪intVec z, x⟫_ℝ) := by
      rw [mul_left_comm, Finset.mul_sum]
    rw [FTwoShell_eq_cos_sum hTwo, mul_add, mul_add, mul_one, h2, h4]
  simp_rw [hpt]
  have hSR_int : IntegrableOn (SR X' R) Qshift volume := integrableOn_Qshift_of_continuous hSR_cont
  have hs2 : IntegrableOn (fun x => (1 / 2 : ℝ) * ∑ z ∈ d4Shell2Int,
      SR X' R x * Real.cos (2 * π * ⟪intVec z, x⟫_ℝ)) Qshift volume :=
    (hfin_int d4Shell2Int).const_mul _
  have hs4 : IntegrableOn (fun x => (1 / 8 : ℝ) * ∑ z ∈ d4Shell4Int,
      SR X' R x * Real.cos (2 * π * ⟪intVec z, x⟫_ℝ)) Qshift volume :=
    (hfin_int d4Shell4Int).const_mul _
  have h12 : IntegrableOn (fun x => SR X' R x + (1 / 2 : ℝ) * ∑ z ∈ d4Shell2Int,
      SR X' R x * Real.cos (2 * π * ⟪intVec z, x⟫_ℝ)) Qshift volume := hSR_int.add hs2
  rw [integral_add h12 hs4, integral_add hSR_int hs2,
      integral_const_mul, integral_const_mul, hfin_sum, hfin_sum,
      integral_SR_Qshift hinj hHalf hGap R hR]
  have hnn : ∀ z : Fin 4 → ℤ, 0 ≤ ∫ x in Qshift, SR X' R x * Real.cos (2 * π * ⟪intVec z, x⟫_ℝ) := fun z => by
    rw [parseval_Qshift_cos hinj hHalf R hRpos z]
    exact tsum_nonneg fun y => mul_nonneg (cR_nonneg X' R _) (cR_nonneg X' R _)
  have hnn2 : 0 ≤ ∑ z ∈ d4Shell2Int, ∫ x in Qshift, SR X' R x * Real.cos (2 * π * ⟪intVec z, x⟫_ℝ) :=
    Finset.sum_nonneg fun z _ => hnn z
  have hnn4 : 0 ≤ ∑ z ∈ d4Shell4Int, ∫ x in Qshift, SR X' R x * Real.cos (2 * π * ⟪intVec z, x⟫_ℝ) :=
    Finset.sum_nonneg fun z _ => hnn z
  linarith

private lemma integral_SR_FTwoShell_KR_nonneg {X' : Config} (hTwo : TwoShellLemmaStmt)
    (hinj : Function.Injective X'.pos) (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4)
    (hGap : X'.UnitGap) (R : ℝ) (hR : 4 ≤ R) :
    0 ≤ ∫ x in KR R, SR X' R x * FTwoShell x := by
  have hRpos : 0 < R := by linarith
  have hge := integral_SR_FTwoShell_ge hTwo hinj hHalf hGap R (by linarith)
  rw [integral_Qshift_split hinj hHalf hGap R hR FTwoShell_continuous] at hge
  have hUR_le : ∫ x in UR R, SR X' R x * FTwoShell x ≤ (R ^ 4 / 2) * I₂ := by
    have hSR_int : IntegrableOn (SR X' R) (UR R) volume :=
      (integrableOn_Qshift_of_continuous (SR_continuous hinj hHalf R hRpos)).mono_set (UR_subset_Qshift hR)
    have hF_int : IntegrableOn (fun x => SR X' R x * FTwoShell x) (UR R) volume :=
      (integrableOn_Qshift_of_continuous ((SR_continuous hinj hHalf R hRpos).mul FTwoShell_continuous)).mono_set
        (UR_subset_Qshift hR)
    calc ∫ x in UR R, SR X' R x * FTwoShell x
        ≤ ∫ x in UR R, (16 : ℝ) * SR X' R x := by
          refine setIntegral_mono_on hF_int (hSR_int.const_mul 16) (UR_measurable R) fun x _ => ?_
          have hle : FTwoShell x ≤ 16 := (abs_le.mp (FTwoShell_abs_le x)).2
          have hnn : 0 ≤ SR X' R x := sq_nonneg _
          nlinarith
      _ = 16 * ∫ x in UR R, SR X' R x := integral_const_mul _ _
      _ = 16 * ((R ^ 4 / 32) * I₂) := by rw [integral_SR_UR hinj hHalf hGap R hR]
      _ = (R ^ 4 / 2) * I₂ := by ring
  linarith

private lemma parseval_Qshift_diff_sq {X' : Config} (hinj : Function.Injective X'.pos)
    (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4) (R : ℝ) (hR : 0 < R) (zv : Fin 4 → ℤ) :
    ∫ x in Qshift, SR X' R x * (1 - Real.cos (2 * π * ⟪intVec zv, x⟫_ℝ)) =
      (1 / 2 : ℝ) * ∑' z : Fin 4 → ℤ, (cR X' R z - cR X' R (z + zv)) ^ 2 := by
  have hSR_cont := SR_continuous hinj hHalf R hR
  have hSR_int : IntegrableOn (SR X' R) Qshift volume := integrableOn_Qshift_of_continuous hSR_cont
  have hcos_int : IntegrableOn (fun x : E4 => SR X' R x * Real.cos (2 * π * ⟪intVec zv, x⟫_ℝ))
      Qshift volume :=
    integrableOn_Qshift_of_continuous
      (hSR_cont.mul (Real.continuous_cos.comp
        (continuous_const.mul (continuous_const.inner continuous_id))))
  have hpt : (fun x => SR X' R x * (1 - Real.cos (2 * π * ⟪intVec zv, x⟫_ℝ))) =
      fun x => SR X' R x - SR X' R x * Real.cos (2 * π * ⟪intVec zv, x⟫_ℝ) := by
    ext x; ring
  rw [hpt, integral_sub hSR_int hcos_int]
  have h0 := parseval_Qshift_cos hinj hHalf R hR 0
  rw [intVec_zero] at h0
  simp only [inner_zero_left, mul_zero, Real.cos_zero, mul_one, add_zero] at h0
  rw [h0, parseval_Qshift_cos hinj hHalf R hR zv]
  have hsc := summable_cR X' R hR
  have hbd : ∃ M : ℝ, ∀ z, cR X' R z ≤ M :=
    ⟨∑' y, cR X' R y, fun z => hsc.le_tsum z (fun _ _ => cR_nonneg X' R _)⟩
  obtain ⟨M, hM⟩ := hbd
  have hsq_sum : Summable (fun z : Fin 4 → ℤ => cR X' R z * cR X' R z) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg (cR_nonneg X' R z) (cR_nonneg X' R z))
      (fun z => mul_le_mul_of_nonneg_left (hM z) (cR_nonneg X' R z)) (hsc.mul_right M)
  have hshift_sum : Summable (fun z : Fin 4 → ℤ => cR X' R (z + zv) * cR X' R (z + zv)) :=
    (Equiv.addRight zv).summable_iff.mpr hsq_sum
  have hcross_sum : Summable (fun z : Fin 4 → ℤ => cR X' R z * cR X' R (z + zv)) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg (cR_nonneg X' R _) (cR_nonneg X' R _))
      (fun z => mul_le_mul_of_nonneg_left (hM (z + zv)) (cR_nonneg X' R z)) (hsc.mul_right M)
  have hexpand : (fun z : Fin 4 → ℤ => (cR X' R z - cR X' R (z + zv)) ^ 2) =
      fun z => (cR X' R z * cR X' R z + cR X' R (z + zv) * cR X' R (z + zv)) -
        2 * (cR X' R z * cR X' R (z + zv)) := by
    ext z; ring
  have hsh : (∑' z : Fin 4 → ℤ, cR X' R (z + zv) * cR X' R (z + zv)) =
      ∑' z : Fin 4 → ℤ, cR X' R z * cR X' R z :=
    (Equiv.addRight zv).tsum_eq (fun z => cR X' R z * cR X' R z)
  rw [hexpand, Summable.tsum_sub (hsq_sum.add hshift_sum) (hcross_sum.mul_left 2),
      Summable.tsum_add hsq_sum hshift_sum, tsum_mul_left, hsh]
  ring

/-! ### Step 4: Two-Shell Lemma compactness squeeze (`R → ∞`) -/

private lemma QshiftCl_isCompact : IsCompact QshiftCl := by
  have heq : QshiftCl = (WithLp.toLp 2 : (Fin 4 → ℝ) → E4) ''
      (Set.univ.pi fun _ : Fin 4 => Set.Icc (-1 / 4 : ℝ) (3 / 4)) := by
    ext x
    simp only [QshiftCl, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const]
    constructor
    · intro hx; exact ⟨fun i => x i, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  rw [heq]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image
    (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ))

private def Kcl (δ : ℝ) : Set E4 :=
  {x ∈ QshiftCl | ∀ p ∈ P4, δ ≤ ‖x - p‖}

private lemma Kcl_isCompact (δ : ℝ) : IsCompact (Kcl δ) := by
  have hclosed : IsClosed {x : E4 | ∀ p ∈ P4, δ ≤ ‖x - p‖} := by
    have heq : {x : E4 | ∀ p ∈ P4, δ ≤ ‖x - p‖} =
        ⋂ p : P4, {x : E4 | δ ≤ ‖x - (p : E4)‖} := by ext x; simp
    rw [heq]
    exact isClosed_iInter fun p =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  exact QshiftCl_isCompact.inter_right hclosed

private lemma KR_subset_Kcl (R : ℝ) : KR R ⊆ Kcl (1 / 2 - 1 / (8 * R)) := fun _x hx =>
  ⟨fun i => ⟨(hx.1 i).1, (hx.1 i).2.le⟩, hx.2⟩

private lemma squeeze_FTwoShell_upper (hTwo : TwoShellLemmaStmt) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Kcl (1 / 2 - δ), FTwoShell x ≤ η := by
  by_contra hall; push Not at hall
  have hex : ∀ n : ℕ, ∃ x ∈ Kcl (1 / 2 - 1 / ((n : ℝ) + 1)), η < FTwoShell x := fun n =>
    hall (1 / ((n : ℝ) + 1)) (by positivity)
  choose x hxK hxF using hex
  obtain ⟨x₀, hx₀Q, s, hs_mono, ht⟩ := QshiftCl_isCompact.tendsto_subseq (fun n => (hxK n).1)
  have hfar : ∀ p ∈ P4, (1 / 4 : ℝ) ≤ ‖x₀ - p‖ ^ 2 := by
    intro p hp
    have hlim : Tendsto (fun k => ‖x (s k) - p‖) atTop (𝓝 ‖x₀ - p‖) :=
      ((continuous_id.sub continuous_const).norm.tendsto x₀).comp ht
    have hlo : Tendsto (fun k : ℕ => (1 / 2 : ℝ) - 1 / ((s k : ℝ) + 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((s k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hs_mono.tendsto_atTop
      simpa only [sub_zero] using tendsto_const_nhds.sub h1
    have hge : 1 / 2 ≤ ‖x₀ - p‖ :=
      le_of_tendsto_of_tendsto hlo hlim (Eventually.of_forall fun k => (hxK (s k)).2 p hp)
    nlinarith
  have hle0 : FTwoShell x₀ ≤ 0 := (hTwo.2.2 x₀ hfar).1
  have hgeη : η ≤ FTwoShell x₀ :=
    ge_of_tendsto ((FTwoShell_continuous.tendsto x₀).comp ht)
      (Eventually.of_forall fun k => (hxF (s k)).le)
  linarith

private lemma squeeze_FTwoShell_neg_of_hv_ge (hTwo : TwoShellLemmaStmt)
    {zv : Fin 4 → ℤ} (hev : Even (∑ i : Fin 4, zv i)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ m δ : ℝ, 0 < m ∧ 0 < δ ∧
      ∀ x ∈ Kcl (1 / 2 - δ),
        2 * ε' ≤ 1 - Real.cos (2 * π * ⟪intVec (2 • zv), x⟫_ℝ) → FTwoShell x ≤ -m := by
  let hv : E4 → ℝ := fun x => 1 - Real.cos (2 * π * ⟪intVec (2 • zv), x⟫_ℝ)
  have hv_cont : Continuous hv :=
    continuous_const.sub (Real.continuous_cos.comp
      (continuous_const.mul (continuous_const.inner continuous_id)))
  let C : Set E4 := Kcl (1 / 2) ∩ {x : E4 | ε' ≤ hv x}
  have hC_cpt : IsCompact C :=
    (Kcl_isCompact (1 / 2)).inter_right (isClosed_le continuous_const hv_cont)
  have hC_neg : ∀ x ∈ C, FTwoShell x < 0 := by
    intro x ⟨hxK, hxhv⟩
    have hfar : ∀ p ∈ P4, (1 / 4 : ℝ) ≤ ‖x - p‖ ^ 2 := fun p hp => by
      have := hxK.2 p hp; nlinarith
    have hle0 := (hTwo.2.2 x hfar).1
    refine lt_of_le_of_ne hle0 fun h0 => ?_
    have h2P : (2 : ℝ) • x ∈ P4 := ((hTwo.2.2 x hfar).2.mp h0).1
    obtain ⟨m, hm⟩ := inner_intVec_P4_int hev h2P
    have hinner : ⟪intVec (2 • zv), x⟫_ℝ = (m : ℝ) := by
      have h2z : intVec (2 • zv) = (2 : ℝ) • intVec zv := by
        ext i; simp [intVec]
      rw [h2z, real_inner_smul_left, ← real_inner_smul_right, hm]
    have hhv0 : hv x = 0 := by
      dsimp only [hv]
      rw [hinner]
      have hcos : Real.cos (2 * π * (m : ℝ)) = 1 := by
        simpa [mul_comm, mul_assoc] using Real.cos_int_mul_two_pi m
      linarith
    change ε' ≤ hv x at hxhv
    linarith
  have hex_m : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ C, FTwoShell x ≤ -2 * m := by
    by_cases hne : C.Nonempty
    · obtain ⟨x₁, hx₁C, hx₁max⟩ := hC_cpt.exists_isMaxOn hne FTwoShell_continuous.continuousOn
      have hlt0 : FTwoShell x₁ < 0 := hC_neg x₁ hx₁C
      refine ⟨-FTwoShell x₁ / 2, by linarith, fun x hx => ?_⟩
      have hle : FTwoShell x ≤ FTwoShell x₁ := hx₁max hx
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun x hx => by rw [hne] at hx; exact hx.elim⟩
  obtain ⟨m, hm_pos, hm_bd⟩ := hex_m
  refine ⟨m, ?_⟩
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Kcl (1 / 2 - δ), 2 * ε' ≤ hv x → FTwoShell x ≤ -m := by
    by_contra hall; push Not at hall
    have hex : ∀ n : ℕ, ∃ x ∈ Kcl (1 / 2 - 1 / ((n : ℝ) + 1)),
        2 * ε' ≤ hv x ∧ -m < FTwoShell x := fun n =>
      hall (1 / ((n : ℝ) + 1)) (by positivity)
    choose x hxK hxhv hxF using hex
    obtain ⟨x₀, hx₀Q, s, hs_mono, ht⟩ := QshiftCl_isCompact.tendsto_subseq (fun n => (hxK n).1)
    have hx₀K : x₀ ∈ Kcl (1 / 2) := by
      refine ⟨hx₀Q, fun p hp => ?_⟩
      have hlim : Tendsto (fun k => ‖x (s k) - p‖) atTop (𝓝 ‖x₀ - p‖) :=
        ((continuous_id.sub continuous_const).norm.tendsto x₀).comp ht
      have hlo : Tendsto (fun k : ℕ => (1 / 2 : ℝ) - 1 / ((s k : ℝ) + 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((s k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hs_mono.tendsto_atTop
        simpa only [sub_zero] using tendsto_const_nhds.sub h1
      exact le_of_tendsto_of_tendsto hlo hlim (Eventually.of_forall fun k => (hxK (s k)).2 p hp)
    have hx₀hv : 2 * ε' ≤ hv x₀ :=
      ge_of_tendsto ((hv_cont.tendsto x₀).comp ht) (Eventually.of_forall fun k => hxhv (s k))
    have hx₀C : x₀ ∈ C := ⟨hx₀K, show ε' ≤ hv x₀ by linarith⟩
    have hle : FTwoShell x₀ ≤ -2 * m := hm_bd x₀ hx₀C
    have hge : -m ≤ FTwoShell x₀ :=
      ge_of_tendsto ((FTwoShell_continuous.tendsto x₀).comp ht)
        (Eventually.of_forall fun k => (hxF (s k)).le)
    linarith
  obtain ⟨δ, hδ_pos, hδ_bd⟩ := hδ_ex
  exact ⟨δ, hm_pos, hδ_pos, hδ_bd⟩

private lemma parseval_diff_sq_eventually_small {X' : Config} (hTwo : TwoShellLemmaStmt)
    (hinj : Function.Injective X'.pos) (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4)
    (hGap : X'.UnitGap) {zv : Fin 4 → ℤ} (hev : Even (∑ i : Fin 4, zv i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 4 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∑' z : Fin 4 → ℤ, (cR X' R z - cR X' R (z + 2 • zv)) ^ 2 ≤ ε * R ^ 4 * I₂ := by
  let hv : E4 → ℝ := fun x => 1 - Real.cos (2 * π * ⟪intVec (2 • zv), x⟫_ℝ)
  have hv_cont : Continuous hv :=
    continuous_const.sub (Real.continuous_cos.comp
      (continuous_const.mul (continuous_const.inner continuous_id)))
  have hv_le2 : ∀ x : E4, hv x ≤ 2 := fun x => by
    dsimp only [hv]; linarith [Real.neg_one_le_cos (2 * π * ⟪intVec (2 • zv), x⟫_ℝ)]
  have hv_zero_P4 : ∀ p ∈ P4, hv p = 0 := fun p hp => by
    dsimp only [hv]
    obtain ⟨m, hm⟩ := inner_intVec_P4_int hev hp
    have h2 : ⟪intVec (2 • zv), p⟫_ℝ = ((2 * m : ℤ) : ℝ) := by
      have h2z : intVec (2 • zv) = (2 : ℝ) • intVec zv := by ext i; simp [intVec]
      rw [h2z, real_inner_smul_left, hm]; push_cast; ring
    rw [h2]
    have hcos : Real.cos (2 * π * ((2 * m : ℤ) : ℝ)) = 1 := by
      simpa [mul_comm, mul_assoc] using Real.cos_int_mul_two_pi (2 * m)
    linarith
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨m, δ₂, hm_pos, hδ₂_pos, hB⟩ := squeeze_FTwoShell_neg_of_hv_ge hTwo hev hε4
  let η : ℝ := min (m / 2) (ε * m / 8)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hA⟩ := squeeze_FTwoShell_upper hTwo hη_pos
  have h0P : (0 : E4) ∈ P4 := Or.inl ⟨fun _ => 0, fun _ => by simp⟩
  have hnear0 : ∀ᶠ x in 𝓝 (0 : E4), hv x < ε / 4 :=
    (hv_cont.tendsto 0).eventually (gt_mem_nhds (by rw [hv_zero_P4 0 h0P]; exact hε4))
  have hnear1 : ∀ᶠ x in 𝓝 p1, hv x < ε / 4 :=
    (hv_cont.tendsto p1).eventually (gt_mem_nhds (by rw [hv_zero_P4 p1 p1_mem_P4]; exact hε4))
  obtain ⟨δ₃₀, hδ₃₀_pos, hC0⟩ := Metric.eventually_nhds_iff.mp hnear0
  obtain ⟨δ₃₁, hδ₃₁_pos, hC1⟩ := Metric.eventually_nhds_iff.mp hnear1
  let δ : ℝ := min δ₁ (min δ₂ (min δ₃₀ δ₃₁))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos (lt_min hδ₃₀_pos hδ₃₁_pos))
  refine ⟨max 4 (1 / (8 * δ)), le_max_left _ _, fun R hR => ?_⟩
  have hR4 : 4 ≤ R := (le_max_left _ _).trans hR
  have hRpos : 0 < R := by linarith
  have hr_le_δ : 1 / (8 * R) ≤ δ := by
    have hRδ : 1 / (8 * δ) ≤ R := (le_max_right _ _).trans hR
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ (by positivity)).mp hRδ
    linarith
  have hr_le_δ1 : 1 / (8 * R) ≤ δ₁ := hr_le_δ.trans (min_le_left _ _)
  have hr_le_δ2 : 1 / (8 * R) ≤ δ₂ := hr_le_δ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_le_δ30 : 1 / (8 * R) ≤ δ₃₀ :=
    hr_le_δ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_le_δ31 : 1 / (8 * R) ≤ δ₃₁ :=
    hr_le_δ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let MR : ℝ := (R ^ 4 / 2) * I₂
  have hMR_pos : 0 < MR := by dsimp only [MR]; have := I₂_pos; positivity
  have hSR_cont := SR_continuous hinj hHalf R hRpos
  have hSR_nn : ∀ x : E4, 0 ≤ SR X' R x := fun x => sq_nonneg _
  -- Step 4a: Bound on UR R
  have hUR_bd : ∫ x in UR R, SR X' R x * hv x ≤ (ε / 4) * MR := by
    have hint_lh : IntegrableOn (fun x => SR X' R x * hv x) (UR R) volume :=
      (integrableOn_Qshift_of_continuous (hSR_cont.mul hv_cont)).mono_set (UR_subset_Qshift hR4)
    have hint_rh : IntegrableOn (fun x => (ε / 4) * SR X' R x) (UR R) volume :=
      ((integrableOn_Qshift_of_continuous hSR_cont).mono_set (UR_subset_Qshift hR4)).const_mul _
    calc ∫ x in UR R, SR X' R x * hv x
        ≤ ∫ x in UR R, (ε / 4) * SR X' R x := by
          refine setIntegral_mono_on hint_lh hint_rh (UR_measurable R) fun x hx => ?_
          have hhv : hv x ≤ ε / 4 := by
            rcases hx with hx0 | hx1
            · rw [Metric.mem_ball] at hx0
              exact (hC0 (hx0.trans_le hr_le_δ30)).le
            · rw [Metric.mem_ball] at hx1
              exact (hC1 (hx1.trans_le hr_le_δ31)).le
          nlinarith [hSR_nn x]
      _ = (ε / 4) * ∫ x in UR R, SR X' R x := integral_const_mul _ _
      _ = (ε / 4) * ((R ^ 4 / 32) * I₂) := by rw [integral_SR_UR hinj hHalf hGap R hR4]
      _ ≤ (ε / 4) * MR := by
          apply mul_le_mul_of_nonneg_left _ hε4.le
          dsimp only [MR]; have := I₂_pos; have := pow_pos hRpos 4; nlinarith
  -- Step 4b: Bound on KR R
  have hKR_bd : ∫ x in KR R, SR X' R x * hv x ≤ (3 * ε / 4) * MR := by
    have hK_sub1 : KR R ⊆ Kcl (1 / 2 - δ₁) := fun x hx =>
      ⟨(KR_subset_Kcl R hx).1, fun p hp => by linarith [hx.2 p hp]⟩
    have hK_sub2 : KR R ⊆ Kcl (1 / 2 - δ₂) := fun x hx =>
      ⟨(KR_subset_Kcl R hx).1, fun p hp => by linarith [hx.2 p hp]⟩
    have hpt_K : ∀ x ∈ KR R, hv x ≤ ε / 2 + (2 / m) * (η - FTwoShell x) := fun x hx => by
      by_cases hlt : hv x < 2 * (ε / 4)
      · have hF_le : FTwoShell x ≤ η := hA x (hK_sub1 hx)
        have hnn : 0 ≤ (2 / m) * (η - FTwoShell x) := mul_nonneg (by positivity) (by linarith)
        linarith
      · have hge : 2 * (ε / 4) ≤ hv x := le_of_not_gt hlt
        have hF_neg : FTwoShell x ≤ -m := hB x (hK_sub2 hx) hge
        have h1 : m ≤ η - FTwoShell x := by linarith
        have h2 : (2 : ℝ) ≤ (2 / m) * (η - FTwoShell x) := by
          have : (2 / m) * m = 2 := by field_simp [hm_pos.ne']
          nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / m by positivity)]
        linarith [hv_le2 x]
    have hint_lh : IntegrableOn (fun x => SR X' R x * hv x) (KR R) volume :=
      (integrableOn_Qshift_of_continuous (hSR_cont.mul hv_cont)).mono_set (fun _ h => h.1)
    have hint_SR_K : IntegrableOn (SR X' R) (KR R) volume :=
      (integrableOn_Qshift_of_continuous hSR_cont).mono_set (fun _ h => h.1)
    have hint_SRF_K : IntegrableOn (fun x => SR X' R x * FTwoShell x) (KR R) volume :=
      (integrableOn_Qshift_of_continuous (hSR_cont.mul FTwoShell_continuous)).mono_set (fun _ h => h.1)
    have hint_rh : IntegrableOn
        (fun x => (ε / 2 + (2 / m) * η) * SR X' R x - (2 / m) * (SR X' R x * FTwoShell x))
        (KR R) volume :=
      (hint_SR_K.const_mul _).sub (hint_SRF_K.const_mul _)
    have hSR_K_le : ∫ x in KR R, SR X' R x ≤ MR := by
      have hsubK : KR R ⊆ Qshift := fun _ h => h.1
      have hle := setIntegral_mono_set (integrableOn_Qshift_of_continuous hSR_cont)
        (Eventually.of_forall hSR_nn) (Eventually.of_forall fun _ h => hsubK h)
      rw [integral_SR_Qshift hinj hHalf hGap R (by linarith)] at hle
      exact hle
    have hSRF_K_nn : 0 ≤ ∫ x in KR R, SR X' R x * FTwoShell x :=
      integral_SR_FTwoShell_KR_nonneg hTwo hinj hHalf hGap R hR4
    calc ∫ x in KR R, SR X' R x * hv x
        ≤ ∫ x in KR R, ((ε / 2 + (2 / m) * η) * SR X' R x - (2 / m) * (SR X' R x * FTwoShell x)) := by
          refine setIntegral_mono_on hint_lh hint_rh (KR_measurable R) fun x hx => ?_
          have := hpt_K x hx
          nlinarith [hSR_nn x]
      _ = (ε / 2 + (2 / m) * η) * (∫ x in KR R, SR X' R x) -
          (2 / m) * (∫ x in KR R, SR X' R x * FTwoShell x) := by
          rw [integral_sub (hint_SR_K.const_mul _) (hint_SRF_K.const_mul _),
              integral_const_mul, integral_const_mul]
      _ ≤ (ε / 2 + (2 / m) * η) * MR := by
          have hcoef : 0 ≤ ε / 2 + (2 / m) * η := by positivity
          have hsub_nn : 0 ≤ (2 / m) * (∫ x in KR R, SR X' R x * FTwoShell x) :=
            mul_nonneg (by positivity) hSRF_K_nn
          nlinarith
      _ ≤ (3 * ε / 4) * MR := by
          have hη_le : η ≤ ε * m / 8 := min_le_right _ _
          have h2mη : (2 / m) * η ≤ ε / 4 := by
            calc (2 / m) * η ≤ (2 / m) * (ε * m / 8) := mul_le_mul_of_nonneg_left hη_le (by positivity)
              _ = ε / 4 := by field_simp [hm_pos.ne']; ring
          nlinarith
  -- Step 4c: Combine UR + KR and use Parseval
  have hQ_bd : ∫ x in Qshift, SR X' R x * hv x ≤ ε * MR := by
    rw [integral_Qshift_split hinj hHalf hGap R hR4 hv_cont]
    linarith
  rw [parseval_Qshift_diff_sq hinj hHalf R hRpos (2 • zv)] at hQ_bd
  dsimp only [MR] at hQ_bd
  linarith

/-! ### Step 5: MVT shift bounds, finite-window pigeonhole, vague limit `Y`, and `Y.IsD4Translate` -/

private lemma tsum_int_inv_one_add_div_sq :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ R : ℝ, 1 ≤ R →
      ∑' n : ℤ, (1 : ℝ) / (1 + |(n : ℝ)| / R) ^ 2 ≤ C1 * R := by
  have hnat : Summable (fun k : ℕ => (1 : ℝ) / (1 + (k : ℝ)) ^ 2) := by
    have hs : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) := by
      simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    exact ((summable_nat_add_iff 1 (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2)).mpr hs).congr
      fun k => by simp only [Nat.cast_add, Nat.cast_one, add_comm]
  let Snat : ℝ := ∑' k : ℕ, (1 : ℝ) / (1 + (k : ℝ)) ^ 2
  have hSnat_pos : 0 < Snat :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1 : ℝ) / (1 + (0 : ℕ)) ^ 2)
      (hnat.le_tsum 0 fun _ _ => by positivity)
  refine ⟨4 * Snat, by positivity, fun R hR => ?_⟩
  have hRpos : 0 < R := by linarith
  let M : ℕ := Nat.ceil R
  have hM_ge : R ≤ (M : ℝ) := Nat.le_ceil R
  have hM_pos : 0 < M := Nat.ceil_pos.mpr hRpos
  have hM_le : (M : ℝ) ≤ 2 * R := by
    have hlt : (M : ℝ) < R + 1 := Nat.ceil_lt_add_one hRpos.le
    linarith
  have hsum_nat : Summable (fun k : ℕ => (1 : ℝ) / (1 + (k : ℝ) / R) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      (hnat.mul_left (R ^ 2))
    have h1 : (1 + (k : ℝ)) ≤ R * (1 + (k : ℝ) / R) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hRpos.ne']; linarith
    have h2 : (1 + (k : ℝ)) ^ 2 ≤ R ^ 2 * (1 + (k : ℝ) / R) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hnat_bd : ∑' n : ℕ, (1 : ℝ) / (1 + (n : ℝ) / R) ^ 2 ≤ 2 * Snat * R := by
    let e : ℕ × Fin M ≃ ℕ :=
      { toFun := fun p => p.1 * M + p.2.1
        invFun := fun n => (n / M, ⟨n % M, Nat.mod_lt n hM_pos⟩)
        left_inv := fun ⟨k, ⟨r, hr⟩⟩ => by
          ext
          · change (k * M + r) / M = k
            rw [mul_comm k M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hr, add_zero]
          · change (k * M + r) % M = r
            rw [mul_comm k M, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        right_inv := fun n => by simp [mul_comm, Nat.div_add_mod] }
    rw [← e.tsum_eq (fun n : ℕ => (1 : ℝ) / (1 + (n : ℝ) / R) ^ 2)]
    have hsum_e : Summable (fun p : ℕ × Fin M => (1 : ℝ) / (1 + ((e p : ℕ) : ℝ) / R) ^ 2) :=
      e.summable_iff.mpr hsum_nat
    have hsum_dom : Summable (fun p : ℕ × Fin M => (1 : ℝ) / (1 + (p.1 : ℝ)) ^ 2) := by
      have hfin : Summable (fun _ : Fin M => (1 : ℝ)) := (hasSum_fintype _).summable
      have h1 : Summable (fun p : ℕ × Fin M => ((1 : ℝ) / (1 + (p.1 : ℝ)) ^ 2) * (1 : ℝ)) :=
        hnat.mul_of_nonneg hfin (fun _ => by positivity) (fun _ => zero_le_one)
      exact h1.congr fun p => mul_one _
    have hle : ∑' p : ℕ × Fin M, (1 : ℝ) / (1 + ((e p : ℕ) : ℝ) / R) ^ 2 ≤
        ∑' p : ℕ × Fin M, (1 : ℝ) / (1 + (p.1 : ℝ)) ^ 2 := by
      refine hsum_e.tsum_le_tsum (fun p => ?_) hsum_dom
      apply one_div_le_one_div_of_le (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      have hp : (p.1 : ℝ) ≤ ((e p : ℕ) : ℝ) / R := by
        rw [le_div_iff₀ hRpos]
        have hcast : ((e p : ℕ) : ℝ) = (p.1 : ℝ) * (M : ℝ) + (p.2.1 : ℝ) := by
          simp [e]
        rw [hcast]
        nlinarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2.1]
      linarith
    have hdom_eq : ∑' p : ℕ × Fin M, (1 : ℝ) / (1 + (p.1 : ℝ)) ^ 2 = (M : ℝ) * Snat := by
      rw [hsum_dom.tsum_prod]
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        tsum_mul_left, Snat]
    rw [hdom_eq] at hle
    nlinarith
  -- Split ℤ into n ≥ 0 and n < 0
  let gZ : ℤ → ℝ := fun n => (1 : ℝ) / (1 + |(n : ℝ)| / R) ^ 2
  have hgZ_sum : Summable gZ := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (summable_int_inv_one_add_sq.mul_left (R ^ 2))
    dsimp only [gZ]
    have h1 : 1 + |(n : ℝ)| ≤ R * (1 + |(n : ℝ)| / R) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hRpos.ne']; linarith
    have h2 : (1 + |(n : ℝ)|) ^ 2 ≤ R ^ 2 * (1 + |(n : ℝ)| / R) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  let Spos : Set ℤ := {n : ℤ | 0 ≤ n}
  let Sneg : Set ℤ := {n : ℤ | n < 0}
  have hsplit_pt : gZ = fun n => Spos.indicator gZ n + Sneg.indicator gZ n := by
    ext n
    by_cases h : n ∈ Spos
    · have hn : n ∉ Sneg := by simp only [Spos, Sneg, Set.mem_ofPred_eq] at h ⊢; omega
      rw [Set.indicator_of_mem h, Set.indicator_of_notMem hn, add_zero]
    · have hn : n ∈ Sneg := by simp only [Spos, Sneg, Set.mem_ofPred_eq] at h ⊢; omega
      rw [Set.indicator_of_notMem h, Set.indicator_of_mem hn, zero_add]
  have hsum_pos : Summable (Spos.indicator gZ) := hgZ_sum.indicator Spos
  have hsum_neg : Summable (Sneg.indicator gZ) := hgZ_sum.indicator Sneg
  change ∑' n : ℤ, gZ n ≤ 4 * Snat * R
  rw [hsplit_pt, Summable.tsum_add hsum_pos hsum_neg]
  have hpos_eq : (∑' n : ℤ, Spos.indicator gZ n) = ∑' k : ℕ, (1 : ℝ) / (1 + (k : ℝ) / R) ^ 2 := by
    rw [← tsum_subtype Spos gZ]
    let ePos : ℕ ≃ Spos :=
      { toFun := fun k => ⟨(k : ℤ), show (0 : ℤ) ≤ (k : ℤ) from Nat.cast_nonneg k⟩
        invFun := fun n => n.1.toNat
        left_inv := fun k => Int.toNat_natCast k
        right_inv := fun ⟨n, hn⟩ => Subtype.ext (Int.toNat_of_nonneg hn) }
    rw [← ePos.tsum_eq (fun s : Spos => gZ s.1)]
    refine tsum_congr fun k => ?_
    simp [ePos, gZ, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hneg_le : (∑' n : ℤ, Sneg.indicator gZ n) ≤ ∑' k : ℕ, (1 : ℝ) / (1 + (k : ℝ) / R) ^ 2 := by
    rw [← tsum_subtype Sneg gZ]
    let eNeg : ℕ ≃ Sneg :=
      { toFun := fun k => ⟨Int.negSucc k, Int.negSucc_lt_zero k⟩
        invFun := fun n => (-n.1 - 1).toNat
        left_inv := fun k => by
          dsimp only
          have : -(Int.negSucc k) - 1 = (k : ℤ) := by omega
          rw [this, Int.toNat_natCast]
        right_inv := fun ⟨n, hn⟩ => by
          apply Subtype.ext
          change Int.negSucc (-n - 1).toNat = n
          have hnn : 0 ≤ -n - 1 := by simp [Sneg] at hn; omega
          have h1 : ((-n - 1).toNat : ℤ) = -n - 1 := Int.toNat_of_nonneg hnn
          omega }
    rw [← eNeg.tsum_eq (fun s : Sneg => gZ s.1)]
    have hsum_eNeg : Summable (fun k : ℕ => gZ (eNeg k).1) :=
      eNeg.summable_iff.mpr (hgZ_sum.comp_injective Subtype.val_injective)
    refine hsum_eNeg.tsum_le_tsum (fun k => ?_) hsum_nat
    dsimp only [gZ, eNeg, Equiv.coe_fn_mk]
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    have habs : |(Int.negSucc k : ℝ)| = (k : ℝ) + 1 := by
      rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity)]; push_cast; rfl
    rw [habs]
    have hdiv : (k : ℝ) / R ≤ ((k : ℝ) + 1) / R := div_le_div_of_nonneg_right (by linarith) hRpos.le
    linarith
  linarith

private lemma tsum_int4_inv_one_add_div_pow8 :
    ∃ C4 : ℝ, 0 < C4 ∧ ∀ R : ℝ, 1 ≤ R →
      ∑' z : Fin 4 → ℤ, (1 : ℝ) / (1 + ‖intVec z‖ / R) ^ 8 ≤ C4 * R ^ 4 := by
  obtain ⟨C1, hC1_pos, hC1⟩ := tsum_int_inv_one_add_div_sq
  refine ⟨C1 ^ 4, pow_pos hC1_pos 4, fun R hR => ?_⟩
  have hRpos : 0 < R := by linarith
  let g : ℤ → ℝ := fun n => (1 : ℝ) / (1 + |(n : ℝ)| / R) ^ 2
  have hg_nn : ∀ n, 0 ≤ g n := fun _ => by positivity
  have hg_sum : Summable g := by
    have h := summable_int_inv_one_add_sq.mul_left (R ^ 2)
    refine Summable.of_nonneg_of_le hg_nn (fun n => ?_) h
    dsimp only [g]
    have h1 : 1 + |(n : ℝ)| ≤ R * (1 + |(n : ℝ)| / R) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hRpos.ne']; linarith
    have h2 : (1 + |(n : ℝ)|) ^ 2 ≤ R ^ 2 * (1 + |(n : ℝ)| / R) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hprod_sum : Summable (fun z : Fin 4 → ℤ => ∏ i : Fin 4, g (z i)) :=
    summable_int4_prod hg_nn hg_sum
  have hlat_sum : Summable (fun z : Fin 4 → ℤ => (1 : ℝ) / (1 + ‖intVec z‖ / R) ^ 8) := by
    have heq : (fun z : Fin 4 → ℤ => (1 : ℝ) / (1 + ‖intVec z‖ / R) ^ 8) =
        fun z => (1 : ℝ) / (1 + (1 / R) * ‖intVec z‖) ^ 8 := by
      ext z; congr 2; ring
    rw [heq]; exact summable_int4_inv_one_add_pow8 (1 / R) (by positivity)
  have hle_prod : ∑' z : Fin 4 → ℤ, (1 : ℝ) / (1 + ‖intVec z‖ / R) ^ 8 ≤
      ∑' z : Fin 4 → ℤ, ∏ i : Fin 4, g (z i) := by
    refine hlat_sum.tsum_le_tsum (fun z => ?_) hprod_sum
    have hcoord : ∀ i : Fin 4, (1 + |(z i : ℝ)| / R) ^ 2 ≤ (1 + ‖intVec z‖ / R) ^ 2 := fun i => by
      apply pow_le_pow_left₀ (by positivity)
      have hi : |(z i : ℝ)| ≤ ‖intVec z‖ := by
        simpa [Real.norm_eq_abs, intVec] using PiLp.norm_apply_le (intVec z) i
      have : |(z i : ℝ)| / R ≤ ‖intVec z‖ / R := div_le_div_of_nonneg_right hi hRpos.le
      linarith
    have hprod_le : (∏ i : Fin 4, (1 + |(z i : ℝ)| / R) ^ 2) ≤ (1 + ‖intVec z‖ / R) ^ 8 := by
      rw [Fin.prod_univ_four]
      have h0 := hcoord 0; have h1' := hcoord 1; have h2' := hcoord 2; have h3' := hcoord 3
      have p01 := mul_le_mul h0 h1' (by positivity) (by positivity)
      have p23 := mul_le_mul h2' h3' (by positivity) (by positivity)
      have p0123 := mul_le_mul p01 p23 (by positivity) (by positivity)
      linarith [show ((1 + ‖intVec z‖ / R) ^ 2 * (1 + ‖intVec z‖ / R) ^ 2) *
          ((1 + ‖intVec z‖ / R) ^ 2 * (1 + ‖intVec z‖ / R) ^ 2) = (1 + ‖intVec z‖ / R) ^ 8 by ring]
    dsimp only [g]
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
    exact one_div_le_one_div_of_le (Finset.prod_pos fun _ _ => by positivity) hprod_le
  have hprod_eq : (∑' z : Fin 4 → ℤ, ∏ i : Fin 4, g (z i)) = (∑' n : ℤ, g n) ^ 4 := by
    let e : (Fin 4 → ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) :=
      { toFun := fun z => ((z 0, z 1), (z 2, z 3))
        invFun := fun q i => match i with | 0 => q.1.1 | 1 => q.1.2 | 2 => q.2.1 | 3 => q.2.2
        left_inv := fun z => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    have h2 : Summable (fun p : ℤ × ℤ => g p.1 * g p.2) := hg_sum.mul_of_nonneg hg_sum hg_nn hg_nn
    have h2_eq : (∑' p : ℤ × ℤ, g p.1 * g p.2) = (∑' n : ℤ, g n) * (∑' n : ℤ, g n) :=
      (tsum_mul_tsum_of_summable_norm hg_sum.norm hg_sum.norm).symm
    have h4_eq : (∑' q : (ℤ × ℤ) × (ℤ × ℤ), (g q.1.1 * g q.1.2) * (g q.2.1 * g q.2.2)) =
        (∑' p : ℤ × ℤ, g p.1 * g p.2) * (∑' p : ℤ × ℤ, g p.1 * g p.2) :=
      (tsum_mul_tsum_of_summable_norm h2.norm h2.norm).symm
    rw [← e.tsum_eq (fun q : (ℤ × ℤ) × (ℤ × ℤ) => (g q.1.1 * g q.1.2) * (g q.2.1 * g q.2.2))] at h4_eq
    have hcongr : (∑' z : Fin 4 → ℤ, ∏ i : Fin 4, g (z i)) =
        ∑' z : Fin 4 → ℤ, (g (e z).1.1 * g (e z).1.2) * (g (e z).2.1 * g (e z).2.2) :=
      tsum_congr fun z => by simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_four]; ring
    rw [hcongr, h4_eq, h2_eq]; ring
  rw [hprod_eq] at hle_prod
  have h1 := hC1 R hR
  have hnn : 0 ≤ ∑' n : ℤ, g n := tsum_nonneg hg_nn
  calc ∑' z : Fin 4 → ℤ, (1 : ℝ) / (1 + ‖intVec z‖ / R) ^ 8
      ≤ (∑' n : ℤ, g n) ^ 4 := hle_prod
    _ ≤ (C1 * R) ^ 4 := pow_le_pow_left₀ hnn h1 4
    _ = C1 ^ 4 * R ^ 4 := by ring

private lemma fderiv_w_decay :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ y : E4, (1 + ‖y‖) ^ 8 * ‖fderiv ℝ w y‖ ≤ B₁ := by
  let f : 𝓢(E4, ℂ) := 𝓕 g₀
  let B₁ : ℝ := (2 : ℝ) ^ 8 * ((Finset.Iic (8, 1)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  have hdec (y : E4) : (1 + ‖y‖) ^ 8 * ‖iteratedFDeriv ℝ 1 f y‖ ≤ B₁ :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (8, 1)) (k := 8) (n := 1)
      le_rfl le_rfl f y
  refine ⟨B₁, le_trans (by positivity) (hdec 0), fun y => ?_⟩
  have hdiff : DifferentiableAt ℝ f y := (f.smooth ⊤).differentiable (by simp) y
  have hw_eq : w = Complex.reCLM ∘ f := rfl
  have hfderiv : fderiv ℝ w y = Complex.reCLM.comp (fderiv ℝ f y) := by
    rw [hw_eq]
    exact (Complex.reCLM.hasFDerivAt.comp y hdiff.hasFDerivAt).fderiv
  have hre_norm : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z
  have hnorm_le : ‖fderiv ℝ w y‖ ≤ ‖iteratedFDeriv ℝ 1 f y‖ := by
    rw [hfderiv]
    calc ‖Complex.reCLM.comp (fderiv ℝ f y)‖
        ≤ ‖Complex.reCLM‖ * ‖fderiv ℝ f y‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖fderiv ℝ f y‖ := mul_le_mul_of_nonneg_right hre_norm (norm_nonneg _)
      _ = ‖fderiv ℝ f y‖ := one_mul _
      _ = ‖iteratedFDeriv ℝ 1 f y‖ := (norm_iteratedFDeriv_one (𝕜 := ℝ) (f := f) (x := y)).symm
  exact (mul_le_mul_of_nonneg_left hnorm_le (by positivity)).trans (hdec y)

private lemma wR_shift_pointwise_bound :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ (R : ℝ) (x v : E4), 0 < R → ‖v‖ ≤ R →
      |wR R (x + v) - wR R x| ≤ (256 * B₁ * ‖v‖ / R) / (1 + ‖x‖ / R) ^ 8 := by
  obtain ⟨B₁, hB₁, hdec⟩ := fderiv_w_decay
  refine ⟨B₁, hB₁, fun R x v hR hv => ?_⟩
  let a : E4 := (1 / R) • x
  let b : E4 := (1 / R) • (x + v)
  have hdiff_w : Differentiable ℝ w :=
    Complex.reCLM.differentiable.comp (((𝓕 g₀).smooth ⊤).differentiable (by simp))
  have hseg_bd : ∀ y ∈ segment ℝ a b,
      ‖fderiv ℝ w y‖ ≤ (256 * B₁) / (1 + ‖x‖ / R) ^ 8 := by
    intro y hy
    obtain ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩ := hy
    have hdiff_y : t₁ • a + t₂ • b - a = t₂ • ((1 / R) • v) := by
      have ha : a = (t₁ + t₂) • a := by rw [hsum, one_smul]
      calc t₁ • a + t₂ • b - a
          = t₁ • a + t₂ • b - (t₁ + t₂) • a := by rw [← ha]
        _ = t₂ • (b - a) := by rw [add_smul, smul_sub]; abel
        _ = t₂ • ((1 / R) • v) := by
            congr 1; dsimp only [a, b]; rw [smul_add]; abel
    have hdist_le : ‖(t₁ • a + t₂ • b) - a‖ ≤ 1 := by
      rw [hdiff_y, norm_smul, norm_smul, Real.norm_of_nonneg ht₂,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 / R)]
      have ht₂_le : t₂ ≤ 1 := by linarith
      have hvR : 1 / R * ‖v‖ ≤ 1 := by rw [one_div_mul_eq_div, div_le_one hR]; exact hv
      nlinarith [norm_nonneg v]
    have hnorm_a : ‖a‖ = ‖x‖ / R := by
      dsimp only [a]; rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
    have htri : ‖a‖ ≤ ‖t₁ • a + t₂ • b‖ + ‖(t₁ • a + t₂ • b) - a‖ := by
      have := norm_sub_le (t₁ • a + t₂ • b) ((t₁ • a + t₂ • b) - a)
      simpa only [sub_sub_cancel] using this
    have hcomp : 1 + ‖x‖ / R ≤ 2 * (1 + ‖t₁ • a + t₂ • b‖) := by
      linarith [norm_nonneg (t₁ • a + t₂ • b)]
    have hpow : (1 + ‖x‖ / R) ^ 8 ≤ 256 * (1 + ‖t₁ • a + t₂ • b‖) ^ 8 := by
      have h1 := pow_le_pow_left₀ (by positivity) hcomp 8
      rw [mul_pow] at h1; norm_num at h1; linarith
    have h0 := hdec (t₁ • a + t₂ • b)
    rw [le_div_iff₀ (by positivity)]
    calc ‖fderiv ℝ w (t₁ • a + t₂ • b)‖ * (1 + ‖x‖ / R) ^ 8
        ≤ ‖fderiv ℝ w (t₁ • a + t₂ • b)‖ * (256 * (1 + ‖t₁ • a + t₂ • b‖) ^ 8) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = 256 * ((1 + ‖t₁ • a + t₂ • b‖) ^ 8 * ‖fderiv ℝ w (t₁ • a + t₂ • b)‖) := by ring
      _ ≤ 256 * B₁ := mul_le_mul_of_nonneg_left h0 (by norm_num)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := w)
    (s := segment ℝ a b) (fun y _ => hdiff_w.differentiableAt) hseg_bd
    (convex_segment a b) (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  have hba : ‖b - a‖ = ‖v‖ / R := by
    have : b - a = (1 / R) • v := by dsimp only [a, b]; rw [smul_add]; abel
    rw [this, norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
  rw [Real.norm_eq_abs, hba] at hmvt
  change |w b - w a| ≤ _
  calc |w b - w a| ≤ (256 * B₁) / (1 + ‖x‖ / R) ^ 8 * (‖v‖ / R) := hmvt
    _ = (256 * B₁ * ‖v‖ / R) / (1 + ‖x‖ / R) ^ 8 := by ring

private lemma wR_shift_L2_bound (u : E4) :
    ∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ R : ℝ, max 4 ‖u‖ ≤ R →
      ∑' z : Fin 4 → ℤ, (wR R ((1 / 2 : ℝ) • intVec z + u) - wR R ((1 / 2 : ℝ) • intVec z)) ^ 2 ≤
        Cu * R ^ 2 := by
  obtain ⟨B₁, hB₁, hpt⟩ := wR_shift_pointwise_bound
  obtain ⟨C4, hC4_pos, hC4⟩ := tsum_int4_inv_one_add_div_pow8
  refine ⟨16 * (256 * B₁ * ‖u‖) ^ 2 * C4, by positivity, fun R hR => ?_⟩
  have hR4 : 4 ≤ R := (le_max_left _ _).trans hR
  have hRu : ‖u‖ ≤ R := (le_max_right _ _).trans hR
  have hRpos : 0 < R := by linarith
  have hdom : Summable (fun z : Fin 4 → ℤ =>
      ((256 * B₁ * ‖u‖ / R) ^ 2) * ((1 : ℝ) / (1 + ‖intVec z‖ / (2 * R)) ^ 8)) :=
    ((summable_int4_inv_one_add_pow8 (1 / (2 * R)) (by positivity)).mul_left _).congr
      fun z => by congr 3; ring
  have hle_pt : ∀ z : Fin 4 → ℤ,
      (wR R ((1 / 2 : ℝ) • intVec z + u) - wR R ((1 / 2 : ℝ) • intVec z)) ^ 2 ≤
      ((256 * B₁ * ‖u‖ / R) ^ 2) * ((1 : ℝ) / (1 + ‖intVec z‖ / (2 * R)) ^ 8) := fun z => by
    have h1 := hpt R ((1 / 2 : ℝ) • intVec z) u hRpos hRu
    have hnorm : ‖(1 / 2 : ℝ) • intVec z‖ / R = ‖intVec z‖ / (2 * R) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
    rw [hnorm] at h1
    have hsq : (wR R ((1 / 2 : ℝ) • intVec z + u) - wR R ((1 / 2 : ℝ) • intVec z)) ^ 2 ≤
        ((256 * B₁ * ‖u‖ / R) / (1 + ‖intVec z‖ / (2 * R)) ^ 8) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hge1 : 1 ≤ (1 + ‖intVec z‖ / (2 * R)) ^ 8 :=
      one_le_pow₀ (by linarith [div_nonneg (norm_nonneg (intVec z)) (show 0 ≤ 2 * R by positivity)])
    have hpow2 : ((1 + ‖intVec z‖ / (2 * R)) ^ 8) ^ 2 ≥ (1 + ‖intVec z‖ / (2 * R)) ^ 8 := by
      nlinarith
    calc (wR R ((1 / 2 : ℝ) • intVec z + u) - wR R ((1 / 2 : ℝ) • intVec z)) ^ 2
        ≤ (256 * B₁ * ‖u‖ / R) ^ 2 / ((1 + ‖intVec z‖ / (2 * R)) ^ 8) ^ 2 := by
          rw [div_pow] at hsq; exact hsq
      _ ≤ (256 * B₁ * ‖u‖ / R) ^ 2 / (1 + ‖intVec z‖ / (2 * R)) ^ 8 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hpow2
      _ = (256 * B₁ * ‖u‖ / R) ^ 2 * (1 / (1 + ‖intVec z‖ / (2 * R)) ^ 8) := by ring
  have hsum_lhs : Summable (fun z : Fin 4 → ℤ =>
      (wR R ((1 / 2 : ℝ) • intVec z + u) - wR R ((1 / 2 : ℝ) • intVec z)) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle_pt hdom
  calc ∑' z : Fin 4 → ℤ, (wR R ((1 / 2 : ℝ) • intVec z + u) - wR R ((1 / 2 : ℝ) • intVec z)) ^ 2
      ≤ ∑' z : Fin 4 → ℤ, ((256 * B₁ * ‖u‖ / R) ^ 2) * ((1 : ℝ) / (1 + ‖intVec z‖ / (2 * R)) ^ 8) :=
        hsum_lhs.tsum_le_tsum hle_pt hdom
    _ = (256 * B₁ * ‖u‖ / R) ^ 2 * ∑' z : Fin 4 → ℤ, (1 : ℝ) / (1 + ‖intVec z‖ / (2 * R)) ^ 8 :=
        tsum_mul_left
    _ ≤ (256 * B₁ * ‖u‖ / R) ^ 2 * (C4 * (2 * R) ^ 4) :=
        mul_le_mul_of_nonneg_left (hC4 (2 * R) (by linarith)) (sq_nonneg _)
    _ = 16 * (256 * B₁ * ‖u‖) ^ 2 * C4 * R ^ 2 := by field_simp [hRpos.ne']; ring

private lemma summable_wR_sq_half_intVec (R : ℝ) (hR : 0 < R) :
    Summable (fun z : Fin 4 → ℤ => wR R ((1 / 2 : ℝ) • intVec z) ^ 2) := by
  have hsum_wR := summable_wR_half_intVec R hR
  let M : ℝ := ∑' y, wR R ((1 / 2 : ℝ) • intVec y)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun z => ?_) (hsum_wR.mul_right M)
  rw [sq]
  exact mul_le_mul_of_nonneg_left (hsum_wR.le_tsum z fun _ _ => wR_nonneg R _) (wR_nonneg R _)

private lemma ind_diff_sq_le_one (X' : Config) (z₁ z₂ : Fin 4 → ℤ) :
    (ind X' z₁ - ind X' z₂) ^ 2 ≤ 1 := by
  have h1 := ind_nonneg X' z₁; have h2 := ind_le_one X' z₁
  have h3 := ind_nonneg X' z₂; have h4 := ind_le_one X' z₂
  nlinarith

private lemma ind_diff_weighted_zero_shift {X' : Config} (hTwo : TwoShellLemmaStmt)
    (hinj : Function.Injective X'.pos) (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4)
    (hGap : X'.UnitGap) (zv : Fin 4 → ℤ) (hev : Even (∑ i : Fin 4, zv i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 4 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∑' z : Fin 4 → ℤ, wR R ((1 / 2 : ℝ) • intVec z) ^ 2 *
        (ind X' z - ind X' (z + 2 • zv)) ^ 2 ≤ ε * R ^ 4 * I₂ := by
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨R₁, hR₁, hdiff_bd⟩ := parseval_diff_sq_eventually_small hTwo hinj hHalf hGap hev hε4
  let uv : E4 := intVec zv
  obtain ⟨Cv, hCv_nn, hL2v⟩ := wR_shift_L2_bound uv
  have hI₂ := I₂_pos
  have hvec : ∀ z : Fin 4 → ℤ, (1 / 2 : ℝ) • intVec (z + 2 • zv) = (1 / 2 : ℝ) • intVec z + uv := fun z => by
    ext i; simp [uv, intVec]; ring
  let R₂ : ℝ := max (max 4 ‖uv‖) (Real.sqrt ((2 * Cv) / ((ε / 2) * I₂)) + 1)
  refine ⟨max R₁ R₂, hR₁.trans (le_max_left _ _), fun R hR => ?_⟩
  have hR_R1 : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR_R2 : R₂ ≤ R := (le_max_right _ _).trans hR
  have hR4 : 4 ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR_R2
  have hRpos : 0 < R := by linarith
  have hRuv : max 4 ‖uv‖ ≤ R := (le_max_left _ _).trans hR_R2
  have hsum_wR2 := summable_wR_sq_half_intVec R hRpos
  have hsum_A : Summable (fun z : Fin 4 → ℤ =>
      wR R ((1 / 2 : ℝ) • intVec z) ^ 2 * (ind X' z - ind X' (z + 2 • zv)) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun z => mul_le_of_le_one_right (sq_nonneg _) (ind_diff_sq_le_one X' _ _)) hsum_wR2
  have hsum_shift : Summable (fun z : Fin 4 → ℤ => wR R ((1 / 2 : ℝ) • intVec (z + 2 • zv)) ^ 2) :=
    (Equiv.addRight (2 • zv)).summable_iff.mpr hsum_wR2
  have hsum_cR_diff : Summable (fun z : Fin 4 → ℤ => (cR X' R z - cR X' R (z + 2 • zv)) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun z => ?_)
      ((hsum_wR2.add hsum_shift).mul_left 2)
    have hc1 : cR X' R z ^ 2 ≤ wR R ((1 / 2 : ℝ) • intVec z) ^ 2 :=
      pow_le_pow_left₀ (cR_nonneg X' R z) (cR_le_wR X' R z) 2
    have hc2 : cR X' R (z + 2 • zv) ^ 2 ≤ wR R ((1 / 2 : ℝ) • intVec (z + 2 • zv)) ^ 2 :=
      pow_le_pow_left₀ (cR_nonneg X' R _) (cR_le_wR X' R _) 2
    nlinarith [sq_nonneg (cR X' R z + cR X' R (z + 2 • zv))]
  have hsum_wR_diffv : Summable (fun z : Fin 4 → ℤ =>
      (wR R ((1 / 2 : ℝ) • intVec z + uv) - wR R ((1 / 2 : ℝ) • intVec z)) ^ 2) := by
    have hshift : Summable (fun z : Fin 4 → ℤ => wR R ((1 / 2 : ℝ) • intVec z + uv) ^ 2) :=
      hsum_shift.congr fun z => congrArg (fun x => wR R x ^ 2) (hvec z)
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun z => ?_)
      ((hshift.add hsum_wR2).mul_left 2)
    nlinarith [sq_nonneg (wR R ((1 / 2 : ℝ) • intVec z + uv) + wR R ((1 / 2 : ℝ) • intVec z))]
  have hpt_A : ∀ z : Fin 4 → ℤ,
      wR R ((1 / 2 : ℝ) • intVec z) ^ 2 * (ind X' z - ind X' (z + 2 • zv)) ^ 2 ≤
      2 * (cR X' R z - cR X' R (z + 2 • zv)) ^ 2 +
      2 * (wR R ((1 / 2 : ℝ) • intVec z + uv) - wR R ((1 / 2 : ℝ) • intVec z)) ^ 2 := fun z => by
    have hsplit : wR R ((1 / 2 : ℝ) • intVec z) * (ind X' z - ind X' (z + 2 • zv)) =
        (cR X' R z - cR X' R (z + 2 • zv)) +
        (wR R ((1 / 2 : ℝ) • intVec z + uv) - wR R ((1 / 2 : ℝ) • intVec z)) * ind X' (z + 2 • zv) := by
      unfold cR; rw [hvec z]; ring
    have hsq_eq : wR R ((1 / 2 : ℝ) • intVec z) ^ 2 * (ind X' z - ind X' (z + 2 • zv)) ^ 2 =
        (wR R ((1 / 2 : ℝ) • intVec z) * (ind X' z - ind X' (z + 2 • zv))) ^ 2 := by ring
    rw [hsq_eq, hsplit]
    have hind_sq : ind X' (z + 2 • zv) ^ 2 ≤ 1 := by rw [ind_sq]; exact ind_le_one _ _
    have h2 : ((wR R ((1 / 2 : ℝ) • intVec z + uv) - wR R ((1 / 2 : ℝ) • intVec z)) *
        ind X' (z + 2 • zv)) ^ 2 ≤
        (wR R ((1 / 2 : ℝ) • intVec z + uv) - wR R ((1 / 2 : ℝ) • intVec z)) ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) hind_sq
    nlinarith [sq_nonneg ((cR X' R z - cR X' R (z + 2 • zv)) -
      (wR R ((1 / 2 : ℝ) • intVec z + uv) - wR R ((1 / 2 : ℝ) • intVec z)) * ind X' (z + 2 • zv))]
  have hR_sq : 2 * Cv * R ^ 2 ≤ (ε / 2) * R ^ 4 * I₂ := by
    have hsqrt : Real.sqrt ((2 * Cv) / ((ε / 2) * I₂)) ≤ R := by
      have := (le_max_right _ _).trans hR_R2; linarith
    have hdiv : (2 * Cv) / ((ε / 2) * I₂) ≤ R ^ 2 := by
      calc (2 * Cv) / ((ε / 2) * I₂)
          = Real.sqrt ((2 * Cv) / ((ε / 2) * I₂)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    have hmul : 2 * Cv ≤ (ε / 2) * I₂ * R ^ 2 := by
      have := (div_le_iff₀ (show 0 < (ε / 2) * I₂ by positivity)).mp hdiv; linarith
    nlinarith [sq_nonneg R]
  calc ∑' z : Fin 4 → ℤ, wR R ((1 / 2 : ℝ) • intVec z) ^ 2 * (ind X' z - ind X' (z + 2 • zv)) ^ 2
      ≤ ∑' z : Fin 4 → ℤ, (2 * (cR X' R z - cR X' R (z + 2 • zv)) ^ 2 +
          2 * (wR R ((1 / 2 : ℝ) • intVec z + uv) - wR R ((1 / 2 : ℝ) • intVec z)) ^ 2) :=
        hsum_A.tsum_le_tsum hpt_A ((hsum_cR_diff.mul_left 2).add (hsum_wR_diffv.mul_left 2))
    _ = 2 * (∑' z : Fin 4 → ℤ, (cR X' R z - cR X' R (z + 2 • zv)) ^ 2) +
        2 * (∑' z : Fin 4 → ℤ, (wR R ((1 / 2 : ℝ) • intVec z + uv) - wR R ((1 / 2 : ℝ) • intVec z)) ^ 2) := by
        rw [Summable.tsum_add (hsum_cR_diff.mul_left 2) (hsum_wR_diffv.mul_left 2),
            tsum_mul_left, tsum_mul_left]
    _ ≤ 2 * ((ε / 4) * R ^ 4 * I₂) + 2 * (Cv * R ^ 2) := by linarith [hdiff_bd R hR_R1, hL2v R hRuv]
    _ ≤ ε * R ^ 4 * I₂ := by linarith

private lemma ind_diff_weighted_eventually_small {X' : Config} (hTwo : TwoShellLemmaStmt)
    (hinj : Function.Injective X'.pos) (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4)
    (hGap : X'.UnitGap) (zy zv : Fin 4 → ℤ) (hev : Even (∑ i : Fin 4, zv i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 4 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∑' zt : Fin 4 → ℤ, wR R ((1 / 2 : ℝ) • intVec zt) ^ 2 *
        (ind X' (zt + zy) - ind X' (zt + zy + 2 • zv)) ^ 2 ≤ ε * R ^ 4 * I₂ := by
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨R₁, hR₁, hA_bd⟩ := ind_diff_weighted_zero_shift hTwo hinj hHalf hGap zv hev hε4
  let uy : E4 := -(1 / 2 : ℝ) • intVec zy
  obtain ⟨Cy, hCy_nn, hL2y⟩ := wR_shift_L2_bound uy
  have hI₂ := I₂_pos
  let R₂ : ℝ := max (max 4 ‖uy‖) (Real.sqrt ((2 * Cy) / ((ε / 2) * I₂)) + 1)
  refine ⟨max R₁ R₂, hR₁.trans (le_max_left _ _), fun R hR => ?_⟩
  have hR_R1 : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR_R2 : R₂ ≤ R := (le_max_right _ _).trans hR
  have hR4 : 4 ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR_R2
  have hRpos : 0 < R := by linarith
  have hRuy : max 4 ‖uy‖ ≤ R := (le_max_left _ _).trans hR_R2
  have hsum_wR2 := summable_wR_sq_half_intVec R hRpos
  have hsum_A : Summable (fun z : Fin 4 → ℤ =>
      wR R ((1 / 2 : ℝ) • intVec z) ^ 2 * (ind X' z - ind X' (z + 2 • zv)) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun z => ?_) hsum_wR2
    have h1 := ind_nonneg X' z; have h2 := ind_le_one X' z
    have h3 := ind_nonneg X' (z + 2 • zv); have h4 := ind_le_one X' (z + 2 • zv)
    have hd : (ind X' z - ind X' (z + 2 • zv)) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (wR R ((1 / 2 : ℝ) • intVec z))]
  let e : (Fin 4 → ℤ) ≃ (Fin 4 → ℤ) := Equiv.addRight zy
  rw [← e.symm.tsum_eq (fun zt : Fin 4 → ℤ =>
    wR R ((1 / 2 : ℝ) • intVec zt) ^ 2 *
      (ind X' (zt + zy) - ind X' (zt + zy + 2 • zv)) ^ 2)]
  have hreidx : (∑' z : Fin 4 → ℤ,
        wR R ((1 / 2 : ℝ) • intVec (e.symm z)) ^ 2 *
          (ind X' (e.symm z + zy) - ind X' (e.symm z + zy + 2 • zv)) ^ 2) =
      ∑' z : Fin 4 → ℤ,
        wR R ((1 / 2 : ℝ) • intVec z + uy) ^ 2 *
          (ind X' z - ind X' (z + 2 • zv)) ^ 2 := by
    refine tsum_congr fun z => ?_
    have he1 : e.symm z + zy = z := sub_add_cancel z zy
    have he2 : (1 / 2 : ℝ) • intVec (e.symm z) = (1 / 2 : ℝ) • intVec z + uy := by
      ext i; simp [e, uy, intVec]; ring
    rw [he1, he2]
  rw [hreidx]
  have hsum_wR_diffy : Summable (fun z : Fin 4 → ℤ =>
      (wR R ((1 / 2 : ℝ) • intVec z + uy) - wR R ((1 / 2 : ℝ) • intVec z)) ^ 2) := by
    have hshift : Summable (fun z : Fin 4 → ℤ => wR R ((1 / 2 : ℝ) • intVec z + uy) ^ 2) :=
      ((Equiv.subRight zy).summable_iff.mpr hsum_wR2).congr fun z => by
        change wR R ((1 / 2 : ℝ) • intVec (z - zy)) ^ 2 = wR R ((1 / 2 : ℝ) • intVec z + uy) ^ 2
        congr 2; ext i; simp [uy, intVec]; ring
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun z => ?_)
      ((hshift.add hsum_wR2).mul_left 2)
    nlinarith [sq_nonneg (wR R ((1 / 2 : ℝ) • intVec z + uy) + wR R ((1 / 2 : ℝ) • intVec z))]
  have hpt_B : ∀ z : Fin 4 → ℤ,
      wR R ((1 / 2 : ℝ) • intVec z + uy) ^ 2 * (ind X' z - ind X' (z + 2 • zv)) ^ 2 ≤
      2 * (wR R ((1 / 2 : ℝ) • intVec z) ^ 2 * (ind X' z - ind X' (z + 2 • zv)) ^ 2) +
      2 * (wR R ((1 / 2 : ℝ) • intVec z + uy) - wR R ((1 / 2 : ℝ) • intVec z)) ^ 2 := fun z => by
    have h2 : wR R ((1 / 2 : ℝ) • intVec z + uy) ^ 2 ≤
        2 * wR R ((1 / 2 : ℝ) • intVec z) ^ 2 +
        2 * (wR R ((1 / 2 : ℝ) • intVec z + uy) - wR R ((1 / 2 : ℝ) • intVec z)) ^ 2 := by
      nlinarith [sq_nonneg (wR R ((1 / 2 : ℝ) • intVec z + uy) - 2 * wR R ((1 / 2 : ℝ) • intVec z))]
    have h1 := ind_nonneg X' z; have h2' := ind_le_one X' z
    have h3 := ind_nonneg X' (z + 2 • zv); have h4 := ind_le_one X' (z + 2 • zv)
    have hd : (ind X' z - ind X' (z + 2 • zv)) ^ 2 ≤ 1 := by nlinarith
    have hdn : 0 ≤ (ind X' z - ind X' (z + 2 • zv)) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg (wR R ((1 / 2 : ℝ) • intVec z + uy) - wR R ((1 / 2 : ℝ) • intVec z))]
  have hsum_B : Summable (fun z : Fin 4 → ℤ =>
      wR R ((1 / 2 : ℝ) • intVec z + uy) ^ 2 * (ind X' z - ind X' (z + 2 • zv)) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hpt_B
      ((hsum_A.mul_left 2).add (hsum_wR_diffy.mul_left 2))
  have hR_sq : 2 * Cy * R ^ 2 ≤ (ε / 2) * R ^ 4 * I₂ := by
    have hsqrt : Real.sqrt ((2 * Cy) / ((ε / 2) * I₂)) ≤ R := by
      have := (le_max_right _ _).trans hR_R2; linarith
    have hdiv : (2 * Cy) / ((ε / 2) * I₂) ≤ R ^ 2 := by
      calc (2 * Cy) / ((ε / 2) * I₂)
          = Real.sqrt ((2 * Cy) / ((ε / 2) * I₂)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    have hmul : 2 * Cy ≤ (ε / 2) * I₂ * R ^ 2 := by
      have := (div_le_iff₀ (show 0 < (ε / 2) * I₂ by positivity)).mp hdiv; linarith
    nlinarith [sq_nonneg R]
  calc ∑' z : Fin 4 → ℤ, wR R ((1 / 2 : ℝ) • intVec z + uy) ^ 2 * (ind X' z - ind X' (z + 2 • zv)) ^ 2
      ≤ ∑' z : Fin 4 → ℤ, (2 * (wR R ((1 / 2 : ℝ) • intVec z) ^ 2 * (ind X' z - ind X' (z + 2 • zv)) ^ 2) +
          2 * (wR R ((1 / 2 : ℝ) • intVec z + uy) - wR R ((1 / 2 : ℝ) • intVec z)) ^ 2) :=
        hsum_B.tsum_le_tsum hpt_B ((hsum_A.mul_left 2).add (hsum_wR_diffy.mul_left 2))
    _ = 2 * (∑' z : Fin 4 → ℤ, wR R ((1 / 2 : ℝ) • intVec z) ^ 2 * (ind X' z - ind X' (z + 2 • zv)) ^ 2) +
        2 * (∑' z : Fin 4 → ℤ, (wR R ((1 / 2 : ℝ) • intVec z + uy) - wR R ((1 / 2 : ℝ) • intVec z)) ^ 2) := by
        rw [Summable.tsum_add (hsum_A.mul_left 2) (hsum_wR_diffy.mul_left 2),
            tsum_mul_left, tsum_mul_left]
    _ ≤ 2 * ((ε / 4) * R ^ 4 * I₂) + 2 * (Cy * R ^ 2) := by linarith [hA_bd R hR_R1, hL2y R hRuy]
    _ ≤ ε * R ^ 4 * I₂ := by linarith

private def D4Box (k : ℕ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(4 * (k : ℤ))) (4 * (k : ℤ))).filter
    fun z => (∑ i : Fin 4, z i) % 2 = 0

private lemma zero_mem_D4Box (k : ℕ) : (0 : Fin 4 → ℤ) ∈ D4Box k := by
  simp only [D4Box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply,
    Finset.sum_const_zero, Int.zero_emod, and_true]
  intro _; omega

private lemma D4Int_wR_sq_lower {X' : Config} (hinj : Function.Injective X'.pos)
    (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4) (hGap : X'.UnitGap) (R : ℝ) (hR : 1 ≤ R) :
    (R ^ 4 / 2) * I₂ ≤
      ∑' zt : {z : Fin 4 → ℤ | Even (∑ i : Fin 4, z i)}, wR R ((1 / 2 : ℝ) • intVec zt.1) ^ 2 := by
  have hRpos : 0 < R := by linarith
  let D4Int : Set (Fin 4 → ℤ) := {z | Even (∑ i : Fin 4, z i)}
  have hsum_wR2 := summable_wR_sq_half_intVec R hRpos
  have hgap_sum : (R ^ 4 / 2) * I₂ =
      ∑' zt : Fin 4 → ℤ, wR R ((1 / 2 : ℝ) • intVec zt) ^ 2 * ind X' zt := by
    rw [← (hasSum_wR_sq hGap R hR).tsum_eq,
      tsum_site_eq_tsum_int hinj hHalf (F := fun u => wR R u ^ 2)]
    refine tsum_congr fun z => ?_
    unfold ind; split_ifs <;> ring
  rw [hgap_sum, tsum_subtype D4Int (fun z => wR R ((1 / 2 : ℝ) • intVec z) ^ 2)]
  have hsum_lhs : Summable (fun zt : Fin 4 → ℤ => wR R ((1 / 2 : ℝ) • intVec zt) ^ 2 * ind X' zt) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg (sq_nonneg _) (ind_nonneg X' z))
      (fun z => by have := ind_le_one X' z; nlinarith [sq_nonneg (wR R ((1 / 2 : ℝ) • intVec z))])
      hsum_wR2
  have hsum_rhs : Summable (D4Int.indicator (fun z => wR R ((1 / 2 : ℝ) • intVec z) ^ 2)) :=
    hsum_wR2.indicator D4Int
  refine hsum_lhs.tsum_le_tsum (fun z => ?_) hsum_rhs
  by_cases hz : z ∈ D4Int
  · rw [Set.indicator_of_mem hz]
    have := ind_le_one X' z; nlinarith [sq_nonneg (wR R ((1 / 2 : ℝ) • intVec z))]
  · rw [Set.indicator_of_notMem hz, ind_eq_zero_of_not_even hHalf hz, mul_zero]

private lemma D4Int_weighted_finset_upper (X' : Config) (R : ℝ) (hR : 0 < R)
    (F : Finset ((Fin 4 → ℤ) × (Fin 4 → ℤ))) {B : ℝ}
    (hB : ∀ p ∈ F, ∑' zt : Fin 4 → ℤ, wR R ((1 / 2 : ℝ) • intVec zt) ^ 2 *
      (ind X' (zt + p.1) - ind X' (zt + p.1 + 2 • p.2)) ^ 2 ≤ B) :
    (∑' zt : {z : Fin 4 → ℤ | Even (∑ i : Fin 4, z i)}, wR R ((1 / 2 : ℝ) • intVec zt.1) ^ 2 *
        ∑ p ∈ F, (ind X' (zt.1 + p.1) - ind X' (zt.1 + p.1 + 2 • p.2)) ^ 2) ≤
      (F.card : ℝ) * B := by
  let D4Int : Set (Fin 4 → ℤ) := {z | Even (∑ i : Fin 4, z i)}
  have hsum_wR2 := summable_wR_sq_half_intVec R hR
  have hsum_wR2_sub : Summable (fun zt : D4Int => wR R ((1 / 2 : ℝ) • intVec zt.1) ^ 2) :=
    hsum_wR2.comp_injective Subtype.val_injective
  have hsum_term : ∀ p : (Fin 4 → ℤ) × (Fin 4 → ℤ),
      Summable (fun zt : D4Int => wR R ((1 / 2 : ℝ) • intVec zt.1) ^ 2 *
        (ind X' (zt.1 + p.1) - ind X' (zt.1 + p.1 + 2 • p.2)) ^ 2) := fun p =>
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun zt => mul_le_of_le_one_right (sq_nonneg _) (ind_diff_sq_le_one X' _ _)) hsum_wR2_sub
  have hswap : (∑' zt : D4Int, wR R ((1 / 2 : ℝ) • intVec zt.1) ^ 2 *
        ∑ p ∈ F, (ind X' (zt.1 + p.1) - ind X' (zt.1 + p.1 + 2 • p.2)) ^ 2) =
      ∑ p ∈ F, ∑' zt : D4Int, wR R ((1 / 2 : ℝ) • intVec zt.1) ^ 2 *
        (ind X' (zt.1 + p.1) - ind X' (zt.1 + p.1 + 2 • p.2)) ^ 2 := by
    simp_rw [Finset.mul_sum]
    exact Summable.tsum_finsetSum fun p _ => hsum_term p
  rw [hswap]
  calc ∑ p ∈ F, ∑' zt : D4Int, wR R ((1 / 2 : ℝ) • intVec zt.1) ^ 2 *
          (ind X' (zt.1 + p.1) - ind X' (zt.1 + p.1 + 2 • p.2)) ^ 2
      ≤ ∑ p ∈ F, ∑' zt : Fin 4 → ℤ, wR R ((1 / 2 : ℝ) • intVec zt) ^ 2 *
          (ind X' (zt + p.1) - ind X' (zt + p.1 + 2 • p.2)) ^ 2 := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [tsum_subtype D4Int (fun zt => wR R ((1 / 2 : ℝ) • intVec zt) ^ 2 *
          (ind X' (zt + p.1) - ind X' (zt + p.1 + 2 • p.2)) ^ 2)]
        have hsum_full : Summable (fun zt : Fin 4 → ℤ => wR R ((1 / 2 : ℝ) • intVec zt) ^ 2 *
            (ind X' (zt + p.1) - ind X' (zt + p.1 + 2 • p.2)) ^ 2) :=
          Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
            (fun zt => mul_le_of_le_one_right (sq_nonneg _) (ind_diff_sq_le_one X' _ _)) hsum_wR2
        exact (hsum_full.indicator D4Int).tsum_le_tsum (fun z => by
          by_cases hz : z ∈ D4Int
          · rw [Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem hz]; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)) hsum_full
    _ ≤ ∑ _p ∈ F, B := Finset.sum_le_sum hB
    _ = (F.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma pigeonhole_D4Int {X' : Config} (hinj : Function.Injective X'.pos)
    (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4) (hGap : X'.UnitGap)
    (R : ℝ) (hR : 1 ≤ R) (F : Finset ((Fin 4 → ℤ) × (Fin 4 → ℤ)))
    (hupper : (∑' zt : {z : Fin 4 → ℤ | Even (∑ i : Fin 4, z i)},
        wR R ((1 / 2 : ℝ) • intVec zt.1) ^ 2 *
          ∑ p ∈ F, (ind X' (zt.1 + p.1) - ind X' (zt.1 + p.1 + 2 • p.2)) ^ 2) ≤
      (1 / 4 : ℝ) * R ^ 4 * I₂) :
    ∃ zt : Fin 4 → ℤ, Even (∑ i : Fin 4, zt i) ∧
      ∀ p ∈ F, ind X' (zt + p.1) = ind X' (zt + p.1 + 2 • p.2) := by
  have hRpos : 0 < R := by linarith
  have hD4_lower := D4Int_wR_sq_lower hinj hHalf hGap R hR
  have hsum_wR2_sub : Summable (fun zt : {z : Fin 4 → ℤ | Even (∑ i : Fin 4, z i)} =>
      wR R ((1 / 2 : ℝ) • intVec zt.1) ^ 2) :=
    (summable_wR_sq_half_intVec R hRpos).comp_injective Subtype.val_injective
  have hex_zt : ∃ zt : {z : Fin 4 → ℤ | Even (∑ i : Fin 4, z i)},
      ∑ p ∈ F, (ind X' (zt.1 + p.1) - ind X' (zt.1 + p.1 + 2 • p.2)) ^ 2 < 1 := by
    by_contra hall; push Not at hall
    have hsum_R : Summable (fun zt : {z : Fin 4 → ℤ | Even (∑ i : Fin 4, z i)} =>
        wR R ((1 / 2 : ℝ) • intVec zt.1) ^ 2 *
          ∑ p ∈ F, (ind X' (zt.1 + p.1) - ind X' (zt.1 + p.1 + 2 • p.2)) ^ 2) := by
      simp_rw [Finset.mul_sum]
      exact summable_sum fun p _ =>
        Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (fun zt => mul_le_of_le_one_right (sq_nonneg _) (ind_diff_sq_le_one X' _ _)) hsum_wR2_sub
    have hge : (∑' zt : {z : Fin 4 → ℤ | Even (∑ i : Fin 4, z i)},
          wR R ((1 / 2 : ℝ) • intVec zt.1) ^ 2) ≤
        ∑' zt : {z : Fin 4 → ℤ | Even (∑ i : Fin 4, z i)},
          wR R ((1 / 2 : ℝ) • intVec zt.1) ^ 2 *
            ∑ p ∈ F, (ind X' (zt.1 + p.1) - ind X' (zt.1 + p.1 + 2 • p.2)) ^ 2 :=
      hsum_wR2_sub.tsum_le_tsum (fun zt => le_mul_of_one_le_right (sq_nonneg _) (hall zt)) hsum_R
    have hchain : (R ^ 4 / 2) * I₂ ≤ (1 / 4 : ℝ) * R ^ 4 * I₂ := (hD4_lower.trans hge).trans hupper
    have hR4I : 0 < R ^ 4 * I₂ := mul_pos (pow_pos hRpos 4) I₂_pos
    linarith
  obtain ⟨⟨zt, hzt_ev⟩, hzt_lt⟩ := hex_zt
  refine ⟨zt, hzt_ev, fun p hp => ?_⟩
  have hsingle : (ind X' (zt + p.1) - ind X' (zt + p.1 + 2 • p.2)) ^ 2 ≤
      ∑ q ∈ F, (ind X' (zt + q.1) - ind X' (zt + q.1 + 2 • q.2)) ^ 2 :=
    Finset.single_le_sum (f := fun q : (Fin 4 → ℤ) × (Fin 4 → ℤ) =>
      (ind X' (zt + q.1) - ind X' (zt + q.1 + 2 • q.2)) ^ 2)
      (fun _ _ => sq_nonneg _) hp
  have hlt1 : (ind X' (zt + p.1) - ind X' (zt + p.1 + 2 • p.2)) ^ 2 < 1 := lt_of_le_of_lt hsingle hzt_lt
  unfold ind at hlt1 ⊢
  split_ifs at hlt1 ⊢ <;> first | rfl | norm_num at hlt1

private lemma exists_local_periodic_shift {X' : Config} (hTwo : TwoShellLemmaStmt)
    (hinj : Function.Injective X'.pos) (hHalf : ∀ i : X'.Site, X'.pos i ∈ HalfD4)
    (hGap : X'.UnitGap) (k : ℕ) :
    ∃ zt : Fin 4 → ℤ, Even (∑ i : Fin 4, zt i) ∧
      ∀ zy ∈ D4Box k, ∀ zv ∈ D4Box k,
        ind X' (zt + zy) = ind X' (zt + zy + 2 • zv) := by
  let F : Finset ((Fin 4 → ℤ) × (Fin 4 → ℤ)) := D4Box k ×ˢ D4Box k
  have hF_ne : F.Nonempty := ⟨(0, 0), Finset.mem_product.mpr ⟨zero_mem_D4Box k, zero_mem_D4Box k⟩⟩
  have hF_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF_ne.card_pos
  have hε_pos : 0 < (1 / 4 : ℝ) / (F.card : ℝ) := by positivity
  have hex_R : ∀ p : (Fin 4 → ℤ) × (Fin 4 → ℤ), p ∈ F →
      ∃ R₀ : ℝ, 4 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
        ∑' zt : Fin 4 → ℤ, wR R ((1 / 2 : ℝ) • intVec zt) ^ 2 *
          (ind X' (zt + p.1) - ind X' (zt + p.1 + 2 • p.2)) ^ 2 ≤
          ((1 / 4 : ℝ) / (F.card : ℝ)) * R ^ 4 * I₂ := by
    intro p hp
    have hev : Even (∑ i : Fin 4, p.2 i) :=
      Int.even_iff.mpr (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    exact ind_diff_weighted_eventually_small hTwo hinj hHalf hGap p.1 p.2 hev hε_pos
  have hex_all : ∃ R : ℝ, 4 ≤ R ∧ ∀ p ∈ F,
      ∑' zt : Fin 4 → ℤ, wR R ((1 / 2 : ℝ) • intVec zt) ^ 2 *
        (ind X' (zt + p.1) - ind X' (zt + p.1 + 2 • p.2)) ^ 2 ≤
        ((1 / 4 : ℝ) / (F.card : ℝ)) * R ^ 4 * I₂ := by
    let Rfn : (Fin 4 → ℤ) × (Fin 4 → ℤ) → ℝ := fun p =>
      if hp : p ∈ F then (hex_R p hp).choose else 4
    refine ⟨max 4 (F.sup' hF_ne Rfn), le_max_left _ _, fun p hp => ?_⟩
    exact (hex_R p hp).choose_spec.2 _ ((show (hex_R p hp).choose = Rfn p by simp [Rfn, hp]).le.trans
      ((Finset.le_sup' Rfn hp).trans (le_max_right _ _)))
  obtain ⟨R, hR4, hR_ge⟩ := hex_all
  have hRpos : 0 < R := by linarith
  have hupper : (∑' zt : {z : Fin 4 → ℤ | Even (∑ i : Fin 4, z i)},
        wR R ((1 / 2 : ℝ) • intVec zt.1) ^ 2 *
          ∑ p ∈ F, (ind X' (zt.1 + p.1) - ind X' (zt.1 + p.1 + 2 • p.2)) ^ 2) ≤
      (1 / 4 : ℝ) * R ^ 4 * I₂ := by
    have h1 := D4Int_weighted_finset_upper X' R hRpos F hR_ge
    have h2 : (F.card : ℝ) * (((1 / 4 : ℝ) / (F.card : ℝ)) * R ^ 4 * I₂) = (1 / 4 : ℝ) * R ^ 4 * I₂ := by
      field_simp [hF_pos.ne']
    linarith
  obtain ⟨zt, hzt_ev, hzt_F⟩ := pigeonhole_D4Int hinj hHalf hGap R (by linarith) F hupper
  exact ⟨zt, hzt_ev, fun zy hzy zv hzv => hzt_F (zy, zv) (Finset.mem_product.mpr ⟨hzy, hzv⟩)⟩

/-! ### Step 5b: `HalfD4` discreteness, vague limit `Y` is `D4`-periodic, and `Y.IsD4Translate` -/

private lemma HalfD4_dist_ge_half {x y : E4} (hx : x ∈ HalfD4) (hy : y ∈ HalfD4) (hne : x ≠ y) :
    1 / 2 ≤ dist x y := by
  obtain ⟨zx, _, rfl⟩ := (HalfD4_iff_exists_intVec x).mp hx
  obtain ⟨zy, _, rfl⟩ := (HalfD4_iff_exists_intVec y).mp hy
  have hdiff : ∃ i : Fin 4, zx i ≠ zy i := by
    by_contra hall; push Not at hall
    exact hne (by congr 1; ext i; simp [intVec, hall i])
  obtain ⟨i₀, hi₀⟩ := hdiff
  have habs : (1 : ℝ) ≤ |(zx i₀ : ℝ) - (zy i₀ : ℝ)| := by
    have : (1 : ℤ) ≤ |zx i₀ - zy i₀| := Int.one_le_abs (sub_ne_zero.mpr hi₀)
    exact_mod_cast this
  rw [dist_eq_norm]
  have hcoord : |((1 / 2 : ℝ) • intVec zx - (1 / 2 : ℝ) • intVec zy) i₀| ≤
      ‖(1 / 2 : ℝ) • intVec zx - (1 / 2 : ℝ) • intVec zy‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((1 / 2 : ℝ) • intVec zx - (1 / 2 : ℝ) • intVec zy) i₀
  have hval : |((1 / 2 : ℝ) • intVec zx - (1 / 2 : ℝ) • intVec zy) i₀| =
      (1 / 2 : ℝ) * |(zx i₀ : ℝ) - (zy i₀ : ℝ)| := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, intVec]
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

private lemma HalfD4_isClosed : IsClosed HalfD4 := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro y hy
  by_cases h2 : ∀ i : Fin 4, ∃ z : ℤ, 2 * y i = (z : ℝ)
  · -- 2y ∈ ℤ⁴ but not in D4, so every point of HalfD4 differs by ≥ 1/2
    refine ⟨1 / 4, by norm_num, fun x hx hmem => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hx
    obtain ⟨z, hz_ev, rfl⟩ := (HalfD4_iff_exists_intVec x).mp hmem
    choose zy hzy using h2
    have hneq : z ≠ zy := by
      intro heq; subst heq
      apply hy
      rw [HalfD4_iff_exists_intVec]
      refine ⟨z, hz_ev, ?_⟩
      ext i; simp only [PiLp.smul_apply, smul_eq_mul, intVec]; linarith [hzy i]
    have hex : ∃ i : Fin 4, z i ≠ zy i := by
      by_contra hall; push Not at hall; exact hneq (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have habs : (1 : ℝ) ≤ |(z i₀ : ℝ) - (zy i₀ : ℝ)| := by
      have : (1 : ℤ) ≤ |z i₀ - zy i₀| := Int.one_le_abs (sub_ne_zero.mpr hi₀)
      exact_mod_cast this
    have hcoord : |((1 / 2 : ℝ) • intVec z - y) i₀| ≤ ‖(1 / 2 : ℝ) • intVec z - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((1 / 2 : ℝ) • intVec z - y) i₀
    have hval : |((1 / 2 : ℝ) • intVec z - y) i₀| = (1 / 2 : ℝ) * |(z i₀ : ℝ) - (zy i₀ : ℝ)| := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, intVec]
      have : (1 / 2 : ℝ) * (z i₀ : ℝ) - y i₀ = (1 / 2 : ℝ) * ((z i₀ : ℝ) - (zy i₀ : ℝ)) := by
        linarith [hzy i₀]
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  · push Not at h2
    obtain ⟨i₀, hi₀⟩ := h2
    let f : ℝ := 2 * y i₀ - (⌊2 * y i₀⌋ : ℝ)
    have hf0 : 0 < f := by
      have hge : 0 ≤ f := sub_nonneg.mpr (Int.floor_le _)
      refine lt_of_le_of_ne hge fun h0 => hi₀ ⌊2 * y i₀⌋ (by linarith)
    have hf1 : f < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
    let δ : ℝ := min f (1 - f) / 4
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    refine ⟨δ, hδ, fun x hx hmem => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hx
    obtain ⟨z, _, rfl⟩ := (HalfD4_iff_exists_intVec x).mp hmem
    have hcoord : |((1 / 2 : ℝ) • intVec z - y) i₀| < δ := by
      have h1 : |((1 / 2 : ℝ) • intVec z - y) i₀| ≤ ‖(1 / 2 : ℝ) • intVec z - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((1 / 2 : ℝ) • intVec z - y) i₀
      exact h1.trans_lt hx
    have h2dist : |(z i₀ : ℝ) - 2 * y i₀| < 2 * δ := by
      have : (z i₀ : ℝ) - 2 * y i₀ = 2 * ((1 / 2 : ℝ) • intVec z - y) i₀ := by
        simp [intVec]; ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    obtain ⟨hlo, hhi⟩ := abs_lt.mp h2dist
    have hδ1 : 2 * δ ≤ f := by dsimp only [δ]; linarith [min_le_left f (1 - f)]
    have hδ2 : 2 * δ ≤ 1 - f := by dsimp only [δ]; linarith [min_le_right f (1 - f)]
    have hlt1 : (⌊2 * y i₀⌋ : ℤ) < z i₀ := by
      have : ((⌊2 * y i₀⌋ : ℤ) : ℝ) < (z i₀ : ℝ) := by dsimp only [f] at hδ1; linarith
      exact_mod_cast this
    have hlt2 : z i₀ < (⌊2 * y i₀⌋ : ℤ) + 1 := by
      have : (z i₀ : ℝ) < (((⌊2 * y i₀⌋ : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast; dsimp only [f] at hδ2; linarith
      exact_mod_cast this
    omega

private lemma tsum_bump_eq_ind_on_HalfD4 {W : Config} (hinj : Function.Injective W.pos)
    (hHalf : ∀ i : W.Site, W.pos i ∈ HalfD4) {p : E4} (hp : p ∈ HalfD4) :
    (∑' i : W.Site, max (0 : ℝ) (1 - 4 * dist (W.pos i) p)) =
      if p ∈ Set.range W.pos then 1 else 0 := by
  let φ : E4 → ℝ := fun x => max (0 : ℝ) (1 - 4 * dist x p)
  have hzero : ∀ i : W.Site, W.pos i ≠ p → φ (W.pos i) = 0 := fun i hne => by
    dsimp only [φ]
    have hge : 1 / 2 ≤ dist (W.pos i) p := HalfD4_dist_ge_half (hHalf i) hp hne
    exact max_eq_left (by linarith)
  by_cases hmem : p ∈ Set.range W.pos
  · simp only [hmem, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := hmem
    rw [tsum_eq_single i₀]
    · simp [hi₀]
    · intro i hne; exact hzero i fun heq => hne (hinj (heq.trans hi₀.symm))
  · simp only [hmem, ↓reduceIte]
    have hall : ∀ i : W.Site, φ (W.pos i) = 0 := fun i =>
      hzero i fun heq => hmem ⟨i, heq⟩
    simp [φ, hall]

private def Q2 : Set E4 :=
  {x : E4 | ∀ i : Fin 4, x i ∈ Set.Ico (0 : ℝ) 2}

private lemma Q2_measurable : MeasurableSet Q2 := by
  have heq : Q2 = ⋂ i : Fin 4, (fun x : E4 => x i) ⁻¹' Set.Ico (0 : ℝ) 2 := by
    ext x; simp [Q2]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    (PiLp.continuous_apply 2 (fun _ => ℝ) i).measurable measurableSet_Ico

private lemma volume_real_Q2 : volume.real Q2 = 16 := by
  have h1 : (∫ x in Q2, (1 : ℝ)) = 16 := by
    rw [← integral_indicator Q2_measurable]
    let f : Fin 4 → ℝ → ℝ := fun _ t => (Set.Ico (0 : ℝ) 2).indicator (fun _ => (1 : ℝ)) t
    have hind : Q2.indicator (fun _ : E4 => (1 : ℝ)) = fun x : E4 => ∏ k : Fin 4, f k (x k) := by
      ext x
      by_cases hx : x ∈ Q2
      · rw [Set.indicator_of_mem hx]
        symm
        exact Finset.prod_eq_one fun k _ => Set.indicator_of_mem (hx k) _
      · rw [Set.indicator_of_notMem hx]
        have hex : ∃ k : Fin 4, x k ∉ Set.Ico (0 : ℝ) 2 := by
          by_contra hall; push Not at hall; exact hx hall
        obtain ⟨k₀, hk₀⟩ := hex
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ k₀) (Set.indicator_of_notMem hk₀ _)
    rw [hind, e4_integral_prod_real]
    have h1d : ∀ k : Fin 4, ∫ t : ℝ, f k t = 2 := fun _ => by
      dsimp only [f]
      rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    simp_rw [h1d]
    norm_num
  rw [setIntegral_const, smul_eq_mul, mul_one] at h1
  exact h1

private lemma wR_L1_shift_Q2 :
    ∃ CL1 : ℝ, 0 ≤ CL1 ∧ ∀ R : ℝ, 4 ≤ R → ∀ a t : E4, a ∈ Q2 → t ∈ Q2 →
      ∑' m : Fin 4 → ℤ, |wR R (a + (2 : ℝ) • intVec m) - wR R (t + (2 : ℝ) • intVec m)| ≤
        CL1 * R ^ 3 := by
  obtain ⟨B₁, hB₁, hpt⟩ := wR_shift_pointwise_bound
  obtain ⟨C4, hC4_pos, hC4⟩ := tsum_int4_inv_one_add_div_pow8
  refine ⟨256 * (256 * B₁ * 4) * C4, by positivity, fun R hR a t ha ht => ?_⟩
  have hRpos : 0 < R := by linarith
  have hnorm_at : ‖a - t‖ ≤ 4 := by
    have hsq : ‖a - t‖ ^ 2 ≤ 16 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin 4, ‖(a - t) i‖ ^ 2
          ≤ ∑ _i : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun i _ => by
            obtain ⟨ha1, ha2⟩ := ha i; obtain ⟨ht1, ht2⟩ := ht i
            rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; nlinarith
        _ = 16 := by simp; norm_num
    nlinarith [norm_nonneg (a - t)]
  have hnorm_t : ‖t‖ ≤ 4 := by
    have hsq : ‖t‖ ^ 2 ≤ 16 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin 4, ‖t i‖ ^ 2
          ≤ ∑ _i : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun i _ => by
            obtain ⟨ht1, ht2⟩ := ht i
            rw [Real.norm_eq_abs, sq_abs]; nlinarith
        _ = 16 := by simp; norm_num
    nlinarith [norm_nonneg t]
  have hdom : Summable (fun m : Fin 4 → ℤ =>
      (256 * (256 * B₁ * 4) / R) * ((1 : ℝ) / (1 + ‖intVec m‖ / R) ^ 8)) :=
    ((summable_int4_inv_one_add_pow8 (1 / R) (by positivity)).mul_left _).congr
      fun m => by congr 3; ring
  have hle_pt : ∀ m : Fin 4 → ℤ,
      |wR R (a + (2 : ℝ) • intVec m) - wR R (t + (2 : ℝ) • intVec m)| ≤
      (256 * (256 * B₁ * 4) / R) * ((1 : ℝ) / (1 + ‖intVec m‖ / R) ^ 8) := fun m => by
    have h1 := hpt R (t + (2 : ℝ) • intVec m) (a - t) hRpos (hnorm_at.trans hR)
    have hadd : t + (2 : ℝ) • intVec m + (a - t) = a + (2 : ℝ) • intVec m := by abel
    rw [hadd] at h1
    have htri : ‖(2 : ℝ) • intVec m‖ ≤ ‖t + (2 : ℝ) • intVec m‖ + ‖t‖ := by
      have := norm_sub_le (t + (2 : ℝ) • intVec m) t
      simpa only [add_sub_cancel_left] using this
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
    have hcomp : 1 + ‖intVec m‖ / R ≤ 2 * (1 + ‖t + (2 : ℝ) • intVec m‖ / R) := by
      have hdiv : ‖intVec m‖ / R ≤ (‖t + (2 : ℝ) • intVec m‖ + 4) / R := by
        apply div_le_div_of_nonneg_right _ hRpos.le
        linarith [norm_nonneg (intVec m)]
      have h4R : 4 / R ≤ 1 := (div_le_one hRpos).mpr hR
      have hnn : 0 ≤ ‖t + (2 : ℝ) • intVec m‖ / R := by positivity
      rw [add_div] at hdiv
      linarith
    have hpow : (1 + ‖intVec m‖ / R) ^ 8 ≤ 256 * (1 + ‖t + (2 : ℝ) • intVec m‖ / R) ^ 8 := by
      have := pow_le_pow_left₀ (by positivity) hcomp 8
      rw [mul_pow] at this; norm_num at this; linarith
    calc |wR R (a + (2 : ℝ) • intVec m) - wR R (t + (2 : ℝ) • intVec m)|
        ≤ (256 * B₁ * ‖a - t‖ / R) / (1 + ‖t + (2 : ℝ) • intVec m‖ / R) ^ 8 := h1
      _ ≤ (256 * B₁ * 4 / R) / (1 + ‖t + (2 : ℝ) • intVec m‖ / R) ^ 8 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply div_le_div_of_nonneg_right _ hRpos.le
          nlinarith
      _ ≤ (256 * (256 * B₁ * 4) / R) / (1 + ‖intVec m‖ / R) ^ 8 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc (256 * B₁ * 4 / R) * (1 + ‖intVec m‖ / R) ^ 8
              ≤ (256 * B₁ * 4 / R) * (256 * (1 + ‖t + (2 : ℝ) • intVec m‖ / R) ^ 8) :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
            _ = (256 * (256 * B₁ * 4) / R) * (1 + ‖t + (2 : ℝ) • intVec m‖ / R) ^ 8 := by ring
      _ = (256 * (256 * B₁ * 4) / R) * (1 / (1 + ‖intVec m‖ / R) ^ 8) := by ring
  have hsum_lhs : Summable (fun m : Fin 4 → ℤ =>
      |wR R (a + (2 : ℝ) • intVec m) - wR R (t + (2 : ℝ) • intVec m)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle_pt hdom
  calc ∑' m : Fin 4 → ℤ, |wR R (a + (2 : ℝ) • intVec m) - wR R (t + (2 : ℝ) • intVec m)|
      ≤ ∑' m : Fin 4 → ℤ, (256 * (256 * B₁ * 4) / R) * ((1 : ℝ) / (1 + ‖intVec m‖ / R) ^ 8) :=
        hsum_lhs.tsum_le_tsum hle_pt hdom
    _ = (256 * (256 * B₁ * 4) / R) * ∑' m : Fin 4 → ℤ, (1 : ℝ) / (1 + ‖intVec m‖ / R) ^ 8 :=
        tsum_mul_left
    _ ≤ (256 * (256 * B₁ * 4) / R) * (C4 * R ^ 4) :=
        mul_le_mul_of_nonneg_left (hC4 R (by linarith)) (by positivity)
    _ = 256 * (256 * B₁ * 4) * C4 * R ^ 3 := by field_simp [hRpos.ne']

private lemma summable_wR_shift_2m (R : ℝ) (hR : 4 ≤ R) (t : E4) (ht : t ∈ Q2) :
    Summable (fun m : Fin 4 → ℤ => wR R (t + (2 : ℝ) • intVec m)) := by
  have hRpos : 0 < R := by linarith
  let f : 𝓢(E4, ℂ) := 𝓕 g₀
  let B : ℝ := (2 : ℝ) ^ 8 * ((Finset.Iic (8, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  have hdec (x : E4) : (1 + ‖x‖) ^ 8 * ‖f x‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_zero] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (8, 0)) (k := 8) (n := 0)
        le_rfl le_rfl f x
  have hB : 0 ≤ B := le_trans (by positivity) (hdec 0)
  have hnorm_t : ‖t‖ ≤ 4 := by
    have hsq : ‖t‖ ^ 2 ≤ 16 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin 4, ‖t i‖ ^ 2 ≤ ∑ _i : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun i _ => by
            obtain ⟨ht1, ht2⟩ := ht i; rw [Real.norm_eq_abs, sq_abs]; nlinarith
        _ = 16 := by simp; norm_num
    nlinarith [norm_nonneg t]
  refine Summable.of_nonneg_of_le (fun _ => wR_nonneg R _) (fun m => ?_)
    ((summable_int4_inv_one_add_pow8 (1 / R) (by positivity)).mul_left (256 * B))
  have htri : ‖(2 : ℝ) • intVec m‖ ≤ ‖t + (2 : ℝ) • intVec m‖ + ‖t‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (t + (2 : ℝ) • intVec m) t
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
  have hcomp : 1 + (1 / R) * ‖intVec m‖ ≤ 2 * (1 + ‖(1 / R) • (t + (2 : ℝ) • intVec m)‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div, one_div_mul_eq_div]
    have h4R : 4 / R ≤ 1 := (div_le_one hRpos).mpr hR
    have hdiv : ‖intVec m‖ / R ≤ (‖t + (2 : ℝ) • intVec m‖ + 4) / R :=
      div_le_div_of_nonneg_right (by linarith [norm_nonneg (intVec m)]) hRpos.le
    have hnn : 0 ≤ ‖t + (2 : ℝ) • intVec m‖ / R := by positivity
    rw [add_div] at hdiv; linarith
  have hpow : (1 + (1 / R) * ‖intVec m‖) ^ 8 ≤
      256 * (1 + ‖(1 / R) • (t + (2 : ℝ) • intVec m)‖) ^ 8 := by
    have h1 := pow_le_pow_left₀ (by positivity) hcomp 8
    rw [mul_pow] at h1
    have h256 : (2 : ℝ) ^ 8 = 256 := by norm_num
    rw [h256] at h1; exact h1
  have h1 := hdec ((1 / R) • (t + (2 : ℝ) • intVec m))
  have hle_w : wR R (t + (2 : ℝ) • intVec m) ≤ ‖f ((1 / R) • (t + (2 : ℝ) • intVec m))‖ :=
    Complex.re_le_norm _
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  calc wR R (t + (2 : ℝ) • intVec m) * (1 + 1 / R * ‖intVec m‖) ^ 8
      ≤ ‖f ((1 / R) • (t + (2 : ℝ) • intVec m))‖ *
          (256 * (1 + ‖(1 / R) • (t + (2 : ℝ) • intVec m)‖) ^ 8) :=
        mul_le_mul hle_w hpow (by positivity) (norm_nonneg _)
    _ = 256 * ((1 + ‖(1 / R) • (t + (2 : ℝ) • intVec m)‖) ^ 8 *
          ‖f ((1 / R) • (t + (2 : ℝ) • intVec m))‖) := by ring
    _ ≤ 256 * B := mul_le_mul_of_nonneg_left h1 (by norm_num)

private lemma integral_Q2_tsum_wR (R : ℝ) (hR : 0 < R) :
    (∫ t in Q2, ∑' m : Fin 4 → ℤ, wR R (t + (2 : ℝ) • intVec m)) = R ^ 4 * I₁ := by
  have hint_wR : Integrable (wR R) volume := by
    have h1 : Integrable (fun x : E4 => ((𝓕 (gR R hR)) x).re) volume :=
      Complex.reCLM.integrable_comp ((𝓕 (gR R hR)).integrable (μ := volume))
    exact h1.congr (Eventually.of_forall fun x => by dsimp only; rw [fourier_gR, Complex.ofReal_re])
  let Q2m : (Fin 4 → ℤ) → Set E4 := fun m => (fun t : E4 => t + (2 : ℝ) • intVec m) '' Q2
  have hQ2m_eq : ∀ m : Fin 4 → ℤ, Q2m m = (fun x : E4 => x - (2 : ℝ) • intVec m) ⁻¹' Q2 := fun m => by
    ext x; simp only [Q2m, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨t, ht, rfl⟩; simpa only [add_sub_cancel_right] using ht
    · intro hx; exact ⟨x - (2 : ℝ) • intVec m, hx, sub_add_cancel _ _⟩
  have hQ2m_meas : ∀ m : Fin 4 → ℤ, MeasurableSet (Q2m m) := fun m => by
    rw [hQ2m_eq m]; exact (measurable_sub_const _) Q2_measurable
  have hQ2m_disj : Pairwise (fun m₁ m₂ => Disjoint (Q2m m₁) (Q2m m₂)) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    rintro x ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    apply hne; ext i
    have hi := congr_arg (fun v : E4 => v i) heq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec] at hi
    obtain ⟨h1a, h1b⟩ := ht₁ i; obtain ⟨h2a, h2b⟩ := ht₂ i
    have hlt : |(m₁ i : ℝ) - (m₂ i : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have hltZ : |m₁ i - m₂ i| < 1 := by exact_mod_cast (show |((m₁ i - m₂ i : ℤ) : ℝ)| < 1 by push_cast; exact hlt)
    have h0 := Int.abs_lt_one_iff.mp hltZ
    omega
  have hQ2m_cover : (⋃ m : Fin 4 → ℤ, Q2m m) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let m : Fin 4 → ℤ := fun i => ⌊x i / 2⌋
    refine ⟨m, x - (2 : ℝ) • intVec m, ?_, sub_add_cancel _ _⟩
    intro i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, intVec, m]
    constructor
    · have := Int.floor_le (x i / 2); linarith
    · have := Int.lt_floor_add_one (x i / 2); linarith
  have hshift_int : ∀ m : Fin 4 → ℤ,
      (∫ t in Q2, wR R (t + (2 : ℝ) • intVec m)) = ∫ x in Q2m m, wR R x := fun m => by
    rw [← integral_indicator Q2_measurable, ← integral_indicator (hQ2m_meas m),
        ← integral_add_right_eq_self ((Q2m m).indicator (wR R)) ((2 : ℝ) • intVec m)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    have hmem : t + (2 : ℝ) • intVec m ∈ Q2m m ↔ t ∈ Q2 := by
      rw [hQ2m_eq m]; simp
    by_cases ht : t ∈ Q2
    · rw [Set.indicator_of_mem (hmem.mpr ht), Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem (mt hmem.mp ht), Set.indicator_of_notMem ht]
  have hshift_lint : ∀ m : Fin 4 → ℤ,
      (∫⁻ t in Q2, ‖wR R (t + (2 : ℝ) • intVec m)‖ₑ) = ∫⁻ x in Q2m m, ‖wR R x‖ₑ := fun m => by
    rw [← lintegral_indicator Q2_measurable, ← lintegral_indicator (hQ2m_meas m),
        ← lintegral_add_right_eq_self ((Q2m m).indicator (fun x => ‖wR R x‖ₑ)) ((2 : ℝ) • intVec m)]
    refine lintegral_congr fun t => ?_
    have hmem : t + (2 : ℝ) • intVec m ∈ Q2m m ↔ t ∈ Q2 := by
      rw [hQ2m_eq m]; simp
    by_cases ht : t ∈ Q2
    · rw [Set.indicator_of_mem (hmem.mpr ht), Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem (mt hmem.mp ht), Set.indicator_of_notMem ht]
  have hsum_lint : (∑' m : Fin 4 → ℤ, ∫⁻ t in Q2, ‖wR R (t + (2 : ℝ) • intVec m)‖ₑ) ≠ ⊤ := by
    simp_rw [hshift_lint]
    rw [← lintegral_iUnion hQ2m_meas hQ2m_disj, hQ2m_cover, Measure.restrict_univ]
    exact hint_wR.2.ne
  have hmeas : ∀ m : Fin 4 → ℤ, AEStronglyMeasurable (fun t : E4 => wR R (t + (2 : ℝ) • intVec m))
      (volume.restrict Q2) := fun m =>
    ((wR_continuous R).comp (continuous_id.add continuous_const)).aestronglyMeasurable
  rw [integral_tsum hmeas hsum_lint]
  simp_rw [hshift_int]
  rw [← integral_iUnion hQ2m_meas hQ2m_disj (by rw [hQ2m_cover]; exact hint_wR.integrableOn),
      hQ2m_cover, Measure.restrict_univ]
  unfold wR
  rw [integral_comp_smul_E4 (1 / R) (by positivity) w, smul_eq_mul, integral_w_eq_I₁]
  field_simp [hR.ne']

private lemma wR_Q2_avg_approx :
    ∃ CL1 : ℝ, 0 ≤ CL1 ∧ ∀ R : ℝ, 4 ≤ R → ∀ a : E4, a ∈ Q2 →
      |16 * (∑' m : Fin 4 → ℤ, wR R (a + (2 : ℝ) • intVec m)) - R ^ 4 * I₁| ≤
        16 * CL1 * R ^ 3 := by
  obtain ⟨CL1, hCL1_nn, hL1⟩ := wR_L1_shift_Q2
  refine ⟨CL1, hCL1_nn, fun R hR a haQ => ?_⟩
  have hRpos : 0 < R := by linarith
  have hfinQ2 : volume Q2 < ⊤ := by
    have hsub' : Q2 ⊆ Metric.closedBall (0 : E4) 4 := fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ 16 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin 4, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun i _ => by
              obtain ⟨h1, h2⟩ := hx i; rw [Real.norm_eq_abs, sq_abs]; nlinarith
          _ = 16 := by simp; norm_num
      nlinarith [norm_nonneg x]
    exact (measure_mono hsub').trans_lt measure_closedBall_lt_top
  have : IsFiniteMeasure (volume.restrict Q2) := ⟨by simpa using hfinQ2⟩
  let Ca : ℝ := ∑' m : Fin 4 → ℤ, wR R (a + (2 : ℝ) • intVec m)
  have hsum_a : Summable (fun m : Fin 4 → ℤ => wR R (a + (2 : ℝ) • intVec m)) :=
    summable_wR_shift_2m R hR a haQ
  have hpt_bd : ∀ t ∈ Q2,
      ‖Ca - ∑' m : Fin 4 → ℤ, wR R (t + (2 : ℝ) • intVec m)‖ ≤ CL1 * R ^ 3 := by
    intro t ht
    rw [Real.norm_eq_abs]
    have hsum_t : Summable (fun m : Fin 4 → ℤ => wR R (t + (2 : ℝ) • intVec m)) :=
      summable_wR_shift_2m R hR t ht
    dsimp only [Ca]
    rw [← Summable.tsum_sub hsum_a hsum_t]
    have hnorm_sum := norm_tsum_le_tsum_norm (hsum_a.sub hsum_t).norm
    simp only [Real.norm_eq_abs] at hnorm_sum
    exact hnorm_sum.trans (hL1 R hR a t haQ ht)
  have hCa_int : (∫ _t in Q2, Ca) = 16 * Ca := by
    rw [setIntegral_const, smul_eq_mul, volume_real_Q2]
  have hint_t : IntegrableOn (fun t : E4 => ∑' m : Fin 4 → ℤ, wR R (t + (2 : ℝ) • intVec m))
      Q2 volume := by
    have hmeas_sum : Measurable (fun t : E4 => ∑' m : Fin 4 → ℤ, wR R (t + (2 : ℝ) • intVec m)) :=
      Measurable.tsum fun m => ((wR_continuous R).comp (continuous_id.add continuous_const)).measurable
    refine Integrable.of_bound hmeas_sum.aestronglyMeasurable (Ca + CL1 * R ^ 3)
      ((ae_restrict_mem Q2_measurable).mono fun t ht => ?_)
    have h1 := hpt_bd t ht
    rw [Real.norm_eq_abs] at h1 ⊢
    rw [abs_of_nonneg (tsum_nonneg fun _ => wR_nonneg R _)]
    linarith [(abs_le.mp h1).1]
  have hsub : 16 * Ca - R ^ 4 * I₁ =
      ∫ t in Q2, (Ca - ∑' m : Fin 4 → ℤ, wR R (t + (2 : ℝ) • intVec m)) := by
    rw [integral_sub (integrable_const Ca) hint_t, hCa_int, integral_Q2_tsum_wR R hRpos]
  rw [hsub]
  calc |∫ t in Q2, (Ca - ∑' m : Fin 4 → ℤ, wR R (t + (2 : ℝ) • intVec m))|
      = ‖∫ t in Q2, (Ca - ∑' m : Fin 4 → ℤ, wR R (t + (2 : ℝ) • intVec m))‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ (CL1 * R ^ 3) * (volume.restrict Q2).real Set.univ :=
        norm_integral_le_of_norm_le_const ((ae_restrict_mem Q2_measurable).mono hpt_bd)
    _ = 16 * CL1 * R ^ 3 := by
        rw [show (volume.restrict Q2).real Set.univ = volume.real Q2 by
          simp [Measure.real], volume_real_Q2]; ring

private lemma periodic_unitGap_Q2_card {Y : Config}
    (hinj : Function.Injective Y.pos) (hHalf : ∀ j : Y.Site, Y.pos j ∈ HalfD4)
    (hGap : Y.UnitGap)
    (hper : ∀ y ∈ HalfD4, ∀ v ∈ D4, y ∈ Set.range Y.pos ↔ y + v ∈ Set.range Y.pos)
    (A : Finset E4) (hA_mem : ∀ a : E4, a ∈ A ↔ a ∈ Set.range Y.pos ∧ a ∈ Q2) :
    A.card = 8 := by
  have h2m_D4 : ∀ m : Fin 4 → ℤ, (2 : ℝ) • intVec m ∈ D4 := fun m =>
    ⟨fun i => 2 * m i, fun i => by simp [intVec], by
      rw [← Finset.mul_sum]; exact ⟨∑ i : Fin 4, m i, by ring⟩⟩
  obtain ⟨CL1, hCL1_nn, hper_a_all⟩ := wR_Q2_avg_approx
  have hex_decomp : ∀ j : Y.Site, ∃! p : A × (Fin 4 → ℤ), Y.pos j = p.1.1 + (2 : ℝ) • intVec p.2 := by
    intro j
    let m : Fin 4 → ℤ := fun i => ⌊Y.pos j i / 2⌋
    let a : E4 := Y.pos j - (2 : ℝ) • intVec m
    have haQ : a ∈ Q2 := fun i => by
      simp only [a, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, intVec, m]
      exact ⟨by linarith [Int.floor_le (Y.pos j i / 2)],
             by linarith [Int.lt_floor_add_one (Y.pos j i / 2)]⟩
    have hneg2m : -((2 : ℝ) • intVec m) ∈ D4 := by
      have : -((2 : ℝ) • intVec m) = (2 : ℝ) • intVec (-m) := by ext i; simp [intVec]
      rw [this]; exact h2m_D4 (-m)
    have haY : a ∈ Set.range Y.pos := by
      have h := (hper (Y.pos j) (hHalf j) (-((2 : ℝ) • intVec m)) hneg2m).mp ⟨j, rfl⟩
      simpa only [a, sub_eq_add_neg] using h
    refine ⟨(⟨a, (hA_mem a).mpr ⟨haY, haQ⟩⟩, m), (sub_add_cancel _ _).symm, ?_⟩
    rintro ⟨⟨a', ha'⟩, m'⟩ heq
    have ha'Q : a' ∈ Q2 := ((hA_mem a').mp ha').2
    have hm_eq : m' = m := by
      ext i
      have hi := congr_arg (fun v : E4 => v i) heq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec] at hi
      obtain ⟨h1, h2⟩ := ha'Q i
      have hlt1 : (m' i : ℝ) ≤ Y.pos j i / 2 := by linarith
      have hlt2 : Y.pos j i / 2 < (m' i : ℝ) + 1 := by linarith
      exact (Int.floor_eq_iff.mpr ⟨hlt1, hlt2⟩).symm
    subst hm_eq
    ext1
    · apply Subtype.ext; dsimp only [a]; rw [heq, add_sub_cancel_right]
    · rfl
  let toPair : Y.Site → A × (Fin 4 → ℤ) := fun j => (hex_decomp j).choose
  have htoPair_pos (j : Y.Site) : Y.pos j = (toPair j).1.1 + (2 : ℝ) • intVec (toPair j).2 :=
    (hex_decomp j).choose_spec.1
  have hbij : Function.Bijective toPair := by
    refine ⟨fun j₁ j₂ h => hinj (by rw [htoPair_pos j₁, htoPair_pos j₂, h]), fun ⟨⟨a, ha⟩, m⟩ => ?_⟩
    have haY : a ∈ Set.range Y.pos := ((hA_mem a).mp ha).1
    have haHalf : a ∈ HalfD4 := by obtain ⟨j, rfl⟩ := haY; exact hHalf j
    have hmem : a + (2 : ℝ) • intVec m ∈ Set.range Y.pos := (hper a haHalf _ (h2m_D4 m)).mp haY
    obtain ⟨j, hj⟩ := hmem
    refine ⟨j, ((hex_decomp j).choose_spec.2 (⟨a, ha⟩, m) hj).symm⟩
  let eY : Y.Site ≃ A × (Fin 4 → ℤ) := Equiv.ofBijective toPair hbij
  have hbound_R : ∀ R : ℝ, 4 ≤ R →
      |8 - (A.card : ℝ)| * R ^ 4 * I₁ ≤ (A.card : ℝ) * 16 * CL1 * R ^ 3 := by
    intro R hR
    have hRpos : 0 < R := by linarith
    have hgR_cpt : HasCompactSupport (gR R hRpos) :=
      IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) (1 / (8 * R)))
        (isClosed_tsupport _) (gR_tsupport R hRpos)
    have hgR_supp : tsupport (gR R hRpos) ⊆ Metric.ball (0 : E4) 1 :=
      (gR_tsupport R hRpos).trans (Metric.closedBall_subset_ball (by
        rw [div_lt_one (by positivity)]; linarith))
    have hYsum_c := hGap (gR R hRpos) hgR_cpt hgR_supp
    have hYhs : HasSum (fun j : Y.Site => wR R (Y.pos j)) ((R ^ 4 / 2) * I₁) := by
      have hre : Tendsto (Complex.reCLM ∘ fun s : Finset Y.Site =>
          ∑ j ∈ s, (𝓕 (gR R hRpos)) (Y.pos j)) atTop
          (𝓝 ((1 / 2 : ℂ) * gR R hRpos 0).re) :=
        (Complex.reCLM.continuous.tendsto _).comp hYsum_c
      have hval : ((1 / 2 : ℂ) * gR R hRpos 0).re = (R ^ 4 / 2) * I₁ := by
        rw [gR_apply, smul_zero]
        have hmul : (1 / 2 : ℂ) * ((R ^ 4 : ℂ) * g₀ 0) = (((R ^ 4 / 2 : ℝ) : ℂ) * g₀ 0) := by
          push_cast; ring
        rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; rfl
      rw [hval] at hre
      refine hre.congr fun s => ?_
      simp only [Function.comp_def, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ((𝓕 (gR R hRpos)) (Y.pos j)).re = wR R (Y.pos j)
      rw [fourier_gR, Complex.ofReal_re]
    have hsum_A : (∑' j : Y.Site, wR R (Y.pos j)) =
        ∑ a ∈ A, ∑' m : Fin 4 → ℤ, wR R (a + (2 : ℝ) • intVec m) := by
      have h1 : (∑' j : Y.Site, wR R (Y.pos j)) =
          ∑' p : A × (Fin 4 → ℤ), wR R (p.1.1 + (2 : ℝ) • intVec p.2) := by
        rw [← eY.tsum_eq (fun p : A × (Fin 4 → ℤ) => wR R (p.1.1 + (2 : ℝ) • intVec p.2))]
        exact tsum_congr fun j => by simp only [eY, Equiv.ofBijective_apply, htoPair_pos]
      have hsum_p : Summable (fun p : A × (Fin 4 → ℤ) => wR R (p.1.1 + (2 : ℝ) • intVec p.2)) :=
        eY.summable_iff.mp (hYhs.summable.congr fun j => by
          simp only [Function.comp_def, eY, Equiv.ofBijective_apply, htoPair_pos])
      rw [h1, hsum_p.tsum_prod, tsum_fintype, ← Finset.sum_attach A]
      rfl
    have hdiff_eq : (8 - (A.card : ℝ)) * R ^ 4 * I₁ =
        ∑ a ∈ A, (16 * (∑' m : Fin 4 → ℤ, wR R (a + (2 : ℝ) • intVec m)) - R ^ 4 * I₁) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hsum_A, hYhs.tsum_eq, Finset.sum_const, nsmul_eq_mul]
      ring
    calc |8 - (A.card : ℝ)| * R ^ 4 * I₁
        = |(8 - (A.card : ℝ)) * R ^ 4 * I₁| := by
          rw [abs_mul, abs_mul, abs_of_pos (pow_pos hRpos 4), abs_of_pos I₁_pos]
      _ = |∑ a ∈ A, (16 * (∑' m : Fin 4 → ℤ, wR R (a + (2 : ℝ) • intVec m)) - R ^ 4 * I₁)| := by
          rw [hdiff_eq]
      _ ≤ ∑ a ∈ A, |16 * (∑' m : Fin 4 → ℤ, wR R (a + (2 : ℝ) • intVec m)) - R ^ 4 * I₁| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ A, (16 * CL1 * R ^ 3) :=
          Finset.sum_le_sum fun a ha => hper_a_all R hR a ((hA_mem a).mp ha).2
      _ = (A.card : ℝ) * 16 * CL1 * R ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  by_contra hne
  have hge1 : (1 : ℝ) ≤ |8 - (A.card : ℝ)| := by
    have hneZ : (8 : ℤ) - (A.card : ℤ) ≠ 0 := by omega
    have h1 : (1 : ℤ) ≤ |(8 : ℤ) - (A.card : ℤ)| := Int.one_le_abs hneZ
    exact_mod_cast h1
  let R : ℝ := max 4 ((A.card : ℝ) * 16 * CL1 / I₁ + 1)
  have hR4 : 4 ≤ R := le_max_left _ _
  have hRpos : 0 < R := by linarith
  have hbd := hbound_R R hR4
  have h1 : R ^ 4 * I₁ ≤ |8 - (A.card : ℝ)| * R ^ 4 * I₁ := by
    nlinarith [mul_pos (pow_pos hRpos 4) I₁_pos]
  have h2 : R * I₁ ≤ (A.card : ℝ) * 16 * CL1 := by
    have hR3 : 0 < R ^ 3 := pow_pos hRpos 3
    have : R ^ 3 * (R * I₁) ≤ R ^ 3 * ((A.card : ℝ) * 16 * CL1) := by linarith
    exact le_of_mul_le_mul_left this hR3
  have h3 : (A.card : ℝ) * 16 * CL1 / I₁ + 1 ≤ R := le_max_right _ _
  have h4 : (A.card : ℝ) * 16 * CL1 + I₁ ≤ R * I₁ := by
    have := mul_le_mul_of_nonneg_right h3 I₁_pos.le
    rw [add_mul, div_mul_cancel₀ _ I₁_pos.ne', one_mul] at this
    exact this
  linarith [I₁_pos]

private lemma periodic_unitGap_isD4Translate {Y : Config}
    (hinj : Function.Injective Y.pos) (hHalf : ∀ j : Y.Site, Y.pos j ∈ HalfD4)
    (hGap : Y.UnitGap)
    (hper : ∀ y ∈ HalfD4, ∀ v ∈ D4, y ∈ Set.range Y.pos ↔ y + v ∈ Set.range Y.pos) :
    Y.IsD4Translate := by
  let candZ : Finset (Fin 4 → ℤ) :=
    (Fintype.piFinset fun _ : Fin 4 => Finset.Ico (0 : ℤ) 4).filter
      fun z => (∑ i : Fin 4, z i) % 2 = 0
  let A : Finset E4 := (candZ.image fun z => (1 / 2 : ℝ) • intVec z).filter
    fun a => a ∈ Set.range Y.pos
  have hA_mem : ∀ a : E4, a ∈ A ↔ a ∈ Set.range Y.pos ∧ a ∈ Q2 := by
    intro a
    simp only [A, Finset.mem_filter, Finset.mem_image, candZ, Fintype.mem_piFinset, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨z, ⟨hz_rng, _⟩, rfl⟩, haY⟩
      refine ⟨haY, fun i => ?_⟩
      obtain ⟨h0, h4⟩ := hz_rng i
      have h0' : (0 : ℝ) ≤ (z i : ℝ) := by exact_mod_cast h0
      have h4' : (z i : ℝ) < (4 : ℝ) := by exact_mod_cast h4
      simp only [PiLp.smul_apply, smul_eq_mul, intVec]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨haY, haQ⟩
      obtain ⟨j, rfl⟩ := haY
      obtain ⟨z, hz_ev, hz_eq⟩ := (HalfD4_iff_exists_intVec _).mp (hHalf j)
      refine ⟨⟨z, ⟨fun i => ?_, Int.even_iff.mp hz_ev⟩, hz_eq.symm⟩, ⟨j, rfl⟩⟩
      obtain ⟨h0, h2⟩ := haQ i
      rw [hz_eq] at h0 h2
      simp only [PiLp.smul_apply, smul_eq_mul, intVec] at h0 h2
      exact ⟨by exact_mod_cast (show ((0 : ℤ) : ℝ) ≤ (z i : ℝ) by push_cast; linarith),
             by exact_mod_cast (show (z i : ℝ) < ((4 : ℤ) : ℝ) by push_cast; linarith)⟩
  have h2m_D4 : ∀ m : Fin 4 → ℤ, (2 : ℝ) • intVec m ∈ D4 := fun m =>
    ⟨fun i => 2 * m i, fun i => by simp [intVec], by
      rw [← Finset.mul_sum]; exact ⟨∑ i : Fin 4, m i, by ring⟩⟩
  have hA_card : A.card = 8 := periodic_unitGap_Q2_card hinj hHalf hGap hper A hA_mem
  -- 3. From A.card = 8, pick s ∈ A and show A = (s + D4) ∩ Q2, hence range Y.pos = s + D4
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s, hsA⟩ := hA_ne
  have hsY : s ∈ Set.range Y.pos := ((hA_mem s).mp hsA).1
  have hsHalf : s ∈ HalfD4 := by obtain ⟨j, rfl⟩ := hsY; exact hHalf j
  let B8 : Finset (Fin 4 → ℤ) :=
    (Fintype.piFinset fun _ : Fin 4 => ({0, 1} : Finset ℤ)).filter
      fun z => (∑ i : Fin 4, z i) % 2 = 0
  have hB8_card : B8.card = 8 := by decide
  let rep : (Fin 4 → ℤ) → E4 := fun r =>
    WithLp.toLp 2 (fun i => s i + (r i : ℝ) - 2 * (⌊(s i + (r i : ℝ)) / 2⌋ : ℝ))
  have hrep_in_A : ∀ r ∈ B8, rep r ∈ A := by
    intro r hr
    rw [hA_mem]
    have hr_ev : Even (∑ i : Fin 4, r i) := Int.even_iff.mpr (Finset.mem_filter.mp hr).2
    let k : Fin 4 → ℤ := fun i => ⌊(s i + (r i : ℝ)) / 2⌋
    have hv_eq : rep r = s + (intVec r - (2 : ℝ) • intVec k) := by
      ext i; simp [rep, intVec, k]; ring
    have hv_D4 : intVec r - (2 : ℝ) • intVec k ∈ D4 := by
      refine ⟨fun i => r i - 2 * k i, fun i => by simp [intVec], ?_⟩
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      exact hr_ev.sub ⟨∑ i : Fin 4, k i, by ring⟩
    refine ⟨?_, fun i => ?_⟩
    · rw [hv_eq]; exact (hper s hsHalf _ hv_D4).mp hsY
    · simp only [rep]
      exact ⟨by linarith [Int.floor_le ((s i + (r i : ℝ)) / 2)],
             by linarith [Int.lt_floor_add_one ((s i + (r i : ℝ)) / 2)]⟩
  have hrep_inj : Set.InjOn rep B8 := by
    intro r₁ hr₁ r₂ hr₂ heq
    ext i
    have hi := congr_arg (fun v : E4 => v i) heq
    simp only [rep] at hi
    have hdiff_ev : ∃ d : ℤ, (r₁ i : ℝ) - (r₂ i : ℝ) = 2 * (d : ℝ) :=
      ⟨⌊(s i + (r₁ i : ℝ)) / 2⌋ - ⌊(s i + (r₂ i : ℝ)) / 2⌋, by push_cast; linarith⟩
    obtain ⟨d, hd⟩ := hdiff_ev
    have hdZ : r₁ i - r₂ i = 2 * d := by exact_mod_cast hd
    have h1 : r₁ i = 0 ∨ r₁ i = 1 := by
      have := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hr₁).1) i
      simpa using this
    have h2 : r₂ i = 0 ∨ r₂ i = 1 := by
      have := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hr₂).1) i
      simpa using this
    omega
  have hA_eq_img : B8.image rep = A := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx; exact hrep_in_A r hr
    · rw [Finset.card_image_of_injOn hrep_inj, hB8_card, hA_card]
  have hA_diff_D4 : ∀ a ∈ A, a - s ∈ D4 := by
    intro a ha
    rw [← hA_eq_img] at ha
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
    have hr_ev : Even (∑ i : Fin 4, r i) := Int.even_iff.mpr (Finset.mem_filter.mp hr).2
    let k : Fin 4 → ℤ := fun i => ⌊(s i + (r i : ℝ)) / 2⌋
    refine ⟨fun i => r i - 2 * k i, fun i => by simp [rep, k]; ring, ?_⟩
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact hr_ev.sub ⟨∑ i : Fin 4, k i, by ring⟩
  -- 4. Build the bijection Y.Site ≃ D4 with Y.pos j = s + e j
  have hY_in_sD4 : ∀ j : Y.Site, Y.pos j - s ∈ D4 := by
    intro j
    let m : Fin 4 → ℤ := fun i => ⌊Y.pos j i / 2⌋
    let a : E4 := Y.pos j - (2 : ℝ) • intVec m
    have haQ : a ∈ Q2 := fun i => by
      simp only [a, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, intVec, m]
      exact ⟨by linarith [Int.floor_le (Y.pos j i / 2)],
             by linarith [Int.lt_floor_add_one (Y.pos j i / 2)]⟩
    have hneg2m : -((2 : ℝ) • intVec m) ∈ D4 := by
      have : -((2 : ℝ) • intVec m) = (2 : ℝ) • intVec (-m) := by ext i; simp [intVec]
      rw [this]; exact h2m_D4 (-m)
    have haY : a ∈ Set.range Y.pos := by
      have h := (hper (Y.pos j) (hHalf j) (-((2 : ℝ) • intVec m)) hneg2m).mp ⟨j, rfl⟩
      simpa only [a, sub_eq_add_neg] using h
    have haA : a ∈ A := (hA_mem a).mpr ⟨haY, haQ⟩
    obtain ⟨za, hza, hza_ev⟩ := hA_diff_D4 a haA
    refine ⟨fun i => za i + 2 * m i, fun i => ?_, ?_⟩
    · have := hza i
      simp only [a, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, intVec] at this ⊢
      push_cast; linarith
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact hza_ev.add ⟨∑ i : Fin 4, m i, by ring⟩
  let toD4 : Y.Site → D4 := fun j => ⟨Y.pos j - s, hY_in_sD4 j⟩
  have hbij : Function.Bijective toD4 := by
    refine ⟨fun j₁ j₂ h => ?_, fun v => ?_⟩
    · apply hinj
      have h1 := congr_arg Subtype.val h
      simp only [toD4] at h1
      exact sub_left_inj.mp h1
    · have hmem : s + (v : E4) ∈ Set.range Y.pos := (hper s hsHalf v.1 v.2).mp hsY
      obtain ⟨j, hj⟩ := hmem
      refine ⟨j, Subtype.ext ?_⟩
      simp only [toD4, hj, add_sub_cancel_left]
  refine ⟨s, Equiv.ofBijective toD4 hbij, fun j => ?_⟩
  simp [toD4]

end NoAR

/-- **§6 Gap Classification:** Any translation-bounded unit-gap counting measure supported
on a translate of `D / 2` is a rigid copy of `D₄`, proved directly from `TwoShellLemmaStmt`,
`AA_UnitGapSimple`, and `H_OneBallRigidity`. -/
theorem halfD4_gap_classification
    (hTwo : TwoShellLemmaStmt)
    (hAA : AA_UnitGapSimple)
    (hH : H_OneBallRigidity)
    (X : Config) (hTB : X.TranslationBounded) (hGap : X.UnitGap)
    (hHalf : X.OnHalfD4Translate) :
    X.Rigid := by
  obtain ⟨t₀, ht₀⟩ := hHalf
  let X' : Config := X.translate (-t₀)
  have hX'_TB : X'.TranslationBounded := translationBounded_translate hTB (-t₀)
  have hX'_Gap : X'.UnitGap := unitGap_translate hGap (-t₀)
  have hX'_inj : Function.Injective X'.pos := hAA X' hX'_TB hX'_Gap
  have hX'_Half : ∀ i : X'.Site, X'.pos i ∈ HalfD4 := fun i => by
    simpa [X', Config.translate, sub_eq_add_neg] using ht₀ i
  -- 1. Extract shifts zt_k with growing local D4-periodicity
  have hex_zt := fun k : ℕ => exists_local_periodic_shift hTwo hX'_inj hX'_Half hX'_Gap k
  choose zt hzt_ev hzt_per using hex_zt
  let t : ℕ → E4 := fun k => -(1 / 2 : ℝ) • intVec (zt k)
  let Xseq : ℕ → Config := fun k => X'.translate (t k)
  have hXseq_gap : ∀ k, (Xseq k).UnitGap := fun k => unitGap_translate hX'_Gap (t k)
  have hXseq_inj : ∀ k, Function.Injective (Xseq k).pos := fun k i₁ i₂ h => by
    apply hX'_inj
    change X'.pos i₁ + t k = X'.pos i₂ + t k at h
    exact add_right_cancel h
  have hXseq_Half : ∀ k (i : (Xseq k).Site), (Xseq k).pos i ∈ HalfD4 := fun k i => by
    obtain ⟨zi, hzi_ev, hzi_eq⟩ := (HalfD4_iff_exists_intVec _).mp (hX'_Half i)
    rw [HalfD4_iff_exists_intVec]
    refine ⟨zi - zt k, ?_, ?_⟩
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib]; exact hzi_ev.sub (hzt_ev k)
    · change X'.pos i + t k = _
      rw [hzi_eq]; ext j; simp [t, intVec]; ring
  -- 2. Pass to a vaguely convergent subsequence Xseq ∘ s → Y
  obtain ⟨s, Y, hs_mono, hv, hY_TB, hY_Gap⟩ := unitGap_vague_compact hXseq_gap
  have hY_inj : Function.Injective Y.pos := hAA Y hY_TB hY_Gap
  -- 3. Y is supported on HalfD4 (since HalfD4 is closed)
  have hY_Half : ∀ j : Y.Site, Y.pos j ∈ HalfD4 := by
    intro j
    by_contra hnot
    have hopen : IsOpen HalfD4ᶜ := HalfD4_isClosed.isOpen_compl
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen (Y.pos j) hnot
    obtain ⟨n, i, hi⟩ := (vague_eventually_near_site hv j hδ_pos).exists
    exact hball (Metric.mem_ball.mpr hi) (hXseq_Half (s n) i)
  -- 4. Y is globally D4-periodic
  have hY_per : ∀ y ∈ HalfD4, ∀ v ∈ D4, y ∈ Set.range Y.pos ↔ y + v ∈ Set.range Y.pos := by
    intro y hy v hv
    obtain ⟨zy, hzy_ev, rfl⟩ := (HalfD4_iff_exists_intVec y).mp hy
    obtain ⟨zv, hzv, hzv_ev⟩ := hv
    have hv_eq : v = intVec zv := by ext i; exact hzv i
    rw [hv_eq]
    have hyv_Half : (1 / 2 : ℝ) • intVec zy + intVec zv ∈ HalfD4 := by
      rw [HalfD4_iff_exists_intVec]
      refine ⟨fun i => zy i + 2 * zv i, ?_, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact hzy_ev.add ⟨∑ i : Fin 4, zv i, by ring⟩
      · ext i; simp [intVec]; ring
    let φ₁ : E4 → ℝ := fun x => max (0 : ℝ) (1 - 4 * dist x ((1 / 2 : ℝ) • intVec zy))
    let φ₂ : E4 → ℝ := fun x => max (0 : ℝ) (1 - 4 * dist x ((1 / 2 : ℝ) • intVec zy + intVec zv))
    have hφ_cont : ∀ p : E4, Continuous (fun x : E4 => max (0 : ℝ) (1 - 4 * dist x p)) := fun p =>
      continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_id.dist continuous_const)))
    have hφ_cpt : ∀ p : E4, HasCompactSupport (fun x : E4 => max (0 : ℝ) (1 - 4 * dist x p)) := fun p =>
      HasCompactSupport.intro (isCompact_closedBall p (1 / 4)) fun x hx => by
        rw [Metric.mem_closedBall, not_le] at hx
        exact max_eq_left (by linarith)
    have hlim1 := hv φ₁ (hφ_cont _) (hφ_cpt _)
    have hlim2 := hv φ₂ (hφ_cont _) (hφ_cpt _)
    let M : ℕ := (Finset.univ.sup fun i : Fin 4 => (zy i).natAbs) +
        (Finset.univ.sup fun i : Fin 4 => (zv i).natAbs) + 1
    have heq_ev : ∀ᶠ n : ℕ in atTop,
        (∑' i : (Xseq (s n)).Site, φ₁ ((Xseq (s n)).pos i)) =
        (∑' i : (Xseq (s n)).Site, φ₂ ((Xseq (s n)).pos i)) := by
      filter_upwards [hs_mono.tendsto_atTop.eventually (eventually_ge_atTop M)] with n hn
      rw [tsum_bump_eq_ind_on_HalfD4 (hXseq_inj (s n)) (hXseq_Half (s n)) hy,
          tsum_bump_eq_ind_on_HalfD4 (hXseq_inj (s n)) (hXseq_Half (s n)) hyv_Half]
      have hzy_box : zy ∈ D4Box (s n) := by
        simp only [D4Box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
        refine ⟨fun i => ?_, Int.even_iff.mp hzy_ev⟩
        have hle : (zy i).natAbs ≤ s n :=
          ((Finset.le_sup (f := fun j : Fin 4 => (zy j).natAbs) (Finset.mem_univ i)).trans
            (by omega : _ ≤ M)).trans hn
        have habs : |zy i| ≤ (s n : ℤ) := by
          rw [← Int.natCast_natAbs]; exact_mod_cast hle
        obtain ⟨h1, h2⟩ := abs_le.mp habs
        omega
      have hzv_box : zv ∈ D4Box (s n) := by
        simp only [D4Box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
        refine ⟨fun i => ?_, Int.even_iff.mp hzv_ev⟩
        have hle : (zv i).natAbs ≤ s n :=
          ((Finset.le_sup (f := fun j : Fin 4 => (zv j).natAbs) (Finset.mem_univ i)).trans
            (by omega : _ ≤ M)).trans hn
        have habs : |zv i| ≤ (s n : ℤ) := by
          rw [← Int.natCast_natAbs]; exact_mod_cast hle
        obtain ⟨h1, h2⟩ := abs_le.mp habs
        omega
      have hind_eq := hzt_per (s n) zy hzy_box zv hzv_box
      have hiff1 : (1 / 2 : ℝ) • intVec zy ∈ Set.range (Xseq (s n)).pos ↔
          (1 / 2 : ℝ) • intVec (zt (s n) + zy) ∈ Set.range X'.pos := by
        constructor
        · rintro ⟨i, hi⟩
          refine ⟨i, ?_⟩
          change X'.pos i + t (s n) = (1 / 2 : ℝ) • intVec zy at hi
          have h1 : X'.pos i = (1 / 2 : ℝ) • intVec zy - t (s n) := eq_sub_of_add_eq hi
          rw [h1]; ext j; simp [t, intVec]; ring
        · rintro ⟨i, hi⟩
          refine ⟨i, ?_⟩
          change X'.pos i + t (s n) = (1 / 2 : ℝ) • intVec zy
          rw [hi]; ext j; simp [t, intVec]; ring
      have hiff2 : (1 / 2 : ℝ) • intVec zy + intVec zv ∈ Set.range (Xseq (s n)).pos ↔
          (1 / 2 : ℝ) • intVec (zt (s n) + zy + 2 • zv) ∈ Set.range X'.pos := by
        constructor
        · rintro ⟨i, hi⟩
          refine ⟨i, ?_⟩
          change X'.pos i + t (s n) = (1 / 2 : ℝ) • intVec zy + intVec zv at hi
          have h1 : X'.pos i = (1 / 2 : ℝ) • intVec zy + intVec zv - t (s n) := eq_sub_of_add_eq hi
          rw [h1]; ext j; simp [t, intVec]; ring
        · rintro ⟨i, hi⟩
          refine ⟨i, ?_⟩
          change X'.pos i + t (s n) = (1 / 2 : ℝ) • intVec zy + intVec zv
          rw [hi]; ext j; simp [t, intVec]; ring
      have hiff : (1 / 2 : ℝ) • intVec zy ∈ Set.range (Xseq (s n)).pos ↔
          (1 / 2 : ℝ) • intVec zy + intVec zv ∈ Set.range (Xseq (s n)).pos := by
        rw [hiff1, hiff2]
        unfold ind at hind_eq
        split_ifs at hind_eq with h1 h2 h2
        · exact ⟨fun _ => h2, fun _ => h1⟩
        · norm_num at hind_eq
        · norm_num at hind_eq
        · exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
      by_cases h : (1 / 2 : ℝ) • intVec zy ∈ Set.range (Xseq (s n)).pos
      · simp only [h, hiff.mp h, ↓reduceIte]
      · simp only [h, mt hiff.mpr h, ↓reduceIte]
    have hlim_eq : (∑' j : Y.Site, φ₁ (Y.pos j)) = ∑' j : Y.Site, φ₂ (Y.pos j) :=
      tendsto_nhds_unique hlim1 (hlim2.congr' (heq_ev.mono fun _ h => h.symm))
    rw [tsum_bump_eq_ind_on_HalfD4 hY_inj hY_Half hy,
        tsum_bump_eq_ind_on_HalfD4 hY_inj hY_Half hyv_Half] at hlim_eq
    split_ifs at hlim_eq with h1 h2 h2
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · norm_num at hlim_eq
    · norm_num at hlim_eq
    · exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
  -- 5. Deduce Y.IsD4Translate and finish via H_OneBallRigidity
  have hYD4 : Y.IsD4Translate := periodic_unitGap_isD4Translate hY_inj hY_Half hY_Gap hY_per
  have hY_rigid : Y.Rigid := by
    obtain ⟨s₀, e, he⟩ := hYD4
    exact ⟨IsometryEquiv.addLeft s₀, e, fun i => by simpa [IsometryEquiv.addLeft_apply] using he i⟩
  obtain ⟨e₀, r₀, he₀, hr₀, hOne⟩ := hH
  have hev := vague_to_rigid_implies_eventually_window hv hY_rigid he₀ hr₀
  obtain ⟨n, hn⟩ := hev.exists
  have hXn_rigid : (X'.translate (t (s n))).Rigid :=
    hOne (X'.translate (t (s n))) (translationBounded_translate hX'_TB (t (s n)))
      (unitGap_translate hX'_Gap (t (s n))) ⟨0, hn⟩
  have hX'_rigid : X'.Rigid := (rigid_iff_translate (t (s n))).mp hXn_rigid
  exact (rigid_iff_translate (-t₀)).mp hX'_rigid

end HalfIntegralGap.Sec6GapClass
