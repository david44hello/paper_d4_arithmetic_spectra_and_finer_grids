-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IntegralSquaredDist.BasicGeom
public import IntegralSquaredDist.Sec3Cliques
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Section 4 (Part A): Low-Pass Convolution, Uniform Local Bounds, and Global Exact-Gap Rigidity

Proves:
1. `uniform_unit_ball_bound_of_unit_gap`: there is an absolute constant `M₀ : ℕ` such that every
   translation-bounded counting configuration `X` with `HasUnitFourierGap X` satisfies
   `∀ y : E4, X.countInClosedBall y 1 ≤ M₀` (via low-pass nonnegative Schwartz convolution `φ₀`).
2. `density_half_of_unit_gap`: every translation-bounded `X` with `HasUnitFourierGap X` has
   centered-ball density `1/2`.
3. `theorem_2_global_integral_proof`: given `InputG` and `InputAC`, every translation-bounded `X`
   with `HasUnitFourierGap X` satisfying `(1)` on all of `ℝ⁴` is a rigid copy of `D₄`.
-/

namespace IntegralSquaredDist

open Filter MeasureTheory Topology
open scoped Convolution ENNReal FourierTransform Pointwise RealInnerProductSpace

/-! ## Basic `E4`, `P4`, `D4`, and `fourierChar` helpers -/

private lemma CountingConfig.ext_mult {X₁ X₂ : CountingConfig}
    (h : ∀ x : E4, X₁.mult x = X₂.mult x) : X₁ = X₂ := by
  cases X₁
  cases X₂
  simp only [CountingConfig.mk.injEq]
  funext x
  exact h x

private lemma coord_abs_le_norm (x : E4) (i : Fin 4) : |x i| ≤ ‖x‖ := by
  have hsq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := norm_sq_E4 x
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · change (x 0) ^ 2 ≤ ‖x‖ ^ 2
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    · change (x 1) ^ 2 ≤ ‖x‖ ^ 2
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    · change (x 2) ^ 2 ≤ ‖x‖ ^ 2
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    · change (x 3) ^ 2 ≤ ‖x‖ ^ 2
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    · omega
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg x)]
  exact Real.sqrt_le_sqrt hsq

private lemma fourierChar_int (z : ℤ) : 𝐞 (z : ℝ) = 1 := by
  apply Circle.ext
  rw [Real.fourierChar_apply, Circle.coe_one]
  have h : (↑(2 * Real.pi * (z : ℝ)) : ℂ) * Complex.I =
      (z : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma fourierChar_inner_P4_D4 {p d : E4} (hp : p ∈ P4) (hd : d ∈ D4) :
    𝐞 ⟪p, d⟫ = 1 := by
  obtain ⟨z, hz⟩ := inner_P4_D4_int hp hd
  rw [hz]
  exact fourierChar_int z

private lemma fourierChar_inner_D4_P4 {d p : E4} (hd : d ∈ D4) (hp : p ∈ P4) :
    𝐞 ⟪d, p⟫ = 1 := by
  rw [real_inner_comm]
  exact fourierChar_inner_P4_D4 hp hd

private lemma P4_add_mem {x y : E4} (hx : x ∈ P4) (hy : y ∈ P4) : x + y ∈ P4 := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · left
    intro i
    obtain ⟨kx, hkx⟩ := hx i
    obtain ⟨ky, hky⟩ := hy i
    exact ⟨kx + ky, by simp [hkx, hky]⟩
  · right
    intro i
    obtain ⟨kx, hkx⟩ := hx i
    obtain ⟨ky, hky⟩ := hy i
    exact ⟨kx + ky, by simp [hkx, hky]; ring⟩
  · right
    intro i
    obtain ⟨kx, hkx⟩ := hx i
    obtain ⟨ky, hky⟩ := hy i
    exact ⟨kx + ky, by simp [hkx, hky]; ring⟩
  · left
    intro i
    obtain ⟨kx, hkx⟩ := hx i
    obtain ⟨ky, hky⟩ := hy i
    exact ⟨kx + ky + 1, by simp [hkx, hky]; push_cast; ring⟩

private lemma P4_sub_mem {x y : E4} (hx : x ∈ P4) (hy : y ∈ P4) : x - y ∈ P4 := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · left
    intro i
    obtain ⟨kx, hkx⟩ := hx i
    obtain ⟨ky, hky⟩ := hy i
    exact ⟨kx - ky, by simp [hkx, hky]⟩
  · right
    intro i
    obtain ⟨kx, hkx⟩ := hx i
    obtain ⟨ky, hky⟩ := hy i
    exact ⟨kx - ky - 1, by simp [hkx, hky]; push_cast; ring⟩
  · right
    intro i
    obtain ⟨kx, hkx⟩ := hx i
    obtain ⟨ky, hky⟩ := hy i
    exact ⟨kx - ky, by simp [hkx, hky]; push_cast; ring⟩
  · left
    intro i
    obtain ⟨kx, hkx⟩ := hx i
    obtain ⟨ky, hky⟩ := hy i
    exact ⟨kx - ky, by simp [hkx, hky]⟩

private lemma P4_norm_sub_ge_one {p q : E4} (hp : p ∈ P4) (hq : q ∈ P4) (hne : p ≠ q) :
    1 ≤ ‖p - q‖ := by
  have hmem : p - q ∈ P4 := P4_sub_mem hp hq
  have hne0 : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hsq : 1 ≤ ‖p - q‖ ^ 2 := P4_min_sq_norm hmem hne0
  nlinarith [norm_nonneg (p - q)]

private lemma contDiff_fourierChar_inner (y : E4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E4 => (𝐞 ⟪y, ξ⟫ : ℂ)) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E4 => 2 * Real.pi * ⟪y, ξ⟫) :=
    contDiff_const.mul (ContDiff.inner ℝ contDiff_const contDiff_id)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E4 => (↑(2 * Real.pi * ⟪y, ξ⟫) : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const
  have h3 : (fun ξ : E4 => (𝐞 ⟪y, ξ⟫ : ℂ)) =
      fun ξ : E4 => Complex.exp ((↑(2 * Real.pi * ⟪y, ξ⟫) : ℂ) * Complex.I) := by
    ext ξ
    exact Real.fourierChar_apply ⟪y, ξ⟫
  rw [h3]
  exact h2.cexp

/-! ## Schwartz decay & translation-bounded summability -/

private lemma schwartz_decay_pow (f : SchwartzMap E4 ℂ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E4, (1 + ‖x‖) ^ k * ‖f x‖ ≤ C := by
  let B : ℝ := 2 ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f
  refine ⟨max B 1, by positivity, fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) (k := k) (n := 0)
    le_rfl le_rfl f x
  rw [norm_iteratedFDeriv_zero] at h
  exact h.trans (le_max_left B 1)

private lemma countInClosedBall_translate (X : CountingConfig) (t c : E4) (r : ℝ) :
    (X.translate t).countInClosedBall c r = X.countInClosedBall (c - t) r := by
  classical
  unfold CountingConfig.countInClosedBall
  refine Finset.sum_bij (fun x _ => x - t) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx ⊢
    refine ⟨?_, hx.2⟩
    have hx1 := hx.1
    rw [Metric.mem_closedBall, dist_eq_norm] at hx1 ⊢
    have hsub : (x - t) - (c - t) = x - c := by abel
    rw [hsub]
    exact hx1
  · intro x₁ _ x₂ _ h
    exact sub_left_inj.mp h
  · intro y hy
    rw [Set.Finite.mem_toFinset] at hy
    refine ⟨y + t, ?_, add_sub_cancel_right y t⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, ?_⟩
    · have hy1 := hy.1
      rw [Metric.mem_closedBall, dist_eq_norm] at hy1 ⊢
      have hsub : (y + t) - c = y - (c - t) := by abel
      rw [hsub]
      exact hy1
    · change X.mult ((y + t) - t) ≠ 0
      rw [add_sub_cancel_right]
      exact hy.2
  · intro _ _
    rfl

private lemma isTranslationBounded_translate (X : CountingConfig) (t : E4)
    (htb : X.IsTranslationBounded) : (X.translate t).IsTranslationBounded := by
  rcases htb with ⟨M, hM⟩
  exact ⟨M, fun c => (countInClosedBall_translate X t c 1).le.trans (hM (c - t))⟩

private lemma sum_range_succ_inv_sq_le (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((k : ℝ) + 1) := by
  induction k with
  | zero =>
    simp; norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
    have hstep : 2 - 1 / ((k : ℝ) + 1) + 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
        2 - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      have hdiff : 1 / (((k : ℝ) + 1 + 1) ^ 2) ≤
          1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + 1) := by
        rw [div_sub_div _ _ hk1.ne' hk2.ne', div_le_div_iff₀ (pow_pos hk2 2) (mul_pos hk1 hk2)]
        nlinarith
      linarith
    linarith

private lemma sum_range_inv_sq_le (N : ℕ) :
    ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 2 := by
  rcases N with _ | k
  · simp
  · have h := sum_range_succ_inv_sq_le k
    have hk : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    linarith

private lemma sum_int_inv_sq_le (S : Finset ℤ) :
    ∑ n ∈ S, (1 : ℝ) / (1 + |(n : ℝ) + 1 / 2|) ^ 2 ≤ 4 := by
  classical
  let N : ℕ := S.sup Int.natAbs + 1
  rw [← Finset.sum_filter_add_sum_filter_not S (fun n : ℤ => 0 ≤ n)]
  have hpos_part : ∑ n ∈ S with 0 ≤ n, (1 : ℝ) / (1 + |(n : ℝ) + 1 / 2|) ^ 2 ≤ 2 := by
    have hsub : {n ∈ S | 0 ≤ n} ⊆ (Finset.range N).image (fun m : ℕ => (m : ℤ)) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rw [Finset.mem_image]
      refine ⟨n.toNat, Finset.mem_range.mpr ?_, Int.toNat_of_nonneg hn.2⟩
      have hle : n.natAbs ≤ S.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hn.1
      omega
    calc ∑ n ∈ S with 0 ≤ n, (1 : ℝ) / (1 + |(n : ℝ) + 1 / 2|) ^ 2
        ≤ ∑ n ∈ (Finset.range N).image (fun m : ℕ => (m : ℤ)),
            (1 : ℝ) / (1 + |(n : ℝ) + 1 / 2|) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ m ∈ Finset.range N, (1 : ℝ) / (1 + |((m : ℤ) : ℝ) + 1 / 2|) ^ 2 := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact Int.ofNat.inj hab
      _ ≤ ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) ^ 2 := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [Int.cast_natCast]
          have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have habs : (m : ℝ) + 1 ≤ 1 + |(m : ℝ) + 1 / 2| := by
            rw [abs_of_nonneg (by positivity)]
            linarith
          exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hm 2)
            (pow_le_pow_left₀ hm.le habs 2)
      _ ≤ 2 := sum_range_inv_sq_le N
  have hneg_part : ∑ n ∈ S with ¬ 0 ≤ n, (1 : ℝ) / (1 + |(n : ℝ) + 1 / 2|) ^ 2 ≤ 2 := by
    have hsub : {n ∈ S | ¬ 0 ≤ n} ⊆ (Finset.range N).image (fun m : ℕ => -((m : ℤ) + 1)) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rw [Finset.mem_image]
      refine ⟨(-n - 1).toNat, Finset.mem_range.mpr ?_, ?_⟩
      · have hle : n.natAbs ≤ S.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hn.1
        omega
      · omega
    calc ∑ n ∈ S with ¬ 0 ≤ n, (1 : ℝ) / (1 + |(n : ℝ) + 1 / 2|) ^ 2
        ≤ ∑ n ∈ (Finset.range N).image (fun m : ℕ => -((m : ℤ) + 1)),
            (1 : ℝ) / (1 + |(n : ℝ) + 1 / 2|) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ m ∈ Finset.range N, (1 : ℝ) / (1 + |((-((m : ℤ) + 1)) : ℝ) + 1 / 2|) ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ hab => by omega)]
          refine Finset.sum_congr rfl fun m _ => by push_cast; rfl
      _ ≤ ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) ^ 2 := by
          refine Finset.sum_le_sum fun m _ => ?_
          push_cast
          have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have harg : -((m : ℝ) + 1) + 1 / 2 = -((m : ℝ) + 1 / 2) := by ring
          rw [harg, abs_neg, abs_of_nonneg (by positivity)]
          have habs : (m : ℝ) + 1 ≤ 1 + ((m : ℝ) + 1 / 2) := by linarith
          exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hm 2)
            (pow_le_pow_left₀ hm.le habs 2)
      _ ≤ 2 := sum_range_inv_sq_le N
  linarith

private noncomputable def cubeCenter (k : Fin 4 → ℤ) : E4 :=
  mkE4 ((k 0 : ℝ) + 1 / 2) ((k 1 : ℝ) + 1 / 2) ((k 2 : ℝ) + 1 / 2) ((k 3 : ℝ) + 1 / 2)

private lemma cubeCenter_apply (k : Fin 4 → ℤ) (i : Fin 4) :
    cubeCenter k i = (k i : ℝ) + 1 / 2 := by
  rcases i with ⟨_ | _ | _ | _ | n, hn⟩
  · exact mkE4_0 _ _ _ _
  · exact mkE4_1 _ _ _ _
  · exact mkE4_2 _ _ _ _
  · exact mkE4_3 _ _ _ _
  · omega

private noncomputable def floorVec (x : E4) : Fin 4 → ℤ :=
  fun i => ⌊x i⌋

private lemma mem_closedBall_cubeCenter (x : E4) :
    x ∈ Metric.closedBall (cubeCenter (floorVec x)) 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hcoord : ∀ i : Fin 4, ((x - cubeCenter (floorVec x)) i) ^ 2 ≤ 1 / 4 := by
    intro i
    rw [PiLp.sub_apply, cubeCenter_apply]
    have h1 : ((floorVec x i : ℤ) : ℝ) ≤ x i := Int.floor_le (x i)
    have h2 : x i < ((floorVec x i : ℤ) : ℝ) + 1 := Int.lt_floor_add_one (x i)
    nlinarith
  have hsq : ‖x - cubeCenter (floorVec x)‖ ^ 2 ≤ 1 := by
    rw [norm_sq_E4]
    linarith [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
  nlinarith [norm_nonneg (x - cubeCenter (floorVec x))]

private lemma sum_mult_fiber_le (X : CountingConfig) (k : Fin 4 → ℤ) (u : Finset E4) :
    ∑ x ∈ u with floorVec x = k, X.mult x ≤ X.countInClosedBall (cubeCenter k) 1 := by
  classical
  unfold CountingConfig.countInClosedBall
  rw [← Finset.sum_filter_add_sum_filter_not {x ∈ u | floorVec x = k} (fun x => X.mult x ≠ 0)]
  have hzero : ∑ x ∈ {x ∈ u | floorVec x = k} with ¬ X.mult x ≠ 0, X.mult x = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_filter] at hx
    exact Classical.not_not.mp hx.2
  rw [hzero, add_zero]
  refine Finset.sum_le_sum_of_subset fun x hx => ?_
  rw [Finset.mem_filter, Finset.mem_filter] at hx
  rw [Set.Finite.mem_toFinset]
  refine ⟨?_, hx.2⟩
  rw [← hx.1.2]
  exact mem_closedBall_cubeCenter x

private lemma one_add_norm_cubeCenter_le (x : E4) :
    1 + ‖cubeCenter (floorVec x)‖ ≤ 2 * (1 + ‖x‖) := by
  have h1 : ‖x - cubeCenter (floorVec x)‖ ≤ 1 := by
    have hm := mem_closedBall_cubeCenter x
    rwa [Metric.mem_closedBall, dist_eq_norm] at hm
  have h2 : ‖cubeCenter (floorVec x)‖ ≤ ‖x‖ + ‖x - cubeCenter (floorVec x)‖ := by
    calc ‖cubeCenter (floorVec x)‖ = ‖x - (x - cubeCenter (floorVec x))‖ := by
          congr 1; abel
      _ ≤ ‖x‖ + ‖x - cubeCenter (floorVec x)‖ := norm_sub_le _ _
  linarith [norm_nonneg x]

private lemma prod_one_add_coord_sq_le (k : Fin 4 → ℤ) :
    (1 : ℝ) / (1 + ‖cubeCenter k‖) ^ 8 ≤
      ∏ i : Fin 4, ((1 : ℝ) / (1 + |(k i : ℝ) + 1 / 2|) ^ 2) := by
  have hfactor : ∀ i : Fin 4,
      (1 : ℝ) / (1 + ‖cubeCenter k‖) ^ 2 ≤ (1 : ℝ) / (1 + |(k i : ℝ) + 1 / 2|) ^ 2 := by
    intro i
    have hc : |(k i : ℝ) + 1 / 2| ≤ ‖cubeCenter k‖ := by
      rw [← cubeCenter_apply k i]
      exact coord_abs_le_norm (cubeCenter k) i
    have hp : 0 < (1 + |(k i : ℝ) + 1 / 2|) ^ 2 := by positivity
    exact div_le_div_of_nonneg_left (by norm_num) hp
      (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  calc (1 : ℝ) / (1 + ‖cubeCenter k‖) ^ 8
      = ∏ _i : Fin 4, ((1 : ℝ) / (1 + ‖cubeCenter k‖) ^ 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow, ← pow_mul]
    _ ≤ ∏ i : Fin 4, ((1 : ℝ) / (1 + |(k i : ℝ) + 1 / 2|) ^ 2) := by
        rw [Fin.prod_univ_four, Fin.prod_univ_four]
        exact mul_le_mul
          (mul_le_mul
            (mul_le_mul (hfactor 0) (hfactor 1) (by positivity) (by positivity))
            (hfactor 2) (by positivity) (by positivity))
          (hfactor 3) (by positivity) (by positivity)

private lemma tb_sum_inv_pow8_le (X : CountingConfig) (M : ℕ)
    (hM : ∀ c : E4, X.countInClosedBall c 1 ≤ M) (u : Finset E4) :
    ∑ x ∈ u, (X.mult x : ℝ) / (1 + ‖x‖) ^ 8 ≤ 65536 * (M : ℝ) := by
  classical
  let K : Finset (Fin 4 → ℤ) := u.image floorVec
  let S : Finset ℤ := K.biUnion (fun k => Finset.univ.image k)
  rw [← Finset.sum_fiberwise_of_maps_to (g := floorVec) (t := K)
    (fun x hx => Finset.mem_image_of_mem floorVec hx)]
  have hfiber : ∀ k ∈ K,
      ∑ x ∈ u with floorVec x = k, (X.mult x : ℝ) / (1 + ‖x‖) ^ 8 ≤
        (256 * (M : ℝ)) * ∏ i : Fin 4, ((1 : ℝ) / (1 + |(k i : ℝ) + 1 / 2|) ^ 2) := by
    intro k _
    have hterm : ∀ x ∈ u.filter (fun x => floorVec x = k),
        (X.mult x : ℝ) / (1 + ‖x‖) ^ 8 ≤
          (X.mult x : ℝ) * (256 * ∏ i : Fin 4, ((1 : ℝ) / (1 + |(k i : ℝ) + 1 / 2|) ^ 2)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have h1 : 1 + ‖cubeCenter k‖ ≤ 2 * (1 + ‖x‖) := by
        rw [← hx.2]
        exact one_add_norm_cubeCenter_le x
      have hpow : (1 + ‖cubeCenter k‖) ^ 8 ≤ 256 * (1 + ‖x‖) ^ 8 := by
        calc (1 + ‖cubeCenter k‖) ^ 8 ≤ (2 * (1 + ‖x‖)) ^ 8 :=
              pow_le_pow_left₀ (by positivity) h1 8
          _ = 256 * (1 + ‖x‖) ^ 8 := by ring
      have hinv : (1 : ℝ) / (1 + ‖x‖) ^ 8 ≤ 256 * ((1 : ℝ) / (1 + ‖cubeCenter k‖) ^ 8) := by
        have hp1 : 0 < (1 + ‖x‖) ^ 8 := by positivity
        have hp2 : 0 < (1 + ‖cubeCenter k‖) ^ 8 := by positivity
        rw [mul_one_div, div_le_div_iff₀ hp1 hp2]
        linarith
      have hprod := prod_one_add_coord_sq_le k
      calc (X.mult x : ℝ) / (1 + ‖x‖) ^ 8
          = (X.mult x : ℝ) * ((1 : ℝ) / (1 + ‖x‖) ^ 8) := by ring
        _ ≤ (X.mult x : ℝ) *
              (256 * ∏ i : Fin 4, ((1 : ℝ) / (1 + |(k i : ℝ) + 1 / 2|) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            linarith
    calc ∑ x ∈ u with floorVec x = k, (X.mult x : ℝ) / (1 + ‖x‖) ^ 8
        ≤ ∑ x ∈ u with floorVec x = k,
            (X.mult x : ℝ) * (256 * ∏ i : Fin 4, ((1 : ℝ) / (1 + |(k i : ℝ) + 1 / 2|) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = (∑ x ∈ u with floorVec x = k, (X.mult x : ℝ)) *
            (256 * ∏ i : Fin 4, ((1 : ℝ) / (1 + |(k i : ℝ) + 1 / 2|) ^ 2)) := by
          rw [← Finset.sum_mul]
      _ ≤ (M : ℝ) * (256 * ∏ i : Fin 4, ((1 : ℝ) / (1 + |(k i : ℝ) + 1 / 2|) ^ 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← Nat.cast_sum]
          exact Nat.cast_le.mpr ((sum_mult_fiber_le X k u).trans (hM (cubeCenter k)))
      _ = (256 * (M : ℝ)) * ∏ i : Fin 4, ((1 : ℝ) / (1 + |(k i : ℝ) + 1 / 2|) ^ 2) := by ring
  calc ∑ k ∈ K, ∑ x ∈ u with floorVec x = k, (X.mult x : ℝ) / (1 + ‖x‖) ^ 8
      ≤ ∑ k ∈ K, (256 * (M : ℝ)) * ∏ i : Fin 4, ((1 : ℝ) / (1 + |(k i : ℝ) + 1 / 2|) ^ 2) :=
        Finset.sum_le_sum hfiber
    _ = (256 * (M : ℝ)) * ∑ k ∈ K, ∏ i : Fin 4, ((1 : ℝ) / (1 + |(k i : ℝ) + 1 / 2|) ^ 2) := by
        rw [← Finset.mul_sum]
    _ ≤ (256 * (M : ℝ)) *
          ∑ k ∈ Fintype.piFinset (fun _ : Fin 4 => S),
            ∏ i : Fin 4, ((1 : ℝ) / (1 + |(k i : ℝ) + 1 / 2|) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro k hk
        rw [Fintype.mem_piFinset]
        intro i
        exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image_of_mem k (Finset.mem_univ i)⟩
    _ = (256 * (M : ℝ)) * (∑ n ∈ S, (1 : ℝ) / (1 + |(n : ℝ) + 1 / 2|) ^ 2) ^ 4 := by
        rw [Finset.sum_pow']
    _ ≤ (256 * (M : ℝ)) * 4 ^ 4 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (sum_int_inv_sq_le S) 4
    _ = 65536 * (M : ℝ) := by ring

private lemma tb_summable_inv_pow8 (X : CountingConfig) (M : ℕ)
    (hM : ∀ c : E4, X.countInClosedBall c 1 ≤ M) :
    Summable (fun x : E4 => (X.mult x : ℝ) / (1 + ‖x‖) ^ 8) :=
  summable_of_sum_le (fun _ => by positivity) (tb_sum_inv_pow8_le X M hM)

private lemma tb_tsum_inv_pow8_le (X : CountingConfig) (M : ℕ)
    (hM : ∀ c : E4, X.countInClosedBall c 1 ≤ M) :
    (∑' x : E4, (X.mult x : ℝ) / (1 + ‖x‖) ^ 8) ≤ 65536 * (M : ℝ) :=
  Real.tsum_le_of_sum_le (fun _ => by positivity) (tb_sum_inv_pow8_le X M hM)

private lemma tb_summable_shifted_inv_pow8 (X : CountingConfig) (M : ℕ)
    (hM : ∀ c : E4, X.countInClosedBall c 1 ≤ M) (y : E4) :
    Summable (fun x : E4 => (X.mult x : ℝ) / (1 + ‖x - y‖) ^ 8) := by
  have hM' : ∀ c : E4, (X.translate (-y)).countInClosedBall c 1 ≤ M := fun c =>
    (countInClosedBall_translate X (-y) c 1).le.trans (hM (c - (-y)))
  have hs := (Equiv.subRight y).summable_iff.mpr (tb_summable_inv_pow8 (X.translate (-y)) M hM')
  refine hs.congr fun x => ?_
  change (((X.translate (-y)).mult (x - y) : ℝ) / (1 + ‖x - y‖) ^ 8) = _
  have hsub : (x - y) - (-y) = x := by abel
  simp [CountingConfig.translate, hsub]

private lemma tb_tsum_shifted_inv_pow8_le (X : CountingConfig) (M : ℕ)
    (hM : ∀ c : E4, X.countInClosedBall c 1 ≤ M) (y : E4) :
    (∑' x : E4, (X.mult x : ℝ) / (1 + ‖x - y‖) ^ 8) ≤ 65536 * (M : ℝ) := by
  have hM' : ∀ c : E4, (X.translate (-y)).countInClosedBall c 1 ≤ M := fun c =>
    (countInClosedBall_translate X (-y) c 1).le.trans (hM (c - (-y)))
  have heq : (fun x : E4 => (X.mult x : ℝ) / (1 + ‖x - y‖) ^ 8) =
      fun x : E4 => ((X.translate (-y)).mult (Equiv.subRight y x) : ℝ) /
        (1 + ‖Equiv.subRight y x‖) ^ 8 := by
    ext x
    change _ = ((X.mult ((x - y) - (-y)) : ℝ) / (1 + ‖x - y‖) ^ 8)
    have hsub : (x - y) - (-y) = x := by abel
    rw [hsub]
  rw [heq]
  rw [Equiv.tsum_eq (Equiv.subRight y) (fun z : E4 => ((X.translate (-y)).mult z : ℝ) / (1 + ‖z‖) ^ 8)]
  exact tb_tsum_inv_pow8_le (X.translate (-y)) M hM'

private lemma tb_summable_mul_schwartz (X : CountingConfig) (htb : X.IsTranslationBounded)
    (f : SchwartzMap E4 ℂ) :
    Summable (fun x : E4 => (X.mult x : ℂ) * f x) := by
  rcases htb with ⟨M, hM⟩
  obtain ⟨C, _, hC⟩ := schwartz_decay_pow f 8
  refine Summable.of_norm_bounded ((tb_summable_inv_pow8 X M hM).mul_left C) fun x => ?_
  rw [norm_mul, Complex.norm_natCast]
  have hp : 0 < (1 + ‖x‖) ^ 8 := by positivity
  have hfx : ‖f x‖ ≤ C / (1 + ‖x‖) ^ 8 := (le_div_iff₀' hp).mpr (hC x)
  calc (X.mult x : ℝ) * ‖f x‖ ≤ (X.mult x : ℝ) * (C / (1 + ‖x‖) ^ 8) :=
        mul_le_mul_of_nonneg_left hfx (Nat.cast_nonneg _)
    _ = C * ((X.mult x : ℝ) / (1 + ‖x‖) ^ 8) := by ring

private lemma countable_support (X : CountingConfig) : X.support.Countable := by
  have hsub : X.support ⊆ ⋃ n : ℕ, {x : E4 | x ∈ Metric.ball (0 : E4) (n : ℝ) ∧ X.mult x ≠ 0} := by
    intro x hx
    rw [Set.mem_iUnion]
    refine ⟨⌈‖x‖⌉₊ + 1, ?_, hx⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (Nat.le_ceil ‖x‖) (by exact_mod_cast Nat.lt_succ_self ⌈‖x‖⌉₊)
  exact (Set.countable_iUnion fun n : ℕ => (X.locallyFinite (n : ℝ)).countable).mono hsub

/-! ## Step 1: Nonnegative low-pass Schwartz probability density `φ₀` and convolution identity -/

private structure LowPassKernel where
  ψ₀ : SchwartzMap E4 ℂ
  φ₀ : E4 → ℝ
  φ₀S : SchwartzMap E4 ℂ
  hψ_supp : tsupport (ψ₀ : E4 → ℂ) ⊆ Metric.ball (0 : E4) 1
  hψ_cs : HasCompactSupport (ψ₀ : E4 → ℂ)
  hψ_zero : ψ₀ 0 = 1
  hφ_fourier : ∀ x : E4, 𝓕 (ψ₀ : E4 → ℂ) x = (φ₀ x : ℂ)
  hφS_eq : ∀ x : E4, φ₀S x = (φ₀ x : ℂ)
  hφ_nonneg : ∀ x : E4, 0 ≤ φ₀ x
  hφ_cont : Continuous φ₀
  hφ_int_able : Integrable φ₀ volume
  hφ_int : ∫ x : E4, φ₀ x = 1
  c₀ : ℝ
  hc₀_pos : 0 < c₀
  hφ_lower : ∀ x ∈ Metric.closedBall (0 : E4) 1, c₀ ≤ φ₀ x

private lemma exists_lowPassKernel : Nonempty LowPassKernel := by
  let b : ContDiffBump (0 : E4) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let η : SchwartzMap E4 ℂ :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (b.contDiff (n := (⊤ : ℕ∞))))
  let gS : SchwartzMap E4 ℂ := 𝓕 η
  have hgS_real : ∀ x : E4, ((gS x).re : ℂ) = gS x := by
    intro x
    rw [← Complex.conj_eq_iff_re]
    change (starRingEnd ℂ) (∫ ξ : E4, 𝐞 (-⟪ξ, x⟫) • (b ξ : ℂ)) =
      ∫ ξ : E4, 𝐞 (-⟪ξ, x⟫) • (b ξ : ℂ)
    rw [← integral_conj,
      ← integral_neg_eq_self (fun ξ : E4 => (starRingEnd ℂ) (𝐞 (-⟪ξ, x⟫) • (b ξ : ℂ))) volume]
    congr 1
    ext ξ
    simp [Circle.smul_def, map_mul, Circle.starRingEnd_addChar, Complex.conj_ofReal,
      inner_neg_left, neg_neg, b.neg]
  have hgS_zero : (gS 0).re = ∫ ξ : E4, b ξ := by
    have h0 : gS 0 = ((∫ ξ : E4, b ξ : ℝ) : ℂ) := by
      change (∫ ξ : E4, 𝐞 (-⟪ξ, (0 : E4)⟫) • (b ξ : ℂ)) = _
      simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
      exact integral_ofReal
    rw [h0, Complex.ofReal_re]
  have hgS_zero_pos : 0 < (gS 0).re := by
    rw [hgS_zero]
    exact b.integral_pos
  have hcont_re : Continuous (fun x : E4 => (gS x).re) :=
    Complex.continuous_re.comp gS.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_re.continuousAt
    ((gS 0).re / 2) (half_pos hgS_zero_pos)
  let lam : ℝ := min 1 (δ / 2)
  have hlam_pos : 0 < lam := lt_min zero_lt_one (half_pos hδ_pos)
  have hlam_le_one : lam ≤ 1 := min_le_left _ _
  have hgS_lower : ∀ x ∈ Metric.closedBall (0 : E4) 1, (gS 0).re / 2 ≤ (gS (lam • x)).re := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hdist : dist (lam • x) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hlam_pos.le]
      calc lam * ‖x‖ ≤ lam * 1 := mul_le_mul_of_nonneg_left hx hlam_pos.le
        _ ≤ δ / 2 := by linarith [min_le_right 1 (δ / 2)]
        _ < δ := half_lt_self hδ_pos
    have hclose := hδ hdist
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).1]
  let b_lam : ContDiffBump (0 : E4) :=
    ⟨lam * (1 / 8), lam * (1 / 4), by positivity, by linarith⟩
  have hb_lam_eq : ∀ ξ : E4, b_lam ξ = b (lam⁻¹ • ξ) := by
    intro ξ
    rw [b_lam.apply, b.apply, sub_zero, sub_zero]
    have hr : b_lam.rOut / b_lam.rIn = b.rOut / b.rIn := by
      change (lam * (1 / 4)) / (lam * (1 / 8)) = (1 / 4 : ℝ) / (1 / 8)
      rw [mul_div_mul_left _ _ hlam_pos.ne']
    have hs : b_lam.rIn⁻¹ • ξ = b.rIn⁻¹ • (lam⁻¹ • ξ) := by
      change (lam * (1 / 8))⁻¹ • ξ = (1 / 8 : ℝ)⁻¹ • (lam⁻¹ • ξ)
      rw [smul_smul, mul_inv, mul_comm]
    rw [hr, hs]
  let η_lam : SchwartzMap E4 ℂ :=
    (b_lam.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (b_lam.contDiff (n := (⊤ : ℕ∞))))
  have h𝓕_η_lam : ∀ x : E4,
      (𝓕 η_lam : SchwartzMap E4 ℂ) x = ((lam ^ 4 * (gS (lam • x)).re : ℝ) : ℂ) := by
    intro x
    change ∫ ξ : E4, 𝐞 (-⟪ξ, x⟫) • (b_lam ξ : ℂ) = _
    have h1 : ∀ ξ : E4, 𝐞 (-⟪ξ, x⟫) • (b_lam ξ : ℂ) =
        (fun u : E4 => 𝐞 (-⟪u, lam • x⟫) • (b u : ℂ)) (lam⁻¹ • ξ) := by
      intro ξ
      simp only [hb_lam_eq ξ]
      have hinner : -⟪lam⁻¹ • ξ, lam • x⟫ = -⟪ξ, x⟫ := by
        rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
          inv_mul_cancel₀ hlam_pos.ne', one_mul]
      rw [hinner]
    simp_rw [h1]
    have hcomp := Measure.integral_comp_inv_smul_of_nonneg volume
      (fun u : E4 => 𝐞 (-⟪u, lam • x⟫) • (b u : ℂ)) hlam_pos.le
    rw [finrank_euclideanSpace_fin] at hcomp
    change ∫ ξ : E4, (fun u : E4 => 𝐞 (-⟪u, lam • x⟫) • (b u : ℂ)) (lam⁻¹ • ξ) = _
    rw [hcomp]
    change (lam ^ 4 : ℝ) • gS (lam • x) = _
    have hre := hgS_real (lam • x)
    conv_lhs => rw [← hre]
    rw [Complex.real_smul, ← Complex.ofReal_mul]
  let Ψ : SchwartzMap E4 ℂ :=
    SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) η_lam η_lam
  have hΨ_eq : (Ψ : E4 → ℂ) =
      ((η_lam : E4 → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (η_lam : E4 → ℂ)) := by
    ext ξ
    exact SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) η_lam η_lam ξ
  have hΨ_supp_sub : Function.support (Ψ : E4 → ℂ) ⊆ Metric.closedBall (0 : E4) (1 / 2) := by
    rw [hΨ_eq]
    refine (MeasureTheory.support_convolution_subset (ContinuousLinearMap.mul ℂ ℂ)).trans ?_
    intro ξ hξ
    rcases Set.mem_add.mp hξ with ⟨u, hu, v, hv, rfl⟩
    have hu' : u ∈ Metric.ball (0 : E4) (lam * (1 / 4)) := by
      rw [← b_lam.support_eq]
      refine Function.mem_support.mpr fun h0 => hu ?_
      change (b_lam u : ℂ) = 0
      simp [h0]
    have hv' : v ∈ Metric.ball (0 : E4) (lam * (1 / 4)) := by
      rw [← b_lam.support_eq]
      refine Function.mem_support.mpr fun h0 => hv ?_
      change (b_lam v : ℂ) = 0
      simp [h0]
    rw [Metric.mem_ball, dist_zero_right] at hu' hv'
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsum_norm : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    linarith
  have hΨ_tsupp : tsupport (Ψ : E4 → ℂ) ⊆ Metric.closedBall (0 : E4) (1 / 2) :=
    closure_minimal hΨ_supp_sub Metric.isClosed_closedBall
  let Φ : E4 → ℝ := fun x => (lam ^ 4 * (gS (lam • x)).re) ^ 2
  have h𝓕_Ψ : ∀ x : E4, (𝓕 Ψ : SchwartzMap E4 ℂ) x = (Φ x : ℂ) := by
    intro x
    have hc := congrArg (fun f : SchwartzMap E4 ℂ => f x)
      (SchwartzMap.fourier_convolution (ContinuousLinearMap.mul ℂ ℂ) η_lam η_lam)
    rw [SchwartzMap.pairing_apply_apply] at hc
    change (𝓕 Ψ : SchwartzMap E4 ℂ) x =
      (𝓕 η_lam : SchwartzMap E4 ℂ) x * (𝓕 η_lam : SchwartzMap E4 ℂ) x at hc
    rw [hc, h𝓕_η_lam x]
    dsimp [Φ]
    push_cast
    ring
  have hΦ_nonneg : ∀ x : E4, 0 ≤ Φ x := fun x => sq_nonneg _
  have hΦ_int : Integrable Φ volume := by
    have hintC : Integrable (fun x : E4 => (Φ x : ℂ)) volume := by
      have h := (𝓕 Ψ : SchwartzMap E4 ℂ).integrable (μ := volume)
      exact h.congr (Eventually.of_forall h𝓕_Ψ)
    exact Complex.reCLM.integrable_comp hintC
  let c₁ : ℝ := (lam ^ 4 * ((gS 0).re / 2)) ^ 2
  have hc₁_pos : 0 < c₁ := by positivity
  have hΦ_lower : ∀ x ∈ Metric.closedBall (0 : E4) 1, c₁ ≤ Φ x := by
    intro x hx
    dsimp [c₁, Φ]
    have hlow := hgS_lower x hx
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hlow (by positivity)) 2
  let Z : ℝ := ∫ x : E4, Φ x
  have hZ_pos : 0 < Z := by
    have hvol : 0 < volume.real (Metric.ball (0 : E4) 1) := by
      rw [volume_ball_E4 1 (by norm_num)]
      positivity
    calc 0 < c₁ * volume.real (Metric.ball (0 : E4) 1) := mul_pos hc₁_pos hvol
      _ = ∫ _x in Metric.ball (0 : E4) 1, c₁ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Metric.ball (0 : E4) 1, Φ x :=
          setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hΦ_int.integrableOn
            measurableSet_ball (fun x hx => hΦ_lower x (Metric.ball_subset_closedBall hx))
      _ ≤ ∫ x : E4, Φ x := setIntegral_le_integral hΦ_int (Eventually.of_forall hΦ_nonneg)
  have hΨ_zero : Ψ 0 = (Z : ℂ) := by
    have hinv : 𝓕⁻ (𝓕 Ψ) = Ψ := FourierTransform.fourierInv_fourier_eq Ψ
    have h0 : (𝓕⁻ (𝓕 Ψ)) 0 = Ψ 0 := congrArg (fun f => f 0) hinv
    rw [← h0, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul, h𝓕_Ψ]
    exact integral_ofReal
  let ψ₀ : SchwartzMap E4 ℂ := ((Z⁻¹ : ℝ) : ℂ) • Ψ
  let φ₀ : E4 → ℝ := fun x => Z⁻¹ * Φ x
  let φ₀S : SchwartzMap E4 ℂ := 𝓕 ψ₀
  have hψ₀_tsupp : tsupport (ψ₀ : E4 → ℂ) ⊆ Metric.closedBall (0 : E4) (1 / 2) :=
    Set.Subset.trans (tsupport_smul_subset_right (fun _ : E4 => ((Z⁻¹ : ℝ) : ℂ)) (Ψ : E4 → ℂ)) hΨ_tsupp
  have hψ₀_cs : HasCompactSupport (ψ₀ : E4 → ℂ) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) (1 / 2)) (isClosed_tsupport _) hψ₀_tsupp
  have hψ₀_ball : tsupport (ψ₀ : E4 → ℂ) ⊆ Metric.ball (0 : E4) 1 :=
    hψ₀_tsupp.trans (Metric.closedBall_subset_ball (by norm_num))
  have hψ₀_zero : ψ₀ 0 = 1 := by
    change ((Z⁻¹ : ℝ) : ℂ) * Ψ 0 = 1
    rw [hΨ_zero, ← Complex.ofReal_mul, inv_mul_cancel₀ hZ_pos.ne', Complex.ofReal_one]
  have hφ₀S_eq : ∀ x : E4, φ₀S x = (φ₀ x : ℂ) := by
    intro x
    dsimp only [φ₀S, φ₀, ψ₀]
    rw [FourierTransform.fourier_smul]
    change ((Z⁻¹ : ℝ) : ℂ) * (𝓕 Ψ : SchwartzMap E4 ℂ) x = ((Z⁻¹ * Φ x : ℝ) : ℂ)
    rw [h𝓕_Ψ x, Complex.ofReal_mul]
  have hφ₀_fourier : ∀ x : E4, 𝓕 (ψ₀ : E4 → ℂ) x = (φ₀ x : ℂ) := fun x =>
    hφ₀S_eq x
  have hφ₀_cont : Continuous φ₀ := by
    have hre : φ₀ = fun x : E4 => (φ₀S x).re := by
      ext x
      rw [hφ₀S_eq x, Complex.ofReal_re]
    rw [hre]
    exact Complex.continuous_re.comp φ₀S.continuous
  refine ⟨{
    ψ₀ := ψ₀
    φ₀ := φ₀
    φ₀S := φ₀S
    hψ_supp := hψ₀_ball
    hψ_cs := hψ₀_cs
    hψ_zero := hψ₀_zero
    hφ_fourier := hφ₀_fourier
    hφS_eq := hφ₀S_eq
    hφ_nonneg := fun x => mul_nonneg (inv_nonneg.mpr hZ_pos.le) (hΦ_nonneg x)
    hφ_cont := hφ₀_cont
    hφ_int_able := hΦ_int.const_mul Z⁻¹
    hφ_int := by
      dsimp [φ₀]
      rw [integral_const_mul, inv_mul_cancel₀ hZ_pos.ne']
    c₀ := Z⁻¹ * c₁
    hc₀_pos := mul_pos (inv_pos.mpr hZ_pos) hc₁_pos
    hφ_lower := fun x hx => mul_le_mul_of_nonneg_left (hΦ_lower x hx) (inv_nonneg.mpr hZ_pos.le)
  }⟩

private lemma lowPass_conv_eq_half (K : LowPassKernel) (X : CountingConfig)
    (hgap : X.HasUnitFourierGap) (y : E4) :
    Summable (fun x : E4 => (X.mult x : ℝ) * K.φ₀ (x - y)) ∧
      (∑' x : E4, (X.mult x : ℝ) * K.φ₀ (x - y)) = 1 / 2 := by
  let f_y : E4 → ℂ := fun ξ => (𝐞 ⟪y, ξ⟫ : ℂ) * K.ψ₀ ξ
  have hcs_fy : HasCompactSupport f_y := K.hψ_cs.mul_left
  have hcd_fy : ContDiff ℝ (⊤ : ℕ∞) f_y :=
    (contDiff_fourierChar_inner y).mul (K.ψ₀.smooth (⊤ : ℕ∞))
  let ψ_y : SchwartzMap E4 ℂ := hcs_fy.toSchwartzMap hcd_fy
  have hsupp_y : tsupport (ψ_y : E4 → ℂ) ⊆ Metric.ball (0 : E4) 1 := by
    have hsub : tsupport (ψ_y : E4 → ℂ) ⊆ tsupport (K.ψ₀ : E4 → ℂ) :=
      tsupport_mul_subset_right (f := fun ξ : E4 => (𝐞 ⟪y, ξ⟫ : ℂ)) (g := (K.ψ₀ : E4 → ℂ))
    exact hsub.trans K.hψ_supp
  have hzero_y : ψ_y 0 = 1 := by
    change (𝐞 ⟪y, (0 : E4)⟫ : ℂ) * K.ψ₀ 0 = 1
    rw [inner_zero_right, AddChar.map_zero_eq_one, Circle.coe_one, one_mul, K.hψ_zero]
  have h𝓕_y : ∀ x : E4, 𝓕 (ψ_y : E4 → ℂ) x = (K.φ₀ (x - y) : ℂ) := by
    intro x
    rw [← K.hφ_fourier (x - y), Real.fourier_eq, Real.fourier_eq]
    congr 1
    ext ξ
    simp only [ψ_y, HasCompactSupport.toSchwartzMap_toFun, f_y, Circle.smul_def, smul_eq_mul,
      ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    have hexp : -⟪ξ, x⟫ + ⟪y, ξ⟫ = -⟪ξ, x - y⟫ := by
      rw [real_inner_comm ξ y, inner_sub_right]
      ring
    rw [hexp]
  have hgap_y := hgap ψ_y hsupp_y
  simp_rw [h𝓕_y, hzero_y, mul_one] at hgap_y
  have hgap_y' : Complex.ofReal (∑' x : E4, (X.mult x : ℝ) * K.φ₀ (x - y)) =
      Complex.ofReal (1 / 2) := by
    rw [Complex.ofReal_tsum]
    convert hgap_y using 2
    ext x
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
  have htsum_eq : (∑' x : E4, (X.mult x : ℝ) * K.φ₀ (x - y)) = 1 / 2 :=
    Complex.ofReal_injective hgap_y'
  have hsum_able : Summable (fun x : E4 => (X.mult x : ℝ) * K.φ₀ (x - y)) := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at htsum_eq
    norm_num at htsum_eq
  exact ⟨hsum_able, htsum_eq⟩

/-! ## Step 2: Uniform unit-ball bound and centered-ball density `1 / 2` -/

/-- Absolute uniform unit-ball count bound for all translation-bounded unit-gap configurations. -/
theorem uniform_unit_ball_bound_of_unit_gap :
    ∃ M₀ : ℕ, ∀ (X : CountingConfig),
      X.IsTranslationBounded → X.HasUnitFourierGap →
        ∀ y : E4, X.countInClosedBall y 1 ≤ M₀ := by
  obtain ⟨K⟩ := exists_lowPassKernel
  refine ⟨⌊(1 : ℝ) / (2 * K.c₀)⌋₊, fun X _htb hgap y => ?_⟩
  obtain ⟨hsum_able, htsum⟩ := lowPass_conv_eq_half K X hgap y
  let S := (X.finite_closedBall y 1).toFinset
  have hle1 : K.c₀ * (X.countInClosedBall y 1 : ℝ) ≤
      ∑ x ∈ S, (X.mult x : ℝ) * K.φ₀ (x - y) := by
    unfold CountingConfig.countInClosedBall
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hx_mem : x ∈ Metric.closedBall y 1 := ((X.finite_closedBall y 1).mem_toFinset.mp hx).1
    have hxy : x - y ∈ Metric.closedBall (0 : E4) 1 := by
      rwa [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
    have hc := K.hφ_lower (x - y) hxy
    have hm : (0 : ℝ) ≤ (X.mult x : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hle2 : ∑ x ∈ S, (X.mult x : ℝ) * K.φ₀ (x - y) ≤
      ∑' x : E4, (X.mult x : ℝ) * K.φ₀ (x - y) :=
    hsum_able.sum_le_tsum S (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (K.hφ_nonneg _))
  have hle3 : (X.countInClosedBall y 1 : ℝ) ≤ (1 : ℝ) / (2 * K.c₀) := by
    have hc0 : 0 < K.c₀ := K.hc₀_pos
    rw [le_div_iff₀ (by positivity)]
    linarith [hle1, hle2, htsum]
  exact Nat.le_floor hle3

private lemma setIntegral_sub_left_ball (f : E4 → ℝ) (x : E4) (r : ℝ) :
    (∫ y in Metric.ball (0 : E4) r, f (x - y)) =
      ∫ u in {u : E4 | x - u ∈ Metric.ball (0 : E4) r}, f u := by
  let s : Set E4 := Metric.ball (0 : E4) r
  let t : Set E4 := (fun u : E4 => x - u) ⁻¹' s
  have ht : MeasurableSet t := measurableSet_ball.preimage (continuous_const.sub continuous_id).measurable
  calc (∫ y in s, f (x - y))
      = ∫ y : E4, s.indicator (fun y => f (x - y)) y := (integral_indicator measurableSet_ball).symm
    _ = ∫ y : E4, t.indicator f (x - y) := by
        congr 1
        ext y
        by_cases hy : y ∈ s <;> simp [t, hy, sub_sub_self]
    _ = ∫ u : E4, t.indicator f u := integral_sub_left_eq_self (t.indicator f) volume x
    _ = ∫ u in t, f u := integral_indicator ht

/-- Every translation-bounded counting configuration with the exact unit Fourier gap has
centered-ball density `1/2`. -/
theorem density_half_of_unit_gap
    (X : CountingConfig) (htb : X.IsTranslationBounded) (hgap : X.HasUnitFourierGap) :
    X.HasDensity (1 / 2) := by
  classical
  obtain ⟨K⟩ := exists_lowPassKernel
  rcases htb with ⟨M, hM⟩
  obtain ⟨C₁₀, hC₁₀_pos, hC₁₀_S⟩ := schwartz_decay_pow K.φ₀S 10
  have hC₁₀ : ∀ z : E4, (1 + ‖z‖) ^ 10 * K.φ₀ z ≤ C₁₀ := by
    intro z
    have h := hC₁₀_S z
    rw [K.hφS_eq z, Complex.norm_real, Real.norm_of_nonneg (K.hφ_nonneg z)] at h
    exact h
  let α : ℝ → ℝ := fun L => ∫ u in Metric.ball (0 : E4) L, K.φ₀ u
  have hα_le_one : ∀ L : ℝ, α L ≤ 1 := fun L =>
    (setIntegral_le_integral K.hφ_int_able (Eventually.of_forall K.hφ_nonneg)).trans K.hφ_int.le
  have hα1_pos : 0 < α 1 := by
    have hvol : 0 < volume.real (Metric.ball (0 : E4) 1) := by
      rw [volume_ball_E4 1 (by norm_num)]
      positivity
    calc 0 < K.c₀ * volume.real (Metric.ball (0 : E4) 1) := mul_pos K.hc₀_pos hvol
      _ = ∫ _u in Metric.ball (0 : E4) 1, K.c₀ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ u in Metric.ball (0 : E4) 1, K.φ₀ u :=
          setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) K.hφ_int_able.integrableOn
            measurableSet_ball (fun u hu => K.hφ_lower u (Metric.ball_subset_closedBall hu))
  have hα_tendsto : Tendsto (fun n : ℕ => α (n : ℝ)) atTop (𝓝 1) := by
    let F : ℕ → E4 → ℝ := fun n u => (Metric.ball (0 : E4) (n : ℝ)).indicator K.φ₀ u
    have hα_eq : (fun n : ℕ => α (n : ℝ)) = fun n : ℕ => ∫ u : E4, F n u := by
      ext n
      exact (integral_indicator measurableSet_ball).symm
    rw [hα_eq, ← K.hφ_int]
    refine tendsto_integral_of_dominated_convergence K.φ₀ ?_ K.hφ_int_able ?_ ?_
    · intro n
      rw [aestronglyMeasurable_indicator_iff measurableSet_ball]
      exact K.hφ_int_able.integrableOn.aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun u => ?_
      by_cases hu : u ∈ Metric.ball (0 : E4) (n : ℝ) <;>
        simp [F, hu, Real.norm_of_nonneg (K.hφ_nonneg u), K.hφ_nonneg u]
    · refine Eventually.of_forall fun u => ?_
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈‖u‖⌉₊ + 1) fun n hn => ?_
      have hlt : ‖u‖ < (n : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil ‖u‖) (by exact_mod_cast Nat.lt_of_succ_le hn)
      have hu : u ∈ Metric.ball (0 : E4) (n : ℝ) := by
        rwa [Metric.mem_ball, dist_zero_right]
      simp [F, hu]
  have hupper_ball : ∀ R L : ℝ, 0 < R → 0 < L →
      α L * (X.countInBall R : ℝ) ≤ (1 / 2) * volume.real (Metric.ball (0 : E4) (R + L)) := by
    intro R L hR hL
    let S := (X.locallyFinite R).toFinset
    have hpt : ∀ y ∈ Metric.ball (0 : E4) (R + L),
        ∑ x ∈ S, (X.mult x : ℝ) * K.φ₀ (x - y) ≤ 1 / 2 := by
      intro y _
      obtain ⟨hs, ht⟩ := lowPass_conv_eq_half K X hgap y
      exact (hs.sum_le_tsum S (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (K.hφ_nonneg _))).trans
        ht.le
    have hintS : ∀ x : E4, Integrable (fun y : E4 => (X.mult x : ℝ) * K.φ₀ (x - y)) volume :=
      fun x => (K.hφ_int_able.comp_sub_left x).const_mul (X.mult x : ℝ)
    have hint_sum : Integrable (fun y : E4 => ∑ x ∈ S, (X.mult x : ℝ) * K.φ₀ (x - y)) volume :=
      integrable_finsetSum S (fun x _ => hintS x)
    have h1 : (∫ y in Metric.ball (0 : E4) (R + L), ∑ x ∈ S, (X.mult x : ℝ) * K.φ₀ (x - y)) ≤
        (1 / 2) * volume.real (Metric.ball (0 : E4) (R + L)) := by
      calc (∫ y in Metric.ball (0 : E4) (R + L), ∑ x ∈ S, (X.mult x : ℝ) * K.φ₀ (x - y))
          ≤ ∫ _y in Metric.ball (0 : E4) (R + L), (1 / 2 : ℝ) :=
            setIntegral_mono_on hint_sum.integrableOn (integrableOn_const measure_ball_lt_top.ne)
              measurableSet_ball hpt
        _ = (1 / 2) * volume.real (Metric.ball (0 : E4) (R + L)) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h2 : α L * (X.countInBall R : ℝ) ≤
        ∫ y in Metric.ball (0 : E4) (R + L), ∑ x ∈ S, (X.mult x : ℝ) * K.φ₀ (x - y) := by
      rw [integral_finsetSum S (fun x _ => (hintS x).integrableOn)]
      unfold CountingConfig.countInBall
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      rw [integral_const_mul, mul_comm (α L)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [setIntegral_sub_left_ball]
      have hxR : ‖x‖ < R := by
        have hm := ((X.locallyFinite R).mem_toFinset.mp hx).1
        rwa [Metric.mem_ball, dist_zero_right] at hm
      refine setIntegral_mono_set K.hφ_int_able.integrableOn
        (Eventually.of_forall K.hφ_nonneg) (Eventually.of_forall fun u hu => ?_)
      rw [Metric.mem_ball, dist_zero_right] at hu
      change x - u ∈ Metric.ball (0 : E4) (R + L)
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖x - u‖ ≤ ‖x‖ + ‖u‖ := norm_sub_le x u
        _ < R + L := add_lt_add hxR hu
    exact h2.trans h1
  have hlower_ball : ∀ R L : ℝ, 1 ≤ L → 2 * L ≤ R →
      (1 / 2) * volume.real (Metric.ball (0 : E4) (R - L)) ≤
        (X.countInBall R : ℝ) +
          (1 - α L) * ((1 / 2) / α 1) * volume.real (Metric.ball (0 : E4) (2 * R + 1)) +
          ((C₁₀ * 2 ^ 10 / (1 + 2 * R) ^ 2) * (65536 * (M : ℝ))) *
            volume.real (Metric.ball (0 : E4) (R - L)) := by
    intro R L hL1 hRL
    let S₁ := (X.locallyFinite R).toFinset
    let S₂ := (X.locallyFinite (2 * R)).toFinset
    have hS₁₂ : S₁ ⊆ S₂ := by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx ⊢
      refine ⟨Metric.ball_subset_ball (by linarith) hx.1, hx.2⟩
    let tailConst : ℝ := (C₁₀ * 2 ^ 10 / (1 + 2 * R) ^ 2) * (65536 * (M : ℝ))
    have hpt : ∀ y ∈ Metric.ball (0 : E4) (R - L),
        (1 / 2 : ℝ) ≤ (∑ x ∈ S₂, (X.mult x : ℝ) * K.φ₀ (x - y)) + tailConst := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      obtain ⟨hsum_y, htsum_y⟩ := lowPass_conv_eq_half K X hgap y
      rw [← htsum_y, ← hsum_y.sum_add_tsum_subtype_compl S₂]
      refine add_le_add_right ?_ _
      have hterm_le : ∀ x : {x : E4 // x ∉ S₂},
          (X.mult x.1 : ℝ) * K.φ₀ (x.1 - y) ≤
            (C₁₀ * 2 ^ 10 / (1 + 2 * R) ^ 2) * ((X.mult x.1 : ℝ) / (1 + ‖x.1‖) ^ 8) := by
        intro x
        by_cases hmx : X.mult x.1 = 0
        · simp [hmx]
        · have hx_out : 2 * R ≤ ‖x.1‖ := by
            by_contra hlt
            push_neg at hlt
            apply x.2
            rw [Set.Finite.mem_toFinset]
            exact ⟨by rwa [Metric.mem_ball, dist_zero_right], hmx⟩
          have hxy_norm : ‖x.1‖ / 2 ≤ ‖x.1 - y‖ := by
            have htri : ‖x.1‖ ≤ ‖x.1 - y‖ + ‖y‖ := by
              calc ‖x.1‖ = ‖(x.1 - y) + y‖ := by congr 1; abel
                _ ≤ ‖x.1 - y‖ + ‖y‖ := norm_add_le _ _
            linarith
          have h1 : 1 + ‖x.1‖ ≤ 2 * (1 + ‖x.1 - y‖) := by linarith
          have hpow10 : (1 + ‖x.1‖) ^ 10 ≤ 2 ^ 10 * (1 + ‖x.1 - y‖) ^ 10 := by
            calc (1 + ‖x.1‖) ^ 10 ≤ (2 * (1 + ‖x.1 - y‖)) ^ 10 :=
                  pow_le_pow_left₀ (by positivity) h1 10
              _ = 2 ^ 10 * (1 + ‖x.1 - y‖) ^ 10 := by ring
          have hφ_xy : K.φ₀ (x.1 - y) ≤ (C₁₀ * 2 ^ 10) / (1 + ‖x.1‖) ^ 10 := by
            rw [le_div_iff₀' (by positivity)]
            calc (1 + ‖x.1‖) ^ 10 * K.φ₀ (x.1 - y)
                ≤ (2 ^ 10 * (1 + ‖x.1 - y‖) ^ 10) * K.φ₀ (x.1 - y) :=
                  mul_le_mul_of_nonneg_right hpow10 (K.hφ_nonneg _)
              _ = 2 ^ 10 * ((1 + ‖x.1 - y‖) ^ 10 * K.φ₀ (x.1 - y)) := by ring
              _ ≤ 2 ^ 10 * C₁₀ := mul_le_mul_of_nonneg_left (hC₁₀ (x.1 - y)) (by positivity)
              _ = C₁₀ * 2 ^ 10 := by ring
          have h12R_pos : 0 < 1 + 2 * R := by linarith
          have hpow2 : (1 + 2 * R) ^ 2 ≤ (1 + ‖x.1‖) ^ 2 :=
            pow_le_pow_left₀ h12R_pos.le (by linarith) 2
          have hφ_xy2 : K.φ₀ (x.1 - y) ≤
              (C₁₀ * 2 ^ 10 / (1 + 2 * R) ^ 2) * (1 / (1 + ‖x.1‖) ^ 8) := by
            calc K.φ₀ (x.1 - y) ≤ (C₁₀ * 2 ^ 10) / (1 + ‖x.1‖) ^ 10 := hφ_xy
              _ = ((C₁₀ * 2 ^ 10) / (1 + ‖x.1‖) ^ 2) * (1 / (1 + ‖x.1‖) ^ 8) := by
                  have hx1p : (1 + ‖x.1‖) ≠ 0 := by positivity
                  field_simp [hx1p]
              _ ≤ (C₁₀ * 2 ^ 10 / (1 + 2 * R) ^ 2) * (1 / (1 + ‖x.1‖) ^ 8) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact div_le_div_of_nonneg_left (by positivity) (pow_pos h12R_pos 2) hpow2
          calc (X.mult x.1 : ℝ) * K.φ₀ (x.1 - y)
              ≤ (X.mult x.1 : ℝ) *
                  ((C₁₀ * 2 ^ 10 / (1 + 2 * R) ^ 2) * (1 / (1 + ‖x.1‖) ^ 8)) :=
                mul_le_mul_of_nonneg_left hφ_xy2 (Nat.cast_nonneg _)
            _ = (C₁₀ * 2 ^ 10 / (1 + 2 * R) ^ 2) * ((X.mult x.1 : ℝ) / (1 + ‖x.1‖) ^ 8) := by ring
      have hdom_sum : Summable (fun x : E4 =>
          (C₁₀ * 2 ^ 10 / (1 + 2 * R) ^ 2) * ((X.mult x : ℝ) / (1 + ‖x‖) ^ 8)) :=
        (tb_summable_inv_pow8 X M hM).mul_left _
      have hsub_lhs : Summable (fun x : {x : E4 // x ∉ S₂} => (X.mult x.1 : ℝ) * K.φ₀ (x.1 - y)) :=
        hsum_y.subtype _
      calc (∑' x : {x : E4 // x ∉ S₂}, (X.mult x.1 : ℝ) * K.φ₀ (x.1 - y))
          ≤ ∑' x : {x : E4 // x ∉ S₂},
              (C₁₀ * 2 ^ 10 / (1 + 2 * R) ^ 2) * ((X.mult x.1 : ℝ) / (1 + ‖x.1‖) ^ 8) :=
            hsub_lhs.tsum_le_tsum hterm_le (hdom_sum.subtype _)
        _ ≤ ∑' x : E4,
              (C₁₀ * 2 ^ 10 / (1 + 2 * R) ^ 2) * ((X.mult x : ℝ) / (1 + ‖x‖) ^ 8) := by
            have heq_split := hdom_sum.sum_add_tsum_subtype_compl S₂
            have hS2_nn : 0 ≤ ∑ x ∈ S₂,
                (C₁₀ * 2 ^ 10 / (1 + 2 * R) ^ 2) * ((X.mult x : ℝ) / (1 + ‖x‖) ^ 8) :=
              Finset.sum_nonneg fun _ _ => by positivity
            linarith only [heq_split, hS2_nn]
        _ = (C₁₀ * 2 ^ 10 / (1 + 2 * R) ^ 2) * (∑' x : E4, (X.mult x : ℝ) / (1 + ‖x‖) ^ 8) :=
            tsum_mul_left
        _ ≤ tailConst :=
            mul_le_mul_of_nonneg_left (tb_tsum_inv_pow8_le X M hM) (by positivity)
    have hintS : ∀ x : E4, Integrable (fun y : E4 => (X.mult x : ℝ) * K.φ₀ (x - y)) volume :=
      fun x => (K.hφ_int_able.comp_sub_left x).const_mul (X.mult x : ℝ)
    have hint_S₂ : IntegrableOn (fun y : E4 => ∑ x ∈ S₂, (X.mult x : ℝ) * K.φ₀ (x - y))
        (Metric.ball (0 : E4) (R - L)) volume :=
      (integrable_finsetSum S₂ (fun x _ => hintS x)).integrableOn
    have hint_rhs : IntegrableOn
        (fun y : E4 => (∑ x ∈ S₂, (X.mult x : ℝ) * K.φ₀ (x - y)) + tailConst)
        (Metric.ball (0 : E4) (R - L)) volume :=
      hint_S₂.add (integrableOn_const measure_ball_lt_top.ne)
    have hint_int : (1 / 2) * volume.real (Metric.ball (0 : E4) (R - L)) ≤
        (∫ y in Metric.ball (0 : E4) (R - L), ∑ x ∈ S₂, (X.mult x : ℝ) * K.φ₀ (x - y)) +
          tailConst * volume.real (Metric.ball (0 : E4) (R - L)) := by
      calc (1 / 2) * volume.real (Metric.ball (0 : E4) (R - L))
          = ∫ _y in Metric.ball (0 : E4) (R - L), (1 / 2 : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in Metric.ball (0 : E4) (R - L),
              ((∑ x ∈ S₂, (X.mult x : ℝ) * K.φ₀ (x - y)) + tailConst) :=
            setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint_rhs
              measurableSet_ball hpt
        _ = (∫ y in Metric.ball (0 : E4) (R - L), ∑ x ∈ S₂, (X.mult x : ℝ) * K.φ₀ (x - y)) +
              tailConst * volume.real (Metric.ball (0 : E4) (R - L)) := by
            rw [integral_add hint_S₂ (integrableOn_const measure_ball_lt_top.ne),
              setIntegral_const, smul_eq_mul, mul_comm tailConst]
    rw [integral_finsetSum S₂ (fun x _ => (hintS x).integrableOn), ← Finset.sum_sdiff hS₁₂] at hint_int
    have hsum1 : ∑ x ∈ S₁, ∫ y in Metric.ball (0 : E4) (R - L), (X.mult x : ℝ) * K.φ₀ (x - y) ≤
        (X.countInBall R : ℝ) := by
      unfold CountingConfig.countInBall
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [integral_const_mul]
      have hle1 : ∫ y in Metric.ball (0 : E4) (R - L), K.φ₀ (x - y) ≤ 1 := by
        rw [setIntegral_sub_left_ball]
        exact (setIntegral_le_integral K.hφ_int_able (Eventually.of_forall K.hφ_nonneg)).trans
          K.hφ_int.le
      nlinarith [Nat.cast_nonneg (α := ℝ) (X.mult x)]
    have hsum2 : ∑ x ∈ S₂ \ S₁,
          ∫ y in Metric.ball (0 : E4) (R - L), (X.mult x : ℝ) * K.φ₀ (x - y) ≤
        (1 - α L) * ((1 / 2) / α 1) * volume.real (Metric.ball (0 : E4) (2 * R + 1)) := by
      have hterm : ∀ x ∈ S₂ \ S₁,
          ∫ y in Metric.ball (0 : E4) (R - L), (X.mult x : ℝ) * K.φ₀ (x - y) ≤
            (X.mult x : ℝ) * (1 - α L) := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        have hx_mem2 := (X.locallyFinite (2 * R)).mem_toFinset.mp hx.1
        have hx_ge_R : R ≤ ‖x‖ := by
          by_contra hlt
          push_neg at hlt
          apply hx.2
          rw [Set.Finite.mem_toFinset]
          exact ⟨by rwa [Metric.mem_ball, dist_zero_right], hx_mem2.2⟩
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [setIntegral_sub_left_ball]
        calc (∫ u in {u : E4 | x - u ∈ Metric.ball (0 : E4) (R - L)}, K.φ₀ u)
            ≤ ∫ u in (Metric.ball (0 : E4) L)ᶜ, K.φ₀ u := by
              refine setIntegral_mono_set K.hφ_int_able.integrableOn
                (Eventually.of_forall K.hφ_nonneg) (Eventually.of_forall fun u hu => ?_)
              change x - u ∈ Metric.ball (0 : E4) (R - L) at hu
              rw [Metric.mem_ball, dist_zero_right] at hu
              rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
              have htri : ‖x‖ ≤ ‖x - u‖ + ‖u‖ := by
                calc ‖x‖ = ‖(x - u) + u‖ := by congr 1; abel
                  _ ≤ ‖x - u‖ + ‖u‖ := norm_add_le _ _
              linarith
          _ = 1 - α L := by
              rw [setIntegral_compl measurableSet_ball K.hφ_int_able, K.hφ_int]
      have hcnt2 : (X.countInBall (2 * R) : ℝ) ≤
          ((1 / 2) / α 1) * volume.real (Metric.ball (0 : E4) (2 * R + 1)) := by
        have hup2 := hupper_ball (2 * R) 1 (by linarith) zero_lt_one
        rw [div_mul_eq_mul_div, le_div_iff₀' hα1_pos]
        exact hup2
      calc ∑ x ∈ S₂ \ S₁, ∫ y in Metric.ball (0 : E4) (R - L), (X.mult x : ℝ) * K.φ₀ (x - y)
          ≤ ∑ x ∈ S₂ \ S₁, (X.mult x : ℝ) * (1 - α L) := Finset.sum_le_sum hterm
        _ = (∑ x ∈ S₂ \ S₁, (X.mult x : ℝ)) * (1 - α L) := by rw [← Finset.sum_mul]
        _ ≤ (X.countInBall (2 * R) : ℝ) * (1 - α L) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith [hα_le_one L])
            unfold CountingConfig.countInBall
            rw [Nat.cast_sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ (((1 / 2) / α 1) * volume.real (Metric.ball (0 : E4) (2 * R + 1))) * (1 - α L) :=
            mul_le_mul_of_nonneg_right hcnt2 (by linarith [hα_le_one L])
        _ = (1 - α L) * ((1 / 2) / α 1) * volume.real (Metric.ball (0 : E4) (2 * R + 1)) := by ring
    dsimp only [tailConst] at hint_int
    linarith only [hint_int, hsum1, hsum2]
  rw [CountingConfig.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  let C_ann : ℝ := ((1 / 2) / α 1) * 81 + 1
  have hC_ann_pos : 0 < C_ann := by positivity
  let δ₁ : ℝ := min (1 / 4) (min (ε / 4) ((ε / 4) / C_ann))
  have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hα_tendsto δ₁ hδ₁_pos
  let n : ℕ := max N₀ 1
  let L : ℝ := (n : ℝ)
  have hL1 : 1 ≤ L := by dsimp [L, n]; exact_mod_cast le_max_right N₀ 1
  have hαL_dist : |α L - 1| < δ₁ := by
    simpa [Real.dist_eq, L] using hN₀ n (le_max_left N₀ 1)
  have hαL_gt : 3 / 4 < α L := by
    have h1 : δ₁ ≤ 1 / 4 := min_le_left _ _
    linarith [(abs_lt.mp hαL_dist).1]
  have hαL_pos : 0 < α L := by linarith
  have h1_sub_αL_nonneg : 0 ≤ 1 - α L := by linarith [hα_le_one L]
  have h1_sub_αL_lt : 1 - α L < δ₁ := by linarith [(abs_lt.mp hαL_dist).1]
  have hann_err : (1 - α L) * ((1 / 2) / α 1) * 81 < ε / 4 := by
    have hδ_ann : δ₁ ≤ (ε / 4) / C_ann := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : (1 - α L) * (((1 / 2) / α 1) * 81) < ((ε / 4) / C_ann) * C_ann := by
      calc (1 - α L) * (((1 / 2) / α 1) * 81)
          ≤ (1 - α L) * C_ann := by
            refine mul_le_mul_of_nonneg_left ?_ h1_sub_αL_nonneg
            dsimp [C_ann]; linarith
        _ < δ₁ * C_ann := mul_lt_mul_of_pos_right h1_sub_αL_lt hC_ann_pos
        _ ≤ ((ε / 4) / C_ann) * C_ann := mul_le_mul_of_nonneg_right hδ_ann hC_ann_pos.le
    rw [div_mul_cancel₀ _ hC_ann_pos.ne'] at h1
    linarith
  have hdiv_αL : (1 / 2) / α L < 1 / 2 + ε / 4 := by
    have hδ_eps : δ₁ ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
    rw [div_lt_iff₀ hαL_pos]
    nlinarith
  let R_tail : ℝ := Real.sqrt ((C₁₀ * 2 ^ 10 * (65536 * ((M : ℝ) + 1))) / (ε / 4)) + 1
  let R₀ : ℝ := max (2 * L) (max ((60 * L) / ε) R_tail)
  refine ⟨R₀, fun R hR => ?_⟩
  have hR_ge_2L : 2 * L ≤ R := le_trans (le_max_left _ _) hR
  have hR_ge_60 : (60 * L) / ε ≤ R := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hR
  have hR_ge_tail : R_tail ≤ R := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hR
  have hR_pos : 0 < R := by linarith
  have hvolR : volume.real (Metric.ball (0 : E4) R) = Real.pi ^ 2 * R ^ 4 / 2 :=
    volume_ball_E4 R hR_pos.le
  have hvolR_pos : 0 < volume.real (Metric.ball (0 : E4) R) := by
    rw [hvolR]; positivity
  have hLR_nonneg : 0 ≤ L / R := by positivity
  have hLR_le_one : L / R ≤ 1 := by
    rw [div_le_one hR_pos]; linarith
  have h15_LR : 15 * (L / R) ≤ ε / 4 := by
    rw [div_le_iff₀ hε] at hR_ge_60
    rw [mul_div_assoc', div_le_iff₀ hR_pos]
    linarith
  have hup_ratio : (X.countInBall R : ℝ) / volume.real (Metric.ball (0 : E4) R) < 1 / 2 + ε := by
    have hup := hupper_ball R L hR_pos (by linarith)
    have hvol_RL : volume.real (Metric.ball (0 : E4) (R + L)) /
        volume.real (Metric.ball (0 : E4) R) = (1 + L / R) ^ 4 := by
      rw [volume_ball_E4 (R + L) (by linarith), hvolR]
      have hpi : Real.pi ^ 2 ≠ 0 := by positivity
      have hR4 : R ^ 4 ≠ 0 := by positivity
      field_simp [hpi, hR4]
    have hpow4_up : (1 + L / R) ^ 4 ≤ 1 + 15 * (L / R) := by
      have hsq : (L / R) ^ 2 ≤ L / R := by nlinarith
      have hcu : (L / R) ^ 3 ≤ L / R := by nlinarith
      have hqu : (L / R) ^ 4 ≤ L / R := by nlinarith
      linarith [show (1 + L / R) ^ 4 = 1 + 4 * (L / R) + 6 * (L / R) ^ 2 + 4 * (L / R) ^ 3 + (L / R) ^ 4 by ring]
    have h1 : (X.countInBall R : ℝ) / volume.real (Metric.ball (0 : E4) R) ≤
        ((1 / 2) / α L) * (1 + L / R) ^ 4 := by
      rw [← hvol_RL, div_mul_div_comm, mul_comm (α L), div_le_div_iff₀ hvolR_pos (mul_pos hvolR_pos hαL_pos)]
      nlinarith
    have hdiv_le1 : (1 / 2) / α L ≤ 1 := by
      rw [div_le_one hαL_pos]; linarith
    calc (X.countInBall R : ℝ) / volume.real (Metric.ball (0 : E4) R)
        ≤ ((1 / 2) / α L) * (1 + L / R) ^ 4 := h1
      _ ≤ ((1 / 2) / α L) * (1 + 15 * (L / R)) :=
          mul_le_mul_of_nonneg_left hpow4_up (by positivity)
      _ ≤ (1 / 2) / α L + 15 * (L / R) := by nlinarith
      _ < (1 / 2 + ε / 4) + ε / 4 := by linarith
      _ < 1 / 2 + ε := by linarith
  have hlow_ratio : 1 / 2 - ε < (X.countInBall R : ℝ) / volume.real (Metric.ball (0 : E4) R) := by
    have hlow := hlower_ball R L hL1 hR_ge_2L
    have hvol_RmL : volume.real (Metric.ball (0 : E4) (R - L)) /
        volume.real (Metric.ball (0 : E4) R) = (1 - L / R) ^ 4 := by
      rw [volume_ball_E4 (R - L) (by linarith), hvolR]
      have hpi : Real.pi ^ 2 ≠ 0 := by positivity
      have hR4 : R ^ 4 ≠ 0 := by positivity
      field_simp [hpi, hR4]
    have hvol_2R1 : volume.real (Metric.ball (0 : E4) (2 * R + 1)) /
        volume.real (Metric.ball (0 : E4) R) ≤ 81 := by
      rw [volume_ball_E4 (2 * R + 1) (by linarith), hvolR, div_le_iff₀ (by positivity)]
      have h2R1 : 2 * R + 1 ≤ 3 * R := by linarith
      have hp4 : (2 * R + 1) ^ 4 ≤ (3 * R) ^ 4 :=
        pow_le_pow_left₀ (by positivity) h2R1 4
      have hpi_pos : 0 < Real.pi ^ 2 := by positivity
      nlinarith
    have hpow4_low : 1 - 4 * (L / R) ≤ (1 - L / R) ^ 4 := by
      nlinarith [sq_nonneg (L / R), sq_nonneg ((L / R) * (1 - L / R))]
    have hRmL_le1 : volume.real (Metric.ball (0 : E4) (R - L)) /
        volume.real (Metric.ball (0 : E4) R) ≤ 1 := by
      rw [hvol_RmL]
      exact pow_le_one₀ (by linarith) (by linarith)
    have htail_lt : (C₁₀ * 2 ^ 10 / (1 + 2 * R) ^ 2) * (65536 * (M : ℝ)) < ε / 4 := by
      have hR_gt_sqrt :
          Real.sqrt ((C₁₀ * 2 ^ 10 * (65536 * ((M : ℝ) + 1))) / (ε / 4)) < 1 + 2 * R := by
        dsimp [R_tail] at hR_ge_tail
        linarith
      have hsq_gt :
          (C₁₀ * 2 ^ 10 * (65536 * ((M : ℝ) + 1))) / (ε / 4) < (1 + 2 * R) ^ 2 := by
        have hnonneg : 0 ≤ (C₁₀ * 2 ^ 10 * (65536 * ((M : ℝ) + 1))) / (ε / 4) := by positivity
        calc (C₁₀ * 2 ^ 10 * (65536 * ((M : ℝ) + 1))) / (ε / 4)
            = (Real.sqrt ((C₁₀ * 2 ^ 10 * (65536 * ((M : ℝ) + 1))) / (ε / 4))) ^ 2 :=
              (Real.sq_sqrt hnonneg).symm
          _ < (1 + 2 * R) ^ 2 :=
              pow_lt_pow_left₀ hR_gt_sqrt (Real.sqrt_nonneg _) (by norm_num)
      rw [div_lt_iff₀ (by positivity)] at hsq_gt
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have hM_le : C₁₀ * 2 ^ 10 * (65536 * (M : ℝ)) ≤
          C₁₀ * 2 ^ 10 * (65536 * ((M : ℝ) + 1)) := by
        have h1 : (65536 : ℝ) * (M : ℝ) ≤ 65536 * ((M : ℝ) + 1) := by linarith only []
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith only [hsq_gt, hM_le]
    have hdiv := (div_le_div_iff_of_pos_right hvolR_pos).mpr hlow
    rw [mul_div_assoc, hvol_RmL] at hdiv
    have hsplit : ((X.countInBall R : ℝ) +
          (1 - α L) * ((1 / 2) / α 1) * volume.real (Metric.ball (0 : E4) (2 * R + 1)) +
          ((C₁₀ * 2 ^ 10 / (1 + 2 * R) ^ 2) * (65536 * (M : ℝ))) *
            volume.real (Metric.ball (0 : E4) (R - L))) /
        volume.real (Metric.ball (0 : E4) R) =
        (X.countInBall R : ℝ) / volume.real (Metric.ball (0 : E4) R) +
        (1 - α L) * ((1 / 2) / α 1) *
          (volume.real (Metric.ball (0 : E4) (2 * R + 1)) / volume.real (Metric.ball (0 : E4) R)) +
        ((C₁₀ * 2 ^ 10 / (1 + 2 * R) ^ 2) * (65536 * (M : ℝ))) *
          (volume.real (Metric.ball (0 : E4) (R - L)) / volume.real (Metric.ball (0 : E4) R)) := by
      ring
    rw [hsplit] at hdiv
    have hann_term : (1 - α L) * ((1 / 2) / α 1) *
        (volume.real (Metric.ball (0 : E4) (2 * R + 1)) / volume.real (Metric.ball (0 : E4) R)) <
        ε / 4 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hvol_2R1 (by positivity)) hann_err
    have htail_term : ((C₁₀ * 2 ^ 10 / (1 + 2 * R) ^ 2) * (65536 * (M : ℝ))) *
        (volume.real (Metric.ball (0 : E4) (R - L)) / volume.real (Metric.ball (0 : E4) R)) <
        ε / 4 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hRmL_le1) htail_lt
    linarith only [hdiv, hann_term, htail_term, hpow4_low, h15_LR, hLR_nonneg, hε]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hlow_ratio], by linarith only [hup_ratio]⟩

/-! ## Telescoping smooth partition of unity on `SchwartzMap E4 ℂ` -/

private noncomputable def mulRealCutoff (χ : E4 → ℝ) (hcd : ContDiff ℝ (⊤ : ℕ∞) χ)
    (ψ : SchwartzMap E4 ℂ) (hcs : HasCompactSupport (ψ : E4 → ℂ)) : SchwartzMap E4 ℂ :=
  have hcs' : HasCompactSupport (fun ξ : E4 => (χ ξ : ℂ) * ψ ξ) := hcs.mul_left
  hcs'.toSchwartzMap ((Complex.ofRealCLM.contDiff.comp hcd).mul (ψ.smooth (⊤ : ℕ∞)))

private def teleSum : List (E4 → ℝ) → (E4 → ℝ) → E4 → ℝ
  | [], _ => fun _ => 0
  | b :: bs, w => fun ξ => w ξ * b ξ + teleSum bs (fun ζ => w ζ * (1 - b ζ)) ξ

private lemma teleSum_contDiff (l : List (E4 → ℝ))
    (hl : ∀ b ∈ l, ContDiff ℝ (⊤ : ℕ∞) b)
    {w : E4 → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    ContDiff ℝ (⊤ : ℕ∞) (teleSum l w) := by
  induction l generalizing w with
  | nil =>
    exact contDiff_const
  | cons b bs ih =>
    have hb : ContDiff ℝ (⊤ : ℕ∞) b := hl b (by simp)
    have hbs : ∀ b' ∈ bs, ContDiff ℝ (⊤ : ℕ∞) b' :=
      fun b' hb' => hl b' (by simp [hb'])
    exact (hw.mul hb).add (ih hbs (hw.mul (contDiff_const.sub hb)))

private lemma teleSum_zero_of_zero (l : List (E4 → ℝ)) {w : E4 → ℝ} {ξ : E4}
    (hw : w ξ = 0) : teleSum l w ξ = 0 := by
  induction l generalizing w with
  | nil => rfl
  | cons b bs ih =>
    change w ξ * b ξ + teleSum bs (fun ζ => w ζ * (1 - b ζ)) ξ = 0
    rw [hw, zero_mul, zero_add]
    exact ih (by simp [hw])

private lemma teleSum_eq_self (l : List (E4 → ℝ)) (w : E4 → ℝ) {ξ : E4}
    (h : ∃ b ∈ l, b ξ = 1) : teleSum l w ξ = w ξ := by
  induction l generalizing w with
  | nil =>
    rcases h with ⟨_, hb, _⟩
    cases hb
  | cons b bs ih =>
    change w ξ * b ξ + teleSum bs (fun ζ => w ζ * (1 - b ζ)) ξ = w ξ
    by_cases hb1 : b ξ = 1
    · rw [hb1, mul_one, teleSum_zero_of_zero bs (by simp [hb1]), add_zero]
    · rcases h with ⟨b', hb'_mem, hb'1⟩
      rcases List.mem_cons.mp hb'_mem with rfl | hb'_bs
      · exact absurd hb'1 hb1
      · rw [ih (fun ζ => w ζ * (1 - b ζ)) ⟨b', hb'_bs, hb'1⟩]
        ring

private lemma schwartz_vanish_of_locally_vanish
    (ψ : SchwartzMap E4 ℂ) (hcs : HasCompactSupport (ψ : E4 → ℂ))
    (P : SchwartzMap E4 ℂ → Prop)
    (hP0 : P 0)
    (hPadd : ∀ φ₁ φ₂ : SchwartzMap E4 ℂ, P φ₁ → P φ₂ → P (φ₁ + φ₂))
    (hloc : ∀ ξ ∈ tsupport (ψ : E4 → ℂ), ∃ U : Set E4, IsOpen U ∧ ξ ∈ U ∧
      ∀ (χ : E4 → ℝ) (hcd : ContDiff ℝ (⊤ : ℕ∞) χ),
        tsupport χ ⊆ U → P (mulRealCutoff χ hcd ψ hcs)) :
    P ψ := by
  classical
  let K : Set E4 := tsupport (ψ : E4 → ℂ)
  have hK_compact : IsCompact K := hcs
  have hex_ball : ∀ x : K, ∃ r : ℝ, 0 < r ∧
      ∀ (χ : E4 → ℝ) (hcd : ContDiff ℝ (⊤ : ℕ∞) χ),
        tsupport χ ⊆ Metric.closedBall x.1 (2 * r) → P (mulRealCutoff χ hcd ψ hcs) := by
    intro x
    obtain ⟨U, hU_open, hxU, hUP⟩ := hloc x.1 x.2
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hU_open x.1 hxU
    refine ⟨ε / 4, by positivity, fun χ hcd hsupp => hUP χ hcd (hsupp.trans ?_)⟩
    exact (Metric.closedBall_subset_ball (by linarith)).trans hε_sub
  choose r hr_pos hr_P using hex_ball
  let bumpOf (x : K) : ContDiffBump x.1 := ⟨r x, 2 * r x, hr_pos x, by linarith [hr_pos x]⟩
  have hcover : K ⊆ ⋃ x : K, Metric.ball x.1 (r x) := by
    intro ξ hξ
    exact Set.mem_iUnion.mpr ⟨⟨ξ, hξ⟩, Metric.mem_ball_self (hr_pos ⟨ξ, hξ⟩)⟩
  obtain ⟨F, hF_cover⟩ := hK_compact.elim_finite_subcover
    (fun x : K => Metric.ball x.1 (r x)) (fun _ => Metric.isOpen_ball) hcover
  let L : List K := F.toList
  let bs : List (E4 → ℝ) := L.map (fun x : K => (bumpOf x : E4 → ℝ))
  have hbs_cd : ∀ b ∈ bs, ContDiff ℝ (⊤ : ℕ∞) b := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨x, _, rfl⟩
    exact (bumpOf x).contDiff
  have htele_P : ∀ (l : List K) (w : E4 → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w),
      P (mulRealCutoff (teleSum (l.map fun x : K => (bumpOf x : E4 → ℝ)) w)
        (teleSum_contDiff _ (fun b hb => by
          rcases List.mem_map.mp hb with ⟨x, _, rfl⟩
          exact (bumpOf x).contDiff) hw) ψ hcs) := by
    intro l
    induction l with
    | nil =>
      intro w hw
      have hzero : mulRealCutoff (teleSum (List.map (fun x : K => (bumpOf x : E4 → ℝ)) []) w)
          (teleSum_contDiff _ (fun b hb => by
            rcases List.mem_map.mp hb with ⟨x, _, rfl⟩
            exact (bumpOf x).contDiff) hw) ψ hcs = 0 := by
        ext ξ
        simp [mulRealCutoff, teleSum]
      rw [hzero]
      exact hP0
    | cons x xs ih =>
      intro w hw
      have hcd_b : ContDiff ℝ (⊤ : ℕ∞) (bumpOf x : E4 → ℝ) := (bumpOf x).contDiff
      have hcd_first : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E4 => w ξ * bumpOf x ξ) := hw.mul hcd_b
      have hcd_w' : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E4 => w ξ * (1 - bumpOf x ξ)) :=
        hw.mul (contDiff_const.sub hcd_b)
      have hP1 : P (mulRealCutoff (fun ξ : E4 => w ξ * bumpOf x ξ) hcd_first ψ hcs) := by
        refine hr_P x _ hcd_first ?_
        have hsub : tsupport (fun ξ : E4 => w ξ * bumpOf x ξ) ⊆ tsupport (bumpOf x : E4 → ℝ) :=
          tsupport_mul_subset_right (f := w) (g := (bumpOf x : E4 → ℝ))
        exact hsub.trans (by rw [(bumpOf x).tsupport_eq])
      have hP2 := ih (fun ξ : E4 => w ξ * (1 - bumpOf x ξ)) hcd_w'
      have hsum_eq :
          mulRealCutoff (teleSum ((x :: xs).map fun y : K => (bumpOf y : E4 → ℝ)) w)
            (teleSum_contDiff _ (fun b hb => by
              rcases List.mem_map.mp hb with ⟨y, _, rfl⟩
              exact (bumpOf y).contDiff) hw) ψ hcs =
          mulRealCutoff (fun ξ : E4 => w ξ * bumpOf x ξ) hcd_first ψ hcs +
          mulRealCutoff (teleSum (xs.map fun y : K => (bumpOf y : E4 → ℝ))
            (fun ξ : E4 => w ξ * (1 - bumpOf x ξ)))
            (teleSum_contDiff _ (fun b hb => by
              rcases List.mem_map.mp hb with ⟨y, _, rfl⟩
              exact (bumpOf y).contDiff) hcd_w') ψ hcs := by
        ext ξ
        change ((w ξ * bumpOf x ξ + teleSum (xs.map fun y : K => (bumpOf y : E4 → ℝ))
          (fun ζ : E4 => w ζ * (1 - bumpOf x ζ)) ξ : ℝ) : ℂ) * ψ ξ =
          ((w ξ * bumpOf x ξ : ℝ) : ℂ) * ψ ξ +
          ((teleSum (xs.map fun y : K => (bumpOf y : E4 → ℝ))
            (fun ζ : E4 => w ζ * (1 - bumpOf x ζ)) ξ : ℝ) : ℂ) * ψ ξ
        push_cast
        ring
      rw [hsum_eq]
      exact hPadd _ _ hP1 hP2
  have hmain := htele_P L (fun _ => 1) contDiff_const
  have heq_ψ : mulRealCutoff (teleSum bs (fun _ => 1))
      (teleSum_contDiff bs hbs_cd contDiff_const) ψ hcs = ψ := by
    ext ξ
    change ((teleSum bs (fun _ => 1) ξ : ℝ) : ℂ) * ψ ξ = ψ ξ
    by_cases hψ0 : ψ ξ = 0
    · rw [hψ0, mul_zero]
    · have hξK : ξ ∈ K := subset_tsupport _ (Function.mem_support.mpr hψ0)
      have hξU := hF_cover hξK
      rw [Set.mem_iUnion₂] at hξU
      rcases hξU with ⟨x, hxF, hx_ball⟩
      have h1 : teleSum bs (fun _ => 1) ξ = 1 := by
        refine teleSum_eq_self bs (fun _ => 1) ⟨(bumpOf x : E4 → ℝ), ?_, ?_⟩
        · exact List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hxF, rfl⟩
        · exact (bumpOf x).one_of_mem_closedBall (Metric.ball_subset_closedBall hx_ball)
      rw [h1, Complex.ofReal_one, one_mul]
  rwa [heq_ψ] at hmain

/-! ## Constancy of bounded continuous functions with Fourier support `{0}` & `D4`-periodicity -/

private lemma bounded_const_of_fourier_supp_zero
    (h : E4 → ℂ) (hh_cont : Continuous h)
    (hh_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E4, ‖h x‖ ≤ B)
    (hh_vanish : ∀ (ψ : SchwartzMap E4 ℂ) (δ : ℝ), 0 < δ →
      (∀ ξ ∈ Metric.ball (0 : E4) δ, (𝓕 ψ : SchwartzMap E4 ℂ) ξ = 0) →
        ∫ x : E4, h x * ψ x = 0) :
    ∀ a b : E4, h a = h b := by
  obtain ⟨B, hB0, hB⟩ := hh_bdd
  have hint_mul : ∀ f : SchwartzMap E4 ℂ, Integrable (fun x : E4 => h x * f x) volume := by
    intro f
    refine (f.integrable.norm.const_mul B).mono'
      (hh_cont.mul f.continuous).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  let χ_b : ContDiffBump (0 : E4) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let χS : SchwartzMap E4 ℂ :=
    (χ_b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (χ_b.contDiff (n := (⊤ : ℕ∞))))
  let Φ : SchwartzMap E4 ℂ := 𝓕⁻ χS
  have h𝓕_Φ : 𝓕 Φ = χS := FourierTransform.fourier_fourierInv_eq χS
  obtain ⟨C₈, hC₈_pos, hC₈⟩ := schwartz_decay_pow Φ 8
  have hconv_eq : ∀ (a b : E4) (ρ : SchwartzMap E4 ℂ),
      ∫ x : E4, h x * ρ (x - a) = ∫ x : E4, h x * ρ (x - b) := by
    intro a b ρ
    let ρ_a : SchwartzMap E4 ℂ := ρ.compSubConstCLM ℂ a
    let ρ_b : SchwartzMap E4 ℂ := ρ.compSubConstCLM ℂ b
    let ψ : SchwartzMap E4 ℂ := ρ_a - ρ_b
    let ε : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 1)
    let I_seq : ℕ → ℝ := fun n => ∫ w : E4, ‖Φ (w + ε n • (b - a)) - Φ w‖
    have hconst_bound : ∀ n : ℕ,
        ‖∫ x : E4, h x * ψ x‖ ≤ (B * ∫ u : E4, ‖ρ u‖) * I_seq n := by
      intro n
      have hε_pos : 0 < ε n := by dsimp [ε]; positivity
      have hε_le_one : ε n ≤ 1 := by
        dsimp [ε]
        rw [div_le_one (by positivity)]
        linarith
      let χn_fun : E4 → ℂ := fun ξ => χS ((ε n)⁻¹ • ξ)
      have hχn_supp : Function.support χn_fun ⊆ Metric.closedBall (0 : E4) 1 := by
        intro ξ hξ
        have h1 : (ε n)⁻¹ • ξ ∈ Function.support (χ_b : E4 → ℝ) := by
          refine Function.mem_support.mpr fun h0 => hξ ?_
          change (χ_b ((ε n)⁻¹ • ξ) : ℂ) = 0
          simp [h0]
        rw [χ_b.support_eq, Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le), inv_mul_lt_iff₀ hε_pos, mul_one] at h1
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith
      have hcs_n : HasCompactSupport χn_fun :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) 1) hχn_supp
      have hcd_n : ContDiff ℝ (⊤ : ℕ∞) χn_fun :=
        (χS.smooth (⊤ : ℕ∞)).comp (contDiff_id.const_smul (ε n)⁻¹)
      let χ_n : SchwartzMap E4 ℂ := hcs_n.toSchwartzMap hcd_n
      let Φ_n : SchwartzMap E4 ℂ := 𝓕⁻ χ_n
      have h𝓕_Φn : 𝓕 Φ_n = χ_n := FourierTransform.fourier_fourierInv_eq χ_n
      have hΦn_eval : ∀ z : E4, Φ_n z = (((ε n) ^ 4 : ℝ) : ℂ) * Φ (ε n • z) := by
        intro z
        dsimp only [Φ_n]
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
        have h1 : ∀ ξ : E4, 𝐞 ⟪ξ, z⟫ • (χ_n : E4 → ℂ) ξ =
            (fun u : E4 => 𝐞 ⟪u, ε n • z⟫ • χS u) ((ε n)⁻¹ • ξ) := by
          intro ξ
          simp only [χ_n, HasCompactSupport.toSchwartzMap_toFun, χn_fun]
          have hinner : ⟪(ε n)⁻¹ • ξ, ε n • z⟫ = ⟪ξ, z⟫ := by
            rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
              inv_mul_cancel₀ hε_pos.ne', one_mul]
          rw [hinner]
        simp_rw [h1]
        have hcomp := Measure.integral_comp_inv_smul_of_nonneg volume
          (fun u : E4 => 𝐞 ⟪u, ε n • z⟫ • χS u) hε_pos.le
        rw [finrank_euclideanSpace_fin] at hcomp
        change ∫ ξ : E4, (fun u : E4 => 𝐞 ⟪u, ε n • z⟫ • χS u) ((ε n)⁻¹ • ξ) = _
        rw [hcomp]
        have hfi : (∫ x : E4, 𝐞 ⟪x, ε n • z⟫ • χS x) = Φ (ε n • z) := by
          dsimp only [Φ]
          rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
        rw [hfi, Complex.real_smul]
      let conv_n : SchwartzMap E4 ℂ :=
        SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) ψ Φ_n
      have hvan_diff : ∫ x : E4, h x * (ψ - conv_n) x = 0 := by
        refine hh_vanish (ψ - conv_n) (ε n / 2) (half_pos hε_pos) fun ξ hξ => ?_
        rw [Metric.mem_ball, dist_zero_right] at hξ
        have hfc : 𝓕 (ψ - conv_n) = 𝓕 ψ - 𝓕 conv_n := by
          rw [sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg,
            ← sub_eq_add_neg]
        rw [hfc, sub_apply, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
          h𝓕_Φn]
        change (𝓕 ψ : SchwartzMap E4 ℂ) ξ -
          (𝓕 ψ : SchwartzMap E4 ℂ) ξ * χ_n ξ = 0
        have hχ1 : χ_n ξ = 1 := by
          change (χ_b ((ε n)⁻¹ • ξ) : ℂ) = 1
          rw [χ_b.one_of_mem_closedBall, Complex.ofReal_one]
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le), inv_mul_le_iff₀ hε_pos]
          change ‖ξ‖ ≤ ε n * (1 / 2)
          linarith
        rw [hχ1, mul_one, sub_self]
      have hint_eq : ∫ x : E4, h x * ψ x = ∫ x : E4, h x * conv_n x := by
        have hsub : (fun x : E4 => h x * (ψ - conv_n) x) =
            fun x : E4 => h x * ψ x - h x * conv_n x := by
          ext x
          simp [mul_sub]
        rw [hsub, integral_sub (hint_mul ψ) (hint_mul conv_n), sub_eq_zero] at hvan_diff
        exact hvan_diff
      let Δ_n : SchwartzMap E4 ℂ := Φ_n.compSubConstCLM ℂ a - Φ_n.compSubConstCLM ℂ b
      have hconv_pt : ∀ x : E4, conv_n x = ∫ u : E4, ρ u * Δ_n (x - u) := by
        intro x
        rw [SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) ψ Φ_n x]
        change ∫ y : E4, (ρ (y - a) - ρ (y - b)) * Φ_n (x - y) = _
        obtain ⟨CΦn, _, hCΦn⟩ := schwartz_decay_pow Φ_n 0
        have hint_shift : ∀ c : E4, Integrable (fun y : E4 => ρ (y - c) * Φ_n (x - y)) volume := by
          intro c
          refine (((ρ.compSubConstCLM ℂ c).integrable.norm).mul_const CΦn).mono'
            (((ρ.compSubConstCLM ℂ c).continuous).mul
              (Φ_n.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
            (Eventually.of_forall fun y => ?_)
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hb0 := hCΦn (x - y)
          simpa using hb0
        have hsplit : (fun y : E4 => (ρ (y - a) - ρ (y - b)) * Φ_n (x - y)) =
            fun y : E4 => ρ (y - a) * Φ_n (x - y) - ρ (y - b) * Φ_n (x - y) := by
          ext y; ring
        rw [hsplit, integral_sub (hint_shift a) (hint_shift b)]
        have hshift_a : (∫ y : E4, ρ (y - a) * Φ_n (x - y)) =
            ∫ u : E4, ρ u * Φ_n ((x - u) - a) := by
          rw [← integral_add_right_eq_self (fun y : E4 => ρ (y - a) * Φ_n (x - y)) a]
          congr 1; ext u
          rw [add_sub_cancel_right]
          have hsub : x - (u + a) = (x - u) - a := by abel
          rw [hsub]
        have hshift_b : (∫ y : E4, ρ (y - b) * Φ_n (x - y)) =
            ∫ u : E4, ρ u * Φ_n ((x - u) - b) := by
          rw [← integral_add_right_eq_self (fun y : E4 => ρ (y - b) * Φ_n (x - y)) b]
          congr 1; ext u
          rw [add_sub_cancel_right]
          have hsub : x - (u + b) = (x - u) - b := by abel
          rw [hsub]
        rw [hshift_a, hshift_b]
        have hint_u : ∀ c : E4, Integrable (fun u : E4 => ρ u * Φ_n ((x - u) - c)) volume := by
          intro c
          have h := (hint_shift c).comp_add_right c
          refine h.congr (Eventually.of_forall fun u => ?_)
          dsimp
          rw [add_sub_cancel_right]
          have hsub : x - (u + c) = (x - u) - c := by abel
          rw [hsub]
        rw [← integral_sub (hint_u a) (hint_u b)]
        congr 1; ext u
        simp [Δ_n, mul_sub]
      have hp_int : Integrable (fun p : E4 × E4 => ‖ρ p.2‖ * ‖Δ_n (p.1 - p.2)‖)
          (volume.prod volume) :=
        ρ.integrable.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) Δ_n.integrable.norm
      have hΔ_int_eq : ∀ u : E4, ∫ x : E4, ‖Δ_n (x - u)‖ = I_seq n := by
        intro u
        calc (∫ x : E4, ‖Δ_n (x - u)‖)
            = ∫ z : E4, ‖Φ_n (z + (b - a)) - Φ_n z‖ := by
              rw [← integral_add_right_eq_self (fun x : E4 => ‖Δ_n (x - u)‖) (u + b)]
              congr 1; ext z
              simp only [Δ_n, sub_apply, SchwartzMap.compSubConstCLM_apply]
              have h1 : (z + (u + b)) - u - a = z + (b - a) := by abel
              have h2 : (z + (u + b)) - u - b = z := by abel
              rw [h1, h2]
          _ = ∫ z : E4, (ε n) ^ 4 * ‖Φ (ε n • z + ε n • (b - a)) - Φ (ε n • z)‖ := by
              congr 1; ext z
              rw [hΦn_eval (z + (b - a)), hΦn_eval z, smul_add, ← mul_sub, norm_mul,
                Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          _ = (ε n) ^ 4 * ∫ z : E4, ‖Φ (ε n • z + ε n • (b - a)) - Φ (ε n • z)‖ :=
              integral_const_mul _ _
          _ = I_seq n := by
              have hcomp := Measure.integral_comp_smul_of_nonneg volume
                (fun w : E4 => ‖Φ (w + ε n • (b - a)) - Φ w‖) (ε n) (hR := hε_pos.le)
              rw [finrank_euclideanSpace_fin, smul_eq_mul] at hcomp
              dsimp [I_seq]
              rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 hε_pos.ne'), one_mul]
      calc ‖∫ x : E4, h x * ψ x‖
          = ‖∫ x : E4, h x * conv_n x‖ := by rw [hint_eq]
        _ ≤ ∫ x : E4, ‖h x * conv_n x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x : E4, B * ‖conv_n x‖ := by
            refine integral_mono (hint_mul conv_n).norm (conv_n.integrable.norm.const_mul B)
              fun x => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
        _ = B * ∫ x : E4, ‖conv_n x‖ := integral_const_mul B _
        _ ≤ B * ∫ x : E4, ∫ u : E4, ‖ρ u‖ * ‖Δ_n (x - u)‖ := by
            refine mul_le_mul_of_nonneg_left ?_ hB0
            refine integral_mono conv_n.integrable.norm hp_int.integral_prod_left fun x => ?_
            rw [hconv_pt x]
            refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
            congr 1; ext u
            exact norm_mul _ _
        _ = B * ∫ u : E4, ∫ x : E4, ‖ρ u‖ * ‖Δ_n (x - u)‖ := by
            rw [integral_integral_swap hp_int]
        _ = (B * ∫ u : E4, ‖ρ u‖) * I_seq n := by
            have hinner_eq : (fun u : E4 => ∫ x : E4, ‖ρ u‖ * ‖Δ_n (x - u)‖) =
                fun u : E4 => ‖ρ u‖ * I_seq n := by
              ext u
              rw [integral_const_mul, hΔ_int_eq u]
            rw [hinner_eq, integral_mul_const, mul_assoc]
    have hI_tendsto : Tendsto I_seq atTop (𝓝 0) := by
      let dom : E4 → ℝ := fun w => C₈ * ((1 + ‖b - a‖) ^ 8 + 1) * (1 + ‖w‖) ^ (-8 : ℝ)
      have hdom_int : Integrable dom volume := by
        refine (integrable_one_add_norm (μ := volume) ?_).const_mul _
        rw [finrank_euclideanSpace_fin]
        norm_num
      have h0 : (0 : ℝ) = ∫ _w : E4, (0 : ℝ) := (integral_zero E4 ℝ).symm
      rw [h0]
      refine tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
      · intro n
        exact ((Φ.continuous.comp (continuous_id.add continuous_const)).sub
          Φ.continuous).norm.aestronglyMeasurable
      · intro n
        refine Eventually.of_forall fun w => ?_
        have hε_pos : 0 < ε n := by dsimp [ε]; positivity
        have hε_le_one : ε n ≤ 1 := by
          dsimp [ε]; rw [div_le_one (by positivity)]; linarith
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have htri1 : ‖Φ (w + ε n • (b - a)) - Φ w‖ ≤
            ‖Φ (w + ε n • (b - a))‖ + ‖Φ w‖ := norm_sub_le _ _
        have hrel : 1 + ‖w‖ ≤ (1 + ‖b - a‖) * (1 + ‖w + ε n • (b - a)‖) := by
          have hw_le : ‖w‖ ≤ ‖w + ε n • (b - a)‖ + ‖b - a‖ := by
            calc ‖w‖ = ‖(w + ε n • (b - a)) - ε n • (b - a)‖ := by congr 1; abel
              _ ≤ ‖w + ε n • (b - a)‖ + ‖ε n • (b - a)‖ := norm_sub_le _ _
              _ = ‖w + ε n • (b - a)‖ + ε n * ‖b - a‖ := by
                  rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
              _ ≤ ‖w + ε n • (b - a)‖ + 1 * ‖b - a‖ := by
                  linarith [mul_le_mul_of_nonneg_right hε_le_one (norm_nonneg (b - a))]
              _ = ‖w + ε n • (b - a)‖ + ‖b - a‖ := by ring
          nlinarith [norm_nonneg (b - a), norm_nonneg (w + ε n • (b - a))]
        have hpow8 : (1 + ‖w‖) ^ 8 ≤ (1 + ‖b - a‖) ^ 8 * (1 + ‖w + ε n • (b - a)‖) ^ 8 := by
          calc (1 + ‖w‖) ^ 8 ≤ ((1 + ‖b - a‖) * (1 + ‖w + ε n • (b - a)‖)) ^ 8 :=
                pow_le_pow_left₀ (by positivity) hrel 8
            _ = (1 + ‖b - a‖) ^ 8 * (1 + ‖w + ε n • (b - a)‖) ^ 8 := mul_pow _ _ 8
        have hrpow_eq : (1 + ‖w‖) ^ (-8 : ℝ) = 1 / (1 + ‖w‖) ^ 8 := by
          rw [Real.rpow_neg (by positivity), ← one_div,
            show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hΦ1 : ‖Φ (w + ε n • (b - a))‖ ≤
            C₈ * (1 + ‖b - a‖) ^ 8 * (1 / (1 + ‖w‖) ^ 8) := by
          rw [mul_one_div, le_div_iff₀' (by positivity)]
          calc (1 + ‖w‖) ^ 8 * ‖Φ (w + ε n • (b - a))‖
              ≤ ((1 + ‖b - a‖) ^ 8 * (1 + ‖w + ε n • (b - a)‖) ^ 8) *
                  ‖Φ (w + ε n • (b - a))‖ :=
                mul_le_mul_of_nonneg_right hpow8 (norm_nonneg _)
            _ = (1 + ‖b - a‖) ^ 8 *
                  ((1 + ‖w + ε n • (b - a)‖) ^ 8 * ‖Φ (w + ε n • (b - a))‖) := by ring
            _ ≤ (1 + ‖b - a‖) ^ 8 * C₈ :=
                mul_le_mul_of_nonneg_left (hC₈ _) (by positivity)
            _ = C₈ * (1 + ‖b - a‖) ^ 8 := by ring
        have hΦ2 : ‖Φ w‖ ≤ C₈ * (1 / (1 + ‖w‖) ^ 8) := by
          rw [mul_one_div, le_div_iff₀' (by positivity)]
          exact hC₈ w
        dsimp [dom]
        rw [hrpow_eq]
        linarith
      · refine Eventually.of_forall fun w => ?_
        have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have harg : Tendsto (fun n : ℕ => w + ε n • (b - a)) atTop (𝓝 w) := by
          simpa using tendsto_const_nhds.add (hε0.smul_const (b - a))
        have hΦ_lim : Tendsto (fun n : ℕ => Φ (w + ε n • (b - a)) - Φ w) atTop (𝓝 0) := by
          have h1 := (Φ.continuous.continuousAt.tendsto.comp harg).sub
            (tendsto_const_nhds (x := Φ w))
          simpa using h1
        simpa using hΦ_lim.norm
    have hrhs_tendsto : Tendsto (fun n : ℕ => (B * ∫ u : E4, ‖ρ u‖) * I_seq n) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hI_tendsto
    have hnorm_le_zero : ‖∫ x : E4, h x * ψ x‖ ≤ 0 :=
      ge_of_tendsto' hrhs_tendsto hconst_bound
    have hint_zero : ∫ x : E4, h x * ψ x = 0 := norm_le_zero_iff.mp hnorm_le_zero
    have hsub_eq : (fun x : E4 => h x * ψ x) =
        fun x : E4 => h x * ρ_a x - h x * ρ_b x := by
      ext x
      simp [ψ, mul_sub]
    rw [hsub_eq, integral_sub (hint_mul ρ_a) (hint_mul ρ_b), sub_eq_zero] at hint_zero
    exact hint_zero
  intro a b
  by_contra hab_ne
  have hpos_dist : 0 < ‖h a - h b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab_ne)
  let ε' : ℝ := ‖h a - h b‖ / 3
  have hε'_pos : 0 < ε' := by dsimp [ε']; positivity
  obtain ⟨δ_a, hδ_a_pos, hδ_a⟩ := Metric.continuousAt_iff.mp hh_cont.continuousAt ε' hε'_pos
  obtain ⟨δ_b, hδ_b_pos, hδ_b⟩ := Metric.continuousAt_iff.mp hh_cont.continuousAt ε' hε'_pos
  let r : ℝ := min δ_a δ_b
  have hr_pos : 0 < r := lt_min hδ_a_pos hδ_b_pos
  let b_r : ContDiffBump (0 : E4) := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  let Zr : ℝ := ∫ u : E4, b_r u
  have hZr_pos : 0 < Zr := b_r.integral_pos
  let ρ_fun : E4 → ℂ := fun u => ((Zr⁻¹ : ℝ) : ℂ) * (b_r u : ℂ)
  have hcs_ρ : HasCompactSupport ρ_fun :=
    (b_r.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left
  have hcd_ρ : ContDiff ℝ (⊤ : ℕ∞) ρ_fun :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (b_r.contDiff (n := (⊤ : ℕ∞))))
  let ρ : SchwartzMap E4 ℂ := hcs_ρ.toSchwartzMap hcd_ρ
  have hρ_int_one : ∫ u : E4, (ρ : E4 → ℂ) u = 1 := by
    change ∫ u : E4, ((Zr⁻¹ : ℝ) : ℂ) * (b_r u : ℂ) = 1
    have hI : (∫ u : E4, (b_r u : ℂ)) = ((∫ u : E4, b_r u : ℝ) : ℂ) := integral_ofReal
    rw [integral_const_mul, hI, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hZr_pos.ne', Complex.ofReal_one]
  have hρ_norm_int : ∫ u : E4, ‖(ρ : E4 → ℂ) u‖ = 1 := by
    have hnorm_eq : ∀ u : E4, ‖(ρ : E4 → ℂ) u‖ = Zr⁻¹ * b_r u := by
      intro u
      change ‖((Zr⁻¹ : ℝ) : ℂ) * (b_r u : ℂ)‖ = _
      rw [norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hZr_pos.le), Real.norm_of_nonneg b_r.nonneg]
    simp_rw [hnorm_eq]
    rw [integral_const_mul, inv_mul_cancel₀ hZr_pos.ne']
  have happrox : ∀ c : E4, (∀ y : E4, dist y c < r → dist (h y) (h c) < ε') →
      ‖(∫ x : E4, h x * ρ (x - c)) - h c‖ ≤ ε' := by
    intro c hc
    have hshift : (∫ x : E4, h x * ρ (x - c)) = ∫ u : E4, h (u + c) * ρ u := by
      rw [← integral_add_right_eq_self (fun x : E4 => h x * ρ (x - c)) c]
      congr 1; ext u
      rw [add_sub_cancel_right]
    have hc_const : h c = ∫ u : E4, h c * ρ u := by
      rw [integral_const_mul, hρ_int_one, mul_one]
    have hint_uc : Integrable (fun u : E4 => h (u + c) * ρ u) volume :=
      (hint_mul (ρ.compSubConstCLM ℂ c)).comp_add_right c |>.congr (Eventually.of_forall fun u => by
        dsimp; rw [add_sub_cancel_right])
    have hint_cc : Integrable (fun u : E4 => h c * ρ u) volume :=
      ρ.integrable.const_mul (h c)
    rw [hshift]
    have hdiff : (∫ u : E4, h (u + c) * ρ u) - h c = ∫ u : E4, (h (u + c) * ρ u - h c * ρ u) := by
      rw [integral_sub hint_uc hint_cc, ← hc_const]
    rw [hdiff]
    calc ‖∫ u : E4, (h (u + c) * ρ u - h c * ρ u)‖
        ≤ ∫ u : E4, ‖h (u + c) * ρ u - h c * ρ u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : E4, ε' * ‖(ρ : E4 → ℂ) u‖ := by
          refine integral_mono (hint_uc.sub hint_cc).norm (ρ.integrable.norm.const_mul ε')
            fun u => ?_
          rw [← sub_mul, norm_mul]
          by_cases hu : b_r u = 0
          · simp [ρ, ρ_fun, hu]
          · have hu_ball : u ∈ Metric.ball (0 : E4) r := by
              rw [← b_r.support_eq]
              exact Function.mem_support.mpr hu
            rw [Metric.mem_ball, dist_zero_right] at hu_ball
            have hdist_uc : dist (u + c) c < r := by
              rw [dist_eq_norm, add_sub_cancel_right]
              exact hu_ball
            have hclose : ‖h (u + c) - h c‖ ≤ ε' := by
              rw [← dist_eq_norm]
              exact (hc (u + c) hdist_uc).le
            exact mul_le_mul_of_nonneg_right hclose (norm_nonneg _)
      _ = ε' * ∫ u : E4, ‖(ρ : E4 → ℂ) u‖ := integral_const_mul ε' _
      _ = ε' := by rw [hρ_norm_int, mul_one]
  have ha_le : ‖(∫ x : E4, h x * ρ (x - a)) - h a‖ ≤ ε' :=
    happrox a (fun y hy => hδ_a (lt_of_lt_of_le hy (min_le_left _ _)))
  have hb_le : ‖(∫ x : E4, h x * ρ (x - b)) - h b‖ ≤ ε' :=
    happrox b (fun y hy => hδ_b (lt_of_lt_of_le hy (min_le_right _ _)))
  have heq_ab := hconv_eq a b ρ
  have hdiff_le : ‖h a - h b‖ ≤ 2 * ε' := by
    calc ‖h a - h b‖
        = ‖((∫ x : E4, h x * ρ (x - b)) - h b) - ((∫ x : E4, h x * ρ (x - a)) - h a)‖ := by
          rw [heq_ab]
          congr 1; abel
      _ ≤ ‖(∫ x : E4, h x * ρ (x - b)) - h b‖ + ‖(∫ x : E4, h x * ρ (x - a)) - h a‖ :=
          norm_sub_le _ _
      _ ≤ ε' + ε' := add_le_add hb_le ha_le
      _ = 2 * ε' := by ring
  dsimp [ε'] at hdiff_le
  linarith

private lemma shifted_gap_on_D4_ball
    (X' : CountingConfig) (hgap' : X'.HasUnitFourierGap) (hsuppP4 : X'.support ⊆ P4)
    {d : E4} (hd : d ∈ D4) (ψ : SchwartzMap E4 ℂ)
    (hψ_supp : tsupport (ψ : E4 → ℂ) ⊆ Metric.ball d 1) :
    (∑' p : E4, (X'.mult p : ℂ) * 𝓕 (ψ : E4 → ℂ) p) = ((1 / 2 : ℝ) : ℂ) * ψ d := by
  let ψ_d : SchwartzMap E4 ℂ := ψ.compSubConstCLM ℂ (-d)
  have hcs_ψ : HasCompactSupport (ψ : E4 → ℂ) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall d 1) (isClosed_tsupport _)
      (hψ_supp.trans Metric.ball_subset_closedBall)
  have hsupp_d : tsupport (ψ_d : E4 → ℂ) ⊆ Metric.ball (0 : E4) 1 := by
    let C : Set E4 := (fun ζ : E4 => ζ - d) '' tsupport (ψ : E4 → ℂ)
    have hC_closed : IsClosed C :=
      (hcs_ψ.image (continuous_id.sub continuous_const)).isClosed
    have hsubC : Function.support (ψ_d : E4 → ℂ) ⊆ C := by
      intro ξ hξ
      have h1 : ξ + d ∈ tsupport (ψ : E4 → ℂ) := by
        refine subset_tsupport _ (Function.mem_support.mpr ?_)
        simpa [ψ_d] using hξ
      exact ⟨ξ + d, h1, add_sub_cancel_right ξ d⟩
    refine (closure_minimal hsubC hC_closed).trans ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    have hζ_ball := hψ_supp hζ
    rw [Metric.mem_ball, dist_eq_norm] at hζ_ball
    rwa [Metric.mem_ball, dist_zero_right]
  have hterm_eq : ∀ p : E4,
      (X'.mult p : ℂ) * 𝓕 (ψ : E4 → ℂ) p = (X'.mult p : ℂ) * 𝓕 (ψ_d : E4 → ℂ) p := by
    intro p
    by_cases hp0 : X'.mult p = 0
    · simp [hp0]
    · have hp : p ∈ P4 := hsuppP4 hp0
      congr 1
      rw [Real.fourier_eq, Real.fourier_eq]
      rw [← integral_add_right_eq_self (fun η : E4 => 𝐞 (-⟪η, p⟫) • (ψ : E4 → ℂ) η) d]
      congr 1
      ext ξ
      simp only [ψ_d, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
      have hexp : 𝐞 (-⟪ξ + d, p⟫) = 𝐞 (-⟪ξ, p⟫) := by
        have hsplit : -⟪ξ + d, p⟫ = -⟪ξ, p⟫ + (-⟪d, p⟫) := by
          rw [inner_add_left]; ring
        rw [hsplit, AddChar.map_add_eq_mul]
        have h1 : 𝐞 (-⟪d, p⟫) = 1 := by
          rw [AddChar.map_neg_eq_inv, fourierChar_inner_D4_P4 hd hp, inv_one]
        rw [h1, mul_one]
      rw [hexp]
  simp_rw [hterm_eq]
  rw [hgap' ψ_d hsupp_d]
  simp [ψ_d]

private lemma vanish_away_from_P4
    (X' : CountingConfig) (htb' : X'.IsTranslationBounded)
    (hgap' : X'.HasUnitFourierGap) (hsuppP4 : X'.support ⊆ P4)
    (θ : SchwartzMap E4 ℂ) (hcs : HasCompactSupport (θ : E4 → ℂ))
    (hdisj : ∀ ξ ∈ tsupport (θ : E4 → ℂ), ξ ∉ P4) :
    (∑' p : E4, (X'.mult p : ℂ) * 𝓕 (θ : E4 → ℂ) p) = 0 := by
  refine schwartz_vanish_of_locally_vanish θ hcs
    (fun φ => (∑' p : E4, (X'.mult p : ℂ) * 𝓕 (φ : E4 → ℂ) p) = 0) ?_ ?_ ?_
  · have h0 : ∀ p : E4, 𝓕 ((0 : SchwartzMap E4 ℂ) : E4 → ℂ) p = 0 := by
      intro p
      change (𝓕 (0 : SchwartzMap E4 ℂ) : SchwartzMap E4 ℂ) p = 0
      rw [FourierTransform.fourier_zero, zero_apply]
    simp_rw [h0, mul_zero, tsum_zero]
  · intro φ₁ φ₂ h₁ h₂
    have hadd_f : ∀ p : E4,
        (X'.mult p : ℂ) * 𝓕 ((φ₁ + φ₂ : SchwartzMap E4 ℂ) : E4 → ℂ) p =
          (X'.mult p : ℂ) * (𝓕 φ₁ : SchwartzMap E4 ℂ) p +
            (X'.mult p : ℂ) * (𝓕 φ₂ : SchwartzMap E4 ℂ) p := by
      intro p
      change (X'.mult p : ℂ) * (𝓕 (φ₁ + φ₂) : SchwartzMap E4 ℂ) p =
        (X'.mult p : ℂ) * (𝓕 φ₁ : SchwartzMap E4 ℂ) p +
          (X'.mult p : ℂ) * (𝓕 φ₂ : SchwartzMap E4 ℂ) p
      rw [FourierTransform.fourier_add, add_apply, mul_add]
    simp_rw [hadd_f]
    rw [(tb_summable_mul_schwartz X' htb' (𝓕 φ₁)).tsum_add
      (tb_summable_mul_schwartz X' htb' (𝓕 φ₂))]
    change (∑' p : E4, (X'.mult p : ℂ) * 𝓕 (φ₁ : E4 → ℂ) p) +
      (∑' p : E4, (X'.mult p : ℂ) * 𝓕 (φ₂ : E4 → ℂ) p) = 0
    rw [h₁, h₂, add_zero]
  · intro ξ hξ
    have hnotP4 : ξ ∉ P4 := hdisj ξ hξ
    have hex_d : ∃ d ∈ D4, ‖ξ - d‖ < 1 := by
      by_contra hall
      push_neg at hall
      exact hnotP4 (ah_rounding_lemma ξ hall).1
    rcases hex_d with ⟨d, hd, hdist⟩
    have hne : ξ ≠ d := by
      intro heq
      rw [heq] at hnotP4
      exact hnotP4 (D4_subset_P4 hd)
    refine ⟨Metric.ball d 1 \ {d}, Metric.isOpen_ball.sdiff isClosed_singleton,
      ⟨by rwa [Metric.mem_ball, dist_eq_norm], hne⟩, ?_⟩
    intro χ hcd hsupp_χ
    let φ := mulRealCutoff χ hcd θ hcs
    have hsupp_χC : tsupport (fun ζ : E4 => (χ ζ : ℂ)) = tsupport χ := by
      unfold tsupport
      congr 1
      ext ζ
      simp [Function.mem_support]
    have hsupp_φ : tsupport (φ : E4 → ℂ) ⊆ Metric.ball d 1 := by
      have hsub : tsupport (φ : E4 → ℂ) ⊆ tsupport (fun ζ : E4 => (χ ζ : ℂ)) :=
        tsupport_mul_subset_left (f := fun ζ : E4 => (χ ζ : ℂ)) (g := (θ : E4 → ℂ))
      exact hsub.trans (hsupp_χC.le.trans (hsupp_χ.trans Set.diff_subset))
    have hχd : χ d = 0 := by
      by_contra hχd_ne
      have hd_mem := hsupp_χ (subset_tsupport χ (Function.mem_support.mpr hχd_ne))
      exact hd_mem.2 rfl
    rw [shifted_gap_on_D4_ball X' hgap' hsuppP4 hd φ hsupp_φ]
    change ((1 / 2 : ℝ) : ℂ) * ((χ d : ℂ) * θ d) = 0
    simp [hχd]

private lemma exists_atom_on_P4_sdiff_D4
    (X' : CountingConfig) (htb' : X'.IsTranslationBounded)
    (hgap' : X'.HasUnitFourierGap) (hsuppP4 : X'.support ⊆ P4)
    {q : E4} (hqP4 : q ∈ P4) (_hqD4 : q ∉ D4) :
    ∃ c_q : ℂ, ∀ φ : SchwartzMap E4 ℂ,
      tsupport (φ : E4 → ℂ) ⊆ Metric.ball q (1 / 8) →
        (∑' p : E4, (X'.mult p : ℂ) * 𝓕 (φ : E4 → ℂ) p) = c_q * φ q := by
  rcases htb' with ⟨M, hM⟩
  have htb'' : X'.IsTranslationBounded := ⟨M, hM⟩
  let b₁ : ContDiffBump (0 : E4) := ⟨1 / 8, 1 / 5, by norm_num, by norm_num⟩
  let η₁S : SchwartzMap E4 ℂ :=
    (b₁.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (b₁.contDiff (n := (⊤ : ℕ∞))))
  let K₁ : SchwartzMap E4 ℂ := 𝓕 η₁S
  obtain ⟨C₈, hC₈_pos, hC₈⟩ := schwartz_decay_pow K₁ 8
  let term : E4 → E4 → ℂ := fun p x => (X'.mult p : ℂ) * (𝐞 (-⟪q, p⟫) : ℂ) * K₁ (x - p)
  let h_q : E4 → ℂ := fun x => ∑' p : E4, term p x
  have hterm_norm : ∀ p x : E4,
      ‖term p x‖ ≤ C₈ * ((X'.mult p : ℝ) / (1 + ‖p - x‖) ^ 8) := by
    intro p x
    dsimp [term]
    rw [norm_mul, norm_mul, Complex.norm_natCast, Circle.norm_coe, mul_one]
    have hK : ‖K₁ (x - p)‖ ≤ C₈ / (1 + ‖p - x‖) ^ 8 := by
      rw [le_div_iff₀' (by positivity), ← norm_sub_rev x p]
      exact hC₈ (x - p)
    calc (X'.mult p : ℝ) * ‖K₁ (x - p)‖
        ≤ (X'.mult p : ℝ) * (C₈ / (1 + ‖p - x‖) ^ 8) :=
          mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _)
      _ = C₈ * ((X'.mult p : ℝ) / (1 + ‖p - x‖) ^ 8) := by ring
  have hhq_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E4, ‖h_q x‖ ≤ B := by
    refine ⟨C₈ * (65536 * (M : ℝ)), by positivity, fun x => ?_⟩
    have hsum_dom := (tb_summable_shifted_inv_pow8 X' M hM x).mul_left C₈
    refine (tsum_of_norm_bounded hsum_dom.hasSum (fun p => hterm_norm p x)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (tb_tsum_shifted_inv_pow8_le X' M hM x) hC₈_pos.le
  have hhq_cont : Continuous h_q := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let R : ℝ := ‖x₀‖ + 1
    have hR0 : 0 ≤ R := by dsimp [R]; positivity
    have hcont_on : ContinuousOn h_q (Metric.closedBall (0 : E4) R) := by
      let u_dom : E4 → ℝ := fun p => C₈ * (1 + R) ^ 8 * ((X'.mult p : ℝ) / (1 + ‖p‖) ^ 8)
      refine continuousOn_tsum (u := u_dom) ?_ ((tb_summable_inv_pow8 X' M hM).mul_left _) ?_
      · intro p
        exact (continuous_const.mul
          (K₁.continuous.comp (continuous_id.sub continuous_const))).continuousOn
      · intro p x hx
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        have hrel : 1 + ‖p‖ ≤ (1 + R) * (1 + ‖p - x‖) := by
          have hp_le : ‖p‖ ≤ ‖p - x‖ + R := by
            calc ‖p‖ = ‖(p - x) + x‖ := by congr 1; abel
              _ ≤ ‖p - x‖ + ‖x‖ := norm_add_le _ _
              _ ≤ ‖p - x‖ + R := by linarith
          nlinarith [norm_nonneg (p - x)]
        have hpow8 : (1 + ‖p‖) ^ 8 ≤ (1 + R) ^ 8 * (1 + ‖p - x‖) ^ 8 := by
          calc (1 + ‖p‖) ^ 8 ≤ ((1 + R) * (1 + ‖p - x‖)) ^ 8 :=
                pow_le_pow_left₀ (by positivity) hrel 8
            _ = (1 + R) ^ 8 * (1 + ‖p - x‖) ^ 8 := mul_pow _ _ 8
        have hinv : (1 : ℝ) / (1 + ‖p - x‖) ^ 8 ≤ (1 + R) ^ 8 / (1 + ‖p‖) ^ 8 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          exact hpow8
        calc ‖term p x‖ ≤ C₈ * ((X'.mult p : ℝ) / (1 + ‖p - x‖) ^ 8) := hterm_norm p x
          _ = C₈ * (X'.mult p : ℝ) * ((1 : ℝ) / (1 + ‖p - x‖) ^ 8) := by ring
          _ ≤ C₈ * (X'.mult p : ℝ) * ((1 + R) ^ 8 / (1 + ‖p‖) ^ 8) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = u_dom p := by dsimp [u_dom]; ring
    refine hcont_on.continuousAt (Metric.closedBall_mem_nhds_of_mem ?_)
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]; linarith
  have hpairing : ∀ ψ : SchwartzMap E4 ℂ,
      ∃ (θ : SchwartzMap E4 ℂ) (_ : HasCompactSupport (θ : E4 → ℂ)),
        (∀ ζ : E4, θ ζ = η₁S (q - ζ) * (𝓕 ψ : SchwartzMap E4 ℂ) (q - ζ)) ∧
        tsupport (θ : E4 → ℂ) ⊆ Metric.closedBall q (1 / 5) ∧
        (∫ x : E4, h_q x * ψ x) = ∑' p : E4, (X'.mult p : ℂ) * 𝓕 (θ : E4 → ℂ) p := by
    intro ψ
    let F_θ : E4 → ℂ := fun ζ => η₁S (q - ζ) * (𝓕 ψ : SchwartzMap E4 ℂ) (q - ζ)
    have hsupp_θ : Function.support F_θ ⊆ Metric.closedBall q (1 / 5) := by
      intro ζ hζ
      have h1 : q - ζ ∈ Function.support (b₁ : E4 → ℝ) := by
        refine Function.mem_support.mpr fun h0 => hζ ?_
        change (b₁ (q - ζ) : ℂ) * (𝓕 ψ : SchwartzMap E4 ℂ) (q - ζ) = 0
        simp [h0]
      rw [b₁.support_eq, Metric.mem_ball, dist_zero_right, norm_sub_rev] at h1
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact h1.le
    have hcs_θ : HasCompactSupport F_θ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall q (1 / 5)) hsupp_θ
    have hcd_θ : ContDiff ℝ (⊤ : ℕ∞) F_θ :=
      ((η₁S.smooth (⊤ : ℕ∞)).comp (contDiff_const.sub contDiff_id)).mul
        (((𝓕 ψ : SchwartzMap E4 ℂ).smooth (⊤ : ℕ∞)).comp (contDiff_const.sub contDiff_id))
    let θ : SchwartzMap E4 ℂ := hcs_θ.toSchwartzMap hcd_θ
    have htsupp_θ : tsupport (θ : E4 → ℂ) ⊆ Metric.closedBall q (1 / 5) :=
      closure_minimal hsupp_θ Metric.isClosed_closedBall
    haveI : Countable X'.support := (countable_support X').to_subtype
    obtain ⟨C₁₆, hC₁₆_pos, hC₁₆⟩ := schwartz_decay_pow ψ 16
    have hdom_x : Integrable (fun x : E4 => (1 + ‖x‖) ^ (-8 : ℝ)) volume := by
      refine integrable_one_add_norm (μ := volume) ?_
      rw [finrank_euclideanSpace_fin]; norm_num
    have hpt_bound : ∀ (p : X'.support) (x : E4),
        ‖term p.1 x * ψ x‖ ≤
          (C₈ * C₁₆ * ((X'.mult p.1 : ℝ) / (1 + ‖p.1‖) ^ 8)) * (1 + ‖x‖) ^ (-8 : ℝ) := by
      intro p x
      have hrel : 1 + ‖p.1‖ ≤ (1 + ‖x‖) * (1 + ‖p.1 - x‖) := by
        have hp_le : ‖p.1‖ ≤ ‖p.1 - x‖ + ‖x‖ := by
          calc ‖p.1‖ = ‖(p.1 - x) + x‖ := by congr 1; abel
            _ ≤ ‖p.1 - x‖ + ‖x‖ := norm_add_le _ _
        nlinarith [norm_nonneg x, norm_nonneg (p.1 - x)]
      have hpow8 : (1 + ‖p.1‖) ^ 8 ≤ (1 + ‖x‖) ^ 8 * (1 + ‖p.1 - x‖) ^ 8 := by
        calc (1 + ‖p.1‖) ^ 8 ≤ ((1 + ‖x‖) * (1 + ‖p.1 - x‖)) ^ 8 :=
              pow_le_pow_left₀ (by positivity) hrel 8
          _ = (1 + ‖x‖) ^ 8 * (1 + ‖p.1 - x‖) ^ 8 := mul_pow _ _ 8
      have hinv : (1 : ℝ) / (1 + ‖p.1 - x‖) ^ 8 ≤ (1 + ‖x‖) ^ 8 / (1 + ‖p.1‖) ^ 8 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact hpow8
      have hψx : ‖ψ x‖ ≤ C₁₆ / (1 + ‖x‖) ^ 16 :=
        (le_div_iff₀' (by positivity)).mpr (hC₁₆ x)
      have hrpow_eq : (1 + ‖x‖) ^ (-8 : ℝ) = 1 / (1 + ‖x‖) ^ 8 := by
        rw [Real.rpow_neg (by positivity), ← one_div,
          show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [norm_mul, hrpow_eq]
      calc ‖term p.1 x‖ * ‖ψ x‖
          ≤ (C₈ * ((X'.mult p.1 : ℝ) / (1 + ‖p.1 - x‖) ^ 8)) * (C₁₆ / (1 + ‖x‖) ^ 16) :=
            mul_le_mul (hterm_norm p.1 x) hψx (norm_nonneg _) (by positivity)
        _ = (C₈ * C₁₆ * (X'.mult p.1 : ℝ)) *
              (((1 : ℝ) / (1 + ‖p.1 - x‖) ^ 8) * (1 / (1 + ‖x‖) ^ 16)) := by ring
        _ ≤ (C₈ * C₁₆ * (X'.mult p.1 : ℝ)) *
              (((1 + ‖x‖) ^ 8 / (1 + ‖p.1‖) ^ 8) * (1 / (1 + ‖x‖) ^ 16)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = (C₈ * C₁₆ * ((X'.mult p.1 : ℝ) / (1 + ‖p.1‖) ^ 8)) * (1 / (1 + ‖x‖) ^ 8) := by
            have hxpos : (1 + ‖x‖) ^ 8 ≠ 0 := by positivity
            field_simp [hxpos]
    have hF_int : ∀ p : X'.support, Integrable (fun x : E4 => term p.1 x * ψ x) volume := by
      intro p
      refine (hdom_x.const_mul _).mono'
        ((continuous_const.mul
          (K₁.continuous.comp (continuous_id.sub continuous_const))).mul
            ψ.continuous).aestronglyMeasurable
        (Eventually.of_forall (hpt_bound p))
    have hF_sum : Summable (fun p : X'.support => ∫ x : E4, ‖term p.1 x * ψ x‖) := by
      let I₀ : ℝ := ∫ x : E4, (1 + ‖x‖) ^ (-8 : ℝ)
      have hdom_p : Summable (fun p : X'.support =>
          (C₈ * C₁₆ * I₀) * ((X'.mult p.1 : ℝ) / (1 + ‖p.1‖) ^ 8)) :=
        ((tb_summable_inv_pow8 X' M hM).mul_left (C₈ * C₁₆ * I₀)).subtype _
      refine Summable.of_norm_bounded hdom_p fun p => ?_
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc (∫ x : E4, ‖term p.1 x * ψ x‖)
          ≤ ∫ x : E4, (C₈ * C₁₆ * ((X'.mult p.1 : ℝ) / (1 + ‖p.1‖) ^ 8)) *
              (1 + ‖x‖) ^ (-8 : ℝ) :=
            integral_mono (hF_int p).norm (hdom_x.const_mul _) (hpt_bound p)
        _ = (C₈ * C₁₆ * I₀) * ((X'.mult p.1 : ℝ) / (1 + ‖p.1‖) ^ 8) := by
            rw [integral_const_mul]
            dsimp [I₀]; ring
    have hswap : (∫ x : E4, h_q x * ψ x) =
        ∑' p : X'.support, ∫ x : E4, term p.1 x * ψ x := by
      have hrew : ∀ x : E4, h_q x * ψ x = ∑' p : X'.support, (term p.1 x * ψ x) := by
        intro x
        dsimp [h_q]
        rw [← tsum_mul_right, ← tsum_subtype_eq_of_support_subset]
        intro p hp
        rw [Function.mem_support] at hp
        by_contra hnot
        apply hp
        have hm0 : X'.mult p = 0 := Classical.not_not.mp hnot
        simp [term, hm0]
      simp_rw [hrew]
      exact (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
    have hterm_fourier : ∀ p : E4,
        ∫ x : E4, term p x * ψ x = (X'.mult p : ℂ) * 𝓕 (θ : E4 → ℂ) p := by
      intro p
      dsimp [term]
      simp_rw [mul_assoc]
      rw [integral_const_mul, integral_const_mul]
      congr 1
      let ψ_p : SchwartzMap E4 ℂ := ψ.compSubConstCLM ℂ (-p)
      have hshift_x : (∫ x : E4, K₁ (x - p) * ψ x) = ∫ y : E4, K₁ y * ψ_p y := by
        rw [← integral_add_right_eq_self (fun x : E4 => K₁ (x - p) * ψ x) p]
        congr 1; ext y
        simp [ψ_p]
      have h𝓕_ψp : ∀ ξ : E4, (𝓕 ψ_p : SchwartzMap E4 ℂ) ξ =
          (𝐞 ⟪p, ξ⟫ : ℂ) * (𝓕 ψ : SchwartzMap E4 ℂ) ξ := by
        intro ξ
        change 𝓕 (ψ_p : E4 → ℂ) ξ = _
        rw [Real.fourier_eq]
        have hrew : (fun y : E4 => 𝐞 (-⟪y, ξ⟫) • (ψ_p : E4 → ℂ) y) =
            fun y : E4 => (fun x : E4 => 𝐞 (-⟪x - p, ξ⟫) • ψ x) (y + p) := by
          ext y; simp [ψ_p]
        rw [hrew, integral_add_right_eq_self (fun x : E4 => 𝐞 (-⟪x - p, ξ⟫) • ψ x) p]
        have h1 : ∀ x : E4, 𝐞 (-⟪x - p, ξ⟫) • ψ x =
            (𝐞 ⟪p, ξ⟫ : ℂ) * (𝐞 (-⟪x, ξ⟫) • ψ x) := by
          intro x
          simp only [Circle.smul_def, smul_eq_mul, ← mul_assoc, ← Circle.coe_mul,
            ← AddChar.map_add_eq_mul]
          have hexp : -⟪x - p, ξ⟫ = ⟪p, ξ⟫ + (-⟪x, ξ⟫) := by
            rw [inner_sub_left]; ring
          rw [hexp]
        simp_rw [h1]
        rw [integral_const_mul]
        rfl
      rw [hshift_x]
      change (𝐞 (-⟪q, p⟫) : ℂ) * (∫ y : E4, (𝓕 η₁S : SchwartzMap E4 ℂ) y * ψ_p y) = _
      rw [SchwartzMap.integral_fourier_mul_eq η₁S ψ_p, ← integral_const_mul]
      rw [Real.fourier_eq, ← integral_sub_left_eq_self _ volume q]
      congr 1; ext ξ
      simp only [θ, HasCompactSupport.toSchwartzMap_toFun, F_θ, sub_sub_self, h𝓕_ψp (q - ξ),
        Circle.smul_def, smul_eq_mul]
      have hcomb : (𝐞 (-⟪q, p⟫) : ℂ) * (η₁S (q - ξ) * ((𝐞 ⟪p, q - ξ⟫ : ℂ) * (𝓕 ψ : SchwartzMap E4 ℂ) (q - ξ))) =
          ((𝐞 (-⟪q, p⟫) * 𝐞 ⟪p, q - ξ⟫ : Circle) : ℂ) * (η₁S (q - ξ) * (𝓕 ψ : SchwartzMap E4 ℂ) (q - ξ)) := by
        rw [Circle.coe_mul]; ring
      rw [hcomb, ← AddChar.map_add_eq_mul]
      have hexp : -⟪q, p⟫ + ⟪p, q - ξ⟫ = -⟪ξ, p⟫ := by
        rw [inner_sub_right, real_inner_comm p q, real_inner_comm p ξ]; ring
      rw [hexp]
    refine ⟨θ, hcs_θ, fun _ => rfl, htsupp_θ, ?_⟩
    rw [hswap]
    simp_rw [hterm_fourier]
    refine tsum_subtype_eq_of_support_subset (f := fun p : E4 => (X'.mult p : ℂ) * 𝓕 (θ : E4 → ℂ) p) ?_
    intro p hp
    rw [Function.mem_support] at hp
    by_contra hnot
    apply hp
    have hm0 : X'.mult p = 0 := Classical.not_not.mp hnot
    simp [hm0]
  have hhq_const : ∀ a b : E4, h_q a = h_q b := by
    refine bounded_const_of_fourier_supp_zero h_q hhq_cont hhq_bdd ?_
    intro ψ δ hδ hvan
    obtain ⟨θ, hcs_θ, hθ_apply, htsupp_θ, hpair_eq⟩ := hpairing ψ
    rw [hpair_eq]
    refine vanish_away_from_P4 X' htb'' hgap' hsuppP4 θ hcs_θ ?_
    intro ζ hζ hp'
    have hζ_ball : ζ ∈ Metric.ball q (1 / 4) :=
      (htsupp_θ.trans (Metric.closedBall_subset_ball (by norm_num))) hζ
    rw [Metric.mem_ball, dist_eq_norm] at hζ_ball
    have hζ_eq_q : ζ = q := by
      by_contra hne
      have hge1 := P4_norm_sub_ge_one hp' hqP4 hne
      linarith
    rw [hζ_eq_q] at hζ
    have hvan_ball : ∀ u ∈ Metric.ball q δ, (θ : E4 → ℂ) u = 0 := by
      intro u hu
      rw [hθ_apply u]
      have hqu : q - u ∈ Metric.ball (0 : E4) δ := by
        rw [Metric.mem_ball, dist_eq_norm] at hu
        rw [Metric.mem_ball, dist_zero_right, norm_sub_rev]
        exact hu
      rw [hvan (q - u) hqu, mul_zero]
    have hnot_clos : q ∉ tsupport (θ : E4 → ℂ) := by
      intro hmem
      rw [tsupport, mem_closure_iff] at hmem
      obtain ⟨u, hu_ball, hu_supp⟩ := hmem (Metric.ball q δ) Metric.isOpen_ball
        (Metric.mem_ball_self hδ)
      exact hu_supp (hvan_ball u hu_ball)
    exact hnot_clos hζ
  refine ⟨h_q 0, fun φ hφ_supp => ?_⟩
  have hcs_φ : HasCompactSupport (φ : E4 → ℂ) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall q (1 / 8)) (isClosed_tsupport _)
      (hφ_supp.trans Metric.ball_subset_closedBall)
  let φ_rev_fun : E4 → ℂ := fun u => φ (q - u)
  have hrev_supp : Function.support φ_rev_fun ⊆ Metric.closedBall (0 : E4) (1 / 8) := by
    intro u hu
    have hqu : q - u ∈ Metric.ball q (1 / 8) :=
      hφ_supp (subset_tsupport _ (Function.mem_support.mpr hu))
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg] at hqu
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hqu.le
  have hcs_rev : HasCompactSupport φ_rev_fun :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (1 / 8)) hrev_supp
  have hcd_rev : ContDiff ℝ (⊤ : ℕ∞) φ_rev_fun :=
    (φ.smooth (⊤ : ℕ∞)).comp (contDiff_const.sub contDiff_id)
  let φ_rev : SchwartzMap E4 ℂ := hcs_rev.toSchwartzMap hcd_rev
  let ψ : SchwartzMap E4 ℂ := 𝓕⁻ φ_rev
  have h𝓕_ψ : 𝓕 ψ = φ_rev := FourierTransform.fourier_fourierInv_eq φ_rev
  obtain ⟨θ, _, hθ_apply, _, hpair_eq⟩ := hpairing ψ
  have hθ_eq_φ : (θ : E4 → ℂ) = (φ : E4 → ℂ) := by
    ext ζ
    rw [hθ_apply ζ, h𝓕_ψ]
    change (b₁ (q - ζ) : ℂ) * φ (q - (q - ζ)) = φ ζ
    rw [sub_sub_self]
    by_cases hφ0 : φ ζ = 0
    · simp [hφ0]
    · have hζ_ball : ζ ∈ Metric.ball q (1 / 8) :=
        hφ_supp (subset_tsupport _ (Function.mem_support.mpr hφ0))
      have hqζ : q - ζ ∈ Metric.closedBall (0 : E4) (1 / 8) := by
        rw [Metric.mem_ball, dist_eq_norm] at hζ_ball
        rw [Metric.mem_closedBall, dist_zero_right, norm_sub_rev]
        exact hζ_ball.le
      rw [b₁.one_of_mem_closedBall hqζ, Complex.ofReal_one, one_mul]
  rw [hθ_eq_φ] at hpair_eq
  rw [← hpair_eq]
  have hconst_int : (∫ x : E4, h_q x * ψ x) = h_q 0 * ∫ x : E4, (ψ : E4 → ℂ) x := by
    have heq_fn : (fun x : E4 => h_q x * ψ x) = fun x : E4 => h_q 0 * ψ x := by
      ext x
      rw [hhq_const x 0]
    rw [heq_fn, integral_const_mul]
  have hint_ψ : ∫ x : E4, (ψ : E4 → ℂ) x = φ q := by
    have h0 : (𝓕 ψ : SchwartzMap E4 ℂ) 0 = ∫ x : E4, (ψ : E4 → ℂ) x := by
      change 𝓕 (ψ : E4 → ℂ) 0 = _
      rw [Real.fourier_eq]
      simp
    rw [← h0, h𝓕_ψ]
    change φ (q - 0) = φ q
    rw [sub_zero]
  rw [hconst_int, hint_ψ]

private lemma diff_D4_vanish_compact
    (X' : CountingConfig) (htb' : X'.IsTranslationBounded)
    (hgap' : X'.HasUnitFourierGap) (hsuppP4 : X'.support ⊆ P4)
    {d : E4} (hd : d ∈ D4) (ψ : SchwartzMap E4 ℂ) (hcs : HasCompactSupport (ψ : E4 → ℂ)) :
    (∑' p : E4, ((X'.mult (p + d) : ℂ) - (X'.mult p : ℂ)) * 𝓕 (ψ : E4 → ℂ) p) = 0 := by
  let f_tilde : E4 → ℂ := fun ξ => ((𝐞 ⟪d, ξ⟫ : ℂ) - 1) * ψ ξ
  have hcs_t : HasCompactSupport f_tilde := hcs.mul_left
  have hcd_t : ContDiff ℝ (⊤ : ℕ∞) f_tilde :=
    ((contDiff_fourierChar_inner d).sub contDiff_const).mul (ψ.smooth (⊤ : ℕ∞))
  let ψ_tilde : SchwartzMap E4 ℂ := hcs_t.toSchwartzMap hcd_t
  have hvan_tilde : (∑' p : E4, (X'.mult p : ℂ) * 𝓕 (ψ_tilde : E4 → ℂ) p) = 0 := by
    refine schwartz_vanish_of_locally_vanish ψ_tilde hcs_t
      (fun φ => (∑' p : E4, (X'.mult p : ℂ) * 𝓕 (φ : E4 → ℂ) p) = 0) ?_ ?_ ?_
    · have h0 : ∀ p : E4, 𝓕 ((0 : SchwartzMap E4 ℂ) : E4 → ℂ) p = 0 := by
        intro p
        change (𝓕 (0 : SchwartzMap E4 ℂ) : SchwartzMap E4 ℂ) p = 0
        rw [FourierTransform.fourier_zero, zero_apply]
      simp_rw [h0, mul_zero, tsum_zero]
    · intro φ₁ φ₂ h₁ h₂
      have hadd_f : ∀ p : E4,
          (X'.mult p : ℂ) * 𝓕 ((φ₁ + φ₂ : SchwartzMap E4 ℂ) : E4 → ℂ) p =
            (X'.mult p : ℂ) * (𝓕 φ₁ : SchwartzMap E4 ℂ) p +
              (X'.mult p : ℂ) * (𝓕 φ₂ : SchwartzMap E4 ℂ) p := by
        intro p
        change (X'.mult p : ℂ) * (𝓕 (φ₁ + φ₂) : SchwartzMap E4 ℂ) p =
          (X'.mult p : ℂ) * (𝓕 φ₁ : SchwartzMap E4 ℂ) p +
            (X'.mult p : ℂ) * (𝓕 φ₂ : SchwartzMap E4 ℂ) p
        rw [FourierTransform.fourier_add, add_apply, mul_add]
      simp_rw [hadd_f]
      rw [(tb_summable_mul_schwartz X' htb' (𝓕 φ₁)).tsum_add
        (tb_summable_mul_schwartz X' htb' (𝓕 φ₂))]
      change (∑' p : E4, (X'.mult p : ℂ) * 𝓕 (φ₁ : E4 → ℂ) p) +
        (∑' p : E4, (X'.mult p : ℂ) * 𝓕 (φ₂ : E4 → ℂ) p) = 0
      rw [h₁, h₂, add_zero]
    · intro ξ _
      by_cases hex_d' : ∃ d' ∈ D4, ‖ξ - d'‖ < 1
      · rcases hex_d' with ⟨d', hd', hdist'⟩
        refine ⟨Metric.ball d' 1, Metric.isOpen_ball,
          by rwa [Metric.mem_ball, dist_eq_norm], ?_⟩
        intro χ hcd hsupp_χ
        let φ := mulRealCutoff χ hcd ψ_tilde hcs_t
        have hsupp_χC : tsupport (fun ζ : E4 => (χ ζ : ℂ)) = tsupport χ := by
          unfold tsupport; congr 1; ext ζ; simp [Function.mem_support]
        have hsupp_φ : tsupport (φ : E4 → ℂ) ⊆ Metric.ball d' 1 := by
          have hsub : tsupport (φ : E4 → ℂ) ⊆ tsupport (fun ζ : E4 => (χ ζ : ℂ)) :=
            tsupport_mul_subset_left (f := fun ζ : E4 => (χ ζ : ℂ)) (g := (ψ_tilde : E4 → ℂ))
          exact hsub.trans (hsupp_χC.le.trans hsupp_χ)
        rw [shifted_gap_on_D4_ball X' hgap' hsuppP4 hd' φ hsupp_φ]
        have he1 : 𝐞 ⟪d, d'⟫ = 1 := fourierChar_inner_D4_P4 hd (D4_subset_P4 hd')
        change ((1 / 2 : ℝ) : ℂ) * ((χ d' : ℂ) * (((𝐞 ⟪d, d'⟫ : ℂ) - 1) * ψ d')) = 0
        simp [he1]
      · push_neg at hex_d'
        obtain ⟨hξP4, hξnD4⟩ := ah_rounding_lemma ξ hex_d'
        obtain ⟨c_ξ, hc_ξ⟩ := exists_atom_on_P4_sdiff_D4 X' htb' hgap' hsuppP4 hξP4 hξnD4
        refine ⟨Metric.ball ξ (1 / 8), Metric.isOpen_ball,
          Metric.mem_ball_self (by norm_num), ?_⟩
        intro χ hcd hsupp_χ
        let φ := mulRealCutoff χ hcd ψ_tilde hcs_t
        have hsupp_χC : tsupport (fun ζ : E4 => (χ ζ : ℂ)) = tsupport χ := by
          unfold tsupport; congr 1; ext ζ; simp [Function.mem_support]
        have hsupp_φ : tsupport (φ : E4 → ℂ) ⊆ Metric.ball ξ (1 / 8) := by
          have hsub : tsupport (φ : E4 → ℂ) ⊆ tsupport (fun ζ : E4 => (χ ζ : ℂ)) :=
            tsupport_mul_subset_left (f := fun ζ : E4 => (χ ζ : ℂ)) (g := (ψ_tilde : E4 → ℂ))
          exact hsub.trans (hsupp_χC.le.trans hsupp_χ)
        rw [hc_ξ φ hsupp_φ]
        have he1 : 𝐞 ⟪d, ξ⟫ = 1 := fourierChar_inner_D4_P4 hd hξP4
        change c_ξ * ((χ ξ : ℂ) * (((𝐞 ⟪d, ξ⟫ : ℂ) - 1) * ψ ξ)) = 0
        simp [he1]
  have h𝓕_tilde : ∀ p : E4,
      𝓕 (ψ_tilde : E4 → ℂ) p = 𝓕 (ψ : E4 → ℂ) (p - d) - 𝓕 (ψ : E4 → ℂ) p := by
    intro p
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
    have hint1 : Integrable (fun ξ : E4 => 𝐞 (-⟪ξ, p - d⟫) • (ψ : E4 → ℂ) ξ) volume :=
      (Real.fourierIntegral_convergent_iff (p - d)).mpr ψ.integrable
    have hint2 : Integrable (fun ξ : E4 => 𝐞 (-⟪ξ, p⟫) • (ψ : E4 → ℂ) ξ) volume :=
      (Real.fourierIntegral_convergent_iff p).mpr ψ.integrable
    rw [← integral_sub hint1 hint2]
    congr 1; ext ξ
    simp only [ψ_tilde, HasCompactSupport.toSchwartzMap_toFun, f_tilde, Circle.smul_def,
      smul_eq_mul, sub_mul, mul_sub, ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    have hexp : -⟪ξ, p⟫ + ⟪d, ξ⟫ = -⟪ξ, p - d⟫ := by
      rw [real_inner_comm ξ d, inner_sub_right]; ring
    rw [hexp]
    ring
  have hsum1 : Summable (fun p : E4 => (X'.mult p : ℂ) * 𝓕 (ψ : E4 → ℂ) (p - d)) :=
    tb_summable_mul_schwartz X' htb' ((𝓕 ψ).compSubConstCLM ℂ d)
  have hsum2 : Summable (fun p : E4 => (X'.mult p : ℂ) * 𝓕 (ψ : E4 → ℂ) p) :=
    tb_summable_mul_schwartz X' htb' (𝓕 ψ)
  have hsum1_shift : Summable (fun p : E4 => (X'.mult (p + d) : ℂ) * 𝓕 (ψ : E4 → ℂ) p) := by
    have hs := tb_summable_mul_schwartz (X'.translate (-d))
      (isTranslationBounded_translate X' (-d) htb') (𝓕 ψ)
    refine hs.congr fun p => ?_
    change ((X'.mult (p - (-d)) : ℂ) * 𝓕 (ψ : E4 → ℂ) p) = (X'.mult (p + d) : ℂ) * 𝓕 (ψ : E4 → ℂ) p
    rw [sub_neg_eq_add]
  have hrew1 : (∑' p : E4, (X'.mult p : ℂ) * 𝓕 (ψ_tilde : E4 → ℂ) p) =
      (∑' p : E4, (X'.mult p : ℂ) * 𝓕 (ψ : E4 → ℂ) (p - d)) -
        (∑' p : E4, (X'.mult p : ℂ) * 𝓕 (ψ : E4 → ℂ) p) := by
    simp_rw [h𝓕_tilde, mul_sub]
    exact hsum1.tsum_sub hsum2
  have hrew2 : (∑' p : E4, (X'.mult p : ℂ) * 𝓕 (ψ : E4 → ℂ) (p - d)) =
      ∑' p : E4, (X'.mult (p + d) : ℂ) * 𝓕 (ψ : E4 → ℂ) p := by
    rw [← (Equiv.addRight d).tsum_eq (fun p : E4 => (X'.mult p : ℂ) * 𝓕 (ψ : E4 → ℂ) (p - d))]
    congr 1; ext p
    change (X'.mult (p + d) : ℂ) * 𝓕 (ψ : E4 → ℂ) ((p + d) - d) = _
    rw [add_sub_cancel_right]
  rw [hrew1, hrew2, ← hsum1_shift.tsum_sub hsum2] at hvan_tilde
  simpa only [sub_mul] using hvan_tilde

private lemma periodic_D4_of_P4_unit_gap
    (X' : CountingConfig) (htb' : X'.IsTranslationBounded)
    (hgap' : X'.HasUnitFourierGap) (hsuppP4 : X'.support ⊆ P4)
    (hmult1 : ∀ x : E4, X'.mult x ≤ 1) :
    ∀ d ∈ D4, ∀ p₀ ∈ P4, X'.mult (p₀ + d) = X'.mult p₀ := by
  classical
  rcases htb' with ⟨M, hM⟩
  have htb'' : X'.IsTranslationBounded := ⟨M, hM⟩
  intro d hd p₀ hp₀
  let b₀ : ContDiffBump (0 : E4) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let Z₀ : ℝ := ∫ ξ : E4, b₀ ξ
  have hZ₀_pos : 0 < Z₀ := b₀.integral_pos
  let ψ_base_fun : E4 → ℂ := fun ξ => ((Z₀⁻¹ : ℝ) : ℂ) * (b₀ ξ : ℂ)
  have hcs_base : HasCompactSupport ψ_base_fun :=
    (b₀.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left
  have hcd_base : ContDiff ℝ (⊤ : ℕ∞) ψ_base_fun :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (b₀.contDiff (n := (⊤ : ℕ∞))))
  let ψ_base : SchwartzMap E4 ℂ := hcs_base.toSchwartzMap hcd_base
  have h𝓕_base_zero : (𝓕 ψ_base : SchwartzMap E4 ℂ) 0 = 1 := by
    change ∫ ξ : E4, 𝐞 (-⟪ξ, (0 : E4)⟫) • (((Z₀⁻¹ : ℝ) : ℂ) * (b₀ ξ : ℂ)) = 1
    simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
    have hI : (∫ ξ : E4, (b₀ ξ : ℂ)) = ((∫ ξ : E4, b₀ ξ : ℝ) : ℂ) := integral_ofReal
    rw [integral_const_mul, hI, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hZ₀_pos.ne', Complex.ofReal_one]
  obtain ⟨C₁₀, hC₁₀_pos, hC₁₀⟩ := schwartz_decay_pow (𝓕 ψ_base) 10
  let N : ℝ := max 2 (2 * (C₁₀ * (2 * 65536 * ((M : ℝ) + 1)) + 1))
  have hN_ge_two : 2 ≤ N := le_max_left _ _
  have hN_pos : 0 < N := by linarith
  let f_N : E4 → ℂ := fun ξ => (((N ^ 4)⁻¹ : ℝ) : ℂ) * (𝐞 ⟪p₀, ξ⟫ : ℂ) * ψ_base (N⁻¹ • ξ)
  have hfN_supp : Function.support f_N ⊆ Metric.closedBall (0 : E4) N := by
    intro ξ hξ
    have h1 : N⁻¹ • ξ ∈ Function.support (b₀ : E4 → ℝ) := by
      refine Function.mem_support.mpr fun h0 => hξ ?_
      simp [f_N, ψ_base, ψ_base_fun, h0]
    rw [b₀.support_eq, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le), inv_mul_lt_iff₀ hN_pos, mul_one] at h1
    rw [Metric.mem_closedBall, dist_zero_right]
    exact h1.le
  have hcs_N : HasCompactSupport f_N :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) N) hfN_supp
  have hcd_N : ContDiff ℝ (⊤ : ℕ∞) f_N :=
    (contDiff_const.mul (contDiff_fourierChar_inner p₀)).mul
      ((ψ_base.smooth (⊤ : ℕ∞)).comp (contDiff_id.const_smul N⁻¹))
  let ψ_N : SchwartzMap E4 ℂ := hcs_N.toSchwartzMap hcd_N
  have h𝓕_N : ∀ p : E4, 𝓕 (ψ_N : E4 → ℂ) p = (𝓕 ψ_base : SchwartzMap E4 ℂ) (N • (p - p₀)) := by
    intro p
    rw [Real.fourier_eq]
    have h1 : ∀ ξ : E4, 𝐞 (-⟪ξ, p⟫) • (ψ_N : E4 → ℂ) ξ =
        (((N ^ 4)⁻¹ : ℝ) : ℂ) * ((fun u : E4 => 𝐞 (-⟪u, N • (p - p₀)⟫) • ψ_base u) (N⁻¹ • ξ)) := by
      intro ξ
      simp only [ψ_N, HasCompactSupport.toSchwartzMap_toFun, f_N, Circle.smul_def, smul_eq_mul]
      have hcomb : (𝐞 (-⟪ξ, p⟫) : ℂ) * ((((N ^ 4)⁻¹ : ℝ) : ℂ) * (𝐞 ⟪p₀, ξ⟫ : ℂ) * ψ_base (N⁻¹ • ξ)) =
          (((N ^ 4)⁻¹ : ℝ) : ℂ) * (((𝐞 (-⟪ξ, p⟫) * 𝐞 ⟪p₀, ξ⟫ : Circle) : ℂ) * ψ_base (N⁻¹ • ξ)) := by
        rw [Circle.coe_mul]; ring
      rw [hcomb, ← AddChar.map_add_eq_mul]
      have hexp : -⟪ξ, p⟫ + ⟪p₀, ξ⟫ = -⟪N⁻¹ • ξ, N • (p - p₀)⟫ := by
        rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
          inv_mul_cancel₀ hN_pos.ne', one_mul, real_inner_comm ξ p₀, inner_sub_right]
        ring
      rw [hexp]
    simp_rw [h1]
    rw [integral_const_mul]
    have hcomp := Measure.integral_comp_inv_smul_of_nonneg volume
      (fun u : E4 => 𝐞 (-⟪u, N • (p - p₀)⟫) • ψ_base u) hN_pos.le
    rw [finrank_euclideanSpace_fin] at hcomp
    change (((N ^ 4)⁻¹ : ℝ) : ℂ) *
      (∫ ξ : E4, (fun u : E4 => 𝐞 (-⟪u, N • (p - p₀)⟫) • ψ_base u) (N⁻¹ • ξ)) = _
    rw [hcomp, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (pow_ne_zero 4 hN_pos.ne'), Complex.ofReal_one, one_mul]
    rfl
  have hvan_N := diff_D4_vanish_compact X' htb'' hgap' hsuppP4 hd ψ_N hcs_N
  let a : E4 → ℂ := fun p => (X'.mult (p + d) : ℂ) - (X'.mult p : ℂ)
  have hsum_aN : Summable (fun p : E4 => a p * 𝓕 (ψ_N : E4 → ℂ) p) := by
    have hs1 : Summable (fun p : E4 => (X'.mult (p + d) : ℂ) * 𝓕 (ψ_N : E4 → ℂ) p) := by
      have hs := tb_summable_mul_schwartz (X'.translate (-d))
        (isTranslationBounded_translate X' (-d) htb'') (𝓕 ψ_N)
      refine hs.congr fun p => ?_
      change ((X'.mult (p - (-d)) : ℂ) * 𝓕 (ψ_N : E4 → ℂ) p) =
        (X'.mult (p + d) : ℂ) * 𝓕 (ψ_N : E4 → ℂ) p
      rw [sub_neg_eq_add]
    have hs2 : Summable (fun p : E4 => (X'.mult p : ℂ) * 𝓕 (ψ_N : E4 → ℂ) p) :=
      tb_summable_mul_schwartz X' htb'' (𝓕 ψ_N)
    simpa [a, sub_mul] using hs1.sub hs2
  rw [hsum_aN.tsum_eq_add_tsum_ite p₀] at hvan_N
  simp_rw [h𝓕_N] at hvan_N
  rw [sub_self, smul_zero, h𝓕_base_zero, mul_one] at hvan_N
  have hap0_eq : a p₀ = - ∑' p : E4,
      if p = p₀ then 0 else a p * (𝓕 ψ_base : SchwartzMap E4 ℂ) (N • (p - p₀)) :=
    eq_neg_of_add_eq_zero_left hvan_N
  let g_dom : E4 → ℝ := fun p =>
    ((X'.mult (p + d) : ℝ) + (X'.mult p : ℝ)) / (1 + ‖p - p₀‖) ^ 8
  have hg_sum : Summable g_dom := by
    have hs1 : Summable (fun p : E4 => (X'.mult (p + d) : ℝ) / (1 + ‖p - p₀‖) ^ 8) := by
      have hM_d : ∀ c : E4, (X'.translate (-d)).countInClosedBall c 1 ≤ M := fun c =>
        (countInClosedBall_translate X' (-d) c 1).le.trans (hM (c - (-d)))
      have hs := tb_summable_shifted_inv_pow8 (X'.translate (-d)) M hM_d p₀
      exact hs.congr fun p => by change ((X'.mult (p - (-d)) : ℝ) / _) = _; rw [sub_neg_eq_add]
    have hs2 := tb_summable_shifted_inv_pow8 X' M hM p₀
    simpa [g_dom, add_div] using hs1.add hs2
  have hg_tsum_le : (∑' p : E4, g_dom p) ≤ 2 * (65536 * (M : ℝ)) := by
    have hM_d : ∀ c : E4, (X'.translate (-d)).countInClosedBall c 1 ≤ M := fun c =>
      (countInClosedBall_translate X' (-d) c 1).le.trans (hM (c - (-d)))
    have hs1 : Summable (fun p : E4 => (X'.mult (p + d) : ℝ) / (1 + ‖p - p₀‖) ^ 8) := by
      have hs := tb_summable_shifted_inv_pow8 (X'.translate (-d)) M hM_d p₀
      exact hs.congr fun p => by change ((X'.mult (p - (-d)) : ℝ) / _) = _; rw [sub_neg_eq_add]
    have hs2 := tb_summable_shifted_inv_pow8 X' M hM p₀
    have hrew : g_dom = fun p : E4 =>
        (X'.mult (p + d) : ℝ) / (1 + ‖p - p₀‖) ^ 8 + (X'.mult p : ℝ) / (1 + ‖p - p₀‖) ^ 8 := by
      ext p; dsimp [g_dom]; ring
    have hle1 : (∑' p : E4, (X'.mult (p + d) : ℝ) / (1 + ‖p - p₀‖) ^ 8) ≤ 65536 * (M : ℝ) := by
      have heq : (fun p : E4 => (X'.mult (p + d) : ℝ) / (1 + ‖p - p₀‖) ^ 8) =
          fun p : E4 => ((X'.translate (-d)).mult p : ℝ) / (1 + ‖p - p₀‖) ^ 8 := by
        ext p; change _ = ((X'.mult (p - (-d)) : ℝ) / _); rw [sub_neg_eq_add]
      rw [heq]
      exact tb_tsum_shifted_inv_pow8_le (X'.translate (-d)) M hM_d p₀
    have hle2 := tb_tsum_shifted_inv_pow8_le X' M hM p₀
    rw [hrew, hs1.tsum_add hs2]
    linarith
  have hterm_le : ∀ p : E4,
      ‖if p = p₀ then (0 : ℂ) else a p * (𝓕 ψ_base : SchwartzMap E4 ℂ) (N • (p - p₀))‖ ≤
        (C₁₀ * (2 / N) ^ 2) * g_dom p := by
    intro p
    have hg_nonneg : 0 ≤ g_dom p := by dsimp [g_dom]; positivity
    by_cases hp_eq : p = p₀
    · simp [hp_eq]
      positivity
    · simp only [hp_eq, ↓reduceIte]
      by_cases hpP4 : p ∈ P4
      · have hr_ge1 : 1 ≤ ‖p - p₀‖ := P4_norm_sub_ge_one hpP4 hp₀ hp_eq
        have hN_scale : (N / 2) * (1 + ‖p - p₀‖) ≤ 1 + ‖N • (p - p₀)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hN_pos.le]
          nlinarith
        have hN2_ge1 : 1 ≤ N / 2 := by linarith
        have hpow_le : (N / 2) ^ 2 * (1 + ‖p - p₀‖) ^ 8 ≤ (1 + ‖N • (p - p₀)‖) ^ 10 := by
          have hp1 : (N / 2) ^ 2 ≤ (N / 2) ^ 10 :=
            pow_le_pow_right₀ hN2_ge1 (by norm_num)
          have hp2 : (1 + ‖p - p₀‖) ^ 8 ≤ (1 + ‖p - p₀‖) ^ 10 :=
            pow_le_pow_right₀ (by linarith) (by norm_num)
          calc (N / 2) ^ 2 * (1 + ‖p - p₀‖) ^ 8
              ≤ (N / 2) ^ 10 * (1 + ‖p - p₀‖) ^ 10 :=
                mul_le_mul hp1 hp2 (by positivity) (by positivity)
            _ = ((N / 2) * (1 + ‖p - p₀‖)) ^ 10 := (mul_pow _ _ 10).symm
            _ ≤ (1 + ‖N • (p - p₀)‖) ^ 10 :=
                pow_le_pow_left₀ (by positivity) hN_scale 10
        have h𝓕_le : ‖(𝓕 ψ_base : SchwartzMap E4 ℂ) (N • (p - p₀))‖ ≤
            (C₁₀ * (2 / N) ^ 2) / (1 + ‖p - p₀‖) ^ 8 := by
          have h1 : ‖(𝓕 ψ_base : SchwartzMap E4 ℂ) (N • (p - p₀))‖ ≤
              C₁₀ / (1 + ‖N • (p - p₀)‖) ^ 10 :=
            (le_div_iff₀' (by positivity)).mpr (hC₁₀ _)
          have h2 : C₁₀ / (1 + ‖N • (p - p₀)‖) ^ 10 ≤
              C₁₀ / ((N / 2) ^ 2 * (1 + ‖p - p₀‖) ^ 8) :=
            div_le_div_of_nonneg_left hC₁₀_pos.le (by positivity) hpow_le
          refine h1.trans (h2.trans (le_of_eq ?_))
          field_simp [hN_pos.ne']
        have ha_le : ‖a p‖ ≤ (X'.mult (p + d) : ℝ) + (X'.mult p : ℝ) := by
          dsimp [a]
          refine (norm_sub_le _ _).trans ?_
          rw [Complex.norm_natCast, Complex.norm_natCast]
        rw [norm_mul]
        calc ‖a p‖ * ‖(𝓕 ψ_base : SchwartzMap E4 ℂ) (N • (p - p₀))‖
            ≤ ((X'.mult (p + d) : ℝ) + (X'.mult p : ℝ)) *
                ((C₁₀ * (2 / N) ^ 2) / (1 + ‖p - p₀‖) ^ 8) :=
              mul_le_mul ha_le h𝓕_le (norm_nonneg _) (by positivity)
          _ = (C₁₀ * (2 / N) ^ 2) * g_dom p := by dsimp [g_dom]; ring
      · have hp_out : X'.mult p = 0 := by
          by_contra hne
          exact hpP4 (hsuppP4 hne)
        have hpd_out : X'.mult (p + d) = 0 := by
          by_contra hne
          have hpdP4 : p + d ∈ P4 := hsuppP4 hne
          have hp_in : p ∈ P4 := by
            have h := P4_sub_mem hpdP4 (D4_subset_P4 hd)
            rwa [add_sub_cancel_right] at h
          exact hpP4 hp_in
        have ha0 : a p = 0 := by simp [a, hp_out, hpd_out]
        rw [ha0, zero_mul, norm_zero]
        positivity
  have hap0_lt_one : ‖a p₀‖ < 1 := by
    rw [hap0_eq, norm_neg]
    have hdom_N := hg_sum.mul_left (C₁₀ * (2 / N) ^ 2)
    have hle := tsum_of_norm_bounded hdom_N.hasSum hterm_le
    rw [tsum_mul_left] at hle
    have hle2 : ‖∑' p : E4, if p = p₀ then 0 else
        a p * (𝓕 ψ_base : SchwartzMap E4 ℂ) (N • (p - p₀))‖ ≤
        (C₁₀ * (2 / N) ^ 2) * (2 * (65536 * (M : ℝ))) :=
      hle.trans (mul_le_mul_of_nonneg_left hg_tsum_le (by positivity))
    have hN_big : 2 * (C₁₀ * (2 * 65536 * ((M : ℝ) + 1)) + 1) ≤ N := le_max_right _ _
    have hN2_big : C₁₀ * (2 * 65536 * ((M : ℝ) + 1)) + 1 ≤ N / 2 := by linarith
    have hsq_big : C₁₀ * (2 * 65536 * ((M : ℝ) + 1)) + 1 ≤ (N / 2) ^ 2 := by
      have hge1 : 1 ≤ N / 2 := by linarith
      nlinarith
    have hlt1 : (C₁₀ * (2 / N) ^ 2) * (2 * (65536 * (M : ℝ))) < 1 := by
      have hrew : (C₁₀ * (2 / N) ^ 2) * (2 * (65536 * (M : ℝ))) =
          (C₁₀ * (2 * 65536 * (M : ℝ))) / (N / 2) ^ 2 := by
        field_simp [hN_pos.ne']
      rw [hrew, div_lt_one (by positivity)]
      have hM_lt : C₁₀ * (2 * 65536 * (M : ℝ)) ≤ C₁₀ * (2 * 65536 * ((M : ℝ) + 1)) := by
        nlinarith [hC₁₀_pos]
      linarith
    exact hle2.trans_lt hlt1
  have hm1 := hmult1 (p₀ + d)
  have hm2 := hmult1 p₀
  by_contra hne_mult
  have hnorm_one : ‖a p₀‖ = 1 := by
    have hcases : (X'.mult (p₀ + d) = 1 ∧ X'.mult p₀ = 0) ∨
        (X'.mult (p₀ + d) = 0 ∧ X'.mult p₀ = 1) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [a, h1, h2]
  linarith

/-! ## Step 3: Pullback under rigid motion, 4-coset decomposition of `P4 / D4`, & Global Rigidity -/

private noncomputable def pullbackRigid (t : E4) (U : E4 ≃ₗᵢ[ℝ] E4)
    (X : CountingConfig) : CountingConfig where
  mult v := X.mult (t + U v)
  locallyFinite R := by
    have hfin := X.locallyFinite (‖t‖ + max R 0 + 1)
    have himg := hfin.image (fun x : E4 => U.symm (x - t))
    refine himg.subset fun v hv => ?_
    refine ⟨t + U v, ⟨?_, hv.2⟩, by simp⟩
    have hv1 := hv.1
    rw [Metric.mem_ball, dist_zero_right] at hv1 ⊢
    have hvR : ‖v‖ < max R 0 + 1 := lt_of_lt_of_le hv1 (by linarith [le_max_left R 0])
    calc ‖t + U v‖ ≤ ‖t‖ + ‖U v‖ := norm_add_le _ _
      _ = ‖t‖ + ‖v‖ := by rw [U.norm_map]
      _ < ‖t‖ + max R 0 + 1 := by linarith

private lemma countInClosedBall_pullbackRigid (t : E4) (U : E4 ≃ₗᵢ[ℝ] E4)
    (X : CountingConfig) (c : E4) (r : ℝ) :
    (pullbackRigid t U X).countInClosedBall c r = X.countInClosedBall (t + U c) r := by
  classical
  unfold CountingConfig.countInClosedBall
  refine Finset.sum_bij (fun v _ => t + U v) ?_ ?_ ?_ ?_
  · intro v hv
    rw [Set.Finite.mem_toFinset] at hv ⊢
    refine ⟨?_, hv.2⟩
    have hv1 := hv.1
    rw [Metric.mem_closedBall, dist_eq_norm] at hv1 ⊢
    rw [add_sub_add_left_eq_sub, ← map_sub, U.norm_map]
    exact hv1
  · intro v₁ _ v₂ _ h
    exact U.injective (add_left_cancel h)
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    refine ⟨U.symm (x - t), ?_, by simp⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, ?_⟩
    · have hx1 := hx.1
      rw [Metric.mem_closedBall, dist_eq_norm] at hx1 ⊢
      have h1 : U.symm (x - t) - c = U.symm (x - (t + U c)) := by
        apply U.injective
        simp [map_sub, map_add]
        abel
      rw [h1, U.symm.norm_map]
      exact hx1
    · change X.mult (t + U (U.symm (x - t))) ≠ 0
      simp [hx.2]
  · intro _ _
    rfl

private lemma isTranslationBounded_pullbackRigid (t : E4) (U : E4 ≃ₗᵢ[ℝ] E4)
    (X : CountingConfig) (htb : X.IsTranslationBounded) :
    (pullbackRigid t U X).IsTranslationBounded := by
  rcases htb with ⟨M, hM⟩
  exact ⟨M, fun c => (countInClosedBall_pullbackRigid t U X c 1).le.trans (hM (t + U c))⟩

private lemma hasUnitFourierGap_pullbackRigid (t : E4) (U : E4 ≃ₗᵢ[ℝ] E4)
    (X : CountingConfig) (hgap : X.HasUnitFourierGap) :
    (pullbackRigid t U X).HasUnitFourierGap := by
  intro ψ hψ_supp
  have hcs_ψ : HasCompactSupport (ψ : E4 → ℂ) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) 1) (isClosed_tsupport _)
      (hψ_supp.trans Metric.ball_subset_closedBall)
  let F_Ψ : E4 → ℂ := fun ξ => (𝐞 ⟪t, ξ⟫ : ℂ) * ψ (U.symm ξ)
  have hsupp_comp : Function.support (fun ξ : E4 => ψ (U.symm ξ)) ⊆
      U '' tsupport (ψ : E4 → ℂ) := by
    intro ξ hξ
    exact ⟨U.symm ξ, subset_tsupport _ (Function.mem_support.mpr hξ), U.apply_symm_apply ξ⟩
  have hclosed_img : IsClosed (U '' tsupport (ψ : E4 → ℂ)) :=
    (hcs_ψ.image U.continuous).isClosed
  have htsupp_comp : tsupport (fun ξ : E4 => ψ (U.symm ξ)) ⊆ Metric.ball (0 : E4) 1 := by
    refine (closure_minimal hsupp_comp hclosed_img).trans ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw_ball := hψ_supp hw
    rw [Metric.mem_ball, dist_zero_right] at hw_ball ⊢
    rwa [U.norm_map]
  have hcs_comp : HasCompactSupport (fun ξ : E4 => ψ (U.symm ξ)) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) 1) (isClosed_tsupport _)
      (htsupp_comp.trans Metric.ball_subset_closedBall)
  have hcs_Ψ : HasCompactSupport F_Ψ := hcs_comp.mul_left
  have hcd_Ψ : ContDiff ℝ (⊤ : ℕ∞) F_Ψ :=
    (contDiff_fourierChar_inner t).mul ((ψ.smooth (⊤ : ℕ∞)).comp U.symm.contDiff)
  let Ψ : SchwartzMap E4 ℂ := hcs_Ψ.toSchwartzMap hcd_Ψ
  have hsupp_Ψ : tsupport (Ψ : E4 → ℂ) ⊆ Metric.ball (0 : E4) 1 := by
    have hsub : tsupport (Ψ : E4 → ℂ) ⊆ tsupport (fun ξ : E4 => ψ (U.symm ξ)) :=
      tsupport_mul_subset_right (f := fun ξ : E4 => (𝐞 ⟪t, ξ⟫ : ℂ)) (g := fun ξ : E4 => ψ (U.symm ξ))
    exact hsub.trans htsupp_comp
  have h𝓕_Ψ : ∀ v : E4, 𝓕 (Ψ : E4 → ℂ) (t + U v) = 𝓕 (ψ : E4 → ℂ) v := by
    intro v
    rw [Real.fourier_eq]
    have hint_eq : ∀ ξ : E4, 𝐞 (-⟪ξ, t + U v⟫) • (Ψ : E4 → ℂ) ξ =
        (fun η : E4 => 𝐞 (-⟪η, v⟫) • (ψ : E4 → ℂ) η) (U.symm ξ) := by
      intro ξ
      simp only [Ψ, HasCompactSupport.toSchwartzMap_toFun, F_Ψ, Circle.smul_def, smul_eq_mul,
        ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
      have hexp : -⟪ξ, t + U v⟫ + ⟪t, ξ⟫ = -⟪U.symm ξ, v⟫ := by
        have hU : ⟪ξ, U v⟫ = ⟪U.symm ξ, v⟫ := by
          nth_rw 1 [← U.apply_symm_apply ξ]
          exact U.inner_map_map (U.symm ξ) v
        rw [inner_add_right, real_inner_comm t ξ, hU]
        ring
      rw [hexp]
    simp_rw [hint_eq]
    exact MeasurePreserving.integral_comp U.symm.measurePreserving
      U.symm.toHomeomorph.measurableEmbedding (fun η : E4 => 𝐞 (-⟪η, v⟫) • (ψ : E4 → ℂ) η)
  let e : E4 ≃ E4 :=
    { toFun := fun v => t + U v
      invFun := fun x => U.symm (x - t)
      left_inv := fun v => by simp
      right_inv := fun x => by simp }
  calc (∑' v : E4, ((pullbackRigid t U X).mult v : ℂ) * 𝓕 (ψ : E4 → ℂ) v)
      = ∑' v : E4, (X.mult (e v) : ℂ) * 𝓕 (Ψ : E4 → ℂ) (e v) := by
        congr 1; ext v
        change (X.mult (t + U v) : ℂ) * 𝓕 (ψ : E4 → ℂ) v =
          (X.mult (t + U v) : ℂ) * 𝓕 (Ψ : E4 → ℂ) (t + U v)
        rw [h𝓕_Ψ v]
    _ = ∑' x : E4, (X.mult x : ℂ) * 𝓕 (Ψ : E4 → ℂ) x :=
        e.tsum_eq (fun x : E4 => (X.mult x : ℂ) * 𝓕 (Ψ : E4 → ℂ) x)
    _ = ((1 / 2 : ℝ) : ℂ) * Ψ 0 := hgap Ψ hsupp_Ψ
    _ = ((1 / 2 : ℝ) : ℂ) * ψ 0 := by
        change ((1 / 2 : ℝ) : ℂ) * ((𝐞 ⟪t, (0 : E4)⟫ : ℂ) * ψ (U.symm 0)) = _
        simp

private noncomputable def cosetRep : Fin 4 → E4 :=
  ![mkE4 0 0 0 0, mkE4 1 0 0 0, mkE4 (1 / 2) (1 / 2) (1 / 2) (1 / 2),
    mkE4 (-1 / 2) (1 / 2) (1 / 2) (1 / 2)]

private lemma cosetRep_mem_P4 (j : Fin 4) : cosetRep j ∈ P4 := by
  fin_cases j
  · left
    intro i
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact ⟨0, by simp [cosetRep]⟩
    · exact ⟨0, by simp [cosetRep]⟩
    · exact ⟨0, by simp [cosetRep]⟩
    · exact ⟨0, by simp [cosetRep]⟩
    · omega
  · left
    intro i
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact ⟨1, by simp [cosetRep]⟩
    · exact ⟨0, by simp [cosetRep]⟩
    · exact ⟨0, by simp [cosetRep]⟩
    · exact ⟨0, by simp [cosetRep]⟩
    · omega
  · right
    intro i
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact ⟨0, by simp [cosetRep]⟩
    · exact ⟨0, by simp [cosetRep]⟩
    · exact ⟨0, by simp [cosetRep]⟩
    · exact ⟨0, by simp [cosetRep]⟩
    · omega
  · right
    intro i
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact ⟨-1, by simp [cosetRep]; norm_num⟩
    · exact ⟨0, by simp [cosetRep]⟩
    · exact ⟨0, by simp [cosetRep]⟩
    · exact ⟨0, by simp [cosetRep]⟩
    · omega

private lemma norm_cosetRep_le_one (j : Fin 4) : ‖cosetRep j‖ ≤ 1 := by
  have hsq : ‖cosetRep j‖ ^ 2 ≤ 1 := by
    rw [norm_sq_E4]
    fin_cases j <;> simp [cosetRep] <;> norm_num
  nlinarith [norm_nonneg (cosetRep j)]

private lemma P4_cover_cosets {p : E4} (hp : p ∈ P4) :
    ∃ j : Fin 4, p - cosetRep j ∈ D4 := by
  rcases hp with hp | hp
  · choose k hk using hp
    let S : ℤ := k 0 + k 1 + k 2 + k 3
    rcases Int.emod_two_eq_zero_or_one S with hS | hS
    · refine ⟨0, ⟨?_, ?_⟩⟩
      · intro i
        rcases i with ⟨_ | _ | _ | _ | n, hn⟩
        · exact ⟨k 0, by change (p - cosetRep 0) 0 = _; simp [cosetRep, hk 0]⟩
        · exact ⟨k 1, by change (p - cosetRep 0) 1 = _; simp [cosetRep, hk 1]⟩
        · exact ⟨k 2, by change (p - cosetRep 0) 2 = _; simp [cosetRep, hk 2]⟩
        · exact ⟨k 3, by change (p - cosetRep 0) 3 = _; simp [cosetRep, hk 3]⟩
        · omega
      · refine ⟨S / 2, ?_⟩
        rw [Fin.sum_univ_four]
        simp only [PiLp.sub_apply, cosetRep, Matrix.cons_val_zero, mkE4_0, mkE4_1, mkE4_2, mkE4_3,
          hk 0, hk 1, hk 2, hk 3, sub_zero]
        have hS2 : S = 2 * (S / 2) := by omega
        have hcast : ((S : ℤ) : ℝ) = 2 * (((S / 2 : ℤ)) : ℝ) := by exact_mod_cast hS2
        dsimp [S] at hcast
        push_cast at hcast
        linarith
    · refine ⟨1, ⟨?_, ?_⟩⟩
      · intro i
        rcases i with ⟨_ | _ | _ | _ | n, hn⟩
        · exact ⟨k 0 - 1, by change (p - cosetRep 1) 0 = _; simp [cosetRep, hk 0]⟩
        · exact ⟨k 1, by change (p - cosetRep 1) 1 = _; simp [cosetRep, hk 1]⟩
        · exact ⟨k 2, by change (p - cosetRep 1) 2 = _; simp [cosetRep, hk 2]⟩
        · exact ⟨k 3, by change (p - cosetRep 1) 3 = _; simp [cosetRep, hk 3]⟩
        · omega
      · refine ⟨(S - 1) / 2, ?_⟩
        rw [Fin.sum_univ_four]
        simp only [PiLp.sub_apply, cosetRep, Matrix.cons_val_one, Matrix.cons_val_zero,
          mkE4_0, mkE4_1, mkE4_2, mkE4_3, hk 0, hk 1, hk 2, hk 3, sub_zero]
        have hS2 : S - 1 = 2 * ((S - 1) / 2) := by omega
        have hcast : (((S - 1 : ℤ)) : ℝ) = 2 * ((((S - 1) / 2 : ℤ)) : ℝ) := by exact_mod_cast hS2
        dsimp [S] at hcast
        push_cast at hcast
        linarith
  · choose k hk using hp
    let S : ℤ := k 0 + k 1 + k 2 + k 3
    rcases Int.emod_two_eq_zero_or_one S with hS | hS
    · refine ⟨2, ⟨?_, ?_⟩⟩
      · intro i
        rcases i with ⟨_ | _ | _ | _ | n, hn⟩
        · exact ⟨k 0, by change (p - cosetRep 2) 0 = _; simp [cosetRep, hk 0]⟩
        · exact ⟨k 1, by change (p - cosetRep 2) 1 = _; simp [cosetRep, hk 1]⟩
        · exact ⟨k 2, by change (p - cosetRep 2) 2 = _; simp [cosetRep, hk 2]⟩
        · exact ⟨k 3, by change (p - cosetRep 2) 3 = _; simp [cosetRep, hk 3]⟩
        · omega
      · refine ⟨S / 2, ?_⟩
        rw [Fin.sum_univ_four]
        change (p - cosetRep 2) 0 + (p - cosetRep 2) 1 + (p - cosetRep 2) 2 +
            (p - cosetRep 2) 3 = 2 * (((S / 2 : ℤ)) : ℝ)
        simp only [PiLp.sub_apply, cosetRep, hk 0, hk 1, hk 2, hk 3]
        change ((k 0 : ℝ) + 1 / 2 - 1 / 2) + ((k 1 : ℝ) + 1 / 2 - 1 / 2) +
            ((k 2 : ℝ) + 1 / 2 - 1 / 2) + ((k 3 : ℝ) + 1 / 2 - 1 / 2) = _
        have hS2 : S = 2 * (S / 2) := by omega
        have hcast : ((S : ℤ) : ℝ) = 2 * (((S / 2 : ℤ)) : ℝ) := by exact_mod_cast hS2
        dsimp [S] at hcast
        push_cast at hcast
        linarith
    · refine ⟨3, ⟨?_, ?_⟩⟩
      · intro i
        rcases i with ⟨_ | _ | _ | _ | n, hn⟩
        · exact ⟨k 0 + 1, by
            change (p - cosetRep 3) 0 = _
            have hc : cosetRep 3 0 = -1 / 2 := by simp [cosetRep]
            rw [PiLp.sub_apply, hk 0, hc]
            push_cast; ring⟩
        · exact ⟨k 1, by
            change (p - cosetRep 3) 1 = _
            have hc : cosetRep 3 1 = 1 / 2 := by simp [cosetRep]
            rw [PiLp.sub_apply, hk 1, hc]; ring⟩
        · exact ⟨k 2, by
            change (p - cosetRep 3) 2 = _
            have hc : cosetRep 3 2 = 1 / 2 := by simp [cosetRep]
            rw [PiLp.sub_apply, hk 2, hc]; ring⟩
        · exact ⟨k 3, by
            change (p - cosetRep 3) 3 = _
            have hc : cosetRep 3 3 = 1 / 2 := by simp [cosetRep]
            rw [PiLp.sub_apply, hk 3, hc]; ring⟩
        · omega
      · refine ⟨(S + 1) / 2, ?_⟩
        rw [Fin.sum_univ_four]
        have hc0 : cosetRep 3 0 = -1 / 2 := by simp [cosetRep]
        have hc1 : cosetRep 3 1 = 1 / 2 := by simp [cosetRep]
        have hc2 : cosetRep 3 2 = 1 / 2 := by simp [cosetRep]
        have hc3 : cosetRep 3 3 = 1 / 2 := by simp [cosetRep]
        simp only [PiLp.sub_apply, hk 0, hk 1, hk 2, hk 3, hc0, hc1, hc2, hc3]
        have hS2 : S + 1 = 2 * ((S + 1) / 2) := by omega
        have hcast : (((S + 1 : ℤ)) : ℝ) = 2 * ((((S + 1) / 2 : ℤ)) : ℝ) := by exact_mod_cast hS2
        dsimp [S] at hcast
        push_cast at hcast
        linarith

private lemma not_int_half {r : ℝ} (hr : r = 1 / 2 ∨ r = -1 / 2) :
    ¬ ∃ k : ℤ, r = (k : ℝ) := by
  rintro ⟨k, hk⟩
  rcases hr with rfl | rfl
  · have h2z : (1 : ℤ) = 2 * k := by exact_mod_cast (show (1 : ℝ) = ((2 * k : ℤ) : ℝ) by push_cast; linarith)
    omega
  · have h2z : (-1 : ℤ) = 2 * k := by exact_mod_cast (show (-1 : ℝ) = ((2 * k : ℤ) : ℝ) by push_cast; linarith)
    omega

private lemma not_even_pm_one {r : ℝ} (hr : r = 1 ∨ r = -1) :
    ¬ ∃ m : ℤ, r = 2 * (m : ℝ) := by
  rintro ⟨m, hm⟩
  rcases hr with rfl | rfl
  · have h2z : (1 : ℤ) = 2 * m := by exact_mod_cast (show (1 : ℝ) = ((2 * m : ℤ) : ℝ) by push_cast; linarith)
    omega
  · have h2z : (-1 : ℤ) = 2 * m := by exact_mod_cast (show (-1 : ℝ) = ((2 * m : ℤ) : ℝ) by push_cast; linarith)
    omega

private lemma cosetRep_sub_mem_D4_iff (j₁ j₂ : Fin 4) :
    cosetRep j₁ - cosetRep j₂ ∈ D4 → j₁ = j₂ := by
  intro hmem
  fin_cases j₁ <;> fin_cases j₂
  · rfl
  · exfalso
    refine not_even_pm_one (r := ∑ i : Fin 4, (cosetRep 0 - cosetRep 1) i) ?_ hmem.2
    right; rw [Fin.sum_univ_four]; simp [cosetRep]
  · exfalso
    refine not_int_half (r := (cosetRep 0 - cosetRep 2) 1) ?_ (hmem.1 1)
    right; simp [cosetRep]; norm_num
  · exfalso
    refine not_int_half (r := (cosetRep 0 - cosetRep 3) 1) ?_ (hmem.1 1)
    right; simp [cosetRep]; norm_num
  · exfalso
    refine not_even_pm_one (r := ∑ i : Fin 4, (cosetRep 1 - cosetRep 0) i) ?_ hmem.2
    left; rw [Fin.sum_univ_four]; simp [cosetRep]
  · rfl
  · exfalso
    refine not_int_half (r := (cosetRep 1 - cosetRep 2) 1) ?_ (hmem.1 1)
    right; simp [cosetRep]; norm_num
  · exfalso
    refine not_int_half (r := (cosetRep 1 - cosetRep 3) 1) ?_ (hmem.1 1)
    right; simp [cosetRep]; norm_num
  · exfalso
    refine not_int_half (r := (cosetRep 2 - cosetRep 0) 1) ?_ (hmem.1 1)
    left; simp [cosetRep]
  · exfalso
    refine not_int_half (r := (cosetRep 2 - cosetRep 1) 1) ?_ (hmem.1 1)
    left; simp [cosetRep]
  · rfl
  · exfalso
    refine not_even_pm_one (r := ∑ i : Fin 4, (cosetRep 2 - cosetRep 3) i) ?_ hmem.2
    left; rw [Fin.sum_univ_four]; simp [cosetRep]; norm_num
  · exfalso
    refine not_int_half (r := (cosetRep 3 - cosetRep 0) 1) ?_ (hmem.1 1)
    left; simp [cosetRep]
  · exfalso
    refine not_int_half (r := (cosetRep 3 - cosetRep 1) 1) ?_ (hmem.1 1)
    left; simp [cosetRep]
  · exfalso
    refine not_even_pm_one (r := ∑ i : Fin 4, (cosetRep 3 - cosetRep 2) i) ?_ hmem.2
    right; rw [Fin.sum_univ_four]; simp [cosetRep]; norm_num
  · rfl

private lemma cosetRep_disjoint {j₁ j₂ : Fin 4} {p : E4}
    (h₁ : p - cosetRep j₁ ∈ D4) (h₂ : p - cosetRep j₂ ∈ D4) : j₁ = j₂ := by
  have hsub : cosetRep j₁ - cosetRep j₂ ∈ D4 := by
    have h := D4_sub_mem h₂ h₁
    have heq : (p - cosetRep j₂) - (p - cosetRep j₁) = cosetRep j₁ - cosetRep j₂ := by abel
    rwa [heq] at h
  exact cosetRep_sub_mem_D4_iff j₁ j₂ hsub

private lemma norm_eq_one_of_sq {u : E4} (h : ‖u‖ ^ 2 = 1) : ‖u‖ = 1 := by
  have h0 : 0 ≤ ‖u‖ := norm_nonneg u
  nlinarith

private lemma exists_unit_bridge_lt {j₀ j₁ : Fin 4} (hlt : j₀ < j₁) :
    ∃ u : E4, ‖u‖ = 1 ∧ u - (cosetRep j₁ - cosetRep j₀) ∈ D4 := by
  fin_cases j₀ <;> fin_cases j₁ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hlt ⊢ <;>
    try (exfalso; revert hlt; decide)
  · refine ⟨cosetRep 1 - cosetRep 0, norm_eq_one_of_sq ?_, ?_⟩
    · rw [norm_sq_E4]; simp [cosetRep]
    · rw [sub_self]; exact zero_mem_D4
  · refine ⟨cosetRep 2 - cosetRep 0, norm_eq_one_of_sq ?_, ?_⟩
    · rw [norm_sq_E4]; simp [cosetRep]; norm_num
    · rw [sub_self]; exact zero_mem_D4
  · refine ⟨cosetRep 3 - cosetRep 0, norm_eq_one_of_sq ?_, ?_⟩
    · rw [norm_sq_E4]; simp [cosetRep]; norm_num
    · rw [sub_self]; exact zero_mem_D4
  · refine ⟨cosetRep 2 - cosetRep 1, norm_eq_one_of_sq ?_, ?_⟩
    · rw [norm_sq_E4]; simp [cosetRep]; norm_num
    · rw [sub_self]; exact zero_mem_D4
  · let u : E4 := mkE4 (1 / 2) (1 / 2) (1 / 2) (1 / 2)
    refine ⟨u, norm_eq_one_of_sq ?_, ?_⟩
    · rw [norm_sq_E4]; simp [u]; norm_num
    · refine ⟨?_, ?_⟩
      · intro i
        fin_cases i
        · exact ⟨2, by simp [u, cosetRep]; norm_num⟩
        · exact ⟨0, by simp [u, cosetRep]⟩
        · exact ⟨0, by simp [u, cosetRep]⟩
        · exact ⟨0, by simp [u, cosetRep]⟩
      · refine ⟨1, ?_⟩
        rw [Fin.sum_univ_four]
        simp [u, cosetRep]; norm_num
  · refine ⟨cosetRep 3 - cosetRep 2, norm_eq_one_of_sq ?_, ?_⟩
    · rw [norm_sq_E4]; simp [cosetRep]; norm_num
    · rw [sub_self]; exact zero_mem_D4

private lemma exists_unit_bridge {j₀ j₁ : Fin 4} (hne : j₀ ≠ j₁) :
    ∃ u : E4, ‖u‖ = 1 ∧ u - (cosetRep j₁ - cosetRep j₀) ∈ D4 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact exists_unit_bridge_lt hlt
  · obtain ⟨u, hu_norm, hu_D4⟩ := exists_unit_bridge_lt hgt
    refine ⟨-u, by rw [norm_neg]; exact hu_norm, ?_⟩
    have hneg : -u - (cosetRep j₁ - cosetRep j₀) = -(u - (cosetRep j₀ - cosetRep j₁)) := by abel
    rw [hneg]
    exact D4_neg_mem hu_D4

/-- **Section 4 (Global exact-gap rigidity).** -/
theorem theorem_2_global_integral_proof
    (hG : InputG) (hAC : InputAC)
    (X : CountingConfig)
    (htb : X.IsTranslationBounded)
    (hgap : X.HasUnitFourierGap)
    (hcond : SatisfiesCond1On X Set.univ) :
    X.IsRigidCopyOfD4 := by
  classical
  have hmult1 : ∀ x : E4, X.mult x ≤ 1 := fun x => hcond.1 x trivial
  let Y : Set E4 := X.support
  have hY : IsLocallyFiniteSet Y := fun R =>
    (X.locallyFinite R).subset fun x hx => ⟨hx.2, hx.1⟩
  have hXeq : CountingConfig.ofSet Y hY = X := by
    refine CountingConfig.ext_mult fun x => ?_
    change (if x ∈ Y then 1 else 0) = X.mult x
    by_cases hx : x ∈ Y
    · have hne : X.mult x ≠ 0 := hx
      have hle := hmult1 x
      simp [hx]
      omega
    · have h0 : X.mult x = 0 := Classical.not_not.mp hx
      simp [hx, h0]
  have hcondY : SatisfiesCond1Set Y :=
    fun p hp q hq hpq => hcond.2 p trivial q trivial hp hq hpq
  have hdens : X.HasDensity (1 / 2) := density_half_of_unit_gap X htb hgap
  have hdensY : (CountingConfig.ofSet Y hY).HasDensity (1 / 2) := by
    rwa [hXeq]
  have hpair_le : ∀ R : ℝ, X.orderedUnitPairCount R ≤ X.orderedPairCountLe R 1 := by
    intro R
    unfold CountingConfig.orderedUnitPairCount CountingConfig.orderedPairCountLe
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases h1 : ‖x - y‖ = 1
    · have hle1 : ‖x - y‖ ≤ 1 := h1.le
      have hxy : x ≠ y := by
        intro heq
        rw [heq, sub_self, norm_zero] at h1
        norm_num at h1
      simp [h1, hle1, hxy]
    · simp [h1]
  have hlow_le_up : X.lowerUnitPairDensity ≤ X.upperPairDensityLe 1 := by
    have hmono : ∀ᶠ R : ℝ in atTop,
        ENNReal.ofReal ((X.orderedUnitPairCount R : ℝ) / (X.countInBall R : ℝ)) ≤
        ENNReal.ofReal ((X.orderedPairCountLe R 1 : ℝ) / (X.countInBall R : ℝ)) :=
      Eventually.of_forall fun R => ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hpair_le R)) (Nat.cast_nonneg _))
    exact (Filter.liminf_le_liminf hmono).trans Filter.liminf_le_limsup
  have hlies : LiesOnRigidCopy Y P4 := by
    rcases grid_or_many_unit_pairs_proof hG Y hY hdensY hcondY with hgrid | hmany
    · exact hgrid
    · exfalso
      rw [hXeq] at hmany
      have hbound := hlow_le_up.trans (hAC.unit_pair_bound X htb hgap)
      have hlt := hmany.trans_le hbound
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt.le
      rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at hreal
      norm_num at hreal
  rcases hlies with ⟨t, U, hY_sub⟩
  let X' : CountingConfig := pullbackRigid t U X
  have htb' : X'.IsTranslationBounded := isTranslationBounded_pullbackRigid t U X htb
  have hgap' : X'.HasUnitFourierGap := hasUnitFourierGap_pullbackRigid t U X hgap
  have hdens' : X'.HasDensity (1 / 2) := density_half_of_unit_gap X' htb' hgap'
  have hmult1' : ∀ v : E4, X'.mult v ≤ 1 := fun v => hmult1 (t + U v)
  have hsuppP4 : X'.support ⊆ P4 := by
    intro v hv
    have hmemY : t + U v ∈ Y := hv
    rcases hY_sub hmemY with ⟨p, hp, heq⟩
    have hvp : p = v := U.injective (add_left_cancel heq)
    rwa [← hvp]
  have hper : ∀ d ∈ D4, ∀ p₀ ∈ P4, X'.mult (p₀ + d) = X'.mult p₀ :=
    periodic_D4_of_P4_unit_gap X' htb' hgap' hsuppP4 hmult1'
  let m : Fin 4 → ℕ := fun j => X'.mult (cosetRep j)
  have hm_le1 : ∀ j : Fin 4, m j ≤ 1 := fun j => hmult1' (cosetRep j)
  have hmult_coset : ∀ (j : Fin 4) (v : E4), v - cosetRep j ∈ D4 → X'.mult v = m j := by
    intro j v hv
    have hv_eq : v = cosetRep j + (v - cosetRep j) := by abel
    rw [hv_eq]
    exact hper (v - cosetRep j) hv (cosetRep j) (cosetRep_mem_P4 j)
  have hex_one : ∃ j₀ : Fin 4, m j₀ = 1 := by
    by_contra hall0
    push_neg at hall0
    have hm0 : ∀ j : Fin 4, m j = 0 := by
      intro j
      have h1 := hm_le1 j
      have hne1 := hall0 j
      omega
    have hX'0 : ∀ v : E4, X'.mult v = 0 := by
      intro v
      by_cases hvP4 : v ∈ P4
      · obtain ⟨j, hj⟩ := P4_cover_cosets hvP4
        rw [hmult_coset j v hj, hm0 j]
      · by_contra hne
        exact hvP4 (hsuppP4 hne)
    have hcnt0 : ∀ R : ℝ, X'.countInBall R = 0 := by
      intro R
      unfold CountingConfig.countInBall
      exact Finset.sum_eq_zero fun v _ => hX'0 v
    have hdens0 : Tendsto (fun R : ℝ =>
        (X'.countInBall R : ℝ) / volume.real (Metric.ball (0 : E4) R)) atTop (𝓝 0) := by
      simp_rw [hcnt0, Nat.cast_zero, zero_div]
      exact tendsto_const_nhds
    have heq0 : (0 : ℝ) = 1 / 2 := tendsto_nhds_unique hdens0 hdens'
    norm_num at heq0
  obtain ⟨j₀, hj₀⟩ := hex_one
  have huniq : ∀ j₁ : Fin 4, m j₁ = 1 → j₁ = j₀ := by
    intro j₁ hj₁
    by_contra hne_j
    obtain ⟨u, hu_norm, hu_D4⟩ := exists_unit_bridge (Ne.symm hne_j)
    have hbridge_fwd : ∀ x : E4, x - cosetRep j₀ ∈ D4 → (x + u) - cosetRep j₁ ∈ D4 := by
      intro x hx
      have heq : (x + u) - cosetRep j₁ = (x - cosetRep j₀) + (u - (cosetRep j₁ - cosetRep j₀)) := by
        abel
      rw [heq]
      exact D4_add_mem hx hu_D4
    have hbridge_bwd : ∀ y : E4, y - cosetRep j₁ ∈ D4 → (y - u) - cosetRep j₀ ∈ D4 := by
      intro y hy
      have heq : (y - u) - cosetRep j₀ = (y - cosetRep j₁) - (u - (cosetRep j₁ - cosetRep j₀)) := by
        abel
      rw [heq]
      exact D4_sub_mem hy hu_D4
    have hcount_card : ∀ r : ℝ, X'.countInBall r = ((X'.locallyFinite r).toFinset).card := by
      intro r
      unfold CountingConfig.countInBall
      have h1 : ∀ v ∈ (X'.locallyFinite r).toFinset, X'.mult v = 1 := by
        intro v hv
        have hne0 := ((X'.locallyFinite r).mem_toFinset.mp hv).2
        have hle := hmult1' v
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    have hpair_lower : ∀ R : ℝ, 4 < R →
        (1 / 2 : ℝ) * (X'.countInBall (R - 3) : ℝ) ≤ (X'.orderedPairCountLe R 1 : ℝ) := by
      intro R hR4
      let SR := (X'.locallyFinite R).toFinset
      let SR1 := (X'.locallyFinite (R - 1)).toFinset
      let SR3 := (X'.locallyFinite (R - 3)).toFinset
      let A₀ : Finset E4 := {x ∈ SR1 | x - cosetRep j₀ ∈ D4}
      let A₁ : Finset E4 := {x ∈ SR1 | x - cosetRep j₁ ∈ D4}
      have hA_disj : Disjoint A₀ A₁ := by
        rw [Finset.disjoint_left]
        intro x hx₀ hx₁
        rw [Finset.mem_filter] at hx₀ hx₁
        exact hne_j (cosetRep_disjoint hx₁.2 hx₀.2)
      have hA_sub : A₀ ∪ A₁ ⊆ SR := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx₀ | hx₁
        · have hm := (X'.locallyFinite (R - 1)).mem_toFinset.mp (Finset.mem_filter.mp hx₀).1
          exact (X'.locallyFinite R).mem_toFinset.mpr
            ⟨Metric.ball_subset_ball (by linarith) hm.1, hm.2⟩
        · have hm := (X'.locallyFinite (R - 1)).mem_toFinset.mp (Finset.mem_filter.mp hx₁).1
          exact (X'.locallyFinite R).mem_toFinset.mpr
            ⟨Metric.ball_subset_ball (by linarith) hm.1, hm.2⟩
      let innerSum : E4 → ℕ := fun x =>
        ∑ y ∈ SR, if ‖x - y‖ ≤ 1 then
          (if x = y then X'.mult x * (X'.mult x - 1) else X'.mult x * X'.mult y)
        else 0
      have hinner_ge1 : ∀ x ∈ A₀ ∪ A₁, 1 ≤ innerSum x := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx₀ | hx₁
        · rw [Finset.mem_filter] at hx₀
          have hx_mem := (X'.locallyFinite (R - 1)).mem_toFinset.mp hx₀.1
          let y : E4 := x + u
          have hy_D4 : y - cosetRep j₁ ∈ D4 := hbridge_fwd x hx₀.2
          have hy_mult : X'.mult y = 1 := by rw [hmult_coset j₁ y hy_D4, hj₁]
          have hx_mult : X'.mult x = 1 := by rw [hmult_coset j₀ x hx₀.2, hj₀]
          have hy_SR : y ∈ SR := by
            rw [Set.Finite.mem_toFinset]
            refine ⟨?_, by omega⟩
            have hx1 := hx_mem.1
            rw [Metric.mem_ball, dist_zero_right] at hx1 ⊢
            calc ‖x + u‖ ≤ ‖x‖ + ‖u‖ := norm_add_le x u
              _ < (R - 1) + 1 := by linarith [hx1, hu_norm]
              _ = R := by ring
          have hxy_norm : ‖x - y‖ = 1 := by
            have hsub : x - y = -u := by dsimp [y]; abel
            rw [hsub, norm_neg, hu_norm]
          have hxy_ne : x ≠ y := by
            intro heq
            rw [heq, sub_self, norm_zero] at hxy_norm
            norm_num at hxy_norm
          have hsingle : 1 ≤ (if ‖x - y‖ ≤ 1 then
              (if x = y then X'.mult x * (X'.mult x - 1) else X'.mult x * X'.mult y) else 0) := by
            simp [hxy_norm.le, hxy_ne, hx_mult, hy_mult]
          exact hsingle.trans (Finset.single_le_sum
            (f := fun y => if ‖x - y‖ ≤ 1 then
              (if x = y then X'.mult x * (X'.mult x - 1) else X'.mult x * X'.mult y) else 0)
            (fun _ _ => Nat.zero_le _) hy_SR)
        · rw [Finset.mem_filter] at hx₁
          have hx_mem := (X'.locallyFinite (R - 1)).mem_toFinset.mp hx₁.1
          let y : E4 := x - u
          have hy_D4 : y - cosetRep j₀ ∈ D4 := hbridge_bwd x hx₁.2
          have hy_mult : X'.mult y = 1 := by rw [hmult_coset j₀ y hy_D4, hj₀]
          have hx_mult : X'.mult x = 1 := by rw [hmult_coset j₁ x hx₁.2, hj₁]
          have hy_SR : y ∈ SR := by
            rw [Set.Finite.mem_toFinset]
            refine ⟨?_, by omega⟩
            have hx1 := hx_mem.1
            rw [Metric.mem_ball, dist_zero_right] at hx1 ⊢
            calc ‖x - u‖ ≤ ‖x‖ + ‖u‖ := norm_sub_le x u
              _ < (R - 1) + 1 := by linarith [hx1, hu_norm]
              _ = R := by ring
          have hxy_norm : ‖x - y‖ = 1 := by
            have hsub : x - y = u := by dsimp [y]; abel
            rw [hsub, hu_norm]
          have hxy_ne : x ≠ y := by
            intro heq
            rw [heq, sub_self, norm_zero] at hxy_norm
            norm_num at hxy_norm
          have hsingle : 1 ≤ (if ‖x - y‖ ≤ 1 then
              (if x = y then X'.mult x * (X'.mult x - 1) else X'.mult x * X'.mult y) else 0) := by
            simp [hxy_norm.le, hxy_ne, hx_mult, hy_mult]
          exact hsingle.trans (Finset.single_le_sum
            (f := fun y => if ‖x - y‖ ≤ 1 then
              (if x = y then X'.mult x * (X'.mult x - 1) else X'.mult x * X'.mult y) else 0)
            (fun _ _ => Nat.zero_le _) hy_SR)
      have hpair_ge_A : A₀.card + A₁.card ≤ X'.orderedPairCountLe R 1 := by
        calc A₀.card + A₁.card
            = (A₀ ∪ A₁).card := (Finset.card_union_of_disjoint hA_disj).symm
          _ = ∑ _x ∈ A₀ ∪ A₁, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ x ∈ A₀ ∪ A₁, innerSum x := Finset.sum_le_sum hinner_ge1
          _ ≤ ∑ x ∈ SR, innerSum x :=
              Finset.sum_le_sum_of_subset_of_nonneg hA_sub (fun _ _ _ => Nat.zero_le _)
          _ = X'.orderedPairCountLe R 1 := rfl
      let B_fib : Fin 4 → Finset E4 := fun l => {z ∈ SR3 | z - cosetRep l ∈ D4}
      have hSR3_sub : SR3 ⊆ Finset.univ.biUnion B_fib := by
        intro z hz
        have hz_mem := (X'.locallyFinite (R - 3)).mem_toFinset.mp hz
        obtain ⟨l, hl⟩ := P4_cover_cosets (hsuppP4 hz_mem.2)
        exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, Finset.mem_filter.mpr ⟨hz, hl⟩⟩
      have hSR3_card : SR3.card ≤ ∑ l : Fin 4, (B_fib l).card :=
        (Finset.card_le_card hSR3_sub).trans Finset.card_biUnion_le
      have hB_le_A : ∀ (l i : Fin 4), m i = 1 →
          (B_fib l).card ≤ ({x ∈ SR1 | x - cosetRep i ∈ D4} : Finset E4).card := by
        intro l i hmi
        refine Finset.card_le_card_of_injOn (fun z : E4 => z + (cosetRep i - cosetRep l)) ?_ ?_
        · intro z hz
          rw [Finset.coe_filter, Set.mem_setOf_eq] at hz
          rw [Finset.coe_filter, Set.mem_setOf_eq]
          have hz_mem := (X'.locallyFinite (R - 3)).mem_toFinset.mp hz.1
          have hshift_D4 : (z + (cosetRep i - cosetRep l)) - cosetRep i ∈ D4 := by
            have heq : (z + (cosetRep i - cosetRep l)) - cosetRep i = z - cosetRep l := by abel
            rw [heq]
            exact hz.2
          have hmult_i : X'.mult (z + (cosetRep i - cosetRep l)) = 1 := by
            rw [hmult_coset i _ hshift_D4, hmi]
          refine ⟨(X'.locallyFinite (R - 1)).mem_toFinset.mpr ⟨?_, by rw [hmult_i]; exact one_ne_zero⟩, hshift_D4⟩
          have hz1 := hz_mem.1
          rw [Metric.mem_ball, dist_zero_right] at hz1 ⊢
          calc ‖z + (cosetRep i - cosetRep l)‖
              ≤ ‖z‖ + ‖cosetRep i - cosetRep l‖ := norm_add_le _ _
            _ ≤ ‖z‖ + (‖cosetRep i‖ + ‖cosetRep l‖) := by
                linarith [norm_sub_le (cosetRep i) (cosetRep l)]
            _ < (R - 3) + (1 + 1) := by
                linarith [hz1, norm_cosetRep_le_one i, norm_cosetRep_le_one l]
            _ = R - 1 := by ring
        · intro z₁ _ z₂ _ h
          exact add_right_cancel h
      have hSR3_le_4A0 : X'.countInBall (R - 3) ≤ 4 * A₀.card := by
        rw [hcount_card (R - 3)]
        calc SR3.card ≤ ∑ l : Fin 4, (B_fib l).card := hSR3_card
          _ ≤ ∑ _l : Fin 4, A₀.card := Finset.sum_le_sum fun l _ => hB_le_A l j₀ hj₀
          _ = 4 * A₀.card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      have hSR3_le_4A1 : X'.countInBall (R - 3) ≤ 4 * A₁.card := by
        rw [hcount_card (R - 3)]
        calc SR3.card ≤ ∑ l : Fin 4, (B_fib l).card := hSR3_card
          _ ≤ ∑ _l : Fin 4, A₁.card := Finset.sum_le_sum fun l _ => hB_le_A l j₁ hj₁
          _ = 4 * A₁.card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      have hnat : 2 * X'.countInBall (R - 3) ≤ 4 * X'.orderedPairCountLe R 1 := by
        omega
      have hreal : (2 : ℝ) * (X'.countInBall (R - 3) : ℝ) ≤
          4 * (X'.orderedPairCountLe R 1 : ℝ) := by
        exact_mod_cast hnat
      linarith
    obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hdens' (1 / 100) (by norm_num)
    let R_start : ℝ := max (max R₁ 4 + 4) 3000
    have hev : ∀ᶠ R : ℝ in atTop,
        ENNReal.ofReal (45 / 100 : ℝ) ≤
          ENNReal.ofReal ((X'.orderedPairCountLe R 1 : ℝ) / (X'.countInBall R : ℝ)) := by
      refine eventually_atTop.mpr ⟨R_start, fun R hR => ENNReal.ofReal_le_ofReal ?_⟩
      have hR_ge_3000 : 3000 ≤ R := le_trans (le_max_right _ _) hR
      have hR_ge_R1_4 : max R₁ 4 + 4 ≤ R := le_trans (le_max_left _ _) hR
      have hR4 : 4 < R := by linarith [le_max_right R₁ 4]
      have hRm3_ge_R1 : R₁ ≤ R - 3 := by linarith [le_max_left R₁ 4]
      have hR_ge_R1 : R₁ ≤ R := by linarith [le_max_left R₁ 4]
      have hd_Rm3 := hR₁ (R - 3) hRm3_ge_R1
      have hd_R := hR₁ R hR_ge_R1
      rw [Real.dist_eq, abs_lt] at hd_Rm3 hd_R
      have hvol_R_pos : 0 < volume.real (Metric.ball (0 : E4) R) := by
        rw [volume_ball_E4 R (by linarith)]; positivity
      have hvol_Rm3_pos : 0 < volume.real (Metric.ball (0 : E4) (R - 3)) := by
        have hRm3_pos : 0 < R - 3 := by linarith
        rw [volume_ball_E4 (R - 3) hRm3_pos.le]; positivity
      have hcnt_Rm3_gt : (49 / 100) * volume.real (Metric.ball (0 : E4) (R - 3)) <
          (X'.countInBall (R - 3) : ℝ) := by
        have h1 : (49 / 100 : ℝ) <
            (X'.countInBall (R - 3) : ℝ) / volume.real (Metric.ball (0 : E4) (R - 3)) := by
          linarith [hd_Rm3.1]
        rwa [lt_div_iff₀ hvol_Rm3_pos] at h1
      have hcnt_R_lt : (X'.countInBall R : ℝ) <
          (51 / 100) * volume.real (Metric.ball (0 : E4) R) := by
        have h1 : (X'.countInBall R : ℝ) / volume.real (Metric.ball (0 : E4) R) < 51 / 100 := by
          linarith [hd_R.2]
        rwa [div_lt_iff₀ hvol_R_pos] at h1
      have hcnt_R_pos : 0 < (X'.countInBall R : ℝ) := by
        have h1 : (49 / 100 : ℝ) <
            (X'.countInBall R : ℝ) / volume.real (Metric.ball (0 : E4) R) := by
          linarith [hd_R.1]
        rw [lt_div_iff₀ hvol_R_pos] at h1
        linarith [mul_pos (by norm_num : (0 : ℝ) < 49 / 100) hvol_R_pos]
      have hvol_ratio : (249 / 250 : ℝ) * volume.real (Metric.ball (0 : E4) R) ≤
          volume.real (Metric.ball (0 : E4) (R - 3)) := by
        rw [volume_ball_E4 R (by linarith), volume_ball_E4 (R - 3) (by linarith)]
        have hR_pos : 0 < R := by linarith
        have h3R : 3 / R ≤ 1 / 1000 := by
          rw [div_le_div_iff₀ hR_pos (by norm_num)]
          linarith
        have hpow : (249 / 250 : ℝ) ≤ (1 - 3 / R) ^ 4 := by
          have h1 : 1 - 4 * (3 / R) ≤ (1 - 3 / R) ^ 4 := by
            nlinarith [sq_nonneg (3 / R), sq_nonneg ((3 / R) * (1 - 3 / R))]
          linarith
        have hpowR : (249 / 250 : ℝ) * R ^ 4 ≤ (R - 3) ^ 4 := by
          have heq : (1 - 3 / R) ^ 4 * R ^ 4 = (R - 3) ^ 4 := by
            rw [← mul_pow]
            congr 1
            field_simp [hR_pos.ne']
          rw [← heq]
          exact mul_le_mul_of_nonneg_right hpow (by positivity)
        have hpi : 0 < Real.pi ^ 2 := by positivity
        nlinarith
      have hpair_R := hpair_lower R hR4
      rw [le_div_iff₀ hcnt_R_pos]
      nlinarith
    have hlim : ENNReal.ofReal (45 / 100 : ℝ) ≤ X'.upperPairDensityLe 1 :=
      Filter.le_limsup_of_frequently_le hev.frequently
    have hAC_bound := hlim.trans (hAC.unit_pair_bound X' htb' hgap')
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hAC_bound
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at hreal
    norm_num at hreal
  refine ⟨t + U (cosetRep j₀), U, fun x => ?_⟩
  let v : E4 := U.symm (x - t)
  have hxv : t + U v = x := by dsimp [v]; simp
  have hmult_x : X.mult x = X'.mult v := by
    change X.mult x = X.mult (t + U v)
    rw [hxv]
  have himg_iff : x ∈ (fun w : E4 => (t + U (cosetRep j₀)) + U w) '' D4 ↔
      v - cosetRep j₀ ∈ D4 := by
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hv_eq : v = cosetRep j₀ + w := by
        dsimp [v]
        have hsub : ((t + U (cosetRep j₀)) + U w) - t = U (cosetRep j₀ + w) := by
          rw [map_add]; abel
        rw [hsub, U.symm_apply_apply]
      rw [hv_eq, add_sub_cancel_left]
      exact hw
    · intro hvD4
      refine ⟨v - cosetRep j₀, hvD4, ?_⟩
      have hadd : (t + U (cosetRep j₀)) + U (v - cosetRep j₀) = t + U v := by
        rw [add_assoc, ← map_add, add_sub_cancel]
      dsimp only
      rw [hadd, hxv]
  rw [hmult_x]
  by_cases hvD4 : v - cosetRep j₀ ∈ D4
  · have hmem_img : x ∈ (fun w : E4 => (t + U (cosetRep j₀)) + U w) '' D4 :=
      himg_iff.mpr hvD4
    rw [if_pos hmem_img, hmult_coset j₀ v hvD4, hj₀]
  · have hnot_img : x ∉ (fun w : E4 => (t + U (cosetRep j₀)) + U w) '' D4 :=
      fun h => hvD4 (himg_iff.mp h)
    rw [if_neg hnot_img]
    by_cases hvP4 : v ∈ P4
    · obtain ⟨j, hj⟩ := P4_cover_cosets hvP4
      rw [hmult_coset j v hj]
      have hmj_le1 := hm_le1 j
      by_contra hmj_ne0
      have hmj1 : m j = 1 := by omega
      rw [huniq j hmj1] at hj
      exact hvD4 hj
    · by_contra hne0
      exact hvP4 (hsuppP4 hne0)

end IntegralSquaredDist
