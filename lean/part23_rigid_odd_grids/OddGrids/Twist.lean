-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Base
public import OddGrids.OrbitData

/-! # Twisted Poisson summation on the checkerboard grid -/

@[expose] public section
noncomputable section
namespace OddGrids

open Real MeasureTheory FourierTransform
open scoped InnerProductSpace SchwartzMap

/-! The block Hadamard map identifies P with D. Its normalization is an
orthogonal involution, used on both sides of the Poisson formula. -/

/-- Two copies of the sum-and-difference map. -/
private def pairMap (x : E4) : E4 :=
  WithLp.toLp 2 ![x 0 + x 1, x 0 - x 1, x 2 + x 3, x 2 - x 3]

private lemma pairMap_mem (w : P4) : pairMap w ∈ D4 := by
  rcases w.property with ⟨z, h⟩ | ⟨z, h⟩
  · refine ⟨![z 0 + z 1, z 0 - z 1, z 2 + z 3, z 2 - z 3], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [pairMap, h]
    · refine ⟨z 0 + z 2, ?_⟩
      simp [Fin.sum_univ_four]
      ring
  · refine ⟨![z 0 + z 1 + 1, z 0 - z 1, z 2 + z 3 + 1, z 2 - z 3], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [pairMap, h] <;> ring
    · refine ⟨z 0 + z 2 + 1, ?_⟩
      simp [Fin.sum_univ_four]
      ring

/-- The two pair sums have the same parity, so all four inverse coordinates
are integers or all four are half-integers. -/
private lemma half_pairMap_mem (v : D4) : (1 / 2 : ℝ) • pairMap v ∈ P4 := by
  obtain ⟨z, hz, n, hn⟩ := v.property
  rw [Fin.sum_univ_four] at hn
  have hs := congrArg (fun t : ℤ => (t : ℝ)) hn
  push_cast at hs
  obtain ⟨r, hr | hr⟩ := Int.even_or_odd' (z 0 + z 1)
  · refine Or.inl ⟨![r, r - z 1, n - r, n - r - z 3], fun i => ?_⟩
    have he := congrArg (fun t : ℤ => (t : ℝ)) hr
    push_cast at he
    fin_cases i <;> simp [pairMap, hz] <;> linarith only [hs, he]
  · refine Or.inr ⟨![r, r - z 1, n - r - 1, n - r - 1 - z 3], fun i => ?_⟩
    have ho := congrArg (fun t : ℤ => (t : ℝ)) hr
    push_cast at ho
    fin_cases i <;> simp [pairMap, hz] <;> linarith only [hs, ho]

private def pairEquiv : P4 ≃ D4 where
  toFun w := ⟨pairMap w, pairMap_mem w⟩
  invFun v := ⟨(1 / 2 : ℝ) • pairMap v, half_pairMap_mem v⟩
  left_inv w := by
    apply Subtype.ext
    change (1 / 2 : ℝ) • pairMap (pairMap w) = w.val
    ext i
    fin_cases i <;> simp [pairMap] <;> ring
  right_inv v := by
    apply Subtype.ext
    change pairMap ((1 / 2 : ℝ) • pairMap v) = v.val
    ext i
    fin_cases i <;> simp [pairMap] <;> ring

private def turn (x : E4) : E4 := (√2)⁻¹ • pairMap x

private lemma turn_twice (x : E4) : turn (turn x) = x := by
  have h : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i <;> simp [turn, pairMap] <;> field_simp <;> rw [h] <;> ring

private def rotation : E4 ≃ᵢ E4 where
  toEquiv := ⟨turn, turn, turn_twice, turn_twice⟩
  isometry_toFun := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    change dist (turn x) (turn y) = _
    have h : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L2]
    congr 1
    simp [Fin.sum_univ_four, turn, pairMap, Real.dist_eq, sq_abs]
    field_simp
    rw [h]
    ring

private lemma rotation_zero : rotation 0 = 0 := by
  change turn 0 = 0
  ext i
  fin_cases i <;> simp [turn, pairMap]

private lemma rotation_grid (s : ℝ) (w : P4) :
    rotation ((√2 * s) • w.val) = s • (pairEquiv w).val := by
  change turn _ = s • pairMap w.val
  have h : pairMap ((√2 * s) • w.val) = (√2 * s) • pairMap w.val := by
    ext i
    fin_cases i <;> simp [pairMap, mul_add, mul_sub]
  rw [turn, h, smul_smul, inv_mul_cancel_left₀ (by positivity)]

private lemma rotation_freq (s : ℝ) (v : D4) :
    combFreq rotation (√2 * s) v.val = s⁻¹ • (pairEquiv.symm v).val := by
  rw [combFreq, rotation_zero, sub_zero]
  change (√2 * s)⁻¹ • ((√2)⁻¹ • pairMap v.val) = s⁻¹ • ((1 / 2 : ℝ) • pairMap v.val)
  rw [smul_smul, smul_smul, mul_inv_rev, mul_assoc, ← mul_inv,
    Real.mul_self_sqrt (by norm_num), one_div]

private lemma comb_factor (s : ℝ) :
    2 / ((√2 * s : ℝ) : ℂ)^4 = 1 / (2 * (s : ℂ)^4) := by
  have h : ((√2 : ℝ) : ℂ)^2 = 2 := by
    exact_mod_cast (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num))
  rw [Complex.ofReal_mul, mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h, sq, mul_assoc,
    ← mul_div_mul_left (1 : ℂ) (2 * (s : ℂ)^(2 * 2)) two_ne_zero, mul_one]

private lemma combPhase_zero (v : E4) : combPhase v 0 = 1 := by
  simp [combPhase]

private lemma checkerboard_comb (poisson : CombPoisson) {s : ℝ} (hs : 0 < s)
    (f : 𝓢(E4, ℂ)) :
    HasSum (fun v : D4 => (𝓕 f) (s • v.val))
      ((1 / (2 * (s : ℂ)^4)) * ∑' w : P4, f (s⁻¹ • w.val)) := by
  apply pairEquiv.hasSum_iff.mp
  rw [← pairEquiv.symm.tsum_eq]
  simpa only [Function.comp_def, zero_add, rotation_grid, comb_factor, rotation_zero, combPhase_zero,
    one_mul, rotation_freq] using poisson rotation (√2 * s) (by positivity) 0 f

/-- A shift of the Schwartz function supplies the negative cycle-frequency phase. -/
private lemma fourier_shift (f : 𝓢(E4, ℂ)) (x ξ : E4) :
    (𝓕 (SchwartzMap.compSubConstCLM ℂ x f)) ξ = combPhase ξ x * (𝓕 f) ξ := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  have hshift := integral_sub_right_eq_self (μ := (volume : Measure E4))
    (fun y : E4 =>
      Complex.exp (((-2 * Real.pi * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • f y) x
  rw [← hshift, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [SchwartzMap.compSubConstCLM_apply, inner_sub_left, smul_eq_mul, combPhase]
  rw [← mul_assoc, ← Complex.exp_add, real_inner_comm ξ x]
  congr 2
  push_cast
  ring

private lemma phase_scale {s : ℝ} (hs : 0 < s) (v t : E4) :
    combPhase (s • v) (s⁻¹ • t) = combPhase v t := by
  rw [combPhase, real_inner_smul_left, real_inner_smul_right, mul_inv_cancel_left₀ hs.ne']
  rfl

/-- Twisted Poisson summation for the scaled checkerboard, at arbitrary positive spacing. -/
theorem twisted_comb (poisson : CombPoisson) : TwistedComb := by
  intro s hs t f
  simpa only [fourier_shift, phase_scale hs, SchwartzMap.compSubConstCLM_apply,
    ← smul_sub] using checkerboard_comb poisson hs (SchwartzMap.compSubConstCLM ℂ (s⁻¹ • t) f)

end OddGrids
