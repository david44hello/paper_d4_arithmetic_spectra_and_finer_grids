-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalSqDist.Defs
public import LocalSqDist.Witnesses
public import LocalSqDist.Proofs.Interfaces
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

/-!
# §4 Occupations of the Dual Grid `P₄`

Given `InputAH` and a `P₄`-stationary lattice array `d : StationaryLatticeData P4Submodule μ a q C U A_ka`:
1. Applies `InputAH.quadratic_theta_bound` by discrete Fourier expansion on growing boxes in a
   `ℤ`-basis of `P₄`, proving `energyD4 a ≤ A_ka` (with explicit nonnegative deficit terms
   `(q - 1/2)`, `C`, and `∑_{g} 𝔼[(b_{g(H)} - 4p)²]`).
2. At equality (`A_ka ≤ energyD4 a`), forces `q = 1/2`, `C = 0`, and almost sure unit occupation
   of every shifted signed-permuted tetrahedron `x + g(H)`, hence `D₄`-periodicity and
   `∀ᵐ X ∂μ, X.IsTranslateOfOrientedD4 (LinearIsometryEquiv.refl ℝ E4)`.
-/

namespace LocalSqDist

open Filter MeasureTheory Topology
open scoped RealInnerProductSpace

/-! ## Section 1: Explicit Dual Basis and `ℤ⁴`-Coordinates on `P₄` -/

/-- Dual basis `(b₀*, b₁*, b₂*, b₃*)` to `p4BasisVec = (e₀, e₁, e₂, h)`. -/
private noncomputable def p4DualBasisVec : Fin 4 → E4
  | ⟨0, _⟩ => stdBasis4 0 - stdBasis4 3
  | ⟨1, _⟩ => stdBasis4 1 - stdBasis4 3
  | ⟨2, _⟩ => stdBasis4 2 - stdBasis4 3
  | ⟨3, _⟩ => (2 : ℝ) • stdBasis4 3

private theorem inner_p4BasisVec_dual (i j : Fin 4) :
    ⟪p4BasisVec i, p4DualBasisVec j⟫ = if i = j then (1 : ℝ) else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [p4BasisVec, p4DualBasisVec, stdBasis4, halfVec,
      PiLp.inner_apply, Fin.sum_univ_four]

/-- Vector in `P₄` with integer coordinates `m : Fin 4 → ℤ` in `p4BasisVec`. -/
private noncomputable def p4Vec (m : Fin 4 → ℤ) : E4 :=
  ∑ j : Fin 4, (m j : ℝ) • p4BasisVec j

private theorem p4Vec_mem_P4 (m : Fin 4 → ℤ) : p4Vec m ∈ P4 := by
  have hmem : (∑ j : Fin 4, m j • p4ZBasis j : P4Submodule).1 ∈ P4 :=
    (∑ j : Fin 4, m j • p4ZBasis j : P4Submodule).2
  convert hmem using 1
  simp [p4Vec, p4ZBasis, Int.cast_smul_eq_zsmul ℝ]

private theorem p4Vec_zero : p4Vec 0 = 0 := by
  simp [p4Vec]

private theorem p4Vec_add (m n : Fin 4 → ℤ) : p4Vec (m + n) = p4Vec m + p4Vec n := by
  simp only [p4Vec, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]

private theorem p4Vec_sub (m n : Fin 4 → ℤ) : p4Vec (m - n) = p4Vec m - p4Vec n := by
  simp only [p4Vec, Pi.sub_apply, Int.cast_sub, sub_smul, Finset.sum_sub_distrib]

private theorem p4Vec_neg (m : Fin 4 → ℤ) : p4Vec (-m) = -p4Vec m := by
  simp only [p4Vec, Pi.neg_apply, Int.cast_neg, neg_smul, Finset.sum_neg_distrib]

private theorem inner_p4Vec_dualCombo (m : Fin 4 → ℤ) (t : Fin 4 → ℝ) :
    ⟪p4Vec m, ∑ j : Fin 4, t j • p4DualBasisVec j⟫ = ∑ j : Fin 4, (m j : ℝ) * t j := by
  unfold p4Vec
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, inner_sum]
  calc (m i : ℝ) * ∑ j : Fin 4, ⟪p4BasisVec i, t j • p4DualBasisVec j⟫
      = (m i : ℝ) * ∑ j : Fin 4, t j * (if i = j then (1 : ℝ) else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [real_inner_smul_right, inner_p4BasisVec_dual]
    _ = (m i : ℝ) * t i := by simp

/-- Integer coordinate representation of elements of `P4` via `p4ZBasis`. -/
private noncomputable def p4Coord (v : P4) : Fin 4 → ℤ :=
  p4ZBasis.equivFun ⟨v.1, v.2⟩

private theorem p4Vec_p4Coord (v : P4) : p4Vec (p4Coord v) = v.1 := by
  have h := p4ZBasis.sum_equivFun (⟨v.1, v.2⟩ : P4Submodule)
  have hval := congrArg Subtype.val h
  simpa [p4Vec, p4Coord, p4ZBasis, Int.cast_smul_eq_zsmul ℝ] using hval

private theorem p4Coord_p4Vec (m : Fin 4 → ℤ) :
    p4Coord ⟨p4Vec m, p4Vec_mem_P4 m⟩ = m := by
  have h1 : (⟨p4Vec m, p4Vec_mem_P4 m⟩ : P4Submodule) = ∑ j : Fin 4, m j • p4ZBasis j := by
    apply Subtype.ext
    simp [p4Vec, p4ZBasis, Int.cast_smul_eq_zsmul ℝ]
  unfold p4Coord
  rw [h1, map_sum]
  ext i
  simp [p4ZBasis.equivFun_apply, Finsupp.single_apply]

private theorem p4Vec_injective : Function.Injective p4Vec := by
  intro m n h
  have h1 : (⟨p4Vec m, p4Vec_mem_P4 m⟩ : P4) = ⟨p4Vec n, p4Vec_mem_P4 n⟩ := Subtype.ext h
  have h2 := congrArg p4Coord h1
  simpa [p4Coord_p4Vec] using h2

private theorem applySignedPerm4_mem_P4 (g : SignedPerm4) {x : E4} (hx : x ∈ P4) :
    applySignedPerm4 g x ∈ P4 := by
  rcases hx with hI | hH
  · refine Or.inl fun i => ?_
    obtain ⟨k, hk⟩ := hI (g.1 i)
    cases hg : g.2 i
    · refine ⟨-k, ?_⟩
      simp [applySignedPerm4, hg, hk]
    · refine ⟨k, ?_⟩
      simp [applySignedPerm4, hg, hk]
  · refine Or.inr fun i => ?_
    obtain ⟨k, hk⟩ := hH (g.1 i)
    cases hg : g.2 i
    · refine ⟨-k - 1, ?_⟩
      simp [applySignedPerm4, hg, hk]
      ring
    · refine ⟨k, ?_⟩
      simp [applySignedPerm4, hg, hk]

/-- Integer `p4ZBasis`-coordinates of `applySignedPerm4 g (tetraH i)`. -/
private noncomputable def hCoord (g : SignedPerm4) (i : Fin 4) : Fin 4 → ℤ :=
  p4Coord ⟨applySignedPerm4 g (tetraH i), applySignedPerm4_mem_P4 g (tetraH_mem_P4 i)⟩

private theorem p4Vec_hCoord (g : SignedPerm4) (i : Fin 4) :
    p4Vec (hCoord g i) = applySignedPerm4 g (tetraH i) :=
  p4Vec_p4Coord _

private theorem abs_tetraH_coord_le_one (i k : Fin 4) : |(tetraH i) k| ≤ (1 : ℝ) := by
  fin_cases i <;> fin_cases k <;> simp [tetraH, stdBasis4, halfVec] <;> norm_num

private theorem abs_applySignedPerm4_tetraH_le_one (g : SignedPerm4) (i k : Fin 4) :
    |(applySignedPerm4 g (tetraH i)) k| ≤ (1 : ℝ) := by
  have h : (applySignedPerm4 g (tetraH i)) k =
      (if g.2 k then (1 : ℝ) else -1) * (tetraH i) (g.1 k) := by
    simp [applySignedPerm4]
  rw [h, abs_mul]
  have hsgn : |if g.2 k then (1 : ℝ) else -1| = 1 := by
    cases g.2 k <;> norm_num
  rw [hsgn, one_mul]
  exact abs_tetraH_coord_le_one i (g.1 k)

private theorem abs_hCoord_le_two (g : SignedPerm4) (i j : Fin 4) : |hCoord g i j| ≤ 2 := by
  let v : E4 := applySignedPerm4 g (tetraH i)
  have hv : p4Vec (hCoord g i) = v := p4Vec_hCoord g i
  have hcoord : ∀ k : Fin 4, (p4Vec (hCoord g i)) k = v k := fun k => congrArg (fun u : E4 => u k) hv
  have h3 : (hCoord g i 3 : ℝ) / 2 = v 3 := by
    have := hcoord 3
    simp [p4Vec, Fin.sum_univ_four, p4BasisVec, stdBasis4, halfVec] at this
    linarith
  have h0 : (hCoord g i 0 : ℝ) + (hCoord g i 3 : ℝ) / 2 = v 0 := by
    have := hcoord 0
    simp [p4Vec, Fin.sum_univ_four, p4BasisVec, stdBasis4, halfVec] at this
    linarith
  have h1 : (hCoord g i 1 : ℝ) + (hCoord g i 3 : ℝ) / 2 = v 1 := by
    have := hcoord 1
    simp [p4Vec, Fin.sum_univ_four, p4BasisVec, stdBasis4, halfVec] at this
    linarith
  have h2 : (hCoord g i 2 : ℝ) + (hCoord g i 3 : ℝ) / 2 = v 2 := by
    have := hcoord 2
    simp [p4Vec, Fin.sum_univ_four, p4BasisVec, stdBasis4, halfVec] at this
    linarith
  have hb : ∀ k : Fin 4, |v k| ≤ 1 := fun k => abs_applySignedPerm4_tetraH_le_one g i k
  have hreal : |(hCoord g i j : ℝ)| ≤ 2 := by
    fin_cases j
    · change |(hCoord g i 0 : ℝ)| ≤ 2
      have : (hCoord g i 0 : ℝ) = v 0 - v 3 := by linarith
      rw [this]
      calc |v 0 - v 3| ≤ |v 0| + |v 3| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (hb 0) (hb 3)
        _ = 2 := by norm_num
    · change |(hCoord g i 1 : ℝ)| ≤ 2
      have : (hCoord g i 1 : ℝ) = v 1 - v 3 := by linarith
      rw [this]
      calc |v 1 - v 3| ≤ |v 1| + |v 3| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (hb 1) (hb 3)
        _ = 2 := by norm_num
    · change |(hCoord g i 2 : ℝ)| ≤ 2
      have : (hCoord g i 2 : ℝ) = v 2 - v 3 := by linarith
      rw [this]
      calc |v 2 - v 3| ≤ |v 2| + |v 3| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (hb 2) (hb 3)
        _ = 2 := by norm_num
    · change |(hCoord g i 3 : ℝ)| ≤ 2
      have : (hCoord g i 3 : ℝ) = 2 * v 3 := by linarith
      rw [this, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [hb 3]
  have hreal' : ((|hCoord g i j| : ℤ) : ℝ) ≤ (2 : ℤ) := by
    simpa [Int.cast_abs] using hreal
  exact_mod_cast hreal'

/-! ## Section 2: Discrete Fourier Orthogonality and Parseval on the Dual Grid -/

/-- Dual frequency grid point `ξ_M(k) = ∑_j (k_j / M) b_j*`. -/
private noncomputable def dualGridPt (M : ℕ) (k : Fin 4 → Fin M) : E4 :=
  ∑ j : Fin 4, ((k j : ℝ) / (M : ℝ)) • p4DualBasisVec j

private theorem sum_exp_int_div (M : ℕ) (hM : 0 < M) (n : ℤ) :
    ∑ r : Fin M,
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * (r : ℝ) / (M : ℝ) : ℝ) : ℂ)) =
      if (M : ℤ) ∣ n then (M : ℂ) else 0 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) / (M : ℝ) : ℝ) : ℂ))
  have hterm : ∀ r : Fin M,
      Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * (r : ℝ) / (M : ℝ) : ℝ) : ℂ)) =
        ω ^ (r : ℕ) := by
    intro r
    dsimp only [ω]
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  by_cases hdvd : (M : ℤ) ∣ n
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨q, hq⟩ := hdvd
    have hω1 : ω = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨q, ?_⟩
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hdiv : (n : ℝ) / (M : ℝ) = (q : ℝ) := by
        rw [hq]
        push_cast
        field_simp
      rw [hdiv]
      push_cast
      ring
    simp [hω1]
  · simp only [hdvd, ↓reduceIte]
    have hωne : ω ≠ 1 := by
      intro hω1
      rw [Complex.exp_eq_one_iff] at hω1
      obtain ⟨q, hq⟩ := hω1
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
        exact_mod_cast Real.pi_ne_zero
      have hdivC : (((n : ℝ) / (M : ℝ) : ℝ) : ℂ) = (q : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc (2 : ℂ) * Real.pi * Complex.I * (((n : ℝ) / (M : ℝ) : ℝ) : ℂ)
            = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
          _ = (2 : ℂ) * Real.pi * Complex.I * (q : ℂ) := by ring
      have hdivR : (n : ℝ) / (M : ℝ) = (q : ℝ) := by
        have := congrArg Complex.re hdivC
        simpa using this
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hnR : (n : ℝ) = (M : ℝ) * (q : ℝ) := by linarith [(div_eq_iff hM0).mp hdivR]
      have hnZ : n = (M : ℤ) * q := by exact_mod_cast hnR
      exact hdvd ⟨q, hnZ⟩
    have hωM : ω ^ M = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
      refine ⟨n, ?_⟩
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      push_cast
      field_simp
    have hmul : (∑ r : Fin M, ω ^ (r : ℕ)) * (ω - 1) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => ω ^ r), geom_sum_mul, hωM, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hωne)

private theorem avg_exp_dualGrid (M : ℕ) (hM : 0 < M) (m : Fin 4 → ℤ) :
    ((1 : ℂ) / ((M : ℂ) ^ 4)) *
      ∑ k : Fin 4 → Fin M,
        Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec m, dualGridPt M k⟫ : ℝ) : ℂ)) =
      if ∀ j : Fin 4, (M : ℤ) ∣ m j then (1 : ℂ) else 0 := by
  have hinner : ∀ k : Fin 4 → Fin M,
      Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec m, dualGridPt M k⟫ : ℝ) : ℂ)) =
        ∏ j : Fin 4, Complex.exp
          (2 * Real.pi * Complex.I * (((m j : ℝ) * (k j : ℝ) / (M : ℝ) : ℝ) : ℂ)) := by
    intro k
    unfold dualGridPt
    rw [inner_p4Vec_dualCombo]
    push_cast
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    ring
  simp_rw [hinner]
  rw [← Fintype.prod_sum (fun j : Fin 4 => fun r : Fin M =>
    Complex.exp (2 * Real.pi * Complex.I * (((m j : ℝ) * (r : ℝ) / (M : ℝ) : ℝ) : ℂ)))]
  simp_rw [sum_exp_int_div M hM]
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  by_cases hall : ∀ j : Fin 4, (M : ℤ) ∣ m j
  · simp [hall]
    field_simp
  · simp only [hall, ↓reduceIte]
    push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    have hprod : (∏ j : Fin 4, if (M : ℤ) ∣ m j then (M : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp only [hj₀, ↓reduceIte])
    rw [hprod, mul_zero]

/-- Complex conjugation of a real-weighted negative-frequency trigonometric sum. -/
private theorem norm_sq_trigPoly_complex (S : Finset (Fin 4 → ℤ)) (c : (Fin 4 → ℤ) → ℝ) (ξ : E4) :
    ((‖∑ m ∈ S, (c m : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((⟪p4Vec m, ξ⟫ : ℝ) : ℂ)))‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ S, ∑ n ∈ S, ((c m * c n : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (n - m), ξ⟫ : ℝ) : ℂ)) := by
  let z : ℂ := ∑ m ∈ S, (c m : ℂ) *
    Complex.exp (-(2 * Real.pi * Complex.I * ((⟪p4Vec m, ξ⟫ : ℝ) : ℂ)))
  have hnorm : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm]
  have hconj : starRingEnd ℂ z = ∑ n ∈ S, (c n : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec n, ξ⟫ : ℝ) : ℂ)) := by
    dsimp only [z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [hconj, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hmul :
      ((c m : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * ((⟪p4Vec m, ξ⟫ : ℝ) : ℂ)))) *
        ((c n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec n, ξ⟫ : ℝ) : ℂ))) =
      ((c m * c n : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (n - m), ξ⟫ : ℝ) : ℂ)) := by
    calc ((c m : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * ((⟪p4Vec m, ξ⟫ : ℝ) : ℂ)))) *
          ((c n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec n, ξ⟫ : ℝ) : ℂ)))
        = ((c m : ℂ) * (c n : ℂ)) *
          (Complex.exp (-(2 * Real.pi * Complex.I * ((⟪p4Vec m, ξ⟫ : ℝ) : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec n, ξ⟫ : ℝ) : ℂ))) := by ring
      _ = ((c m * c n : ℝ) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((⟪p4Vec m, ξ⟫ : ℝ) : ℂ)) +
            2 * Real.pi * Complex.I * ((⟪p4Vec n, ξ⟫ : ℝ) : ℂ)) := by
            rw [← Complex.exp_add, Complex.ofReal_mul]
      _ = ((c m * c n : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (n - m), ξ⟫ : ℝ) : ℂ)) := by
            congr 2
            rw [p4Vec_sub, inner_sub_left]
            push_cast
            ring
  exact hmul

/-- Discrete Parseval identity on the `M⁴` dual frequency grid for polynomials supported on a
subset `S ⊂ ℤ⁴` of coordinate diameter `< M`. -/
private theorem discrete_parseval (M : ℕ) (hM : 0 < M) (S : Finset (Fin 4 → ℤ))
    (hS : ∀ m ∈ S, ∀ n ∈ S, ∀ j : Fin 4, |n j - m j| < (M : ℤ))
    (c : (Fin 4 → ℤ) → ℝ) :
    ((1 : ℝ) / ((M : ℝ) ^ 4)) *
      ∑ k : Fin 4 → Fin M,
        ‖∑ m ∈ S, (c m : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((⟪p4Vec m, dualGridPt M k⟫ : ℝ) : ℂ)))‖ ^ 2 =
      ∑ m ∈ S, (c m) ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum]
  simp_rw [norm_sq_trigPoly_complex]
  have hcast : (((1 : ℝ) / ((M : ℝ) ^ 4) : ℝ) : ℂ) = (1 : ℂ) / ((M : ℂ) ^ 4) := by push_cast; rfl
  rw [hcast, Finset.mul_sum]
  calc ∑ k : Fin 4 → Fin M,
        (1 : ℂ) / ((M : ℂ) ^ 4) *
          ∑ m ∈ S, ∑ n ∈ S, ((c m * c n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (n - m), dualGridPt M k⟫ : ℝ) : ℂ))
      = ∑ m ∈ S, ∑ n ∈ S, ((c m * c n : ℝ) : ℂ) *
          (((1 : ℂ) / ((M : ℂ) ^ 4)) *
            ∑ k : Fin 4 → Fin M,
              Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (n - m), dualGridPt M k⟫ : ℝ) : ℂ))) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = ∑ m ∈ S, ∑ n ∈ S, ((c m * c n : ℝ) : ℂ) *
          (if ∀ j : Fin 4, (M : ℤ) ∣ (n - m) j then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        rw [avg_exp_dualGrid M hM (n - m)]
    _ = ∑ m ∈ S, ∑ n ∈ S, if n = m then ((c m * c n : ℝ) : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
        have hiff : (∀ j : Fin 4, (M : ℤ) ∣ (n - m) j) ↔ n = m := by
          constructor
          · intro hall
            ext j
            have hd := hall j
            have hlt := hS m hm n hn j
            have h0 : n j - m j = 0 := by
              obtain ⟨q, hq⟩ := hd
              change n j - m j = (M : ℤ) * q at hq
              rw [hq, abs_mul, abs_of_nonneg (Int.natCast_nonneg M)] at hlt
              have hM_pos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
              have hq0 : |q| = 0 := by nlinarith [abs_nonneg q, hM_pos]
              have hq' : q = 0 := abs_eq_zero.mp hq0
              rw [hq, hq', mul_zero]
            omega
          · rintro rfl j
            simp
        split_ifs with h1 h2 h2
        · rw [mul_one]
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h2) h1
        · rw [mul_zero]
    _ = ∑ m ∈ S, (((c m) ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [Finset.sum_ite_eq', hm, ↓reduceIte]
        push_cast
        ring

/-! ## Section 3: Moment, Integrability, and Covariance Identities on `P₄` -/

section Moments

variable {μ : Measure CountingConfig} {a q C U A_ka : ℝ}

private noncomputable def occP (_d : StationaryLatticeData P4Submodule μ a q C U A_ka) : ℝ :=
  q * ZLattice.covolume P4Submodule

private theorem occP_eq_half_q (d : StationaryLatticeData P4Submodule μ a q C U A_ka) :
    occP d = q / 2 := by
  unfold occP
  rw [covolume_P4Submodule]
  ring

private theorem occP_ge_quarter (d : StationaryLatticeData P4Submodule μ a q C U A_ka) :
    (1 / 4 : ℝ) ≤ occP d := by
  rw [occP_eq_half_q]
  linarith [d.hq]

private theorem occP_pos (d : StationaryLatticeData P4Submodule μ a q C U A_ka) : 0 < occP d := by
  linarith [occP_ge_quarter d]

private noncomputable def nSite (d : StationaryLatticeData P4Submodule μ a q C U A_ka)
    (v : E4) (X : CountingConfig) : ℝ :=
  (X.mult (d.shift X + v) : ℝ)

private noncomputable def cSite (d : StationaryLatticeData P4Submodule μ a q C U A_ka)
    (v : E4) (X : CountingConfig) : ℝ :=
  nSite d v X - occP d

private noncomputable def covP4 (d : StationaryLatticeData P4Submodule μ a q C U A_ka)
    (v : E4) : ℝ :=
  (∫ X, nSite d v X * nSite d 0 X ∂μ) - (occP d) ^ 2

private theorem integrable_sq_nSite (d : StationaryLatticeData P4Submodule μ a q C U A_ka)
    {v : E4} (hv : v ∈ P4) :
    Integrable (fun X => (nSite d v X) ^ 2) μ :=
  d.integrable_sq_n v hv

private theorem integrable_nSite (d : StationaryLatticeData P4Submodule μ a q C U A_ka)
    {v : E4} (hv : v ∈ P4) :
    Integrable (nSite d v) μ := by
  have : IsProbabilityMeasure μ := d.hprob
  refine Integrable.mono' ((integrable_sq_nSite d hv).add (integrable_const (1 : ℝ)))
    (d.measurable_n v).aestronglyMeasurable ?_
  filter_upwards with X
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  change (X.mult (d.shift X + v) : ℝ) ≤ (X.mult (d.shift X + v) : ℝ) ^ 2 + 1
  nlinarith [sq_nonneg ((X.mult (d.shift X + v) : ℝ) - 1)]

private theorem integrable_mul_nSite (d : StationaryLatticeData P4Submodule μ a q C U A_ka)
    {u v : E4} (hu : u ∈ P4) (hv : v ∈ P4) :
    Integrable (fun X => nSite d u X * nSite d v X) μ := by
  refine Integrable.mono' ((integrable_sq_nSite d hu).add (integrable_sq_nSite d hv))
    ((d.measurable_n u).mul (d.measurable_n v)).aestronglyMeasurable ?_
  filter_upwards with X
  have hnn : 0 ≤ nSite d u X * nSite d v X := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  change (X.mult (d.shift X + u) : ℝ) * (X.mult (d.shift X + v) : ℝ) ≤
    (X.mult (d.shift X + u) : ℝ) ^ 2 + (X.mult (d.shift X + v) : ℝ) ^ 2
  nlinarith [sq_nonneg ((X.mult (d.shift X + u) : ℝ) - (X.mult (d.shift X + v) : ℝ))]

private theorem integrable_mul_cSite (d : StationaryLatticeData P4Submodule μ a q C U A_ka)
    {u v : E4} (hu : u ∈ P4) (hv : v ∈ P4) :
    Integrable (fun X => cSite d u X * cSite d v X) μ := by
  have : IsProbabilityMeasure μ := d.hprob
  have heq : (fun X => cSite d u X * cSite d v X) =
      fun X => nSite d u X * nSite d v X - occP d * nSite d u X -
        occP d * nSite d v X + (occP d) ^ 2 := by
    funext X
    unfold cSite
    ring
  rw [heq]
  exact (((integrable_mul_nSite d hu hv).sub ((integrable_nSite d hu).const_mul (occP d))).sub
    ((integrable_nSite d hv).const_mul (occP d))).add (integrable_const _)

private theorem integral_sq_nSite_eq (d : StationaryLatticeData P4Submodule μ a q C U A_ka)
    {v : E4} (hv : v ∈ P4) :
    ∫ X, (nSite d v X) ^ 2 ∂μ = ∫ X, (nSite d 0 X) ^ 2 ∂μ := by
  have h := d.pair_stationary v hv 0 (P4Submodule.zero_mem)
  simpa [nSite, sq] using h

private theorem integral_mul_nSite_nonneg (d : StationaryLatticeData P4Submodule μ a q C U A_ka)
    (v : E4) :
    0 ≤ ∫ X, nSite d v X * nSite d 0 X ∂μ :=
  integral_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem integral_mul_nSite_le (d : StationaryLatticeData P4Submodule μ a q C U A_ka)
    {v : E4} (hv : v ∈ P4) :
    ∫ X, nSite d v X * nSite d 0 X ∂μ ≤ ∫ X, (nSite d 0 X) ^ 2 ∂μ := by
  have hv0 : (0 : E4) ∈ P4 := P4Submodule.zero_mem
  have hle : ∫ X, (2 * (nSite d v X * nSite d 0 X)) ∂μ ≤
      ∫ X, ((nSite d v X) ^ 2 + (nSite d 0 X) ^ 2) ∂μ := by
    refine integral_mono ((integrable_mul_nSite d hv hv0).const_mul 2)
      ((integrable_sq_nSite d hv).add (integrable_sq_nSite d hv0)) fun X => ?_
    nlinarith [sq_nonneg (nSite d v X - nSite d 0 X)]
  rw [integral_const_mul, integral_add (integrable_sq_nSite d hv) (integrable_sq_nSite d hv0),
    integral_sq_nSite_eq d hv] at hle
  linarith

private theorem abs_covP4_le (d : StationaryLatticeData P4Submodule μ a q C U A_ka)
    {v : E4} (hv : v ∈ P4) :
    |covP4 d v| ≤ (∫ X, (nSite d 0 X) ^ 2 ∂μ) + (occP d) ^ 2 := by
  unfold covP4
  have h1 := integral_mul_nSite_nonneg d v
  have h2 := integral_mul_nSite_le d hv
  have hsq : 0 ≤ (occP d) ^ 2 := sq_nonneg _
  rw [abs_le]
  constructor <;> linarith

private theorem integral_mul_cSite_eq_cov (d : StationaryLatticeData P4Submodule μ a q C U A_ka)
    {u v : E4} (hu : u ∈ P4) (hv : v ∈ P4) :
    ∫ X, cSite d u X * cSite d v X ∂μ = covP4 d (u - v) := by
  have : IsProbabilityMeasure μ := d.hprob
  have heq : (fun X => cSite d u X * cSite d v X) =
      fun X => ((nSite d u X * nSite d v X - occP d * nSite d u X) -
        occP d * nSite d v X) + (occP d) ^ 2 := by
    funext X
    unfold cSite
    ring
  rw [heq]
  have h1 : Integrable (fun X => nSite d u X * nSite d v X) μ := integrable_mul_nSite d hu hv
  have h2 : Integrable (fun X => occP d * nSite d u X) μ := (integrable_nSite d hu).const_mul (occP d)
  have h3 : Integrable (fun X => occP d * nSite d v X) μ := (integrable_nSite d hv).const_mul (occP d)
  have h4 : Integrable (fun _ : CountingConfig => (occP d) ^ 2) μ := integrable_const _
  have h12 : Integrable (fun X => nSite d u X * nSite d v X - occP d * nSite d u X) μ := h1.sub h2
  have h123 : Integrable (fun X =>
      (nSite d u X * nSite d v X - occP d * nSite d u X) - occP d * nSite d v X) μ := h12.sub h3
  rw [integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_const]
  have hprob1 : μ.real Set.univ = 1 := by simp [Measure.real, d.hprob.measure_univ]
  rw [hprob1, one_smul]
  have hmu : ∫ X, nSite d u X ∂μ = occP d := d.mean_eq u hu
  have hmv : ∫ X, nSite d v X ∂μ = occP d := d.mean_eq v hv
  have hsub : u - v ∈ P4Submodule := P4Submodule.sub_mem hu hv
  have hstat : ∫ X, nSite d u X * nSite d v X ∂μ = ∫ X, nSite d (u - v) X * nSite d 0 X ∂μ := by
    have h := d.pair_stationary v hv (u - v) hsub
    simpa [nSite, add_sub_cancel] using h
  rw [hmu, hmv, hstat]
  unfold covP4
  ring

private theorem covP4_neg (d : StationaryLatticeData P4Submodule μ a q C U A_ka)
    {v : E4} (hv : v ∈ P4) : covP4 d (-v) = covP4 d v := by
  have hv0 : (0 : E4) ∈ P4 := P4Submodule.zero_mem
  have h1 := integral_mul_cSite_eq_cov d hv0 hv
  have h2 := integral_mul_cSite_eq_cov d hv hv0
  have hcomm : ∫ X, cSite d 0 X * cSite d v X ∂μ = ∫ X, cSite d v X * cSite d 0 X ∂μ := by
    congr 1; funext X; ring
  rw [zero_sub] at h1
  rw [sub_zero] at h2
  linarith

private theorem covP4_zero (d : StationaryLatticeData P4Submodule μ a q C U A_ka) :
    covP4 d 0 = occP d * (1 - occP d + C) := by
  have hv0 : (0 : E4) ∈ P4 := P4Submodule.zero_mem
  have hC : ∫ X, nSite d 0 X * (nSite d 0 X - 1) ∂μ = occP d * C := by
    simpa [nSite, occP] using d.eq_C
  have hmean : ∫ X, nSite d 0 X ∂μ = occP d := d.mean_eq 0 hv0
  have hdecomp : (fun X => nSite d 0 X * nSite d 0 X) =
      fun X => nSite d 0 X * (nSite d 0 X - 1) + nSite d 0 X := by
    funext X; ring
  have hint1 : Integrable (fun X => nSite d 0 X * (nSite d 0 X - 1)) μ := by
    have : (fun X => nSite d 0 X * (nSite d 0 X - 1)) =
        fun X => nSite d 0 X * nSite d 0 X - nSite d 0 X := by funext X; ring
    rw [this]
    exact (integrable_mul_nSite d hv0 hv0).sub (integrable_nSite d hv0)
  unfold covP4
  rw [hdecomp, integral_add hint1 (integrable_nSite d hv0), hC, hmean]
  ring

private theorem integrable_tetra_sq (d : StationaryLatticeData P4Submodule μ a q C U A_ka)
    (z : E4) (hz : z ∈ P4) (g : SignedPerm4) :
    Integrable (fun X =>
      ((∑ i : Fin 4, nSite d (z + applySignedPerm4 g (tetraH i)) X) - 4 * occP d) ^ 2) μ := by
  have heq : (fun X =>
        ((∑ i : Fin 4, nSite d (z + applySignedPerm4 g (tetraH i)) X) - 4 * occP d) ^ 2) =
      fun X => ∑ i : Fin 4, ∑ j : Fin 4,
        cSite d (z + applySignedPerm4 g (tetraH i)) X *
          cSite d (z + applySignedPerm4 g (tetraH j)) X := by
    funext X
    have hsum : (∑ i : Fin 4, nSite d (z + applySignedPerm4 g (tetraH i)) X) - 4 * occP d =
        ∑ i : Fin 4, cSite d (z + applySignedPerm4 g (tetraH i)) X := by
      simp [cSite, Finset.sum_sub_distrib]
    rw [hsum, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [heq]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  exact integrable_mul_cSite d
    (P4Submodule.add_mem hz (applySignedPerm4_mem_P4 g (tetraH_mem_P4 i)))
    (P4Submodule.add_mem hz (applySignedPerm4_mem_P4 g (tetraH_mem_P4 j)))

private theorem integral_tetra_sq_shift (d : StationaryLatticeData P4Submodule μ a q C U A_ka)
    (z : E4) (hz : z ∈ P4) (g : SignedPerm4) :
    ∫ X, ((∑ i : Fin 4, nSite d (z + applySignedPerm4 g (tetraH i)) X) - 4 * occP d) ^ 2 ∂μ =
      ∫ X, ((∑ i : Fin 4, nSite d (applySignedPerm4 g (tetraH i)) X) - 4 * occP d) ^ 2 ∂μ := by
  have expand : ∀ (w : E4) (hw : w ∈ P4),
      ∫ X, ((∑ i : Fin 4, nSite d (w + applySignedPerm4 g (tetraH i)) X) - 4 * occP d) ^ 2 ∂μ =
        ∑ i : Fin 4, ∑ j : Fin 4,
          covP4 d (applySignedPerm4 g (tetraH i) - applySignedPerm4 g (tetraH j)) := by
    intro w hw
    have heq : (fun X =>
          ((∑ i : Fin 4, nSite d (w + applySignedPerm4 g (tetraH i)) X) - 4 * occP d) ^ 2) =
        fun X => ∑ i : Fin 4, ∑ j : Fin 4,
          cSite d (w + applySignedPerm4 g (tetraH i)) X *
            cSite d (w + applySignedPerm4 g (tetraH j)) X := by
      funext X
      have hsum : (∑ i : Fin 4, nSite d (w + applySignedPerm4 g (tetraH i)) X) - 4 * occP d =
          ∑ i : Fin 4, cSite d (w + applySignedPerm4 g (tetraH i)) X := by
        simp [cSite, Finset.sum_sub_distrib]
      rw [hsum, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [heq, integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_mul_cSite_eq_cov d
          (P4Submodule.add_mem hw (applySignedPerm4_mem_P4 g (tetraH_mem_P4 i)))
          (P4Submodule.add_mem hw (applySignedPerm4_mem_P4 g (tetraH_mem_P4 j)))]
        congr 1
        abel
      · intro j _
        exact integrable_mul_cSite d
          (P4Submodule.add_mem hw (applySignedPerm4_mem_P4 g (tetraH_mem_P4 i)))
          (P4Submodule.add_mem hw (applySignedPerm4_mem_P4 g (tetraH_mem_P4 j)))
    · intro i _
      refine integrable_finsetSum _ fun j _ => ?_
      exact integrable_mul_cSite d
        (P4Submodule.add_mem hw (applySignedPerm4_mem_P4 g (tetraH_mem_P4 i)))
        (P4Submodule.add_mem hw (applySignedPerm4_mem_P4 g (tetraH_mem_P4 j)))
  rw [expand z hz]
  simpa using (expand 0 P4Submodule.zero_mem).symm

end Moments

/-! ## Section 4: Box Fourier Expansion, `M → ∞`, and `N → ∞` -/

/-- Integer 4D box `[a, b)⁴ ⊂ ℤ⁴`. -/
private def intBox4 (a b : ℤ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun _ : Fin 4 => Finset.Ico a b

private theorem mem_intBox4 {a b : ℤ} {m : Fin 4 → ℤ} :
    m ∈ intBox4 a b ↔ ∀ j : Fin 4, a ≤ m j ∧ m j < b := by
  simp [intBox4, Fintype.mem_piFinset, Finset.mem_Ico]

private theorem card_intBox4_nat (a b : ℕ) (hab : a ≤ b) :
    (intBox4 (a : ℤ) (b : ℤ)).card = (b - a) ^ 4 := by
  unfold intBox4
  rw [Fintype.card_piFinset]
  have hcard : (Finset.Ico (a : ℤ) (b : ℤ)).card = b - a := by
    rw [Int.card_Ico]
    omega
  simp [hcard]

private theorem gaussianKernel_nonneg (a : ℝ) (x : E4) : 0 ≤ gaussianKernel a x :=
  (Real.exp_pos _).le

private theorem thetaDualQ_summable {a : ℝ} (ha : 0 < a) (ξ : E4) :
    Summable (fun x : P4 => ((gaussianKernel a x.1 : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((⟪x.1, ξ⟫ : ℝ) : ℂ))) := by
  refine Summable.of_norm ?_
  have hnorm : (fun x : P4 => ‖((gaussianKernel a x.1 : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((⟪x.1, ξ⟫ : ℝ) : ℂ))‖) =
      fun x : P4 => gaussianKernel a x.1 := by
    funext x
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussianKernel_nonneg a x.1), Complex.norm_exp]
    have hre : (2 * Real.pi * Complex.I * ((⟪x.1, ξ⟫ : ℝ) : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [hre, Real.exp_zero, mul_one]
  rw [hnorm]
  exact summable_gaussian_P4 ha

private theorem thetaDualQ_re_eq_tsum {a : ℝ} (ha : 0 < a) (ξ : E4) :
    (thetaDualQ a ξ).re =
      ∑' x : P4, gaussianKernel a x.1 *
        (Complex.exp (2 * Real.pi * Complex.I * ((⟪x.1, ξ⟫ : ℝ) : ℂ))).re := by
  unfold thetaDualQ
  rw [Complex.re_tsum (thetaDualQ_summable ha ξ)]
  congr 1
  funext x
  simp [Complex.mul_re]

private theorem thetaDualQ_zero_re {a : ℝ} (ha : 0 < a) :
    (thetaDualQ a 0).re = ∑' x : P4, gaussianKernel a x.1 := by
  rw [thetaDualQ_re_eq_tsum ha 0]
  simp

private theorem tsum_gaussian_mul_covP4
    {μ : Measure CountingConfig} {a q C U A_ka : ℝ}
    (d : StationaryLatticeData P4Submodule μ a q C U A_ka) :
    ∑' v : P4, gaussianKernel a v.1 * covP4 d v.1 =
      occP d * (1 + A_ka) - (occP d) ^ 2 * (thetaDualQ a 0).re := by
  have hP := summable_gaussian_P4 d.ha
  have h1 : Summable (fun v : P4 =>
      gaussianKernel a v.1 * ∫ X, nSite d v.1 X * nSite d 0 X ∂μ) := by
    refine Summable.of_nonneg_of_le
      (fun v => mul_nonneg (Real.exp_pos _).le (integral_mul_nSite_nonneg d v.1))
      (fun v => mul_le_mul_of_nonneg_left (integral_mul_nSite_le d v.2) (Real.exp_pos _).le)
      (hP.mul_right (∫ X, (nSite d 0 X) ^ 2 ∂μ))
  have h2 : Summable (fun v : P4 => gaussianKernel a v.1 * (occP d) ^ 2) :=
    hP.mul_right ((occP d) ^ 2)
  have hsplit : (fun v : P4 => gaussianKernel a v.1 * covP4 d v.1) =
      fun v : P4 =>
        gaussianKernel a v.1 * (∫ X, nSite d v.1 X * nSite d 0 X ∂μ) -
        gaussianKernel a v.1 * (occP d) ^ 2 := by
    funext v
    unfold covP4
    ring
  rw [hsplit, h1.tsum_sub h2, tsum_mul_right, ← thetaDualQ_zero_re d.ha]
  have heqA : (∑' v : P4, gaussianKernel a v.1 * ∫ X, nSite d v.1 X * nSite d 0 X ∂μ) =
      occP d * (1 + A_ka) := by
    let e : P4Submodule ≃ P4 :=
      { toFun := fun v => ⟨v.1, v.2⟩
        invFun := fun v => ⟨v.1, v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.tsum_eq e (fun v : P4 =>
      gaussianKernel a v.1 * ∫ X, nSite d v.1 X * nSite d 0 X ∂μ)]
    refine Eq.trans ?_ d.eq_A
    refine tsum_congr fun v => ?_
    change gaussianKernel a v.1 * ∫ X, nSite d v.1 X * nSite d 0 X ∂μ =
      gaussianKernel a v.1 *
        ∫ X, (X.mult (d.shift X) : ℝ) * (X.mult (d.shift X + v.1) : ℝ) ∂μ
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    simp [nSite, mul_comm]
  rw [heqA]
  ring

/-- Limit of `(N - c : ℝ)^4 / N^4 → 1` as `N → ∞`. -/
private theorem tendsto_sub_div_pow4 (c : ℕ) :
    Tendsto (fun N : ℕ => (((N - c : ℕ) : ℝ) ^ 4) / ((N : ℝ) ^ 4)) atTop (nhds (1 : ℝ)) := by
  have h1 : Tendsto (fun N : ℕ => (1 : ℝ) - (c : ℝ) / (N : ℝ)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have h4 : Tendsto (fun N : ℕ => ((1 : ℝ) - (c : ℝ) / (N : ℝ)) ^ 4) atTop (nhds ((1 - 0) ^ 4)) :=
    h1.pow 4
  rw [sub_zero, one_pow] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop (c + 1)] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcN : c ≤ N := by omega
  rw [Nat.cast_sub hcN, ← div_pow]
  congr 1
  field_simp

/-- Master spectral deficit inequality from `InputAH` and box Fourier analysis on `P₄`. -/
private theorem spectral_deficit_inequality
    (hAH : InputAH)
    {μ : Measure CountingConfig} {a q C U A_ka : ℝ}
    (d : StationaryLatticeData P4Submodule μ a q C U A_ka) :
    ∃ m₀ δ : ℝ, 0 < m₀ ∧ 0 < δ ∧ m₀ < (thetaDualQ a 0).re ∧
      occP d * (occP d - 1 / 4) * ((thetaDualQ a 0).re - m₀) +
        occP d * m₀ * C +
        δ * ∑ g : SignedPerm4,
          ∫ X, ((∑ i : Fin 4, nSite d (applySignedPerm4 g (tetraH i)) X) - 4 * occP d) ^ 2 ∂μ
        ≤ occP d * (A_ka - energyD4 a) := by
  obtain ⟨m₀, δ, hm₀, hδ, hm₀_lt, htheta_eq, hquad⟩ := hAH.quadratic_theta_bound a d.ha
  refine ⟨m₀, δ, hm₀, hδ, hm₀_lt, ?_⟩
  let S_g : SignedPerm4 → E4 → ℂ := fun g ξ =>
    ∑ i : Fin 4, Complex.exp (2 * Real.pi * Complex.I *
      ((⟪applySignedPerm4 g (tetraH i), ξ⟫ : ℝ) : ℂ))
  let errSum : ℝ := ∑ g : SignedPerm4,
    ∫ X, ((∑ i : Fin 4, nSite d (applySignedPerm4 g (tetraH i)) X) - 4 * occP d) ^ 2 ∂μ
  let K : ℝ := (∫ X, (nSite d 0 X) ^ 2 ∂μ) + (occP d) ^ 2
  have hK_nonneg : 0 ≤ K := add_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  -- Step 1: For every N ≥ 5, establish the box inequality before sending N → ∞.
  have hbox_ineq : ∀ N : ℕ, 5 ≤ N →
      m₀ * ((N : ℝ) ^ 4) * covP4 d 0 + δ * (((N - 4 : ℕ) : ℝ) ^ 4) * errSum ≤
        ∑' v : P4, gaussianKernel a v.1 *
          ((((intBox4 0 (N : ℤ)).filter fun m => m - p4Coord v ∈ intBox4 0 (N : ℤ)).card : ℝ) *
            covP4 d v.1) := by
    intro N hN
    let BN : Finset (Fin 4 → ℤ) := intBox4 0 (N : ℤ)
    let BN_ext : Finset (Fin 4 → ℤ) := intBox4 (-2) ((N : ℤ) + 2)
    let BN_int : Finset (Fin 4 → ℤ) := intBox4 2 ((N : ℤ) - 2)
    let FN : CountingConfig → E4 → ℂ := fun X ξ =>
      ∑ m ∈ BN, (cSite d (p4Vec m) X : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((⟪p4Vec m, ξ⟫ : ℝ) : ℂ)))
    let IN : E4 → ℝ := fun ξ => ∫ X, ‖FN X ξ‖ ^ 2 ∂μ
    -- Pointwise real expansion of ‖FN X ξ‖²
    have hFN_sq_real : ∀ X ξ, ‖FN X ξ‖ ^ 2 =
        ∑ m ∈ BN, ∑ n ∈ BN, (cSite d (p4Vec m) X * cSite d (p4Vec n) X) *
          (Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (n - m), ξ⟫ : ℝ) : ℂ))).re := by
      intro X ξ
      have hC := congrArg Complex.re (norm_sq_trigPoly_complex BN (fun m => cSite d (p4Vec m) X) ξ)
      rw [Complex.ofReal_re] at hC
      simpa [FN, Complex.re_sum, Complex.mul_re] using hC
    -- Integrability of ‖FN X ξ‖²
    have hFN_int : ∀ ξ, Integrable (fun X => ‖FN X ξ‖ ^ 2) μ := by
      intro ξ
      simp_rw [hFN_sq_real]
      refine integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => ?_
      exact (integrable_mul_cSite d (p4Vec_mem_P4 m) (p4Vec_mem_P4 n)).mul_const _
    -- Complex form of IN ξ
    have hIN_complex : ∀ ξ, ((IN ξ : ℝ) : ℂ) =
        ∑ m ∈ BN, ∑ n ∈ BN, (covP4 d (p4Vec (m - n)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (n - m), ξ⟫ : ℝ) : ℂ)) := by
      intro ξ
      have hIN_real : IN ξ =
          ∑ m ∈ BN, ∑ n ∈ BN, covP4 d (p4Vec (m - n)) *
            (Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (n - m), ξ⟫ : ℝ) : ℂ))).re := by
        dsimp only [IN]
        simp_rw [hFN_sq_real]
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [integral_finsetSum]
          · refine Finset.sum_congr rfl fun n _ => ?_
            rw [integral_mul_const, integral_mul_cSite_eq_cov d (p4Vec_mem_P4 m) (p4Vec_mem_P4 n),
              ← p4Vec_sub]
          · intro n _
            exact (integrable_mul_cSite d (p4Vec_mem_P4 m) (p4Vec_mem_P4 n)).mul_const _
        · intro m _
          refine integrable_finsetSum _ fun n _ => ?_
          exact (integrable_mul_cSite d (p4Vec_mem_P4 m) (p4Vec_mem_P4 n)).mul_const _
      have him_zero :
          (∑ m ∈ BN, ∑ n ∈ BN, (covP4 d (p4Vec (m - n)) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (n - m), ξ⟫ : ℝ) : ℂ))).im = 0 := by
        rw [Complex.im_sum]
        have hswap :
            (∑ m ∈ BN, ∑ n ∈ BN, covP4 d (p4Vec (m - n)) *
              (Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (n - m), ξ⟫ : ℝ) : ℂ))).im) =
            -(∑ m ∈ BN, ∑ n ∈ BN, covP4 d (p4Vec (m - n)) *
              (Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (n - m), ξ⟫ : ℝ) : ℂ))).im) := by
          calc ∑ m ∈ BN, ∑ n ∈ BN, covP4 d (p4Vec (m - n)) *
                (Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (n - m), ξ⟫ : ℝ) : ℂ))).im
              = ∑ n ∈ BN, ∑ m ∈ BN, covP4 d (p4Vec (m - n)) *
                (Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (n - m), ξ⟫ : ℝ) : ℂ))).im :=
                Finset.sum_comm
            _ = ∑ m ∈ BN, ∑ n ∈ BN, -(covP4 d (p4Vec (m - n)) *
                (Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (n - m), ξ⟫ : ℝ) : ℂ))).im) := by
                refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
                have hcov : covP4 d (p4Vec (n - m)) = covP4 d (p4Vec (m - n)) := by
                  have hneg : p4Vec (n - m) = -p4Vec (m - n) := by
                    rw [← p4Vec_neg]
                    congr 1
                    abel
                  rw [hneg, covP4_neg d (p4Vec_mem_P4 (m - n))]
                have hexp_im :
                    (Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (m - n), ξ⟫ : ℝ) : ℂ))).im =
                    -(Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (n - m), ξ⟫ : ℝ) : ℂ))).im := by
                  have harg : 2 * Real.pi * Complex.I * ((⟪p4Vec (m - n), ξ⟫ : ℝ) : ℂ) =
                      starRingEnd ℂ (2 * Real.pi * Complex.I * ((⟪p4Vec (n - m), ξ⟫ : ℝ) : ℂ)) := by
                    have hneg : p4Vec (m - n) = -p4Vec (n - m) := by
                      rw [← p4Vec_neg]; congr 1; abel
                    rw [hneg, inner_neg_left]
                    simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
                  rw [harg, Complex.exp_conj, Complex.conj_im]
                rw [hcov, hexp_im]
                ring
            _ = -(∑ m ∈ BN, ∑ n ∈ BN, covP4 d (p4Vec (m - n)) *
                (Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (n - m), ξ⟫ : ℝ) : ℂ))).im) := by
                simp [Finset.sum_neg_distrib]
        have hre_form :
            (∑ x ∈ BN, (∑ n ∈ BN, (covP4 d (p4Vec (x - n)) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (n - x), ξ⟫ : ℝ) : ℂ))).im) =
            ∑ m ∈ BN, ∑ n ∈ BN, covP4 d (p4Vec (m - n)) *
              (Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (n - m), ξ⟫ : ℝ) : ℂ))).im := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Complex.im_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp [Complex.mul_im]
        rw [hre_form]
        linarith
      apply Complex.ext
      · simp [hIN_real, Complex.re_sum, Complex.mul_re]
      · simp [him_zero]
    -- Product polynomial identity for S_g g ξ * FN X ξ
    let aCoeff : SignedPerm4 → CountingConfig → (Fin 4 → ℤ) → ℝ := fun g X m =>
      ∑ i : Fin 4, if m + hCoord g i ∈ BN then cSite d (p4Vec (m + hCoord g i)) X else 0
    have hSg_mul_FN : ∀ g X ξ,
        S_g g ξ * FN X ξ =
          ∑ m ∈ BN_ext, (aCoeff g X m : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((⟪p4Vec m, ξ⟫ : ℝ) : ℂ))) := by
      intro g X ξ
      dsimp only [S_g, FN, aCoeff]
      rw [Finset.sum_mul]
      calc ∑ i : Fin 4,
            Complex.exp (2 * Real.pi * Complex.I * ((⟪applySignedPerm4 g (tetraH i), ξ⟫ : ℝ) : ℂ)) *
              ∑ k ∈ BN, (cSite d (p4Vec k) X : ℂ) *
                Complex.exp (-(2 * Real.pi * Complex.I * ((⟪p4Vec k, ξ⟫ : ℝ) : ℂ)))
          = ∑ i : Fin 4, ∑ k ∈ BN, (cSite d (p4Vec k) X : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((⟪p4Vec (k - hCoord g i), ξ⟫ : ℝ) : ℂ))) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            calc Complex.exp (2 * Real.pi * Complex.I * ((⟪applySignedPerm4 g (tetraH i), ξ⟫ : ℝ) : ℂ)) *
                  ((cSite d (p4Vec k) X : ℂ) *
                    Complex.exp (-(2 * Real.pi * Complex.I * ((⟪p4Vec k, ξ⟫ : ℝ) : ℂ))))
                = (cSite d (p4Vec k) X : ℂ) *
                  (Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (hCoord g i), ξ⟫ : ℝ) : ℂ)) *
                    Complex.exp (-(2 * Real.pi * Complex.I * ((⟪p4Vec k, ξ⟫ : ℝ) : ℂ)))) := by
                  rw [p4Vec_hCoord]; ring
              _ = (cSite d (p4Vec k) X : ℂ) *
                  Complex.exp (-(2 * Real.pi * Complex.I * ((⟪p4Vec (k - hCoord g i), ξ⟫ : ℝ) : ℂ))) := by
                  rw [← Complex.exp_add]
                  congr 2
                  rw [p4Vec_sub, inner_sub_left]
                  push_cast
                  ring
        _ = ∑ i : Fin 4, ∑ m ∈ BN_ext,
              ((if m + hCoord g i ∈ BN then cSite d (p4Vec (m + hCoord g i)) X else 0 : ℝ) : ℂ) *
                Complex.exp (-(2 * Real.pi * Complex.I * ((⟪p4Vec m, ξ⟫ : ℝ) : ℂ))) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hinj : ∀ k ∈ BN, k - hCoord g i ∈ BN_ext := by
              intro k hk
              rw [mem_intBox4] at hk ⊢
              intro j
              have hkj := hk j
              have hhi := abs_le.mp (abs_hCoord_le_two g i j)
              change -2 ≤ k j - hCoord g i j ∧ k j - hCoord g i j < (N : ℤ) + 2
              omega
            symm
            calc ∑ m ∈ BN_ext,
                  ((if m + hCoord g i ∈ BN then cSite d (p4Vec (m + hCoord g i)) X else 0 : ℝ) : ℂ) *
                    Complex.exp (-(2 * Real.pi * Complex.I * ((⟪p4Vec m, ξ⟫ : ℝ) : ℂ)))
                = ∑ m ∈ BN_ext,
                  if m + hCoord g i ∈ BN then
                    (cSite d (p4Vec (m + hCoord g i)) X : ℂ) *
                      Complex.exp (-(2 * Real.pi * Complex.I * ((⟪p4Vec m, ξ⟫ : ℝ) : ℂ)))
                  else 0 := by
                  refine Finset.sum_congr rfl fun m _ => ?_
                  split_ifs <;> simp
              _ = ∑ m ∈ BN_ext.filter (fun m => m + hCoord g i ∈ BN),
                    (cSite d (p4Vec (m + hCoord g i)) X : ℂ) *
                      Complex.exp (-(2 * Real.pi * Complex.I * ((⟪p4Vec m, ξ⟫ : ℝ) : ℂ))) := by
                  rw [Finset.sum_filter]
              _ = ∑ k ∈ BN, (cSite d (p4Vec k) X : ℂ) *
                    Complex.exp (-(2 * Real.pi * Complex.I * ((⟪p4Vec (k - hCoord g i), ξ⟫ : ℝ) : ℂ))) := by
                  refine Finset.sum_bij (fun m _ => m + hCoord g i)
                    (fun m hm => (Finset.mem_filter.mp hm).2)
                    (fun m₁ _ m₂ _ h => add_right_cancel h)
                    (fun k hk => ⟨k - hCoord g i,
                      Finset.mem_filter.mpr ⟨hinj k hk, by simpa [sub_add_cancel] using hk⟩,
                      by abel⟩)
                    (fun m _ => ?_)
                  have hsub : m + hCoord g i - hCoord g i = m := by abel
                  rw [hsub]
        _ = ∑ m ∈ BN_ext, (∑ i : Fin 4,
              ((if m + hCoord g i ∈ BN then cSite d (p4Vec (m + hCoord g i)) X else 0 : ℝ) : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((⟪p4Vec m, ξ⟫ : ℝ) : ℂ))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_mul]
        _ = ∑ m ∈ BN_ext, ((∑ i : Fin 4,
              if m + hCoord g i ∈ BN then cSite d (p4Vec (m + hCoord g i)) X else 0 : ℝ) : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((⟪p4Vec m, ξ⟫ : ℝ) : ℂ))) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            push_cast
            rfl
    -- Pointwise integrated quadratic inequality for every ξ : E4
    have hxi_ineq : ∀ ξ : E4,
        m₀ * IN ξ + δ * ∑ g : SignedPerm4, ∫ X, ‖S_g g ξ * FN X ξ‖ ^ 2 ∂μ ≤
          (thetaDualQ a ξ).re * IN ξ := by
      intro ξ
      have hterm_int : ∀ g : SignedPerm4, Integrable (fun X => ‖S_g g ξ * FN X ξ‖ ^ 2) μ := by
        intro g
        have heq : (fun X => ‖S_g g ξ * FN X ξ‖ ^ 2) = fun X => ‖S_g g ξ‖ ^ 2 * ‖FN X ξ‖ ^ 2 := by
          funext X
          rw [norm_mul, mul_pow]
        rw [heq]
        exact (hFN_int ξ).const_mul _
      have hlhs_int : Integrable (fun X =>
          m₀ * ‖FN X ξ‖ ^ 2 + δ * ∑ g : SignedPerm4, ‖S_g g ξ * FN X ξ‖ ^ 2) μ :=
        ((hFN_int ξ).const_mul m₀).add
          ((integrable_finsetSum _ fun g _ => hterm_int g).const_mul δ)
      have hrhs_int : Integrable (fun X => (thetaDualQ a ξ).re * ‖FN X ξ‖ ^ 2) μ :=
        (hFN_int ξ).const_mul _
      have hint_le : ∫ X, (m₀ * ‖FN X ξ‖ ^ 2 + δ * ∑ g : SignedPerm4, ‖S_g g ξ * FN X ξ‖ ^ 2) ∂μ ≤
          ∫ X, ((thetaDualQ a ξ).re * ‖FN X ξ‖ ^ 2) ∂μ := by
        refine integral_mono hlhs_int hrhs_int fun X => ?_
        have hq := hquad ξ
        have hnn : 0 ≤ ‖FN X ξ‖ ^ 2 := sq_nonneg _
        have hmul := mul_le_mul_of_nonneg_right hq hnn
        have hrewrite :
            (m₀ + δ * ∑ g : SignedPerm4, ‖S_g g ξ‖ ^ 2) * ‖FN X ξ‖ ^ 2 =
            m₀ * ‖FN X ξ‖ ^ 2 + δ * ∑ g : SignedPerm4, ‖S_g g ξ * FN X ξ‖ ^ 2 := by
          rw [add_mul, mul_assoc, Finset.sum_mul]
          congr 2
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [norm_mul, mul_pow]
        linarith
      rw [integral_add ((hFN_int ξ).const_mul m₀)
            ((integrable_finsetSum _ fun g _ => hterm_int g).const_mul δ),
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_finsetSum _ (fun g _ => hterm_int g)] at hint_le
      exact hint_le
    -- Step 1a: For every M ≥ N + 4, average hxi_ineq over dualGridPt M
    have hM_ineq : ∀ M : ℕ, N + 4 ≤ M →
        m₀ * ((N : ℝ) ^ 4) * covP4 d 0 + δ * (((N - 4 : ℕ) : ℝ) ^ 4) * errSum ≤
          ∑' v : P4, gaussianKernel a v.1 *
            ∑ m ∈ BN, ∑ n ∈ BN, covP4 d (p4Vec (m - n)) *
              (if ∀ j : Fin 4, (M : ℤ) ∣ (p4Coord v + (n - m)) j then (1 : ℝ) else 0) := by
      intro M hM_ge
      have hM_pos : 0 < M := by omega
      have hinv_nn : (0 : ℝ) ≤ 1 / ((M : ℝ) ^ 4) := by positivity
      -- Average hxi_ineq over k : Fin 4 → Fin M
      have havg :
          ((1 : ℝ) / ((M : ℝ) ^ 4)) *
            ∑ k : Fin 4 → Fin M,
              (m₀ * IN (dualGridPt M k) +
                δ * ∑ g : SignedPerm4, ∫ X, ‖S_g g (dualGridPt M k) * FN X (dualGridPt M k)‖ ^ 2 ∂μ) ≤
          ((1 : ℝ) / ((M : ℝ) ^ 4)) *
            ∑ k : Fin 4 → Fin M, (thetaDualQ a (dualGridPt M k)).re * IN (dualGridPt M k) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ => hxi_ineq (dualGridPt M k)) hinv_nn
      -- Evaluate first term on LHS via discrete_parseval
      have hlhs1 :
          ((1 : ℝ) / ((M : ℝ) ^ 4)) * ∑ k : Fin 4 → Fin M, IN (dualGridPt M k) =
            ((N : ℝ) ^ 4) * covP4 d 0 := by
        dsimp only [IN]
        rw [← integral_finsetSum _ (fun k _ => hFN_int (dualGridPt M k)),
          ← integral_const_mul]
        have hparseval : ∀ X,
            ((1 : ℝ) / ((M : ℝ) ^ 4)) * ∑ k : Fin 4 → Fin M, ‖FN X (dualGridPt M k)‖ ^ 2 =
              ∑ m ∈ BN, (cSite d (p4Vec m) X) ^ 2 := fun X => by
          refine discrete_parseval M hM_pos BN (fun m hm n hn j => ?_) (fun m => cSite d (p4Vec m) X)
          rw [mem_intBox4] at hm hn
          have hmj := hm j
          have hnj := hn j
          rw [abs_lt]
          omega
        simp_rw [hparseval]
        rw [integral_finsetSum]
        · have hterm : ∀ m ∈ BN, ∫ X, (cSite d (p4Vec m) X) ^ 2 ∂μ = covP4 d 0 := fun m _ => by
            simpa [sq] using integral_mul_cSite_eq_cov d (p4Vec_mem_P4 m) (p4Vec_mem_P4 m)
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
          have hcard : BN.card = N ^ 4 := by
            simpa [BN] using card_intBox4_nat 0 N (Nat.zero_le N)
          rw [hcard]
          push_cast
          ring
        · intro m _
          simpa [sq] using integrable_mul_cSite d (p4Vec_mem_P4 m) (p4Vec_mem_P4 m)
      -- Bound second term on LHS via discrete_parseval on BN_ext and dropping outside BN_int
      have hlhs2 : ∀ g : SignedPerm4,
          (((N - 4 : ℕ) : ℝ) ^ 4) *
              ∫ X, ((∑ i : Fin 4, nSite d (applySignedPerm4 g (tetraH i)) X) - 4 * occP d) ^ 2 ∂μ ≤
            ((1 : ℝ) / ((M : ℝ) ^ 4)) *
              ∑ k : Fin 4 → Fin M, ∫ X, ‖S_g g (dualGridPt M k) * FN X (dualGridPt M k)‖ ^ 2 ∂μ := by
        intro g
        have hterm_int : ∀ k : Fin 4 → Fin M,
            Integrable (fun X => ‖S_g g (dualGridPt M k) * FN X (dualGridPt M k)‖ ^ 2) μ := by
          intro k
          have heq : (fun X => ‖S_g g (dualGridPt M k) * FN X (dualGridPt M k)‖ ^ 2) =
              fun X => ‖S_g g (dualGridPt M k)‖ ^ 2 * ‖FN X (dualGridPt M k)‖ ^ 2 := by
            funext X; rw [norm_mul, mul_pow]
          rw [heq]
          exact (hFN_int _).const_mul _
        have hparseval : ∀ X,
            ((1 : ℝ) / ((M : ℝ) ^ 4)) *
              ∑ k : Fin 4 → Fin M, ‖S_g g (dualGridPt M k) * FN X (dualGridPt M k)‖ ^ 2 =
              ∑ m ∈ BN_ext, (aCoeff g X m) ^ 2 := by
          intro X
          simp_rw [hSg_mul_FN]
          refine discrete_parseval M hM_pos BN_ext (fun m hm n hn j => ?_) (aCoeff g X)
          rw [mem_intBox4] at hm hn
          have hmj := hm j
          have hnj := hn j
          rw [abs_lt]
          omega
        have hrhs_parseval :
            ((1 : ℝ) / ((M : ℝ) ^ 4)) *
              ∑ k : Fin 4 → Fin M, ∫ X, ‖S_g g (dualGridPt M k) * FN X (dualGridPt M k)‖ ^ 2 ∂μ =
            ∫ X, (∑ m ∈ BN_ext, (aCoeff g X m) ^ 2) ∂μ := by
          rw [← integral_finsetSum _ (fun k _ => hterm_int k), ← integral_const_mul]
          congr 1
          funext X
          exact hparseval X
        rw [hrhs_parseval]
        have hint_a : ∀ m : Fin 4 → ℤ, Integrable (fun X => (aCoeff g X m) ^ 2) μ := by
          intro m
          have heq : (fun X => (aCoeff g X m) ^ 2) =
              fun X => ∑ i : Fin 4, ∑ j : Fin 4,
                (if m + hCoord g i ∈ BN then cSite d (p4Vec (m + hCoord g i)) X else 0) *
                (if m + hCoord g j ∈ BN then cSite d (p4Vec (m + hCoord g j)) X else 0) := by
            funext X
            dsimp only [aCoeff]
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
          rw [heq]
          refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
          by_cases hi : m + hCoord g i ∈ BN <;> by_cases hj : m + hCoord g j ∈ BN
          · simp only [hi, hj, ↓reduceIte]
            exact integrable_mul_cSite d (p4Vec_mem_P4 _) (p4Vec_mem_P4 _)
          · simp [hi, hj]
          · simp [hi, hj]
          · simp [hi, hj]
        have hsub : BN_int ⊆ BN_ext := by
          intro m hm
          rw [mem_intBox4] at hm ⊢
          intro j
          have := hm j
          omega
        have hmono : ∫ X, (∑ m ∈ BN_int, (aCoeff g X m) ^ 2) ∂μ ≤
            ∫ X, (∑ m ∈ BN_ext, (aCoeff g X m) ^ 2) ∂μ := by
          refine integral_mono
            (integrable_finsetSum _ fun m _ => hint_a m)
            (integrable_finsetSum _ fun m _ => hint_a m)
            fun X => Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
        refine le_trans ?_ hmono
        rw [integral_finsetSum _ (fun m _ => hint_a m)]
        have hint_eq : ∀ m ∈ BN_int,
            ∫ X, (aCoeff g X m) ^ 2 ∂μ =
              ∫ X, ((∑ i : Fin 4, nSite d (applySignedPerm4 g (tetraH i)) X) - 4 * occP d) ^ 2 ∂μ := by
          intro m hm
          have hmem : ∀ i : Fin 4, m + hCoord g i ∈ BN := by
            intro i
            rw [mem_intBox4] at hm ⊢
            intro j
            have hmj := hm j
            have hhi := abs_le.mp (abs_hCoord_le_two g i j)
            change 0 ≤ m j + hCoord g i j ∧ m j + hCoord g i j < (N : ℤ)
            omega
          have ha_eq : (fun X => (aCoeff g X m) ^ 2) =
              fun X => ((∑ i : Fin 4, nSite d (p4Vec m + applySignedPerm4 g (tetraH i)) X) -
                4 * occP d) ^ 2 := by
            funext X
            congr 1
            dsimp only [aCoeff]
            calc ∑ i : Fin 4, (if m + hCoord g i ∈ BN then cSite d (p4Vec (m + hCoord g i)) X else 0)
                = ∑ i : Fin 4, cSite d (p4Vec m + applySignedPerm4 g (tetraH i)) X := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp only [hmem i, ↓reduceIte, p4Vec_add, p4Vec_hCoord]
              _ = (∑ i : Fin 4, nSite d (p4Vec m + applySignedPerm4 g (tetraH i)) X) - 4 * occP d := by
                  simp [cSite, Finset.sum_sub_distrib]
          rw [ha_eq]
          exact integral_tetra_sq_shift d (p4Vec m) (p4Vec_mem_P4 m) g
        rw [Finset.sum_congr rfl hint_eq, Finset.sum_const, nsmul_eq_mul]
        have hcard : BN_int.card = (N - 4) ^ 4 := by
          have hN2 : ((N - 2 : ℕ) : ℤ) = (N : ℤ) - 2 := by omega
          have heq : BN_int = intBox4 ((2 : ℕ) : ℤ) ((N - 2 : ℕ) : ℤ) := by
            simp [BN_int, hN2]
          rw [heq, card_intBox4_nat 2 (N - 2) (by omega)]
          have : N - 2 - 2 = N - 4 := by omega
          rw [this]
        rw [hcard]
        push_cast
        rfl
      -- Combine LHS lower bound
      have hlhs_le :
          m₀ * ((N : ℝ) ^ 4) * covP4 d 0 + δ * (((N - 4 : ℕ) : ℝ) ^ 4) * errSum ≤
            ((1 : ℝ) / ((M : ℝ) ^ 4)) *
              ∑ k : Fin 4 → Fin M,
                (m₀ * IN (dualGridPt M k) +
                  δ * ∑ g : SignedPerm4, ∫ X, ‖S_g g (dualGridPt M k) * FN X (dualGridPt M k)‖ ^ 2 ∂μ) := by
        rw [Finset.sum_add_distrib, mul_add]
        have h1 : ((1 : ℝ) / ((M : ℝ) ^ 4)) * ∑ k : Fin 4 → Fin M, m₀ * IN (dualGridPt M k) =
            m₀ * ((N : ℝ) ^ 4) * covP4 d 0 := by
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((1 : ℝ) / _) m₀, mul_assoc, hlhs1]
          ring
        have h2 :
            δ * (((N - 4 : ℕ) : ℝ) ^ 4) * errSum ≤
              ((1 : ℝ) / ((M : ℝ) ^ 4)) *
                ∑ k : Fin 4 → Fin M,
                  δ * ∑ g : SignedPerm4, ∫ X, ‖S_g g (dualGridPt M k) * FN X (dualGridPt M k)‖ ^ 2 ∂μ := by
          have hrhs_rew :
              ((1 : ℝ) / ((M : ℝ) ^ 4)) *
                ∑ k : Fin 4 → Fin M,
                  δ * ∑ g : SignedPerm4, ∫ X, ‖S_g g (dualGridPt M k) * FN X (dualGridPt M k)‖ ^ 2 ∂μ =
              δ * ∑ g : SignedPerm4,
                ((1 : ℝ) / ((M : ℝ) ^ 4)) *
                  ∑ k : Fin 4 → Fin M, ∫ X, ‖S_g g (dualGridPt M k) * FN X (dualGridPt M k)‖ ^ 2 ∂μ := by
            rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm ((1 : ℝ) / _) δ,
              mul_assoc, Finset.mul_sum]
          rw [hrhs_rew, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hδ.le
          dsimp only [errSum]
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun g _ => hlhs2 g
        linarith
      -- Rewrite RHS via tsum_finsetSum and avg_exp_dualGrid
      have hrhs_eq :
          ((1 : ℝ) / ((M : ℝ) ^ 4)) *
            ∑ k : Fin 4 → Fin M, (thetaDualQ a (dualGridPt M k)).re * IN (dualGridPt M k) =
          ∑' v : P4, gaussianKernel a v.1 *
            ∑ m ∈ BN, ∑ n ∈ BN, covP4 d (p4Vec (m - n)) *
              (if ∀ j : Fin 4, (M : ℤ) ∣ (p4Coord v + (n - m)) j then (1 : ℝ) else 0) := by
        have hterm_sum : ∀ k : Fin 4 → Fin M,
            Summable (fun v : P4 =>
              ((1 : ℝ) / ((M : ℝ) ^ 4)) *
                (gaussianKernel a v.1 *
                  ((Complex.exp (2 * Real.pi * Complex.I * ((⟪v.1, dualGridPt M k⟫ : ℝ) : ℂ))).re *
                    IN (dualGridPt M k)))) := by
          intro k
          refine Summable.of_norm ?_
          have hle : ∀ v : P4,
              ‖((1 : ℝ) / ((M : ℝ) ^ 4)) *
                (gaussianKernel a v.1 *
                  ((Complex.exp (2 * Real.pi * Complex.I * ((⟪v.1, dualGridPt M k⟫ : ℝ) : ℂ))).re *
                    IN (dualGridPt M k)))‖ ≤
              gaussianKernel a v.1 * (((1 : ℝ) / ((M : ℝ) ^ 4)) * |IN (dualGridPt M k)|) := by
            intro v
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
              abs_of_nonneg hinv_nn, abs_of_nonneg (gaussianKernel_nonneg a v.1)]
            have hre_le : |(Complex.exp (2 * Real.pi * Complex.I * ((⟪v.1, dualGridPt M k⟫ : ℝ) : ℂ))).re| ≤ 1 := by
              calc |(Complex.exp (2 * Real.pi * Complex.I * ((⟪v.1, dualGridPt M k⟫ : ℝ) : ℂ))).re|
                  ≤ ‖Complex.exp (2 * Real.pi * Complex.I * ((⟪v.1, dualGridPt M k⟫ : ℝ) : ℂ))‖ :=
                    Complex.abs_re_le_norm _
                _ = 1 := by
                    rw [Complex.norm_exp]
                    have : (2 * Real.pi * Complex.I * ((⟪v.1, dualGridPt M k⟫ : ℝ) : ℂ)).re = 0 := by
                      simp [Complex.mul_re]
                    rw [this, Real.exp_zero]
            have h1 := mul_le_mul_of_nonneg_right hre_le (abs_nonneg (IN (dualGridPt M k)))
            rw [one_mul] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 (gaussianKernel_nonneg a v.1)
            have h3 := mul_le_mul_of_nonneg_left h2 hinv_nn
            linarith
          exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
            ((summable_gaussian_P4 d.ha).mul_right _)
        have hstep1 :
            ((1 : ℝ) / ((M : ℝ) ^ 4)) *
              ∑ k : Fin 4 → Fin M, (thetaDualQ a (dualGridPt M k)).re * IN (dualGridPt M k) =
            ∑ k : Fin 4 → Fin M, ∑' v : P4,
              ((1 : ℝ) / ((M : ℝ) ^ 4)) *
                (gaussianKernel a v.1 *
                  ((Complex.exp (2 * Real.pi * Complex.I * ((⟪v.1, dualGridPt M k⟫ : ℝ) : ℂ))).re *
                    IN (dualGridPt M k))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [thetaDualQ_re_eq_tsum d.ha (dualGridPt M k), ← tsum_mul_right, ← tsum_mul_left]
          congr 1; funext v; ring
        rw [hstep1, ← Summable.tsum_finsetSum (fun k _ => hterm_sum k)]
        refine tsum_congr fun v => ?_
        -- Compute the inner average over k for fixed v : P4
        have hpull :
            (∑ k : Fin 4 → Fin M,
              ((1 : ℝ) / ((M : ℝ) ^ 4)) *
                (gaussianKernel a v.1 *
                  ((Complex.exp (2 * Real.pi * Complex.I * ((⟪v.1, dualGridPt M k⟫ : ℝ) : ℂ))).re *
                    IN (dualGridPt M k)))) =
            gaussianKernel a v.1 *
              (((1 : ℝ) / ((M : ℝ) ^ 4)) *
                ∑ k : Fin 4 → Fin M,
                  (Complex.exp (2 * Real.pi * Complex.I * ((⟪v.1, dualGridPt M k⟫ : ℝ) : ℂ))).re *
                    IN (dualGridPt M k)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hpull]
        congr 1
        have hinner_avg :
            ((1 : ℝ) / ((M : ℝ) ^ 4)) *
              ∑ k : Fin 4 → Fin M,
                (Complex.exp (2 * Real.pi * Complex.I * ((⟪v.1, dualGridPt M k⟫ : ℝ) : ℂ))).re *
                  IN (dualGridPt M k) =
            ∑ m ∈ BN, ∑ n ∈ BN, covP4 d (p4Vec (m - n)) *
              (if ∀ j : Fin 4, (M : ℤ) ∣ (p4Coord v + (n - m)) j then (1 : ℝ) else 0) := by
          have hC :
              (((1 : ℂ) / ((M : ℂ) ^ 4)) *
                ∑ k : Fin 4 → Fin M,
                  Complex.exp (2 * Real.pi * Complex.I * ((⟪v.1, dualGridPt M k⟫ : ℝ) : ℂ)) *
                    ((IN (dualGridPt M k) : ℝ) : ℂ)) =
              ∑ m ∈ BN, ∑ n ∈ BN, (covP4 d (p4Vec (m - n)) : ℂ) *
                (if ∀ j : Fin 4, (M : ℤ) ∣ (p4Coord v + (n - m)) j then (1 : ℂ) else 0) := by
            simp_rw [hIN_complex]
            rw [Finset.mul_sum]
            calc ∑ k : Fin 4 → Fin M,
                  ((1 : ℂ) / ((M : ℂ) ^ 4)) *
                    (Complex.exp (2 * Real.pi * Complex.I * ((⟪v.1, dualGridPt M k⟫ : ℝ) : ℂ)) *
                      ∑ m ∈ BN, ∑ n ∈ BN, (covP4 d (p4Vec (m - n)) : ℂ) *
                        Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (n - m), dualGridPt M k⟫ : ℝ) : ℂ)))
                = ∑ m ∈ BN, ∑ n ∈ BN, (covP4 d (p4Vec (m - n)) : ℂ) *
                    (((1 : ℂ) / ((M : ℂ) ^ 4)) *
                      ∑ k : Fin 4 → Fin M,
                        Complex.exp (2 * Real.pi * Complex.I *
                          ((⟪p4Vec (p4Coord v + (n - m)), dualGridPt M k⟫ : ℝ) : ℂ))) := by
                  have hterm_eq : ∀ k : Fin 4 → Fin M,
                      ((1 : ℂ) / ((M : ℂ) ^ 4)) *
                        (Complex.exp (2 * Real.pi * Complex.I * ((⟪v.1, dualGridPt M k⟫ : ℝ) : ℂ)) *
                          ∑ m ∈ BN, ∑ n ∈ BN, (covP4 d (p4Vec (m - n)) : ℂ) *
                            Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (n - m), dualGridPt M k⟫ : ℝ) : ℂ))) =
                      ∑ m ∈ BN, ∑ n ∈ BN,
                        (covP4 d (p4Vec (m - n)) : ℂ) * (((1 : ℂ) / ((M : ℂ) ^ 4)) *
                          Complex.exp (2 * Real.pi * Complex.I *
                            ((⟪p4Vec (p4Coord v + (n - m)), dualGridPt M k⟫ : ℝ) : ℂ))) := by
                    intro k
                    simp_rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
                    calc ((1 : ℂ) / ((M : ℂ) ^ 4)) *
                          (Complex.exp (2 * Real.pi * Complex.I * ((⟪v.1, dualGridPt M k⟫ : ℝ) : ℂ)) *
                            ((covP4 d (p4Vec (m - n)) : ℂ) *
                              Complex.exp (2 * Real.pi * Complex.I *
                                ((⟪p4Vec (n - m), dualGridPt M k⟫ : ℝ) : ℂ))))
                        = (covP4 d (p4Vec (m - n)) : ℂ) * (((1 : ℂ) / ((M : ℂ) ^ 4)) *
                            (Complex.exp (2 * Real.pi * Complex.I * ((⟪p4Vec (p4Coord v), dualGridPt M k⟫ : ℝ) : ℂ)) *
                              Complex.exp (2 * Real.pi * Complex.I *
                                ((⟪p4Vec (n - m), dualGridPt M k⟫ : ℝ) : ℂ)))) := by
                          rw [p4Vec_p4Coord]; ring
                      _ = (covP4 d (p4Vec (m - n)) : ℂ) * (((1 : ℂ) / ((M : ℂ) ^ 4)) *
                            Complex.exp (2 * Real.pi * Complex.I *
                              ((⟪p4Vec (p4Coord v + (n - m)), dualGridPt M k⟫ : ℝ) : ℂ))) := by
                          rw [← Complex.exp_add]
                          congr 3
                          rw [p4Vec_add, inner_add_left]
                          push_cast
                          ring
                  simp_rw [hterm_eq]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun m _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun n _ => ?_
                  simp_rw [Finset.mul_sum]
              _ = ∑ m ∈ BN, ∑ n ∈ BN, (covP4 d (p4Vec (m - n)) : ℂ) *
                    (if ∀ j : Fin 4, (M : ℤ) ∣ (p4Coord v + (n - m)) j then (1 : ℂ) else 0) := by
                  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
                  rw [avg_exp_dualGrid M hM_pos]
          have hre := congrArg Complex.re hC
          have hre_lhs :
              (((1 : ℂ) / ((M : ℂ) ^ 4)) *
                ∑ k : Fin 4 → Fin M,
                  Complex.exp (2 * Real.pi * Complex.I * ((⟪v.1, dualGridPt M k⟫ : ℝ) : ℂ)) *
                    ((IN (dualGridPt M k) : ℝ) : ℂ)).re =
              ((1 : ℝ) / ((M : ℝ) ^ 4)) *
                ∑ k : Fin 4 → Fin M,
                  (Complex.exp (2 * Real.pi * Complex.I * ((⟪v.1, dualGridPt M k⟫ : ℝ) : ℂ))).re *
                    IN (dualGridPt M k) := by
            have hcast : ((1 : ℂ) / ((M : ℂ) ^ 4)) = (((1 : ℝ) / ((M : ℝ) ^ 4) : ℝ) : ℂ) := by
              push_cast; rfl
            rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [Complex.mul_re]
          have hre_rhs :
              (∑ m ∈ BN, ∑ n ∈ BN, (covP4 d (p4Vec (m - n)) : ℂ) *
                (if ∀ j : Fin 4, (M : ℤ) ∣ (p4Coord v + (n - m)) j then (1 : ℂ) else 0)).re =
              ∑ m ∈ BN, ∑ n ∈ BN, covP4 d (p4Vec (m - n)) *
                (if ∀ j : Fin 4, (M : ℤ) ∣ (p4Coord v + (n - m)) j then (1 : ℝ) else 0) := by
            rw [Complex.re_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Complex.re_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            split_ifs <;> simp
          linarith
        exact hinner_avg
      linarith
    -- Step 1b: Send M → ∞ for fixed N via dominated convergence on tsum
    let fM : ℕ → P4 → ℝ := fun M v =>
      gaussianKernel a v.1 *
        ∑ m ∈ BN, ∑ n ∈ BN, covP4 d (p4Vec (m - n)) *
          (if ∀ j : Fin 4, (M : ℤ) ∣ (p4Coord v + (n - m)) j then (1 : ℝ) else 0)
    let gLim : P4 → ℝ := fun v =>
      gaussianKernel a v.1 *
        ((((BN.filter fun m => m - p4Coord v ∈ BN).card : ℝ)) * covP4 d v.1)
    have hdom_M : Summable (fun v : P4 => gaussianKernel a v.1 * (((BN.card : ℝ) ^ 2) * K)) :=
      (summable_gaussian_P4 d.ha).mul_right _
    have hbound_M : ∀ᶠ M : ℕ in atTop, ∀ v : P4, ‖fM M v‖ ≤ gaussianKernel a v.1 * (((BN.card : ℝ) ^ 2) * K) := by
      filter_upwards with M v
      dsimp only [fM]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel_nonneg a v.1)]
      refine mul_le_mul_of_nonneg_left ?_ (gaussianKernel_nonneg a v.1)
      calc |∑ m ∈ BN, ∑ n ∈ BN, covP4 d (p4Vec (m - n)) *
              (if ∀ j : Fin 4, (M : ℤ) ∣ (p4Coord v + (n - m)) j then (1 : ℝ) else 0)|
          ≤ ∑ m ∈ BN, |∑ n ∈ BN, covP4 d (p4Vec (m - n)) *
              (if ∀ j : Fin 4, (M : ℤ) ∣ (p4Coord v + (n - m)) j then (1 : ℝ) else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ BN, ∑ n ∈ BN, |covP4 d (p4Vec (m - n)) *
              (if ∀ j : Fin 4, (M : ℤ) ∣ (p4Coord v + (n - m)) j then (1 : ℝ) else 0)| :=
            Finset.sum_le_sum fun m _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ BN, ∑ _n ∈ BN, K := by
            refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_
            split_ifs
            · rw [mul_one]
              exact abs_covP4_le d (p4Vec_mem_P4 (m - n))
            · rw [mul_zero, abs_zero]
              exact hK_nonneg
        _ = ((BN.card : ℝ) ^ 2) * K := by
            simp [sq, mul_assoc]
    have hpt_M : ∀ v : P4, Tendsto (fun M : ℕ => fM M v) atTop (nhds (gLim v)) := by
      intro v
      let Bv : ℕ := (Finset.univ.sup fun j : Fin 4 => (p4Coord v j).natAbs) + N + 2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop Bv] with M hM_ge
      dsimp only [fM, gLim]
      congr 1
      have hterm_eq : ∀ m ∈ BN, ∀ n ∈ BN,
          covP4 d (p4Vec (m - n)) *
            (if ∀ j : Fin 4, (M : ℤ) ∣ (p4Coord v + (n - m)) j then (1 : ℝ) else 0) =
          if n = m - p4Coord v then covP4 d v.1 else 0 := by
        intro m hm n hn
        have hiff : (∀ j : Fin 4, (M : ℤ) ∣ (p4Coord v + (n - m)) j) ↔ n = m - p4Coord v := by
          constructor
          · intro hall
            ext j
            have hlt : |(p4Coord v + (n - m)) j| < (M : ℤ) := by
              rw [mem_intBox4] at hm hn
              have hmj := hm j
              have hnj := hn j
              have hsup : (p4Coord v j).natAbs ≤
                  Finset.univ.sup (fun i : Fin 4 => (p4Coord v i).natAbs) :=
                Finset.le_sup (f := fun i : Fin 4 => (p4Coord v i).natAbs) (Finset.mem_univ j)
              have habs : |p4Coord v j| ≤ ((Finset.univ.sup fun i : Fin 4 => (p4Coord v i).natAbs : ℕ) : ℤ) := by
                have := Int.ofNat_le.mpr hsup
                simpa using this
              have habs' := abs_le.mp habs
              change |p4Coord v j + (n j - m j)| < (M : ℤ)
              rw [abs_lt]
              omega
            obtain ⟨q, hq⟩ := hall j
            rw [hq, abs_mul, abs_of_nonneg (Int.natCast_nonneg M)] at hlt
            have hM_pos : (0 : ℤ) < (M : ℤ) := by omega
            have hq0 : q = 0 := abs_eq_zero.mp (by nlinarith [abs_nonneg q, hM_pos])
            rw [hq0, mul_zero] at hq
            change p4Coord v j + (n j - m j) = 0 at hq
            change n j = m j - p4Coord v j
            omega
          · rintro rfl j
            have : (p4Coord v + (m - p4Coord v - m)) j = 0 := by
              simp only [Pi.add_apply, Pi.sub_apply]
              ring
            rw [this]
            exact dvd_zero _
        split_ifs with h1 h2 h2
        · rw [mul_one]
          have hsub : m - n = p4Coord v := by rw [h2]; abel
          rw [hsub, p4Vec_p4Coord]
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h2) h1
        · rw [mul_zero]
      symm
      calc ∑ m ∈ BN, ∑ n ∈ BN, covP4 d (p4Vec (m - n)) *
              (if ∀ j : Fin 4, (M : ℤ) ∣ (p4Coord v + (n - m)) j then (1 : ℝ) else 0)
          = ∑ m ∈ BN, ∑ n ∈ BN, if n = m - p4Coord v then covP4 d v.1 else 0 := by
            refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => hterm_eq m hm n hn
        _ = ∑ m ∈ BN, if m - p4Coord v ∈ BN then covP4 d v.1 else 0 := by
            refine Finset.sum_congr rfl fun m _ => ?_
            simp
        _ = ((BN.filter fun m => m - p4Coord v ∈ BN).card : ℝ) * covP4 d v.1 := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have htend_M : Tendsto (fun M : ℕ => ∑' v : P4, fM M v) atTop (nhds (∑' v : P4, gLim v)) :=
      tendsto_tsum_of_dominated_convergence hdom_M hpt_M hbound_M
    exact ge_of_tendsto htend_M (by
      filter_upwards [eventually_ge_atTop (N + 4)] with M hM_ge
      exact hM_ineq M hM_ge)
  -- Step 2: Divide by N⁴ and send N → ∞
  let lhsN : ℕ → ℝ := fun N =>
    m₀ * covP4 d 0 + δ * ((((N - 4 : ℕ) : ℝ) ^ 4) / ((N : ℝ) ^ 4)) * errSum
  let rhsTerm : ℕ → P4 → ℝ := fun N v =>
    gaussianKernel a v.1 *
      (((((intBox4 0 (N : ℤ)).filter fun m => m - p4Coord v ∈ intBox4 0 (N : ℤ)).card : ℝ) /
        ((N : ℝ) ^ 4)) * covP4 d v.1)
  have hle_N : ∀ᶠ N : ℕ in atTop, lhsN N ≤ ∑' v : P4, rhsTerm N v := by
    filter_upwards [eventually_ge_atTop 5] with N hN
    have hN4_pos : (0 : ℝ) < (N : ℝ) ^ 4 := by positivity
    have hdiv := div_le_div_of_nonneg_right (hbox_ineq N hN) hN4_pos.le
    have hlhs_eq : (m₀ * ((N : ℝ) ^ 4) * covP4 d 0 + δ * (((N - 4 : ℕ) : ℝ) ^ 4) * errSum) /
        ((N : ℝ) ^ 4) = lhsN N := by
      dsimp only [lhsN]
      have hN4_ne : ((N : ℝ) ^ 4) ≠ 0 := hN4_pos.ne'
      field_simp
    have hrhs_eq :
        (∑' v : P4, gaussianKernel a v.1 *
          ((((intBox4 0 (N : ℤ)).filter fun m => m - p4Coord v ∈ intBox4 0 (N : ℤ)).card : ℝ) *
            covP4 d v.1)) / ((N : ℝ) ^ 4) =
        ∑' v : P4, rhsTerm N v := by
      rw [div_eq_mul_inv, ← tsum_mul_right]
      refine tsum_congr fun v => ?_
      dsimp only [rhsTerm]
      ring
    linarith
  have htend_lhs : Tendsto lhsN atTop (nhds (m₀ * covP4 d 0 + δ * errSum)) := by
    have h : Tendsto (fun N : ℕ => m₀ * covP4 d 0 + δ * ((((N - 4 : ℕ) : ℝ) ^ 4) / ((N : ℝ) ^ 4)) * errSum)
        atTop (nhds (m₀ * covP4 d 0 + (δ * 1) * errSum)) :=
      tendsto_const_nhds.add
        ((tendsto_const_nhds.mul (tendsto_sub_div_pow4 4)).mul tendsto_const_nhds)
    simpa [lhsN] using h
  have hdom_N : Summable (fun v : P4 => gaussianKernel a v.1 * K) :=
    (summable_gaussian_P4 d.ha).mul_right K
  have hbound_N : ∀ᶠ N : ℕ in atTop, ∀ v : P4, ‖rhsTerm N v‖ ≤ gaussianKernel a v.1 * K := by
    filter_upwards [eventually_ge_atTop 1] with N hN v
    dsimp only [rhsTerm]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel_nonneg a v.1), abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (gaussianKernel_nonneg a v.1)
    have hratio_le :
        |(((intBox4 0 (N : ℤ)).filter fun m => m - p4Coord v ∈ intBox4 0 (N : ℤ)).card : ℝ) /
          ((N : ℝ) ^ 4)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      have hcard_le :
          ((intBox4 0 (N : ℤ)).filter fun m => m - p4Coord v ∈ intBox4 0 (N : ℤ)).card ≤ N ^ 4 := by
        calc ((intBox4 0 (N : ℤ)).filter fun m => m - p4Coord v ∈ intBox4 0 (N : ℤ)).card
            ≤ (intBox4 0 (N : ℤ)).card := Finset.card_filter_le _ _
          _ = N ^ 4 := by simpa using card_intBox4_nat 0 N (Nat.zero_le N)
      have hN4_pos : (0 : ℝ) < (N : ℝ) ^ 4 := by positivity
      rw [div_le_one hN4_pos]
      exact_mod_cast hcard_le
    calc |(((intBox4 0 (N : ℤ)).filter fun m => m - p4Coord v ∈ intBox4 0 (N : ℤ)).card : ℝ) /
            ((N : ℝ) ^ 4)| * |covP4 d v.1|
        ≤ 1 * |covP4 d v.1| := mul_le_mul_of_nonneg_right hratio_le (abs_nonneg _)
      _ = |covP4 d v.1| := one_mul _
      _ ≤ K := abs_covP4_le d v.2
  have hpt_N : ∀ v : P4, Tendsto (fun N : ℕ => rhsTerm N v) atTop
      (nhds (gaussianKernel a v.1 * covP4 d v.1)) := by
    intro v
    let B : ℕ := Finset.univ.sup fun j : Fin 4 => (p4Coord v j).natAbs
    have hratio_tend : Tendsto
        (fun N : ℕ =>
          (((intBox4 0 (N : ℤ)).filter fun m => m - p4Coord v ∈ intBox4 0 (N : ℤ)).card : ℝ) /
            ((N : ℝ) ^ 4))
        atTop (nhds (1 : ℝ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_sub_div_pow4 (2 * B))
        tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop (2 * B + 1)] with N hN
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hN4_pos : (0 : ℝ) < (N : ℝ) ^ 4 := pow_pos hN_pos 4
        refine div_le_div_of_nonneg_right ?_ hN4_pos.le
        have hsub : intBox4 (B : ℤ) ((N - B : ℕ) : ℤ) ⊆
            (intBox4 0 (N : ℤ)).filter fun m => m - p4Coord v ∈ intBox4 0 (N : ℤ) := by
          intro m hm
          rw [Finset.mem_filter, mem_intBox4, mem_intBox4]
          rw [mem_intBox4] at hm
          refine ⟨fun j => ?_, fun j => ?_⟩
          · have hmj := hm j
            omega
          · have hmj := hm j
            have hsup : (p4Coord v j).natAbs ≤ B :=
              Finset.le_sup (f := fun i : Fin 4 => (p4Coord v i).natAbs) (Finset.mem_univ j)
            have habs : |p4Coord v j| ≤ (B : ℤ) := by
              have := Int.ofNat_le.mpr hsup
              simpa using this
            have habs' := abs_le.mp habs
            change 0 ≤ m j - p4Coord v j ∧ m j - p4Coord v j < (N : ℤ)
            omega
        have hcard_le := Finset.card_le_card hsub
        rw [card_intBox4_nat B (N - B) (by omega)] at hcard_le
        have hsub_eq : N - B - B = N - 2 * B := by omega
        rw [hsub_eq] at hcard_le
        exact_mod_cast hcard_le
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hN4_pos : (0 : ℝ) < (N : ℝ) ^ 4 := by positivity
        rw [div_le_one hN4_pos]
        have hcard_le :
            ((intBox4 0 (N : ℤ)).filter fun m => m - p4Coord v ∈ intBox4 0 (N : ℤ)).card ≤ N ^ 4 := by
          calc ((intBox4 0 (N : ℤ)).filter fun m => m - p4Coord v ∈ intBox4 0 (N : ℤ)).card
              ≤ (intBox4 0 (N : ℤ)).card := Finset.card_filter_le _ _
            _ = N ^ 4 := by simpa using card_intBox4_nat 0 N (Nat.zero_le N)
        exact_mod_cast hcard_le
    have h : Tendsto (fun N : ℕ => rhsTerm N v) atTop
        (nhds (gaussianKernel a v.1 * (1 * covP4 d v.1))) :=
      tendsto_const_nhds.mul (hratio_tend.mul tendsto_const_nhds)
    simpa [rhsTerm] using h
  have htend_rhs : Tendsto (fun N : ℕ => ∑' v : P4, rhsTerm N v) atTop
      (nhds (∑' v : P4, gaussianKernel a v.1 * covP4 d v.1)) :=
    tendsto_tsum_of_dominated_convergence hdom_N hpt_N hbound_N
  have hfinal : m₀ * covP4 d 0 + δ * errSum ≤
      ∑' v : P4, gaussianKernel a v.1 * covP4 d v.1 :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs hle_N
  rw [covP4_zero, tsum_gaussian_mul_covP4] at hfinal
  dsimp only [errSum] at hfinal
  have hE : energyD4 a = 1 / 4 * (thetaDualQ a 0).re + 3 / 4 * m₀ - 1 := by
    unfold energyD4
    linarith [htheta_eq]
  have hident :
      occP d * (occP d - 1 / 4) * ((thetaDualQ a 0).re - m₀) +
        occP d * m₀ * C +
        δ * ∑ g : SignedPerm4,
          ∫ X, ((∑ i : Fin 4, nSite d (applySignedPerm4 g (tetraH i)) X) - 4 * occP d) ^ 2 ∂μ -
        occP d * (A_ka - energyD4 a) =
      (m₀ * (occP d * (1 - occP d + C)) +
        δ * ∑ g : SignedPerm4,
          ∫ X, ((∑ i : Fin 4, nSite d (applySignedPerm4 g (tetraH i)) X) - 4 * occP d) ^ 2 ∂μ) -
      (occP d * (1 + A_ka) - occP d ^ 2 * (thetaDualQ a 0).re) := by
    rw [hE]
    ring
  linarith [hfinal, hident]

/-! ## Section 5: Deterministic Algebraic Rigidity on `P₄` -/

/-- `D4` is closed under addition, negation, and `ℤ`-scalar multiplication; here we record the
explicit 4-generator decomposition of `D₄` over `ℤ`. -/
private theorem mem_D4_decomp {v : E4} (hv : v ∈ D4) :
    ∃ a b c e : ℤ,
      v = (a : ℝ) • (stdBasis4 0 - stdBasis4 1) +
          (b : ℝ) • (stdBasis4 1 - stdBasis4 2) +
          (c : ℝ) • (stdBasis4 2 - stdBasis4 3) +
          (e : ℝ) • (stdBasis4 2 + stdBasis4 3) := by
  choose k hk using hv.1
  obtain ⟨m, hm⟩ := hv.2
  have hsum : k 0 + k 1 + k 2 + k 3 = 2 * m := by
    have hR : (k 0 : ℝ) + (k 1 : ℝ) + (k 2 : ℝ) + (k 3 : ℝ) = 2 * (m : ℝ) := by
      simpa [Fin.sum_univ_four, hk] using hm
    exact_mod_cast hR
  refine ⟨k 0, k 0 + k 1, m - k 3, m, ?_⟩
  ext i
  fin_cases i
  · simp [stdBasis4, hk 0]
  · simp [stdBasis4, hk 1]
  · simp [stdBasis4, hk 2]
    have hk2 : (k 2 : ℝ) = 2 * (m : ℝ) - (k 0 : ℝ) - (k 1 : ℝ) - (k 3 : ℝ) := by
      have : k 2 = 2 * m - k 0 - k 1 - k 3 := by omega
      rw [this]; push_cast; ring
    rw [hk2]
    ring
  · simp [stdBasis4, hk 3]

/-- Every element of `P₄` lies in a coset `tetraH j + D₄`. -/
private theorem exists_tetraH_sub_mem_D4 {x : E4} (hx : x ∈ P4) :
    ∃ j : Fin 4, x - tetraH j ∈ D4 := by
  rcases hx with hI | hH
  · choose k hk using hI
    let s : ℤ := k 0 + k 1 + k 2 + k 3
    rcases Int.even_or_odd s with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨0, ?_⟩
      refine ⟨fun i => ⟨k i, by simp [tetraH, hk i]⟩, ⟨m, ?_⟩⟩
      simp only [tetraH, sub_zero, Fin.sum_univ_four, hk]
      have hR : (k 0 : ℝ) + (k 1 : ℝ) + (k 2 : ℝ) + (k 3 : ℝ) = 2 * (m : ℝ) := by
        have : s = 2 * m := by omega
        exact_mod_cast this
      exact hR
    · refine ⟨1, ?_⟩
      refine ⟨fun i => ?_, ⟨m, ?_⟩⟩
      · fin_cases i
        · exact ⟨k 0 - 1, by simp [tetraH, stdBasis4, hk 0]⟩
        · exact ⟨k 1, by simp [tetraH, stdBasis4, hk 1]⟩
        · exact ⟨k 2, by simp [tetraH, stdBasis4, hk 2]⟩
        · exact ⟨k 3, by simp [tetraH, stdBasis4, hk 3]⟩
      · simp [tetraH, stdBasis4, Fin.sum_univ_four, hk]
        have hR : (k 0 : ℝ) + (k 1 : ℝ) + (k 2 : ℝ) + (k 3 : ℝ) = 2 * (m : ℝ) + 1 := by
          have : s = 2 * m + 1 := by omega
          exact_mod_cast this
        linarith
  · choose k hk using hH
    let s : ℤ := k 0 + k 1 + k 2 + k 3
    rcases Int.even_or_odd s with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨2, ?_⟩
      refine ⟨fun i => ⟨k i, by simp [tetraH, halfVec, hk i]⟩, ⟨m, ?_⟩⟩
      simp [tetraH, halfVec, Fin.sum_univ_four, hk]
      have hR : (k 0 : ℝ) + (k 1 : ℝ) + (k 2 : ℝ) + (k 3 : ℝ) = 2 * (m : ℝ) := by
        have : s = 2 * m := by omega
        exact_mod_cast this
      linarith
    · refine ⟨3, ?_⟩
      refine ⟨fun i => ?_, ⟨m + 1, ?_⟩⟩
      · fin_cases i
        · exact ⟨k 0, by simp [tetraH, halfVec, stdBasis4, hk 0]⟩
        · exact ⟨k 1 + 1, by simp [tetraH, halfVec, stdBasis4, hk 1]; ring⟩
        · exact ⟨k 2, by simp [tetraH, halfVec, stdBasis4, hk 2]⟩
        · exact ⟨k 3, by simp [tetraH, halfVec, stdBasis4, hk 3]⟩
      · simp [tetraH, halfVec, stdBasis4, Fin.sum_univ_four, hk]
        have hR : (k 0 : ℝ) + (k 1 : ℝ) + (k 2 : ℝ) + (k 3 : ℝ) = 2 * (m : ℝ) + 1 := by
          have : s = 2 * m + 1 := by omega
          exact_mod_cast this
        linarith

/-- If a function `f : E4 → ℕ` on `P₄` is periodic under `v ∈ P₄`, it is periodic under `k • v`
for every `k : ℤ`. -/
private theorem periodic_zsmul {f : E4 → ℕ} {v : E4} (hv : v ∈ P4)
    (hper : ∀ x ∈ P4, f (x + v) = f x) (k : ℤ) :
    ∀ x ∈ P4, f (x + (k : ℝ) • v) = f x := by
  have hneg : ∀ x ∈ P4, f (x - v) = f x := fun x hx => by
    have := hper (x - v) (P4Submodule.sub_mem hx hv)
    simpa [sub_add_cancel] using this.symm
  induction k using Int.induction_on with
  | zero =>
    intro x _
    simp
  | succ n ih =>
    intro x hx
    have hstep : x + (((n : ℤ) + 1 : ℤ) : ℝ) • v = (x + ((n : ℤ) : ℝ) • v) + v := by
      rw [Int.cast_add, Int.cast_one, add_smul, one_smul, add_assoc]
    have hmem : ((n : ℤ) : ℝ) • v ∈ P4 := by
      rw [Int.cast_smul_eq_zsmul ℝ]
      exact P4Submodule.smul_mem (n : ℤ) hv
    rw [hstep, hper _ (P4Submodule.add_mem hx hmem), ih x hx]
  | pred n ih =>
    intro x hx
    have hstep : x + ((-(n : ℤ) - 1 : ℤ) : ℝ) • v = (x + ((-(n : ℤ) : ℤ) : ℝ) • v) - v := by
      rw [Int.cast_sub, Int.cast_one, sub_smul, one_smul, add_sub_assoc]
    have hmem : ((-(n : ℤ) : ℤ) : ℝ) • v ∈ P4 := by
      rw [Int.cast_smul_eq_zsmul ℝ]
      exact P4Submodule.smul_mem (-(n : ℤ)) hv
    rw [hstep, hneg _ (P4Submodule.add_mem hx hmem), ih x hx]

/-- Deterministic rigidity: a counting configuration supported on `s + P₄` whose every shifted
signed-permuted tetrahedron `s + x + g(H)` has total multiplicity `1` is a simple translate of `D₄`. -/
private theorem rigid_of_unit_tetra_sum {X : CountingConfig} {s : E4}
    (hsupp : ∀ y : E4, X.mult y ≠ 0 → y - s ∈ P4)
    (htetra : ∀ x ∈ P4, ∀ g : SignedPerm4,
      ∑ i : Fin 4, X.mult (s + (x + applySignedPerm4 g (tetraH i))) = 1) :
    X.IsTranslateOfOrientedD4 (LinearIsometryEquiv.refl ℝ E4) := by
  let f : E4 → ℕ := fun x => X.mult (s + x)
  -- Swap 0 and 2 leaves tetraH 0, 2, 3 fixed, giving f(x + g(e_0) - g'(e_0)) = f(x)
  have hswap_per : ∀ (g : SignedPerm4),
      let g' : SignedPerm4 := (Equiv.swap 0 2 * g.1, g.2)
      ∀ x ∈ P4,
        f (x + (applySignedPerm4 g (stdBasis4 0) - applySignedPerm4 g' (stdBasis4 0))) = f x := by
    intro g g' x hx
    have hfix : ∀ i : Fin 4, i ≠ 1 → applySignedPerm4 g' (tetraH i) = applySignedPerm4 g (tetraH i) := by
      intro i hi
      ext k
      have hcoord : ∀ x : E4,
          (applySignedPerm4 g' x) k = (if g.2 k then (1 : ℝ) else -1) * x (Equiv.swap 0 2 (g.1 k)) ∧
          (applySignedPerm4 g x) k = (if g.2 k then (1 : ℝ) else -1) * x (g.1 k) := fun x => by
        constructor <;> simp [applySignedPerm4, g']
      rw [(hcoord (tetraH i)).1, (hcoord (tetraH i)).2]
      congr 1
      fin_cases i
      · simp [tetraH]
      · exact absurd rfl hi
      · simp [tetraH, halfVec]
      · have h1 : (Equiv.swap (0 : Fin 4) 2) (g.1 k) = 1 ↔ g.1 k = 1 := by
          generalize g.1 k = r
          fin_cases r <;> decide
        simp [tetraH, halfVec, stdBasis4, h1]
    let y : E4 := x - applySignedPerm4 g' (stdBasis4 0)
    have hy : y ∈ P4 := P4Submodule.sub_mem hx (applySignedPerm4_mem_P4 g' (tetraH_mem_P4 1))
    have h1 := htetra y hy g
    have h2 := htetra y hy g'
    simp only [Fin.sum_univ_four] at h1 h2
    rw [hfix 0 (by decide), hfix 2 (by decide), hfix 3 (by decide)] at h2
    have heq : f (y + applySignedPerm4 g (tetraH 1)) = f (y + applySignedPerm4 g' (tetraH 1)) := by
      dsimp only [f]
      omega
    have harg1 : y + applySignedPerm4 g (tetraH 1) =
        x + (applySignedPerm4 g (stdBasis4 0) - applySignedPerm4 g' (stdBasis4 0)) := by
      dsimp only [y, tetraH]; abel
    have harg2 : y + applySignedPerm4 g' (tetraH 1) = x := by
      dsimp only [y, tetraH]; abel
    rw [harg1, harg2] at heq
    exact heq
  -- Deduce periodicity along the four generators of D₄
  have hper_01 : ∀ x ∈ P4, f (x + (stdBasis4 0 - stdBasis4 1)) = f x := by
    have h := hswap_per (Equiv.swap 1 2, fun _ => true)
    have hv : applySignedPerm4 (Equiv.swap 1 2, fun _ => true) (stdBasis4 0) -
        applySignedPerm4 (Equiv.swap 0 2 * Equiv.swap 1 2, fun _ => true) (stdBasis4 0) =
        stdBasis4 0 - stdBasis4 1 := by
      ext k; fin_cases k <;> simp [applySignedPerm4, stdBasis4, Equiv.swap_apply_def]
    intro x hx
    rw [← hv]
    exact h x hx
  have hper_12 : ∀ x ∈ P4, f (x + (stdBasis4 1 - stdBasis4 2)) = f x := by
    have h := hswap_per (Equiv.swap 0 1, fun _ => true)
    have hv : applySignedPerm4 (Equiv.swap 0 1, fun _ => true) (stdBasis4 0) -
        applySignedPerm4 (Equiv.swap 0 2 * Equiv.swap 0 1, fun _ => true) (stdBasis4 0) =
        stdBasis4 1 - stdBasis4 2 := by
      ext k; fin_cases k <;> simp [applySignedPerm4, stdBasis4, Equiv.swap_apply_def]
    intro x hx
    rw [← hv]
    exact h x hx
  have hper_23 : ∀ x ∈ P4, f (x + (stdBasis4 2 - stdBasis4 3)) = f x := by
    have h := hswap_per (Equiv.swap 2 3 * Equiv.swap 0 2, fun _ => true)
    have hv : applySignedPerm4 (Equiv.swap 2 3 * Equiv.swap 0 2, fun _ => true) (stdBasis4 0) -
        applySignedPerm4 (Equiv.swap 0 2 * (Equiv.swap 2 3 * Equiv.swap 0 2), fun _ => true) (stdBasis4 0) =
        stdBasis4 2 - stdBasis4 3 := by
      ext k; fin_cases k <;> simp [applySignedPerm4, stdBasis4, Equiv.swap_apply_def]
    intro x hx
    rw [← hv]
    exact h x hx
  have hper_23p : ∀ x ∈ P4, f (x + (stdBasis4 2 + stdBasis4 3)) = f x := by
    have h := hswap_per (Equiv.swap 2 3 * Equiv.swap 0 2, fun i => decide (i ≠ 3))
    have hv : applySignedPerm4 (Equiv.swap 2 3 * Equiv.swap 0 2, fun i => decide (i ≠ 3)) (stdBasis4 0) -
        applySignedPerm4 (Equiv.swap 0 2 * (Equiv.swap 2 3 * Equiv.swap 0 2), fun i => decide (i ≠ 3)) (stdBasis4 0) =
        stdBasis4 2 + stdBasis4 3 := by
      ext k; fin_cases k <;> simp [applySignedPerm4, stdBasis4, Equiv.swap_apply_def]
    intro x hx
    rw [← hv]
    exact h x hx
  have hstd_mem : ∀ j : Fin 4, stdBasis4 j ∈ P4 := fun j =>
    Or.inl fun i => if h : i = j then ⟨1, by simp [stdBasis4, h]⟩ else ⟨0, by simp [stdBasis4, h]⟩
  -- Deduce full D₄-periodicity of f on P₄
  have hper_D4 : ∀ x ∈ P4, ∀ v ∈ D4, f (x + v) = f x := by
    intro x hx v hv
    obtain ⟨a, b, c, e, rfl⟩ := mem_D4_decomp hv
    have hv01 : stdBasis4 0 - stdBasis4 1 ∈ P4 := P4Submodule.sub_mem (hstd_mem 0) (hstd_mem 1)
    have hv12 : stdBasis4 1 - stdBasis4 2 ∈ P4 := P4Submodule.sub_mem (hstd_mem 1) (hstd_mem 2)
    have hv23 : stdBasis4 2 - stdBasis4 3 ∈ P4 := P4Submodule.sub_mem (hstd_mem 2) (hstd_mem 3)
    have hv23p : stdBasis4 2 + stdBasis4 3 ∈ P4 := P4Submodule.add_mem (hstd_mem 2) (hstd_mem 3)
    have hzmem : ∀ (k : ℤ) {w : E4}, w ∈ P4 → (k : ℝ) • w ∈ P4 := fun k w hw => by
      simpa [Int.cast_smul_eq_zsmul ℝ] using P4Submodule.smul_mem k hw
    have hassoc : x + ((a : ℝ) • (stdBasis4 0 - stdBasis4 1) +
          (b : ℝ) • (stdBasis4 1 - stdBasis4 2) +
          (c : ℝ) • (stdBasis4 2 - stdBasis4 3) +
          (e : ℝ) • (stdBasis4 2 + stdBasis4 3)) =
        (((x + (a : ℝ) • (stdBasis4 0 - stdBasis4 1)) +
          (b : ℝ) • (stdBasis4 1 - stdBasis4 2)) +
          (c : ℝ) • (stdBasis4 2 - stdBasis4 3)) +
          (e : ℝ) • (stdBasis4 2 + stdBasis4 3) := by abel
    rw [hassoc]
    rw [periodic_zsmul hv23p hper_23p e _
      (P4Submodule.add_mem (P4Submodule.add_mem (P4Submodule.add_mem hx (hzmem a hv01)) (hzmem b hv12)) (hzmem c hv23))]
    rw [periodic_zsmul hv23 hper_23 c _
      (P4Submodule.add_mem (P4Submodule.add_mem hx (hzmem a hv01)) (hzmem b hv12))]
    rw [periodic_zsmul hv12 hper_12 b _ (P4Submodule.add_mem hx (hzmem a hv01))]
    rw [periodic_zsmul hv01 hper_01 a x hx]
  -- Pick the unique occupied coset representative i₀ ∈ Fin 4
  have hsum0 : ∑ i : Fin 4, f (tetraH i) = 1 := by
    have h := htetra 0 P4Submodule.zero_mem (1, fun _ => true)
    have hfix : ∀ i : Fin 4, applySignedPerm4 (1, fun _ => true) (tetraH i) = tetraH i := by
      intro i; ext k; simp [applySignedPerm4]
    simpa [f, hfix] using h
  have hex : ∃ i₀ : Fin 4, f (tetraH i₀) = 1 ∧ ∀ j : Fin 4, j ≠ i₀ → f (tetraH j) = 0 := by
    rw [Fin.sum_univ_four] at hsum0
    by_cases h0 : f (tetraH 0) = 1
    · refine ⟨0, h0, fun j hj => by fin_cases j <;> simp_all <;> omega⟩
    · by_cases h1 : f (tetraH 1) = 1
      · refine ⟨1, h1, fun j hj => by fin_cases j <;> simp_all <;> omega⟩
      · by_cases h2 : f (tetraH 2) = 1
        · refine ⟨2, h2, fun j hj => by fin_cases j <;> simp_all <;> omega⟩
        · refine ⟨3, by omega, fun j hj => by fin_cases j <;> simp_all <;> omega⟩
  obtain ⟨i₀, hi₀_one, hi₀_zero⟩ := hex
  refine ⟨s + tetraH i₀, fun y => ?_⟩
  classical
  by_cases hy : y ∈ (fun v => s + tetraH i₀ + LinearIsometryEquiv.refl ℝ E4 v) '' D4
  · simp only [hy, ↓reduceIte]
    rcases hy with ⟨v, hvD, rfl⟩
    dsimp only
    have harg : s + tetraH i₀ + LinearIsometryEquiv.refl ℝ E4 v = s + (tetraH i₀ + v) := by
      simp [add_assoc]
    rw [harg]
    exact (hper_D4 (tetraH i₀) (tetraH_mem_P4 i₀) v hvD).trans hi₀_one
  · simp only [hy, ↓reduceIte]
    by_contra hne
    have hys : y - s ∈ P4 := hsupp y hne
    obtain ⟨j, hjD⟩ := exists_tetraH_sub_mem_D4 hys
    have hfy : X.mult y = f (tetraH j) := by
      have hy_eq : y = s + (tetraH j + (y - s - tetraH j)) := by abel
      rw [hy_eq]
      exact hper_D4 (tetraH j) (tetraH_mem_P4 j) (y - s - tetraH j) hjD
    have hj_eq : j = i₀ := by
      by_contra hji
      exact hne (hfy.trans (hi₀_zero j hji))
    subst hj_eq
    apply hy
    exact ⟨y - s - tetraH j, hjD, by simp⟩

/-! ## Section 6: Main Theorem -/

/-- §4 Dual-grid occupation bound and equality classification on `P₄`. -/
theorem dual_grid_occupation_proof
    (hAH : InputAH)
    {μ : Measure CountingConfig} {a q C U A_ka : ℝ}
    (d : StationaryLatticeData P4Submodule μ a q C U A_ka) :
    energyD4 a ≤ A_ka ∧
    (A_ka ≤ energyD4 a →
      q = (1 / 2 : ℝ) ∧
      ∀ᵐ X ∂μ, X.IsTranslateOfOrientedD4 (LinearIsometryEquiv.refl ℝ E4)) := by
  obtain ⟨m₀, δ, hm₀, hδ, hm₀_lt, hdef⟩ := spectral_deficit_inequality hAH d
  have hp_ge : (1 / 4 : ℝ) ≤ occP d := occP_ge_quarter d
  have hp_pos : 0 < occP d := occP_pos d
  have hterm1 : 0 ≤ occP d * (occP d - 1 / 4) * ((thetaDualQ a 0).re - m₀) :=
    mul_nonneg (mul_nonneg hp_pos.le (by linarith)) (by linarith)
  have hterm2 : 0 ≤ occP d * m₀ * C :=
    mul_nonneg (mul_nonneg hp_pos.le hm₀.le) d.hC
  have hterm3_each : ∀ g : SignedPerm4,
      0 ≤ ∫ X, ((∑ i : Fin 4, nSite d (applySignedPerm4 g (tetraH i)) X) - 4 * occP d) ^ 2 ∂μ :=
    fun _ => integral_nonneg fun _ => sq_nonneg _
  have hterm3 : 0 ≤ δ * ∑ g : SignedPerm4,
      ∫ X, ((∑ i : Fin 4, nSite d (applySignedPerm4 g (tetraH i)) X) - 4 * occP d) ^ 2 ∂μ :=
    mul_nonneg hδ.le (Finset.sum_nonneg fun g _ => hterm3_each g)
  have hle : energyD4 a ≤ A_ka := by
    have : 0 ≤ occP d * (A_ka - energyD4 a) := by linarith
    nlinarith
  refine ⟨hle, fun hge => ?_⟩
  have hdiff0 : occP d * (A_ka - energyD4 a) = 0 := by
    have : A_ka - energyD4 a = 0 := by linarith
    rw [this, mul_zero]
  have hz1 : occP d * (occP d - 1 / 4) * ((thetaDualQ a 0).re - m₀) = 0 := by linarith
  have hz3 : δ * ∑ g : SignedPerm4,
      ∫ X, ((∑ i : Fin 4, nSite d (applySignedPerm4 g (tetraH i)) X) - 4 * occP d) ^ 2 ∂μ = 0 := by
    linarith
  have hp_eq : occP d = 1 / 4 := by
    have hne : occP d * ((thetaDualQ a 0).re - m₀) ≠ 0 :=
      mul_ne_zero hp_pos.ne' (by linarith)
    have : (occP d - 1 / 4) * (occP d * ((thetaDualQ a 0).re - m₀)) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_right hne
    linarith
  have hq_eq : q = 1 / 2 := by
    have := occP_eq_half_q d
    linarith
  refine ⟨hq_eq, ?_⟩
  have hsum_zero : ∑ g : SignedPerm4,
      ∫ X, ((∑ i : Fin 4, nSite d (applySignedPerm4 g (tetraH i)) X) - 4 * occP d) ^ 2 ∂μ = 0 :=
    (mul_eq_zero.mp hz3).resolve_left hδ.ne'
  have heach_zero : ∀ g : SignedPerm4,
      ∫ X, ((∑ i : Fin 4, nSite d (applySignedPerm4 g (tetraH i)) X) - 4 * occP d) ^ 2 ∂μ = 0 := by
    intro g
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun g' _ => hterm3_each g')).mp hsum_zero g
      (Finset.mem_univ g)
  have hae_each : ∀ (x : P4Submodule) (g : SignedPerm4),
      ∀ᵐ X ∂μ, ∑ i : Fin 4, X.mult (d.shift X + (x.1 + applySignedPerm4 g (tetraH i))) = 1 := by
    intro x g
    have hint0 :
        ∫ X, ((∑ i : Fin 4, nSite d (x.1 + applySignedPerm4 g (tetraH i)) X) - 4 * occP d) ^ 2 ∂μ = 0 := by
      rw [integral_tetra_sq_shift d x.1 x.2 g]
      exact heach_zero g
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (integrable_tetra_sq d x.1 x.2 g)).mp hint0
    filter_upwards [hae0] with X hX
    change ((∑ i : Fin 4, (X.mult (d.shift X + (x.1 + applySignedPerm4 g (tetraH i))) : ℝ)) -
      4 * occP d) ^ 2 = 0 at hX
    have h4p : 4 * occP d = 1 := by linarith
    rw [h4p] at hX
    have hsub0 : (∑ i : Fin 4, (X.mult (d.shift X + (x.1 + applySignedPerm4 g (tetraH i))) : ℝ)) - 1 = 0 :=
      sq_eq_zero_iff.mp hX
    have hR : ((∑ i : Fin 4, X.mult (d.shift X + (x.1 + applySignedPerm4 g (tetraH i))) : ℕ) : ℝ) =
        (1 : ℕ) := by
      push_cast
      linarith
    exact_mod_cast hR
  have : Countable P4Submodule := Countable.of_equiv _ p4ZBasis.equivFun.symm.toEquiv
  have hae_all : ∀ᵐ X ∂μ, ∀ (x : P4Submodule) (g : SignedPerm4),
      ∑ i : Fin 4, X.mult (d.shift X + (x.1 + applySignedPerm4 g (tetraH i))) = 1 := by
    rw [ae_all_iff]
    intro x
    rw [ae_all_iff]
    intro g
    exact hae_each x g
  filter_upwards [d.ae_supported, hae_all] with X hsupp htetra
  exact rigid_of_unit_tetra_sum hsupp (fun x hx g => htetra ⟨x, hx⟩ g)

end LocalSqDist
