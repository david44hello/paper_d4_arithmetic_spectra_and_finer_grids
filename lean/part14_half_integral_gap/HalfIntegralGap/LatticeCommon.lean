-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HalfIntegralGap.Statements

/-!
# Shared Lattice, Dual Basis, and Reciprocal Gap Helpers

Provides `gramMatrix_det_pos`, `dualBasis`, `dualBasis_inner`, `dualBasis_linearIndependent`,
`dualBasis_span_eq_dualLattice`, `gramMatrix_dualBasis`, and `ArrayHasUnitGapForBasis`
shared across §§2–5.
-/

@[expose] public section
noncomputable section

namespace HalfIntegralGap.LatticeCommon

open Real
open scoped InnerProductSpace Matrix Classical

/-- The `4 × 4` basis matrix whose columns are the coordinates of `b`. -/
def basisMatrix (b : Fin 4 → E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => b j i

lemma gramMatrix_eq_transpose_mul (b : Fin 4 → E4) :
    gramMatrix b = (basisMatrix b)ᵀ * basisMatrix b := by
  ext i j
  simp only [gramMatrix, basisMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma gramMatrix_symm (b : Fin 4 → E4) : (gramMatrix b)ᵀ = gramMatrix b := by
  ext i j; simp [gramMatrix, real_inner_comm]

lemma basisMatrix_det_ne_zero (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) :
    (basisMatrix b).det ≠ 0 := by
  intro hdet
  have hker : ∃ c : Fin 4 → ℝ, c ≠ 0 ∧ (basisMatrix b).mulVec c = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨c, hc_ne, hmul⟩ := hker
  have hlin : ∑ j : Fin 4, c j • b j = 0 := by
    ext i
    have hi := congr_fun hmul i
    simp only [Matrix.mulVec, dotProduct, basisMatrix, Matrix.of_apply, Pi.zero_apply] at hi
    simpa [mul_comm] using hi
  have h0 : ∀ j, c j = 0 := fun j =>
    (Fintype.linearIndependent_iff.mp hb c hlin) j
  exact hc_ne (funext h0)

/-- The Gram matrix of a linearly independent 4-tuple in `E4` has strictly positive determinant. -/
lemma gramMatrix_det_pos (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) :
    0 < (gramMatrix b).det := by
  rw [gramMatrix_eq_transpose_mul, Matrix.det_mul, Matrix.det_transpose, ← sq]
  exact sq_pos_of_ne_zero (basisMatrix_det_ne_zero b hb)

lemma gramMatrix_isUnit (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) :
    IsUnit (gramMatrix b).det :=
  (gramMatrix_det_pos b hb).ne'.isUnit

/-- The dual basis `b* : Fin 4 → E4` of a linearly independent basis `b : Fin 4 → E4`,
satisfying `⟪b*_i, b_j⟫_ℝ = δ_{ij}`. -/
def dualBasis (b : Fin 4 → E4) (_hb : LinearIndependent ℝ b) : Fin 4 → E4 :=
  let Ginv : Matrix (Fin 4) (Fin 4) ℝ := (gramMatrix b)⁻¹
  fun i => ∑ k : Fin 4, Ginv i k • b k

lemma dualBasis_inner (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) (i j : Fin 4) :
    ⟪dualBasis b hb i, b j⟫_ℝ = if i = j then 1 else 0 := by
  unfold dualBasis
  rw [sum_inner]
  have hmul : ∑ k : Fin 4, ⟪(gramMatrix b)⁻¹ i k • b k, b j⟫_ℝ =
      ((gramMatrix b)⁻¹ * gramMatrix b) i j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_left]; rfl
  rw [hmul, Matrix.nonsing_inv_mul _ (gramMatrix_isUnit b hb), Matrix.one_apply]

lemma dualBasis_linearIndependent (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) :
    LinearIndependent ℝ (dualBasis b hb) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h0 : ⟪∑ i : Fin 4, c i • dualBasis b hb i, b j⟫_ℝ = 0 := by
    rw [hc, inner_zero_left]
  rw [sum_inner] at h0
  simp only [real_inner_smul_left, dualBasis_inner, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
  exact h0

lemma gramMatrix_dualBasis (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) :
    gramMatrix (dualBasis b hb) = (gramMatrix b)⁻¹ := by
  ext i j
  change ⟪dualBasis b hb i, dualBasis b hb j⟫_ℝ = (gramMatrix b)⁻¹ i j
  conv_lhs => rhs; unfold dualBasis
  rw [inner_sum]
  simp only [real_inner_smul_right, dualBasis_inner, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsym : ((gramMatrix b)⁻¹)ᵀ = (gramMatrix b)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, gramMatrix_symm]
  exact congr_fun (congr_fun hsym i) j

lemma dualBasis_span_eq_dualLattice (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) :
    latticeSpan (dualBasis b hb) = dualLattice b := by
  ext w
  constructor
  · rintro ⟨n, rfl⟩ j
    refine ⟨n j, ?_⟩
    unfold latticeShift
    rw [sum_inner]
    simp only [real_inner_smul_left, dualBasis_inner, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · intro hw
    choose n hn using hw
    refine ⟨n, ?_⟩
    -- Both w and latticeShift (dualBasis b hb) n have the same inner products with every b j
    let diff : E4 := w - latticeShift (dualBasis b hb) n
    have hdiff_orth : ∀ j : Fin 4, ⟪diff, b j⟫_ℝ = 0 := fun j => by
      rw [inner_sub_left, hn j]
      unfold latticeShift
      rw [sum_inner]
      simp only [real_inner_smul_left, dualBasis_inner, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
    -- Since b is a basis of E4 (4 linearly independent vectors in dim 4), diff = 0
    have hspan : Submodule.span ℝ (Set.range b) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hb, Fintype.card_fin, finrank_euclideanSpace_fin]
    have hmem : diff ∈ Submodule.span ℝ (Set.range b) := hspan ▸ Submodule.mem_top
    have hnorm0 : ⟪diff, diff⟫_ℝ = 0 := by
      refine Submodule.span_induction (p := fun x _ => ⟪diff, x⟫_ℝ = 0) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨j, rfl⟩; exact hdiff_orth j
      · exact inner_zero_right diff
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro r x _ hx; rw [real_inner_smul_right, hx, mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm0)

/-- Unit Fourier gap condition for an occupation array `a : ℤ⁴ → ℤ` on `M / 2` expressed in
basis coordinates `b` of `M`: every frequency `x ∈ ArraySupp a` outside `ℤ⁴` has every lift
`∑_i 2(x_i - m_i) b*_i` of squared norm at least `1`. -/
def ArrayHasUnitGapForBasis (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (a : (Fin 4 → ℤ) → ℤ) : Prop :=
  ∀ x : Fin 4 → ℝ, x ∈ ArraySupp a →
    (∃ i : Fin 4, ∀ m : ℤ, x i ≠ (m : ℝ)) →
    ∀ m : Fin 4 → ℤ, (1 : ℝ) ≤ ‖∑ i : Fin 4, (2 * (x i - (m i : ℝ))) • dualBasis b hb i‖ ^ 2

/-- Every point `x ∈ ℝ^d` outside `ℤ^d` fails to be an integer vector. -/
def NotIntVec {d : ℕ} (x : Fin d → ℝ) : Prop :=
  ∃ i : Fin d, ∀ m : ℤ, x i ≠ (m : ℝ)

end HalfIntegralGap.LatticeCommon
