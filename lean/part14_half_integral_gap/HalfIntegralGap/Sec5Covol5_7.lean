-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HalfIntegralGap.Statements
public import HalfIntegralGap.LatticeCommon
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Section 5: Covolumes Five and Seven

Proves:
1. `sec5_covol5_excluded`: At covolume `5`, roots of `H = √5 M*` span `A₂`, the projection
   off `A₂` is triangular of minimum squared length `10/3`, giving `Q(t, s) ≥ 7/40 > 1/8`
   and three order-2 tests covering all dyadic supporting points, contradicting `5/32`.
2. `sec5_covol7_lattice`: At covolume `7` (`7 M* ⊆ M`), both `M` and `√7 M*` possess a basis
   with Gram matrix `B ⊕ B` where `B = [[2,1],[1,4]]`.
3. `sec5_covol7_excluded`: Circumradius `8/7` and non-half cost `< 17/28 = 7/4 - 8/7` force
   `s₁ = s₂ = 1/2`, giving a single order-2 test and contradicting `7/32`.
-/

@[expose] public section
noncomputable section

namespace HalfIntegralGap.Sec5Covol5_7

open Real HalfIntegralGap.LatticeCommon
open scoped InnerProductSpace Matrix ContDiff Classical

/-! ## Section 1: Basic Lattice, Dual Scaling, and `3 × 3` Divisibility Helpers -/

private lemma norm_add_sq_of_inner_zero {x y : E4} (h : ⟪x, y⟫_ℝ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_comm x y, h, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

private lemma even_norm_sq_of_mem {b : Fin 4 → E4} (hb : EvenIntegralBasis b)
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

private lemma int_inner_of_mem {b : Fin 4 → E4} (hb : EvenIntegralBasis b)
    {u v : E4} (hu : u ∈ latticeSpan b) (hv : v ∈ latticeSpan b) :
    ∃ m : ℤ, ⟪u, v⟫_ℝ = (m : ℝ) := by
  choose GZ hGZ using hb.2.2
  obtain ⟨nu, rfl⟩ := hu; obtain ⟨nv, rfl⟩ := hv
  refine ⟨∑ i : Fin 4, ∑ j : Fin 4, nu i * nv j * GZ i j, ?_⟩
  unfold latticeShift
  rw [sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, hGZ, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma latticeSpan_add {b : Fin 4 → E4} {u v : E4}
    (hu : u ∈ latticeSpan b) (hv : v ∈ latticeSpan b) : u + v ∈ latticeSpan b := by
  obtain ⟨nu, rfl⟩ := hu; obtain ⟨nv, rfl⟩ := hv
  refine ⟨fun i => nu i + nv i, ?_⟩
  unfold latticeShift; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by push_cast; rw [add_smul]

private lemma latticeSpan_sub {b : Fin 4 → E4} {u v : E4}
    (hu : u ∈ latticeSpan b) (hv : v ∈ latticeSpan b) : u - v ∈ latticeSpan b := by
  obtain ⟨nu, rfl⟩ := hu; obtain ⟨nv, rfl⟩ := hv
  refine ⟨fun i => nu i - nv i, ?_⟩
  unfold latticeShift; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by push_cast; rw [sub_smul]

private lemma latticeSpan_smul_int {b : Fin 4 → E4} (k : ℤ) {u : E4}
    (hu : u ∈ latticeSpan b) : (k : ℝ) • u ∈ latticeSpan b := by
  obtain ⟨nu, rfl⟩ := hu
  refine ⟨fun i => k * nu i, ?_⟩
  unfold latticeShift; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => by push_cast; rw [smul_smul]

private lemma latticeSpan_sum {b : Fin 4 → E4} {ι : Type*} (s : Finset ι) (f : ι → E4)
    (hf : ∀ i ∈ s, f i ∈ latticeSpan b) : ∑ i ∈ s, f i ∈ latticeSpan b := by
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp [latticeShift]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact latticeSpan_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma mem_latticeSpan_basis (b : Fin 4 → E4) (i : Fin 4) : b i ∈ latticeSpan b :=
  ⟨fun j => if j = i then 1 else 0, by simp [latticeShift]⟩

private lemma latticeSpan_subset_of_mem {b b' : Fin 4 → E4}
    (h : ∀ i : Fin 4, b' i ∈ latticeSpan b) : latticeSpan b' ⊆ latticeSpan b := by
  rintro v ⟨n, rfl⟩
  exact latticeSpan_sum Finset.univ (fun i => (n i : ℝ) • b' i)
    fun i _ => latticeSpan_smul_int (n i) (h i)

private lemma gramMatrix_det_eq_of_span_eq {b₁ b₂ : Fin 4 → E4}
    (h₁ : LinearIndependent ℝ b₁) (_h₂ : LinearIndependent ℝ b₂)
    (hspan : latticeSpan b₁ = latticeSpan b₂) :
    (gramMatrix b₁).det = (gramMatrix b₂).det := by
  have h12 : ∀ j : Fin 4, ∃ c : Fin 4 → ℤ, b₁ j = latticeShift b₂ c := fun j => by
    have hmem : b₁ j ∈ latticeSpan b₂ := hspan ▸ mem_latticeSpan_basis b₁ j
    exact hmem
  have h21 : ∀ j : Fin 4, ∃ c : Fin 4 → ℤ, b₂ j = latticeShift b₁ c := fun j => by
    have hmem : b₂ j ∈ latticeSpan b₁ := hspan.symm ▸ mem_latticeSpan_basis b₂ j
    exact hmem
  choose U hU using h12
  choose V hV using h21
  let UZ : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => U j i
  let VZ : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => V j i
  have hUV : VZ * UZ = 1 := by
    ext i j
    have hbj : b₁ j = ∑ k : Fin 4, (∑ l : Fin 4, (V l k : ℝ) * (U j l : ℝ)) • b₁ k := by
      rw [hU j]; unfold latticeShift
      simp_rw [hV, latticeShift, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ => by rw [mul_comm]
    have hsum0 : ∑ k : Fin 4,
        ((∑ l : Fin 4, (V l k : ℝ) * (U j l : ℝ)) - if k = j then 1 else 0) • b₁ k = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]
      simp [← hbj]
    have hcoeff := Fintype.linearIndependent_iff.mp h₁ _ hsum0 i
    have hreal : ((∑ l : Fin 4, VZ i l * UZ l j : ℤ) : ℝ) =
        ((if i = j then (1 : ℤ) else 0) : ℝ) := by
      dsimp only [VZ, UZ, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, Int.cast_one] at hcoeff ⊢; push_cast; linarith
      · simp only [hij, ↓reduceIte] at hcoeff ⊢; push_cast; linarith
    have hint : (∑ l : Fin 4, VZ i l * UZ l j) = if i = j then 1 else 0 := by exact_mod_cast hreal
    simpa [Matrix.mul_apply, Matrix.one_apply] using hint
  have hdet_mul : VZ.det * UZ.det = 1 := by
    rw [← Matrix.det_mul, hUV, Matrix.det_one]
  have hUdet_sq : (UZ.det : ℝ) ^ 2 = 1 := by
    have hpm : UZ.det = 1 ∨ UZ.det = -1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet_mul with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
    rcases hpm with h | h <;> simp [h]
  have hGeq : gramMatrix b₁ =
      ((Int.castRingHom ℝ).mapMatrix UZ)ᵀ * gramMatrix b₂ * ((Int.castRingHom ℝ).mapMatrix UZ) := by
    ext i j
    change ⟪b₁ i, b₁ j⟫_ℝ = _
    rw [hU i, hU j]; unfold latticeShift
    rw [sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, Matrix.mul_apply,
      Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
      UZ, Matrix.of_apply, gramMatrix]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hGeq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    ← RingHom.map_det (Int.castRingHom ℝ) UZ]
  change (UZ.det : ℝ) * (gramMatrix b₂).det * (UZ.det : ℝ) = (gramMatrix b₂).det
  calc (UZ.det : ℝ) * (gramMatrix b₂).det * (UZ.det : ℝ)
      = (UZ.det : ℝ) ^ 2 * (gramMatrix b₂).det := by ring
    _ = (gramMatrix b₂).det := by rw [hUdet_sq, one_mul]

private lemma cauchy_binet_3x4 {R : Type*} [CommRing R]
    (A : Matrix (Fin 3) (Fin 4) R) (B : Matrix (Fin 4) (Fin 3) R) :
    (A * B).det =
      ∑ k : Fin 4, (A.submatrix id k.succAbove).det * (B.submatrix k.succAbove id).det := by
  simp only [Matrix.det_fin_three, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
    Fin.sum_univ_four]
  have h00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have h01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have h02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have h10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have h20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have h30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have h31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have h32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]
  ring

private lemma adjugate_eq_signed_minor4 (G : Matrix (Fin 4) (Fin 4) ℤ) (k l : Fin 4) :
    G.adjugate l k = (-1 : ℤ) ^ ((k : ℕ) + (l : ℕ)) *
      (G.submatrix k.succAbove l.succAbove).det := by
  rw [Matrix.adjugate_apply, Matrix.det_succ_row _ k]
  have hsub : ∀ j : Fin 4,
      (G.updateRow k (Pi.single l 1)).submatrix k.succAbove j.succAbove =
        G.submatrix k.succAbove j.succAbove := fun j => by
    ext r c
    simp [Matrix.submatrix_apply]
  simp only [hsub, Matrix.updateRow_self, Pi.single_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma det3_even_of_even_diag (M : Matrix (Fin 3) (Fin 3) ℤ)
    (hsym : Mᵀ = M) (hd0 : Even (M 0 0)) (hd1 : Even (M 1 1)) (hd2 : Even (M 2 2)) :
    Even M.det := by
  rw [Matrix.det_fin_three]
  have h10 : M 1 0 = M 0 1 := congr_fun (congr_fun hsym 0) 1
  have h20 : M 2 0 = M 0 2 := congr_fun (congr_fun hsym 0) 2
  have h21 : M 2 1 = M 1 2 := congr_fun (congr_fun hsym 1) 2
  rw [h10, h20, h21]
  obtain ⟨a, ha⟩ := hd0; obtain ⟨b, hb⟩ := hd1; obtain ⟨c, hc⟩ := hd2
  refine ⟨a * (2 * b * (2 * c)) + M 0 1 * M 1 2 * M 0 2 -
      a * M 1 2 ^ 2 - b * M 0 2 ^ 2 - c * M 0 1 ^ 2, ?_⟩
  rw [ha, hb, hc]; ring

/-- Every `3 × 3` Gram determinant of lattice vectors in an even integral rank-4 lattice
with `det G = p²` and `p M* ⊆ M` (`p` odd) is an integer multiple of `2p`. -/
private lemma three_vec_gram_det_dvd (b : Fin 4 → E4) (hb : EvenIntegralBasis b)
    (p : ℕ) (hp_odd : Odd p)
    (hdet : (gramMatrix b).det = (p : ℝ) ^ 2)
    (helem : ∀ w ∈ dualLattice b, (p : ℝ) • w ∈ latticeSpan b)
    (v : Fin 3 → E4) (hv : ∀ r : Fin 3, v r ∈ latticeSpan b) :
    ∃ m : ℤ, (gramMatrix v).det = ((2 * (p : ℤ) * m : ℤ) : ℝ) := by
  choose GZ0 hGZ using hb.2.2
  let GZ : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of GZ0
  have hG_eq : gramMatrix b = (Int.castRingHom ℝ).mapMatrix GZ := by
    ext i j; exact hGZ i j
  have hM_exists : ∀ i : Fin 4, ∃ m : Fin 4 → ℤ,
      (p : ℝ) • dualBasis b hb.1 i = latticeShift b m := fun i => by
    have hmem : dualBasis b hb.1 i ∈ dualLattice b := by
      rw [← dualBasis_span_eq_dualLattice b hb.1]
      exact mem_latticeSpan_basis _ i
    exact helem _ hmem
  choose MZ hMZ using hM_exists
  have hMZ_eq : ∀ i j : Fin 4, (p : ℝ) * (gramMatrix b)⁻¹ i j = (MZ i j : ℝ) := by
    intro i j
    have h1 : ⟪(p : ℝ) • dualBasis b hb.1 i, dualBasis b hb.1 j⟫_ℝ =
        (p : ℝ) * (gramMatrix b)⁻¹ i j := by
      rw [real_inner_smul_left]
      have := congr_fun (congr_fun (gramMatrix_dualBasis b hb.1) i) j
      simpa [gramMatrix] using congrArg ((p : ℝ) * ·) this
    have h2 : ⟪latticeShift b (MZ i), dualBasis b hb.1 j⟫_ℝ = (MZ i j : ℝ) := by
      unfold latticeShift
      rw [sum_inner]
      have hdb : ∀ k : Fin 4, ⟪b k, dualBasis b hb.1 j⟫_ℝ = if j = k then 1 else 0 := fun k => by
        rw [real_inner_comm]; exact dualBasis_inner b hb.1 j k
      simp only [real_inner_smul_left, hdb, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← h1, hMZ i, h2]
  have hadj_dvd : ∀ i j : Fin 4, (p : ℤ) ∣ GZ.adjugate i j := by
    intro i j
    refine ⟨MZ i j, ?_⟩
    have hreal : ((GZ.adjugate i j : ℤ) : ℝ) = ((p : ℤ) * MZ i j : ℤ) := by
      have h1 : (gramMatrix b).adjugate = (gramMatrix b).det • (gramMatrix b)⁻¹ := by
        rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv',
          mul_inv_cancel₀ (gramMatrix_det_pos b hb.1).ne', one_smul]
      have h2 : (gramMatrix b).adjugate i j = ((GZ.adjugate i j : ℤ) : ℝ) := by
        rw [hG_eq]
        have := RingHom.map_adjugate (Int.castRingHom ℝ) GZ
        exact (congr_fun (congr_fun this i) j).symm
      rw [← h2, h1, Matrix.smul_apply, hdet, smul_eq_mul]
      have h3 := hMZ_eq i j
      push_cast; nlinarith
    exact_mod_cast hreal
  choose C hC using hv
  let CZ : Matrix (Fin 3) (Fin 4) ℤ := Matrix.of C
  let H3Z : Matrix (Fin 3) (Fin 3) ℤ := CZ * (GZ * CZᵀ)
  have hH3_eq : gramMatrix v = (Int.castRingHom ℝ).mapMatrix H3Z := by
    ext r s
    change ⟪v r, v s⟫_ℝ = ((H3Z r s : ℤ) : ℝ)
    rw [hC r, hC s]
    unfold latticeShift
    rw [sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, hGZ]
    dsimp only [H3Z, CZ, GZ]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hp_dvd : (p : ℤ) ∣ H3Z.det := by
    dsimp only [H3Z]
    rw [cauchy_binet_3x4]
    refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right ?_ _
    have hsub : (GZ * CZᵀ).submatrix k.succAbove id = (GZ.submatrix k.succAbove id) * CZᵀ := by
      ext i j; simp [Matrix.mul_apply]
    rw [hsub, cauchy_binet_3x4]
    refine Finset.dvd_sum fun l _ => dvd_mul_of_dvd_left ?_ _
    obtain ⟨q, hq⟩ := hadj_dvd l k
    have hminor := adjugate_eq_signed_minor4 GZ k l
    have hsub2 : (GZ.submatrix k.succAbove id).submatrix id l.succAbove =
        GZ.submatrix k.succAbove l.succAbove := rfl
    rw [hsub2]
    rcases neg_one_pow_eq_or ℤ ((k : ℕ) + (l : ℕ)) with hs | hs
    · rw [hs, one_mul] at hminor; exact ⟨q, hminor.symm.trans hq⟩
    · rw [hs, neg_one_mul] at hminor; exact ⟨-q, by linarith⟩
  have h2_dvd : (2 : ℤ) ∣ H3Z.det := by
    have hsym : H3Zᵀ = H3Z := by
      dsimp only [H3Z]
      have hGsym : GZᵀ = GZ := by
        ext i j; dsimp only [GZ, Matrix.transpose_apply, Matrix.of_apply]
        have h1 := hGZ j i; have h2 := hGZ i j; rw [real_inner_comm] at h2
        exact_mod_cast (h1.symm.trans h2)
      simp [Matrix.transpose_mul, hGsym, Matrix.mul_assoc]
    have hev_diag : ∀ r : Fin 3, Even (H3Z r r) := fun r => by
      have h1 : ((H3Z r r : ℤ) : ℝ) = ‖v r‖ ^ 2 := by
        have := congr_fun (congr_fun hH3_eq r) r
        simpa [gramMatrix, real_inner_self_eq_norm_sq] using this.symm
      obtain ⟨k, hk⟩ := even_norm_sq_of_mem hb ⟨C r, hC r⟩
      refine ⟨k, ?_⟩
      have : ((H3Z r r : ℤ) : ℝ) = ((k + k : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact even_iff_two_dvd.mp (det3_even_of_even_diag H3Z hsym (hev_diag 0) (hev_diag 1) (hev_diag 2))
  have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
    obtain ⟨k, hk⟩ := hp_odd
    exact ⟨-k, 1, by push_cast [hk]; ring⟩
  obtain ⟨m, hm⟩ := hcop.mul_dvd h2_dvd hp_dvd
  refine ⟨m, ?_⟩
  rw [hH3_eq, ← RingHom.map_det (Int.castRingHom ℝ) H3Z, hm]
  simp only [Int.coe_castRingHom]

/-- The rescaled dual basis `√p • b*_i`. -/
private def scaledDualBasis (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) (p : ℕ) : Fin 4 → E4 :=
  fun i => Real.sqrt (p : ℝ) • dualBasis b hb i

/-- Properties of `scaledDualBasis b hb.1 p` for odd `p` with `det G = p²` and `p M* ⊆ M`. -/
private lemma rescaled_dual_basis (b : Fin 4 → E4) (hb : EvenIntegralBasis b)
    (p : ℕ) (hp_pos : 0 < p) (hp_odd : Odd p)
    (hdet : (gramMatrix b).det = (p : ℝ) ^ 2)
    (helem : ∀ w ∈ dualLattice b, (p : ℝ) • w ∈ latticeSpan b) :
    EvenIntegralBasis (scaledDualBasis b hb.1 p) ∧
    (gramMatrix (scaledDualBasis b hb.1 p)).det = (p : ℝ) ^ 2 ∧
    (∀ w ∈ dualLattice (scaledDualBasis b hb.1 p), (p : ℝ) • w ∈ latticeSpan (scaledDualBasis b hb.1 p)) ∧
    latticeSpan (scaledDualBasis b hb.1 p) = {v | ∃ w ∈ dualLattice b, v = Real.sqrt (p : ℝ) • w} := by
  have hpR_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hpR_pos.le
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hpR_pos
  have hbH_li : LinearIndependent ℝ (scaledDualBasis b hb.1 p) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hc' : ∑ i : Fin 4, (c i * Real.sqrt (p : ℝ)) • dualBasis b hb.1 i = 0 := by
      simpa [scaledDualBasis, mul_smul] using hc
    have h0 := Fintype.linearIndependent_iff.mp (dualBasis_linearIndependent b hb.1) _ hc' j
    exact (mul_eq_zero.mp h0).resolve_right hsqrt_pos.ne'
  have hbstar_mem : ∀ i : Fin 4, dualBasis b hb.1 i ∈ dualLattice b := fun i => by
    rw [← dualBasis_span_eq_dualLattice b hb.1]; exact mem_latticeSpan_basis _ i
  have hbH_in_int : ∀ i j : Fin 4, ∃ m : ℤ,
      ⟪scaledDualBasis b hb.1 p i, scaledDualBasis b hb.1 p j⟫_ℝ = (m : ℝ) := fun i j => by
    obtain ⟨n, hn⟩ := helem (dualBasis b hb.1 i) (hbstar_mem i)
    refine ⟨n j, ?_⟩
    have h1 : ⟪scaledDualBasis b hb.1 p i, scaledDualBasis b hb.1 p j⟫_ℝ =
        ⟪(p : ℝ) • dualBasis b hb.1 i, dualBasis b hb.1 j⟫_ℝ := by
      unfold scaledDualBasis
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left]
      have : Real.sqrt (p : ℝ) * (Real.sqrt (p : ℝ) * ⟪dualBasis b hb.1 i, dualBasis b hb.1 j⟫_ℝ) =
          Real.sqrt (p : ℝ) ^ 2 * ⟪dualBasis b hb.1 i, dualBasis b hb.1 j⟫_ℝ := by ring
      rw [this, hsq]
    rw [h1, hn]; unfold latticeShift
    rw [sum_inner]
    have hdb : ∀ k : Fin 4, ⟪b k, dualBasis b hb.1 j⟫_ℝ = if j = k then 1 else 0 := fun k => by
      rw [real_inner_comm]; exact dualBasis_inner b hb.1 j k
    simp only [real_inner_smul_left, hdb, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hbH_even : ∀ i : Fin 4, ∃ m : ℤ, ‖scaledDualBasis b hb.1 p i‖ ^ 2 = 2 * (m : ℝ) := fun i => by
    obtain ⟨m, hm⟩ := hbH_in_int i i
    obtain ⟨k, hk⟩ := even_norm_sq_of_mem hb (helem (dualBasis b hb.1 i) (hbstar_mem i))
    have hnorm_p : ‖(p : ℝ) • dualBasis b hb.1 i‖ ^ 2 = (p : ℝ) * ‖scaledDualBasis b hb.1 p i‖ ^ 2 := by
      unfold scaledDualBasis
      rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_of_nonneg hpR_pos.le,
        Real.norm_of_nonneg hsqrt_pos.le, hsq]
      ring
    have hpm : (p : ℝ) * (m : ℝ) = 2 * (k : ℝ) := by
      rw [← hm, real_inner_self_eq_norm_sq, ← hnorm_p, hk]
    have hpmZ : (p : ℤ) * m = 2 * k := by exact_mod_cast hpm
    have h2m : (2 : ℤ) ∣ m := by
      obtain ⟨r, hr⟩ := hp_odd
      have h1 : (2 * (r : ℤ) + 1) * m = 2 * k := by push_cast [hr] at hpmZ; linarith
      exact ⟨k - (r : ℤ) * m, by linarith⟩
    obtain ⟨m', hm'⟩ := h2m
    refine ⟨m', ?_⟩
    rw [← real_inner_self_eq_norm_sq, hm, hm']; push_cast; ring
  have hbH_even_basis : EvenIntegralBasis (scaledDualBasis b hb.1 p) := ⟨hbH_li, hbH_even, hbH_in_int⟩
  have hG_bH : gramMatrix (scaledDualBasis b hb.1 p) = (p : ℝ) • (gramMatrix b)⁻¹ := by
    ext i j
    change ⟪Real.sqrt (p : ℝ) • dualBasis b hb.1 i, Real.sqrt (p : ℝ) • dualBasis b hb.1 j⟫_ℝ =
      (p : ℝ) * (gramMatrix b)⁻¹ i j
    rw [real_inner_smul_left, real_inner_smul_right]
    have h1 := congr_fun (congr_fun (gramMatrix_dualBasis b hb.1) i) j
    change ⟪dualBasis b hb.1 i, dualBasis b hb.1 j⟫_ℝ = (gramMatrix b)⁻¹ i j at h1
    rw [h1]
    have : Real.sqrt (p : ℝ) * (Real.sqrt (p : ℝ) * (gramMatrix b)⁻¹ i j) =
        Real.sqrt (p : ℝ) ^ 2 * (gramMatrix b)⁻¹ i j := by ring
    rw [this, hsq]
  have hdet_bH : (gramMatrix (scaledDualBasis b hb.1 p)).det = (p : ℝ) ^ 2 := by
    rw [hG_bH, Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hdet]
    have hne : (p : ℝ) ≠ 0 := hpR_pos.ne'
    field_simp [hne]
  have hspan_bH : latticeSpan (scaledDualBasis b hb.1 p) =
      {v | ∃ w ∈ dualLattice b, v = Real.sqrt (p : ℝ) • w} := by
    ext v; constructor
    · rintro ⟨n, rfl⟩
      refine ⟨latticeShift (dualBasis b hb.1) n, ?_, ?_⟩
      · rw [← dualBasis_span_eq_dualLattice b hb.1]; exact ⟨n, rfl⟩
      · unfold latticeShift; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by unfold scaledDualBasis; rw [smul_comm]
    · rintro ⟨w, hw, rfl⟩
      rw [← dualBasis_span_eq_dualLattice b hb.1] at hw
      obtain ⟨n, rfl⟩ := hw
      refine ⟨n, ?_⟩
      unfold latticeShift; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => by unfold scaledDualBasis; rw [smul_comm]
  have helem_bH : ∀ w ∈ dualLattice (scaledDualBasis b hb.1 p),
      (p : ℝ) • w ∈ latticeSpan (scaledDualBasis b hb.1 p) := by
    intro w hw
    choose n hn using hw
    have hsw : Real.sqrt (p : ℝ) • w = latticeShift b n := by
      let diff := Real.sqrt (p : ℝ) • w - latticeShift b n
      have hdiff_orth : ∀ j : Fin 4, ⟪diff, dualBasis b hb.1 j⟫_ℝ = 0 := fun j => by
        dsimp only [diff]
        rw [inner_sub_left, real_inner_smul_left]
        have h1 : Real.sqrt (p : ℝ) * ⟪w, dualBasis b hb.1 j⟫_ℝ =
            ⟪w, scaledDualBasis b hb.1 p j⟫_ℝ := by
          unfold scaledDualBasis; rw [real_inner_smul_right]
        rw [h1, hn j]
        unfold latticeShift; rw [sum_inner]
        have hdb : ∀ k : Fin 4, ⟪b k, dualBasis b hb.1 j⟫_ℝ = if j = k then 1 else 0 := fun k => by
          rw [real_inner_comm]; exact dualBasis_inner b hb.1 j k
        simp only [real_inner_smul_left, hdb, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
      have hspan_d : Submodule.span ℝ (Set.range (dualBasis b hb.1)) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card (dualBasis_linearIndependent b hb.1), Fintype.card_fin,
          finrank_euclideanSpace_fin]
      have hmem : diff ∈ Submodule.span ℝ (Set.range (dualBasis b hb.1)) := hspan_d ▸ Submodule.mem_top
      have h0 : ⟪diff, diff⟫_ℝ = 0 := by
        refine Submodule.span_induction (p := fun y _ => ⟪diff, y⟫_ℝ = 0) ?_ ?_ ?_ ?_ hmem
        · rintro _ ⟨j, rfl⟩; exact hdiff_orth j
        · exact inner_zero_right diff
        · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
        · intro r x _ hx; rw [real_inner_smul_right, hx, mul_zero]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    rw [hspan_bH]
    refine ⟨Real.sqrt (p : ℝ) • w, ?_, ?_⟩
    · rw [hsw]; intro i
      exact int_inner_of_mem hb ⟨n, rfl⟩ (mem_latticeSpan_basis b i)
    · rw [smul_smul, ← sq, hsq]
  exact ⟨hbH_even_basis, hdet_bH, helem_bH, hspan_bH⟩

/-! ## Section 2: Unimodular `SL_n(ℤ)` Extension, Block Determinants, Projections, and Shortest Vectors -/

private lemma det4_of_row0 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (h1 : M 0 1 = 0) (h2 : M 0 2 = 0) (h3 : M 0 3 = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  rw [h1, h2, h3]
  simp only [Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, add_zero, Fin.succAbove_zero]

private lemma det4_of_col0 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (h1 : M 1 0 = 0) (h2 : M 2 0 = 0) (h3 : M 3 0 = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [← Matrix.det_transpose, det4_of_row0 Mᵀ h1 h2 h3, Matrix.transpose_apply]
  have hsub : Mᵀ.submatrix Fin.succ Fin.succ = (M.submatrix Fin.succ Fin.succ)ᵀ := by ext i j; rfl
  rw [hsub, Matrix.det_transpose]

private lemma det4_of_row3 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (h0 : M 3 0 = 0) (h1 : M 3 1 = 0) (h2 : M 3 2 = 0) :
    M.det = M 3 3 * (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row M 3, Fin.sum_univ_four]
  rw [h0, h1, h2]
  have hpow : (-1 : R) ^ ((3 : Fin 4).val + (3 : Fin 4).val) = 1 := by norm_num
  have hsub : (3 : Fin 4).succAbove = Fin.castSucc := by
    ext i; fin_cases i <;> rfl
  simp only [mul_zero, zero_mul, zero_add, hpow, one_mul, hsub]

private lemma det4_block22 (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, M 0 0, M 0 1; 0, 0, M 1 0, M 1 1] :
      Matrix (Fin 4) (Fin 4) ℤ).det = M.det := by
  rw [det4_of_col0 _ rfl rfl rfl]
  have hsub : (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, M 0 0, M 0 1; 0, 0, M 1 0, M 1 1] :
      Matrix (Fin 4) (Fin 4) ℤ).submatrix Fin.succ Fin.succ =
      !![1, 0, 0; 0, M 0 0, M 0 1; 0, M 1 0, M 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hsub, Matrix.det_fin_three, Matrix.det_fin_two]; simp

private lemma det4_upper_sgn (s a : ℤ) :
    (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, a; 0, 0, 0, s] : Matrix (Fin 4) (Fin 4) ℤ).det = s := by
  rw [det4_of_row3 _ rfl rfl rfl]
  have hsub : (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, a; 0, 0, 0, s] :
      Matrix (Fin 4) (Fin 4) ℤ).submatrix Fin.castSucc Fin.castSucc = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hsub, Matrix.det_one]; simp

private lemma det4_col1_sgn (s a : ℤ) :
    (!![1, a, 0, 0; 0, s, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ).det = s := by
  rw [det4_of_col0 _ rfl rfl rfl]
  have hsub : (!![1, a, 0, 0; 0, s, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] :
      Matrix (Fin 4) (Fin 4) ℤ).submatrix Fin.succ Fin.succ = !![s, 0, 0; 0, 1, 0; 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hsub, Matrix.det_fin_three]; simp

private lemma det4_col2_sgn (s a b : ℤ) :
    (!![1, 0, a, 0; 0, 1, b, 0; 0, 0, s, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ).det = s := by
  rw [det4_of_row3 _ rfl rfl rfl]
  have hsub : (!![1, 0, a, 0; 0, 1, b, 0; 0, 0, s, 0; 0, 0, 0, 1] :
      Matrix (Fin 4) (Fin 4) ℤ).submatrix Fin.castSucc Fin.castSucc =
      !![1, 0, a; 0, 1, b; 0, 0, s] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hsub, Matrix.det_fin_three]; simp

private lemma det4_swap01_col2_sgn (s a b : ℤ) :
    (!![0, 1, a, 0; 1, 0, b, 0; 0, 0, s, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ).det = -s := by
  rw [det4_of_row3 _ rfl rfl rfl]
  have hsub : (!![0, 1, a, 0; 1, 0, b, 0; 0, 0, s, 0; 0, 0, 0, 1] :
      Matrix (Fin 4) (Fin 4) ℤ).submatrix Fin.castSucc Fin.castSucc =
      !![0, 1, a; 1, 0, b; 0, 0, s] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hsub, Matrix.det_fin_three]; simp

private lemma det4_perm12_col3_sgn (s a b c : ℤ) :
    (!![1, 0, 0, a; 0, 0, 1, b; 0, 1, 0, c; 0, 0, 0, s] : Matrix (Fin 4) (Fin 4) ℤ).det = -s := by
  rw [det4_of_row3 _ rfl rfl rfl]
  have hsub : (!![1, 0, 0, a; 0, 0, 1, b; 0, 1, 0, c; 0, 0, 0, s] :
      Matrix (Fin 4) (Fin 4) ℤ).submatrix Fin.castSucc Fin.castSucc =
      !![1, 0, 0; 0, 0, 1; 0, 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hsub, Matrix.det_fin_three]; simp

private lemma int_bezout_coprime (a b : ℤ) (h : Int.gcd a b = 1) :
    ∃ x y : ℤ, a * x + b * y = 1 := by
  have hnat : ((Nat.gcd a.natAbs b.natAbs : ℕ) : ℤ) =
      (a.natAbs : ℤ) * Nat.gcdA a.natAbs b.natAbs + (b.natAbs : ℤ) * Nat.gcdB a.natAbs b.natAbs :=
    Nat.gcd_eq_gcd_ab a.natAbs b.natAbs
  have h1 : (a.natAbs : ℤ) * Nat.gcdA a.natAbs b.natAbs +
      (b.natAbs : ℤ) * Nat.gcdB a.natAbs b.natAbs = 1 := by
    have hg : Nat.gcd a.natAbs b.natAbs = 1 := h
    rw [hg] at hnat; simpa using hnat.symm
  let sa : ℤ := if 0 ≤ a then 1 else -1
  let sb : ℤ := if 0 ≤ b then 1 else -1
  have hsa : a * sa = (a.natAbs : ℤ) := by
    dsimp only [sa]; split_ifs with ha
    · rw [mul_one, Int.natAbs_of_nonneg ha]
    · rw [mul_neg_one, Int.ofNat_natAbs_of_nonpos (le_of_not_ge ha)]
  have hsb : b * sb = (b.natAbs : ℤ) := by
    dsimp only [sb]; split_ifs with hb
    · rw [mul_one, Int.natAbs_of_nonneg hb]
    · rw [mul_neg_one, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hb)]
  refine ⟨sa * Nat.gcdA a.natAbs b.natAbs, sb * Nat.gcdB a.natAbs b.natAbs, ?_⟩
  calc a * (sa * Nat.gcdA a.natAbs b.natAbs) + b * (sb * Nat.gcdB a.natAbs b.natAbs)
      = (a * sa) * Nat.gcdA a.natAbs b.natAbs + (b * sb) * Nat.gcdB a.natAbs b.natAbs := by ring
    _ = 1 := by rw [hsa, hsb]; exact h1

private lemma extend_sl2 (c : Fin 2 → ℤ) (hg : Int.gcd (c 0) (c 1) = 1) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det = 1 ∧ ∀ i, U i 0 = c i := by
  obtain ⟨x, y, hxy⟩ := int_bezout_coprime (c 0) (c 1) hg
  refine ⟨!![c 0, -y; c 1, x], ?_, ?_⟩
  · rw [Matrix.det_fin_two]; simp; linarith
  · intro i; fin_cases i <;> simp

private lemma extend_sl3 (c : Fin 3 → ℤ)
    (hg : Nat.gcd (Int.gcd (c 0) (c 1)) (c 2).natAbs = 1) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℤ, U.det = 1 ∧ ∀ i, U i 0 = c i := by
  let g : ℕ := Int.gcd (c 0) (c 1)
  by_cases hg0 : g = 0
  · have hc0 : c 0 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg0).1
    have hc1 : c 1 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg0).2
    have hc2_abs : (c 2).natAbs = 1 := by simpa [g, hg0] using hg
    rcases Int.natAbs_eq_iff.mp hc2_abs with h2 | h2
    · refine ⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], by rw [Matrix.det_fin_three]; norm_num, ?_⟩
      intro i; fin_cases i <;> simp [hc0, hc1, h2]
    · refine ⟨!![0, 1, 0; 0, 0, -1; -1, 0, 0], by rw [Matrix.det_fin_three]; norm_num, ?_⟩
      intro i; fin_cases i <;> simp [hc0, hc1, h2]
  · have hg_pos : 0 < g := Nat.pos_of_ne_zero hg0
    obtain ⟨a', ha'⟩ := Int.gcd_dvd_left (c 0) (c 1)
    obtain ⟨b', hb'⟩ := Int.gcd_dvd_right (c 0) (c 1)
    have hcop_ab : Int.gcd a' b' = 1 := by
      have hmul : g * Int.gcd a' b' = g := by
        change g * Nat.gcd a'.natAbs b'.natAbs = g
        rw [← Nat.gcd_mul_left, ← Int.natAbs_natCast g, ← Int.natAbs_mul, ← Int.natAbs_mul,
          ← ha', ← hb']
        rfl
      exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul)
    obtain ⟨M2, hM2_det, hM2_col⟩ := extend_sl2 ![a', b'] (by simpa using hcop_ab)
    have hcop_gc : Int.gcd (g : ℤ) (c 2) = 1 := by
      change Nat.gcd ((g : ℤ).natAbs) (c 2).natAbs = 1
      simpa [g] using hg
    obtain ⟨N2, hN2_det, hN2_col⟩ := extend_sl2 ![(g : ℤ), c 2] (by simpa using hcop_gc)
    let A : Matrix (Fin 3) (Fin 3) ℤ :=
      !![M2 0 0, M2 0 1, 0;
         M2 1 0, M2 1 1, 0;
         0,      0,      1]
    let B : Matrix (Fin 3) (Fin 3) ℤ :=
      !![N2 0 0, 0, N2 0 1;
         0,      1, 0;
         N2 1 0, 0, N2 1 1]
    refine ⟨A * B, ?_, ?_⟩
    · rw [Matrix.det_mul]
      have hAdet : A.det = 1 := by
        rw [Matrix.det_fin_three]; dsimp only [A]; simp only [Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [Matrix.det_fin_two] at hM2_det; linarith
      have hBdet : B.det = 1 := by
        rw [Matrix.det_fin_three]; dsimp only [B]; simp only [Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [Matrix.det_fin_two] at hN2_det; linarith
      rw [hAdet, hBdet, one_mul]
    · intro i
      have hM0 : M2 0 0 = a' := hM2_col 0
      have hM1 : M2 1 0 = b' := hM2_col 1
      have hN0 : N2 0 0 = (g : ℤ) := hN2_col 0
      have hN1 : N2 1 0 = c 2 := hN2_col 1
      fin_cases i
      · change (A * B) 0 0 = c 0
        simp [Matrix.mul_apply, Fin.sum_univ_three, A, B, hM0, hN0, hN1]; linarith [ha']
      · change (A * B) 1 0 = c 1
        simp [Matrix.mul_apply, Fin.sum_univ_three, A, B, hM1, hN0, hN1]; linarith [hb']
      · change (A * B) 2 0 = c 2
        simp [Matrix.mul_apply, Fin.sum_univ_three, A, B, hN0, hN1]

private lemma extend_sl4 (c : Fin 4 → ℤ)
    (hg : Nat.gcd (Nat.gcd (Int.gcd (c 0) (c 1)) (c 2).natAbs) (c 3).natAbs = 1) :
    ∃ U : Matrix (Fin 4) (Fin 4) ℤ, U.det = 1 ∧ ∀ i, U i 0 = c i := by
  let g : ℕ := Nat.gcd (Int.gcd (c 0) (c 1)) (c 2).natAbs
  by_cases hg0 : g = 0
  · have hg01 : Int.gcd (c 0) (c 1) = 0 := (Nat.gcd_eq_zero_iff.mp hg0).1
    have hc0 : c 0 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg01).1
    have hc1 : c 1 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg01).2
    have hc2 : c 2 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg0).2
    have hc3_abs : (c 3).natAbs = 1 := by simpa [g, hg0] using hg
    rcases Int.natAbs_eq_iff.mp hc3_abs with h3 | h3
    · refine ⟨!![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0], ?_, ?_⟩
      · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
        simp [Matrix.det_fin_three, Fin.succAbove]
      · intro i; fin_cases i <;> simp [hc0, hc1, hc2, h3]
    · refine ⟨!![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0], ?_, ?_⟩
      · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
        simp [Matrix.det_fin_three, Fin.succAbove]
      · intro i; fin_cases i <;> simp [hc0, hc1, hc2, h3]
  · have hg_pos : 0 < g := Nat.pos_of_ne_zero hg0
    have hd01 : g ∣ Int.gcd (c 0) (c 1) := Nat.gcd_dvd_left (Int.gcd (c 0) (c 1)) (c 2).natAbs
    obtain ⟨a', ha'⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr hd01) (Int.gcd_dvd_left (c 0) (c 1))
    obtain ⟨b', hb'⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr hd01) (Int.gcd_dvd_right (c 0) (c 1))
    obtain ⟨c', hc'⟩ := Int.natCast_dvd.mpr (Nat.gcd_dvd_right (Int.gcd (c 0) (c 1)) (c 2).natAbs)
    have hcop3 : Nat.gcd (Int.gcd a' b') c'.natAbs = 1 := by
      have hmul : g * Nat.gcd (Int.gcd a' b') c'.natAbs = g := by
        change g * Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) c'.natAbs = g
        rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left,
          ← Int.natAbs_natCast g, ← Int.natAbs_mul, ← Int.natAbs_mul, ← Int.natAbs_mul,
          ← ha', ← hb', ← hc']
        rfl
      exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul)
    obtain ⟨M3, hM3_det, hM3_col⟩ := extend_sl3 ![a', b', c'] (by simpa using hcop3)
    have hcop_gd : Int.gcd (g : ℤ) (c 3) = 1 := by
      change Nat.gcd ((g : ℤ).natAbs) (c 3).natAbs = 1
      simpa [g] using hg
    obtain ⟨N2, hN2_det, hN2_col⟩ := extend_sl2 ![(g : ℤ), c 3] (by simpa using hcop_gd)
    let A : Matrix (Fin 4) (Fin 4) ℤ :=
      !![M3 0 0, M3 0 1, M3 0 2, 0;
         M3 1 0, M3 1 1, M3 1 2, 0;
         M3 2 0, M3 2 1, M3 2 2, 0;
         0,      0,      0,      1]
    let B : Matrix (Fin 4) (Fin 4) ℤ :=
      !![N2 0 0, 0, 0, N2 0 1;
         0,      1, 0, 0;
         0,      0, 1, 0;
         N2 1 0, 0, 0, N2 1 1]
    refine ⟨A * B, ?_, ?_⟩
    · rw [Matrix.det_mul]
      have hAdet : A.det = 1 := by
        rw [det4_of_row3 A rfl rfl rfl]
        have hsub : A.submatrix Fin.castSucc Fin.castSucc = M3 := by
          ext i j; fin_cases i <;> fin_cases j <;> rfl
        rw [hsub, hM3_det]; rfl
      have hBdet : B.det = 1 := by
        rw [Matrix.det_succ_row B 1, Fin.sum_univ_four]
        have h10 : B 1 0 = 0 := rfl
        have h11 : B 1 1 = 1 := rfl
        have h12 : B 1 2 = 0 := rfl
        have h13 : B 1 3 = 0 := rfl
        rw [h10, h11, h12, h13]
        simp only [mul_zero, zero_mul, zero_add, add_zero, mul_one, Matrix.det_fin_three,
          Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def, B]
        rw [Matrix.det_fin_two] at hN2_det
        simpa using hN2_det
      rw [hAdet, hBdet, one_mul]
    · intro i
      have hM0 : M3 0 0 = a' := hM3_col 0
      have hM1 : M3 1 0 = b' := hM3_col 1
      have hM2 : M3 2 0 = c' := hM3_col 2
      have hN0 : N2 0 0 = (g : ℤ) := hN2_col 0
      have hN1 : N2 1 0 = c 3 := hN2_col 1
      fin_cases i
      · change (A * B) 0 0 = c 0
        simp [Matrix.mul_apply, Fin.sum_univ_four, A, B, hM0, hN0, hN1]; linarith [ha']
      · change (A * B) 1 0 = c 1
        simp [Matrix.mul_apply, Fin.sum_univ_four, A, B, hM1, hN0, hN1]; linarith [hb']
      · change (A * B) 2 0 = c 2
        simp [Matrix.mul_apply, Fin.sum_univ_four, A, B, hM2, hN0, hN1]; linarith [hc']
      · change (A * B) 3 0 = c 3
        simp [Matrix.mul_apply, Fin.sum_univ_four, A, B, hN0, hN1]

/-- Dividing a `Fin 4 → ℤ` vector by its 4-way GCD. -/
private lemma div_gcd4 (c : Fin 4 → ℤ) :
    let g := Nat.gcd (Nat.gcd (Int.gcd (c 0) (c 1)) (c 2).natAbs) (c 3).natAbs
    ∃ q : Fin 4 → ℤ, ∀ i : Fin 4, c i = (g : ℤ) * q i := by
  intro g
  have hd012 : g ∣ Nat.gcd (Int.gcd (c 0) (c 1)) (c 2).natAbs :=
    Nat.gcd_dvd_left (Nat.gcd (Int.gcd (c 0) (c 1)) (c 2).natAbs) (c 3).natAbs
  have hd01 : g ∣ Int.gcd (c 0) (c 1) :=
    dvd_trans hd012 (Nat.gcd_dvd_left (Int.gcd (c 0) (c 1)) (c 2).natAbs)
  obtain ⟨q0, hq0⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr hd01) (Int.gcd_dvd_left (c 0) (c 1))
  obtain ⟨q1, hq1⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr hd01) (Int.gcd_dvd_right (c 0) (c 1))
  obtain ⟨q2, hq2⟩ := Int.natCast_dvd.mpr
    (dvd_trans hd012 (Nat.gcd_dvd_right (Int.gcd (c 0) (c 1)) (c 2).natAbs))
  obtain ⟨q3, hq3⟩ := Int.natCast_dvd.mpr
    (Nat.gcd_dvd_right (Nat.gcd (Int.gcd (c 0) (c 1)) (c 2).natAbs) (c 3).natAbs)
  refine ⟨![q0, q1, q2, q3], fun i => ?_⟩
  fin_cases i
  · exact hq0
  · exact hq1
  · exact hq2
  · exact hq3

/-- Basis obtained by applying an integer matrix `U` to a basis `b`. -/
private def basisChange (b : Fin 4 → E4) (U : Matrix (Fin 4) (Fin 4) ℤ) : Fin 4 → E4 :=
  fun j => ∑ i : Fin 4, (U i j : ℝ) • b i

/-- Changing a basis `b : Fin 4 → E4` by a unimodular integer matrix `U` preserves linear
independence, `latticeSpan`, and Gram determinant. -/
private lemma change_basis_unimodular (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (U : Matrix (Fin 4) (Fin 4) ℤ) (hU : U.det = 1 ∨ U.det = -1) :
    LinearIndependent ℝ (basisChange b U) ∧
    latticeSpan (basisChange b U) = latticeSpan b ∧
    (gramMatrix (basisChange b U)).det = (gramMatrix b).det := by
  have hunit : IsUnit U.det := Int.isUnit_iff.mpr hU
  let V : Matrix (Fin 4) (Fin 4) ℤ := U⁻¹
  have hUV : U * V = 1 := Matrix.mul_nonsing_inv U hunit
  have hVU : V * U = 1 := Matrix.nonsing_inv_mul U hunit
  have hb'_li : LinearIndependent ℝ (basisChange b U) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hsum : ∑ i : Fin 4, (∑ k : Fin 4, (U i k : ℝ) * c k) • b i = 0 := by
      have : ∑ k : Fin 4, c k • basisChange b U k =
          ∑ i : Fin 4, (∑ k : Fin 4, (U i k : ℝ) * c k) • b i := by
        unfold basisChange
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun k _ => by rw [mul_comm]
      rw [← this]; exact hc
    have hUc : ∀ i : Fin 4, ∑ k : Fin 4, (U i k : ℝ) * c k = 0 :=
      Fintype.linearIndependent_iff.mp hb _ hsum
    have h0 : ∑ i : Fin 4, (V j i : ℝ) * (∑ k : Fin 4, (U i k : ℝ) * c k) = 0 := by
      simp [hUc]
    have h1 : ∑ i : Fin 4, (V j i : ℝ) * (∑ k : Fin 4, (U i k : ℝ) * c k) = c j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hVU_entry : ∀ k : Fin 4, (∑ i : Fin 4, (V j i : ℝ) * (U i k : ℝ)) =
          if j = k then 1 else 0 := fun k => by
        have h := congr_fun (congr_fun hVU j) k
        simp only [Matrix.mul_apply, Matrix.one_apply] at h
        have hcast : ((∑ i : Fin 4, V j i * U i k : ℤ) : ℝ) = ((if j = k then (1 : ℤ) else 0) : ℝ) := by
          exact_mod_cast h
        split_ifs at hcast ⊢ <;> simpa using hcast
      calc ∑ k : Fin 4, ∑ i : Fin 4, (V j i : ℝ) * ((U i k : ℝ) * c k)
          = ∑ k : Fin 4, (∑ i : Fin 4, (V j i : ℝ) * (U i k : ℝ)) * c k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ k : Fin 4, (if j = k then (1 : ℝ) else 0) * c k := by
            refine Finset.sum_congr rfl fun k _ => by rw [hVU_entry k]
        _ = c j := by simp
    linarith
  have hspan : latticeSpan (basisChange b U) = latticeSpan b := by
    apply Set.Subset.antisymm
    · exact latticeSpan_subset_of_mem fun j => ⟨fun i => U i j, rfl⟩
    · apply latticeSpan_subset_of_mem; intro i
      refine ⟨fun k => V k i, ?_⟩
      unfold latticeShift basisChange
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hUV_entry : ∀ l : Fin 4, (∑ k : Fin 4, (V k i : ℝ) * (U l k : ℝ)) =
          if l = i then 1 else 0 := fun l => by
        have h := congr_fun (congr_fun hUV l) i
        simp only [Matrix.mul_apply, Matrix.one_apply] at h
        have hcast : ((∑ k : Fin 4, U l k * V k i : ℤ) : ℝ) = ((if l = i then (1 : ℤ) else 0) : ℝ) := by
          exact_mod_cast h
        split_ifs at hcast ⊢ <;> simpa [mul_comm] using hcast
      calc b i = ∑ l : Fin 4, (if l = i then (1 : ℝ) else 0) • b l := by simp
        _ = ∑ l : Fin 4, (∑ k : Fin 4, (V k i : ℝ) * (U l k : ℝ)) • b l := by
            refine Finset.sum_congr rfl fun l _ => by rw [hUV_entry l]
        _ = ∑ l : Fin 4, ∑ k : Fin 4, ((V k i : ℝ) * (U l k : ℝ)) • b l := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_smul ..
  exact ⟨hb'_li, hspan, gramMatrix_det_eq_of_span_eq hb'_li hb hspan⟩

/-- Orthogonal projection of `v` off `e`: `v - (⟪v, e⟫ / ‖e‖²) e`. -/
private def orthProj (v e : E4) : E4 := v - (⟪v, e⟫_ℝ / ‖e‖ ^ 2) • e

/-- Orthogonal projection determinant formula: `2 × 2` to `1 × 1`. -/
private lemma det_proj_2 (e₀ x₁ : E4) (he₀ : e₀ ≠ 0) :
    (gramMatrix ![e₀, x₁]).det = ‖e₀‖ ^ 2 * ‖orthProj x₁ e₀‖ ^ 2 := by
  have hne : ‖e₀‖ ^ 2 ≠ 0 := by positivity
  rw [Matrix.det_fin_two]
  simp only [gramMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    real_inner_self_eq_norm_sq]
  have hy : ‖orthProj x₁ e₀‖ ^ 2 = ‖x₁‖ ^ 2 - ⟪x₁, e₀⟫_ℝ ^ 2 / ‖e₀‖ ^ 2 := by
    unfold orthProj
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm e₀ x₁]
    field_simp [hne]; ring
  rw [hy, real_inner_comm x₁ e₀]; field_simp [hne]

/-- Orthogonal projection determinant formula: `3 × 3` to `2 × 2`. -/
private lemma det_proj_3 (e₀ x₁ x₂ : E4) (he₀ : e₀ ≠ 0) :
    (gramMatrix ![e₀, x₁, x₂]).det =
      ‖e₀‖ ^ 2 * (gramMatrix ![orthProj x₁ e₀, orthProj x₂ e₀]).det := by
  have hne : ‖e₀‖ ^ 2 ≠ 0 := by positivity
  have hy11 : ⟪orthProj x₁ e₀, orthProj x₁ e₀⟫_ℝ = ⟪x₁, x₁⟫_ℝ - ⟪x₁, e₀⟫_ℝ ^ 2 / ‖e₀‖ ^ 2 := by
    unfold orthProj
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x₁ e₀]
    simp only [real_inner_self_eq_norm_sq]
    field_simp [hne]; ring
  have hy22 : ⟪orthProj x₂ e₀, orthProj x₂ e₀⟫_ℝ = ⟪x₂, x₂⟫_ℝ - ⟪x₂, e₀⟫_ℝ ^ 2 / ‖e₀‖ ^ 2 := by
    unfold orthProj
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x₂ e₀]
    simp only [real_inner_self_eq_norm_sq]
    field_simp [hne]; ring
  have hy12 : ⟪orthProj x₁ e₀, orthProj x₂ e₀⟫_ℝ =
      ⟪x₁, x₂⟫_ℝ - ⟪x₁, e₀⟫_ℝ * ⟪x₂, e₀⟫_ℝ / ‖e₀‖ ^ 2 := by
    unfold orthProj
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm x₂ e₀]
    field_simp [hne]; ring
  have hy21 : ⟪orthProj x₂ e₀, orthProj x₁ e₀⟫_ℝ = ⟪orthProj x₁ e₀, orthProj x₂ e₀⟫_ℝ :=
    real_inner_comm _ _
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [gramMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hy21, hy11, hy22, hy12, real_inner_self_eq_norm_sq,
    real_inner_comm e₀ x₁, real_inner_comm e₀ x₂, real_inner_comm x₂ x₁]
  field_simp [hne]; ring

/-- Orthogonal projection determinant formula: `4 × 4` to `3 × 3`. -/
private lemma det_proj_4 (e₀ x₁ x₂ x₃ : E4) (he₀ : e₀ ≠ 0) :
    (gramMatrix ![e₀, x₁, x₂, x₃]).det =
      ‖e₀‖ ^ 2 * (gramMatrix ![orthProj x₁ e₀, orthProj x₂ e₀, orthProj x₃ e₀]).det := by
  have hne : ‖e₀‖ ^ 2 ≠ 0 := by positivity
  let a1 : ℝ := ⟪x₁, e₀⟫_ℝ / ‖e₀‖ ^ 2
  let a2 : ℝ := ⟪x₂, e₀⟫_ℝ / ‖e₀‖ ^ 2
  let a3 : ℝ := ⟪x₃, e₀⟫_ℝ / ‖e₀‖ ^ 2
  let U : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, -a1, -a2, -a3;
       0,   1,   0,   0;
       0,   0,   1,   0;
       0,   0,   0,   1]
  have hU_det : U.det = 1 := by
    rw [det4_of_col0 U rfl rfl rfl]
    have hsub : U.submatrix Fin.succ Fin.succ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [U]
    rw [hsub, Matrix.det_one]; simp [U]
  let y : Fin 3 → E4 := ![orthProj x₁ e₀, orthProj x₂ e₀, orthProj x₃ e₀]
  let w : Fin 4 → E4 := ![e₀, y 0, y 1, y 2]
  have hw_eq : ∀ j : Fin 4, w j = ∑ i : Fin 4, U i j • ![e₀, x₁, x₂, x₃] i := by
    intro j; fin_cases j <;>
      simp [w, y, orthProj, U, a1, a2, a3, Fin.sum_univ_four, sub_eq_add_neg, add_comm]
  have hG_eq : gramMatrix w = Uᵀ * gramMatrix ![e₀, x₁, x₂, x₃] * U := by
    ext i j
    change ⟪w i, w j⟫_ℝ = _
    rw [hw_eq i, hw_eq j, sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, Matrix.mul_apply,
      Matrix.transpose_apply, gramMatrix, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hy_orth : ∀ x : E4, ⟪e₀, orthProj x e₀⟫_ℝ = 0 := fun x => by
    unfold orthProj
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm e₀ x]
    field_simp [hne]; ring
  have hGw_det : (gramMatrix w).det = ‖e₀‖ ^ 2 * (gramMatrix y).det := by
    rw [det4_of_row0 (gramMatrix w) (hy_orth x₁) (hy_orth x₂) (hy_orth x₃)]
    have h00 : gramMatrix w 0 0 = ‖e₀‖ ^ 2 := by simp [gramMatrix, w]
    have hsub : (gramMatrix w).submatrix Fin.succ Fin.succ = gramMatrix y := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [gramMatrix, w]
    rw [h00, hsub]
  rw [← hGw_det, hG_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hU_det]
  ring

/-- Gram determinant of `2` linearly independent vectors in `E4` is strictly positive. -/
private lemma gramMatrix_det_pos_2 (u : Fin 2 → E4) (hu : LinearIndependent ℝ u) :
    0 < (gramMatrix u).det := by
  have hu0 : u 0 ≠ 0 := hu.ne_zero 0
  have heq : u = ![u 0, u 1] := funext fun i => by fin_cases i <;> rfl
  rw [heq, det_proj_2 (u 0) (u 1) hu0]
  have hy_ne : orthProj (u 1) (u 0) ≠ 0 := by
    intro h0
    have hlin := Fintype.linearIndependent_iff.mp hu
      ![-(⟪u 1, u 0⟫_ℝ / ‖u 0‖ ^ 2), 1] (by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul]
        rw [add_comm, ← sub_eq_add_neg]; exact h0) 1
    simp at hlin
  exact mul_pos (by positivity) (by positivity)

/-- Gram determinant of `3` linearly independent vectors in `E4` is strictly positive. -/
private lemma gramMatrix_det_pos_3 (u : Fin 3 → E4) (hu : LinearIndependent ℝ u) :
    0 < (gramMatrix u).det := by
  have hu0 : u 0 ≠ 0 := hu.ne_zero 0
  have heq : u = ![u 0, u 1, u 2] := funext fun i => by fin_cases i <;> rfl
  rw [heq, det_proj_3 (u 0) (u 1) (u 2) hu0]
  let y : Fin 2 → E4 := ![orthProj (u 1) (u 0), orthProj (u 2) (u 0)]
  have hy_li : LinearIndependent ℝ y := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hlin : (-(c 0 * (⟪u 1, u 0⟫_ℝ / ‖u 0‖ ^ 2) + c 1 * (⟪u 2, u 0⟫_ℝ / ‖u 0‖ ^ 2))) • u 0 +
        c 0 • u 1 + c 1 • u 2 = 0 := by
      simp only [Fin.sum_univ_two, y, orthProj, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_sub, smul_smul] at hc
      rw [← hc]; module
    have h0 := Fintype.linearIndependent_iff.mp hu
      ![-(c 0 * (⟪u 1, u 0⟫_ℝ / ‖u 0‖ ^ 2) + c 1 * (⟪u 2, u 0⟫_ℝ / ‖u 0‖ ^ 2)), c 0, c 1]
      (by simpa [Fin.sum_univ_three, add_assoc] using hlin)
    intro i; fin_cases i
    · exact h0 1
    · exact h0 2
  exact mul_pos (by positivity) (gramMatrix_det_pos_2 y hy_li)

/-- Every rank-2 lattice in `E4` attains a nonzero shortest vector, which is primitive. -/
private lemma exists_shortest_nonzero_2 (u : Fin 2 → E4) (hu : LinearIndependent ℝ u) :
    ∃ c₀ : Fin 2 → ℤ, c₀ ≠ 0 ∧ Int.gcd (c₀ 0) (c₀ 1) = 1 ∧
      ∀ c : Fin 2 → ℤ, c ≠ 0 →
        ‖∑ i : Fin 2, (c₀ i : ℝ) • u i‖ ^ 2 ≤ ‖∑ i : Fin 2, (c i : ℝ) • u i‖ ^ 2 := by
  have hdet_pos : 0 < (gramMatrix u).det := gramMatrix_det_pos_2 u hu
  let Ginv := (gramMatrix u)⁻¹
  let ustar : Fin 2 → E4 := fun i => ∑ j : Fin 2, Ginv i j • u j
  have hinner : ∀ i j : Fin 2, ⟪ustar i, u j⟫_ℝ = if i = j then 1 else 0 := fun i j => by
    dsimp only [ustar]; rw [sum_inner]
    have hmul : ∑ k : Fin 2, ⟪Ginv i k • u k, u j⟫_ℝ = (Ginv * gramMatrix u) i j := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_left]; rfl
    rw [hmul, Matrix.nonsing_inv_mul _ hdet_pos.ne'.isUnit, Matrix.one_apply]
  obtain ⟨N, hN⟩ := exists_nat_gt (max (‖ustar 0‖ * ‖u 0‖) (‖ustar 1‖ * ‖u 0‖))
  let B : Finset (Fin 2 → ℤ) :=
    (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ≠ 0)
  have h0_mem : (![1, 0] : Fin 2 → ℤ) ∈ B := by
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => Finset.mem_Icc.mpr ?_, ?_⟩
    · have hN1 : 1 ≤ N := by
        have h1 : 1 ≤ ‖ustar 0‖ * ‖u 0‖ := by
          have := abs_real_inner_le_norm (ustar 0) (u 0)
          rw [hinner 0 0, ite_eq_left rfl, abs_one] at this; exact this
        have hlt : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_trans h1 (le_max_left _ _)) hN
        exact_mod_cast hlt.le
      fin_cases i
      · simp; omega
      · simp
    · intro h; have := congr_fun h 0; simp at this
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ :=
    Finset.exists_min_image B (fun c => ‖∑ i : Fin 2, (c i : ℝ) • u i‖ ^ 2) ⟨![1, 0], h0_mem⟩
  have hc₀_ne : c₀ ≠ 0 := (Finset.mem_filter.mp hc₀_mem).2
  have hmin_all : ∀ c : Fin 2 → ℤ, c ≠ 0 →
      ‖∑ i : Fin 2, (c₀ i : ℝ) • u i‖ ^ 2 ≤ ‖∑ i : Fin 2, (c i : ℝ) • u i‖ ^ 2 := by
    intro c hc
    by_cases hle : ‖∑ i : Fin 2, (c i : ℝ) • u i‖ ≤ ‖u 0‖
    · apply hc₀_min
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => Finset.mem_Icc.mpr ?_, hc⟩
      have hci : |(c i : ℝ)| ≤ ‖ustar i‖ * ‖∑ j : Fin 2, (c j : ℝ) • u j‖ := by
        have heq : ⟪ustar i, ∑ j : Fin 2, (c j : ℝ) • u j⟫_ℝ = (c i : ℝ) := by
          rw [inner_sum]
          simp only [real_inner_smul_right, hinner, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [← heq]; exact abs_real_inner_le_norm _ _
      have hbound : |(c i : ℝ)| ≤ (N : ℝ) := by
        have h1 : ‖ustar i‖ * ‖∑ j : Fin 2, (c j : ℝ) • u j‖ ≤ ‖ustar i‖ * ‖u 0‖ :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
        have h2 : ‖ustar i‖ * ‖u 0‖ ≤ max (‖ustar 0‖ * ‖u 0‖) (‖ustar 1‖ * ‖u 0‖) := by
          fin_cases i
          · exact le_max_left _ _
          · exact le_max_right _ _
        linarith
      constructor
      · exact_mod_cast (abs_le.mp hbound).1
      · exact_mod_cast (abs_le.mp hbound).2
    · push Not at hle
      have h1 : ‖∑ i : Fin 2, (c₀ i : ℝ) • u i‖ ^ 2 ≤ ‖u 0‖ ^ 2 := by
        have := hc₀_min ![1, 0] h0_mem
        simpa [Fin.sum_univ_two] using this
      nlinarith [norm_nonneg (u 0), norm_nonneg (∑ i : Fin 2, (c i : ℝ) • u i)]
  have hprim : Int.gcd (c₀ 0) (c₀ 1) = 1 := by
    let g := Int.gcd (c₀ 0) (c₀ 1)
    have hg_pos : 0 < g := by
      by_contra h0; push Not at h0
      have hg0 : g = 0 := by omega
      have h00 : c₀ 0 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg0).1
      have h01 : c₀ 1 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg0).2
      exact hc₀_ne (funext fun i => by fin_cases i <;> assumption)
    by_contra hne1
    have hg2 : 2 ≤ g := by omega
    obtain ⟨a', ha'⟩ := Int.gcd_dvd_left (c₀ 0) (c₀ 1)
    obtain ⟨b', hb'⟩ := Int.gcd_dvd_right (c₀ 0) (c₀ 1)
    let c' : Fin 2 → ℤ := ![a', b']
    have hc'_ne : c' ≠ 0 := by
      intro h0
      have ha0 : a' = 0 := congr_fun h0 0
      have hb0 : b' = 0 := congr_fun h0 1
      apply hc₀_ne; ext i; fin_cases i
      · change c₀ 0 = 0; rw [ha', ha0, mul_zero]
      · change c₀ 1 = 0; rw [hb', hb0, mul_zero]
    have hscale : ∑ i : Fin 2, (c₀ i : ℝ) • u i = (g : ℝ) • ∑ i : Fin 2, (c' i : ℝ) • u i := by
      have haR : (c₀ 0 : ℝ) = (g : ℝ) * (a' : ℝ) := by exact_mod_cast ha'
      have hbR : (c₀ 1 : ℝ) = (g : ℝ) * (b' : ℝ) := by exact_mod_cast hb'
      rw [Fin.sum_univ_two, Fin.sum_univ_two, haR, hbR]
      dsimp only [c']
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_smul]
    have hnorm_pos : 0 < ‖∑ i : Fin 2, (c' i : ℝ) • u i‖ ^ 2 := by
      have hne : ∑ i : Fin 2, (c' i : ℝ) • u i ≠ 0 := by
        intro h0
        apply hc'_ne; ext i
        have := Fintype.linearIndependent_iff.mp hu (fun j => (c' j : ℝ)) h0 i
        exact_mod_cast this
      positivity
    have hle := hmin_all c' hc'_ne
    rw [hscale, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)] at hle
    have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
    have hgsq : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
    nlinarith
  exact ⟨c₀, hc₀_ne, hprim, hmin_all⟩

/-- Every rank-3 lattice in `E4` attains a nonzero shortest vector, which is primitive. -/
private lemma exists_shortest_nonzero_3 (u : Fin 3 → E4) (hu : LinearIndependent ℝ u) :
    ∃ c₀ : Fin 3 → ℤ, c₀ ≠ 0 ∧ Nat.gcd (Int.gcd (c₀ 0) (c₀ 1)) (c₀ 2).natAbs = 1 ∧
      ∀ c : Fin 3 → ℤ, c ≠ 0 →
        ‖∑ i : Fin 3, (c₀ i : ℝ) • u i‖ ^ 2 ≤ ‖∑ i : Fin 3, (c i : ℝ) • u i‖ ^ 2 := by
  have hdet_pos : 0 < (gramMatrix u).det := gramMatrix_det_pos_3 u hu
  let Ginv := (gramMatrix u)⁻¹
  let ustar : Fin 3 → E4 := fun i => ∑ j : Fin 3, Ginv i j • u j
  have hinner : ∀ i j : Fin 3, ⟪ustar i, u j⟫_ℝ = if i = j then 1 else 0 := fun i j => by
    dsimp only [ustar]; rw [sum_inner]
    have hmul : ∑ k : Fin 3, ⟪Ginv i k • u k, u j⟫_ℝ = (Ginv * gramMatrix u) i j := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_left]; rfl
    rw [hmul, Matrix.nonsing_inv_mul _ hdet_pos.ne'.isUnit, Matrix.one_apply]
  let Mbound : ℝ := max (‖ustar 0‖ * ‖u 0‖) (max (‖ustar 1‖ * ‖u 0‖) (‖ustar 2‖ * ‖u 0‖))
  obtain ⟨N, hN⟩ := exists_nat_gt Mbound
  let B : Finset (Fin 3 → ℤ) :=
    (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ≠ 0)
  have h0_mem : (![1, 0, 0] : Fin 3 → ℤ) ∈ B := by
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => Finset.mem_Icc.mpr ?_, ?_⟩
    · have hN1 : 1 ≤ N := by
        have h1 : 1 ≤ ‖ustar 0‖ * ‖u 0‖ := by
          have := abs_real_inner_le_norm (ustar 0) (u 0)
          rw [hinner 0 0, ite_eq_left rfl, abs_one] at this; exact this
        have hlt : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_trans h1 (le_max_left _ _)) hN
        exact_mod_cast hlt.le
      fin_cases i
      · simp; omega
      · simp
      · simp
    · intro h; have := congr_fun h 0; simp at this
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ :=
    Finset.exists_min_image B (fun c => ‖∑ i : Fin 3, (c i : ℝ) • u i‖ ^ 2) ⟨![1, 0, 0], h0_mem⟩
  have hc₀_ne : c₀ ≠ 0 := (Finset.mem_filter.mp hc₀_mem).2
  have hmin_all : ∀ c : Fin 3 → ℤ, c ≠ 0 →
      ‖∑ i : Fin 3, (c₀ i : ℝ) • u i‖ ^ 2 ≤ ‖∑ i : Fin 3, (c i : ℝ) • u i‖ ^ 2 := by
    intro c hc
    by_cases hle : ‖∑ i : Fin 3, (c i : ℝ) • u i‖ ≤ ‖u 0‖
    · apply hc₀_min
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => Finset.mem_Icc.mpr ?_, hc⟩
      have hci : |(c i : ℝ)| ≤ ‖ustar i‖ * ‖∑ j : Fin 3, (c j : ℝ) • u j‖ := by
        have heq : ⟪ustar i, ∑ j : Fin 3, (c j : ℝ) • u j⟫_ℝ = (c i : ℝ) := by
          rw [inner_sum]
          simp only [real_inner_smul_right, hinner, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [← heq]; exact abs_real_inner_le_norm _ _
      have hbound : |(c i : ℝ)| ≤ (N : ℝ) := by
        have h1 : ‖ustar i‖ * ‖∑ j : Fin 3, (c j : ℝ) • u j‖ ≤ ‖ustar i‖ * ‖u 0‖ :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
        have h2 : ‖ustar i‖ * ‖u 0‖ ≤ Mbound := by
          dsimp only [Mbound]; fin_cases i
          · exact le_max_left _ _
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_right _ _) (le_max_right _ _)
        linarith
      constructor
      · exact_mod_cast (abs_le.mp hbound).1
      · exact_mod_cast (abs_le.mp hbound).2
    · push Not at hle
      have h1 : ‖∑ i : Fin 3, (c₀ i : ℝ) • u i‖ ^ 2 ≤ ‖u 0‖ ^ 2 := by
        have := hc₀_min ![1, 0, 0] h0_mem
        simpa [Fin.sum_univ_three] using this
      nlinarith [norm_nonneg (u 0), norm_nonneg (∑ i : Fin 3, (c i : ℝ) • u i)]
  have hprim : Nat.gcd (Int.gcd (c₀ 0) (c₀ 1)) (c₀ 2).natAbs = 1 := by
    let g := Nat.gcd (Int.gcd (c₀ 0) (c₀ 1)) (c₀ 2).natAbs
    have hg_pos : 0 < g := by
      by_contra h0; push Not at h0
      have hg0 : g = 0 := by omega
      have h01 : Int.gcd (c₀ 0) (c₀ 1) = 0 := (Nat.gcd_eq_zero_iff.mp hg0).1
      have hc0 : c₀ 0 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h01).1
      have hc1 : c₀ 1 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h01).2
      have hc2 : c₀ 2 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg0).2
      exact hc₀_ne (funext fun i => by fin_cases i <;> assumption)
    by_contra hne1
    have hg2 : 2 ≤ g := by omega
    have hd01 : g ∣ Int.gcd (c₀ 0) (c₀ 1) := Nat.gcd_dvd_left (Int.gcd (c₀ 0) (c₀ 1)) (c₀ 2).natAbs
    obtain ⟨a', ha'⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr hd01) (Int.gcd_dvd_left (c₀ 0) (c₀ 1))
    obtain ⟨b', hb'⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr hd01) (Int.gcd_dvd_right (c₀ 0) (c₀ 1))
    obtain ⟨d', hd'⟩ := Int.natCast_dvd.mpr (Nat.gcd_dvd_right (Int.gcd (c₀ 0) (c₀ 1)) (c₀ 2).natAbs)
    let c' : Fin 3 → ℤ := ![a', b', d']
    have hc'_ne : c' ≠ 0 := by
      intro h0
      have ha0 : a' = 0 := congr_fun h0 0
      have hb0 : b' = 0 := congr_fun h0 1
      have hd0 : d' = 0 := congr_fun h0 2
      apply hc₀_ne; ext i; fin_cases i
      · change c₀ 0 = 0; rw [ha', ha0, mul_zero]
      · change c₀ 1 = 0; rw [hb', hb0, mul_zero]
      · change c₀ 2 = 0; rw [hd', hd0, mul_zero]
    have hscale : ∑ i : Fin 3, (c₀ i : ℝ) • u i = (g : ℝ) • ∑ i : Fin 3, (c' i : ℝ) • u i := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three, ha', hb', hd']
      dsimp only [c', g]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_mul,
        Int.cast_natCast, smul_add, smul_smul]
    have hnorm_pos : 0 < ‖∑ i : Fin 3, (c' i : ℝ) • u i‖ ^ 2 := by
      have hne : ∑ i : Fin 3, (c' i : ℝ) • u i ≠ 0 := by
        intro h0
        apply hc'_ne; ext i
        have := Fintype.linearIndependent_iff.mp hu (fun j => (c' j : ℝ)) h0 i
        exact_mod_cast this
      positivity
    have hle := hmin_all c' hc'_ne
    rw [hscale, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)] at hle
    have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
    have hgsq : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
    nlinarith
  exact ⟨c₀, hc₀_ne, hprim, hmin_all⟩

/-! ## Section 3: Origin in Support, Dyadic Order, and Odd Inverse Mod `2^e` -/

/-- If `a` has nonzero isolated origin mass `ρ`, then `0 ∈ ArraySupp a`. -/
private lemma zero_mem_arraySupp_of_isolated (a : (Fin 4 → ℤ) → ℤ) (ρ : ℝ) (hρ : ρ ≠ 0)
    (hIso : HasIsolatedOriginMass a ρ) : (0 : Fin 4 → ℝ) ∈ ArraySupp a := by
  intro hnot
  obtain ⟨r₁, hr₁, hzero⟩ := hnot
  obtain ⟨r₂, hr₂, hiso⟩ := hIso
  let δ : ℝ := min (min r₁ r₂ / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le4 : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_lt1 : δ < r₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_left r₁ r₂])
  have hδ_lt2 : δ < r₂ := lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_right r₁ r₂])
  let c : ℝ := (Real.sin (Real.pi * δ)) ^ 2
  have hc_pos : 0 < c := by
    have hsin : 0 < Real.sin (Real.pi * δ) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    positivity
  let bump : ContDiffBump (0 : ℝ) :=
    { rIn := c / 2
      rOut := c
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let ψ : ℝ → ℝ := fun t => bump ((Real.sin (Real.pi * t)) ^ 2)
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    bump.contDiff.comp ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2)
  have hψ_per : ∀ (t : ℝ) (m : ℤ), ψ (t + (m : ℝ)) = ψ t := by
    intro t m; dsimp only [ψ]
    congr 1
    have hsin : Real.sin (Real.pi * (t + (m : ℝ))) = (-1 : ℝ) ^ m * Real.sin (Real.pi * t) := by
      have : Real.pi * (t + (m : ℝ)) = Real.pi * t + (m : ℝ) * Real.pi := by ring
      rw [this, Real.sin_add_int_mul_pi]
    rw [hsin, mul_pow]
    have hsq1 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    rw [hsq1, one_mul]
  have hψ_zero : ψ 0 ≠ 0 := by
    have h1 : ψ 0 = 1 := by
      dsimp only [ψ]
      have h0 : (Real.sin (Real.pi * 0)) ^ 2 = 0 := by simp
      rw [h0]
      exact bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
    rw [h1]; norm_num
  have hψ_supp : ∀ t : ℝ, ψ t ≠ 0 → ∃ m : ℤ, |t - (m : ℝ)| < δ := by
    intro t ht
    have hlt_c : (Real.sin (Real.pi * t)) ^ 2 < c := by
      by_contra hge; push Not at hge
      apply ht
      apply bump.zero_of_le_dist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
      exact hge
    let m : ℤ := round t
    refine ⟨m, ?_⟩
    have hfrac : |t - (m : ℝ)| ≤ 1 / 2 := abs_sub_round t
    have hsin_eq : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t - (m : ℝ)|) := by
      have h1 : Real.pi * t = Real.pi * (t - (m : ℝ)) + (m : ℝ) * Real.pi := by ring
      rw [h1, Real.sin_add_int_mul_pi, abs_mul]
      have hpm : |(-1 : ℝ) ^ m| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
      rw [hpm, one_mul]
      have h2 : |Real.sin (Real.pi * (t - (m : ℝ)))| = Real.sin (|Real.pi * (t - (m : ℝ))|) := by
        rcases le_or_gt 0 (t - (m : ℝ)) with hge | hlt
        · rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hge),
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hge)
              (by nlinarith [Real.pi_pos, (abs_le.mp hfrac).2]))]
        · have hneg : Real.pi * (t - (m : ℝ)) < 0 := mul_neg_of_pos_of_neg Real.pi_pos hlt
          have hpos_neg : 0 ≤ -(Real.pi * (t - (m : ℝ))) := by linarith
          have hsin_nn : 0 ≤ Real.sin (-(Real.pi * (t - (m : ℝ)))) :=
            Real.sin_nonneg_of_nonneg_of_le_pi hpos_neg
              (by nlinarith [Real.pi_pos, (abs_le.mp hfrac).1])
          rw [abs_of_neg hneg, ← abs_neg (Real.sin _), ← Real.sin_neg, abs_of_nonneg hsin_nn]
      rw [h2, abs_mul, abs_of_pos Real.pi_pos]
    have hlt_sin : Real.sin (Real.pi * |t - (m : ℝ)|) < Real.sin (Real.pi * δ) := by
      have h2 : |Real.sin (Real.pi * t)| < |Real.sin (Real.pi * δ)| := sq_lt_sq.mp hlt_c
      rw [hsin_eq, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by nlinarith [Real.pi_pos]))] at h2
      exact h2
    have hlt_arg : Real.pi * |t - (m : ℝ)| < Real.pi * δ := by
      by_contra hge; push Not at hge
      have hle_sin := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Real.pi_pos, hδ_pos]) (by nlinarith [Real.pi_pos, hfrac]) hge
      linarith
    exact lt_of_mul_lt_mul_left hlt_arg Real.pi_pos.le
  let φ : (Fin 4 → ℝ) → ℂ := fun x =>
    (ψ (x 0) : ℂ) * (ψ (x 1) : ℂ) * (ψ (x 2) : ℂ) * (ψ (x 3) : ℂ)
  have hφ_sp : SmoothPeriodic φ := by
    refine ⟨?_, ?_⟩
    · have hcomp : ∀ i : Fin 4, ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => (ψ (x i) : ℂ)) := fun i =>
        Complex.ofRealCLM.contDiff.comp
          (hψ_smooth.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff)
      exact (((hcomp 0).mul (hcomp 1)).mul (hcomp 2)).mul (hcomp 3)
    · intro x m; dsimp only [φ]
      rw [hψ_per, hψ_per, hψ_per, hψ_per]
  have hφ_supp : ∀ y : Fin 4 → ℝ, φ y ≠ 0 → ∃ m : Fin 4 → ℤ, ∀ i, |y i - (m i : ℝ)| < δ := by
    intro y hy
    have hall : ∀ i : Fin 4, ∃ mi : ℤ, |y i - (mi : ℝ)| < δ := fun i => by
      apply hψ_supp (y i)
      intro h0; apply hy; dsimp only [φ]
      fin_cases i
      · change ψ (y 0) = 0 at h0; simp [h0]
      · change ψ (y 1) = 0 at h0; simp [h0]
      · change ψ (y 2) = 0 at h0; simp [h0]
      · change ψ (y 3) = 0 at h0; simp [h0]
    choose m hm using hall
    exact ⟨m, hm⟩
  have h0_pair : arrayPairing a φ = 0 := hzero φ hφ_sp fun y hy => by
    obtain ⟨m, hm⟩ := hφ_supp y hy
    exact ⟨m, fun i => by simpa using lt_trans (hm i) hδ_lt1⟩
  have hiso_pair : arrayPairing a φ = (ρ : ℂ) * φ 0 := hiso φ hφ_sp fun y hy => by
    obtain ⟨m, hm⟩ := hφ_supp y hy
    exact ⟨m, fun i => lt_trans (hm i) hδ_lt2⟩
  have hφ0_ne : φ 0 ≠ 0 := by
    dsimp only [φ]
    have hne : (ψ 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hψ_zero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hne hne) hne) hne
  have hprod0 : (ρ : ℂ) * φ 0 = 0 := hiso_pair.symm.trans h0_pair
  exact (mul_eq_zero.mp hprod0).elim (fun h => hρ (Complex.ofReal_eq_zero.mp h)) hφ0_ne

private lemma hasScalarOrder_two_iff (θ : ℝ) :
    HasScalarOrder θ 2 ↔ ∃ m : ℤ, θ = (m : ℝ) + 1 / 2 := by
  constructor
  · rintro ⟨_, ⟨n, hn⟩, hmin⟩
    have hodd : Odd n := by
      by_contra hnot
      obtain ⟨m, hm⟩ := Int.not_odd_iff_even.mp hnot
      apply hmin 1 (by norm_num) (by norm_num)
      exact ⟨m, by push_cast [hm] at hn ⊢; linarith⟩
    obtain ⟨m, rfl⟩ := hodd
    exact ⟨m, by push_cast at hn ⊢; linarith⟩
  · rintro ⟨m, rfl⟩
    refine ⟨by norm_num, ⟨2 * m + 1, by push_cast; ring⟩, fun k hk1 hk2 => ?_⟩
    have hk : k = 1 := by omega
    subst hk; rintro ⟨n, hn⟩
    have : (2 : ℝ) * (n : ℝ) = 2 * (m : ℝ) + 1 := by linarith
    have : 2 * n = 2 * m + 1 := by exact_mod_cast this
    omega

private lemma exists_int_dist_le_half (x : ℝ) : ∃ i : ℤ, |x - (i : ℝ)| ≤ 1 / 2 :=
  ⟨round x, abs_sub_round x⟩

/-- Odd inverse modulo `2^e` via Bezout on `ℤ`. -/
private lemma int_odd_inv_pow_two (A : ℤ) (hA : Odd A) (e : ℕ) (he : 1 ≤ e) :
    ∃ k : ℕ, Odd k ∧ ∃ i : ℤ, (k : ℤ) * A - 1 = ((2 ^ e : ℕ) : ℤ) * i := by
  let M : ℕ := 2 ^ e
  have hM_pos : 0 < M := by positivity
  have hcop : Int.gcd A (M : ℤ) = 1 := by
    change Nat.gcd A.natAbs M = 1
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    obtain ⟨r, hr⟩ := hA
    rcases Int.natAbs_eq A with h | h <;> exact ⟨A.natAbs / 2, by omega⟩
  obtain ⟨u, v, huv⟩ := int_bezout_coprime A (M : ℤ) hcop
  let kZ : ℤ := u % (M : ℤ)
  have hkZ_nn : 0 ≤ kZ := Int.emod_nonneg u (by positivity)
  let k : ℕ := kZ.toNat
  have hk_cast : (k : ℤ) = kZ := Int.toNat_of_nonneg hkZ_nn
  have hmod : (M : ℤ) ∣ (k : ℤ) - u := by
    rw [hk_cast]; dsimp only [kZ]
    refine ⟨-(u / (M : ℤ)), ?_⟩
    have := Int.mul_ediv_add_emod u (M : ℤ)
    linarith
  obtain ⟨q, hq⟩ := hmod
  have hkA : (k : ℤ) * A - 1 = (M : ℤ) * (q * A - v) := by
    have hk_eq : (k : ℤ) = u + (M : ℤ) * q := by linarith
    rw [hk_eq]; linarith
  have hk_odd : Odd k := by
    by_contra hnot
    obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hnot
    have h2M : (2 : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_pow_self 2 (by omega))
    obtain ⟨m2, hm2⟩ := h2M
    have : (2 : ℤ) * ((r : ℤ) * A - m2 * (q * A - v)) = 1 := by
      have hrZ : (k : ℤ) = 2 * (r : ℤ) := by omega
      rw [hrZ, hm2] at hkA; linarith
    omega
  exact ⟨k, hk_odd, q * A - v, hkA⟩

private lemma notIntVec_odd_mul_of_hasTorusOrder {d m k : ℕ} {x : Fin d → ℝ}
    (hm : 1 ≤ m) (hx : HasTorusOrder x (2 ^ m)) (hk : Odd k) :
    Nat.Coprime k (2 ^ m) ∧ NotIntVec (fun i => (k : ℝ) * x i) := by
  have hcop : Nat.Coprime k (2 ^ m) :=
    Nat.Coprime.pow_right m (Nat.coprime_two_right.mpr hk)
  refine ⟨hcop, ?_⟩
  by_contra hnot
  unfold NotIntVec at hnot; push Not at hnot
  choose n hn using hnot
  obtain ⟨_, h2m, hmin⟩ := hx
  choose p hp using h2m
  obtain ⟨u, v, huv⟩ := int_bezout_coprime (k : ℤ) ((2 ^ m : ℕ) : ℤ)
    (by change Nat.gcd (k : ℤ).natAbs ((2 ^ m : ℕ) : ℤ).natAbs = 1; simpa using hcop)
  apply hmin 1 (by norm_num) (by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega)
  intro i
  refine ⟨u * n i + v * p i, ?_⟩
  have huvR : (k : ℝ) * (u : ℝ) + ((2 ^ m : ℕ) : ℝ) * (v : ℝ) = 1 := by exact_mod_cast huv
  have h1 : (k : ℝ) * x i = (n i : ℝ) := hn i
  have h2 : ((2 ^ m : ℕ) : ℝ) * x i = (p i : ℝ) := hp i
  have hcalc : (1 : ℝ) * x i = (u : ℝ) * ((k : ℝ) * x i) + (v : ℝ) * (((2 ^ m : ℕ) : ℝ) * x i) := by
    calc (1 : ℝ) * x i = ((k : ℝ) * (u : ℝ) + ((2 ^ m : ℕ) : ℝ) * (v : ℝ)) * x i := by rw [huvR]
      _ = (u : ℝ) * ((k : ℝ) * x i) + (v : ℝ) * (((2 ^ m : ℕ) : ℝ) * x i) := by ring
  rw [h1, h2] at hcalc
  push_cast; linarith

private lemma padicValNat_two_32 : padicValNat 2 32 = 5 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def, show (32 : ℕ) = 2 ^ 5 by norm_num]
  exact Nat.multiplicity_prime_pow 5

/-! ## Section 4: Triangular Torus, `A₂` Covering Radius, and Root Unbiased Rounding -/

private def qTri (t s : ℝ) : ℝ := t ^ 2 - t * s + s ^ 2
private def QTriLe (t s c : ℝ) : Prop := ∃ i j : ℤ, qTri (t - (i : ℝ)) (s - (j : ℝ)) ≤ c
private def QTriLt (t s c : ℝ) : Prop := ∃ i j : ℤ, qTri (t - (i : ℝ)) (s - (j : ℝ)) < c
private def TriHasHalf (t s : ℝ) : Prop :=
  HasScalarOrder t 2 ∨ HasScalarOrder s 2 ∨ HasScalarOrder (t - s) 2
private def TriDyadic (t s : ℝ) : Prop :=
  ∃ a : ℕ, (∃ i : ℤ, ((2 ^ a : ℕ) : ℝ) * t = (i : ℝ)) ∧
           (∃ j : ℤ, ((2 ^ a : ℕ) : ℝ) * s = (j : ℝ))

private lemma qTri_sq (t s : ℝ) : qTri t s = (t - s / 2) ^ 2 + 3 * s ^ 2 / 4 := by
  unfold qTri; ring

private lemma qTri_nonneg (t s : ℝ) : 0 ≤ qTri t s := by
  rw [qTri_sq]; positivity

private lemma qTri_swap (t s : ℝ) : qTri s t = qTri t s := by
  unfold qTri; ring

private lemma QTriLt_swap {t s c : ℝ} (h : QTriLt s t c) : QTriLt t s c := by
  obtain ⟨j, i, hij⟩ := h; exact ⟨i, j, by rw [qTri_swap]; exact hij⟩

private lemma QTriLt_shear {t s c : ℝ} (h : QTriLt t (t - s) c) : QTriLt t s c := by
  obtain ⟨i, j, hij⟩ := h
  refine ⟨i, i - j, ?_⟩
  have heq : qTri (t - (i : ℝ)) (s - ((i - j : ℤ) : ℝ)) =
      qTri (t - (i : ℝ)) ((t - s) - (j : ℝ)) := by
    unfold qTri; push_cast; ring
  rw [heq]; exact hij

/-- Squared covering radius of the unit triangular form `qTri`: `≤ 1/3`. -/
private lemma qTri_covering_radius (t s : ℝ) : QTriLe t s (1 / 3) := by
  have htri : ∀ x y : ℝ, 0 ≤ y → y ≤ x → x ≤ 1 →
      qTri x y ≤ 1 / 3 ∨ qTri (x - 1) y ≤ 1 / 3 ∨ qTri (x - 1) (y - 1) ≤ 1 / 3 := by
    intro x y hy hyx hx1
    by_contra hnot; push Not at hnot
    obtain ⟨hA, hB, hC⟩ := hnot
    have hident : (1 - x) * qTri x y + (x - y) * qTri (x - 1) y + y * qTri (x - 1) (y - 1) =
        1 / 3 - qTri (x - 2 / 3) (y - 1 / 3) := by
      unfold qTri; ring
    have hle : (1 - x) * qTri x y + (x - y) * qTri (x - 1) y + y * qTri (x - 1) (y - 1) ≤ 1 / 3 := by
      linarith [hident, qTri_nonneg (x - 2 / 3) (y - 1 / 3)]
    have hgt : 1 / 3 < (1 - x) * qTri x y + (x - y) * qTri (x - 1) y + y * qTri (x - 1) (y - 1) := by
      by_cases h10 : 0 < 1 - x
      · nlinarith
      · by_cases h20 : 0 < x - y
        · nlinarith
        · have hy_pos : 0 < y := by linarith
          nlinarith
    linarith
  let a0 : ℤ := ⌊t⌋; let b0 : ℤ := ⌊s⌋
  let x : ℝ := t - (a0 : ℝ); let y : ℝ := s - (b0 : ℝ)
  have hx0 : 0 ≤ x := sub_nonneg.mpr (Int.floor_le t)
  have hx1 : x ≤ 1 := sub_le_iff_le_add'.mpr (Int.lt_floor_add_one t).le
  have hy0 : 0 ≤ y := sub_nonneg.mpr (Int.floor_le s)
  have hy1 : y ≤ 1 := sub_le_iff_le_add'.mpr (Int.lt_floor_add_one s).le
  by_cases hyx : y ≤ x
  · rcases htri x y hy0 hyx hx1 with hA | hB | hC
    · exact ⟨a0, b0, hA⟩
    · exact ⟨a0 + 1, b0, by convert hB using 1; congr 1; push_cast; dsimp only [x]; ring⟩
    · exact ⟨a0 + 1, b0 + 1, by
        convert hC using 1; congr 1 <;> (push_cast; dsimp only [x, y]; ring)⟩
  · push Not at hyx
    rcases htri y x hx0 hyx.le hy1 with hA | hB | hC
    · exact ⟨a0, b0, by rw [qTri_swap]; exact hA⟩
    · exact ⟨a0, b0 + 1, by
        rw [qTri_swap]; convert hB using 1; congr 1; push_cast; dsimp only [y]; ring⟩
    · exact ⟨a0 + 1, b0 + 1, by
        rw [qTri_swap]; convert hC using 1; congr 1 <;> (push_cast; dsimp only [x, y]; ring)⟩

/-- Reduce a dyadic real number to lowest dyadic form `c / 2^e` (`e = 0 ∨ Odd c`). -/
private lemma dyadic_lowest_form (x : ℝ) :
    ∀ (M : ℕ) (m : ℤ), ((2 ^ M : ℕ) : ℝ) * x = (m : ℝ) →
      ∃ (e : ℕ) (c : ℤ), e ≤ M ∧ (e = 0 ∨ Odd c) ∧ x = (c : ℝ) / ((2 ^ e : ℕ) : ℝ) := by
  intro M
  induction M with
  | zero => intro m hm; exact ⟨0, m, le_rfl, Or.inl rfl, by simpa using hm⟩
  | succ M ih =>
    intro m hm
    by_cases hodd : Odd m
    · refine ⟨M + 1, m, le_rfl, Or.inr hodd, ?_⟩
      have hpos : ((2 ^ (M + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      rw [eq_div_iff hpos, mul_comm]; exact hm
    · obtain ⟨m', hm'⟩ := Int.not_odd_iff_even.mp hodd
      have hm2 : ((2 ^ M : ℕ) : ℝ) * x = (m' : ℝ) := by
        rw [hm'] at hm
        push_cast [pow_succ'] at hm ⊢
        linarith
      obtain ⟨e, c, he, hco, hxeq⟩ := ih m' hm2
      exact ⟨e, c, Nat.le_succ_of_le he, hco, hxeq⟩

/-- Triangular torus (non-half minimum): if `(t, s)` is dyadic and has no half,
some odd multiple `(k t, k s)` has `Q(k t, k s) < 1/8`. -/
private lemma tri_torus_no_half_min (t s : ℝ) (hd : TriDyadic t s) (hn : ¬ TriHasHalf t s) :
    ∃ k : ℕ, Odd k ∧ QTriLt ((k : ℝ) * t) ((k : ℝ) * s) (1 / 8) := by
  have hcore : ∀ (t' s' : ℝ) (a : ℕ) (A : ℤ) (b : ℕ) (B : ℤ),
      2 ≤ a → Odd A → t' = (A : ℝ) / ((2 ^ a : ℕ) : ℝ) →
      b < a → (b = 0 ∨ (2 ≤ b ∧ Odd B)) → s' = (B : ℝ) / ((2 ^ b : ℕ) : ℝ) →
      ∃ k : ℕ, Odd k ∧ QTriLt ((k : ℝ) * t') ((k : ℝ) * s') (1 / 8) := by
    intro t' s' a A b B ha hA ht' hba hb hs'
    rcases hb with rfl | ⟨hb2, hB⟩
    · obtain ⟨k, hk_odd, i, hi⟩ := int_odd_inv_pow_two A hA a (by omega)
      refine ⟨k, hk_odd, i, (k : ℤ) * B, ?_⟩
      rw [qTri_sq, ht', hs', pow_zero, Nat.cast_one, div_one]
      have hs0 : (k : ℝ) * (B : ℝ) - (((k : ℤ) * B : ℤ) : ℝ) = 0 := by push_cast; ring
      have hMa_pos : (0 : ℝ) < ((2 ^ a : ℕ) : ℝ) := by positivity
      have hMa4 : (4 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by
        have : 4 ≤ 2 ^ a := calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
        exact_mod_cast this
      have hdiff : (k : ℝ) * ((A : ℝ) / ((2 ^ a : ℕ) : ℝ)) - (i : ℝ) = 1 / ((2 ^ a : ℕ) : ℝ) := by
        have hiR : (k : ℝ) * (A : ℝ) - 1 = ((2 ^ a : ℕ) : ℝ) * (i : ℝ) := by exact_mod_cast hi
        field_simp [hMa_pos.ne']; linarith
      rw [hs0, hdiff]
      have hle4 : 1 / ((2 ^ a : ℕ) : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hMa4
      have hnn : 0 ≤ 1 / ((2 ^ a : ℕ) : ℝ) := by positivity
      nlinarith
    · obtain ⟨k₀, hk0_odd, j₀, hj₀⟩ := int_odd_inv_pow_two B hB b (by omega)
      let Mb : ℕ := 2 ^ b
      have hMb_pos : (0 : ℝ) < (Mb : ℝ) := by positivity
      have hMb4 : (4 : ℝ) ≤ (Mb : ℝ) := by
        have : 4 ≤ 2 ^ b := calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb2
        exact_mod_cast this
      have hs_val : (k₀ : ℝ) * s' - (j₀ : ℝ) = 1 / (Mb : ℝ) := by
        rw [hs']
        have hjR : (k₀ : ℝ) * (B : ℝ) - 1 = (Mb : ℝ) * (j₀ : ℝ) := by exact_mod_cast hj₀
        change (k₀ : ℝ) * ((B : ℝ) / (Mb : ℝ)) - (j₀ : ℝ) = 1 / (Mb : ℝ)
        field_simp [hMb_pos.ne']; linarith
      have hMb_sq : (1 / (Mb : ℝ)) ^ 2 ≤ 1 / 16 := by
        have hle : 1 / (Mb : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hMb4
        nlinarith [show (0 : ℝ) ≤ 1 / (Mb : ℝ) by positivity]
      let θ : ℝ := (k₀ : ℝ) * t' - 1 / (2 * (Mb : ℝ))
      obtain ⟨i₀, hi₀⟩ := exists_int_dist_le_half θ
      by_cases hle4 : |θ - (i₀ : ℝ)| ≤ 1 / 4
      · refine ⟨k₀, hk0_odd, i₀, j₀, ?_⟩
        rw [qTri_sq, hs_val]
        have hsub : (k₀ : ℝ) * t' - (i₀ : ℝ) - 1 / (Mb : ℝ) / 2 = θ - (i₀ : ℝ) := by
          dsimp only [θ]; ring
        rw [hsub]
        have h1 : (θ - (i₀ : ℝ)) ^ 2 ≤ 1 / 16 := by
          nlinarith [sq_abs (θ - (i₀ : ℝ)), abs_nonneg (θ - (i₀ : ℝ))]
        linarith
      · push Not at hle4
        let shift : ℕ := 2 ^ (a - 1)
        have hshift_even : Even shift := by
          exact ⟨2 ^ (a - 2), by dsimp only [shift]; rw [← two_mul, ← pow_succ']; congr 1; omega⟩
        have hk1_odd : Odd (k₀ + shift) := hk0_odd.add_even hshift_even
        have hm_s : (shift : ℝ) * s' = (((2 ^ (a - 1 - b) : ℕ) : ℤ) * B : ℤ) := by
          rw [hs']; dsimp only [shift]
          have hpow : (2 ^ (a - 1) : ℕ) = 2 ^ (a - 1 - b) * 2 ^ b := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]; push_cast
          have hne : ((2 : ℝ) ^ b) ≠ 0 := by positivity
          field_simp [hne]
        let m_s : ℤ := ((2 ^ (a - 1 - b) : ℕ) : ℤ) * B
        obtain ⟨qA, hqA⟩ := hA
        have hshift_t : (shift : ℝ) * t' = (qA : ℝ) + 1 / 2 := by
          rw [ht']; dsimp only [shift]
          have hpow : (2 ^ a : ℕ) = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
          rw [hpow, hqA]; push_cast
          have hne : ((2 : ℝ) ^ (a - 1)) ≠ 0 := by positivity
          field_simp [hne]
        have hex_i1 : ∃ i₁ : ℤ, |(θ + (qA : ℝ) + 1 / 2) - (i₁ : ℝ)| ≤ 1 / 4 := by
          by_cases hpos : 0 ≤ θ - (i₀ : ℝ)
          · refine ⟨i₀ + qA + 1, ?_⟩
            have hle : θ - (i₀ : ℝ) ≤ 1 / 2 := (abs_le.mp hi₀).2
            have hgt : 1 / 4 < θ - (i₀ : ℝ) := by rwa [abs_of_nonneg hpos] at hle4
            push_cast; rw [abs_le]; constructor <;> linarith
          · refine ⟨i₀ + qA, ?_⟩
            have hge : -(1 / 2 : ℝ) ≤ θ - (i₀ : ℝ) := (abs_le.mp hi₀).1
            have hlt : θ - (i₀ : ℝ) < -(1 / 4 : ℝ) := by
              rw [abs_of_neg (lt_of_not_ge hpos)] at hle4; linarith
            push_cast; rw [abs_le]; constructor <;> linarith
        obtain ⟨i₁, hi₁⟩ := hex_i1
        refine ⟨k₀ + shift, hk1_odd, i₁, j₀ + m_s, ?_⟩
        rw [qTri_sq]
        have hs1 : ((k₀ + shift : ℕ) : ℝ) * s' - ((j₀ + m_s : ℤ) : ℝ) = 1 / (Mb : ℝ) := by
          push_cast; rw [add_mul]; linarith [hs_val, hm_s]
        have ht1 : ((k₀ + shift : ℕ) : ℝ) * t' - (i₁ : ℝ) - 1 / (Mb : ℝ) / 2 =
            (θ + (qA : ℝ) + 1 / 2) - (i₁ : ℝ) := by
          push_cast; rw [add_mul, hshift_t]; dsimp only [θ]; ring
        rw [hs1, ht1]
        have h1 : ((θ + (qA : ℝ) + 1 / 2) - (i₁ : ℝ)) ^ 2 ≤ 1 / 16 := by
          nlinarith [sq_abs ((θ + (qA : ℝ) + 1 / 2) - (i₁ : ℝ)),
            abs_nonneg ((θ + (qA : ℝ) + 1 / 2) - (i₁ : ℝ))]
        linarith
  obtain ⟨N, ⟨iN, hiN⟩, ⟨jN, hjN⟩⟩ := hd
  obtain ⟨a, A, _, ha_odd, ht_eq⟩ := dyadic_lowest_form t N iN hiN
  obtain ⟨b, B, _, hb_odd, hs_eq⟩ := dyadic_lowest_form s N jN hjN
  have ha_ne1 : a ≠ 1 := by
    intro h1; subst h1
    rcases ha_odd with h0 | hodd
    · omega
    · apply hn; left; rw [hasScalarOrder_two_iff]
      obtain ⟨r, rfl⟩ := hodd; exact ⟨r, by rw [ht_eq]; push_cast; ring⟩
  have hb_ne1 : b ≠ 1 := by
    intro h1; subst h1
    rcases hb_odd with h0 | hodd
    · omega
    · apply hn; right; left; rw [hasScalarOrder_two_iff]
      obtain ⟨r, rfl⟩ := hodd; exact ⟨r, by rw [hs_eq]; push_cast; ring⟩
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · subst ha0 hb0
      refine ⟨1, odd_one, A, B, ?_⟩
      rw [ht_eq, hs_eq]; simp [qTri]
    · have hb2 : 2 ≤ b := by omega
      have hB : Odd B := hb_odd.resolve_left hb0
      obtain ⟨k, hk, hlt⟩ := hcore s t b B 0 A hb2 hB hs_eq (by omega) (Or.inl rfl)
        (by simpa [ha0] using ht_eq)
      exact ⟨k, hk, QTriLt_swap hlt⟩
  · have ha2 : 2 ≤ a := by omega
    have hA : Odd A := ha_odd.resolve_left ha0
    by_cases hba : b < a
    · have hb_ok : b = 0 ∨ (2 ≤ b ∧ Odd B) := by
        by_cases hb0 : b = 0
        · exact Or.inl hb0
        · exact Or.inr ⟨by omega, hb_odd.resolve_left hb0⟩
      exact hcore t s a A b B ha2 hA ht_eq hba hb_ok hs_eq
    · by_cases hab : a < b
      · have hb2 : 2 ≤ b := by omega
        have hB : Odd B := hb_odd.resolve_left (by omega)
        obtain ⟨k, hk, hlt⟩ := hcore s t b B a A hb2 hB hs_eq hab (Or.inr ⟨ha2, hA⟩) ht_eq
        exact ⟨k, hk, QTriLt_swap hlt⟩
      · have heq : a = b := by omega
        subst heq
        have hB : Odd B := hb_odd.resolve_left ha0
        obtain ⟨D, hD⟩ := hA.sub_odd hB
        have hts_eq : ((2 ^ (a - 1) : ℕ) : ℝ) * (t - s) = (D : ℝ) := by
          rw [ht_eq, hs_eq]
          have hpow : (2 ^ a : ℕ) = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
          rw [hpow]; push_cast
          have hne : ((2 : ℝ) ^ (a - 1)) ≠ 0 := by positivity
          have hAB : (A : ℝ) - (B : ℝ) = 2 * (D : ℝ) := by
            have : A - B = 2 * D := by omega
            exact_mod_cast this
          field_simp [hne]; linarith
        obtain ⟨c, C, hc_le, hc_odd, hts_red⟩ := dyadic_lowest_form (t - s) (a - 1) D hts_eq
        have hc_ne1 : c ≠ 1 := by
          intro h1; subst h1
          rcases hc_odd with h0 | hodd
          · omega
          · apply hn; right; right; rw [hasScalarOrder_two_iff]
            obtain ⟨r, rfl⟩ := hodd; exact ⟨r, by rw [hts_red]; push_cast; ring⟩
        have hca : c < a := by omega
        have hc_ok : c = 0 ∨ (2 ≤ c ∧ Odd C) := by
          by_cases hc0 : c = 0
          · exact Or.inl hc0
          · exact Or.inr ⟨by omega, hc_odd.resolve_left hc0⟩
        obtain ⟨k, hk, hlt⟩ := hcore t (t - s) a A c C ha2 hA ht_eq hca hc_ok hts_red
        have hmul : (k : ℝ) * (t - s) = (k : ℝ) * t - (k : ℝ) * s := by ring
        rw [hmul] at hlt
        exact ⟨k, hk, QTriLt_shear hlt⟩

/-- Unbiased rounding in a root basis: squared rounding error `≤ r / 2`. -/
private lemma root_unbiased_round :
    ∀ (r : ℕ) (u : Fin r → E4), (∀ j : Fin r, ‖u j‖ ^ 2 = 2) →
      ∀ a : Fin r → ℝ, ∃ c : Fin r → ℤ,
        ‖(∑ j : Fin r, a j • u j) - (∑ j : Fin r, (c j : ℝ) • u j)‖ ^ 2 ≤ (r : ℝ) / 2 := by
  intro r
  induction r with
  | zero => intro u _ a; exact ⟨Fin.elim0, by simp⟩
  | succ r ih =>
    intro u hu a
    obtain ⟨c0, hc0⟩ := ih (fun j => u j.castSucc) (fun j => hu j.castSucc) (fun j => a j.castSucc)
    let x : E4 := (∑ j : Fin r, a j.castSucc • u j.castSucc) -
                  (∑ j : Fin r, (c0 j : ℝ) • u j.castSucc)
    have hx : ‖x‖ ^ 2 ≤ (r : ℝ) / 2 := hc0
    let k : ℤ := ⌊a (Fin.last r)⌋
    let p : ℝ := a (Fin.last r) - (k : ℝ)
    have hp0 : 0 ≤ p := sub_nonneg.mpr (Int.floor_le _)
    have hp1 : p ≤ 1 := sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le
    let v : E4 := u (Fin.last r)
    have hv2 : ‖v‖ ^ 2 = 2 := hu (Fin.last r)
    have havg : (1 - p) * ‖x + p • v‖ ^ 2 + p * ‖x - (1 - p) • v‖ ^ 2 =
        ‖x‖ ^ 2 + p * (1 - p) * ‖v‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm v x]
      ring
    have hle_avg : (1 - p) * ‖x + p • v‖ ^ 2 + p * ‖x - (1 - p) • v‖ ^ 2 ≤ ((r + 1 : ℕ) : ℝ) / 2 := by
      rw [havg, hv2]; push_cast; nlinarith [sq_nonneg (p - 1 / 2)]
    have hor : ‖x + p • v‖ ^ 2 ≤ ((r + 1 : ℕ) : ℝ) / 2 ∨
               ‖x - (1 - p) • v‖ ^ 2 ≤ ((r + 1 : ℕ) : ℝ) / 2 := by
      by_contra hnot; push Not at hnot
      rcases eq_or_lt_of_le hp0 with hp0_eq | hp0_lt
      · rw [← hp0_eq] at hle_avg hnot; linarith
      · rcases eq_or_lt_of_le hp1 with hp1_eq | hp1_lt
        · rw [hp1_eq] at hle_avg hnot; linarith
        · nlinarith
    rcases hor with h1 | h2
    · let c1 : Fin (r + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) c0 k
      refine ⟨c1, ?_⟩
      have heq : (∑ j : Fin (r + 1), a j • u j) - (∑ j : Fin (r + 1), (c1 j : ℝ) • u j) =
          x + p • v := by
        simp only [Fin.sum_univ_castSucc, c1, Fin.snoc_castSucc, Fin.snoc_last]
        dsimp only [x, p, v]; module
      rw [heq]; exact h1
    · let c2 : Fin (r + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) c0 (k + 1)
      refine ⟨c2, ?_⟩
      have heq : (∑ j : Fin (r + 1), a j • u j) - (∑ j : Fin (r + 1), (c2 j : ℝ) • u j) =
          x - (1 - p) • v := by
        simp only [Fin.sum_univ_castSucc, c2, Fin.snoc_castSucc, Fin.snoc_last]
        dsimp only [x, p, v]; push_cast; module
      rw [heq]; exact h2

/-- No `4 × 4` symmetric integer matrix with diagonal `2` and off-diagonal in `{0, -1}`
has determinant `25`. -/
private lemma root_det4_ne_25 :
    ∀ a b c d e f : ℤ,
      (a = 0 ∨ a = -1) → (b = 0 ∨ b = -1) → (c = 0 ∨ c = -1) →
      (d = 0 ∨ d = -1) → (e = 0 ∨ e = -1) → (f = 0 ∨ f = -1) →
      (!![2, a, b, c; a, 2, d, e; b, d, 2, f; c, e, f, 2] : Matrix (Fin 4) (Fin 4) ℤ).det ≠ 25 := by
  have hbool : ∀ a b c d e f : Bool,
      let v : Bool → ℤ := fun x => if x then -1 else 0
      (!![2, v a, v b, v c; v a, 2, v d, v e; v b, v d, 2, v f; v c, v e, v f, 2] :
        Matrix (Fin 4) (Fin 4) ℤ).det ≠ 25 := by decide
  intro a b c d e f ha hb hc hd he hf
  have h1 := hbool (a == -1) (b == -1) (c == -1) (d == -1) (e == -1) (f == -1)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
    simpa using h1

/-! ## Section 5: Proof of `sec5_covol5_excluded` -/

/-- Helper for `sec5_covol5_excluded`: excludes the `A₂` root-sublattice case (`r = 2`,
`⟪u 0, u 1⟫ = -1`) by showing the projected 2D lattice is triangular of minimum squared
length `10/3` and applying `tri_torus_no_half_min` + `PrimeDenomLemmaStmt`. -/
private lemma sec5_covol5_A2_excluded
    (hG : G_LatticeMinBounds)
    (hAQ : AQ_FiniteAlphabetSpectrum) (hPD : PrimeDenomLemmaStmt)
    (b b2 : Fin 4 → E4) (hb : EvenIntegralBasis b)
    (a : (Fin 4 → ℤ) → ℤ) (hB : ∃ B : ℕ, ∀ v, |a v| ≤ (B : ℤ))
    (hIso : HasIsolatedOriginMass a (5 / 32))
    (hGap : ArrayHasUnitGapForBasis b hb.1 a)
    (hbH : EvenIntegralBasis (scaledDualBasis b hb.1 5))
    (hb2_li : LinearIndependent ℝ b2)
    (hb2_span : latticeSpan b2 = latticeSpan (scaledDualBasis b hb.1 5))
    (hb2_det : (gramMatrix b2).det = 25)
    (u : Fin 2 → E4) (hu_li : LinearIndependent ℝ u)
    (hu_norm : ∀ j : Fin 2, ‖u j‖ ^ 2 = 2)
    (hu_mem : ∀ j : Fin 2, u j ∈ latticeSpan (scaledDualBasis b hb.1 5))
    (hu_gen : ∀ n : Fin 4 → ℤ, ‖latticeShift (scaledDualBasis b hb.1 5) n‖ ^ 2 = 2 →
      ∃ c : Fin 2 → ℤ, latticeShift (scaledDualBasis b hb.1 5) n = ∑ j : Fin 2, (c j : ℝ) • u j)
    (hb2_0 : b2 0 = u 0) (hb2_1 : b2 1 = u 1) (hu01_neg1 : ⟪u 0, u 1⟫_ℝ = -1) : False := by
  let bH : Fin 4 → E4 := scaledDualBasis b hb.1 5
  let pA2 : E4 → E4 := fun x =>
    ((2 * ⟪x, u 0⟫_ℝ + ⟪x, u 1⟫_ℝ) / 3) • u 0 + ((⟪x, u 0⟫_ℝ + 2 * ⟪x, u 1⟫_ℝ) / 3) • u 1
  let qA2 : E4 → E4 := fun x => x - pA2 x
  have hqA2_orth0 : ∀ x : E4, ⟪qA2 x, u 0⟫_ℝ = 0 := fun x => by
    dsimp only [qA2, pA2]
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu_norm 0, real_inner_comm (u 0) (u 1), hu01_neg1]
    ring
  have hqA2_orth1 : ∀ x : E4, ⟪qA2 x, u 1⟫_ℝ = 0 := fun x => by
    dsimp only [qA2, pA2]
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu_norm 1, hu01_neg1]
    ring
  have hqA2_add : ∀ x y : E4, qA2 (x + y) = qA2 x + qA2 y := fun x y => by
    dsimp only [qA2, pA2]; simp only [inner_add_left]; module
  have hqA2_smul : ∀ (r : ℝ) (x : E4), qA2 (r • x) = r • qA2 x := fun r x => by
    dsimp only [qA2, pA2]; simp only [real_inner_smul_left]; module
  have hA2_cover : ∀ α β : ℝ, ∃ m₀ m₁ : ℤ,
      ‖(α - (m₀ : ℝ)) • u 0 + (β - (m₁ : ℝ)) • u 1‖ ^ 2 ≤ 2 / 3 := by
    intro α β
    obtain ⟨m₀, m₁, hm⟩ := qTri_covering_radius α β
    refine ⟨m₀, m₁, ?_⟩
    have hnorm : ‖(α - (m₀ : ℝ)) • u 0 + (β - (m₁ : ℝ)) • u 1‖ ^ 2 =
        2 * qTri (α - (m₀ : ℝ)) (β - (m₁ : ℝ)) := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (u 0) (u 1),
        hu_norm 0, hu_norm 1, hu01_neg1]
      unfold qTri; ring
    rw [hnorm]; linarith
  have hproj_ge : ∀ v ∈ latticeSpan bH, qA2 v ≠ 0 → (10 / 3 : ℝ) ≤ ‖qA2 v‖ ^ 2 := by
    intro v hv hq_ne
    let α : ℝ := (2 * ⟪v, u 0⟫_ℝ + ⟪v, u 1⟫_ℝ) / 3
    let β : ℝ := (⟪v, u 0⟫_ℝ + 2 * ⟪v, u 1⟫_ℝ) / 3
    obtain ⟨m₀, m₁, hm⟩ := hA2_cover α β
    let v' : E4 := v - (m₀ : ℝ) • u 0 - (m₁ : ℝ) • u 1
    have hv'_mem : v' ∈ latticeSpan bH :=
      latticeSpan_sub (latticeSpan_sub hv (latticeSpan_smul_int m₀ (hu_mem 0)))
        (latticeSpan_smul_int m₁ (hu_mem 1))
    let d_par : E4 := (α - (m₀ : ℝ)) • u 0 + (β - (m₁ : ℝ)) • u 1
    have hv'_eq : v' = d_par + qA2 v := by
      dsimp only [v', d_par, qA2, pA2, α, β]; module
    have hd_orth : ⟪d_par, qA2 v⟫_ℝ = 0 := by
      dsimp only [d_par]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm (qA2 v) (u 0), real_inner_comm (qA2 v) (u 1),
        hqA2_orth0 v, hqA2_orth1 v]
      ring
    have hv'_norm : ‖v'‖ ^ 2 = ‖d_par‖ ^ 2 + ‖qA2 v‖ ^ 2 :=
      hv'_eq ▸ norm_add_sq_of_inner_zero hd_orth
    have hv'_ge4 : 4 ≤ ‖v'‖ ^ 2 := by
      obtain ⟨k, hk⟩ := even_norm_sq_of_mem hbH hv'_mem
      have hv'_pos : 0 < ‖v'‖ ^ 2 := by
        have : 0 < ‖qA2 v‖ ^ 2 := by positivity
        linarith [sq_nonneg ‖d_par‖]
      have hk_ge1 : 1 ≤ k := by
        by_contra hle; push Not at hle
        have : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
        linarith
      have hk_ne1 : k ≠ 1 := by
        intro hk1; subst hk1
        obtain ⟨nw, hnw⟩ := hv'_mem
        have hnw2 : ‖latticeShift bH nw‖ ^ 2 = 2 := by rw [← hnw, hk]; norm_num
        obtain ⟨c', hc'⟩ := hu_gen nw hnw2
        have hq_eq : qA2 v = (∑ j : Fin 2, (c' j : ℝ) • u j) - d_par := by
          rw [← hc', ← hnw, hv'_eq]; abel
        have h0 : ⟪qA2 v, qA2 v⟫_ℝ = 0 := by
          nth_rw 2 [hq_eq]
          rw [inner_sub_right, inner_sum, Fin.sum_univ_two, real_inner_smul_right,
            real_inner_smul_right, hqA2_orth0 v, hqA2_orth1 v, real_inner_comm d_par (qA2 v),
            hd_orth]
          ring
        exact hq_ne (inner_self_eq_zero.mp h0)
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
      linarith
    linarith
  let w : Fin 2 → E4 := ![qA2 (b2 2), qA2 (b2 3)]
  have hw_li : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let x : E4 := c 0 • b2 2 + c 1 • b2 3
    have hqx : qA2 x = 0 := by
      dsimp only [x]; rw [hqA2_add, hqA2_smul, hqA2_smul]
      simpa [Fin.sum_univ_two, w] using hc
    let α0 : ℝ := (2 * ⟪x, u 0⟫_ℝ + ⟪x, u 1⟫_ℝ) / 3
    let α1 : ℝ := (⟪x, u 0⟫_ℝ + 2 * ⟪x, u 1⟫_ℝ) / 3
    have hlin : (-α0) • b2 0 + (-α1) • b2 1 + c 0 • b2 2 + c 1 • b2 3 = 0 := by
      rw [hb2_0, hb2_1]
      have : x - pA2 x = 0 := hqx
      dsimp only [x, pA2, α0, α1] at this ⊢
      rw [← this]; module
    have h0 := Fintype.linearIndependent_iff.mp hb2_li ![-α0, -α1, c 0, c 1]
      (by rw [Fin.sum_univ_four]; simpa only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] using hlin)
    intro j; fin_cases j
    · exact h0 2
    · exact h0 3
  have hw_det : (gramMatrix w).det = 25 / 3 := by
    have heq : b2 = ![u 0, u 1, b2 2, b2 3] := funext fun i => by
      fin_cases i; exact hb2_0; exact hb2_1; rfl; rfl
    have h4 := det_proj_4 (u 0) (u 1) (b2 2) (b2 3) (hu_li.ne_zero 0)
    rw [hu_norm 0, ← heq, hb2_det] at h4
    let y1 : E4 := orthProj (u 1) (u 0)
    have hy1_eq : y1 = u 1 + (1 / 2 : ℝ) • u 0 := by
      dsimp only [y1, orthProj]; rw [hu_norm 0, real_inner_comm (u 0) (u 1), hu01_neg1]; module
    have hy1_norm : ‖y1‖ ^ 2 = 3 / 2 := by
      rw [hy1_eq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (u 0) (u 1),
        hu_norm 0, hu_norm 1, hu01_neg1]
      ring
    have hy1_ne : y1 ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hy1_norm; norm_num at hy1_norm
    have h3 := det_proj_3 y1 (orthProj (b2 2) (u 0)) (orthProj (b2 3) (u 0)) hy1_ne
    rw [hy1_norm] at h3
    have hz_eq : ∀ x : E4, orthProj (orthProj x (u 0)) y1 = qA2 x := fun x => by
      unfold orthProj
      rw [hu_norm 0, hy1_norm]
      have hxy : ⟪x - (⟪x, u 0⟫_ℝ / 2) • u 0, y1⟫_ℝ = ⟪x, u 1⟫_ℝ + ⟪x, u 0⟫_ℝ / 2 := by
        rw [hy1_eq, inner_sub_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu_norm 0, hu01_neg1]
        ring
      rw [hxy, hy1_eq]; dsimp only [qA2, pA2]; module
    have hz_arr : ![orthProj (orthProj (b2 2) (u 0)) y1,
                    orthProj (orthProj (b2 3) (u 0)) y1] = w :=
      funext fun j => by fin_cases j; exact hz_eq (b2 2); exact hz_eq (b2 3)
    rw [h3, hz_arr] at h4
    linarith
  obtain ⟨cmin, hcmin_ne, hcmin_prim, hcmin_min⟩ := exists_shortest_nonzero_2 w hw_li
  obtain ⟨cH, hcH_ne, hcH_bd⟩ := hG.1 w hw_li
  have hmin_le : ‖∑ i : Fin 2, (cmin i : ℝ) • w i‖ ^ 2 ≤ 10 / 3 := by
    have h1 := hcmin_min cH hcH_ne
    rw [hw_det] at hcH_bd
    have h2 : 3 * (‖∑ i : Fin 2, (cmin i : ℝ) • w i‖ ^ 2) ^ 2 ≤ 4 * (25 / 3) := by
      nlinarith [sq_nonneg ‖∑ i : Fin 2, (cmin i : ℝ) • w i‖]
    nlinarith [sq_nonneg ‖∑ i : Fin 2, (cmin i : ℝ) • w i‖]
  obtain ⟨U2', hU2'_det, hU2'_col⟩ := extend_sl2 cmin hcmin_prim
  let U4 : Matrix (Fin 4) (Fin 4) ℤ :=
    !![1, 0, 0,       0;
       0, 1, 0,       0;
       0, 0, U2' 0 0, U2' 0 1;
       0, 0, U2' 1 0, U2' 1 1]
  have hU4_det : U4.det = 1 := (det4_block22 U2').trans hU2'_det
  obtain ⟨b3_li, b3_span_2, _⟩ := change_basis_unimodular b2 hb2_li U4 (Or.inl hU4_det)
  let b3 : Fin 4 → E4 := basisChange b2 U4
  have hb3_span : latticeSpan b3 = latticeSpan bH := b3_span_2.trans hb2_span
  have hb3_0 : b3 0 = u 0 := by dsimp only [b3, basisChange, U4]; simp [Fin.sum_univ_four, hb2_0]
  have hb3_1 : b3 1 = u 1 := by dsimp only [b3, basisChange, U4]; simp [Fin.sum_univ_four, hb2_1]
  let e₁ : E4 := qA2 (b3 2)
  let e₂_raw : E4 := qA2 (b3 3)
  have he1_eq : e₁ = ∑ i : Fin 2, (cmin i : ℝ) • w i := by
    have hb3_2 : b3 2 = (cmin 0 : ℝ) • b2 2 + (cmin 1 : ℝ) • b2 3 := by
      dsimp only [b3, basisChange, U4]; simp [Fin.sum_univ_four, hU2'_col 0, hU2'_col 1]
    dsimp only [e₁]; rw [hb3_2, hqA2_add, hqA2_smul, hqA2_smul]
    simp [Fin.sum_univ_two, w]
  have he1_ne : e₁ ≠ 0 := by
    rw [he1_eq]; intro h0; apply hcmin_ne; ext j
    have := Fintype.linearIndependent_iff.mp hw_li (fun k => (cmin k : ℝ)) h0 j
    exact_mod_cast this
  have he1_norm : ‖e₁‖ ^ 2 = 10 / 3 := by
    have hge : 10 / 3 ≤ ‖e₁‖ ^ 2 :=
      hproj_ge (b3 2) (hb3_span ▸ mem_latticeSpan_basis b3 2) he1_ne
    rw [he1_eq] at hge ⊢; linarith
  let m_red : ℤ := round (⟪e₁, e₂_raw⟫_ℝ / (10 / 3))
  let v₃_red : E4 := b3 3 - (m_red : ℝ) • b3 2
  let e₂_red : E4 := qA2 v₃_red
  have he2_red_eq : e₂_red = e₂_raw - (m_red : ℝ) • e₁ := by
    dsimp only [e₂_red, v₃_red, e₂_raw, e₁]
    rw [sub_eq_add_neg, hqA2_add, ← neg_smul, hqA2_smul, neg_smul, ← sub_eq_add_neg]
  have hdet_e12 : ‖e₁‖ ^ 2 * ‖e₂_red‖ ^ 2 - ⟪e₁, e₂_red⟫_ℝ ^ 2 = 25 / 3 := by
    have htrans : (gramMatrix ![e₁, e₂_red]).det = (gramMatrix w).det := by
      let M : Matrix (Fin 2) (Fin 2) ℝ :=
        ((Int.castRingHom ℝ).mapMatrix U2') * !![1, -(m_red : ℝ); 0, 1]
      have hM_det : M.det = 1 := by
        rw [Matrix.det_mul, ← RingHom.map_det (Int.castRingHom ℝ) U2', hU2'_det,
          Matrix.det_fin_two]; norm_num
      have he12_eq : ∀ j : Fin 2, ![e₁, e₂_red] j = ∑ i : Fin 2, M i j • w i := by
        have hb3_2 : b3 2 = (U2' 0 0 : ℝ) • b2 2 + (U2' 1 0 : ℝ) • b2 3 := by
          dsimp only [b3, basisChange, U4]; simp [Fin.sum_univ_four]
        have hb3_3 : b3 3 = (U2' 0 1 : ℝ) • b2 2 + (U2' 1 1 : ℝ) • b2 3 := by
          dsimp only [b3, basisChange, U4]; simp [Fin.sum_univ_four]
        have he1' : e₁ = (U2' 0 0 : ℝ) • w 0 + (U2' 1 0 : ℝ) • w 1 := by
          dsimp only [e₁]; rw [hb3_2, hqA2_add, hqA2_smul, hqA2_smul]; rfl
        have he2' : e₂_raw = (U2' 0 1 : ℝ) • w 0 + (U2' 1 1 : ℝ) • w 1 := by
          dsimp only [e₂_raw]; rw [hb3_3, hqA2_add, hqA2_smul, hqA2_smul]; rfl
        have hM00 : M 0 0 = (U2' 0 0 : ℝ) := by simp [M, Matrix.mul_apply]
        have hM10 : M 1 0 = (U2' 1 0 : ℝ) := by simp [M, Matrix.mul_apply]
        have hM01 : M 0 1 = -(m_red : ℝ) * (U2' 0 0 : ℝ) + (U2' 0 1 : ℝ) := by
          simp [M, Matrix.mul_apply]; ring
        have hM11 : M 1 1 = -(m_red : ℝ) * (U2' 1 0 : ℝ) + (U2' 1 1 : ℝ) := by
          simp [M, Matrix.mul_apply]; ring
        intro j; fin_cases j
        · change e₁ = ∑ i : Fin 2, M i 0 • w i
          rw [Fin.sum_univ_two, hM00, hM10, he1']
        · change e₂_red = ∑ i : Fin 2, M i 1 • w i
          rw [Fin.sum_univ_two, hM01, hM11, he2_red_eq, he2', he1']; module
      have hG : gramMatrix ![e₁, e₂_red] = Mᵀ * gramMatrix w * M := by
        ext i j; change ⟪![e₁, e₂_red] i, ![e₁, e₂_red] j⟫_ℝ = _
        rw [he12_eq i, he12_eq j, sum_inner]
        simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, Matrix.mul_apply,
          Matrix.transpose_apply, gramMatrix, Matrix.of_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hM_det]; ring
    rw [Matrix.det_fin_two] at htrans
    simp only [gramMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      real_inner_self_eq_norm_sq, real_inner_comm e₁ e₂_red] at htrans
    change _ = (gramMatrix w).det at htrans
    rw [hw_det] at htrans; linarith
  have he2_red_ne : e₂_red ≠ 0 := by
    intro h0; rw [h0, norm_zero, inner_zero_right] at hdet_e12; norm_num at hdet_e12
  have he2_red_ge : 10 / 3 ≤ ‖e₂_red‖ ^ 2 :=
    hproj_ge v₃_red (hb3_span ▸ latticeSpan_sub (mem_latticeSpan_basis b3 3)
      (latticeSpan_smul_int m_red (mem_latticeSpan_basis b3 2))) he2_red_ne
  have hin_le : |⟪e₁, e₂_red⟫_ℝ| ≤ 5 / 3 := by
    have h1 : ⟪e₁, e₂_red⟫_ℝ = (10 / 3) * (⟪e₁, e₂_raw⟫_ℝ / (10 / 3) - (m_red : ℝ)) := by
      rw [he2_red_eq, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        he1_norm]; ring
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10 / 3)]
    have hfrac : |⟪e₁, e₂_raw⟫_ℝ / (10 / 3) - (m_red : ℝ)| ≤ 1 / 2 :=
      abs_sub_round (⟪e₁, e₂_raw⟫_ℝ / (10 / 3))
    linarith
  have hin_sq : ⟪e₁, e₂_red⟫_ℝ ^ 2 ≤ 25 / 9 := by
    nlinarith [sq_abs ⟪e₁, e₂_red⟫_ℝ, abs_nonneg ⟪e₁, e₂_red⟫_ℝ]
  have he2_norm : ‖e₂_red‖ ^ 2 = 10 / 3 := by rw [he1_norm] at hdet_e12; linarith
  have hin_eq : ⟪e₁, e₂_red⟫_ℝ = 5 / 3 ∨ ⟪e₁, e₂_red⟫_ℝ = -(5 / 3) := by
    rw [he1_norm, he2_norm] at hdet_e12
    have : (⟪e₁, e₂_red⟫_ℝ - 5 / 3) * (⟪e₁, e₂_red⟫_ℝ + 5 / 3) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  let sgn : ℤ := if ⟪e₁, e₂_red⟫_ℝ = -(5 / 3) then 1 else -1
  let U5 : Matrix (Fin 4) (Fin 4) ℤ :=
    !![1, 0, 0,        0;
       0, 1, 0,        0;
       0, 0, 1, -(sgn * m_red);
       0, 0, 0,       sgn]
  have hU5_det : U5.det = 1 ∨ U5.det = -1 := by
    rw [det4_upper_sgn sgn (-(sgn * m_red))]
    dsimp only [sgn]; split_ifs <;> simp
  obtain ⟨_, b4_span_3, _⟩ := change_basis_unimodular b3 b3_li U5 hU5_det
  let b4 : Fin 4 → E4 := basisChange b3 U5
  have hb4_span : latticeSpan b4 = latticeSpan bH := b4_span_3.trans hb3_span
  have hb4_0 : b4 0 = u 0 := by dsimp only [b4, basisChange, U5]; simp [Fin.sum_univ_four, hb3_0]
  have hb4_1 : b4 1 = u 1 := by dsimp only [b4, basisChange, U5]; simp [Fin.sum_univ_four, hb3_1]
  have hb4_2 : b4 2 = b3 2 := by dsimp only [b4, basisChange, U5]; simp [Fin.sum_univ_four]
  have hb4_3 : b4 3 = (sgn : ℝ) • v₃_red := by
    dsimp only [b4, basisChange, U5, v₃_red]
    simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Int.cast_zero, zero_smul, zero_add, Int.cast_neg, Int.cast_mul,
      smul_sub, smul_smul]
    module
  let e₂ : E4 := qA2 (b4 3)
  have he2_eq : e₂ = (sgn : ℝ) • e₂_red := by dsimp only [e₂, e₂_red]; rw [hb4_3, hqA2_smul]
  have he2_norm' : ‖e₂‖ ^ 2 = 10 / 3 := by
    rw [he2_eq, norm_smul, mul_pow, he2_norm]
    dsimp only [sgn]; split_ifs <;> simp
  have he12_in : ⟪e₁, e₂⟫_ℝ = -(5 / 3) := by
    rw [he2_eq, real_inner_smul_right]
    dsimp only [sgn]; split_ifs with h
    · rw [h]; norm_num
    · have hpos := hin_eq.resolve_right h
      rw [hpos]; norm_num
  have hC_ex : ∀ r : Fin 4, ∃ c : Fin 4 → ℤ, bH r = latticeShift b4 c := fun r => by
    have hmem : bH r ∈ latticeSpan b4 := hb4_span ▸ mem_latticeSpan_basis bH r
    exact hmem
  choose C hC using hC_ex
  have hq_lb : ∀ x : Fin 4 → ℝ, x ∈ ArraySupp a → NotIntVec x →
      ∀ n2 n3 : ℤ,
        (7 / 40 : ℝ) ≤ qTri ((∑ r : Fin 4, (C r 2 : ℝ) * x r) - (n2 : ℝ))
                            ((∑ r : Fin 4, (C r 3 : ℝ) * x r) - (n3 : ℝ)) := by
    intro x hx hnot n2 n3
    let y : Fin 4 → ℝ := fun l => ∑ r : Fin 4, (C r l : ℝ) * x r
    let d2 : ℝ := y 2 - (n2 : ℝ)
    let d3 : ℝ := y 3 - (n3 : ℝ)
    let z23 : E4 := d2 • b4 2 + d3 • b4 3
    let α0 : ℝ := y 0 + (2 * ⟪z23, u 0⟫_ℝ + ⟪z23, u 1⟫_ℝ) / 3
    let α1 : ℝ := y 1 + (⟪z23, u 0⟫_ℝ + 2 * ⟪z23, u 1⟫_ℝ) / 3
    obtain ⟨n0, n1, hn01⟩ := hA2_cover α0 α1
    let n : Fin 4 → ℤ := ![n0, n1, n2, n3]
    have hn_mem : latticeShift b4 n ∈ latticeSpan bH := hb4_span ▸ ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := hn_mem
    have hvec_eq : ∑ l : Fin 4, (y l - (n l : ℝ)) • b4 l =
        Real.sqrt 5 • ∑ r : Fin 4, (x r - (m r : ℝ)) • dualBasis b hb.1 r := by
      have h1 : ∑ r : Fin 4, x r • bH r = ∑ l : Fin 4, y l • b4 l := by
        dsimp only [y]
        simp_rw [hC, latticeShift, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun r _ => by rw [mul_comm]
      have h2 : ∑ r : Fin 4, (x r - (m r : ℝ)) • bH r =
          Real.sqrt 5 • ∑ r : Fin 4, (x r - (m r : ℝ)) • dualBasis b hb.1 r := by
        dsimp only [bH, scaledDualBasis]; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => by norm_num; rw [smul_comm]
      rw [← h2]
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      rw [h1]
      have hm' : ∑ l : Fin 4, (n l : ℝ) • b4 l = ∑ r : Fin 4, (m r : ℝ) • bH r := hm
      rw [hm']
    have hgap_bd : (5 / 4 : ℝ) ≤ ‖∑ l : Fin 4, (y l - (n l : ℝ)) • b4 l‖ ^ 2 := by
      rw [hvec_eq]
      have h1 := hGap x hx hnot m
      have hscale : ∑ r : Fin 4, (2 * (x r - (m r : ℝ))) • dualBasis b hb.1 r =
          (2 : ℝ) • ∑ r : Fin 4, (x r - (m r : ℝ)) • dualBasis b hb.1 r := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ => by rw [mul_smul]
      rw [hscale, norm_smul, mul_pow, Real.norm_of_nonneg (by norm_num)] at h1
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg 5),
        Real.sq_sqrt (by norm_num)]
      linarith
    let d_par : E4 := (α0 - (n0 : ℝ)) • u 0 + (α1 - (n1 : ℝ)) • u 1
    let d_perp : E4 := d2 • e₁ + d3 • e₂
    have hdecomp : ∑ l : Fin 4, (y l - (n l : ℝ)) • b4 l = d_par + d_perp := by
      have hz_eq : z23 = pA2 z23 + d_perp := by
        have hq : qA2 z23 = d_perp := by
          dsimp only [z23, d_perp, e₁, e₂]
          rw [hqA2_add, hqA2_smul, hqA2_smul, hb4_2]
        rw [← hq]; dsimp only [qA2]; abel
      simp only [Fin.sum_univ_four, n, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hb4_0, hb4_1]
      have : (y 0 - (n0 : ℝ)) • u 0 + (y 1 - (n1 : ℝ)) • u 1 +
          (y 2 - (n2 : ℝ)) • b4 2 + (y 3 - (n3 : ℝ)) • b4 3 =
          (y 0 - (n0 : ℝ)) • u 0 + (y 1 - (n1 : ℝ)) • u 1 + z23 := by
        dsimp only [z23, d2, d3]; abel
      rw [this, hz_eq]
      dsimp only [d_par, α0, α1, pA2]; module
    have horth : ⟪d_par, d_perp⟫_ℝ = 0 := by
      dsimp only [d_par, d_perp, e₁, e₂]
      rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (qA2 (b3 2)) (u 0), real_inner_comm (qA2 (b4 3)) (u 0),
        real_inner_comm (qA2 (b3 2)) (u 1), real_inner_comm (qA2 (b4 3)) (u 1),
        hqA2_orth0, hqA2_orth0, hqA2_orth1, hqA2_orth1]
      ring
    have hd_perp_norm : ‖d_perp‖ ^ 2 = (10 / 3) * qTri d2 d3 := by
      dsimp only [d_perp]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm e₁ e₂,
        he1_norm, he2_norm', he12_in]
      unfold qTri; ring
    have htot : ‖∑ l : Fin 4, (y l - (n l : ℝ)) • b4 l‖ ^ 2 = ‖d_par‖ ^ 2 + ‖d_perp‖ ^ 2 :=
      hdecomp ▸ norm_add_sq_of_inner_zero horth
    rw [htot, hd_perp_norm] at hgap_bd
    linarith
  let χ : Fin 3 → Fin 4 → ℤ :=
    ![fun r => C r 2, fun r => C r 3, fun r => C r 2 - C r 3]
  obtain ⟨hcosets, hconj⟩ := hAQ 4 a hB
  have h0_mem : (0 : Fin 4 → ℝ) ∈ ArraySupp a :=
    zero_mem_arraySupp_of_isolated a (5 / 32) (by norm_num) hIso
  have hcover : ∀ (x : Fin 4 → ℝ) (m : ℕ), 1 ≤ m → x ∈ ArraySupp a →
      HasTorusOrder x (2 ^ m) → ∃ r : Fin 3, PrimeTestCovers 2 (χ r) 1 x := by
    intro x m hm hx hord
    let t : ℝ := ∑ r : Fin 4, (C r 2 : ℝ) * x r
    let s : ℝ := ∑ r : Fin 4, (C r 3 : ℝ) * x r
    have hdyad : TriDyadic t s := by
      obtain ⟨_, h2m, _⟩ := hord
      choose px hpx using h2m
      refine ⟨m, ⟨∑ r : Fin 4, C r 2 * px r, ?_⟩, ⟨∑ r : Fin 4, C r 3 * px r, ?_⟩⟩
      · dsimp only [t]; rw [Finset.mul_sum]; push_cast
        refine Finset.sum_congr rfl fun r _ => by
          have hpr : (2 : ℝ) ^ m * x r = (px r : ℝ) := by simpa using hpx r
          rw [← hpr]; ring
      · dsimp only [s]; rw [Finset.mul_sum]; push_cast
        refine Finset.sum_congr rfl fun r _ => by
          have hpr : (2 : ℝ) ^ m * x r = (px r : ℝ) := by simpa using hpx r
          rw [← hpr]; ring
    have hhalf : TriHasHalf t s := by
      by_contra hno
      obtain ⟨k, hk_odd, n2, n3, hlt⟩ := tri_torus_no_half_min t s hdyad hno
      obtain ⟨hcop, hnot⟩ := notIntVec_odd_mul_of_hasTorusOrder hm hord hk_odd
      have hkx_mem : (fun r : Fin 4 => (k : ℝ) * x r) ∈ ArraySupp a :=
        hconj x (2 ^ m) k hx hord hcop
      have hge := hq_lb (fun r => (k : ℝ) * x r) hkx_mem hnot n2 n3
      have hkt : ∑ r : Fin 4, (C r 2 : ℝ) * ((k : ℝ) * x r) = (k : ℝ) * t := by
        dsimp only [t]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      have hks : ∑ r : Fin 4, (C r 3 : ℝ) * ((k : ℝ) * x r) = (k : ℝ) * s := by
        dsimp only [s]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hkt, hks] at hge
      linarith
    rcases hhalf with ht | hs | hts
    · exact ⟨0, le_rfl, by simpa [χ, t] using ht⟩
    · exact ⟨1, le_rfl, by simpa [χ, s] using hs⟩
    · refine ⟨2, le_rfl, ?_⟩
      have hsub : ∑ r : Fin 4, ((χ 2 r : ℤ) : ℝ) * x r = t - s := by
        dsimp only [χ, t, s]; simp only [Matrix.cons_val, Int.cast_sub, sub_mul,
          Finset.sum_sub_distrib]
      rw [hsub]; simpa using hts
  obtain ⟨q, hq_eq, hq_val⟩ :=
    hPD 4 a (5 / 32) 2 3 χ (fun _ => 1) Nat.prime_two (fun _ => le_rfl) hB hcosets h0_mem
      hIso hcover
  have hq5 : q = 5 / 32 := by
    apply Rat.cast_injective (α := ℝ); push_cast; exact hq_eq
  rw [hq5] at hq_val
  have hden : (5 / 32 : ℚ).den = 32 := by norm_num
  rw [hden, padicValNat_two_32] at hq_val
  omega

/-- **§5 Exclusion of covolume 5 at the unit gap.** -/
theorem sec5_covol5_excluded
    (hG : G_LatticeMinBounds) (hAK : AK_RootLatticeStructure)
    (hAQ : AQ_FiniteAlphabetSpectrum) (hPD : PrimeDenomLemmaStmt)
    (b : Fin 4 → E4) (hb : EvenIntegralBasis b) (hdet : (gramMatrix b).det = 25)
    (helem : ∀ w ∈ dualLattice b, (5 : ℝ) • w ∈ latticeSpan b)
    (a : (Fin 4 → ℤ) → ℤ) (hB : ∃ B : ℕ, ∀ v, |a v| ≤ (B : ℤ))
    (hIso : HasIsolatedOriginMass a (5 / 32))
    (hGap : ArrayHasUnitGapForBasis b hb.1 a) : False := by
  -- Step 1: Pass to H = √5 M*
  let bH : Fin 4 → E4 := scaledDualBasis b hb.1 5
  obtain ⟨hbH, hdetH, helemH, hspanH⟩ :=
    rescaled_dual_basis b hb 5 (by norm_num) (by exact ⟨2, by norm_num⟩)
      (by norm_num [hdet]) (by simpa using helem)
  have hdetH25 : (gramMatrix bH).det = 25 := by rw [hdetH]; norm_num
  -- Step 2: Find a root of H via 4D Hermite bound and apply hAK
  obtain ⟨n0, hn0_ne, hn0_bd⟩ := hG.2.2.1 bH hbH.1
  have hroot_ex : ∃ n : Fin 4 → ℤ, ‖latticeShift bH n‖ ^ 2 = 2 := by
    refine ⟨n0, ?_⟩
    have hv_ne : latticeShift bH n0 ≠ 0 := by
      intro h0
      apply hn0_ne; ext i
      have := Fintype.linearIndependent_iff.mp hbH.1 (fun j => (n0 j : ℝ)) h0 i
      exact_mod_cast this
    have hv_pos : 0 < ‖latticeShift bH n0‖ ^ 2 := by positivity
    obtain ⟨k, hk⟩ := even_norm_sq_of_mem hbH ⟨n0, rfl⟩
    have hk_pos : 1 ≤ k := by
      by_contra hle; push Not at hle
      have : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
      linarith
    have hk_lt2 : k < 2 := by
      by_contra hge; push Not at hge
      have h4 : (4 : ℝ) ≤ ‖latticeShift bH n0‖ ^ 2 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
        linarith
      rw [hdetH25] at hn0_bd
      change (‖latticeShift bH n0‖ ^ 2) ^ 4 ≤ 4 * 25 at hn0_bd
      have h16 : (16 : ℝ) ≤ (‖latticeShift bH n0‖ ^ 2) ^ 2 := by nlinarith
      have h256 : (256 : ℝ) ≤ ((‖latticeShift bH n0‖ ^ 2) ^ 2) ^ 2 := by nlinarith
      have hpow : ((‖latticeShift bH n0‖ ^ 2) ^ 2) ^ 2 = (‖latticeShift bH n0‖ ^ 2) ^ 4 := by ring
      linarith
    have hk1 : k = 1 := by omega
    rw [hk, hk1]; norm_num
  obtain ⟨r, hr1, hr4, u, hu_li, hu_root, hu_gen, hu_in⟩ := hAK bH hbH hroot_ex
  have hu_norm : ∀ j : Fin r, ‖u j‖ ^ 2 = 2 := fun j => (hu_root j).2
  have hu_mem : ∀ j : Fin r, u j ∈ latticeSpan bH := fun j => (hu_root j).1
  -- Step 3: Primitivity of u in H
  have hu_prim : ∀ v ∈ latticeSpan bH, (∃ α : Fin r → ℝ, v = ∑ j : Fin r, α j • u j) →
      ∃ c : Fin r → ℤ, v = ∑ j : Fin r, (c j : ℝ) • u j := by
    intro v hv ⟨α, hα⟩
    obtain ⟨c, hc⟩ := root_unbiased_round r u hu_norm α
    let v' : E4 := v - ∑ j : Fin r, (c j : ℝ) • u j
    have hv'_mem : v' ∈ latticeSpan bH :=
      latticeSpan_sub hv (latticeSpan_sum Finset.univ _ fun j _ => latticeSpan_smul_int (c j) (hu_mem j))
    have hv'_bd : ‖v'‖ ^ 2 ≤ 2 := by
      have h1 : ‖v'‖ ^ 2 ≤ (r : ℝ) / 2 := by rw [← hα] at hc; exact hc
      have h2 : (r : ℝ) ≤ 4 := by exact_mod_cast hr4
      linarith
    obtain ⟨k, hk⟩ := even_norm_sq_of_mem hbH hv'_mem
    have hk_nn : 0 ≤ k := by
      have : (0 : ℝ) ≤ (k : ℝ) := by linarith [sq_nonneg ‖v'‖]
      exact_mod_cast this
    have hk_le1 : k ≤ 1 := by
      have : (k : ℝ) ≤ 1 := by linarith
      exact_mod_cast this
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl
    · have hv'0 : v' = 0 := by
        rw [Int.cast_zero, mul_zero] at hk
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)
      exact ⟨c, sub_eq_zero.mp hv'0⟩
    · obtain ⟨nv, hnv⟩ := hv'_mem
      have hnv2 : ‖latticeShift bH nv‖ ^ 2 = 2 := by rw [← hnv, hk]; norm_num
      obtain ⟨c', hc'⟩ := hu_gen nv hnv2
      refine ⟨fun j => c j + c' j, ?_⟩
      have hv_eq : v = ∑ j : Fin r, (c j : ℝ) • u j + v' := by dsimp only [v']; abel
      rw [hv_eq, hnv, hc', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by push_cast; rw [add_smul]
  -- Projection lower bound off span(u)
  have hproj_lb : ∀ (v v_par v_perp : E4), v ∈ latticeSpan bH →
      v = v_par + v_perp → (∃ α : Fin r → ℝ, v_par = ∑ j : Fin r, α j • u j) →
      (∀ j : Fin r, ⟪v_perp, u j⟫_ℝ = 0) → v_perp ≠ 0 →
      4 - (r : ℝ) / 2 ≤ ‖v_perp‖ ^ 2 := by
    intro v v_par v_perp hv hdecomp ⟨α, hα⟩ horth hne
    obtain ⟨c, hc⟩ := root_unbiased_round r u hu_norm α
    let w : E4 := v - ∑ j : Fin r, (c j : ℝ) • u j
    have hw_mem : w ∈ latticeSpan bH :=
      latticeSpan_sub hv (latticeSpan_sum Finset.univ _ fun j _ => latticeSpan_smul_int (c j) (hu_mem j))
    let d_par : E4 := v_par - ∑ j : Fin r, (c j : ℝ) • u j
    have hw_eq : w = d_par + v_perp := by dsimp only [w, d_par]; rw [hdecomp]; abel
    have hd_orth : ⟪d_par, v_perp⟫_ℝ = 0 := by
      dsimp only [d_par]; rw [hα, inner_sub_left, sum_inner, sum_inner]
      simp_rw [real_inner_smul_left, real_inner_comm v_perp (u _)]
      simp [horth]
    have hw_norm : ‖w‖ ^ 2 = ‖d_par‖ ^ 2 + ‖v_perp‖ ^ 2 :=
      hw_eq ▸ norm_add_sq_of_inner_zero hd_orth
    have hw_ge4 : 4 ≤ ‖w‖ ^ 2 := by
      obtain ⟨k, hk⟩ := even_norm_sq_of_mem hbH hw_mem
      have hw_pos : 0 < ‖w‖ ^ 2 := by
        have : 0 < ‖v_perp‖ ^ 2 := by positivity
        linarith [sq_nonneg ‖d_par‖]
      have hk_ge1 : 1 ≤ k := by
        by_contra hle; push Not at hle
        have : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
        linarith
      have hk_ne1 : k ≠ 1 := by
        intro hk1; subst hk1
        obtain ⟨nw, hnw⟩ := hw_mem
        have hnw2 : ‖latticeShift bH nw‖ ^ 2 = 2 := by rw [← hnw, hk]; norm_num
        obtain ⟨c', hc'⟩ := hu_gen nw hnw2
        have hv_par_eq : v_perp = (∑ j : Fin r, (c' j : ℝ) • u j) - d_par := by
          rw [← hc', ← hnw, hw_eq]; abel
        have hv_perp_orth : ⟪v_perp, v_perp⟫_ℝ = 0 := by
          nth_rw 2 [hv_par_eq]
          rw [inner_sub_right, inner_sum]
          simp_rw [real_inner_smul_right, horth]
          rw [real_inner_comm d_par v_perp, hd_orth]
          simp
        exact hne (inner_self_eq_zero.mp hv_perp_orth)
      have hk_ge2 : 2 ≤ k := by omega
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
      linarith
    have hd_bd : ‖d_par‖ ^ 2 ≤ (r : ℝ) / 2 := by dsimp only [d_par]; rw [hα]; exact hc
    linarith
  -- Step 4: Case split on r ∈ {1, 2, 3, 4}
  have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr_cases with rfl | rfl | rfl | rfl
  · -- r = 1: excluded by 3D Hermite bound (7/2)^3 = 343/8 > 25!
    obtain ⟨c0, hc0⟩ := hu_mem 0
    have hprim0 : Nat.gcd (Nat.gcd (Int.gcd (c0 0) (c0 1)) (c0 2).natAbs) (c0 3).natAbs = 1 := by
      let g := Nat.gcd (Nat.gcd (Int.gcd (c0 0) (c0 1)) (c0 2).natAbs) (c0 3).natAbs
      have hg_pos : 0 < g := by
        by_contra h0; push Not at h0
        have hg0 : g = 0 := by omega
        have h012 := (Nat.gcd_eq_zero_iff.mp hg0).1
        have h01 := (Nat.gcd_eq_zero_iff.mp h012).1
        have hc0_0 : c0 = 0 := funext fun i => by
          fin_cases i
          · exact Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h01).1
          · exact Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h01).2
          · exact Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h012).2
          · exact Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg0).2
        have : u 0 = 0 := by rw [hc0, hc0_0]; simp [latticeShift]
        exact hu_li.ne_zero 0 this
      obtain ⟨q, hq⟩ := div_gcd4 c0
      let w : E4 := latticeShift bH q
      have hu0_eq : u 0 = (g : ℝ) • w := by
        rw [hc0]; dsimp only [w]; unfold latticeShift
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [hq i]; push_cast; rw [smul_smul]
      have hw_span : ∃ α : Fin 1 → ℝ, w = ∑ j : Fin 1, α j • u j := by
        refine ⟨![1 / (g : ℝ)], ?_⟩
        simp only [Fin.sum_univ_one, Matrix.cons_val_zero, hu0_eq, smul_smul]
        rw [one_div_mul_cancel (by positivity), one_smul]
      obtain ⟨cu, hcu⟩ := hu_prim w ⟨q, rfl⟩ hw_span
      simp only [Fin.sum_univ_one] at hcu
      have h1 : ((g : ℝ) * (cu 0 : ℝ) - 1) • u 0 = 0 := by
        rw [sub_smul, one_smul, mul_smul, ← hcu, ← hu0_eq, sub_self]
      have hcoeff : (g : ℝ) * (cu 0 : ℝ) = 1 := by
        rcases smul_eq_zero.mp h1 with h | h
        · linarith
        · exact (hu_li.ne_zero 0 h).elim
      have hgZ : (g : ℤ) * cu 0 = 1 := by exact_mod_cast hcoeff
      have := Int.eq_one_of_mul_eq_one_right (by omega) hgZ
      omega
    obtain ⟨U, hU_det, hU_col⟩ := extend_sl4 c0 hprim0
    obtain ⟨bv_li, bv_span, bv_det⟩ := change_basis_unimodular bH hbH.1 U (Or.inl hU_det)
    let bv : Fin 4 → E4 := basisChange bH U
    have hbv0 : bv 0 = u 0 := by
      rw [hc0]; unfold latticeShift; dsimp only [bv, basisChange]
      refine Finset.sum_congr rfl fun i _ => by rw [hU_col i]
    let w : Fin 3 → E4 := fun j => orthProj (bv j.succ) (u 0)
    have hw_orth : ∀ j : Fin 3, ⟪w j, u 0⟫_ℝ = 0 := fun j => by
      dsimp only [w, orthProj]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm 0]
      ring
    have hw_li : LinearIndependent ℝ w := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let α0 : ℝ := -(∑ j : Fin 3, c j * (⟪bv j.succ, u 0⟫_ℝ / 2))
      have hlin : α0 • bv 0 + ∑ j : Fin 3, c j • bv j.succ = 0 := by
        rw [hbv0, ← hc]; dsimp only [w, orthProj, α0]
        simp_rw [hu_norm 0, smul_sub, smul_smul, Finset.sum_sub_distrib, neg_smul, Finset.sum_smul]
        abel
      have hlin' : α0 • bv 0 + c 0 • bv 1 + c 1 • bv 2 + c 2 • bv 3 = 0 := by
        rw [Fin.sum_univ_three] at hlin; rw [← hlin]; abel
      have h0 := Fintype.linearIndependent_iff.mp bv_li ![α0, c 0, c 1, c 2]
        (by rw [Fin.sum_univ_four]; exact hlin')
      intro j; fin_cases j
      · exact h0 1
      · exact h0 2
      · exact h0 3
    have hw_det : (gramMatrix w).det = 25 / 2 := by
      have heq : bv = ![u 0, bv 1, bv 2, bv 3] := funext fun i => by
        fin_cases i; exact hbv0; rfl; rfl; rfl
      have h4 := det_proj_4 (u 0) (bv 1) (bv 2) (bv 3) (hu_li.ne_zero 0)
      rw [hu_norm 0, ← heq, bv_det, hdetH25] at h4
      have hw_eq : ![orthProj (bv 1) (u 0), orthProj (bv 2) (u 0), orthProj (bv 3) (u 0)] = w :=
        funext fun j => by fin_cases j <;> rfl
      rw [hw_eq] at h4; linarith
    obtain ⟨c, hc_ne, hc_bd⟩ := hG.2.1 w hw_li
    let v : E4 := ∑ j : Fin 3, (c j : ℝ) • bv j.succ
    have hv_mem : v ∈ latticeSpan bH := by
      rw [← bv_span]
      exact latticeSpan_sum Finset.univ _ fun j _ =>
        latticeSpan_smul_int (c j) (mem_latticeSpan_basis bv j.succ)
    let v_perp : E4 := ∑ j : Fin 3, (c j : ℝ) • w j
    let α0 : ℝ := ∑ j : Fin 3, (c j : ℝ) * (⟪bv j.succ, u 0⟫_ℝ / 2)
    have hv_decomp : v = (α0 • u 0) + v_perp := by
      dsimp only [v, v_perp, w, orthProj, α0]
      simp_rw [hu_norm 0, smul_sub, smul_smul, Finset.sum_sub_distrib, Finset.sum_smul]
      abel
    have hv_perp_orth : ∀ j : Fin 1, ⟪v_perp, u j⟫_ℝ = 0 := fun j => by
      fin_cases j; change ⟪v_perp, u 0⟫_ℝ = 0; dsimp only [v_perp]; rw [sum_inner]
      simp_rw [real_inner_smul_left, hw_orth]
      simp
    have hv_perp_ne : v_perp ≠ 0 := by
      intro h0; apply hc_ne; ext j
      have := Fintype.linearIndependent_iff.mp hw_li (fun k => (c k : ℝ)) h0 j
      exact_mod_cast this
    have hlb := hproj_lb v (α0 • u 0) v_perp hv_mem hv_decomp ⟨![α0], by simp⟩
      hv_perp_orth hv_perp_ne
    rw [hw_det] at hc_bd
    have hge : (7 / 2 : ℝ) ≤ ‖v_perp‖ ^ 2 := by norm_num at hlb; linarith
    have hpow : (7 / 2 : ℝ) ^ 3 ≤ (‖v_perp‖ ^ 2) ^ 3 := by
      have hsq : (7 / 2 : ℝ) ^ 2 ≤ (‖v_perp‖ ^ 2) ^ 2 := by nlinarith
      nlinarith
    change (‖v_perp‖ ^ 2) ^ 3 ≤ 2 * (25 / 2) at hc_bd
    linarith [show (7 / 2 : ℝ) ^ 3 = 343 / 8 by norm_num]
  · -- r = 2: first extend (u 0, u 1) to a ℤ-basis (u 0, u 1, b2 2, b2 3) of H!
    obtain ⟨c0, hc0⟩ := hu_mem 0
    have hprim0 : Nat.gcd (Nat.gcd (Int.gcd (c0 0) (c0 1)) (c0 2).natAbs) (c0 3).natAbs = 1 := by
      let g := Nat.gcd (Nat.gcd (Int.gcd (c0 0) (c0 1)) (c0 2).natAbs) (c0 3).natAbs
      have hg_pos : 0 < g := by
        by_contra h0; push Not at h0
        have hg0 : g = 0 := by omega
        have h012 := (Nat.gcd_eq_zero_iff.mp hg0).1
        have h01 := (Nat.gcd_eq_zero_iff.mp h012).1
        have hc0_0 : c0 = 0 := funext fun i => by
          fin_cases i
          · exact Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h01).1
          · exact Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h01).2
          · exact Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h012).2
          · exact Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg0).2
        exact hu_li.ne_zero 0 (by rw [hc0, hc0_0]; simp [latticeShift])
      obtain ⟨q, hq⟩ := div_gcd4 c0
      let w : E4 := latticeShift bH q
      have hu0_eq : u 0 = (g : ℝ) • w := by
        rw [hc0]; dsimp only [w]; unfold latticeShift
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [hq i]; push_cast; rw [smul_smul]
      have hw_span : ∃ α : Fin 2 → ℝ, w = ∑ j : Fin 2, α j • u j := by
        refine ⟨![1 / (g : ℝ), 0], ?_⟩
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero,
          hu0_eq, smul_smul]
        rw [one_div_mul_cancel (by positivity), one_smul]
      obtain ⟨cu, hcu⟩ := hu_prim w ⟨q, rfl⟩ hw_span
      have hlin : ((g : ℝ) * (cu 0 : ℝ) - 1) • u 0 + ((g : ℝ) * (cu 1 : ℝ)) • u 1 = 0 := by
        have h1 : (g : ℝ) • (∑ j : Fin 2, (cu j : ℝ) • u j) = u 0 := by rw [← hcu, ← hu0_eq]
        simp only [Fin.sum_univ_two, smul_add, smul_smul] at h1
        calc ((g : ℝ) * (cu 0 : ℝ) - 1) • u 0 + ((g : ℝ) * (cu 1 : ℝ)) • u 1
            = ((g : ℝ) * (cu 0 : ℝ)) • u 0 + ((g : ℝ) * (cu 1 : ℝ)) • u 1 - u 0 := by module
          _ = u 0 - u 0 := by rw [h1]
          _ = 0 := sub_self _
      have h0 := Fintype.linearIndependent_iff.mp hu_li
        ![(g : ℝ) * (cu 0 : ℝ) - 1, (g : ℝ) * (cu 1 : ℝ)] (by simpa [Fin.sum_univ_two] using hlin) 0
      simp only [Matrix.cons_val_zero] at h0
      have hgZ : (g : ℤ) * cu 0 = 1 := by exact_mod_cast (sub_eq_zero.mp h0)
      have := Int.eq_one_of_mul_eq_one_right (by omega) hgZ
      omega
    obtain ⟨U1, hU1_det, hU1_col⟩ := extend_sl4 c0 hprim0
    obtain ⟨b1_li, b1_span, b1_det⟩ := change_basis_unimodular bH hbH.1 U1 (Or.inl hU1_det)
    let b1 : Fin 4 → E4 := basisChange bH U1
    have hb1_0 : b1 0 = u 0 := by
      rw [hc0]; unfold latticeShift; dsimp only [b1, basisChange]
      refine Finset.sum_congr rfl fun i _ => by rw [hU1_col i]
    have hu1_b1 : u 1 ∈ latticeSpan b1 := b1_span.symm ▸ hu_mem 1
    obtain ⟨c1, hc1⟩ := hu1_b1
    let d1 : Fin 3 → ℤ := fun j => c1 j.succ
    have hprim1 : Nat.gcd (Int.gcd (d1 0) (d1 1)) (d1 2).natAbs = 1 := by
      let g := Nat.gcd (Int.gcd (d1 0) (d1 1)) (d1 2).natAbs
      have hg_pos : 0 < g := by
        by_contra h0; push Not at h0
        have hg0 : g = 0 := by omega
        have h01 := (Nat.gcd_eq_zero_iff.mp hg0).1
        have hd0 : c1 1 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h01).1
        have hd1 : c1 2 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h01).2
        have hd2 : c1 3 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg0).2
        have hu1_eq : u 1 = (c1 0 : ℝ) • u 0 := by
          rw [hc1]; unfold latticeShift; simp [Fin.sum_univ_four, hd0, hd1, hd2, hb1_0]
        have h0 := Fintype.linearIndependent_iff.mp hu_li ![-(c1 0 : ℝ), 1] (by
          simp [Fin.sum_univ_two, hu1_eq]) 1
        simp at h0
      have hd01 : g ∣ Int.gcd (d1 0) (d1 1) := Nat.gcd_dvd_left (Int.gcd (d1 0) (d1 1)) (d1 2).natAbs
      obtain ⟨q1, hq1⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr hd01) (Int.gcd_dvd_left (d1 0) (d1 1))
      obtain ⟨q2, hq2⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr hd01) (Int.gcd_dvd_right (d1 0) (d1 1))
      obtain ⟨q3, hq3⟩ := Int.natCast_dvd.mpr (Nat.gcd_dvd_right (Int.gcd (d1 0) (d1 1)) (d1 2).natAbs)
      let w : E4 := latticeShift b1 ![0, q1, q2, q3]
      have hw_mem : w ∈ latticeSpan bH := b1_span ▸ ⟨![0, q1, q2, q3], rfl⟩
      have hu1_sub : u 1 - (c1 0 : ℝ) • u 0 = (g : ℝ) • w := by
        rw [hc1, ← hb1_0]; dsimp only [w]; unfold latticeShift
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Int.cast_zero, zero_smul, zero_add, smul_add, smul_smul]
        have hq1' : (c1 1 : ℝ) = (g : ℝ) * (q1 : ℝ) := by exact_mod_cast hq1
        have hq2' : (c1 2 : ℝ) = (g : ℝ) * (q2 : ℝ) := by exact_mod_cast hq2
        have hq3' : (c1 3 : ℝ) = (g : ℝ) * (q3 : ℝ) := by exact_mod_cast hq3
        rw [hq1', hq2', hq3']; abel
      have hw_span : ∃ α : Fin 2 → ℝ, w = ∑ j : Fin 2, α j • u j := by
        refine ⟨![-(c1 0 : ℝ) / (g : ℝ), 1 / (g : ℝ)], ?_⟩
        have hgR : (g : ℝ) ≠ 0 := by positivity
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 : (1 / (g : ℝ)) • (u 1 - (c1 0 : ℝ) • u 0) = w := by
          rw [hu1_sub, smul_smul, one_div_mul_cancel hgR, one_smul]
        rw [← h1, smul_sub, smul_smul]; module
      obtain ⟨cu, hcu⟩ := hu_prim w hw_mem hw_span
      have hlin : ((c1 0 : ℝ) + (g : ℝ) * (cu 0 : ℝ)) • u 0 + ((g : ℝ) * (cu 1 : ℝ) - 1) • u 1 = 0 := by
        have h1 : (g : ℝ) • (∑ j : Fin 2, (cu j : ℝ) • u j) = u 1 - (c1 0 : ℝ) • u 0 := by
          rw [← hcu, ← hu1_sub]
        simp only [Fin.sum_univ_two, smul_add, smul_smul] at h1
        calc ((c1 0 : ℝ) + (g : ℝ) * (cu 0 : ℝ)) • u 0 + ((g : ℝ) * (cu 1 : ℝ) - 1) • u 1
            = (((g : ℝ) * (cu 0 : ℝ)) • u 0 + ((g : ℝ) * (cu 1 : ℝ)) • u 1) -
                (u 1 - (c1 0 : ℝ) • u 0) := by module
          _ = 0 := by rw [h1, sub_self]
      have h0 := Fintype.linearIndependent_iff.mp hu_li
        ![(c1 0 : ℝ) + (g : ℝ) * (cu 0 : ℝ), (g : ℝ) * (cu 1 : ℝ) - 1]
        (by simpa [Fin.sum_univ_two] using hlin) 1
      simp only [Matrix.cons_val_one] at h0
      have hgZ : (g : ℤ) * cu 1 = 1 := by exact_mod_cast (sub_eq_zero.mp h0)
      have := Int.eq_one_of_mul_eq_one_right (by omega) hgZ
      omega
    obtain ⟨U3, hU3_det, hU3_col⟩ := extend_sl3 d1 hprim1
    let U2 : Matrix (Fin 4) (Fin 4) ℤ :=
      !![1, c1 0,   0,      0;
         0, U3 0 0, U3 0 1, U3 0 2;
         0, U3 1 0, U3 1 1, U3 1 2;
         0, U3 2 0, U3 2 1, U3 2 2]
    have hU2_det : U2.det = 1 := by
      rw [det4_of_col0 U2 rfl rfl rfl]
      have hsub : U2.submatrix Fin.succ Fin.succ = U3 := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [hsub, hU3_det]; rfl
    obtain ⟨b2_li, b2_span_1, b2_det_1⟩ := change_basis_unimodular b1 b1_li U2 (Or.inl hU2_det)
    let b2 : Fin 4 → E4 := basisChange b1 U2
    have hb2_span : latticeSpan b2 = latticeSpan bH := b2_span_1.trans b1_span
    have hb2_det : (gramMatrix b2).det = 25 := b2_det_1.trans (b1_det.trans hdetH25)
    have hb2_0 : b2 0 = u 0 := by
      dsimp only [b2, basisChange, U2]; simp [Fin.sum_univ_four, hb1_0]
    have hb2_1 : b2 1 = u 1 := by
      rw [hc1]; dsimp only [b2, basisChange, U2]; unfold latticeShift
      simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hU3_col 0, hU3_col 1, hU3_col 2, d1]
      rfl
    -- Case split on ⟪u 0, u 1⟫ = 0 vs -1!
    rcases hu_in 0 1 (by decide) with hu01_0 | hu01_neg1
    · -- Case ⟪u 0, u 1⟫ = 0: det(u) = 4, projected 2D lattice has det = 25/4, min ≥ 3, 27 ≤ 25 false!
      let w0 : E4 := b2 2 - (⟪b2 2, u 0⟫_ℝ / 2) • u 0 - (⟪b2 2, u 1⟫_ℝ / 2) • u 1
      let w1 : E4 := b2 3 - (⟪b2 3, u 0⟫_ℝ / 2) • u 0 - (⟪b2 3, u 1⟫_ℝ / 2) • u 1
      let w : Fin 2 → E4 := ![w0, w1]
      have hw0_orth0 : ⟪w0, u 0⟫_ℝ = 0 := by
        dsimp only [w0]; rw [inner_sub_left, inner_sub_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm 0,
          real_inner_comm (u 0) (u 1), hu01_0]
        ring
      have hw1_orth0 : ⟪w1, u 0⟫_ℝ = 0 := by
        dsimp only [w1]; rw [inner_sub_left, inner_sub_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm 0,
          real_inner_comm (u 0) (u 1), hu01_0]
        ring
      have hw0_orth1 : ⟪w0, u 1⟫_ℝ = 0 := by
        dsimp only [w0]; rw [inner_sub_left, inner_sub_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm 1, hu01_0]
        ring
      have hw1_orth1 : ⟪w1, u 1⟫_ℝ = 0 := by
        dsimp only [w1]; rw [inner_sub_left, inner_sub_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm 1, hu01_0]
        ring
      have hw_li : LinearIndependent ℝ w := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        let α0 : ℝ := -(c 0 * (⟪b2 2, u 0⟫_ℝ / 2) + c 1 * (⟪b2 3, u 0⟫_ℝ / 2))
        let α1 : ℝ := -(c 0 * (⟪b2 2, u 1⟫_ℝ / 2) + c 1 * (⟪b2 3, u 1⟫_ℝ / 2))
        have hlin : α0 • b2 0 + α1 • b2 1 + c 0 • b2 2 + c 1 • b2 3 = 0 := by
          rw [hb2_0, hb2_1, ← hc]
          simp only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one]
          dsimp only [w0, w1, α0, α1]; module
        have h0 := Fintype.linearIndependent_iff.mp b2_li ![α0, α1, c 0, c 1]
          (by rw [Fin.sum_univ_four]; simpa only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val] using hlin)
        intro j; fin_cases j
        · exact h0 2
        · exact h0 3
      have hw_det : (gramMatrix w).det = 25 / 4 := by
        have heq : b2 = ![u 0, u 1, b2 2, b2 3] := funext fun i => by
          fin_cases i; exact hb2_0; exact hb2_1; rfl; rfl
        have h4 := det_proj_4 (u 0) (u 1) (b2 2) (b2 3) (hu_li.ne_zero 0)
        rw [hu_norm 0, ← heq, hb2_det] at h4
        have hy1 : orthProj (u 1) (u 0) = u 1 := by
          unfold orthProj; rw [real_inner_comm (u 0) (u 1), hu01_0]; simp
        rw [hy1] at h4
        have h3 := det_proj_3 (u 1) (orthProj (b2 2) (u 0)) (orthProj (b2 3) (u 0)) (hu_li.ne_zero 1)
        rw [hu_norm 1] at h3
        have hz0 : orthProj (orthProj (b2 2) (u 0)) (u 1) = w0 := by
          unfold orthProj; dsimp only [w0]
          rw [hu_norm 0, hu_norm 1, inner_sub_left, real_inner_smul_left, hu01_0]; simp
        have hz1 : orthProj (orthProj (b2 3) (u 0)) (u 1) = w1 := by
          unfold orthProj; dsimp only [w1]
          rw [hu_norm 0, hu_norm 1, inner_sub_left, real_inner_smul_left, hu01_0]; simp
        have hz_arr : ![orthProj (orthProj (b2 2) (u 0)) (u 1),
                        orthProj (orthProj (b2 3) (u 0)) (u 1)] = w := by
          rw [hz0, hz1]
        rw [h3, hz_arr] at h4
        linarith
      obtain ⟨c, hc_ne, hc_bd⟩ := hG.1 w hw_li
      let v : E4 := (c 0 : ℝ) • b2 2 + (c 1 : ℝ) • b2 3
      have hv_mem : v ∈ latticeSpan bH := by
        rw [← hb2_span]
        exact latticeSpan_add (latticeSpan_smul_int (c 0) (mem_latticeSpan_basis b2 2))
          (latticeSpan_smul_int (c 1) (mem_latticeSpan_basis b2 3))
      let v_perp : E4 := (c 0 : ℝ) • w0 + (c 1 : ℝ) • w1
      let α0 : ℝ := (c 0 : ℝ) * (⟪b2 2, u 0⟫_ℝ / 2) + (c 1 : ℝ) * (⟪b2 3, u 0⟫_ℝ / 2)
      let α1 : ℝ := (c 0 : ℝ) * (⟪b2 2, u 1⟫_ℝ / 2) + (c 1 : ℝ) * (⟪b2 3, u 1⟫_ℝ / 2)
      have hv_decomp : v = (α0 • u 0 + α1 • u 1) + v_perp := by
        dsimp only [v, v_perp, w0, w1, α0, α1]; module
      have hv_perp_orth : ∀ j : Fin 2, ⟪v_perp, u j⟫_ℝ = 0 := fun j => by
        fin_cases j
        · change ⟪v_perp, u 0⟫_ℝ = 0
          dsimp only [v_perp]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
            hw0_orth0, hw1_orth0]; ring
        · change ⟪v_perp, u 1⟫_ℝ = 0
          dsimp only [v_perp]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
            hw0_orth1, hw1_orth1]; ring
      have hv_perp_ne : v_perp ≠ 0 := by
        intro h0; apply hc_ne; ext j
        have := Fintype.linearIndependent_iff.mp hw_li (fun k => (c k : ℝ))
          (by simpa [Fin.sum_univ_two, w] using h0) j
        exact_mod_cast this
      have hlb := hproj_lb v (α0 • u 0 + α1 • u 1) v_perp hv_mem hv_decomp
        ⟨![α0, α1], by simp [Fin.sum_univ_two]⟩ hv_perp_orth hv_perp_ne
      rw [hw_det] at hc_bd
      have hvp_eq : ∑ i : Fin 2, (c i : ℝ) • w i = v_perp := by simp [Fin.sum_univ_two, w, v_perp]
      rw [hvp_eq] at hc_bd
      have h3 : (3 : ℝ) ≤ ‖v_perp‖ ^ 2 := by norm_num at hlb; linarith
      nlinarith
    · exact sec5_covol5_A2_excluded hG hAQ hPD b b2 hb a hB hIso hGap hbH b2_li hb2_span hb2_det
        u hu_li hu_norm hu_mem hu_gen hb2_0 hb2_1 hu01_neg1
  · -- r = 3: every 3 × 3 Gram det in H is divisible by 10, impossible since det(u) ∈ {4, 6, 8}!
    obtain ⟨m, hm⟩ := three_vec_gram_det_dvd bH hbH 5 (by exact ⟨2, by norm_num⟩)
      hdetH helemH u hu_mem
    have hdet_pos : 0 < (gramMatrix u).det := gramMatrix_det_pos_3 u hu_li
    have h01 := hu_in 0 1 (by decide)
    have h02 := hu_in 0 2 (by decide)
    have h12 := hu_in 1 2 (by decide)
    have hdet_calc : (gramMatrix u).det =
        8 - 2 * (⟪u 0, u 1⟫_ℝ ^ 2 + ⟪u 0, u 2⟫_ℝ ^ 2 + ⟪u 1, u 2⟫_ℝ ^ 2) +
          2 * ⟪u 0, u 1⟫_ℝ * ⟪u 0, u 2⟫_ℝ * ⟪u 1, u 2⟫_ℝ := by
      rw [Matrix.det_fin_three]
      simp only [gramMatrix, Matrix.of_apply, real_inner_self_eq_norm_sq, hu_norm,
        real_inner_comm (u 0) (u 1), real_inner_comm (u 0) (u 2), real_inner_comm (u 1) (u 2)]
      ring
    rw [hdet_calc] at hm hdet_pos
    rcases h01 with h01 | h01 <;> rcases h02 with h02 | h02 <;> rcases h12 with h12 | h12 <;>
      rw [h01, h02, h12] at hm hdet_pos
    all_goals
      first
      | linarith
      | (have hmZ : (10 : ℤ) * m = 8 ∨ (10 : ℤ) * m = 6 ∨ (10 : ℤ) * m = 4 := by
          have h1 : ((10 * m : ℤ) : ℝ) = 8 ∨ ((10 * m : ℤ) : ℝ) = 6 ∨ ((10 * m : ℤ) : ℝ) = 4 := by
            push_cast at hm ⊢; first | left; linarith | right; left; linarith | right; right; linarith
          rcases h1 with h | h | h
          · left; exact_mod_cast h
          · right; left; exact_mod_cast h
          · right; right; exact_mod_cast h
         omega)
  · -- r = 4: u spans H by primitivity, so det(u) = 25, contradicting root_det4_ne_25!
    have hspan_eq : latticeSpan u = latticeSpan bH := by
      apply Set.Subset.antisymm
      · exact latticeSpan_subset_of_mem hu_mem
      · intro v hv
        let α : Fin 4 → ℝ := fun i => ⟪dualBasis u hu_li i, v⟫_ℝ
        have hv_eq : v = ∑ i : Fin 4, α i • u i := by
          let diff : E4 := v - ∑ i : Fin 4, α i • u i
          have hdiff0 : ∀ j : Fin 4, ⟪dualBasis u hu_li j, diff⟫_ℝ = 0 := fun j => by
            dsimp only [diff]; rw [inner_sub_right, inner_sum]
            simp only [real_inner_smul_right, dualBasis_inner, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, α, sub_self]
          have hspan_d : Submodule.span ℝ (Set.range (dualBasis u hu_li)) = ⊤ := by
            apply Submodule.eq_top_of_finrank_eq
            rw [finrank_span_eq_card (dualBasis_linearIndependent u hu_li), Fintype.card_fin,
              finrank_euclideanSpace_fin]
          have hmem : diff ∈ Submodule.span ℝ (Set.range (dualBasis u hu_li)) :=
            hspan_d ▸ Submodule.mem_top
          have h0 : ⟪diff, diff⟫_ℝ = 0 := by
            refine Submodule.span_induction (p := fun y _ => ⟪y, diff⟫_ℝ = 0) ?_ ?_ ?_ ?_ hmem
            · rintro _ ⟨j, rfl⟩; exact hdiff0 j
            · exact inner_zero_left diff
            · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
            · intro r x _ hx; rw [real_inner_smul_left, hx, mul_zero]
          exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
        exact hu_prim v hv ⟨α, hv_eq⟩
    have hdet25 : (gramMatrix u).det = 25 :=
      (gramMatrix_det_eq_of_span_eq hu_li hbH.1 hspan_eq).trans hdetH25
    have h01 := hu_in 0 1 (by decide)
    have h02 := hu_in 0 2 (by decide)
    have h03 := hu_in 0 3 (by decide)
    have h12 := hu_in 1 2 (by decide)
    have h13 := hu_in 1 3 (by decide)
    have h23 := hu_in 2 3 (by decide)
    have htoZ : ∀ r : ℝ, (r = 0 ∨ r = -1) → ∃ z : ℤ, (z = 0 ∨ z = -1) ∧ (z : ℝ) = r := by
      intro r hr; rcases hr with rfl | rfl
      · exact ⟨0, Or.inl rfl, by norm_num⟩
      · exact ⟨-1, Or.inr rfl, by norm_num⟩
    obtain ⟨z01, hz01, hz01R⟩ := htoZ _ h01
    obtain ⟨z02, hz02, hz02R⟩ := htoZ _ h02
    obtain ⟨z03, hz03, hz03R⟩ := htoZ _ h03
    obtain ⟨z12, hz12, hz12R⟩ := htoZ _ h12
    obtain ⟨z13, hz13, hz13R⟩ := htoZ _ h13
    obtain ⟨z23, hz23, hz23R⟩ := htoZ _ h23
    let GZ : Matrix (Fin 4) (Fin 4) ℤ :=
      !![2, z01, z02, z03; z01, 2, z12, z13; z02, z12, 2, z23; z03, z13, z23, 2]
    have hGeq : gramMatrix u = (Int.castRingHom ℝ).mapMatrix GZ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gramMatrix, GZ, hu_norm,
          real_inner_comm (u 0) (u 1), real_inner_comm (u 0) (u 2), real_inner_comm (u 0) (u 3),
          real_inner_comm (u 1) (u 2), real_inner_comm (u 1) (u 3), real_inner_comm (u 2) (u 3),
          hz01R, hz02R, hz03R, hz12R, hz13R, hz23R]
    rw [hGeq, ← RingHom.map_det (Int.castRingHom ℝ) GZ] at hdet25
    simp only [Int.coe_castRingHom] at hdet25
    have hdetZ : GZ.det = 25 := by exact_mod_cast hdet25
    exact root_det4_ne_25 z01 z02 z03 z12 z13 z23 hz01 hz02 hz03 hz12 hz13 hz23 hdetZ

/-! ## Section 6: Proof of `sec5_covol7_lattice` -/

/-- Final step of `covol7_basis_exists`: given a `ℤ`-basis `b5` of `M` whose first three
vectors satisfy `‖u₁‖² = ‖u₂‖² = 2, ‖u₃‖² = 4, ⟪u₁, u₂⟫ = 0, ⟪u₃, u₁⟫ = 1, ⟪u₃, u₂⟫ = 0`,
pins down the fourth vector and returns a `ℤ`-basis with Gram matrix `B ⊕ B`. -/
private lemma covol7_finish_v4
    (b b5 : Fin 4 → E4) (hb : EvenIntegralBasis b)
    (b5_li : LinearIndependent ℝ b5) (hb5_span : latticeSpan b5 = latticeSpan b)
    (hb5_det : (gramMatrix b5).det = 49)
    (hu1_norm : ‖b5 0‖ ^ 2 = 2) (hu2_norm : ‖b5 1‖ ^ 2 = 2) (hu3_norm : ‖b5 2‖ ^ 2 = 4)
    (hu12_0 : ⟪b5 0, b5 1⟫_ℝ = 0) (hu31_1 : ⟪b5 2, b5 0⟫_ℝ = 1) (hu32_0 : ⟪b5 2, b5 1⟫_ℝ = 0) :
    ∃ bM : Fin 4 → E4, LinearIndependent ℝ bM ∧ latticeSpan bM = latticeSpan b ∧
      gramMatrix bM = !![2, 1, 0, 0; 1, 4, 0, 0; 0, 0, 2, 1; 0, 0, 1, 4] := by
  let u₁ : E4 := b5 0
  let u₂ : E4 := b5 1
  let u₃ : E4 := b5 2
  let f₃ : E4 := u₃ - (1 / 2 : ℝ) • u₁
  have hf3_orth1 : ⟪f₃, u₁⟫_ℝ = 0 := by
    dsimp only [f₃]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hu1_norm, hu31_1]; ring
  have hf3_orth2 : ⟪f₃, u₂⟫_ℝ = 0 := by
    dsimp only [f₃]; rw [inner_sub_left, real_inner_smul_left, hu32_0, hu12_0]; ring
  have hf3_norm : ‖f₃‖ ^ 2 = 7 / 2 := by
    dsimp only [f₃]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u₃ u₁,
      hu3_norm, hu1_norm, hu31_1]
    ring
  have hf3_ne : f₃ ≠ 0 := by intro h0; rw [h0, norm_zero] at hf3_norm; norm_num at hf3_norm
  have hu1_ne : u₁ ≠ 0 := by intro h0; dsimp only [u₁] at h0; rw [h0, norm_zero] at hu1_norm; norm_num at hu1_norm
  have hu2_ne : u₂ ≠ 0 := by intro h0; dsimp only [u₂] at h0; rw [h0, norm_zero] at hu2_norm; norm_num at hu2_norm
  let proj3 : E4 → E4 := fun x =>
    x - (⟪x, u₁⟫_ℝ / 2) • u₁ - (⟪x, u₂⟫_ℝ / 2) • u₂ - (⟪x, f₃⟫_ℝ / (7 / 2)) • f₃
  let f₄ : E4 := proj3 (b5 3)
  have hf4_orth1 : ⟪f₄, u₁⟫_ℝ = 0 := by
    dsimp only [f₄, proj3]
    rw [inner_sub_left, inner_sub_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu1_norm,
      real_inner_comm u₁ u₂, hu12_0, hf3_orth1]; ring
  have hf4_orth2 : ⟪f₄, u₂⟫_ℝ = 0 := by
    dsimp only [f₄, proj3]
    rw [inner_sub_left, inner_sub_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu2_norm,
      hu12_0, hf3_orth2]; ring
  have hf4_orth3 : ⟪f₄, f₃⟫_ℝ = 0 := by
    dsimp only [f₄, proj3]
    rw [inner_sub_left, inner_sub_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hf3_norm,
      real_inner_comm f₃ u₁, hf3_orth1, real_inner_comm f₃ u₂, hf3_orth2]; ring
  have hf4_norm : ‖f₄‖ ^ 2 = 7 / 2 := by
    have heq : b5 = ![u₁, u₂, u₃, b5 3] := funext fun i => by fin_cases i <;> rfl
    have h4 := det_proj_4 u₁ u₂ u₃ (b5 3) hu1_ne
    rw [hu1_norm, ← heq, hb5_det] at h4
    have hy1 : orthProj u₂ u₁ = u₂ := by unfold orthProj; rw [real_inner_comm u₁ u₂, hu12_0]; simp
    have hy2 : orthProj u₃ u₁ = f₃ := by unfold orthProj; rw [hu1_norm, hu31_1]
    rw [hy1, hy2] at h4
    have h3 := det_proj_3 u₂ f₃ (orthProj (b5 3) u₁) hu2_ne
    rw [hu2_norm] at h3
    have hz1 : orthProj f₃ u₂ = f₃ := by unfold orthProj; rw [hf3_orth2]; simp
    rw [hz1] at h3
    have h2 := det_proj_2 f₃ (orthProj (orthProj (b5 3) u₁) u₂) hf3_ne
    rw [hf3_norm] at h2
    have hfin : orthProj (orthProj (orthProj (b5 3) u₁) u₂) f₃ = f₄ := by
      unfold orthProj
      rw [hu1_norm, hu2_norm, hf3_norm]
      have hy3u2 : ⟪b5 3 - (⟪b5 3, u₁⟫_ℝ / 2) • u₁, u₂⟫_ℝ = ⟪b5 3, u₂⟫_ℝ := by
        rw [inner_sub_left, real_inner_smul_left, hu12_0]; ring
      have hz2f3 : ⟪b5 3 - (⟪b5 3, u₁⟫_ℝ / 2) • u₁ -
          (⟪b5 3 - (⟪b5 3, u₁⟫_ℝ / 2) • u₁, u₂⟫_ℝ / 2) • u₂, f₃⟫_ℝ = ⟪b5 3, f₃⟫_ℝ := by
        rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_comm f₃ u₁, hf3_orth1, real_inner_comm f₃ u₂, hf3_orth2]; ring
      rw [hz2f3, hy3u2]
    rw [h3, h2, hfin] at h4
    linarith
  let m43 : ℤ := round (⟪b5 3, f₃⟫_ℝ / (7 / 2))
  let v₄_mid : E4 := b5 3 - (m43 : ℝ) • u₃
  let m41 : ℤ := round (⟪v₄_mid, u₁⟫_ℝ / 2)
  let m42 : ℤ := round (⟪v₄_mid, u₂⟫_ℝ / 2)
  let v₄_raw : E4 := v₄_mid - (m41 : ℝ) • u₁ - (m42 : ℝ) • u₂
  have hv4_raw_mem : v₄_raw ∈ latticeSpan b := by
    rw [← hb5_span]
    exact latticeSpan_sub (latticeSpan_sub (latticeSpan_sub (mem_latticeSpan_basis b5 3)
      (latticeSpan_smul_int m43 (mem_latticeSpan_basis b5 2)))
      (latticeSpan_smul_int m41 (mem_latticeSpan_basis b5 0)))
      (latticeSpan_smul_int m42 (mem_latticeSpan_basis b5 1))
  let α : ℝ := ⟪b5 3, f₃⟫_ℝ / (7 / 2) - (m43 : ℝ)
  have hα_le : |α| ≤ 1 / 2 := abs_sub_round (⟪b5 3, f₃⟫_ℝ / (7 / 2))
  have hv4_f3 : ⟪v₄_raw, f₃⟫_ℝ = α * (7 / 2) := by
    dsimp only [v₄_raw, v₄_mid, α]
    have hu3_f3 : ⟪u₃, f₃⟫_ℝ = 7 / 2 := by
      have : u₃ = f₃ + (1 / 2 : ℝ) • u₁ := by dsimp only [f₃]; abel
      rw [this, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hf3_norm,
        real_inner_comm f₃ u₁, hf3_orth1]; ring
    rw [inner_sub_left, inner_sub_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, hu3_f3, real_inner_comm f₃ u₁, hf3_orth1,
      real_inner_comm f₃ u₂, hf3_orth2]
    ring
  have hv4_in1_le : |⟪v₄_raw, u₁⟫_ℝ| ≤ 1 := by
    have h1 : ⟪v₄_raw, u₁⟫_ℝ = 2 * (⟪v₄_mid, u₁⟫_ℝ / 2 - (m41 : ℝ)) := by
      dsimp only [v₄_raw]
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu1_norm, real_inner_comm u₁ u₂, hu12_0]; ring
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hfrac : |⟪v₄_mid, u₁⟫_ℝ / 2 - (m41 : ℝ)| ≤ 1 / 2 := abs_sub_round (⟪v₄_mid, u₁⟫_ℝ / 2)
    linarith
  have hv4_in2_le : |⟪v₄_raw, u₂⟫_ℝ| ≤ 1 := by
    have h1 : ⟪v₄_raw, u₂⟫_ℝ = 2 * (⟪v₄_mid, u₂⟫_ℝ / 2 - (m42 : ℝ)) := by
      dsimp only [v₄_raw]
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu2_norm, hu12_0]; ring
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hfrac : |⟪v₄_mid, u₂⟫_ℝ / 2 - (m42 : ℝ)| ≤ 1 / 2 := abs_sub_round (⟪v₄_mid, u₂⟫_ℝ / 2)
    linarith
  have hv4_decomp : v₄_raw = (⟪v₄_raw, u₁⟫_ℝ / 2) • u₁ + (⟪v₄_raw, u₂⟫_ℝ / 2) • u₂ +
      α • f₃ + f₄ := by
    have hproj_eq : proj3 v₄_raw = f₄ := by
      have hp3_u1 : proj3 u₁ = 0 := by
        dsimp only [proj3]; rw [real_inner_self_eq_norm_sq, hu1_norm, hu12_0,
          real_inner_comm f₃ u₁, hf3_orth1]; norm_num
      have hp3_u2 : proj3 u₂ = 0 := by
        dsimp only [proj3]; rw [real_inner_self_eq_norm_sq, hu2_norm, real_inner_comm u₁ u₂,
          hu12_0, real_inner_comm f₃ u₂, hf3_orth2]; norm_num
      have hp3_u3 : proj3 u₃ = 0 := by
        have hu3_f3 : ⟪u₃, f₃⟫_ℝ = 7 / 2 := by
          have : u₃ = f₃ + (1 / 2 : ℝ) • u₁ := by dsimp only [f₃]; abel
          rw [this, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hf3_norm,
            real_inner_comm f₃ u₁, hf3_orth1]; ring
        dsimp only [proj3]; rw [hu31_1, hu32_0, hu3_f3]; dsimp only [f₃]; module
      have hp3_add : ∀ x y : E4, proj3 (x + y) = proj3 x + proj3 y := fun x y => by
        dsimp only [proj3]; simp only [inner_add_left]; module
      have hp3_smul : ∀ (r : ℝ) (x : E4), proj3 (r • x) = r • proj3 x := fun r x => by
        dsimp only [proj3]; simp only [real_inner_smul_left]; module
      dsimp only [v₄_raw, v₄_mid, f₄]
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, hp3_add, hp3_add, hp3_add,
        ← neg_smul, ← neg_smul, ← neg_smul, hp3_smul, hp3_smul, hp3_smul,
        hp3_u3, hp3_u1, hp3_u2]; simp
    rw [← hproj_eq]; dsimp only [proj3]; rw [hv4_f3]
    have : α * (7 / 2) / (7 / 2) = α := by ring
    rw [this]; module
  have hv4_norm_eq : ‖v₄_raw‖ ^ 2 =
      ⟪v₄_raw, u₁⟫_ℝ ^ 2 / 2 + ⟪v₄_raw, u₂⟫_ℝ ^ 2 / 2 + α ^ 2 * (7 / 2) + 7 / 2 := by
    let p12 : E4 := (⟪v₄_raw, u₁⟫_ℝ / 2) • u₁ + (⟪v₄_raw, u₂⟫_ℝ / 2) • u₂
    let p123 : E4 := p12 + α • f₃
    have hp_orth : ⟪p123, f₄⟫_ℝ = 0 := by
      dsimp only [p123, p12]
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_comm f₄ u₁, real_inner_comm f₄ u₂, real_inner_comm f₄ f₃,
        hf4_orth1, hf4_orth2, hf4_orth3]; ring
    have hp12_f3 : ⟪p12, α • f₃⟫_ℝ = 0 := by
      dsimp only [p12]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_comm f₃ u₁, real_inner_comm f₃ u₂,
        hf3_orth1, hf3_orth2]; ring
    have hp1_2 : ⟪(⟪v₄_raw, u₁⟫_ℝ / 2) • u₁, (⟪v₄_raw, u₂⟫_ℝ / 2) • u₂⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, hu12_0]; ring
    have hp12_norm : ‖p12‖ ^ 2 = ⟪v₄_raw, u₁⟫_ℝ ^ 2 / 2 + ⟪v₄_raw, u₂⟫_ℝ ^ 2 / 2 := by
      dsimp only [p12]; rw [norm_add_sq_of_inner_zero hp1_2, norm_smul, norm_smul, mul_pow,
        mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hu1_norm, hu2_norm]; ring
    have hp123_norm : ‖p123‖ ^ 2 = ‖p12‖ ^ 2 + α ^ 2 * (7 / 2) := by
      dsimp only [p123]; rw [norm_add_sq_of_inner_zero hp12_f3, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, hf3_norm]
    have htot : ‖v₄_raw‖ ^ 2 = ‖p123‖ ^ 2 + ‖f₄‖ ^ 2 := by
      have hdec : v₄_raw = p123 + f₄ := hv4_decomp
      rw [hdec, norm_add_sq_of_inner_zero hp_orth]
    rw [htot, hp123_norm, hp12_norm, hf4_norm]
  have hv4_norm4 : ‖v₄_raw‖ ^ 2 = 4 := by
    obtain ⟨k, hk⟩ := even_norm_sq_of_mem hb hv4_raw_mem
    have hsq1 : ⟪v₄_raw, u₁⟫_ℝ ^ 2 ≤ 1 := by nlinarith [sq_abs ⟪v₄_raw, u₁⟫_ℝ, abs_nonneg ⟪v₄_raw, u₁⟫_ℝ]
    have hsq2 : ⟪v₄_raw, u₂⟫_ℝ ^ 2 ≤ 1 := by nlinarith [sq_abs ⟪v₄_raw, u₂⟫_ℝ, abs_nonneg ⟪v₄_raw, u₂⟫_ℝ]
    have hsqa : α ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs α, abs_nonneg α]
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt; push Not at hlt
      have : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
      linarith [sq_nonneg ⟪v₄_raw, u₁⟫_ℝ, sq_nonneg ⟪v₄_raw, u₂⟫_ℝ, sq_nonneg α]
    have hk_le2 : k ≤ 2 := by
      by_contra hgt; push Not at hgt
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
      linarith
    have hk2 : k = 2 := by omega
    rw [hk, hk2]; norm_num
  obtain ⟨z41, hz41⟩ := int_inner_of_mem hb hv4_raw_mem (hb5_span ▸ mem_latticeSpan_basis b5 0)
  obtain ⟨z42, hz42⟩ := int_inner_of_mem hb hv4_raw_mem (hb5_span ▸ mem_latticeSpan_basis b5 1)
  obtain ⟨z43, hz43⟩ := int_inner_of_mem hb hv4_raw_mem (hb5_span ▸ mem_latticeSpan_basis b5 2)
  let k7 : ℤ := 2 * z43 - z41
  have hk7_eq : (k7 : ℝ) = 7 * α := by
    have h1 : ⟪v₄_raw, f₃⟫_ℝ = ⟪v₄_raw, u₃⟫_ℝ - ⟪v₄_raw, u₁⟫_ℝ / 2 := by
      dsimp only [f₃]; rw [inner_sub_right, real_inner_smul_right]; ring
    dsimp only [k7]; push_cast; linarith [hv4_f3, h1, hz41, hz43]
  have hsum_eq : 7 * (z41 ^ 2 + z42 ^ 2) + k7 ^ 2 = 7 := by
    have h1 : 7 * ((z41 : ℝ) ^ 2 + (z42 : ℝ) ^ 2) + (k7 : ℝ) ^ 2 = 7 := by
      have h2 : (z41 : ℝ) ^ 2 + (z42 : ℝ) ^ 2 + 7 * α ^ 2 = 1 := by
        dsimp only [u₁, u₂] at hv4_norm_eq
        rw [hz41, hz42] at hv4_norm_eq
        linarith
      rw [hk7_eq]; linarith
    exact_mod_cast h1
  have hk7_0 : k7 = 0 := by
    by_contra hne
    have hsq_ge1 : 1 ≤ k7 ^ 2 := by rcases lt_or_gt_of_ne hne with h1 | h1 <;> nlinarith
    have hz_0 : z41 ^ 2 + z42 ^ 2 = 0 := by
      have hnn : 0 ≤ z41 ^ 2 + z42 ^ 2 := by positivity
      omega
    have hk7_sq : k7 ^ 2 = 7 := by linarith
    have hle : k7 ≤ 2 → k7 ≥ -2 → k7 ^ 2 ≤ 4 := by intro h1 h2; nlinarith
    have hge3 : 3 ≤ k7 → 9 ≤ k7 ^ 2 := by intro h1; nlinarith
    have hle3 : k7 ≤ -3 → 9 ≤ k7 ^ 2 := by intro h1; nlinarith
    omega
  have hz_sq1 : z41 ^ 2 + z42 ^ 2 = 1 := by rw [hk7_0] at hsum_eq; linarith
  have hz41_0 : z41 = 0 := by
    have h2 : z41 = 2 * z43 := by dsimp only [k7] at hk7_0; omega
    by_contra hne
    have hz43_ne : z43 ≠ 0 := by omega
    have h4 : 4 ≤ z41 ^ 2 := by
      rw [h2]; rcases lt_or_gt_of_ne hz43_ne with h | h <;> nlinarith
    have hnn : 0 ≤ z42 ^ 2 := sq_nonneg z42
    linarith
  have hz43_0 : z43 = 0 := by dsimp only [k7] at hk7_0; omega
  have hz42_pm : z42 = 1 ∨ z42 = -1 := by
    have hsq : z42 ^ 2 = 1 := by rw [hz41_0] at hz_sq1; linarith
    have : (z42 - 1) * (z42 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
  let sgn4 : ℤ := if z42 = 1 then 1 else -1
  let U6 : Matrix (Fin 4) (Fin 4) ℤ :=
    !![1, 0, 0, -(sgn4 * m41);
       0, 0, 1, -(sgn4 * m42);
       0, 1, 0, -(sgn4 * m43);
       0, 0, 0,          sgn4]
  have hU6_det : U6.det = 1 ∨ U6.det = -1 := by
    rw [det4_perm12_col3_sgn sgn4 (-(sgn4 * m41)) (-(sgn4 * m42)) (-(sgn4 * m43))]
    dsimp only [sgn4]; split_ifs <;> simp
  obtain ⟨bM_li, bM_span_5, _⟩ := change_basis_unimodular b5 b5_li U6 hU6_det
  let bM : Fin 4 → E4 := basisChange b5 U6
  have hbM0 : bM 0 = b5 0 := by dsimp only [bM, basisChange, U6]; simp [Fin.sum_univ_four]
  have hbM1 : bM 1 = b5 2 := by dsimp only [bM, basisChange, U6]; simp [Fin.sum_univ_four]
  have hbM2 : bM 2 = b5 1 := by dsimp only [bM, basisChange, U6]; simp [Fin.sum_univ_four]
  have hbM3 : bM 3 = (sgn4 : ℝ) • v₄_raw := by
    dsimp only [bM, basisChange, U6, v₄_raw, v₄_mid]
    simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Int.cast_neg, Int.cast_mul, smul_sub, smul_smul]
    dsimp only [u₁, u₂, u₃]; module
  have hbM3_norm : ‖bM 3‖ ^ 2 = 4 := by
    rw [hbM3, norm_smul, mul_pow, hv4_norm4]; dsimp only [sgn4]; split_ifs <;> simp
  have hbM3_u1 : ⟪bM 3, b5 0⟫_ℝ = 0 := by
    rw [hbM3, real_inner_smul_left, hz41, hz41_0]; simp
  have hbM3_u3 : ⟪bM 3, b5 2⟫_ℝ = 0 := by
    rw [hbM3, real_inner_smul_left, hz43, hz43_0]; simp
  have hbM3_u2 : ⟪bM 3, b5 1⟫_ℝ = 1 := by
    rw [hbM3, real_inner_smul_left, hz42]
    dsimp only [sgn4]; rcases hz42_pm with h | h <;> simp [h]
  refine ⟨bM, bM_li, bM_span_5.trans hb5_span, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramMatrix, hbM0, hbM1, hbM2, hu1_norm, hu2_norm, hu3_norm, hbM3_norm,
      hu12_0, hu31_1, hu32_0, hbM3_u1, hbM3_u2, hbM3_u3,
      real_inner_comm (b5 2) (b5 0), real_inner_comm (b5 0) (b5 1), real_inner_comm (b5 2) (b5 1),
      real_inner_comm (bM 3) (b5 0), real_inner_comm (bM 3) (b5 1), real_inner_comm (bM 3) (b5 2)]

/-- Second half of `covol7_basis_exists`: given a `ℤ`-basis `b4` of `M` whose first two vectors
are orthogonal roots (`‖v₁‖² = ‖v₂‖² = 2, ⟪v₂, v₁⟫ = 0`) and whose third vector projects off
`span(v₁, v₂)` to squared norm `7/2`, constructs a `ℤ`-basis with Gram matrix `B ⊕ B`. -/
private lemma covol7_finish_basis
    (b b4 : Fin 4 → E4) (hb : EvenIntegralBasis b)
    (b4_li : LinearIndependent ℝ b4) (hb4_span : latticeSpan b4 = latticeSpan b)
    (hb4_det : (gramMatrix b4).det = 49)
    (hv1_norm : ‖b4 0‖ ^ 2 = 2) (hv2_norm : ‖b4 1‖ ^ 2 = 2) (hv21_0 : ⟪b4 1, b4 0⟫_ℝ = 0)
    (hc72 : ‖b4 2 - (⟪b4 2, b4 0⟫_ℝ / 2) • b4 0 - (⟪b4 2, b4 1⟫_ℝ / 2) • b4 1‖ ^ 2 = 7 / 2) :
    ∃ bM : Fin 4 → E4, LinearIndependent ℝ bM ∧ latticeSpan bM = latticeSpan b ∧
      gramMatrix bM = !![2, 1, 0, 0; 1, 4, 0, 0; 0, 0, 2, 1; 0, 0, 1, 4] := by
  let v₁ : E4 := b4 0
  let v₂ : E4 := b4 1
  let e₃ : E4 := b4 2 - (⟪b4 2, v₁⟫_ℝ / 2) • v₁ - (⟪b4 2, v₂⟫_ℝ / 2) • v₂
  have he3_v1 : ⟪e₃, v₁⟫_ℝ = 0 := by
    dsimp only [e₃, v₁, v₂]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv1_norm, hv21_0]; ring
  have he3_v2 : ⟪e₃, v₂⟫_ℝ = 0 := by
    dsimp only [e₃, v₁, v₂]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv2_norm, real_inner_comm (b4 1) (b4 0), hv21_0]; ring
  let m31 : ℤ := round (⟪b4 2, v₁⟫_ℝ / 2)
  let m32 : ℤ := round (⟪b4 2, v₂⟫_ℝ / 2)
  let v₃_raw : E4 := b4 2 - (m31 : ℝ) • v₁ - (m32 : ℝ) • v₂
  have hv3_raw_mem : v₃_raw ∈ latticeSpan b := by
    rw [← hb4_span]
    exact latticeSpan_sub (latticeSpan_sub (mem_latticeSpan_basis b4 2)
      (latticeSpan_smul_int m31 (mem_latticeSpan_basis b4 0)))
      (latticeSpan_smul_int m32 (mem_latticeSpan_basis b4 1))
  have hv3_raw_in1_eq : ⟪v₃_raw, v₁⟫_ℝ = 2 * (⟪b4 2, v₁⟫_ℝ / 2 - (m31 : ℝ)) := by
    dsimp only [v₃_raw, v₁, v₂]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv1_norm, hv21_0]; ring
  have hv3_raw_in2_eq : ⟪v₃_raw, v₂⟫_ℝ = 2 * (⟪b4 2, v₂⟫_ℝ / 2 - (m32 : ℝ)) := by
    dsimp only [v₃_raw, v₁, v₂]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv2_norm, real_inner_comm (b4 1) (b4 0), hv21_0]; ring
  have hv3_raw_decomp : v₃_raw = (⟪v₃_raw, v₁⟫_ℝ / 2) • v₁ + (⟪v₃_raw, v₂⟫_ℝ / 2) • v₂ + e₃ := by
    rw [hv3_raw_in1_eq, hv3_raw_in2_eq]; dsimp only [v₃_raw, e₃]; module
  have hv3_raw_norm_eq : ‖v₃_raw‖ ^ 2 = ⟪v₃_raw, v₁⟫_ℝ ^ 2 / 2 + ⟪v₃_raw, v₂⟫_ℝ ^ 2 / 2 + 7 / 2 := by
    let p12 : E4 := (⟪v₃_raw, v₁⟫_ℝ / 2) • v₁ + (⟪v₃_raw, v₂⟫_ℝ / 2) • v₂
    have horth12 : ⟪p12, e₃⟫_ℝ = 0 := by
      dsimp only [p12]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm e₃ v₁, real_inner_comm e₃ v₂, he3_v1, he3_v2]; ring
    have horth1 : ⟪(⟪v₃_raw, v₁⟫_ℝ / 2) • v₁, (⟪v₃_raw, v₂⟫_ℝ / 2) • v₂⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm v₂ v₁, hv21_0]; ring
    have hp12_norm : ‖p12‖ ^ 2 = ⟪v₃_raw, v₁⟫_ℝ ^ 2 / 2 + ⟪v₃_raw, v₂⟫_ℝ ^ 2 / 2 := by
      dsimp only [p12]; rw [norm_add_sq_of_inner_zero horth1, norm_smul, norm_smul,
        mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hv1_norm, hv2_norm]
      ring
    have htot : ‖v₃_raw‖ ^ 2 = ‖p12‖ ^ 2 + ‖e₃‖ ^ 2 :=
      hv3_raw_decomp ▸ norm_add_sq_of_inner_zero horth12
    rw [htot, hp12_norm, hc72]
  have hv3_raw_in1 : |⟪v₃_raw, v₁⟫_ℝ| ≤ 1 := by
    rw [hv3_raw_in1_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hfrac : |⟪b4 2, v₁⟫_ℝ / 2 - (m31 : ℝ)| ≤ 1 / 2 := abs_sub_round (⟪b4 2, v₁⟫_ℝ / 2)
    linarith
  have hv3_raw_in2 : |⟪v₃_raw, v₂⟫_ℝ| ≤ 1 := by
    rw [hv3_raw_in2_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hfrac : |⟪b4 2, v₂⟫_ℝ / 2 - (m32 : ℝ)| ≤ 1 / 2 := abs_sub_round (⟪b4 2, v₂⟫_ℝ / 2)
    linarith
  have hv3_raw_norm4 : ‖v₃_raw‖ ^ 2 = 4 := by
    obtain ⟨k, hk⟩ := even_norm_sq_of_mem hb hv3_raw_mem
    have hsq1 : ⟪v₃_raw, v₁⟫_ℝ ^ 2 ≤ 1 := by nlinarith [sq_abs ⟪v₃_raw, v₁⟫_ℝ, abs_nonneg ⟪v₃_raw, v₁⟫_ℝ]
    have hsq2 : ⟪v₃_raw, v₂⟫_ℝ ^ 2 ≤ 1 := by nlinarith [sq_abs ⟪v₃_raw, v₂⟫_ℝ, abs_nonneg ⟪v₃_raw, v₂⟫_ℝ]
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt; push Not at hlt
      have : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
      linarith [sq_nonneg ⟪v₃_raw, v₁⟫_ℝ, sq_nonneg ⟪v₃_raw, v₂⟫_ℝ]
    have hk_le2 : k ≤ 2 := by
      by_contra hgt; push Not at hgt
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
      linarith
    have hk2 : k = 2 := by omega
    rw [hk, hk2]; norm_num
  obtain ⟨z31, hz31⟩ := int_inner_of_mem hb hv3_raw_mem (hb4_span ▸ mem_latticeSpan_basis b4 0)
  obtain ⟨z32, hz32⟩ := int_inner_of_mem hb hv3_raw_mem (hb4_span ▸ mem_latticeSpan_basis b4 1)
  have hz3_sq : z31 ^ 2 + z32 ^ 2 = 1 := by
    have h1 : (z31 : ℝ) ^ 2 + (z32 : ℝ) ^ 2 = 1 := by
      dsimp only [v₁, v₂] at hv3_raw_norm_eq
      rw [hz31, hz32] at hv3_raw_norm_eq
      linarith
    exact_mod_cast h1
  let swap12 : Bool := z31 == 0
  let sgn3 : ℤ := if swap12 then (if z32 = 1 then 1 else -1) else (if z31 = 1 then 1 else -1)
  let U5 : Matrix (Fin 4) (Fin 4) ℤ :=
    if swap12 then
      !![0, 1, -(sgn3 * m31), 0;
         1, 0, -(sgn3 * m32), 0;
         0, 0,          sgn3, 0;
         0, 0,             0, 1]
    else
      !![1, 0, -(sgn3 * m31), 0;
         0, 1, -(sgn3 * m32), 0;
         0, 0,          sgn3, 0;
         0, 0,             0, 1]
  have hU5_det : U5.det = 1 ∨ U5.det = -1 := by
    dsimp only [U5]; split_ifs
    · rw [det4_swap01_col2_sgn sgn3 (-(sgn3 * m31)) (-(sgn3 * m32))]
      dsimp only [sgn3]; split_ifs <;> simp
    · rw [det4_col2_sgn sgn3 (-(sgn3 * m31)) (-(sgn3 * m32))]
      dsimp only [sgn3]; split_ifs <;> simp
  obtain ⟨b5_li, b5_span_4, b5_det_4⟩ := change_basis_unimodular b4 b4_li U5 hU5_det
  let b5 : Fin 4 → E4 := basisChange b4 U5
  have hb5_span : latticeSpan b5 = latticeSpan b := b5_span_4.trans hb4_span
  have hb5_det : (gramMatrix b5).det = 49 := b5_det_4.trans hb4_det
  let u₁ : E4 := b5 0
  let u₂ : E4 := b5 1
  let u₃ : E4 := b5 2
  have hu3_eq : u₃ = (sgn3 : ℝ) • v₃_raw := by
    dsimp only [u₃, b5, basisChange, U5, v₃_raw, v₁, v₂]; split_ifs <;>
    · simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Int.cast_zero, zero_smul, add_zero, Int.cast_neg, Int.cast_mul,
        smul_sub, smul_smul]
      module
  have hu12_eq : (swap12 = true → u₁ = v₂ ∧ u₂ = v₁) ∧ (swap12 = false → u₁ = v₁ ∧ u₂ = v₂) := by
    constructor <;> intro hs <;> dsimp only [u₁, u₂, b5, basisChange, U5, v₁, v₂] <;> rw [hs] <;>
      simp [Fin.sum_univ_four]
  have hu1_norm : ‖u₁‖ ^ 2 = 2 := by
    cases h : swap12
    · rw [(hu12_eq.2 h).1, hv1_norm]
    · rw [(hu12_eq.1 h).1, hv2_norm]
  have hu2_norm : ‖u₂‖ ^ 2 = 2 := by
    cases h : swap12
    · rw [(hu12_eq.2 h).2, hv2_norm]
    · rw [(hu12_eq.1 h).2, hv1_norm]
  have hu12_0 : ⟪u₁, u₂⟫_ℝ = 0 := by
    cases h : swap12
    · rw [(hu12_eq.2 h).1, (hu12_eq.2 h).2, real_inner_comm v₂ v₁, hv21_0]
    · rw [(hu12_eq.1 h).1, (hu12_eq.1 h).2, hv21_0]
  have hu3_norm : ‖u₃‖ ^ 2 = 4 := by
    rw [hu3_eq, norm_smul, mul_pow, hv3_raw_norm4]
    dsimp only [sgn3]; split_ifs <;> simp
  have hu31_1 : ⟪u₃, u₁⟫_ℝ = 1 := by
    rw [hu3_eq, real_inner_smul_left]
    cases h : swap12
    · rw [(hu12_eq.2 h).1, hz31]
      have hz1_ne : z31 ≠ 0 := by simpa [swap12] using h
      have hz1_pm : z31 = 1 ∨ z31 = -1 := by
        have hsq : z31 ^ 2 = 1 := by
          rcases lt_or_gt_of_ne hz1_ne with h1 | h1 <;> nlinarith [sq_nonneg z32]
        have : (z31 - 1) * (z31 + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h1 <;> [left; right] <;> omega
      dsimp only [sgn3]; rw [h]; simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hz1_pm with h1 | h1 <;> simp [h1]
    · rw [(hu12_eq.1 h).1, hz32]
      have hz1_0 : z31 = 0 := by simpa [swap12] using h
      have hz2_pm : z32 = 1 ∨ z32 = -1 := by
        have hsq : z32 ^ 2 = 1 := by nlinarith
        have : (z32 - 1) * (z32 + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h1 <;> [left; right] <;> omega
      dsimp only [sgn3]; rw [h]; simp only [↓reduceIte]
      rcases hz2_pm with h1 | h1 <;> simp [h1]
  have hu32_0 : ⟪u₃, u₂⟫_ℝ = 0 := by
    rw [hu3_eq, real_inner_smul_left]
    cases h : swap12
    · rw [(hu12_eq.2 h).2, hz32]
      have hz1_ne : z31 ≠ 0 := by simpa [swap12] using h
      have hz2_0 : z32 = 0 := by
        rcases lt_or_gt_of_ne hz1_ne with h1 | h1 <;> nlinarith [sq_nonneg z32]
      simp [hz2_0]
    · rw [(hu12_eq.1 h).2, hz31]
      have hz1_0 : z31 = 0 := by simpa [swap12] using h
      simp [hz1_0]
  exact covol7_finish_v4 b b5 hb b5_li hb5_span hb5_det hu1_norm hu2_norm hu3_norm hu12_0 hu31_1
    hu32_0

/-- Exclude `Δ = 3` (`A₂` sublattice with projected squared norm `14/3`) in `covol7_basis_exists`. -/
private lemma covol7_excl_delta3 (b : Fin 4 → E4) (hb : EvenIntegralBasis b)
    (v₁ v₂ v₃ e₃ : E4)
    (hv1_mem : v₁ ∈ latticeSpan b) (hv2_mem : v₂ ∈ latticeSpan b) (hv3_mem : v₃ ∈ latticeSpan b)
    (hv1_norm : ‖v₁‖ ^ 2 = 2) (hv2_norm : ‖v₂‖ ^ 2 = 2) (hv21_1 : ⟪v₂, v₁⟫_ℝ = 1)
    (he3_v1 : ⟪e₃, v₁⟫_ℝ = 0) (he3_v2 : ⟪e₃, v₂⟫_ℝ = 0)
    (he3_span : ∃ a0 a1 : ℝ, v₃ - e₃ = a0 • v₁ + a1 • v₂)
    (he3_norm : ‖e₃‖ ^ 2 = 14 / 3) : False := by
  let u0 : E4 := v₁
  let u1 : E4 := -v₂
  have hu01 : ⟪u0, u1⟫_ℝ = -1 := by
    dsimp only [u0, u1]; rw [inner_neg_right, real_inner_comm, hv21_1]
  have hu1_norm : ‖u1‖ ^ 2 = 2 := by dsimp only [u1]; rw [norm_neg, hv2_norm]
  let α : ℝ := (2 * ⟪v₃, u0⟫_ℝ + ⟪v₃, u1⟫_ℝ) / 3
  let β : ℝ := (⟪v₃, u0⟫_ℝ + 2 * ⟪v₃, u1⟫_ℝ) / 3
  obtain ⟨n0, n1, hn01⟩ := qTri_covering_radius α β
  let v3' : E4 := v₃ - (n0 : ℝ) • u0 - (n1 : ℝ) • u1
  have hv3'_mem : v3' ∈ latticeSpan b := by
    have hu1_m : u1 ∈ latticeSpan b := by
      have := latticeSpan_smul_int (-1) hv2_mem; simpa [u1] using this
    exact latticeSpan_sub (latticeSpan_sub hv3_mem (latticeSpan_smul_int n0 hv1_mem))
      (latticeSpan_smul_int n1 hu1_m)
  have he3_eq_sub : e₃ = v₃ - (α • u0 + β • u1) := by
    have hdiff_orth0 : ⟪v₃ - (α • u0 + β • u1) - e₃, u0⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_sub_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm u0 u1, hu01, he3_v1]
      dsimp only [u0, α, β]; rw [hv1_norm]; ring
    have hdiff_orth1 : ⟪v₃ - (α • u0 + β • u1) - e₃, u1⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_sub_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu1_norm, hu01]
      have : ⟪e₃, u1⟫_ℝ = 0 := by dsimp only [u1]; rw [inner_neg_right, he3_v2, neg_zero]
      rw [this]; dsimp only [α, β]; ring
    obtain ⟨a0, a1, ha01⟩ := he3_span
    have hdiff_span : v₃ - (α • u0 + β • u1) - e₃ = (a0 - α) • u0 + (-a1 - β) • u1 := by
      have h1 : v₃ - e₃ = a0 • u0 + (-a1) • u1 := by dsimp only [u0, u1]; rw [ha01]; module
      calc v₃ - (α • u0 + β • u1) - e₃ = (v₃ - e₃) - (α • u0 + β • u1) := by abel
        _ = (a0 • u0 + (-a1) • u1) - (α • u0 + β • u1) := by rw [h1]
        _ = (a0 - α) • u0 + (-a1 - β) • u1 := by module
    have hnorm0 : ⟪v₃ - (α • u0 + β • u1) - e₃, v₃ - (α • u0 + β • u1) - e₃⟫_ℝ = 0 := by
      nth_rw 2 [hdiff_span]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hdiff_orth0, hdiff_orth1]; ring
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp hnorm0)).symm
  let d_par : E4 := (α - (n0 : ℝ)) • u0 + (β - (n1 : ℝ)) • u1
  have hv3'_eq : v3' = d_par + e₃ := by dsimp only [v3', d_par]; rw [he3_eq_sub]; module
  have hd_orth : ⟪d_par, e₃⟫_ℝ = 0 := by
    dsimp only [d_par, u0, u1]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_neg_left,
      real_inner_comm e₃ v₁, real_inner_comm e₃ v₂, he3_v1, he3_v2]
    ring
  have hd_norm : ‖d_par‖ ^ 2 ≤ 2 / 3 := by
    have h1 : ‖d_par‖ ^ 2 = 2 * qTri (α - (n0 : ℝ)) (β - (n1 : ℝ)) := by
      dsimp only [d_par]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u0 u1,
        hu1_norm, hu01]
      dsimp only [u0]; rw [hv1_norm]; unfold qTri; ring
    rw [h1]; linarith
  have hv3'_norm : ‖v3'‖ ^ 2 = ‖d_par‖ ^ 2 + ‖e₃‖ ^ 2 := by
    rw [hv3'_eq, norm_add_sq_of_inner_zero hd_orth]
  obtain ⟨k3, hk3⟩ := even_norm_sq_of_mem hb hv3'_mem
  have hlo : (7 : ℝ) ≤ 3 * (k3 : ℝ) := by linarith [sq_nonneg ‖d_par‖]
  have hhi : 3 * (k3 : ℝ) ≤ 8 := by linarith
  have hloZ : 7 ≤ 3 * k3 := by exact_mod_cast hlo
  have hhiZ : 3 * k3 ≤ 8 := by exact_mod_cast hhi
  omega

/-- Steps 1–2 of `covol7_basis_exists`: finds a `ℤ`-basis `b3` of `M` whose first vector is a
root (`‖v₁‖² = 2`), whose second vector minimizes `‖orthProj v₂ v₁‖²` among all lattice vectors
not parallel to `v₁`, and classifies `Δ = 2 ‖orthProj v₂ v₁‖² ∈ {3, 4, 7}`. -/
private lemma covol7_step12
    (hG : G_LatticeMinBounds)
    (b : Fin 4 → E4) (hb : EvenIntegralBasis b) (hdet : (gramMatrix b).det = 49) :
    ∃ b3 : Fin 4 → E4, LinearIndependent ℝ b3 ∧ latticeSpan b3 = latticeSpan b ∧
      (gramMatrix b3).det = 49 ∧ ‖b3 0‖ ^ 2 = 2 ∧
      (∀ w ∈ latticeSpan b, orthProj w (b3 0) ≠ 0 →
        ‖orthProj (b3 1) (b3 0)‖ ^ 2 ≤ ‖orthProj w (b3 0)‖ ^ 2) ∧
      ((2 * ‖orthProj (b3 1) (b3 0)‖ ^ 2 = 3 ∧ ‖b3 1‖ ^ 2 = 2 ∧ ⟪b3 1, b3 0⟫_ℝ = 1) ∨
       (2 * ‖orthProj (b3 1) (b3 0)‖ ^ 2 = 4 ∧ ‖b3 1‖ ^ 2 = 2 ∧ ⟪b3 1, b3 0⟫_ℝ = 0) ∨
       (2 * ‖orthProj (b3 1) (b3 0)‖ ^ 2 = 7 ∧ ‖b3 1‖ ^ 2 = 4 ∧ ⟪b3 1, b3 0⟫_ℝ = 1)) := by
  obtain ⟨c0, hc0_ne, hc0_bd⟩ := hG.2.2.1 b hb.1
  let v₁ : E4 := latticeShift b c0
  have hv1_norm : ‖v₁‖ ^ 2 = 2 := by
    have hv_ne : v₁ ≠ 0 := by
      intro h0; apply hc0_ne; ext i
      have := Fintype.linearIndependent_iff.mp hb.1 (fun j => (c0 j : ℝ)) h0 i
      exact_mod_cast this
    have hv_pos : 0 < ‖v₁‖ ^ 2 := by positivity
    obtain ⟨k, hk⟩ := even_norm_sq_of_mem hb ⟨c0, rfl⟩
    have hk_ge1 : 1 ≤ k := by
      by_contra hle; push Not at hle
      have : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
      linarith
    have hk_lt2 : k < 2 := by
      by_contra hge; push Not at hge
      have h4 : (4 : ℝ) ≤ ‖v₁‖ ^ 2 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
        linarith
      rw [hdet] at hc0_bd
      change (‖v₁‖ ^ 2) ^ 4 ≤ 4 * 49 at hc0_bd
      have h16 : (16 : ℝ) ≤ (‖v₁‖ ^ 2) ^ 2 := by nlinarith
      have h256 : (256 : ℝ) ≤ ((‖v₁‖ ^ 2) ^ 2) ^ 2 := by nlinarith
      have hpow : ((‖v₁‖ ^ 2) ^ 2) ^ 2 = (‖v₁‖ ^ 2) ^ 4 := by ring
      linarith
    have hk1 : k = 1 := by omega
    rw [hk, hk1]; norm_num
  have hv1_ne : v₁ ≠ 0 := by intro h0; rw [h0, norm_zero] at hv1_norm; norm_num at hv1_norm
  have hprim0 : Nat.gcd (Nat.gcd (Int.gcd (c0 0) (c0 1)) (c0 2).natAbs) (c0 3).natAbs = 1 := by
    let g := Nat.gcd (Nat.gcd (Int.gcd (c0 0) (c0 1)) (c0 2).natAbs) (c0 3).natAbs
    have hg_pos : 0 < g := by
      by_contra h0; push Not at h0
      have hg0 : g = 0 := by omega
      have h012 := (Nat.gcd_eq_zero_iff.mp hg0).1
      have h01 := (Nat.gcd_eq_zero_iff.mp h012).1
      apply hc0_ne; ext i; fin_cases i
      · exact Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h01).1
      · exact Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h01).2
      · exact Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h012).2
      · exact Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg0).2
    by_contra hne1
    have hg2 : 2 ≤ g := by omega
    obtain ⟨q, hq⟩ := div_gcd4 c0
    let w : E4 := latticeShift b q
    have hv1_eq : v₁ = (g : ℝ) • w := by
      dsimp only [v₁, w]; unfold latticeShift
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [hq i]; push_cast; rw [smul_smul]
    have hw_ne : w ≠ 0 := by intro h0; rw [h0, smul_zero] at hv1_eq; exact hv1_ne hv1_eq
    obtain ⟨kw, hkw⟩ := even_norm_sq_of_mem hb ⟨q, rfl⟩
    have hw_pos : 0 < ‖w‖ ^ 2 := by positivity
    have hw_ge2 : 2 ≤ ‖w‖ ^ 2 := by
      have : 1 ≤ kw := by
        by_contra hle; push Not at hle
        have : (kw : ℝ) ≤ 0 := by exact_mod_cast (show kw ≤ 0 by omega)
        linarith
      have : (1 : ℝ) ≤ (kw : ℝ) := by exact_mod_cast this
      linarith
    rw [hv1_eq, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)] at hv1_norm
    have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
    have hgsq : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
    nlinarith
  obtain ⟨U1, hU1_det, hU1_col⟩ := extend_sl4 c0 hprim0
  obtain ⟨b1_li, b1_span, b1_det⟩ := change_basis_unimodular b hb.1 U1 (Or.inl hU1_det)
  let b1 : Fin 4 → E4 := basisChange b U1
  have hb1_0 : b1 0 = v₁ := by
    dsimp only [b1, basisChange, v₁]; unfold latticeShift
    refine Finset.sum_congr rfl fun i _ => by rw [hU1_col i]
  let p₁ : E4 → E4 := fun x => orthProj x v₁
  have hp1_eq : ∀ x : E4, p₁ x = x - (⟪x, v₁⟫_ℝ / 2) • v₁ := fun x => by
    dsimp only [p₁, orthProj]; rw [hv1_norm]
  have hp1_add : ∀ x y : E4, p₁ (x + y) = p₁ x + p₁ y := fun x y => by
    rw [hp1_eq, hp1_eq, hp1_eq, inner_add_left]; module
  have hp1_smul : ∀ (r : ℝ) (x : E4), p₁ (r • x) = r • p₁ x := fun r x => by
    rw [hp1_eq, hp1_eq, real_inner_smul_left]; module
  have hp1_v1 : p₁ v₁ = 0 := by
    rw [hp1_eq, real_inner_self_eq_norm_sq, hv1_norm]; norm_num
  let q₁ : Fin 3 → E4 := fun j => p₁ (b1 j.succ)
  have hq1_li : LinearIndependent ℝ q₁ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let α : ℝ := -(∑ j : Fin 3, c j * (⟪b1 j.succ, v₁⟫_ℝ / 2))
    have hlin : α • b1 0 + ∑ j : Fin 3, c j • b1 j.succ = 0 := by
      rw [hb1_0, ← hc]; dsimp only [q₁, α]
      simp_rw [hp1_eq, smul_sub, smul_smul, Finset.sum_sub_distrib, neg_smul, Finset.sum_smul]
      abel
    have hlin' : α • b1 0 + c 0 • b1 1 + c 1 • b1 2 + c 2 • b1 3 = 0 := by
      rw [Fin.sum_univ_three] at hlin; rw [← hlin]; abel
    have h0 := Fintype.linearIndependent_iff.mp b1_li ![α, c 0, c 1, c 2]
      (by rw [Fin.sum_univ_four]; exact hlin')
    intro j; fin_cases j
    · exact h0 1
    · exact h0 2
    · exact h0 3
  have hq1_det : (gramMatrix q₁).det = 49 / 2 := by
    have heq : b1 = ![v₁, b1 1, b1 2, b1 3] := funext fun i => by
      fin_cases i; exact hb1_0; rfl; rfl; rfl
    have h4 := det_proj_4 v₁ (b1 1) (b1 2) (b1 3) hv1_ne
    rw [hv1_norm, ← heq, b1_det, hdet] at h4
    have hq_eq : ![orthProj (b1 1) v₁, orthProj (b1 2) v₁, orthProj (b1 3) v₁] = q₁ :=
      funext fun j => by fin_cases j <;> rfl
    rw [hq_eq] at h4; linarith
  obtain ⟨c1, hc1_ne, hc1_prim, hc1_min⟩ := exists_shortest_nonzero_3 q₁ hq1_li
  obtain ⟨c1H, hc1H_ne, hc1H_bd⟩ := hG.2.1 q₁ hq1_li
  obtain ⟨U3, hU3_det, hU3_col⟩ := extend_sl3 c1 hc1_prim
  let U2 : Matrix (Fin 4) (Fin 4) ℤ :=
    !![1, 0,      0,      0;
       0, U3 0 0, U3 0 1, U3 0 2;
       0, U3 1 0, U3 1 1, U3 1 2;
       0, U3 2 0, U3 2 1, U3 2 2]
  have hU2_det : U2.det = 1 := by
    rw [det4_of_col0 U2 rfl rfl rfl]
    have hsub : U2.submatrix Fin.succ Fin.succ = U3 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hsub, hU3_det]; rfl
  obtain ⟨b2_li, b2_span_1, b2_det_1⟩ := change_basis_unimodular b1 b1_li U2 (Or.inl hU2_det)
  let b2 : Fin 4 → E4 := basisChange b1 U2
  have hb2_span : latticeSpan b2 = latticeSpan b := b2_span_1.trans b1_span
  have hb2_det : (gramMatrix b2).det = 49 := b2_det_1.trans (b1_det.trans hdet)
  have hb2_0 : b2 0 = v₁ := by dsimp only [b2, basisChange, U2]; simp [Fin.sum_univ_four, hb1_0]
  let m1 : ℤ := round (⟪b2 1, v₁⟫_ℝ / 2)
  let v₂_raw : E4 := b2 1 - (m1 : ℝ) • v₁
  have hv2_raw_in_le : |⟪v₂_raw, v₁⟫_ℝ| ≤ 1 := by
    have h1 : ⟪v₂_raw, v₁⟫_ℝ = 2 * (⟪b2 1, v₁⟫_ℝ / 2 - (m1 : ℝ)) := by
      dsimp only [v₂_raw]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hv1_norm]; ring
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hfrac : |⟪b2 1, v₁⟫_ℝ / 2 - (m1 : ℝ)| ≤ 1 / 2 := abs_sub_round (⟪b2 1, v₁⟫_ℝ / 2)
    linarith
  let sgn2 : ℤ := if 0 ≤ ⟪v₂_raw, v₁⟫_ℝ then 1 else -1
  let U2s : Matrix (Fin 4) (Fin 4) ℤ :=
    !![1, -(sgn2 * m1), 0, 0;
       0,         sgn2, 0, 0;
       0,            0, 1, 0;
       0,            0, 0, 1]
  have hU2s_det : U2s.det = 1 ∨ U2s.det = -1 := by
    rw [det4_col1_sgn sgn2 (-(sgn2 * m1))]
    dsimp only [sgn2]; split_ifs <;> simp
  obtain ⟨b3_li, b3_span_2, b3_det_2⟩ := change_basis_unimodular b2 b2_li U2s hU2s_det
  let b3 : Fin 4 → E4 := basisChange b2 U2s
  have hb3_span : latticeSpan b3 = latticeSpan b := b3_span_2.trans hb2_span
  have hb3_det : (gramMatrix b3).det = 49 := b3_det_2.trans hb2_det
  have hb3_0 : b3 0 = v₁ := by dsimp only [b3, basisChange, U2s]; simp [Fin.sum_univ_four, hb2_0]
  let v₂ : E4 := b3 1
  have hv2_eq : v₂ = (sgn2 : ℝ) • v₂_raw := by
    dsimp only [v₂, b3, basisChange, U2s, v₂_raw]
    simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Int.cast_zero, zero_smul, add_zero, Int.cast_neg, Int.cast_mul, hb2_0,
      smul_sub, smul_smul]
    module
  have hv21_cases : ⟪v₂, v₁⟫_ℝ = 0 ∨ ⟪v₂, v₁⟫_ℝ = 1 := by
    obtain ⟨m, hm⟩ := int_inner_of_mem hb (hb3_span ▸ mem_latticeSpan_basis b3 1)
      (hb3_span ▸ (hb3_0 ▸ mem_latticeSpan_basis b3 0))
    have hnn : 0 ≤ ⟪v₂, v₁⟫_ℝ := by
      rw [hv2_eq, real_inner_smul_left]; dsimp only [sgn2]; split_ifs with h
      · simp; exact h
      · push Not at h; simp; linarith
    have hle1 : ⟪v₂, v₁⟫_ℝ ≤ 1 := by
      rw [hv2_eq, real_inner_smul_left]
      have h1 := abs_le.mp hv2_raw_in_le
      dsimp only [sgn2]; split_ifs <;> (push_cast; linarith)
    have hm_nn : 0 ≤ m := by exact_mod_cast (show (0 : ℝ) ≤ (m : ℝ) by linarith)
    have hm_le1 : m ≤ 1 := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith)
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> [left; right] <;> simpa using hm
  let e₂ : E4 := p₁ v₂
  have he2_norm_eq : ‖e₂‖ ^ 2 = ‖∑ j : Fin 3, (c1 j : ℝ) • q₁ j‖ ^ 2 := by
    have hb2_1 : b2 1 = ∑ j : Fin 3, (c1 j : ℝ) • b1 j.succ := by
      dsimp only [b2, basisChange, U2]; simp only [Fin.sum_univ_four, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_zero, zero_smul, zero_add, hU3_col 0, hU3_col 1, hU3_col 2]
      rfl
    have hp1_b2_1 : p₁ (b2 1) = ∑ j : Fin 3, (c1 j : ℝ) • q₁ j := by
      rw [hb2_1]; simp only [Fin.sum_univ_three, hp1_add, hp1_smul]; rfl
    have he2_eq : e₂ = (sgn2 : ℝ) • p₁ (b2 1) := by
      dsimp only [e₂]; rw [hv2_eq, hp1_smul]
      have : p₁ v₂_raw = p₁ (b2 1) := by
        dsimp only [v₂_raw]
        rw [sub_eq_add_neg, hp1_add, ← neg_smul, hp1_smul, hp1_v1, smul_zero, add_zero]
      rw [this]
    rw [he2_eq, hp1_b2_1, norm_smul, mul_pow]
    dsimp only [sgn2]; split_ifs <;> simp
  let b₀ : ℝ := ‖e₂‖ ^ 2
  have hb0_pos : 0 < b₀ := by
    have he2_ne : e₂ ≠ 0 := by
      intro h0
      have h1 : ‖∑ j : Fin 3, (c1 j : ℝ) • q₁ j‖ ^ 2 = 0 := by
        rw [← he2_norm_eq, h0, norm_zero, zero_pow (by norm_num)]
      have h2 : ∑ j : Fin 3, (c1 j : ℝ) • q₁ j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
      apply hc1_ne; ext j
      have := Fintype.linearIndependent_iff.mp hq1_li (fun k => (c1 k : ℝ)) h2 j
      exact_mod_cast this
    dsimp only [b₀]; positivity
  have hb0_cube : b₀ ^ 3 ≤ 49 := by
    dsimp only [b₀]; rw [he2_norm_eq]
    have h1 := hc1_min c1H hc1H_ne
    rw [hq1_det] at hc1H_bd
    have hnn : 0 ≤ ‖∑ j : Fin 3, (c1 j : ℝ) • q₁ j‖ ^ 2 := sq_nonneg _
    have hsq : (‖∑ j : Fin 3, (c1 j : ℝ) • q₁ j‖ ^ 2) ^ 2 ≤
        (‖∑ j : Fin 3, (c1H j : ℝ) • q₁ j‖ ^ 2) ^ 2 := by nlinarith
    nlinarith
  have hv2_norm_decomp : ‖v₂‖ ^ 2 = b₀ + ⟪v₂, v₁⟫_ℝ ^ 2 / 2 := by
    dsimp only [b₀, e₂]; rw [hp1_eq]
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sub_left,
      inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right]
    simp only [real_inner_self_eq_norm_sq, hv1_norm, real_inner_comm v₂ v₁]
    ring
  have hv2_norm_cases : ‖v₂‖ ^ 2 = 2 ∨ ‖v₂‖ ^ 2 = 4 := by
    obtain ⟨k, hk⟩ := even_norm_sq_of_mem hb (hb3_span ▸ mem_latticeSpan_basis b3 1)
    have hpos : 0 < ‖v₂‖ ^ 2 := by linarith [sq_nonneg ⟪v₂, v₁⟫_ℝ]
    have hk_ge1 : 1 ≤ k := by
      by_contra hle; push Not at hle
      have : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
      linarith
    have hb0_lt4 : b₀ < 4 := by
      by_contra hge; push Not at hge
      have : 16 ≤ b₀ ^ 2 := by nlinarith
      nlinarith
    have hin_le1 : ⟪v₂, v₁⟫_ℝ ^ 2 ≤ 1 := by rcases hv21_cases with h | h <;> rw [h] <;> norm_num
    have hk_le2 : k ≤ 2 := by
      by_contra hgt; push Not at hgt
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
      linarith
    have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl <;> [left; right] <;> (rw [hk]; norm_num)
  have hDelta_cases : (2 * b₀ = 3 ∧ ‖v₂‖ ^ 2 = 2 ∧ ⟪v₂, v₁⟫_ℝ = 1) ∨
      (2 * b₀ = 4 ∧ ‖v₂‖ ^ 2 = 2 ∧ ⟪v₂, v₁⟫_ℝ = 0) ∨
      (2 * b₀ = 7 ∧ ‖v₂‖ ^ 2 = 4 ∧ ⟪v₂, v₁⟫_ℝ = 1) := by
    rcases hv2_norm_cases with h2 | h4 <;> rcases hv21_cases with h0 | h1
    · rw [h2, h0] at hv2_norm_decomp; norm_num at hv2_norm_decomp
      right; left; exact ⟨by linarith, h2, h0⟩
    · rw [h2, h1] at hv2_norm_decomp; norm_num at hv2_norm_decomp
      left; exact ⟨by linarith, h2, h1⟩
    · exfalso; rw [h4, h0] at hv2_norm_decomp; norm_num at hv2_norm_decomp
      have : b₀ = 4 := by linarith
      rw [this] at hb0_cube; norm_num at hb0_cube
    · rw [h4, h1] at hv2_norm_decomp; norm_num at hv2_norm_decomp
      right; right; exact ⟨by linarith, h4, h1⟩
  have hmin_proj : ∀ w ∈ latticeSpan b, orthProj w v₁ ≠ 0 →
      ‖e₂‖ ^ 2 ≤ ‖orthProj w v₁‖ ^ 2 := by
    intro w hw hne
    have hw1 : w ∈ latticeSpan b1 := b1_span.symm ▸ hw
    obtain ⟨nw, rfl⟩ := hw1
    let cw : Fin 3 → ℤ := fun j => nw j.succ
    have hp1w_eq : p₁ (latticeShift b1 nw) = ∑ j : Fin 3, (cw j : ℝ) • q₁ j := by
      unfold latticeShift
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, hp1_add, hp1_smul, hb1_0, hp1_v1,
        smul_zero, zero_add]
      rfl
    have hcw_ne : cw ≠ 0 := by
      intro h0; apply hne; change p₁ (latticeShift b1 nw) = 0
      rw [hp1w_eq, h0]; simp
    rw [he2_norm_eq]; change _ ≤ ‖p₁ (latticeShift b1 nw)‖ ^ 2
    rw [hp1w_eq]; exact hc1_min cw hcw_ne
  refine ⟨b3, b3_li, hb3_span, hb3_det, hb3_0.symm ▸ hv1_norm, ?_, ?_⟩
  · simpa only [hb3_0] using hmin_proj
  · simpa only [hb3_0] using hDelta_cases

/-- First half of `sec5_covol7_lattice` (applied to both `M` and `√7 M*`). -/
private lemma covol7_basis_exists
    (hG : G_LatticeMinBounds)
    (b : Fin 4 → E4) (hb : EvenIntegralBasis b) (hdet : (gramMatrix b).det = 49)
    (helem : ∀ w ∈ dualLattice b, (7 : ℝ) • w ∈ latticeSpan b) :
    ∃ bM : Fin 4 → E4, LinearIndependent ℝ bM ∧ latticeSpan bM = latticeSpan b ∧
      gramMatrix bM = !![2, 1, 0, 0; 1, 4, 0, 0; 0, 0, 2, 1; 0, 0, 1, 4] := by
  obtain ⟨b3, b3_li, hb3_span, hb3_det, hv1_norm, hmin_proj, hDelta_cases⟩ :=
    covol7_step12 hG b hb hdet
  let v₁ : E4 := b3 0
  let v₂ : E4 := b3 1
  have hv1_ne : v₁ ≠ 0 := by intro h0; dsimp only [v₁] at h0; rw [h0, norm_zero] at hv1_norm; norm_num at hv1_norm
  let p₁ : E4 → E4 := fun x => orthProj x v₁
  have hp1_eq : ∀ x : E4, p₁ x = x - (⟪x, v₁⟫_ℝ / 2) • v₁ := fun x => by
    dsimp only [p₁, orthProj]; rw [hv1_norm]
  have hp1_orth : ∀ x : E4, ⟪p₁ x, v₁⟫_ℝ = 0 := fun x => by
    rw [hp1_eq, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv1_norm]; ring
  have hp1_add : ∀ x y : E4, p₁ (x + y) = p₁ x + p₁ y := fun x y => by
    rw [hp1_eq, hp1_eq, hp1_eq, inner_add_left]; module
  have hp1_smul : ∀ (r : ℝ) (x : E4), p₁ (r • x) = r • p₁ x := fun r x => by
    rw [hp1_eq, hp1_eq, real_inner_smul_left]; module
  let e₂ : E4 := p₁ v₂
  let b₀ : ℝ := ‖e₂‖ ^ 2
  let Δ : ℝ := 2 * b₀
  have hDelta_pos : 0 < Δ := by
    rcases hDelta_cases with ⟨hD, _, _⟩ | ⟨hD, _, _⟩ | ⟨hD, _, _⟩ <;> dsimp only [Δ, b₀, e₂, p₁] <;> linarith
  have hb0_pos : 0 < b₀ := by dsimp only [Δ] at hDelta_pos; linarith
  have he2_ne : e₂ ≠ 0 := by
    intro h0; dsimp only [b₀] at hb0_pos; rw [h0, norm_zero] at hb0_pos; norm_num at hb0_pos
  -- Step 3: Project off span(v₁, v₂), find shortest nonzero projected vector e₃
  let p₂ : E4 → E4 := fun x => orthProj (p₁ x) e₂
  have hp2_eq : ∀ x : E4, p₂ x = p₁ x - (⟪p₁ x, e₂⟫_ℝ / b₀) • e₂ := fun _ => rfl
  have hp2_orth_v1 : ∀ x : E4, ⟪p₂ x, v₁⟫_ℝ = 0 := fun x => by
    rw [hp2_eq, inner_sub_left, real_inner_smul_left, hp1_orth x, hp1_orth v₂]; ring
  have hp2_orth_e2 : ∀ x : E4, ⟪p₂ x, e₂⟫_ℝ = 0 := fun x => by
    rw [hp2_eq, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    change ⟪p₁ x, e₂⟫_ℝ - ⟪p₁ x, e₂⟫_ℝ / b₀ * b₀ = 0
    field_simp [hb0_pos.ne']; ring
  have hp2_add : ∀ x y : E4, p₂ (x + y) = p₂ x + p₂ y := fun x y => by
    rw [hp2_eq, hp2_eq, hp2_eq, hp1_add, inner_add_left]; module
  have hp2_smul : ∀ (r : ℝ) (x : E4), p₂ (r • x) = r • p₂ x := fun r x => by
    rw [hp2_eq, hp2_eq, hp1_smul, real_inner_smul_left]; module
  let q₂ : Fin 2 → E4 := ![p₂ (b3 2), p₂ (b3 3)]
  have hq2_li : LinearIndependent ℝ q₂ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let x : E4 := c 0 • b3 2 + c 1 • b3 3
    have hp2x : p₂ x = 0 := by
      dsimp only [x]; rw [hp2_add, hp2_smul, hp2_smul]
      simpa [Fin.sum_univ_two, q₂] using hc
    let β : ℝ := ⟪p₁ x, e₂⟫_ℝ / b₀
    let α : ℝ := ⟪x, v₁⟫_ℝ / 2 - β * (⟪v₂, v₁⟫_ℝ / 2)
    have hlin : (-α) • b3 0 + (-β) • b3 1 + c 0 • b3 2 + c 1 • b3 3 = 0 := by
      have h1 : x - α • v₁ - β • v₂ = p₂ x := by
        rw [hp2_eq]; change x - α • v₁ - β • v₂ = p₁ x - β • e₂
        rw [hp1_eq x]; dsimp only [e₂]; rw [hp1_eq v₂]; dsimp only [α]; module
      rw [hp2x] at h1
      change (-α) • v₁ + (-β) • v₂ + c 0 • b3 2 + c 1 • b3 3 = 0
      dsimp only [x] at h1
      rw [← h1]; module
    have h0 := Fintype.linearIndependent_iff.mp b3_li ![-α, -β, c 0, c 1]
      (by rw [Fin.sum_univ_four]; simpa only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] using hlin)
    intro j; fin_cases j
    · exact h0 2
    · exact h0 3
  have hq2_det : (gramMatrix q₂).det = 49 / Δ := by
    have heq : b3 = ![v₁, v₂, b3 2, b3 3] := funext fun i => by fin_cases i <;> rfl
    have h4 := det_proj_4 v₁ v₂ (b3 2) (b3 3) hv1_ne
    rw [hv1_norm, ← heq, hb3_det] at h4
    have h3 := det_proj_3 e₂ (p₁ (b3 2)) (p₁ (b3 3)) he2_ne
    change 49 = 2 * (gramMatrix ![e₂, p₁ (b3 2), p₁ (b3 3)]).det at h4
    rw [h3] at h4
    change 49 = 2 * (b₀ * (gramMatrix q₂).det) at h4
    have : Δ * (gramMatrix q₂).det = 49 := by dsimp only [Δ]; linarith
    field_simp [hDelta_pos.ne']; linarith
  obtain ⟨c2, hc2_ne, hc2_prim, hc2_min⟩ := exists_shortest_nonzero_2 q₂ hq2_li
  obtain ⟨c2H, hc2H_ne, hc2H_bd⟩ := hG.1 q₂ hq2_li
  obtain ⟨U2', hU2'_det, hU2'_col⟩ := extend_sl2 c2 hc2_prim
  let U4 : Matrix (Fin 4) (Fin 4) ℤ :=
    !![1, 0, 0,       0;
       0, 1, 0,       0;
       0, 0, U2' 0 0, U2' 0 1;
       0, 0, U2' 1 0, U2' 1 1]
  have hU4_det : U4.det = 1 := (det4_block22 U2').trans hU2'_det
  obtain ⟨b4_li, b4_span_3, b4_det_3⟩ := change_basis_unimodular b3 b3_li U4 (Or.inl hU4_det)
  let b4 : Fin 4 → E4 := basisChange b3 U4
  have hb4_span : latticeSpan b4 = latticeSpan b := b4_span_3.trans hb3_span
  have hb4_det : (gramMatrix b4).det = 49 := b4_det_3.trans hb3_det
  have hb4_0 : b4 0 = v₁ := by dsimp only [b4, basisChange, U4]; simp [Fin.sum_univ_four, v₁]
  have hb4_1 : b4 1 = v₂ := by dsimp only [b4, basisChange, U4]; simp [Fin.sum_univ_four, v₂]
  let e₃ : E4 := p₂ (b4 2)
  let c₀ : ℝ := ‖e₃‖ ^ 2
  have he3_eq : e₃ = ∑ i : Fin 2, (c2 i : ℝ) • q₂ i := by
    have hb4_2 : b4 2 = (c2 0 : ℝ) • b3 2 + (c2 1 : ℝ) • b3 3 := by
      dsimp only [b4, basisChange, U4]; simp [Fin.sum_univ_four, hU2'_col 0, hU2'_col 1]
    dsimp only [e₃]; rw [hb4_2, hp2_add, hp2_smul, hp2_smul]
    simp [Fin.sum_univ_two, q₂]
  have hc0_pos : 0 < c₀ := by
    have he3_ne : e₃ ≠ 0 := by
      rw [he3_eq]; intro h0; apply hc2_ne; ext j
      have := Fintype.linearIndependent_iff.mp hq2_li (fun k => (c2 k : ℝ)) h0 j
      exact_mod_cast this
    dsimp only [c₀]; positivity
  have hc0_ub : 3 * c₀ ^ 2 ≤ 4 * (49 / Δ) := by
    have h1 := hc2_min c2H hc2H_ne
    rw [hq2_det] at hc2H_bd
    have hle : c₀ ≤ ‖∑ i : Fin 2, (c2H i : ℝ) • q₂ i‖ ^ 2 := by
      dsimp only [c₀]; rw [he3_eq]; exact h1
    nlinarith
  have hc0_lb : 3 * Δ / 8 ≤ c₀ := by
    let m2 : ℤ := round (⟪p₁ (b4 2), e₂⟫_ℝ / b₀)
    let w : E4 := b4 2 - (m2 : ℝ) • v₂
    have hw_mem : w ∈ latticeSpan b :=
      hb4_span ▸ latticeSpan_sub (mem_latticeSpan_basis b4 2)
        (latticeSpan_smul_int m2 (hb4_1 ▸ mem_latticeSpan_basis b4 1))
    have hp1w_ne : p₁ w ≠ 0 := by
      intro hp1w0
      have hp2w0 : p₂ w = 0 := by rw [hp2_eq, hp1w0, inner_zero_left]; simp
      have hp2w_eq : p₂ w = e₃ := by
        dsimp only [w, e₃]
        rw [sub_eq_add_neg, hp2_add, ← neg_smul, hp2_smul]
        have hp2v2 : p₂ v₂ = 0 := by
          rw [hp2_eq]; change e₂ - (⟪e₂, e₂⟫_ℝ / b₀) • e₂ = 0
          rw [real_inner_self_eq_norm_sq]
          change e₂ - (b₀ / b₀) • e₂ = 0
          rw [div_self hb0_pos.ne', one_smul, sub_self]
        rw [hp2v2, smul_zero, add_zero]
      rw [hp2w_eq] at hp2w0
      dsimp only [c₀] at hc0_pos; rw [hp2w0, norm_zero] at hc0_pos; norm_num at hc0_pos
    have hmin_w : b₀ ≤ ‖p₁ w‖ ^ 2 := hmin_proj w hw_mem hp1w_ne
    let t : ℝ := ⟪p₁ (b4 2), e₂⟫_ℝ / b₀ - (m2 : ℝ)
    have ht_le : |t| ≤ 1 / 2 := abs_sub_round (⟪p₁ (b4 2), e₂⟫_ℝ / b₀)
    have hp1w_decomp : p₁ w = t • e₂ + e₃ := by
      dsimp only [w, e₃, t]; rw [hp2_eq]
      rw [sub_eq_add_neg, hp1_add, ← neg_smul, hp1_smul]; dsimp only [e₂]; module
    have hp1w_norm : ‖p₁ w‖ ^ 2 = t ^ 2 * b₀ + c₀ := by
      have horth : ⟪t • e₂, e₃⟫_ℝ = 0 := by
        rw [real_inner_smul_left, real_inner_comm e₃ e₂, hp2_orth_e2 (b4 2), mul_zero]
      have h1 := norm_add_sq_of_inner_zero horth
      rw [← hp1w_decomp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
      exact h1
    have ht_sq : t ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs t, abs_nonneg t]
    dsimp only [Δ]; nlinarith
  -- Step 4: Triple Gram det Δ * c₀ = 14 * m, forcing Δ = 4 and c₀ = 7/2!
  have htriple_det : (gramMatrix ![v₁, v₂, b4 2]).det = Δ * c₀ := by
    have h3 := det_proj_3 v₁ v₂ (b4 2) hv1_ne
    rw [hv1_norm] at h3
    have h2 := det_proj_2 e₂ (p₁ (b4 2)) he2_ne
    change (gramMatrix ![v₁, v₂, b4 2]).det = 2 * (gramMatrix ![e₂, p₁ (b4 2)]).det at h3
    rw [h2] at h3
    change (gramMatrix ![v₁, v₂, b4 2]).det = 2 * (b₀ * c₀) at h3
    dsimp only [Δ]; linarith
  obtain ⟨m3, hm3⟩ := three_vec_gram_det_dvd b hb 7 (by exact ⟨3, by norm_num⟩)
    (by norm_num [hdet]) (by simpa using helem) ![v₁, v₂, b4 2] (fun r => by
      fin_cases r
      · exact hb4_span ▸ (hb4_0 ▸ mem_latticeSpan_basis b4 0)
      · exact hb4_span ▸ (hb4_1 ▸ mem_latticeSpan_basis b4 1)
      · exact hb4_span ▸ mem_latticeSpan_basis b4 2)
  rw [htriple_det] at hm3
  have hm3_eq : Δ * c₀ = 14 * (m3 : ℝ) := by push_cast at hm3; linarith
  have hm3_ge1 : 1 ≤ m3 := by
    have hpos : (0 : ℝ) < 14 * (m3 : ℝ) := by rw [← hm3_eq]; positivity
    by_contra hle; push Not at hle
    have : (m3 : ℝ) ≤ 0 := by exact_mod_cast (show m3 ≤ 0 by omega)
    linarith
  have hm3_ub : 3 * (m3 : ℝ) ^ 2 ≤ Δ := by
    have h1 : 3 * (Δ * c₀) ^ 2 ≤ 196 * Δ := by
      have hmul := mul_le_mul_of_nonneg_left hc0_ub (sq_nonneg Δ)
      have hne : Δ ≠ 0 := hDelta_pos.ne'
      have h2 : Δ ^ 2 * (4 * (49 / Δ)) = 196 * Δ := by field_simp [hne]; ring
      nlinarith
    rw [hm3_eq] at h1; linarith
  have hDelta4 : Δ = 4 ∧ ‖v₂‖ ^ 2 = 2 ∧ ⟪v₂, v₁⟫_ℝ = 0 ∧ c₀ = 7 / 2 := by
    rcases hDelta_cases with ⟨hD, hv2_2, hv21_1⟩ | ⟨hD, hv2_2, hv21_0⟩ | ⟨hD, hv2_4, hv21_1⟩
    · -- Δ = 3: m3 = 1, c₀ = 14/3 -> excluded by covol7_excl_delta3!
      exfalso
      change Δ = 3 at hD
      have hm1 : m3 = 1 := by
        have hlt : (m3 : ℝ) < 2 := by nlinarith
        have : m3 < 2 := by exact_mod_cast hlt
        omega
      have hc14 : ‖e₃‖ ^ 2 = 14 / 3 := by
        dsimp only [c₀] at hm3_eq; rw [hD, hm1] at hm3_eq; norm_num at hm3_eq; linarith
      have he3_v2 : ⟪e₃, v₂⟫_ℝ = 0 := by
        have hv2_dec : v₂ = e₂ + (1 / 2 : ℝ) • v₁ := by
          dsimp only [e₂]; rw [hp1_eq, hv21_1]; module
        rw [hv2_dec, inner_add_right, real_inner_smul_right, hp2_orth_e2 (b4 2),
          hp2_orth_v1 (b4 2)]; ring
      have he3_span : ∃ a0 a1 : ℝ, b4 2 - e₃ = a0 • v₁ + a1 • v₂ := by
        let a1' : ℝ := ⟪p₁ (b4 2), e₂⟫_ℝ / b₀
        refine ⟨⟪b4 2, v₁⟫_ℝ / 2 - a1' / 2, a1', ?_⟩
        have he2_dec : e₂ = v₂ - (1 / 2 : ℝ) • v₁ := by dsimp only [e₂]; rw [hp1_eq, hv21_1]
        dsimp only [e₃]; rw [hp2_eq]
        change b4 2 - (p₁ (b4 2) - a1' • e₂) = _
        rw [hp1_eq, he2_dec]; module
      exact covol7_excl_delta3 b hb v₁ v₂ (b4 2) e₃
        (hb4_span ▸ (hb4_0 ▸ mem_latticeSpan_basis b4 0))
        (hb4_span ▸ (hb4_1 ▸ mem_latticeSpan_basis b4 1))
        (hb4_span ▸ mem_latticeSpan_basis b4 2)
        hv1_norm hv2_2 hv21_1 (hp2_orth_v1 (b4 2)) he3_v2 he3_span hc14
    · -- Δ = 4: m3 = 1, c₀ = 7/2!
      change Δ = 4 at hD
      have hm1 : m3 = 1 := by
        have hlt : (m3 : ℝ) < 2 := by nlinarith
        have : m3 < 2 := by exact_mod_cast hlt
        omega
      have hc72 : c₀ = 7 / 2 := by rw [hD, hm1] at hm3_eq; norm_num at hm3_eq; linarith
      exact ⟨hD, hv2_2, hv21_0, hc72⟩
    · -- Δ = 7: m3 = 1, lower bound 3*49/8 ≤ 2 -> 147 ≤ 112 false!
      exfalso
      change Δ = 7 at hD
      have hm1 : m3 = 1 := by
        have hlt : (m3 : ℝ) < 2 := by nlinarith
        have : m3 < 2 := by exact_mod_cast hlt
        omega
      rw [hD, hm1] at hm3_eq
      rw [hD] at hc0_lb
      norm_num at hm3_eq hc0_lb
      linarith
  obtain ⟨hD4, hv2_norm, hv21_0, hc72⟩ := hDelta4
  have hb0_2 : b₀ = 2 := by dsimp only [Δ] at hD4; linarith
  have he2_eq_v2 : e₂ = v₂ := by dsimp only [e₂]; rw [hp1_eq, hv21_0]; simp
  have he3_eq_proj : e₃ = b4 2 - (⟪b4 2, b4 0⟫_ℝ / 2) • b4 0 - (⟪b4 2, b4 1⟫_ℝ / 2) • b4 1 := by
    dsimp only [e₃]; rw [hp2_eq, hp1_eq, he2_eq_v2, hb0_2, hb4_0, hb4_1]
    have h1 : ⟪b4 2 - (⟪b4 2, v₁⟫_ℝ / 2) • v₁, v₂⟫_ℝ = ⟪b4 2, v₂⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_comm v₂ v₁, hv21_0]; ring
    rw [h1]
  have hc72' : ‖b4 2 - (⟪b4 2, b4 0⟫_ℝ / 2) • b4 0 - (⟪b4 2, b4 1⟫_ℝ / 2) • b4 1‖ ^ 2 = 7 / 2 := by
    rw [← he3_eq_proj]; exact hc72
  exact covol7_finish_basis b b4 hb b4_li hb4_span hb4_det (hb4_0.symm ▸ hv1_norm)
    (hb4_1.symm ▸ hv2_norm) (by rw [hb4_0, hb4_1]; exact hv21_0) hc72'

/-- **§5 Two binary forms at seven:** Both `M` and `√7 M*` are isometric to `B ⊕ B`
with `B = [[2,1],[1,4]]`. -/
theorem sec5_covol7_lattice
    (hG : G_LatticeMinBounds)
    (b : Fin 4 → E4) (hb : EvenIntegralBasis b) (hdet : (gramMatrix b).det = 49)
    (helem : ∀ w ∈ dualLattice b, (7 : ℝ) • w ∈ latticeSpan b) :
    (∃ bM : Fin 4 → E4, LinearIndependent ℝ bM ∧ latticeSpan bM = latticeSpan b ∧
      gramMatrix bM = !![2, 1, 0, 0; 1, 4, 0, 0; 0, 0, 2, 1; 0, 0, 1, 4]) ∧
    (∃ bH : Fin 4 → E4, LinearIndependent ℝ bH ∧
      latticeSpan bH = {v | ∃ w ∈ dualLattice b, v = Real.sqrt 7 • w} ∧
      gramMatrix bH = !![2, 1, 0, 0; 1, 4, 0, 0; 0, 0, 2, 1; 0, 0, 1, 4]) := by
  refine ⟨covol7_basis_exists hG b hb hdet helem, ?_⟩
  let bH0 : Fin 4 → E4 := scaledDualBasis b hb.1 7
  obtain ⟨hbH0, hdetH0, helemH0, hspanH0⟩ :=
    rescaled_dual_basis b hb 7 (by norm_num) (by exact ⟨3, by norm_num⟩)
      (by norm_num [hdet]) (by simpa using helem)
  obtain ⟨bH, hbH_li, hbH_span, hbH_gram⟩ :=
    covol7_basis_exists hG bH0 hbH0 (by rw [hdetH0]; norm_num) (by simpa using helemH0)
  have hspan7 : latticeSpan bH0 = {v | ∃ w ∈ dualLattice b, v = Real.sqrt 7 • w} := by
    simpa using hspanH0
  exact ⟨bH, hbH_li, hbH_span.trans hspan7, hbH_gram⟩

/-! ## Section 7: Proof of `sec5_covol7_excluded` -/

private def q7 (t s : ℝ) : ℝ := 2 * t ^ 2 + 2 * t * s + 4 * s ^ 2
private def Q7Le (t s c : ℝ) : Prop := ∃ i j : ℤ, q7 (t - (i : ℝ)) (s - (j : ℝ)) ≤ c
private def Q7Lt (t s c : ℝ) : Prop := ∃ i j : ℤ, q7 (t - (i : ℝ)) (s - (j : ℝ)) < c

private lemma q7_sq (t s : ℝ) : q7 t s = 2 * (t + s / 2) ^ 2 + (7 / 2) * s ^ 2 := by
  unfold q7; ring

/-- Circumradius bound for `q7`: `∀ t s, Q7Le t s (8 / 7)`. -/
private lemma q7_cover (t s : ℝ) : Q7Le t s (8 / 7) := by
  let q7m : ℝ → ℝ → ℝ := fun x y => 2 * x ^ 2 - 2 * x * y + 4 * y ^ 2
  have hq7m_nn : ∀ x y : ℝ, 0 ≤ q7m x y := fun x y => by
    dsimp only [q7m]
    have : 2 * x ^ 2 - 2 * x * y + 4 * y ^ 2 = 2 * (x - y / 2) ^ 2 + (7 / 2) * y ^ 2 := by ring
    rw [this]; positivity
  have htri : ∀ x y : ℝ, 0 ≤ y → y ≤ x → x ≤ 1 →
      q7m x y ≤ 8 / 7 ∨ q7m (x - 1) y ≤ 8 / 7 ∨ q7m (x - 1) (y - 1) ≤ 8 / 7 := by
    intro x y hy hyx hx1
    by_contra hnot; push Not at hnot
    obtain ⟨hA, hB, hC⟩ := hnot
    have hident : (1 - x) * q7m x y + (x - y) * q7m (x - 1) y + y * q7m (x - 1) (y - 1) =
        8 / 7 - q7m (x - 5 / 7) (y - 3 / 7) := by
      dsimp only [q7m]; ring
    have hle : (1 - x) * q7m x y + (x - y) * q7m (x - 1) y + y * q7m (x - 1) (y - 1) ≤ 8 / 7 := by
      linarith [hident, hq7m_nn (x - 5 / 7) (y - 3 / 7)]
    have hgt : 8 / 7 < (1 - x) * q7m x y + (x - y) * q7m (x - 1) y + y * q7m (x - 1) (y - 1) := by
      by_cases h10 : 0 < 1 - x
      · nlinarith
      · by_cases h20 : 0 < x - y
        · nlinarith
        · have hy_pos : 0 < y := by linarith
          nlinarith
    linarith
  have hrel : ∀ u v : ℝ, q7 (u - v) v = q7m u v := fun u v => by unfold q7; dsimp only [q7m]; ring
  let t' : ℝ := t + s
  let a0 : ℤ := ⌊t'⌋; let b0 : ℤ := ⌊s⌋
  let x : ℝ := t' - (a0 : ℝ); let y : ℝ := s - (b0 : ℝ)
  have hx0 : 0 ≤ x := sub_nonneg.mpr (Int.floor_le t')
  have hx1 : x ≤ 1 := sub_le_iff_le_add'.mpr (Int.lt_floor_add_one t').le
  have hy0 : 0 ≤ y := sub_nonneg.mpr (Int.floor_le s)
  have hy1 : y ≤ 1 := sub_le_iff_le_add'.mpr (Int.lt_floor_add_one s).le
  have hex_m : ∃ i' j : ℤ, q7m (t' - (i' : ℝ)) (s - (j : ℝ)) ≤ 8 / 7 := by
    by_cases hyx : y ≤ x
    · rcases htri x y hy0 hyx hx1 with hA | hB | hC
      · exact ⟨a0, b0, hA⟩
      · exact ⟨a0 + 1, b0, by convert hB using 1; congr 1; push_cast; dsimp only [x]; ring⟩
      · exact ⟨a0 + 1, b0 + 1, by
          convert hC using 1; congr 1 <;> (push_cast; dsimp only [x, y]; ring)⟩
    · push Not at hyx
      rcases htri (1 - x) (1 - y) (by linarith) (by linarith) (by linarith) with hA | hB | hC
      · refine ⟨a0 + 1, b0 + 1, ?_⟩
        have h1 : q7m (t' - ((a0 + 1 : ℤ) : ℝ)) (s - ((b0 + 1 : ℤ) : ℝ)) = q7m (1 - x) (1 - y) := by
          dsimp only [q7m, x, y]; push_cast; ring
        rw [h1]; exact hA
      · refine ⟨a0, b0 + 1, ?_⟩
        have h1 : q7m (t' - (a0 : ℝ)) (s - ((b0 + 1 : ℤ) : ℝ)) = q7m ((1 - x) - 1) (1 - y) := by
          dsimp only [q7m, x, y]; push_cast; ring
        rw [h1]; exact hB
      · refine ⟨a0, b0, ?_⟩
        have h1 : q7m (t' - (a0 : ℝ)) (s - (b0 : ℝ)) = q7m ((1 - x) - 1) ((1 - y) - 1) := by
          dsimp only [q7m, x, y]; ring
        rw [h1]; exact hC
  obtain ⟨i', j, hij⟩ := hex_m
  refine ⟨i' - j, j, ?_⟩
  have heq : t - ((i' - j : ℤ) : ℝ) = (t' - (i' : ℝ)) - (s - (j : ℝ)) := by
    dsimp only [t']; push_cast; ring
  rw [heq, hrel]; exact hij

/-- If `(t, s)` is dyadic and `s` does not have order `2`, some odd multiple has `Q₇ < 17 / 28`. -/
private lemma q7_no_half_lt (t s : ℝ) (hd : TriDyadic t s) (hns : ¬ HasScalarOrder s 2) :
    ∃ k : ℕ, Odd k ∧ Q7Lt ((k : ℝ) * t) ((k : ℝ) * s) (17 / 28) := by
  obtain ⟨N, ⟨iN, hiN⟩, ⟨jN, hjN⟩⟩ := hd
  obtain ⟨a, A, _, ha_odd, ht_eq⟩ := dyadic_lowest_form t N iN hiN
  obtain ⟨b, B, _, hb_odd, hs_eq⟩ := dyadic_lowest_form s N jN hjN
  have hb_ne1 : b ≠ 1 := by
    intro h1; subst h1
    rcases hb_odd with h0 | hodd
    · omega
    · apply hns; rw [hasScalarOrder_two_iff]
      obtain ⟨r, rfl⟩ := hodd; exact ⟨r, by rw [hs_eq]; push_cast; ring⟩
  by_cases hb0 : b = 0
  · subst hb0
    obtain ⟨i, hi⟩ := exists_int_dist_le_half t
    refine ⟨1, odd_one, i, B, ?_⟩
    rw [q7_sq, hs_eq]; simp only [Nat.cast_one, one_mul, pow_zero, div_one, sub_self, zero_div,
      add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    have : (t - (i : ℝ)) ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs (t - (i : ℝ)), abs_nonneg (t - (i : ℝ))]
    linarith
  · by_cases hb3 : 3 ≤ b
    · have hB : Odd B := hb_odd.resolve_left hb0
      obtain ⟨k, hk_odd, j, hj⟩ := int_odd_inv_pow_two B hB b (by omega)
      let Mb : ℕ := 2 ^ b
      have hMb_pos : (0 : ℝ) < (Mb : ℝ) := by positivity
      have hMb8 : (8 : ℝ) ≤ (Mb : ℝ) := by
        have : 8 ≤ 2 ^ b := calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb3
        exact_mod_cast this
      have hs_val : (k : ℝ) * s - (j : ℝ) = 1 / (Mb : ℝ) := by
        rw [hs_eq]
        have hjR : (k : ℝ) * (B : ℝ) - 1 = (Mb : ℝ) * (j : ℝ) := by exact_mod_cast hj
        change (k : ℝ) * ((B : ℝ) / (Mb : ℝ)) - (j : ℝ) = 1 / (Mb : ℝ)
        field_simp [hMb_pos.ne']; linarith
      obtain ⟨i, hi⟩ := exists_int_dist_le_half ((k : ℝ) * t + 1 / (2 * (Mb : ℝ)))
      refine ⟨k, hk_odd, i, j, ?_⟩
      rw [q7_sq, hs_val]
      have hsub : (k : ℝ) * t - (i : ℝ) + 1 / (Mb : ℝ) / 2 =
          ((k : ℝ) * t + 1 / (2 * (Mb : ℝ))) - (i : ℝ) := by ring
      rw [hsub]
      have h1 : (((k : ℝ) * t + 1 / (2 * (Mb : ℝ))) - (i : ℝ)) ^ 2 ≤ 1 / 4 := by
        nlinarith [sq_abs (((k : ℝ) * t + 1 / (2 * (Mb : ℝ))) - (i : ℝ)),
          abs_nonneg (((k : ℝ) * t + 1 / (2 * (Mb : ℝ))) - (i : ℝ))]
      have h2 : (1 / (Mb : ℝ)) ^ 2 ≤ 1 / 64 := by
        have hle : 1 / (Mb : ℝ) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hMb8
        nlinarith [show (0 : ℝ) ≤ 1 / (Mb : ℝ) by positivity]
      linarith
    · have hb2 : b = 2 := by omega
      subst hb2
      have hB : Odd B := hb_odd.resolve_left (by omega)
      have hex_j : ∃ j : ℤ, s - (j : ℝ) = 1 / 4 ∨ s - (j : ℝ) = -(1 / 4) := by
        obtain ⟨q, hq⟩ := hB
        rcases Int.even_or_odd q with ⟨r, hr⟩ | ⟨r, hr⟩
        · refine ⟨r, Or.inl ?_⟩
          rw [hs_eq, hq, hr]; push_cast; ring
        · refine ⟨r + 1, Or.inr ?_⟩
          rw [hs_eq, hq, hr]; push_cast; ring
      obtain ⟨j, hj⟩ := hex_j
      have hs_sq : (s - (j : ℝ)) ^ 2 = 1 / 16 := by rcases hj with h | h <;> rw [h] <;> norm_num
      by_cases ha2 : a ≤ 2
      · let θ : ℝ := t + (s - (j : ℝ)) / 2
        obtain ⟨i, hi⟩ := exists_int_dist_le_half θ
        have h8t_even : ∃ m : ℤ, 8 * t = 2 * (m : ℝ) := by
          refine ⟨((2 ^ (2 - a) : ℕ) : ℤ) * A, ?_⟩
          rw [ht_eq]
          have hpow : (4 : ℕ) = 2 ^ (2 - a) * 2 ^ a := by
            have : (4 : ℕ) = 2 ^ 2 := by norm_num
            rw [this, ← pow_add]; congr 1; omega
          have h4 : (4 : ℝ) = ((2 ^ (2 - a) : ℕ) : ℝ) * ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast hpow
          have hne : ((2 ^ a : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast at h4 ⊢
          field_simp [hne]
          calc 8 * (A : ℝ) = 2 * (4 : ℝ) * (A : ℝ) := by ring
            _ = 2 * ((2 : ℝ) ^ (2 - a) * (2 : ℝ) ^ a) * (A : ℝ) := by rw [h4]
            _ = (A : ℝ) * (2 : ℝ) ^ a * 2 * (2 : ℝ) ^ (2 - a) := by ring
        obtain ⟨mt, hmt⟩ := h8t_even
        have h8θ_odd : ∃ M : ℤ, Odd M ∧ 8 * (θ - (i : ℝ)) = (M : ℝ) := by
          rcases hj with h | h
          · refine ⟨2 * mt + 1 - 8 * i, ⟨mt - 4 * i, by omega⟩, ?_⟩
            dsimp only [θ]; rw [h]; push_cast; linarith
          · refine ⟨2 * mt - 1 - 8 * i, ⟨mt - 4 * i - 1, by omega⟩, ?_⟩
            dsimp only [θ]; rw [h]; push_cast; linarith
        obtain ⟨M, hM_odd, hM_eq⟩ := h8θ_odd
        have hM_le4 : |M| ≤ 4 := by
          have : |(M : ℝ)| ≤ 4 := by
            rw [← hM_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          exact_mod_cast this
        have hM_le3 : |M| ≤ 3 := by
          obtain ⟨r, rfl⟩ := hM_odd
          have h1 := abs_le.mp hM_le4
          rw [abs_le]; omega
        have hθ_le : |θ - (i : ℝ)| ≤ 3 / 8 := by
          have h1 : |(M : ℝ)| ≤ 3 := by exact_mod_cast hM_le3
          rw [← hM_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
          linarith
        refine ⟨1, odd_one, i, j, ?_⟩
        rw [q7_sq]; simp only [Nat.cast_one, one_mul]
        have hsub : t - (i : ℝ) + (s - (j : ℝ)) / 2 = θ - (i : ℝ) := by dsimp only [θ]; ring
        rw [hsub, hs_sq]
        have h1 : (θ - (i : ℝ)) ^ 2 ≤ 9 / 64 := by nlinarith [sq_abs (θ - (i : ℝ)), abs_nonneg (θ - (i : ℝ))]
        linarith
      · have ha3 : 3 ≤ a := by omega
        have hA : Odd A := ha_odd.resolve_left (by omega)
        let θ : ℝ := t + (s - (j : ℝ)) / 2
        obtain ⟨i₀, hi₀⟩ := exists_int_dist_le_half θ
        by_cases hle4 : |θ - (i₀ : ℝ)| ≤ 1 / 4
        · refine ⟨1, odd_one, i₀, j, ?_⟩
          rw [q7_sq]; simp only [Nat.cast_one, one_mul]
          have hsub : t - (i₀ : ℝ) + (s - (j : ℝ)) / 2 = θ - (i₀ : ℝ) := by dsimp only [θ]; ring
          rw [hsub, hs_sq]
          have h1 : (θ - (i₀ : ℝ)) ^ 2 ≤ 1 / 16 := by nlinarith [sq_abs (θ - (i₀ : ℝ)), abs_nonneg (θ - (i₀ : ℝ))]
          linarith
        · push Not at hle4
          let shift : ℕ := 2 ^ (a - 1)
          have hshift_even : Even shift :=
            ⟨2 ^ (a - 2), by dsimp only [shift]; rw [← two_mul, ← pow_succ']; congr 1; omega⟩
          have hk1_odd : Odd (1 + shift) := odd_one.add_even hshift_even
          let m_s : ℤ := ((2 ^ (a - 3) : ℕ) : ℤ) * B
          have hshift_s : (shift : ℝ) * s = (m_s : ℝ) := by
            rw [hs_eq]; dsimp only [shift, m_s]
            have hpow : (2 ^ (a - 1) : ℕ) = 2 ^ (a - 3) * 2 ^ 2 := by
              rw [← pow_add]; congr 1; omega
            rw [hpow]; push_cast; ring
          obtain ⟨qA, hqA⟩ := hA
          have hshift_t : (shift : ℝ) * t = (qA : ℝ) + 1 / 2 := by
            rw [ht_eq]; dsimp only [shift]
            have hpow : (2 ^ a : ℕ) = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
            rw [hpow, hqA]; push_cast
            have hne : ((2 : ℝ) ^ (a - 1)) ≠ 0 := by positivity
            field_simp [hne]
          have hex_i1 : ∃ i₁ : ℤ, |(θ + (qA : ℝ) + 1 / 2) - (i₁ : ℝ)| ≤ 1 / 4 := by
            by_cases hpos : 0 ≤ θ - (i₀ : ℝ)
            · refine ⟨i₀ + qA + 1, ?_⟩
              have hle : θ - (i₀ : ℝ) ≤ 1 / 2 := (abs_le.mp hi₀).2
              have hgt : 1 / 4 < θ - (i₀ : ℝ) := by rwa [abs_of_nonneg hpos] at hle4
              push_cast; rw [abs_le]; constructor <;> linarith
            · refine ⟨i₀ + qA, ?_⟩
              have hge : -(1 / 2 : ℝ) ≤ θ - (i₀ : ℝ) := (abs_le.mp hi₀).1
              have hlt : θ - (i₀ : ℝ) < -(1 / 4 : ℝ) := by
                rw [abs_of_neg (lt_of_not_ge hpos)] at hle4; linarith
              push_cast; rw [abs_le]; constructor <;> linarith
          obtain ⟨i₁, hi₁⟩ := hex_i1
          refine ⟨1 + shift, hk1_odd, i₁, j + m_s, ?_⟩
          rw [q7_sq]
          have hs1 : ((1 + shift : ℕ) : ℝ) * s - ((j + m_s : ℤ) : ℝ) = s - (j : ℝ) := by
            push_cast; rw [add_mul, one_mul]; linarith [hshift_s]
          have ht1 : ((1 + shift : ℕ) : ℝ) * t - (i₁ : ℝ) + (s - (j : ℝ)) / 2 =
              (θ + (qA : ℝ) + 1 / 2) - (i₁ : ℝ) := by
            push_cast; rw [add_mul, one_mul, hshift_t]; dsimp only [θ]; ring
          rw [hs1, ht1, hs_sq]
          have h1 : ((θ + (qA : ℝ) + 1 / 2) - (i₁ : ℝ)) ^ 2 ≤ 1 / 16 := by
            nlinarith [sq_abs ((θ + (qA : ℝ) + 1 / 2) - (i₁ : ℝ)),
              abs_nonneg ((θ + (qA : ℝ) + 1 / 2) - (i₁ : ℝ))]
          linarith

/-- **§5 Exclusion of covolume 7 at the unit gap.** -/
theorem sec5_covol7_excluded
    (hG : G_LatticeMinBounds)
    (hAQ : AQ_FiniteAlphabetSpectrum) (hPD : PrimeDenomLemmaStmt)
    (b : Fin 4 → E4) (hb : EvenIntegralBasis b) (hdet : (gramMatrix b).det = 49)
    (helem : ∀ w ∈ dualLattice b, (7 : ℝ) • w ∈ latticeSpan b)
    (a : (Fin 4 → ℤ) → ℤ) (hB : ∃ B : ℕ, ∀ v, |a v| ≤ (B : ℤ))
    (hIso : HasIsolatedOriginMass a (7 / 32))
    (hGap : ArrayHasUnitGapForBasis b hb.1 a) : False := by
  obtain ⟨bH, hbH_li, hbH_span, hbH_gram⟩ := (sec5_covol7_lattice hG b hb hdet helem).2
  let bH0 : Fin 4 → E4 := scaledDualBasis b hb.1 7
  have hbH0_span : latticeSpan bH = latticeSpan bH0 := by
    rw [hbH_span]
    have hspan7 := (rescaled_dual_basis b hb 7 (by norm_num) (by exact ⟨3, by norm_num⟩)
      (by norm_num [hdet]) (by simpa using helem)).2.2.2
    simpa [bH0] using hspan7.symm
  have hC_ex : ∀ r : Fin 4, ∃ c : Fin 4 → ℤ, bH0 r = latticeShift bH c := fun r => by
    have hmem : bH0 r ∈ latticeSpan bH := hbH0_span.symm ▸ mem_latticeSpan_basis bH0 r
    exact hmem
  choose C hC using hC_ex
  have hnorm_bH : ∀ y : Fin 4 → ℝ,
      ‖∑ l : Fin 4, y l • bH l‖ ^ 2 = q7 (y 0) (y 1) + q7 (y 2) (y 3) := by
    intro y
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
    simp only [Fin.sum_univ_four]
    have hg : ∀ i j : Fin 4, ⟪bH i, bH j⟫_ℝ =
        (!![2, 1, 0, 0; 1, 4, 0, 0; 0, 0, 2, 1; 0, 0, 1, 4] : Matrix (Fin 4) (Fin 4) ℝ) i j :=
      fun i j => congr_fun (congr_fun hbH_gram i) j
    simp only [hg, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    unfold q7; ring
  have hgap_bH : ∀ x : Fin 4 → ℝ, x ∈ ArraySupp a → NotIntVec x →
      ∀ n : Fin 4 → ℤ,
        (7 / 4 : ℝ) ≤
          q7 ((∑ r : Fin 4, (C r 0 : ℝ) * x r) - (n 0 : ℝ))
             ((∑ r : Fin 4, (C r 1 : ℝ) * x r) - (n 1 : ℝ)) +
          q7 ((∑ r : Fin 4, (C r 2 : ℝ) * x r) - (n 2 : ℝ))
             ((∑ r : Fin 4, (C r 3 : ℝ) * x r) - (n 3 : ℝ)) := by
    intro x hx hnot n
    let y : Fin 4 → ℝ := fun l => ∑ r : Fin 4, (C r l : ℝ) * x r
    have hn_mem : latticeShift bH n ∈ latticeSpan bH0 := hbH0_span ▸ ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := hn_mem
    have hvec_eq : ∑ l : Fin 4, (y l - (n l : ℝ)) • bH l =
        Real.sqrt 7 • ∑ r : Fin 4, (x r - (m r : ℝ)) • dualBasis b hb.1 r := by
      have h1 : ∑ r : Fin 4, x r • bH0 r = ∑ l : Fin 4, y l • bH l := by
        dsimp only [y]
        simp_rw [hC, latticeShift, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun r _ => by rw [mul_comm]
      have h2 : ∑ r : Fin 4, (x r - (m r : ℝ)) • bH0 r =
          Real.sqrt 7 • ∑ r : Fin 4, (x r - (m r : ℝ)) • dualBasis b hb.1 r := by
        dsimp only [bH0, scaledDualBasis]; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => by norm_num; rw [smul_comm]
      rw [← h2]
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      rw [h1]
      have hm' : ∑ l : Fin 4, (n l : ℝ) • bH l = ∑ r : Fin 4, (m r : ℝ) • bH0 r := hm
      rw [hm']
    have hbd : (7 / 4 : ℝ) ≤ ‖∑ l : Fin 4, (y l - (n l : ℝ)) • bH l‖ ^ 2 := by
      rw [hvec_eq]
      have h1 := hGap x hx hnot m
      have hscale : ∑ r : Fin 4, (2 * (x r - (m r : ℝ))) • dualBasis b hb.1 r =
          (2 : ℝ) • ∑ r : Fin 4, (x r - (m r : ℝ)) • dualBasis b hb.1 r := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ => by rw [mul_smul]
      rw [hscale, norm_smul, mul_pow, Real.norm_of_nonneg (by norm_num)] at h1
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg 7),
        Real.sq_sqrt (by norm_num)]
      linarith
    rw [hnorm_bH (fun l => y l - (n l : ℝ))] at hbd
    exact hbd
  let χ : Fin 1 → Fin 4 → ℤ := ![fun r => C r 1]
  obtain ⟨hcosets, hconj⟩ := hAQ 4 a hB
  have h0_mem : (0 : Fin 4 → ℝ) ∈ ArraySupp a :=
    zero_mem_arraySupp_of_isolated a (7 / 32) (by norm_num) hIso
  have hcover : ∀ (x : Fin 4 → ℝ) (m : ℕ), 1 ≤ m → x ∈ ArraySupp a →
      HasTorusOrder x (2 ^ m) → ∃ r : Fin 1, PrimeTestCovers 2 (χ r) 1 x := by
    intro x m hm hx hord
    refine ⟨0, le_rfl, ?_⟩
    let t₁ : ℝ := ∑ r : Fin 4, (C r 0 : ℝ) * x r
    let s₁ : ℝ := ∑ r : Fin 4, (C r 1 : ℝ) * x r
    let t₂ : ℝ := ∑ r : Fin 4, (C r 2 : ℝ) * x r
    let s₂ : ℝ := ∑ r : Fin 4, (C r 3 : ℝ) * x r
    change HasScalarOrder s₁ (2 ^ 1)
    rw [pow_one]
    have hdyad : TriDyadic t₁ s₁ := by
      obtain ⟨_, h2m, _⟩ := hord
      choose px hpx using h2m
      refine ⟨m, ⟨∑ r : Fin 4, C r 0 * px r, ?_⟩, ⟨∑ r : Fin 4, C r 1 * px r, ?_⟩⟩
      · dsimp only [t₁]; rw [Finset.mul_sum]; push_cast
        refine Finset.sum_congr rfl fun r _ => by
          have hpr : (2 : ℝ) ^ m * x r = (px r : ℝ) := by simpa using hpx r
          rw [← hpr]; ring
      · dsimp only [s₁]; rw [Finset.mul_sum]; push_cast
        refine Finset.sum_congr rfl fun r _ => by
          have hpr : (2 : ℝ) ^ m * x r = (px r : ℝ) := by simpa using hpx r
          rw [← hpr]; ring
    by_contra hns
    obtain ⟨k, hk_odd, n0, n1, hlt1⟩ := q7_no_half_lt t₁ s₁ hdyad hns
    obtain ⟨n2, n3, hle2⟩ := q7_cover ((k : ℝ) * t₂) ((k : ℝ) * s₂)
    obtain ⟨hcop, hnot⟩ := notIntVec_odd_mul_of_hasTorusOrder hm hord hk_odd
    have hkx_mem : (fun r : Fin 4 => (k : ℝ) * x r) ∈ ArraySupp a :=
      hconj x (2 ^ m) k hx hord hcop
    have hge := hgap_bH (fun r => (k : ℝ) * x r) hkx_mem hnot ![n0, n1, n2, n3]
    have hmul : ∀ l : Fin 4, ∑ r : Fin 4, (C r l : ℝ) * ((k : ℝ) * x r) =
        (k : ℝ) * ∑ r : Fin 4, (C r l : ℝ) * x r := fun l => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    simp only [hmul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hge
    change (7 / 4 : ℝ) ≤ q7 ((k : ℝ) * t₁ - (n0 : ℝ)) ((k : ℝ) * s₁ - (n1 : ℝ)) +
      q7 ((k : ℝ) * t₂ - (n2 : ℝ)) ((k : ℝ) * s₂ - (n3 : ℝ)) at hge
    linarith
  obtain ⟨q, hq_eq, hq_val⟩ :=
    hPD 4 a (7 / 32) 2 1 χ (fun _ => 1) Nat.prime_two (fun _ => le_rfl) hB hcosets h0_mem
      hIso hcover
  have hq7 : q = 7 / 32 := by
    apply Rat.cast_injective (α := ℝ); push_cast; exact hq_eq
  rw [hq7] at hq_val
  have hden : (7 / 32 : ℚ).den = 32 := by norm_num
  rw [hden, padicValNat_two_32] at hq_val
  omega

end HalfIntegralGap.Sec5Covol5_7
