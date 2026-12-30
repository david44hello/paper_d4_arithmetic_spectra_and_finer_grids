-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HalfIntegralGap.Statements
public import HalfIntegralGap.LatticeCommon
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Section 3: Covolumes Eleven and Thirteen (`Sec3PropStmt`)

Proves:
1. `sec3_proposition`: From `G_LatticeMinBounds`, proves `Sec3PropStmt`:
   - Covolume `13` is impossible (`det G = 169`, even integral, min squared length `≥ 4`, `13 H* ⊆ H`).
   - At covolume `11`, both `H` and `M = √11 H*` possess a basis with Gram matrix `gramB11`.
   - Any lattice with Gram matrix `gramB11` has squared covering radius `≤ 23 / 9 < 11 / 4`.
2. `sec3_covol11_excluded`: Excludes covolume `11` at the unit Fourier gap using the
   covering radius `< 1` of `2M* = (2/√11) H`.
-/

@[expose] public section
noncomputable section

namespace HalfIntegralGap.Sec3Covol11_13

open Real MeasureTheory HalfIntegralGap.LatticeCommon
open scoped InnerProductSpace Matrix ContDiff Classical

/-! ## Part 1: 3×4 Cauchy–Binet, Mod-`p` Divisibility, and Finite Integer Checks -/

private lemma cauchy_binet_3x4 {R : Type*} [CommRing R]
    (A : Matrix (Fin 3) (Fin 4) R) (B : Matrix (Fin 4) (Fin 3) R) :
    (A * B).det =
      ∑ k : Fin 4, (A.submatrix id k.succAbove).det * (B.submatrix k.succAbove id).det := by
  simp only [Matrix.det_fin_three, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
    Fin.sum_univ_four, Fin.succAbove, Fin.lt_def, Fin.isValue]
  norm_num; ring

private lemma det_upper4 {R : Type*} [CommRing R] (a b c d e f g h i j : R) :
    (!![a, b, c, d; 0, e, f, g; 0, 0, h, i; 0, 0, 0, j] : Matrix (Fin 4) (Fin 4) R).det =
      a * e * h * j := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

private lemma adjugate_eq_signed_minor4 (G : Matrix (Fin 4) (Fin 4) ℤ) (k l : Fin 4) :
    G.adjugate l k = (-1 : ℤ) ^ ((k : ℕ) + (l : ℕ)) *
      (G.submatrix k.succAbove l.succAbove).det := by
  rw [Matrix.adjugate_apply, Matrix.det_succ_row _ k]
  simp only [Matrix.updateRow_self, Pi.single_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 2
  ext i j
  simp [Matrix.submatrix_apply, Matrix.updateRow_apply, Fin.succAbove_ne]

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

/-- If `b` is a basis of `H` with integer Gram matrix `GM`, `det G = p²`, and `p H* ⊆ H`,
then `p` divides every entry of `GM.adjugate`. -/
private lemma gram_adjugate_dvd (b : Fin 4 → E4) (hli : LinearIndependent ℝ b)
    (GM : Matrix (Fin 4) (Fin 4) ℤ) (hGM : gramMatrix b = GM.map (Int.cast : ℤ → ℝ))
    (p : ℕ) (hdet : (gramMatrix b).det = (p : ℝ) ^ 2)
    (helem : ∀ w ∈ dualLattice b, (p : ℝ) • w ∈ latticeSpan b) :
    ∀ i j : Fin 4, (p : ℤ) ∣ GM.adjugate i j := by
  have hM_exists : ∀ i : Fin 4, ∃ m : Fin 4 → ℤ,
      (p : ℝ) • dualBasis b hli i = latticeShift b m := fun i => by
    have hmem : dualBasis b hli i ∈ dualLattice b := by
      rw [← dualBasis_span_eq_dualLattice b hli]
      exact ⟨fun j => if j = i then 1 else 0, by simp [latticeShift]⟩
    exact helem _ hmem
  choose MZ hMZ using hM_exists
  have hMZ_eq : ∀ i j : Fin 4, (p : ℝ) * (gramMatrix b)⁻¹ i j = (MZ i j : ℝ) := by
    intro i j
    have h1 : ⟪(p : ℝ) • dualBasis b hli i, dualBasis b hli j⟫_ℝ =
        (p : ℝ) * (gramMatrix b)⁻¹ i j := by
      rw [real_inner_smul_left]
      have := congr_fun (congr_fun (gramMatrix_dualBasis b hli) i) j
      simpa [gramMatrix] using congrArg ((p : ℝ) * ·) this
    have h2 : ⟪latticeShift b (MZ i), dualBasis b hli j⟫_ℝ = (MZ i j : ℝ) := by
      unfold latticeShift
      rw [sum_inner]
      have hterm : ∀ x : Fin 4, ⟪(MZ i x : ℝ) • b x, dualBasis b hli j⟫_ℝ =
          if j = x then (MZ i x : ℝ) else 0 := fun x => by
        rw [real_inner_smul_left, real_inner_comm, dualBasis_inner]
        split_ifs <;> ring
      simp_rw [hterm]
      simp
    rw [← h1, hMZ i, h2]
  intro i j
  refine ⟨MZ i j, ?_⟩
  have hreal : ((GM.adjugate i j : ℤ) : ℝ) = ((p : ℤ) * MZ i j : ℤ) := by
    have h1 : (gramMatrix b).adjugate = (gramMatrix b).det • (gramMatrix b)⁻¹ := by
      rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ (gramMatrix_isUnit b hli), one_smul]
    have h2 : (gramMatrix b).adjugate i j = ((GM.adjugate i j : ℤ) : ℝ) := by
      rw [hGM]
      have hmap : GM.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix GM := rfl
      rw [hmap, ← RingHom.map_adjugate]
      rfl
    rw [← h2, h1, Matrix.smul_apply, hdet, smul_eq_mul]
    have h3 := hMZ_eq i j
    push_cast; nlinarith
  exact_mod_cast hreal

/-- Every `3 × 3` Gram determinant of lattice vectors in `H` (even integral, `det G = p²`,
`p H* ⊆ H`, `p` odd) is an integer multiple of `2p`. -/
private lemma three_vec_gram_det_dvd (b : Fin 4 → E4) (hb : EvenIntegralBasis b)
    (p : ℕ) (hp_odd : Odd p)
    (hdet : (gramMatrix b).det = (p : ℝ) ^ 2)
    (helem : ∀ w ∈ dualLattice b, (p : ℝ) • w ∈ latticeSpan b)
    (v : Fin 3 → E4) (hv : ∀ r : Fin 3, v r ∈ latticeSpan b) :
    ∃ m : ℤ, (gramMatrix v).det = ((2 * (p : ℤ) * m : ℤ) : ℝ) := by
  choose GZ hGZ using hb.2.2
  let GM : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of GZ
  have hG_eq : gramMatrix b = GM.map (Int.cast : ℤ → ℝ) := by
    ext i j; exact hGZ i j
  have hadj_dvd : ∀ i j : Fin 4, (p : ℤ) ∣ GM.adjugate i j :=
    gram_adjugate_dvd b hb.1 GM hG_eq p hdet helem
  have hv_mem := hv
  choose C hC using hv
  let CZ : Matrix (Fin 3) (Fin 4) ℤ := Matrix.of C
  let H3Z : Matrix (Fin 3) (Fin 3) ℤ := CZ * (GM * CZᵀ)
  have hH3_eq : gramMatrix v = H3Z.map (Int.cast : ℤ → ℝ) := by
    ext r s
    change ⟪v r, v s⟫_ℝ = ((H3Z r s : ℤ) : ℝ)
    rw [hC r, hC s]
    unfold latticeShift
    rw [sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, hGZ]
    dsimp only [H3Z, CZ, GM]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hp_dvd : (p : ℤ) ∣ H3Z.det := by
    dsimp only [H3Z]
    rw [cauchy_binet_3x4]
    refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right ?_ _
    have hsub : (GM * CZᵀ).submatrix k.succAbove id = (GM.submatrix k.succAbove id) * CZᵀ := by
      ext i j; simp [Matrix.mul_apply]
    rw [hsub, cauchy_binet_3x4]
    refine Finset.dvd_sum fun l _ => dvd_mul_of_dvd_left ?_ _
    have hsub2 : (GM.submatrix k.succAbove id).submatrix id l.succAbove =
        GM.submatrix k.succAbove l.succAbove := by
      ext i j; rfl
    rw [hsub2]
    obtain ⟨q, hq⟩ := hadj_dvd l k
    have hminor := adjugate_eq_signed_minor4 GM k l
    rcases neg_one_pow_eq_or ℤ ((k : ℕ) + (l : ℕ)) with hs | hs
    · rw [hs, one_mul] at hminor; exact ⟨q, hminor.symm.trans hq⟩
    · rw [hs, neg_one_mul] at hminor; exact ⟨-q, by linarith⟩
  have h2_dvd : (2 : ℤ) ∣ H3Z.det := by
    have hsym : H3Zᵀ = H3Z := by
      dsimp only [H3Z]
      have hGsym : GMᵀ = GM := by
        ext i j
        change GZ j i = GZ i j
        have h1 := hGZ j i; have h2 := hGZ i j; rw [real_inner_comm] at h2
        exact_mod_cast (h1.symm.trans h2)
      simp [Matrix.transpose_mul, hGsym, Matrix.mul_assoc]
    have hev_diag : ∀ r : Fin 3, Even (H3Z r r) := fun r => by
      have h1 : ((H3Z r r : ℤ) : ℝ) = ‖v r‖ ^ 2 := by
        have := congr_fun (congr_fun hH3_eq r) r
        simpa [gramMatrix, real_inner_self_eq_norm_sq] using this.symm
      obtain ⟨k, hk⟩ := even_norm_sq_of_mem hb (hv_mem r)
      refine ⟨k, ?_⟩
      have : ((H3Z r r : ℤ) : ℝ) = ((k + k : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact even_iff_two_dvd.mp (det3_even_of_even_diag H3Z hsym (hev_diag 0) (hev_diag 1) (hev_diag 2))
  have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
    obtain ⟨k, hk⟩ := hp_odd
    exact ⟨-k, 1, by push_cast [hk]; ring⟩
  obtain ⟨m, hm⟩ := hcop.mul_dvd h2_dvd hp_dvd
  refine ⟨m, ?_⟩
  have hmap : H3Z.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix H3Z := rfl
  rw [hH3_eq, hmap, ← RingHom.map_det, hm]
  simp only [eq_intCast, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]

/-- Finite check excluding `det = 52` (`p = 13`) for three squared-length-4 vectors. -/
private lemma triple_det_ne_52 :
    ∀ u v w : ℤ, -2 ≤ u → u ≤ 2 → -2 ≤ v → v ≤ 2 → -2 ≤ w → w ≤ 2 →
      64 - 4 * (u ^ 2 + v ^ 2 + w ^ 2) + 2 * u * v * w ≠ 52 := by
  intro u v w hu1 hu2 hv1 hv2 hw1 hw2
  have hcheck : ∀ a b c : Fin 5,
      let u' : ℤ := (a.val : ℤ) - 2
      let v' : ℤ := (b.val : ℤ) - 2
      let w' : ℤ := (c.val : ℤ) - 2
      64 - 4 * (u' ^ 2 + v' ^ 2 + w' ^ 2) + 2 * u' * v' * w' ≠ 52 := by decide
  have ha := hcheck ⟨(u + 2).toNat, by omega⟩ ⟨(v + 2).toNat, by omega⟩ ⟨(w + 2).toNat, by omega⟩
  dsimp only at ha
  have hu' : ((u + 2).toNat : ℤ) - 2 = u := by omega
  have hv' : ((v + 2).toNat : ℤ) - 2 = v := by omega
  have hw' : ((w + 2).toNat : ℤ) - 2 = w := by omega
  rw [hu', hv', hw'] at ha
  exact ha

/-- Finite check classifying `det = 44` (`p = 11`): exactly one of `|u|, |v|, |w|` equals `2`,
and the other two lie in `{0, ±1}`. -/
private lemma triple_det_eq_44 :
    ∀ u v w : ℤ, -2 ≤ u → u ≤ 2 → -2 ≤ v → v ≤ 2 → -2 ≤ w → w ≤ 2 →
      64 - 4 * (u ^ 2 + v ^ 2 + w ^ 2) + 2 * u * v * w = 44 →
      (|u| = 2 ∧ |v| ≤ 1 ∧ |w| ≤ 1) ∨
      (|v| = 2 ∧ |u| ≤ 1 ∧ |w| ≤ 1) ∨
      (|w| = 2 ∧ |u| ≤ 1 ∧ |v| ≤ 1) := by
  intro u v w hu1 hu2 hv1 hv2 hw1 hw2 heq
  have hcheck : ∀ a b c : Fin 5,
      let u' : ℤ := (a.val : ℤ) - 2
      let v' : ℤ := (b.val : ℤ) - 2
      let w' : ℤ := (c.val : ℤ) - 2
      64 - 4 * (u' ^ 2 + v' ^ 2 + w' ^ 2) + 2 * u' * v' * w' = 44 →
      (|u'| = 2 ∧ |v'| ≤ 1 ∧ |w'| ≤ 1) ∨
      (|v'| = 2 ∧ |u'| ≤ 1 ∧ |w'| ≤ 1) ∨
      (|w'| = 2 ∧ |u'| ≤ 1 ∧ |v'| ≤ 1) := by
    decide
  have ha := hcheck ⟨(u + 2).toNat, by omega⟩ ⟨(v + 2).toNat, by omega⟩ ⟨(w + 2).toNat, by omega⟩
  dsimp only at ha
  have hu' : ((u + 2).toNat : ℤ) - 2 = u := by omega
  have hv' : ((v + 2).toNat : ℤ) - 2 = v := by omega
  have hw' : ((w + 2).toNat : ℤ) - 2 = w := by omega
  rw [hu', hv', hw'] at ha
  exact ha heq

/-- The 12 automorphisms `D₆` of the `2 × 2` Gram block `A = !![4, 2; 2, 4]`. -/
private def d6Mat : Fin 12 → Matrix (Fin 2) (Fin 2) ℤ
  | 0  => !![1, 0; 0, 1]
  | 1  => !![1, 1; 0, -1]
  | 2  => !![0, 1; 1, 0]
  | 3  => !![0, -1; 1, 1]
  | 4  => !![1, 1; -1, 0]
  | 5  => !![1, 0; -1, -1]
  | 6  => !![-1, 0; 0, -1]
  | 7  => !![-1, -1; 0, 1]
  | 8  => !![0, 1; -1, -1]
  | 9  => !![0, -1; -1, 0]
  | 10 => !![-1, 0; 1, 1]
  | 11 => !![-1, -1; 1, 0]

private lemma d6Mat_props (k : Fin 12) :
    ((d6Mat k).det = 1 ∨ (d6Mat k).det = -1) ∧
    (d6Mat k)ᵀ * !![4, 2; 2, 4] * (d6Mat k) = !![4, 2; 2, 4] := by
  fin_cases k <;> decide

private def block11 (a b c d : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![4, 2, a, b;
     2, 4, c, d;
     a, c, 4, 2;
     b, d, 2, 4]

private def blockDiag2 (S : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![S 0 0, S 0 1, 0, 0;
     S 1 0, S 1 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

private def gramB11Z : Matrix (Fin 4) (Fin 4) ℤ :=
  !![4, 2, 1, 0;
     2, 4, 0, -1;
     1, 0, 4, 2;
     0, -1, 2, 4]

/-- Finite check over all `81` integer quadruples `(a, b, c, d) ∈ {-1, 0, 1}⁴`:
every valid `block11 a b c d` with `det = 121` and all `3 × 3` minors divisible by `11`
is conjugated to `gramB11Z` by `blockDiag2 (d6Mat k)` for some `k : Fin 12`. -/
private lemma classify_block11 (a b c d : ℤ)
    (ha1 : -1 ≤ a) (ha2 : a ≤ 1) (hb1 : -1 ≤ b) (hb2 : b ≤ 1)
    (hc1 : -1 ≤ c) (hc2 : c ≤ 1) (hd1 : -1 ≤ d) (hd2 : d ≤ 1)
    (hdet : (block11 a b c d).det = 121)
    (hmin : ∀ i j : Fin 4, (11 : ℤ) ∣ ((block11 a b c d).submatrix i.succAbove j.succAbove).det) :
    ∃ k : Fin 12,
      (blockDiag2 (d6Mat k))ᵀ * block11 a b c d * blockDiag2 (d6Mat k) = gramB11Z := by
  have hcheck : ∀ i1 i2 i3 i4 : Fin 3,
      let a' : ℤ := (i1.val : ℤ) - 1
      let b' : ℤ := (i2.val : ℤ) - 1
      let c' : ℤ := (i3.val : ℤ) - 1
      let d' : ℤ := (i4.val : ℤ) - 1
      (block11 a' b' c' d').det = 121 →
      (∀ i j : Fin 4, ((block11 a' b' c' d').submatrix i.succAbove j.succAbove).det % 11 = 0) →
      ∃ k : Fin 12,
        (blockDiag2 (d6Mat k))ᵀ * block11 a' b' c' d' * blockDiag2 (d6Mat k) = gramB11Z := by
    decide
  have h0 := hcheck ⟨(a + 1).toNat, by omega⟩ ⟨(b + 1).toNat, by omega⟩
    ⟨(c + 1).toNat, by omega⟩ ⟨(d + 1).toNat, by omega⟩
  dsimp only at h0
  have ha' : ((a + 1).toNat : ℤ) - 1 = a := by omega
  have hb' : ((b + 1).toNat : ℤ) - 1 = b := by omega
  have hc' : ((c + 1).toNat : ℤ) - 1 = c := by omega
  have hd' : ((d + 1).toNat : ℤ) - 1 = d := by omega
  rw [ha', hb', hc', hd'] at h0
  exact h0 hdet (fun i j => Int.emod_eq_zero_of_dvd (hmin i j))

/-! ## Part 2: Elementary Planar Covering Radius & `gramB11` Covering Radius -/

/-- For a 2D lattice with Gram `[[4, u], [u, 4]]` (`0 ≤ u ≤ 2`), the squared covering radius
is at most `8 / (4 + u)` (`= 2 / (1 + u / 4)`). -/
private lemma planar_cover_4_u (v₁ v₂ : E4) (u : ℝ) (hu0 : 0 ≤ u) (hu2 : u ≤ 2)
    (h1 : ‖v₁‖ ^ 2 = 4) (h2 : ‖v₂‖ ^ 2 = 4) (h12 : ⟪v₁, v₂⟫_ℝ = u) (α β : ℝ) :
    ∃ m₁ m₂ : ℤ, ‖(α - (m₁ : ℝ)) • v₁ + (β - (m₂ : ℝ)) • v₂‖ ^ 2 ≤ 8 / (4 + u) := by
  have h21 : ⟪v₂, v₁⟫_ℝ = u := by rw [real_inner_comm, h12]
  have hnorm : ∀ x y : ℝ, ‖x • v₁ + y • v₂‖ ^ 2 = 4 * x ^ 2 + 2 * u * x * y + 4 * y ^ 2 := by
    intro x y
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h1, h2, h12, h21]
    ring
  let a0 : ℤ := ⌊α⌋; let b0 : ℤ := ⌊β⌋
  let x : ℝ := α - (a0 : ℝ); let y : ℝ := β - (b0 : ℝ)
  have hx0 : 0 ≤ x := sub_nonneg.mpr (Int.floor_le α)
  have hx1 : x ≤ 1 := sub_le_iff_le_add'.mpr (Int.lt_floor_add_one α).le
  have hy0 : 0 ≤ y := sub_nonneg.mpr (Int.floor_le β)
  have hy1 : y ≤ 1 := sub_le_iff_le_add'.mpr (Int.lt_floor_add_one β).le
  have htri : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → t + s ≤ 1 →
      4 * t ^ 2 + 2 * u * t * s + 4 * s ^ 2 ≤ 8 / (4 + u) ∨
      4 * (t - 1) ^ 2 + 2 * u * (t - 1) * s + 4 * s ^ 2 ≤ 8 / (4 + u) ∨
      4 * t ^ 2 + 2 * u * t * (s - 1) + 4 * (s - 1) ^ 2 ≤ 8 / (4 + u) := by
    intro t s ht hs hts
    by_contra hnot; push Not at hnot
    obtain ⟨hA, hB, hC⟩ := hnot
    let c : ℝ := 2 / (4 + u)
    have h4u : (0 : ℝ) < 4 + u := by linarith
    have hq_nn : 0 ≤ 4 * (t - c) ^ 2 + 2 * u * (t - c) * (s - c) + 4 * (s - c) ^ 2 := by
      have : 4 * (t - c) ^ 2 + 2 * u * (t - c) * (s - c) + 4 * (s - c) ^ 2 =
          (4 - u) * ((t - c) ^ 2 + (s - c) ^ 2) + u * ((t - c) + (s - c)) ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg (t - c), sq_nonneg (s - c), sq_nonneg ((t - c) + (s - c))]
    have hident :
        (1 - t - s) * (4 * t ^ 2 + 2 * u * t * s + 4 * s ^ 2) +
        t * (4 * (t - 1) ^ 2 + 2 * u * (t - 1) * s + 4 * s ^ 2) +
        s * (4 * t ^ 2 + 2 * u * t * (s - 1) + 4 * (s - 1) ^ 2) =
        8 / (4 + u) - (4 * (t - c) ^ 2 + 2 * u * (t - c) * (s - c) + 4 * (s - c) ^ 2) := by
      dsimp only [c]; field_simp [h4u.ne']; ring
    have h1ts : 0 ≤ 1 - t - s := by linarith
    have hstrict : 0 < (1 - t - s) * (4 * t ^ 2 + 2 * u * t * s + 4 * s ^ 2 - 8 / (4 + u)) +
        t * (4 * (t - 1) ^ 2 + 2 * u * (t - 1) * s + 4 * s ^ 2 - 8 / (4 + u)) +
        s * (4 * t ^ 2 + 2 * u * t * (s - 1) + 4 * (s - 1) ^ 2 - 8 / (4 + u)) := by
      have ht1 : 0 ≤ (1 - t - s) * (4 * t ^ 2 + 2 * u * t * s + 4 * s ^ 2 - 8 / (4 + u)) :=
        mul_nonneg h1ts (by linarith)
      have ht2 : 0 ≤ t * (4 * (t - 1) ^ 2 + 2 * u * (t - 1) * s + 4 * s ^ 2 - 8 / (4 + u)) :=
        mul_nonneg ht (by linarith)
      have ht3 : 0 ≤ s * (4 * t ^ 2 + 2 * u * t * (s - 1) + 4 * (s - 1) ^ 2 - 8 / (4 + u)) :=
        mul_nonneg hs (by linarith)
      by_cases hpos1 : 0 < 1 - t - s
      · have := mul_pos hpos1 (by linarith : 0 < 4 * t ^ 2 + 2 * u * t * s + 4 * s ^ 2 - 8 / (4 + u))
        linarith
      · by_cases hpos2 : 0 < t
        · have := mul_pos hpos2 (by linarith : 0 < 4 * (t - 1) ^ 2 + 2 * u * (t - 1) * s + 4 * s ^ 2 - 8 / (4 + u))
          linarith
        · have hpos3 : 0 < s := by linarith
          have := mul_pos hpos3 (by linarith : 0 < 4 * t ^ 2 + 2 * u * t * (s - 1) + 4 * (s - 1) ^ 2 - 8 / (4 + u))
          linarith
    linarith
  by_cases hxy : x + y ≤ 1
  · rcases htri x y hx0 hy0 hxy with hA | hB | hC
    · refine ⟨a0, b0, ?_⟩; rw [hnorm]; exact hA
    · refine ⟨a0 + 1, b0, ?_⟩; rw [hnorm]
      have : α - ((a0 + 1 : ℤ) : ℝ) = x - 1 := by dsimp only [x]; push_cast; ring
      rw [this]; exact hB
    · refine ⟨a0, b0 + 1, ?_⟩; rw [hnorm]
      have : β - ((b0 + 1 : ℤ) : ℝ) = y - 1 := by dsimp only [y]; push_cast; ring
      rw [this]; exact hC
  · push Not at hxy
    rcases htri (1 - x) (1 - y) (by linarith) (by linarith) (by linarith) with hA | hB | hC
    · refine ⟨a0 + 1, b0 + 1, ?_⟩; rw [hnorm]
      have h1' : α - ((a0 + 1 : ℤ) : ℝ) = -(1 - x) := by dsimp only [x]; push_cast; ring
      have h2' : β - ((b0 + 1 : ℤ) : ℝ) = -(1 - y) := by dsimp only [y]; push_cast; ring
      rw [h1', h2']; linarith
    · refine ⟨a0, b0 + 1, ?_⟩; rw [hnorm]
      have h1' : α - (a0 : ℝ) = x := rfl
      have h2' : β - ((b0 + 1 : ℤ) : ℝ) = -(1 - y) := by dsimp only [y]; push_cast; ring
      rw [h1', h2']; convert hB using 1; ring
    · refine ⟨a0 + 1, b0, ?_⟩; rw [hnorm]
      have h1' : α - ((a0 + 1 : ℤ) : ℝ) = -(1 - x) := by dsimp only [x]; push_cast; ring
      have h2' : β - (b0 : ℝ) = y := rfl
      rw [h1', h2']; convert hC using 1; ring

/-- **Part 3 of `Sec3PropStmt`:** Covering radius `≤ 23 / 9` for `gramB11`. -/
private lemma gramB11_covering_radius (b : Fin 4 → E4) (hG : gramMatrix b = gramB11) (x : E4) :
    ∃ n : Fin 4 → ℤ, ‖x - latticeShift b n‖ ^ 2 ≤ 23 / 9 := by
  have hinner : ∀ i j : Fin 4, ⟪b i, b j⟫_ℝ = gramB11 i j := fun i j =>
    congr_fun (congr_fun hG i) j
  have hdet : (gramMatrix b).det = 121 := by
    rw [hG]; unfold gramB11
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
      Fin.succAbove, Fin.lt_def, Fin.isValue]
    norm_num
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : (gramMatrix b).mulVec c = 0 := by
      ext i
      have h0 : ⟪b i, ∑ j : Fin 4, c j • b j⟫_ℝ = 0 := by rw [hc, inner_zero_right]
      rw [inner_sum] at h0
      simpa [Matrix.mulVec, dotProduct, gramMatrix, real_inner_smul_right, mul_comm] using h0
    have hunit : IsUnit (gramMatrix b).det := by rw [hdet]; norm_num
    have hinv := congrArg ((gramMatrix b)⁻¹.mulVec) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact congr_fun hinv
  let α : Fin 4 → ℝ := fun i => ⟪dualBasis b hli i, x⟫_ℝ
  have hx_eq : x = ∑ i : Fin 4, α i • b i := by
    let diff := x - ∑ i : Fin 4, α i • b i
    have hdiff0 : ∀ j : Fin 4, ⟪dualBasis b hli j, diff⟫_ℝ = 0 := fun j => by
      dsimp only [diff]; rw [inner_sub_right, inner_sum]
      simp only [real_inner_smul_right, dualBasis_inner, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, α, sub_self]
    have hspan_dual : Submodule.span ℝ (Set.range (dualBasis b hli)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card (dualBasis_linearIndependent b hli), Fintype.card_fin,
        finrank_euclideanSpace_fin]
    have hmem : diff ∈ Submodule.span ℝ (Set.range (dualBasis b hli)) := hspan_dual ▸ Submodule.mem_top
    have h0 : ⟪diff, diff⟫_ℝ = 0 := by
      refine Submodule.span_induction (p := fun y _ => ⟪y, diff⟫_ℝ = 0) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨j, rfl⟩; exact hdiff0 j
      · exact inner_zero_left diff
      · intro u v _ _ hu hv; rw [inner_add_left, hu, hv, add_zero]
      · intro r u _ hu; rw [real_inner_smul_left, hu, mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  let w2 : E4 := b 2 - (1 / 3 : ℝ) • b 0 + (1 / 6 : ℝ) • b 1
  let w3 : E4 := b 3 - (1 / 6 : ℝ) • b 0 + (1 / 3 : ℝ) • b 1
  have horth : ⟪b 0, w2⟫_ℝ = 0 ∧ ⟪b 1, w2⟫_ℝ = 0 ∧ ⟪b 0, w3⟫_ℝ = 0 ∧ ⟪b 1, w3⟫_ℝ = 0 := by
    have h00 := hinner 0 0; have h01 := hinner 0 1; have h10 := hinner 1 0; have h11 := hinner 1 1
    have h02 := hinner 0 2; have h12 := hinner 1 2; have h03 := hinner 0 3; have h13 := hinner 1 3
    simp only [gramB11, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h00 h01 h10 h11 h02 h12 h03 h13
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (dsimp only [w2, w3]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right,
        h00, h01, h10, h11, h02, h12, h03, h13]; norm_num)
  have hw_gram : ‖w2‖ ^ 2 = 11 / 3 ∧ ‖w3‖ ^ 2 = 11 / 3 ∧ ⟪w2, w3⟫_ℝ = 11 / 6 := by
    have h00 := hinner 0 0; have h01 := hinner 0 1; have h10 := hinner 1 0; have h11 := hinner 1 1
    have h20 := hinner 2 0; have h21 := hinner 2 1; have h30 := hinner 3 0; have h31 := hinner 3 1
    have h02 := hinner 0 2; have h12 := hinner 1 2; have h03 := hinner 0 3; have h13 := hinner 1 3
    have h22 := hinner 2 2; have h23 := hinner 2 3; have h33 := hinner 3 3
    simp only [gramB11, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h00 h01 h10 h11 h20 h21 h30 h31 h02 h12 h03 h13 h22 h23 h33
    refine ⟨?_, ?_, ?_⟩
    · rw [← real_inner_self_eq_norm_sq]; dsimp only [w2]
      simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, h00, h01, h10, h11, h20, h21, h02, h12, h22]
      norm_num
    · rw [← real_inner_self_eq_norm_sq]; dsimp only [w3]
      simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, h00, h01, h10, h11, h30, h31, h03, h13, h33]
      norm_num
    · dsimp only [w2, w3]
      simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, h00, h01, h10, h11, h20, h21, h03, h13, h23]
      norm_num
  let s : ℝ := Real.sqrt (12 / 11)
  have hs_sq : s ^ 2 = 12 / 11 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hw2'_norm : ‖s • w2‖ ^ 2 = 4 := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg hs_pos.le, hs_sq, hw_gram.1]; norm_num
  have hw3'_norm : ‖s • w3‖ ^ 2 = 4 := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg hs_pos.le, hs_sq, hw_gram.2.1]; norm_num
  have hw23'_in : ⟪s • w2, s • w3⟫_ℝ = 2 := by
    rw [real_inner_smul_left, real_inner_smul_right, hw_gram.2.2]
    have : s * (s * (11 / 6)) = s ^ 2 * (11 / 6) := by ring
    rw [this, hs_sq]; norm_num
  obtain ⟨n2, n3, hn23⟩ := planar_cover_4_u (s • w2) (s • w3) 2 (by norm_num) le_rfl
    hw2'_norm hw3'_norm hw23'_in (α 2) (α 3)
  have hproj_bd : ‖(α 2 - (n2 : ℝ)) • w2 + (α 3 - (n3 : ℝ)) • w3‖ ^ 2 ≤ 11 / 9 := by
    have hscale : ‖(α 2 - (n2 : ℝ)) • (s • w2) + (α 3 - (n3 : ℝ)) • (s • w3)‖ ^ 2 =
        (12 / 11) * ‖(α 2 - (n2 : ℝ)) • w2 + (α 3 - (n3 : ℝ)) • w3‖ ^ 2 := by
      have heq : (α 2 - (n2 : ℝ)) • (s • w2) + (α 3 - (n3 : ℝ)) • (s • w3) =
          s • ((α 2 - (n2 : ℝ)) • w2 + (α 3 - (n3 : ℝ)) • w3) := by module
      rw [heq, norm_smul, mul_pow, Real.norm_of_nonneg hs_pos.le, hs_sq]
    linarith
  let β0 : ℝ := α 0 + (1 / 3 : ℝ) * (α 2 - (n2 : ℝ)) + (1 / 6 : ℝ) * (α 3 - (n3 : ℝ))
  let β1 : ℝ := α 1 - (1 / 6 : ℝ) * (α 2 - (n2 : ℝ)) - (1 / 3 : ℝ) * (α 3 - (n3 : ℝ))
  have hb0_norm : ‖b 0‖ ^ 2 = 4 := by
    rw [← real_inner_self_eq_norm_sq, hinner 0 0]; simp [gramB11]
  have hb1_norm : ‖b 1‖ ^ 2 = 4 := by
    rw [← real_inner_self_eq_norm_sq, hinner 1 1]; simp [gramB11]
  have hb01_in : ⟪b 0, b 1⟫_ℝ = 2 := by
    rw [hinner 0 1]; simp [gramB11]
  obtain ⟨n0, n1, hn01⟩ := planar_cover_4_u (b 0) (b 1) 2 (by norm_num) le_rfl
    hb0_norm hb1_norm hb01_in β0 β1
  refine ⟨![n0, n1, n2, n3], ?_⟩
  let u1 : E4 := (β0 - (n0 : ℝ)) • b 0 + (β1 - (n1 : ℝ)) • b 1
  let u2 : E4 := (α 2 - (n2 : ℝ)) • w2 + (α 3 - (n3 : ℝ)) • w3
  have hdecomp : x - latticeShift b ![n0, n1, n2, n3] = u1 + u2 := by
    rw [hx_eq]; unfold latticeShift
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [u1, u2, β0, β1, w2, w3]
    module
  have hu_orth : ⟪u1, u2⟫_ℝ = 0 := by
    dsimp only [u1, u2]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      horth.1, horth.2.1, horth.2.2.1, horth.2.2.2]
    ring
  rw [hdecomp, norm_add_sq_real, hu_orth]
  linarith

/-! ## Part 3: Unimodular Primitive Basis Extension and Basis Changes -/

/-- Every nonzero integer vector `c : Fin (k + 1) → ℤ` is a positive integer multiple `g`
of the `0`-th column of a unimodular matrix `U ∈ GL_{k+1}(ℤ)`. -/
private lemma exists_gl_first_col :
    ∀ (k : ℕ) (c : Fin (k + 1) → ℤ), c ≠ 0 →
      ∃ (g : ℤ) (U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ),
        0 < g ∧ (U.det = 1 ∨ U.det = -1) ∧ ∀ i : Fin (k + 1), c i = g * U i 0 := by
  intro k
  induction k with
  | zero =>
    intro c hc
    have hc0 : c 0 ≠ 0 := fun h => hc (funext fun i => by fin_cases i; exact h)
    let s : ℤ := if 0 ≤ c 0 then 1 else -1
    refine ⟨|c 0|, Matrix.of fun _ _ => s, abs_pos.mpr hc0, ?_, ?_⟩
    · rw [Matrix.det_fin_one]
      change s = 1 ∨ s = -1
      dsimp only [s]; split_ifs <;> simp
    · intro i; fin_cases i
      change c 0 = |c 0| * s
      dsimp only [s]; split_ifs with h
      · rw [abs_of_nonneg h, mul_one]
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
  | succ k ih =>
    intro c hc
    let c' : Fin (k + 1) → ℤ := fun j => c j.succ
    by_cases hc' : c' = 0
    · have hc0 : c 0 ≠ 0 := by
        intro h0; apply hc; ext i
        refine Fin.cases h0 (fun j => congr_fun hc' j) i
      let s : ℤ := if 0 ≤ c 0 then 1 else -1
      let U : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ := Matrix.diagonal (Fin.cons s (fun _ => 1))
      refine ⟨|c 0|, U, abs_pos.mpr hc0, ?_, ?_⟩
      · have hdet : U.det = s := by
          dsimp only [U]
          rw [Matrix.det_diagonal, Fin.prod_univ_succ, Fin.cons_zero]
          simp
        rw [hdet]; dsimp only [s]; split_ifs <;> simp
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [U, Matrix.diagonal_apply_eq, Fin.cons_zero]
          dsimp only [s]; split_ifs with h
          · rw [abs_of_nonneg h, mul_one]
          · rw [abs_of_neg (lt_of_not_ge h)]; ring
        · have hj0 : c j.succ = 0 := congr_fun hc' j
          simp [U, hj0]
    · obtain ⟨g', V, hg'_pos, hV_det, hV_col⟩ := ih c' hc'
      let g : ℤ := (Int.gcd (c 0) g' : ℤ)
      have hg_pos : 0 < g := by
        dsimp only [g]
        exact_mod_cast Int.gcd_pos_of_ne_zero_right (c 0) hg'_pos.ne'
      let a₁ : ℤ := c 0 / g
      let b₁ : ℤ := g' / g
      have ha₁ : c 0 = g * a₁ := (Int.mul_ediv_cancel' (Int.gcd_dvd_left (c 0) g')).symm
      have hb₁ : g' = g * b₁ := (Int.mul_ediv_cancel' (Int.gcd_dvd_right (c 0) g')).symm
      let x : ℤ := Int.gcdA (c 0) g'
      let y : ℤ := Int.gcdB (c 0) g'
      have hbez : a₁ * x + b₁ * y = 1 := by
        have h := Int.gcd_eq_gcd_ab (c 0) g'
        change g = c 0 * x + g' * y at h
        rw [ha₁, hb₁] at h
        have hmul : g * (a₁ * x + b₁ * y) = g * 1 := by linarith
        exact mul_left_cancel₀ hg_pos.ne' hmul
      let B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ :=
        Matrix.of fun i j =>
          Fin.cases (Fin.cases 1 (fun _ => 0) j)
            (fun i' => Fin.cases 0 (fun j' => V i' j') j) i
      have hB_det : B.det = V.det := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have hrest : ∑ j : Fin (k + 1),
            (-1 : ℤ) ^ (j.succ : ℕ) * B 0 j.succ * (B.submatrix Fin.succ j.succ.succAbove).det = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have : B 0 j.succ = 0 := by simp [B]
          rw [this, mul_zero, zero_mul]
        rw [hrest, add_zero]
        have h00 : B 0 0 = 1 := by simp [B]
        have hsub : B.submatrix Fin.succ (0 : Fin (k + 2)).succAbove = V := by
          ext i j; simp [B, Fin.succAbove_zero]
        rw [h00, hsub]; simp
      let W : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ :=
        Matrix.of fun i j =>
          if i = 0 ∧ j = 0 then a₁
          else if i = 0 ∧ j = 1 then -y
          else if i = 1 ∧ j = 0 then b₁
          else if i = 1 ∧ j = 1 then x
          else if i = j then 1 else 0
      have hW_det : W.det = 1 := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have hrest : ∑ j : Fin k,
            (-1 : ℤ) ^ (j.succ.succ : ℕ) * W 0 j.succ.succ *
              (W.submatrix Fin.succ j.succ.succ.succAbove).det = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne0 : j.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
          have hne1 : j.succ.succ ≠ (1 : Fin (k + 2)) := by
            intro h; have := congrArg Fin.val h; simp at this
          have : W 0 j.succ.succ = 0 := by simp [W, hne0, hne1, hne0.symm]
          rw [this, mul_zero, zero_mul]
        rw [hrest, add_zero]
        have hW00 : W 0 0 = a₁ := by simp [W]
        have hW01 : W 0 (0 : Fin (k + 1)).succ = -y := by
          have h01 : (0 : Fin (k + 1)).succ = (1 : Fin (k + 2)) := rfl
          rw [h01]; simp [W]
        have hsub0 : W.submatrix Fin.succ (0 : Fin (k + 2)).succAbove =
            Matrix.diagonal (Fin.cons x (fun _ => 1)) := by
          ext i j
          simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.diagonal]
          refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
          · simp [W]
          · have hne1 : j'.succ.succ ≠ (1 : Fin (k + 2)) := by
              intro h; have := congrArg Fin.val h; simp at this
            simp [W, Fin.succ_ne_zero, (Fin.succ_ne_zero j').symm, hne1, hne1.symm]
          · have hne1 : i'.succ.succ ≠ (1 : Fin (k + 2)) := by
              intro h; have := congrArg Fin.val h; simp at this
            simp [W, Fin.succ_ne_zero, hne1]
          · have hne1i : i'.succ.succ ≠ (1 : Fin (k + 2)) := by
              intro h; have := congrArg Fin.val h; simp at this
            have hne1j : j'.succ.succ ≠ (1 : Fin (k + 2)) := by
              intro h; have := congrArg Fin.val h; simp at this
            by_cases hij : i' = j'
            · subst hij; simp [W, Fin.succ_ne_zero, hne1i]
            · have hne : i'.succ.succ ≠ j'.succ.succ := fun h =>
                hij (Fin.succ_injective _ (Fin.succ_injective _ h))
              simp [W, Fin.succ_ne_zero, hne1i, hne1j, hne, hij]
        have hsub1 : W.submatrix Fin.succ ((0 : Fin (k + 1)).succ).succAbove =
            Matrix.diagonal (Fin.cons b₁ (fun _ => 1)) := by
          ext i j
          simp only [Matrix.submatrix_apply, Matrix.diagonal]
          have h1succ0 : ((0 : Fin (k + 1)).succ).succAbove (0 : Fin (k + 1)) = 0 := by
            simp [Fin.succAbove]
          have h1succS : ∀ j' : Fin k, ((0 : Fin (k + 1)).succ).succAbove j'.succ = j'.succ.succ := by
            intro j'
            simp only [Fin.succAbove]
            split_ifs with h
            · exfalso; have : j'.succ.castSucc.val < ((0 : Fin (k + 1)).succ).val := h
              simp at this
            · rfl
          refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
          · rw [h1succ0]; simp [W]
          · rw [h1succS j']
            have hne1 : j'.succ.succ ≠ (1 : Fin (k + 2)) := by
              intro h; have := congrArg Fin.val h; simp at this
            simp [W, Fin.succ_ne_zero, (Fin.succ_ne_zero j').symm, hne1, hne1.symm]
          · rw [h1succ0]
            have hne1 : i'.succ.succ ≠ (1 : Fin (k + 2)) := by
              intro h; have := congrArg Fin.val h; simp at this
            simp [W, Fin.succ_ne_zero, hne1]
          · rw [h1succS j']
            have hne1i : i'.succ.succ ≠ (1 : Fin (k + 2)) := by
              intro h; have := congrArg Fin.val h; simp at this
            have hne1j : j'.succ.succ ≠ (1 : Fin (k + 2)) := by
              intro h; have := congrArg Fin.val h; simp at this
            by_cases hij : i' = j'
            · subst hij; simp [W, Fin.succ_ne_zero, hne1i]
            · have hne : i'.succ.succ ≠ j'.succ.succ := fun h =>
                hij (Fin.succ_injective _ (Fin.succ_injective _ h))
              simp [W, Fin.succ_ne_zero, hne1i, hne1j, hne, hij]
        rw [hW00, hW01, hsub0, hsub1, Matrix.det_diagonal, Matrix.det_diagonal]
        simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const_one, mul_one,
          Fin.val_zero, pow_zero, one_mul, Fin.val_succ, zero_add, pow_one]
        linarith
      refine ⟨g, B * W, hg_pos, ?_, ?_⟩
      · rw [Matrix.det_mul, hB_det, hW_det, mul_one]; exact hV_det
      · intro i
        rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have hWtail : ∀ j : Fin k, W j.succ.succ 0 = 0 := fun j => by
          have hne1 : j.succ.succ ≠ (1 : Fin (k + 2)) := by
            intro h; have := congrArg Fin.val h; simp at this
          simp [W, Fin.succ_ne_zero, hne1]
        have hsum0 : ∑ j : Fin k, B i j.succ.succ * W j.succ.succ 0 = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hWtail j, mul_zero]
        rw [hsum0, add_zero]
        have hW00 : W 0 0 = a₁ := by simp [W]
        have hW10 : W (0 : Fin (k + 1)).succ 0 = b₁ := by
          have h01 : (0 : Fin (k + 1)).succ = (1 : Fin (k + 2)) := rfl
          rw [h01]; simp [W]
        rw [hW00, hW10]
        refine Fin.cases ?_ (fun i' => ?_) i
        · have hB00 : B 0 0 = 1 := rfl
          have hB01 : B 0 (0 : Fin (k + 1)).succ = 0 := rfl
          rw [hB00, hB01]; linarith
        · have hBi0 : B i'.succ 0 = 0 := rfl
          have hBi1 : B i'.succ (0 : Fin (k + 1)).succ = V i' 0 := rfl
          rw [hBi0, hBi1, zero_mul, zero_add]
          have hcol := hV_col i'
          change c i'.succ = g' * V i' 0 at hcol
          rw [hcol, hb₁]; ring

/-- Transform a 4-vector basis `b` by a `4 × 4` real matrix `M` (`b' j = ∑ i, M i j • b i`). -/
private def transformBasis (b : Fin 4 → E4) (M : Matrix (Fin 4) (Fin 4) ℝ) : Fin 4 → E4 :=
  fun j => ∑ i : Fin 4, M i j • b i

private lemma gramMatrix_transformBasis (b : Fin 4 → E4) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    gramMatrix (transformBasis b M) = Mᵀ * gramMatrix b * M := by
  ext i j
  change ⟪∑ r : Fin 4, M r i • b r, ∑ s : Fin 4, M s j • b s⟫_ℝ = _
  rw [sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right,
    Matrix.mul_apply, Matrix.transpose_apply, gramMatrix, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => by ring

private lemma linearIndependent_transformBasis (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M.det ≠ 0) :
    LinearIndependent ℝ (transformBasis b M) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hlin : ∑ i : Fin 4, (M.mulVec c i) • b i = 0 := by
    rw [← hc]; unfold transformBasis
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul]
    congr 1; simp [Matrix.mulVec, dotProduct, mul_comm]
  have hmul : M.mulVec c = 0 := funext (Fintype.linearIndependent_iff.mp hb (M.mulVec c) hlin)
  have hinv := congrArg M⁻¹.mulVec hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM.isUnit, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  exact congr_fun hinv

private lemma det_gramMatrix_transformBasis (b : Fin 4 → E4) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (gramMatrix (transformBasis b M)).det = M.det ^ 2 * (gramMatrix b).det := by
  rw [gramMatrix_transformBasis, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- A unimodular integer change of basis `U ∈ GL₄(ℤ)` preserves `LinearIndependent`,
`latticeSpan`, `(gramMatrix ·).det`, and `EvenIntegralBasis`. -/
private lemma unimodular_basis_props (b : Fin 4 → E4) (U : Matrix (Fin 4) (Fin 4) ℤ)
    (hU : U.det = 1 ∨ U.det = -1) :
    let UR : Matrix (Fin 4) (Fin 4) ℝ := U.map (Int.cast : ℤ → ℝ)
    let b' := transformBasis b UR
    UR.det ^ 2 = 1 ∧
    (LinearIndependent ℝ b → LinearIndependent ℝ b') ∧
    latticeSpan b' = latticeSpan b ∧
    (gramMatrix b').det = (gramMatrix b).det ∧
    (EvenIntegralBasis b → EvenIntegralBasis b') := by
  intro UR b'
  have hUR_det : UR.det = (U.det : ℝ) := by
    have hmap : UR = (Int.castRingHom ℝ).mapMatrix U := rfl
    rw [hmap, ← RingHom.map_det]; rfl
  have hdet_sq : UR.det ^ 2 = 1 := by
    rw [hUR_det]; rcases hU with h | h <;> simp [h]
  have hUR_ne : UR.det ≠ 0 := by intro h; rw [h] at hdet_sq; norm_num at hdet_sq
  have hspan : latticeSpan b' = latticeSpan b := by
    ext v
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨U.mulVec n, ?_⟩
      unfold latticeShift b' transformBasis
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, UR, Matrix.map_apply]
      refine Finset.sum_congr rfl fun j _ => by ring
    · rintro ⟨m, rfl⟩
      let Uinv : Matrix (Fin 4) (Fin 4) ℤ := U.det • U.adjugate
      have hUUinv : U * Uinv = 1 := by
        dsimp only [Uinv]
        rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
        rcases hU with h | h <;> simp [h]
      refine ⟨Uinv.mulVec m, ?_⟩
      have hvec : U.mulVec (Uinv.mulVec m) = m := by
        rw [Matrix.mulVec_mulVec, hUUinv, Matrix.one_mulVec]
      unfold latticeShift b' transformBasis
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      conv_lhs => rw [← hvec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, UR, Matrix.map_apply]
      refine Finset.sum_congr rfl fun j _ => by ring
  refine ⟨hdet_sq, fun hli => linearIndependent_transformBasis b hli UR hUR_ne, hspan, ?_, ?_⟩
  · rw [det_gramMatrix_transformBasis, hdet_sq, one_mul]
  · intro hb
    refine ⟨linearIndependent_transformBasis b hb.1 UR hUR_ne, ?_, ?_⟩
    · intro i
      have hmem : b' i ∈ latticeSpan b := by
        rw [← hspan]
        exact ⟨fun j => if j = i then 1 else 0, by simp [latticeShift]⟩
      exact even_norm_sq_of_mem hb hmem
    · intro i j
      have hi : b' i ∈ latticeSpan b := by
        rw [← hspan]; exact ⟨fun k => if k = i then 1 else 0, by simp [latticeShift]⟩
      have hj : b' j ∈ latticeSpan b := by
        rw [← hspan]; exact ⟨fun k => if k = j then 1 else 0, by simp [latticeShift]⟩
      exact int_inner_of_mem hb hi hj

private lemma dualLattice_eq_of_latticeSpan_eq {b b' : Fin 4 → E4}
    (h : latticeSpan b' = latticeSpan b) : dualLattice b' = dualLattice b := by
  ext w
  constructor
  · intro hw i
    have hbi : b i ∈ latticeSpan b' := by
      rw [h]; exact ⟨fun k => if k = i then 1 else 0, by simp [latticeShift]⟩
    obtain ⟨n, hn⟩ := hbi
    choose m hm using hw
    refine ⟨∑ j : Fin 4, n j * m j, ?_⟩
    rw [hn]; unfold latticeShift
    rw [inner_sum]
    simp only [real_inner_smul_right, hm, Int.cast_sum, Int.cast_mul]
  · intro hw i
    have hbi : b' i ∈ latticeSpan b := by
      rw [← h]; exact ⟨fun k => if k = i then 1 else 0, by simp [latticeShift]⟩
    obtain ⟨n, hn⟩ := hbi
    choose m hm using hw
    refine ⟨∑ j : Fin 4, n j * m j, ?_⟩
    rw [hn]; unfold latticeShift
    rw [inner_sum]
    simp only [real_inner_smul_right, hm, Int.cast_sum, Int.cast_mul]

/-- Lower bound `4 ≤ ‖v‖²` for every nonzero `v ∈ latticeSpan b`. -/
private lemma min_norm_sq_of_mem {b : Fin 4 → E4}
    (hmin : ∀ n : Fin 4 → ℤ, n ≠ 0 → 4 ≤ ‖latticeShift b n‖ ^ 2)
    {v : E4} (hv : v ∈ latticeSpan b) (hv0 : v ≠ 0) : (4 : ℝ) ≤ ‖v‖ ^ 2 := by
  obtain ⟨n, rfl⟩ := hv
  refine hmin n (fun hn => hv0 ?_)
  subst hn; simp [latticeShift]

/-- Even integer `‖v‖²` in `[4, 6)` must equal `4`. -/
private lemma norm_sq_eq_four_of_lt_six {b : Fin 4 → E4} (hb : EvenIntegralBasis b)
    (hmin : ∀ n : Fin 4 → ℤ, n ≠ 0 → 4 ≤ ‖latticeShift b n‖ ^ 2)
    {v : E4} (hv : v ∈ latticeSpan b) (hv0 : v ≠ 0) (hlt : ‖v‖ ^ 2 < 6) : ‖v‖ ^ 2 = 4 := by
  have hge : 4 ≤ ‖v‖ ^ 2 := min_norm_sq_of_mem hmin hv hv0
  obtain ⟨k, hk⟩ := even_norm_sq_of_mem hb hv
  have hk2 : k = 2 := by
    have h1 : (4 : ℝ) ≤ 2 * (k : ℝ) := by linarith
    have h2 : 2 * (k : ℝ) < 6 := by linarith
    have h1Z : (2 : ℤ) ≤ k := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (k : ℝ))
    have h2Z : k < 3 := by exact_mod_cast (by linarith : (k : ℝ) < 3)
    omega
  rw [hk, hk2]; norm_num

/-! ## Part 4: Successive Short Vectors and `sec3_proposition` -/

/-- Step 1 of successive short vectors: find a basis `b1` of `H` with `‖b1 0‖² = 4`. -/
private lemma exists_short_vec1_basis (hG : G_LatticeMinBounds)
    (b : Fin 4 → E4) (hb : EvenIntegralBasis b) (p : ℕ) (hp : p ≤ 13)
    (hdet : (gramMatrix b).det = (p : ℝ) ^ 2)
    (hmin : ∀ n : Fin 4 → ℤ, n ≠ 0 → 4 ≤ ‖latticeShift b n‖ ^ 2) :
    ∃ b1 : Fin 4 → E4,
      LinearIndependent ℝ b1 ∧ latticeSpan b1 = latticeSpan b ∧
      (gramMatrix b1).det = (p : ℝ) ^ 2 ∧ ‖b1 0‖ ^ 2 = 4 := by
  have hp_real : (p : ℝ) ≤ 13 := by exact_mod_cast hp
  obtain ⟨c1, hc1_ne, hc1_bd⟩ := hG.2.2.1 b hb.1
  obtain ⟨g1, U1, hg1_pos, hU1_det, hU1_col⟩ := exists_gl_first_col 3 c1 hc1_ne
  have h1_props := unimodular_basis_props b U1 hU1_det
  let b1 := transformBasis b (U1.map (Int.cast : ℤ → ℝ))
  have hb1_li : LinearIndependent ℝ b1 := h1_props.2.1 hb.1
  have hb1_span : latticeSpan b1 = latticeSpan b := h1_props.2.2.1
  have hb1_det : (gramMatrix b1).det = (p : ℝ) ^ 2 := by rw [h1_props.2.2.2.1, hdet]
  have hb1_0_mem : b1 0 ∈ latticeSpan b := by
    rw [← hb1_span]; exact ⟨fun j => if j = 0 then 1 else 0, by simp [latticeShift]⟩
  have hb1_0_norm : ‖b1 0‖ ^ 2 = 4 := by
    have hshift : ∑ i : Fin 4, (c1 i : ℝ) • b i = (g1 : ℝ) • b1 0 := by
      dsimp only [b1, transformBasis]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, Matrix.map_apply, hU1_col i]; push_cast; rfl
    have hg1_ge : (1 : ℝ) ≤ (g1 : ℝ) := by exact_mod_cast hg1_pos
    have hg1_sq : (1 : ℝ) ≤ (g1 : ℝ) ^ 2 := by nlinarith
    have hle_g : ‖b1 0‖ ^ 2 ≤ ‖∑ i : Fin 4, (c1 i : ℝ) • b i‖ ^ 2 := by
      rw [hshift, norm_smul, mul_pow, Real.norm_of_nonneg (by linarith)]
      nlinarith [sq_nonneg ‖b1 0‖]
    have hpow4 : (‖b1 0‖ ^ 2) ^ 4 ≤ 4 * (p : ℝ) ^ 2 := by
      calc (‖b1 0‖ ^ 2) ^ 4 ≤ (‖∑ i : Fin 4, (c1 i : ℝ) • b i‖ ^ 2) ^ 4 :=
            pow_le_pow_left₀ (sq_nonneg _) hle_g 4
        _ ≤ 4 * (gramMatrix b).det := hc1_bd
        _ = 4 * (p : ℝ) ^ 2 := by rw [hdet]
    have hlt6 : ‖b1 0‖ ^ 2 < 6 := by
      by_contra hge; push Not at hge
      have : (6 : ℝ) ^ 4 ≤ (‖b1 0‖ ^ 2) ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
      nlinarith
    exact norm_sq_eq_four_of_lt_six hb hmin hb1_0_mem (hb1_li.ne_zero 0) hlt6
  exact ⟨b1, hb1_li, hb1_span, hb1_det, hb1_0_norm⟩

/-- Step 2: from `b1` with `‖b1 0‖² = 4`, produce `b2` with `‖b2 0‖² = ‖b2 1‖² = 4` and
`0 ≤ ⟪b2 0, b2 1⟫ ≤ 2`. -/
private lemma exists_short_pair_basis (hG : G_LatticeMinBounds)
    (b b1 : Fin 4 → E4) (hb : EvenIntegralBasis b) (p : ℕ) (hp : p ≤ 13)
    (hmin : ∀ n : Fin 4 → ℤ, n ≠ 0 → 4 ≤ ‖latticeShift b n‖ ^ 2)
    (hb1_li : LinearIndependent ℝ b1) (hb1_span : latticeSpan b1 = latticeSpan b)
    (hb1_det : (gramMatrix b1).det = (p : ℝ) ^ 2) (hb1_0_norm : ‖b1 0‖ ^ 2 = 4) :
    ∃ b2 : Fin 4 → E4,
      LinearIndependent ℝ b2 ∧ latticeSpan b2 = latticeSpan b ∧
      (gramMatrix b2).det = (p : ℝ) ^ 2 ∧
      ‖b2 0‖ ^ 2 = 4 ∧ ‖b2 1‖ ^ 2 = 4 ∧ 0 ≤ ⟪b2 0, b2 1⟫_ℝ ∧ ⟪b2 0, b2 1⟫_ℝ ≤ 2 := by
  have hp_real : (p : ℝ) ≤ 13 := by exact_mod_cast hp
  let v₁ : E4 := b1 0
  let π₁ : E4 → E4 := fun x => x - (⟪x, v₁⟫_ℝ / 4) • v₁
  have hπ₁_orth : ∀ x : E4, ⟪π₁ x, v₁⟫_ℝ = 0 := fun x => by
    dsimp only [π₁]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hb1_0_norm]; ring
  have hπ₁_pyth : ∀ x : E4, ‖x‖ ^ 2 = ‖π₁ x‖ ^ 2 + ⟪x, v₁⟫_ℝ ^ 2 / 4 := fun x => by
    have hx : x = π₁ x + (⟪x, v₁⟫_ℝ / 4) • v₁ := by dsimp only [π₁]; abel
    conv_lhs => rw [hx]
    rw [norm_add_sq_real, real_inner_smul_right, hπ₁_orth x, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, hb1_0_norm]
    ring
  have hπ₁_lin : ∀ (a : Fin 3 → ℝ) (w : Fin 3 → E4),
      π₁ (∑ j : Fin 3, a j • w j) = ∑ j : Fin 3, a j • π₁ (w j) := fun a w => by
    dsimp only [π₁]
    rw [sum_inner]
    simp_rw [real_inner_smul_left, Finset.sum_div, Finset.sum_smul, smul_sub, smul_smul,
      Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_; ring_nf
  let p₂ : Fin 3 → E4 := fun j => π₁ (b1 j.succ)
  let T1 : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, -(⟪b1 1, v₁⟫_ℝ / 4), -(⟪b1 2, v₁⟫_ℝ / 4), -(⟪b1 3, v₁⟫_ℝ / 4);
       0, 1, 0, 0;
       0, 0, 1, 0;
       0, 0, 0, 1]
  have hT1_det : T1.det = 1 := by
    dsimp only [T1]; rw [det_upper4]; ring
  have hT1_eq : transformBasis b1 T1 = Fin.cons v₁ p₂ := by
    funext j
    match j with
    | 0 =>
      dsimp only [transformBasis, T1, v₁]
      simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, one_smul, zero_smul, add_zero, Fin.cons_zero]
    | 1 =>
      dsimp only [transformBasis, T1, p₂, π₁, v₁]
      simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, one_smul, zero_smul, add_zero]
      change (-(⟪b1 1, b1 0⟫_ℝ / 4)) • b1 0 + b1 1 = b1 1 - (⟪b1 1, b1 0⟫_ℝ / 4) • b1 0
      module
    | 2 =>
      dsimp only [transformBasis, T1, p₂, π₁, v₁]
      simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, one_smul, zero_smul, add_zero]
      change (-(⟪b1 2, b1 0⟫_ℝ / 4)) • b1 0 + b1 2 = b1 2 - (⟪b1 2, b1 0⟫_ℝ / 4) • b1 0
      module
    | 3 =>
      dsimp only [transformBasis, T1, p₂, π₁, v₁]
      simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, one_smul, zero_smul, add_zero]
      change (-(⟪b1 3, b1 0⟫_ℝ / 4)) • b1 0 + b1 3 = b1 3 - (⟪b1 3, b1 0⟫_ℝ / 4) • b1 0
      module
  have hp₂_li : LinearIndependent ℝ p₂ := by
    have hcons := linearIndependent_transformBasis b1 hb1_li T1 (by rw [hT1_det]; norm_num)
    rw [hT1_eq] at hcons
    exact hcons.comp Fin.succ (Fin.succ_injective _)
  have hp₂_det : (gramMatrix p₂).det = (p : ℝ) ^ 2 / 4 := by
    have hdet_cons : (gramMatrix (Fin.cons v₁ p₂)).det = (p : ℝ) ^ 2 := by
      rw [← hT1_eq, det_gramMatrix_transformBasis, hT1_det, one_pow, one_mul, hb1_det]
    have hblock : (gramMatrix (Fin.cons v₁ p₂)).det = 4 * (gramMatrix p₂).det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have h00 : gramMatrix (Fin.cons v₁ p₂) 0 0 = 4 := by
        change ⟪v₁, v₁⟫_ℝ = 4; rw [real_inner_self_eq_norm_sq, hb1_0_norm]
      have h0s : ∀ j : Fin 3, gramMatrix (Fin.cons v₁ p₂) 0 j.succ = 0 := fun j => by
        change ⟪v₁, p₂ j⟫_ℝ = 0; rw [real_inner_comm]; exact hπ₁_orth _
      have hrest : ∑ j : Fin 3, (-1 : ℝ) ^ (j.succ : ℕ) * gramMatrix (Fin.cons v₁ p₂) 0 j.succ *
          ((gramMatrix (Fin.cons v₁ p₂)).submatrix Fin.succ j.succ.succAbove).det = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [h0s j, mul_zero, zero_mul]
      have hsub : (gramMatrix (Fin.cons v₁ p₂)).submatrix Fin.succ (0 : Fin 4).succAbove = gramMatrix p₂ := by
        ext i j; simp [gramMatrix, Fin.succAbove_zero]
      rw [hrest, add_zero, h00, hsub]; simp
    linarith
  obtain ⟨c2, hc2_ne, hc2_bd⟩ := hG.2.1 p₂ hp₂_li
  obtain ⟨g2, V2, hg2_pos, hV2_det, hV2_col⟩ := exists_gl_first_col 2 c2 hc2_ne
  let U2 : Matrix (Fin 4) (Fin 4) ℤ :=
    !![1, 0, 0, 0;
       0, V2 0 0, V2 0 1, V2 0 2;
       0, V2 1 0, V2 1 1, V2 1 2;
       0, V2 2 0, V2 2 1, V2 2 2]
  have hU2_det : U2.det = 1 ∨ U2.det = -1 := by
    have hV2 : V2.det =
        V2 0 0 * V2 1 1 * V2 2 2 - V2 0 0 * V2 1 2 * V2 2 1 - V2 1 1 * V2 2 0 * V2 0 2 -
        V2 2 2 * V2 0 1 * V2 1 0 + V2 1 2 * V2 0 1 * V2 2 0 + V2 2 1 * V2 1 0 * V2 0 2 := by
      have := Matrix.det_fin_three (V2 : Matrix (Fin 3) (Fin 3) ℤ)
      linarith
    have hdet2 : U2.det = V2.det := by
      rw [hV2]; dsimp only [U2]
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num; ring
    rw [hdet2]; exact hV2_det
  have h2a_props := unimodular_basis_props b1 U2 hU2_det
  let b1' := transformBasis b1 (U2.map (Int.cast : ℤ → ℝ))
  have hb1'_0 : b1' 0 = v₁ := by
    dsimp only [b1', transformBasis, U2, v₁]
    simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_one, zero_smul, one_smul, add_zero]
  have hb1'_1_proj : ‖π₁ (b1' 1)‖ ^ 2 < 5 := by
    have hb1'_1 : b1' 1 = ∑ j : Fin 3, (V2 j 0 : ℝ) • b1 j.succ := by
      dsimp only [b1', transformBasis, U2]
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, Matrix.map_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, zero_smul, zero_add]
      rfl
    have hshift : ∑ j : Fin 3, (c2 j : ℝ) • p₂ j = (g2 : ℝ) • π₁ (b1' 1) := by
      rw [hb1'_1, hπ₁_lin, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, hV2_col j]; push_cast; rfl
    have hg2_ge : (1 : ℝ) ≤ (g2 : ℝ) := by exact_mod_cast hg2_pos
    have hg2_sq : (1 : ℝ) ≤ (g2 : ℝ) ^ 2 := by nlinarith
    have hle_g : ‖π₁ (b1' 1)‖ ^ 2 ≤ ‖∑ j : Fin 3, (c2 j : ℝ) • p₂ j‖ ^ 2 := by
      rw [hshift, norm_smul, mul_pow, Real.norm_of_nonneg (by linarith)]
      nlinarith [sq_nonneg ‖π₁ (b1' 1)‖]
    have hpow3 : (‖π₁ (b1' 1)‖ ^ 2) ^ 3 ≤ (p : ℝ) ^ 2 / 2 := by
      calc (‖π₁ (b1' 1)‖ ^ 2) ^ 3 ≤ (‖∑ j : Fin 3, (c2 j : ℝ) • p₂ j‖ ^ 2) ^ 3 :=
            pow_le_pow_left₀ (sq_nonneg _) hle_g 3
        _ ≤ 2 * (gramMatrix p₂).det := hc2_bd
        _ = (p : ℝ) ^ 2 / 2 := by rw [hp₂_det]; ring
    by_contra hge; push Not at hge
    have : (5 : ℝ) ^ 3 ≤ (‖π₁ (b1' 1)‖ ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
    nlinarith
  let k2 : ℤ := round (⟪b1' 1, v₁⟫_ℝ / 4)
  let s2 : ℤ := if 0 ≤ ⟪b1' 1 - (k2 : ℝ) • v₁, v₁⟫_ℝ then 1 else -1
  let U2s : Matrix (Fin 4) (Fin 4) ℤ :=
    !![1, -s2 * k2, 0, 0;
       0, s2, 0, 0;
       0, 0, 1, 0;
       0, 0, 0, 1]
  have hU2s_det : U2s.det = 1 ∨ U2s.det = -1 := by
    dsimp only [U2s]; rw [det_upper4]
    simp only [one_mul, mul_one]; dsimp only [s2]; split_ifs <;> simp
  have h2b_props := unimodular_basis_props b1' U2s hU2s_det
  let b2 := transformBasis b1' (U2s.map (Int.cast : ℤ → ℝ))
  have hb2_li : LinearIndependent ℝ b2 := h2b_props.2.1 (h2a_props.2.1 hb1_li)
  have hb2_span : latticeSpan b2 = latticeSpan b :=
    h2b_props.2.2.1.trans (h2a_props.2.2.1.trans hb1_span)
  have hb2_det : (gramMatrix b2).det = (p : ℝ) ^ 2 := by
    rw [h2b_props.2.2.2.1, h2a_props.2.2.2.1, hb1_det]
  have hb2_0 : b2 0 = v₁ := by
    dsimp only [b2, transformBasis, U2s]
    simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_one, zero_smul, one_smul,
      add_zero, hb1'_0]
  have hb2_1_eq : b2 1 = (s2 : ℝ) • (b1' 1 - (k2 : ℝ) • v₁) := by
    dsimp only [b2, transformBasis, U2s]
    simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, zero_smul, add_zero, hb1'_0]
    push_cast; module
  have hb2_1_mem : b2 1 ∈ latticeSpan b := by
    rw [← hb2_span]; exact ⟨fun j => if j = 1 then 1 else 0, by simp [latticeShift]⟩
  have hb2_1_in_bd : 0 ≤ ⟪v₁, b2 1⟫_ℝ ∧ ⟪v₁, b2 1⟫_ℝ ≤ 2 := by
    have hround : |⟪b1' 1, v₁⟫_ℝ / 4 - (k2 : ℝ)| ≤ 1 / 2 := by
      simpa [k2, abs_sub_comm] using abs_sub_round (⟪b1' 1, v₁⟫_ℝ / 4)
    have hinner_diff : ⟪b1' 1 - (k2 : ℝ) • v₁, v₁⟫_ℝ = 4 * (⟪b1' 1, v₁⟫_ℝ / 4 - (k2 : ℝ)) := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hb1_0_norm]; ring
    have habs : |⟪b1' 1 - (k2 : ℝ) • v₁, v₁⟫_ℝ| ≤ 2 := by
      rw [hinner_diff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    rw [real_inner_comm, hb2_1_eq, real_inner_smul_left]
    dsimp only [s2]; split_ifs with h
    · push_cast; rw [one_mul]; exact ⟨h, (abs_le.mp habs).2⟩
    · push_cast; constructor <;> linarith [(abs_le.mp habs).1]
  have hb2_1_norm : ‖b2 1‖ ^ 2 = 4 := by
    have hproj_eq : ‖π₁ (b2 1)‖ ^ 2 = ‖π₁ (b1' 1)‖ ^ 2 := by
      have h1 : π₁ (b2 1) = (s2 : ℝ) • π₁ (b1' 1) := by
        rw [hb2_1_eq]; dsimp only [π₁]
        rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hb1_0_norm]
        module
      rw [h1, norm_smul, mul_pow]
      have hs2_sq : ‖(s2 : ℝ)‖ ^ 2 = 1 := by dsimp only [s2]; split_ifs <;> norm_num
      rw [hs2_sq, one_mul]
    have hlt6 : ‖b2 1‖ ^ 2 < 6 := by
      rw [hπ₁_pyth (b2 1), hproj_eq, real_inner_comm v₁ (b2 1)]
      nlinarith [hb2_1_in_bd.1, hb2_1_in_bd.2]
    exact norm_sq_eq_four_of_lt_six hb hmin hb2_1_mem (hb2_li.ne_zero 1) hlt6
  exact ⟨b2, hb2_li, hb2_span, hb2_det, by rw [hb2_0]; exact hb1_0_norm, hb2_1_norm,
    by rw [hb2_0]; exact hb2_1_in_bd.1, by rw [hb2_0]; exact hb2_1_in_bd.2⟩

/-- Step 3: from `b2` with `‖b2 0‖² = ‖b2 1‖² = 4` and `0 ≤ ⟪b2 0, b2 1⟫ ≤ 2`, produce `b3`
with `‖b3 0‖² = ‖b3 1‖² = ‖b3 2‖² = 4`. -/
private lemma exists_short_triple_basis (hG : G_LatticeMinBounds)
    (b : Fin 4 → E4) (hb : EvenIntegralBasis b) (p : ℕ) (hp : p ≤ 13)
    (hdet : (gramMatrix b).det = (p : ℝ) ^ 2)
    (hmin : ∀ n : Fin 4 → ℤ, n ≠ 0 → 4 ≤ ‖latticeShift b n‖ ^ 2) :
    ∃ b3 : Fin 4 → E4,
      LinearIndependent ℝ b3 ∧ latticeSpan b3 = latticeSpan b ∧
      (gramMatrix b3).det = (p : ℝ) ^ 2 ∧
      ‖b3 0‖ ^ 2 = 4 ∧ ‖b3 1‖ ^ 2 = 4 ∧ ‖b3 2‖ ^ 2 = 4 := by
  have hp_real : (p : ℝ) ≤ 13 := by exact_mod_cast hp
  obtain ⟨b1, hb1_li, hb1_span, hb1_det, hb1_0_norm⟩ :=
    exists_short_vec1_basis hG b hb p hp hdet hmin
  obtain ⟨b2, hb2_li, hb2_span, hb2_det, hb2_0_norm, hb2_1_norm, hu0, hu2⟩ :=
    exists_short_pair_basis hG b b1 hb p hp hmin hb1_li hb1_span hb1_det hb1_0_norm
  let v₁ : E4 := b2 0
  let v₂ : E4 := b2 1
  let u : ℝ := ⟪v₁, v₂⟫_ℝ
  have hv1_mem : v₁ ∈ latticeSpan b := by
    rw [← hb2_span]; exact ⟨fun j => if j = 0 then 1 else 0, by simp [latticeShift, v₁]⟩
  have hv2_mem : v₂ ∈ latticeSpan b := by
    rw [← hb2_span]; exact ⟨fun j => if j = 1 then 1 else 0, by simp [latticeShift, v₂]⟩
  have hu_int : ∃ uZ : ℤ, u = (uZ : ℝ) := int_inner_of_mem hb hv1_mem hv2_mem
  let D12 : ℝ := 16 - u ^ 2
  have hD12_pos : 0 < D12 := by dsimp only [D12]; nlinarith
  let α12 : E4 → ℝ := fun x => (4 * ⟪x, v₁⟫_ℝ - u * ⟪x, v₂⟫_ℝ) / D12
  let β12 : E4 → ℝ := fun x => (-u * ⟪x, v₁⟫_ℝ + 4 * ⟪x, v₂⟫_ℝ) / D12
  let π₁₂ : E4 → E4 := fun x => x - α12 x • v₁ - β12 x • v₂
  have hv1_norm : ‖v₁‖ ^ 2 = 4 := hb2_0_norm
  have hv2_norm : ‖v₂‖ ^ 2 = 4 := hb2_1_norm
  have hD12_ne : 16 - u ^ 2 ≠ 0 := hD12_pos.ne'
  have hπ₁₂_orth1 : ∀ x : E4, ⟪π₁₂ x, v₁⟫_ℝ = 0 := fun x => by
    dsimp only [π₁₂, α12, β12, D12]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv1_norm, real_inner_comm v₁ v₂]
    change ⟪x, v₁⟫_ℝ - (4 * ⟪x, v₁⟫_ℝ - u * ⟪x, v₂⟫_ℝ) / (16 - u ^ 2) * 4 -
      (-u * ⟪x, v₁⟫_ℝ + 4 * ⟪x, v₂⟫_ℝ) / (16 - u ^ 2) * u = 0
    field_simp [hD12_ne]; ring
  have hπ₁₂_orth2 : ∀ x : E4, ⟪π₁₂ x, v₂⟫_ℝ = 0 := fun x => by
    dsimp only [π₁₂, α12, β12, D12]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv2_norm]
    change ⟪x, v₂⟫_ℝ - (4 * ⟪x, v₁⟫_ℝ - u * ⟪x, v₂⟫_ℝ) / (16 - u ^ 2) * u -
      (-u * ⟪x, v₁⟫_ℝ + 4 * ⟪x, v₂⟫_ℝ) / (16 - u ^ 2) * 4 = 0
    field_simp [hD12_ne]; ring
  have hπ₁₂_lin : ∀ (a : Fin 2 → ℝ) (w : Fin 2 → E4),
      π₁₂ (∑ j : Fin 2, a j • w j) = ∑ j : Fin 2, a j • π₁₂ (w j) := fun a w => by
    dsimp only [π₁₂, α12, β12]
    simp only [Fin.sum_univ_two, inner_add_left, real_inner_smul_left]
    module
  let p₃ : Fin 2 → E4 := ![π₁₂ (b2 2), π₁₂ (b2 3)]
  let T2 : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, -α12 (b2 2), -α12 (b2 3);
       0, 1, -β12 (b2 2), -β12 (b2 3);
       0, 0, 1, 0;
       0, 0, 0, 1]
  have hT2_det : T2.det = 1 := by dsimp only [T2]; rw [det_upper4]; ring
  have hT2_eq : transformBasis b2 T2 = ![v₁, v₂, p₃ 0, p₃ 1] := by
    funext j
    match j with
    | 0 =>
      dsimp only [transformBasis, T2, v₁]
      simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, one_smul, zero_smul, add_zero]
    | 1 =>
      dsimp only [transformBasis, T2, v₂]
      simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, one_smul, zero_smul, add_zero, zero_add]
    | 2 =>
      dsimp only [transformBasis, T2, p₃, π₁₂, v₁, v₂]
      simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, one_smul, zero_smul, add_zero]
      module
    | 3 =>
      dsimp only [transformBasis, T2, p₃, π₁₂, v₁, v₂]
      simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, one_smul, zero_smul]
      module
  have hp₃_li : LinearIndependent ℝ p₃ := by
    have h4 := linearIndependent_transformBasis b2 hb2_li T2 (by rw [hT2_det]; norm_num)
    rw [hT2_eq] at h4
    let f : Fin 2 → Fin 4 := ![2, 3]
    have hf : Function.Injective f := by decide
    have heq : (![v₁, v₂, p₃ 0, p₃ 1] : Fin 4 → E4) ∘ f = p₃ := by
      funext j; fin_cases j <;> rfl
    rw [← heq]; exact h4.comp f hf
  have hp₃_det : (gramMatrix p₃).det = (p : ℝ) ^ 2 / D12 := by
    have hdet4 : (gramMatrix ![v₁, v₂, p₃ 0, p₃ 1]).det = (p : ℝ) ^ 2 := by
      rw [← hT2_eq, det_gramMatrix_transformBasis, hT2_det, one_pow, one_mul, hb2_det]
    have hblock : (gramMatrix ![v₁, v₂, p₃ 0, p₃ 1]).det = D12 * (gramMatrix p₃).det := by
      have h00 : ⟪v₁, v₁⟫_ℝ = 4 := by rw [real_inner_self_eq_norm_sq, hv1_norm]
      have h11 : ⟪v₂, v₂⟫_ℝ = 4 := by rw [real_inner_self_eq_norm_sq, hv2_norm]
      have h01 : ⟪v₁, v₂⟫_ℝ = u := rfl
      have h10 : ⟪v₂, v₁⟫_ℝ = u := by rw [real_inner_comm]
      have ho20 : ⟪p₃ 0, v₁⟫_ℝ = 0 := hπ₁₂_orth1 (b2 2)
      have ho30 : ⟪p₃ 1, v₁⟫_ℝ = 0 := hπ₁₂_orth1 (b2 3)
      have ho21 : ⟪p₃ 0, v₂⟫_ℝ = 0 := hπ₁₂_orth2 (b2 2)
      have ho31 : ⟪p₃ 1, v₂⟫_ℝ = 0 := hπ₁₂_orth2 (b2 3)
      have ho02 : ⟪v₁, p₃ 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact ho20
      have ho03 : ⟪v₁, p₃ 1⟫_ℝ = 0 := by rw [real_inner_comm]; exact ho30
      have ho12 : ⟪v₂, p₃ 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact ho21
      have ho13 : ⟪v₂, p₃ 1⟫_ℝ = 0 := by rw [real_inner_comm]; exact ho31
      have hmat : gramMatrix ![v₁, v₂, p₃ 0, p₃ 1] =
          !![4, u, 0, 0;
             u, 4, 0, 0;
             0, 0, ⟪p₃ 0, p₃ 0⟫_ℝ, ⟪p₃ 0, p₃ 1⟫_ℝ;
             0, 0, ⟪p₃ 1, p₃ 0⟫_ℝ, ⟪p₃ 1, p₃ 1⟫_ℝ] := by
        ext i j
        match i, j with
        | 0, 0 => exact h00
        | 0, 1 => exact h01
        | 0, 2 => exact ho02
        | 0, 3 => exact ho03
        | 1, 0 => exact h10
        | 1, 1 => exact h11
        | 1, 2 => exact ho12
        | 1, 3 => exact ho13
        | 2, 0 => exact ho20
        | 2, 1 => exact ho21
        | 2, 2 => rfl
        | 2, 3 => rfl
        | 3, 0 => exact ho30
        | 3, 1 => exact ho31
        | 3, 2 => rfl
        | 3, 3 => rfl
      rw [hmat, Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def, Fin.isValue,
        Matrix.det_fin_two, gramMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, D12]
      norm_num; ring
    have : D12 * (gramMatrix p₃).det = (p : ℝ) ^ 2 := by linarith
    field_simp [hD12_pos.ne']; linarith
  obtain ⟨c3, hc3_ne, hc3_bd⟩ := hG.1 p₃ hp₃_li
  obtain ⟨g3, V3, hg3_pos, hV3_det, hV3_col⟩ := exists_gl_first_col 1 c3 hc3_ne
  let U3 : Matrix (Fin 4) (Fin 4) ℤ :=
    !![1, 0, 0, 0;
       0, 1, 0, 0;
       0, 0, V3 0 0, V3 0 1;
       0, 0, V3 1 0, V3 1 1]
  have hU3_det : U3.det = 1 ∨ U3.det = -1 := by
    have hV3 : V3.det = V3 0 0 * V3 1 1 - V3 0 1 * V3 1 0 :=
      Matrix.det_fin_two (V3 : Matrix (Fin 2) (Fin 2) ℤ)
    have hdet3 : U3.det = V3.det := by
      rw [hV3]; dsimp only [U3]
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    rw [hdet3]; exact hV3_det
  have h3a_props := unimodular_basis_props b2 U3 hU3_det
  let b2' := transformBasis b2 (U3.map (Int.cast : ℤ → ℝ))
  have hb2'_0 : b2' 0 = v₁ := by
    dsimp only [b2', transformBasis, U3, v₁]
    simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_one, zero_smul, one_smul, add_zero]
  have hb2'_1 : b2' 1 = v₂ := by
    dsimp only [b2', transformBasis, U3, v₂]
    simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_one, zero_smul, one_smul,
      add_zero, zero_add]
  have hb2'_2_proj : 3 * (‖π₁₂ (b2' 2)‖ ^ 2) ^ 2 ≤ 4 * (p : ℝ) ^ 2 / D12 := by
    have hb2'_2 : b2' 2 = (V3 0 0 : ℝ) • b2 2 + (V3 1 0 : ℝ) • b2 3 := by
      dsimp only [b2', transformBasis, U3]
      simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, zero_smul, zero_add]
    have hshift : ∑ j : Fin 2, (c3 j : ℝ) • p₃ j = (g3 : ℝ) • π₁₂ (b2' 2) := by
      have hlin : π₁₂ (b2' 2) = (V3 0 0 : ℝ) • p₃ 0 + (V3 1 0 : ℝ) • p₃ 1 := by
        have := hπ₁₂_lin ![((V3 0 0 : ℤ) : ℝ), ((V3 1 0 : ℤ) : ℝ)] ![b2 2, b2 3]
        simpa [Fin.sum_univ_two, hb2'_2, p₃] using this
      rw [hlin, Fin.sum_univ_two, smul_add, smul_smul, smul_smul, hV3_col 0, hV3_col 1]
      push_cast; rfl
    have hg3_ge : (1 : ℝ) ≤ (g3 : ℝ) := by exact_mod_cast hg3_pos
    have hg3_sq : (1 : ℝ) ≤ (g3 : ℝ) ^ 2 := by nlinarith
    have hle_g : ‖π₁₂ (b2' 2)‖ ^ 2 ≤ ‖∑ j : Fin 2, (c3 j : ℝ) • p₃ j‖ ^ 2 := by
      rw [hshift, norm_smul, mul_pow, Real.norm_of_nonneg (by linarith)]
      nlinarith [sq_nonneg ‖π₁₂ (b2' 2)‖]
    calc 3 * (‖π₁₂ (b2' 2)‖ ^ 2) ^ 2
        ≤ 3 * (‖∑ j : Fin 2, (c3 j : ℝ) • p₃ j‖ ^ 2) ^ 2 := by
          nlinarith [pow_le_pow_left₀ (sq_nonneg _) hle_g 2]
      _ ≤ 4 * (gramMatrix p₃).det := hc3_bd
      _ = 4 * (p : ℝ) ^ 2 / D12 := by rw [hp₃_det]; ring
  obtain ⟨m1, m2, hm12⟩ := planar_cover_4_u v₁ v₂ u hu0 hu2 hb2_0_norm hb2_1_norm rfl
    (α12 (b2' 2)) (β12 (b2' 2))
  let U3s : Matrix (Fin 4) (Fin 4) ℤ :=
    !![1, 0, -m1, 0;
       0, 1, -m2, 0;
       0, 0, 1, 0;
       0, 0, 0, 1]
  have hU3s_det : U3s.det = 1 ∨ U3s.det = -1 := by
    left; dsimp only [U3s]; rw [det_upper4]; ring
  have h3b_props := unimodular_basis_props b2' U3s hU3s_det
  let b3 := transformBasis b2' (U3s.map (Int.cast : ℤ → ℝ))
  have hb3_li : LinearIndependent ℝ b3 := h3b_props.2.1 (h3a_props.2.1 hb2_li)
  have hb3_span : latticeSpan b3 = latticeSpan b :=
    h3b_props.2.2.1.trans (h3a_props.2.2.1.trans hb2_span)
  have hb3_det : (gramMatrix b3).det = (p : ℝ) ^ 2 := by
    rw [h3b_props.2.2.2.1, h3a_props.2.2.2.1, hb2_det]
  have hb3_0 : b3 0 = v₁ := by
    dsimp only [b3, transformBasis, U3s]
    simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_one, zero_smul, one_smul,
      add_zero, hb2'_0]
  have hb3_1 : b3 1 = v₂ := by
    dsimp only [b3, transformBasis, U3s]
    simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_one, zero_smul, one_smul,
      add_zero, zero_add, hb2'_1]
  have hb3_2_eq : b3 2 = π₁₂ (b2' 2) + ((α12 (b2' 2) - (m1 : ℝ)) • v₁ + (β12 (b2' 2) - (m2 : ℝ)) • v₂) := by
    dsimp only [b3, transformBasis, π₁₂, U3s]
    simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, zero_smul, add_zero, Int.cast_one,
      one_smul, Int.cast_neg, hb2'_0, hb2'_1]
    module
  have hb3_2_mem : b3 2 ∈ latticeSpan b := by
    rw [← hb3_span]; exact ⟨fun j => if j = 2 then 1 else 0, by simp [latticeShift]⟩
  have hb3_2_norm : ‖b3 2‖ ^ 2 = 4 := by
    have horth : ⟪π₁₂ (b2' 2), (α12 (b2' 2) - (m1 : ℝ)) • v₁ + (β12 (b2' 2) - (m2 : ℝ)) • v₂⟫_ℝ = 0 := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hπ₁₂_orth1, hπ₁₂_orth2]
      ring
    have hpyth : ‖b3 2‖ ^ 2 = ‖π₁₂ (b2' 2)‖ ^ 2 +
        ‖(α12 (b2' 2) - (m1 : ℝ)) • v₁ + (β12 (b2' 2) - (m2 : ℝ)) • v₂‖ ^ 2 := by
      rw [hb3_2_eq, norm_add_sq_real, horth]; ring
    have hlt_rem : ‖π₁₂ (b2' 2)‖ ^ 2 < 6 - 8 / (4 + u) := by
      obtain ⟨uZ, huZ⟩ := hu_int
      have hu_cases : u = 0 ∨ u = 1 ∨ u = 2 := by
        have hu0' : 0 ≤ u := hu0
        have hu2' : u ≤ 2 := hu2
        have h1 : (0 : ℤ) ≤ uZ := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (uZ : ℝ))
        have h2 : uZ ≤ 2 := by exact_mod_cast (by linarith : (uZ : ℝ) ≤ 2)
        rcases (by omega : uZ = 0 ∨ uZ = 1 ∨ uZ = 2) with rfl | rfl | rfl <;> simp [huZ]
      have hp2 : (p : ℝ) ^ 2 ≤ 169 := by nlinarith
      by_contra hge; push Not at hge
      rcases hu_cases with hu_eq | hu_eq | hu_eq <;>
        (simp only [hu_eq, D12] at hb2'_2_proj hge; nlinarith)
    have hlt6 : ‖b3 2‖ ^ 2 < 6 := by linarith
    exact norm_sq_eq_four_of_lt_six hb hmin hb3_2_mem (hb3_li.ne_zero 2) hlt6
  refine ⟨b3, hb3_li, hb3_span, hb3_det, ?_, ?_, hb3_2_norm⟩
  · rw [hb3_0]; exact hb2_0_norm
  · rw [hb3_1]; exact hb2_1_norm

/-- Any linearly independent triple of squared-length-4 vectors in `H` has Gram determinant
`64 - 4(u² + v² + w²) + 2uvw ∈ [32, 64]` with `|u|, |v|, |w| ≤ 2` and `2p ∣ det`. -/
private lemma triple_gram_bounds (hG : G_LatticeMinBounds)
    (b : Fin 4 → E4) (hb : EvenIntegralBasis b)
    (p : ℕ) (hp_odd : Odd p)
    (hdet : (gramMatrix b).det = (p : ℝ) ^ 2)
    (hmin : ∀ n : Fin 4 → ℤ, n ≠ 0 → 4 ≤ ‖latticeShift b n‖ ^ 2)
    (helem : ∀ w ∈ dualLattice b, (p : ℝ) • w ∈ latticeSpan b)
    (v : Fin 3 → E4) (hv_li : LinearIndependent ℝ v)
    (hv_mem : ∀ r : Fin 3, v r ∈ latticeSpan b) (hv_norm : ∀ r : Fin 3, ‖v r‖ ^ 2 = 4) :
    ∃ u w t m : ℤ,
      ⟪v 0, v 1⟫_ℝ = (u : ℝ) ∧ ⟪v 0, v 2⟫_ℝ = (w : ℝ) ∧ ⟪v 1, v 2⟫_ℝ = (t : ℝ) ∧
      -2 ≤ u ∧ u ≤ 2 ∧ -2 ≤ w ∧ w ≤ 2 ∧ -2 ≤ t ∧ t ≤ 2 ∧
      (gramMatrix v).det = ((64 - 4 * (u ^ 2 + w ^ 2 + t ^ 2) + 2 * u * w * t : ℤ) : ℝ) ∧
      64 - 4 * (u ^ 2 + w ^ 2 + t ^ 2) + 2 * u * w * t = 2 * (p : ℤ) * m ∧
      32 ≤ 2 * (p : ℤ) * m ∧ 2 * (p : ℤ) * m ≤ 64 := by
  obtain ⟨u, hu⟩ := int_inner_of_mem hb (hv_mem 0) (hv_mem 1)
  obtain ⟨w, hw⟩ := int_inner_of_mem hb (hv_mem 0) (hv_mem 2)
  obtain ⟨t, ht⟩ := int_inner_of_mem hb (hv_mem 1) (hv_mem 2)
  have hpair_bd : ∀ (i j : Fin 3) (z : ℤ), i ≠ j → ⟪v i, v j⟫_ℝ = (z : ℝ) → -2 ≤ z ∧ z ≤ 2 := by
    intro i j z hij hz
    have hadd_mem : v i + v j ∈ latticeSpan b := by
      obtain ⟨ni, hi⟩ := hv_mem i; obtain ⟨nj, hj⟩ := hv_mem j
      refine ⟨ni + nj, ?_⟩; rw [hi, hj]; unfold latticeShift
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by simp [add_smul]
    have hsub_mem : v i - v j ∈ latticeSpan b := by
      obtain ⟨ni, hi⟩ := hv_mem i; obtain ⟨nj, hj⟩ := hv_mem j
      refine ⟨ni - nj, ?_⟩; rw [hi, hj]; unfold latticeShift
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by simp [sub_smul]
    have hadd_ne : v i + v j ≠ 0 := by
      intro h0
      have hlin := Fintype.linearIndependent_iff.mp hv_li (fun k => if k = i then (1 : ℝ) else if k = j then 1 else 0)
      have hsum : ∑ k : Fin 3, (if k = i then (1 : ℝ) else if k = j then 1 else 0) • v k = 0 := by
        have h1 : ∀ k : Fin 3, (if k = i then (1 : ℝ) else if k = j then 1 else 0) • v k =
            (if k = i then v k else 0) + (if k = j then v k else 0) := fun k => by
          by_cases hki : k = i
          · subst hki; simp [hij]
          · by_cases hkj : k = j
            · subst hkj; simp [hki]
            · simp [hki, hkj]
        simp_rw [h1, Finset.sum_add_distrib]; simp [h0]
      have := hlin hsum i; simp at this
    have hsub_ne : v i - v j ≠ 0 := fun h0 => hij (hv_li.injective (sub_eq_zero.mp h0))
    have h1 := min_norm_sq_of_mem hmin hadd_mem hadd_ne
    have h2 := min_norm_sq_of_mem hmin hsub_mem hsub_ne
    rw [norm_add_sq_real, hv_norm i, hv_norm j, hz] at h1
    rw [norm_sub_sq_real, hv_norm i, hv_norm j, hz] at h2
    exact ⟨by exact_mod_cast (by linarith : (-2 : ℝ) ≤ (z : ℝ)),
           by exact_mod_cast (by linarith : (z : ℝ) ≤ 2)⟩
  obtain ⟨hu1, hu2⟩ := hpair_bd 0 1 u (by decide) hu
  obtain ⟨hw1, hw2⟩ := hpair_bd 0 2 w (by decide) hw
  obtain ⟨ht1, ht2⟩ := hpair_bd 1 2 t (by decide) ht
  have hdet_form : (gramMatrix v).det =
      ((64 - 4 * (u ^ 2 + w ^ 2 + t ^ 2) + 2 * u * w * t : ℤ) : ℝ) := by
    rw [Matrix.det_fin_three]
    simp only [gramMatrix, Matrix.of_apply]
    have h00 : ⟪v 0, v 0⟫_ℝ = 4 := by rw [real_inner_self_eq_norm_sq, hv_norm 0]
    have h11 : ⟪v 1, v 1⟫_ℝ = 4 := by rw [real_inner_self_eq_norm_sq, hv_norm 1]
    have h22 : ⟪v 2, v 2⟫_ℝ = 4 := by rw [real_inner_self_eq_norm_sq, hv_norm 2]
    have h10 : ⟪v 1, v 0⟫_ℝ = (u : ℝ) := by rw [real_inner_comm, hu]
    have h20 : ⟪v 2, v 0⟫_ℝ = (w : ℝ) := by rw [real_inner_comm, hw]
    have h21 : ⟪v 2, v 1⟫_ℝ = (t : ℝ) := by rw [real_inner_comm, ht]
    rw [h00, h11, h22, hu, hw, ht, h10, h20, h21]
    push_cast; ring
  obtain ⟨m, hm⟩ := three_vec_gram_det_dvd b hb p hp_odd hdet helem v hv_mem
  have hdiv_eq : 64 - 4 * (u ^ 2 + w ^ 2 + t ^ 2) + 2 * u * w * t = 2 * (p : ℤ) * m := by
    exact_mod_cast (hdet_form.symm.trans hm)
  have hle64 : 64 - 4 * (u ^ 2 + w ^ 2 + t ^ 2) + 2 * u * w * t ≤ 64 := by
    nlinarith [sq_nonneg (w - t), sq_nonneg (w + t), sq_nonneg u]
  have hge32 : 32 ≤ 2 * (p : ℤ) * m := by
    obtain ⟨c, hc_ne, hc_bd⟩ := hG.2.1 v hv_li
    have hmem : ∑ i : Fin 3, (c i : ℝ) • v i ∈ latticeSpan b := by
      choose nv hnv using hv_mem
      refine ⟨fun j => ∑ i : Fin 3, c i * nv i j, ?_⟩
      simp_rw [hnv]; unfold latticeShift
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_smul]
      congr 1; push_cast; rfl
    have hne : ∑ i : Fin 3, (c i : ℝ) • v i ≠ 0 := by
      intro h0
      apply hc_ne; ext i
      have := Fintype.linearIndependent_iff.mp hv_li (fun k => (c k : ℝ)) h0 i
      exact_mod_cast this
    have h4 : 4 ≤ ‖∑ i : Fin 3, (c i : ℝ) • v i‖ ^ 2 := min_norm_sq_of_mem hmin hmem hne
    have h64 : (64 : ℝ) ≤ 2 * (gramMatrix v).det := by
      calc (64 : ℝ) = 4 ^ 3 := by norm_num
        _ ≤ (‖∑ i : Fin 3, (c i : ℝ) • v i‖ ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) h4 3
        _ ≤ 2 * (gramMatrix v).det := hc_bd
    rw [hm] at h64
    exact_mod_cast (by linarith : (32 : ℝ) ≤ ((2 * (p : ℤ) * m : ℤ) : ℝ))
  exact ⟨u, w, t, m, hu, hw, ht, hu1, hu2, hw1, hw2, ht1, ht2, hdet_form, hdiv_eq, hge32, by linarith⟩

/-- Step B of covolume 11: from `b4` with `‖b4 0‖² = ‖b4 1‖² = ‖b4 2‖² = 4`, `|⟪b4 0, b4 1⟫| = 2`,
and `det G₃ = 44`, Babai nearest-plane rounds `b4 3` to squared norm `4`. -/
private lemma complete_fourth_short_vec_11
    (b b4 : Fin 4 → E4) (hb : EvenIntegralBasis b)
    (hmin : ∀ n : Fin 4 → ℤ, n ≠ 0 → 4 ≤ ‖latticeShift b n‖ ^ 2)
    (hb4_li : LinearIndependent ℝ b4) (hb4_span : latticeSpan b4 = latticeSpan b)
    (hb4_det : (gramMatrix b4).det = 121)
    (hb4_n0 : ‖b4 0‖ ^ 2 = 4) (hb4_n1 : ‖b4 1‖ ^ 2 = 4) (hb4_n2 : ‖b4 2‖ ^ 2 = 4)
    (hb4_01 : |⟪b4 0, b4 1⟫_ℝ| = 2)
    (hdet_v4_44 : (gramMatrix (fun i : Fin 3 => b4 i.castSucc)).det = 44) :
    ∃ b5 : Fin 4 → E4,
      LinearIndependent ℝ b5 ∧ latticeSpan b5 = latticeSpan b ∧
      (gramMatrix b5).det = 121 ∧
      (∀ i : Fin 4, ‖b5 i‖ ^ 2 = 4) ∧ |⟪b5 0, b5 1⟫_ℝ| = 2 := by
  let v4 : Fin 3 → E4 := fun i => b4 i.castSucc
  let e0 : E4 := b4 0
  have he0_norm : ‖e0‖ ^ 2 = 4 := hb4_n0
  let c10 : ℝ := ⟪b4 1, e0⟫_ℝ / 4
  let e1 : E4 := b4 1 - c10 • e0
  have he10 : ⟪e1, e0⟫_ℝ = 0 := by
    dsimp only [e1, c10]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he0_norm]; ring
  have he01 : ⟪e0, e1⟫_ℝ = 0 := by rw [real_inner_comm]; exact he10
  have he1_norm : ‖e1‖ ^ 2 = 3 := by
    have hsq : ⟪b4 1, e0⟫_ℝ ^ 2 = 4 := by
      rw [real_inner_comm, ← sq_abs, hb4_01]; norm_num
    have hdecomp : b4 1 = e1 + c10 • e0 := by dsimp only [e1]; abel
    have := congrArg (fun x : E4 => ‖x‖ ^ 2) hdecomp
    rw [hb4_n1, norm_add_sq_real, real_inner_smul_right, he10, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, he0_norm] at this
    dsimp only [c10] at this; linarith
  let c20 : ℝ := ⟪b4 2, e0⟫_ℝ / 4
  let c21 : ℝ := ⟪b4 2, e1⟫_ℝ / 3
  let e2 : E4 := b4 2 - c20 • e0 - c21 • e1
  have he20 : ⟪e2, e0⟫_ℝ = 0 := by
    dsimp only [e2, c20, c21]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he0_norm, he10]; ring
  have he02 : ⟪e0, e2⟫_ℝ = 0 := by rw [real_inner_comm]; exact he20
  have he21 : ⟪e2, e1⟫_ℝ = 0 := by
    dsimp only [e2, c20, c21]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      he01, real_inner_self_eq_norm_sq, he1_norm]; ring
  have he12 : ⟪e1, e2⟫_ℝ = 0 := by rw [real_inner_comm]; exact he21
  have he2_norm : ‖e2‖ ^ 2 = 11 / 3 := by
    let T3 : Matrix (Fin 3) (Fin 3) ℝ :=
      !![1, -c10, -c20 + c21 * c10;
         0, 1, -c21;
         0, 0, 1]
    have hT3_det : T3.det = 1 := by rw [Matrix.det_fin_three]; simp [T3]
    have hG3 : gramMatrix ![e0, e1, e2] = T3ᵀ * gramMatrix v4 * T3 := by
      have he_eq : ∀ j : Fin 3, (![e0, e1, e2] : Fin 3 → E4) j = ∑ i : Fin 3, T3 i j • v4 i := by
        intro j
        match j with
        | 0 =>
          simp only [Fin.sum_univ_three, T3, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, one_smul, zero_smul, add_zero]
          rfl
        | 1 =>
          simp only [Fin.sum_univ_three, T3, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, one_smul, zero_smul, add_zero]
          change b4 1 - c10 • b4 0 = (-c10) • b4 0 + b4 1
          module
        | 2 =>
          simp only [Fin.sum_univ_three, T3, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, one_smul]
          change b4 2 - c20 • b4 0 - c21 • (b4 1 - c10 • b4 0) =
            (-c20 + c21 * c10) • b4 0 + (-c21) • b4 1 + b4 2
          module
      ext i j
      change ⟪(![e0, e1, e2] : Fin 3 → E4) i, (![e0, e1, e2] : Fin 3 → E4) j⟫_ℝ = _
      rw [he_eq i, he_eq j, sum_inner]
      simp only [inner_sum, real_inner_smul_left, real_inner_smul_right,
        Matrix.mul_apply, Matrix.transpose_apply, gramMatrix, Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hdet_e : (gramMatrix ![e0, e1, e2]).det = 44 := by
      rw [hG3, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hT3_det, hdet_v4_44]; ring
    have hdiag : (gramMatrix ![e0, e1, e2]).det = 4 * 3 * ‖e2‖ ^ 2 := by
      rw [Matrix.det_fin_three]
      simp only [gramMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        he0_norm, he1_norm, he10, he20, he21, he01, he02, he12]
      ring
    linarith
  let c30 : ℝ := ⟪b4 3, e0⟫_ℝ / 4
  let c31 : ℝ := ⟪b4 3, e1⟫_ℝ / 3
  let c32 : ℝ := ⟪b4 3, e2⟫_ℝ / (11 / 3)
  let e3 : E4 := b4 3 - c30 • e0 - c31 • e1 - c32 • e2
  have he30 : ⟪e3, e0⟫_ℝ = 0 := by
    dsimp only [e3, c30, c31, c32]
    simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he0_norm, he10, he20]; ring
  have he31 : ⟪e3, e1⟫_ℝ = 0 := by
    dsimp only [e3, c30, c31, c32]
    simp only [inner_sub_left, real_inner_smul_left, he01, real_inner_self_eq_norm_sq,
      he1_norm, he21]; ring
  have he32 : ⟪e3, e2⟫_ℝ = 0 := by
    dsimp only [e3, c30, c31, c32]
    simp only [inner_sub_left, real_inner_smul_left, he02, he12, real_inner_self_eq_norm_sq,
      he2_norm]; ring
  have he03 : ⟪e0, e3⟫_ℝ = 0 := by rw [real_inner_comm]; exact he30
  have he13 : ⟪e1, e3⟫_ℝ = 0 := by rw [real_inner_comm]; exact he31
  have he23 : ⟪e2, e3⟫_ℝ = 0 := by rw [real_inner_comm]; exact he32
  have he3_norm : ‖e3‖ ^ 2 = 11 / 4 := by
    let T4 : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1, -c10, -c20 + c21 * c10, -c30 + c31 * c10 + c32 * (c20 - c21 * c10);
         0, 1, -c21, -c31 + c32 * c21;
         0, 0, 1, -c32;
         0, 0, 0, 1]
    have hT4_det : T4.det = 1 := by dsimp only [T4]; rw [det_upper4]; ring
    have hT4_eq : transformBasis b4 T4 = ![e0, e1, e2, e3] := by
      funext j
      match j with
      | 0 =>
        dsimp only [transformBasis, T4, e0]
        simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, one_smul, zero_smul, add_zero]
      | 1 =>
        dsimp only [transformBasis, T4, e1, e0]
        simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, one_smul, zero_smul, add_zero]
        module
      | 2 =>
        dsimp only [transformBasis, T4, e2, e1, e0]
        simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, one_smul, zero_smul, add_zero]
        module
      | 3 =>
        dsimp only [transformBasis, T4, e3, e2, e1, e0]
        simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, one_smul]
        module
    have hdet4 : (gramMatrix ![e0, e1, e2, e3]).det = 121 := by
      rw [← hT4_eq, det_gramMatrix_transformBasis, hT4_det, one_pow, one_mul, hb4_det]
    have hmat : gramMatrix ![e0, e1, e2, e3] =
        !![4, 0, 0, 0; 0, 3, 0, 0; 0, 0, 11 / 3, 0; 0, 0, 0, ‖e3‖ ^ 2] := by
      ext i j
      match i, j with
      | 0, 0 => change ⟪e0, e0⟫_ℝ = 4; rw [real_inner_self_eq_norm_sq, he0_norm]
      | 0, 1 => exact he01
      | 0, 2 => exact he02
      | 0, 3 => exact he03
      | 1, 0 => exact he10
      | 1, 1 => change ⟪e1, e1⟫_ℝ = 3; rw [real_inner_self_eq_norm_sq, he1_norm]
      | 1, 2 => exact he12
      | 1, 3 => exact he13
      | 2, 0 => exact he20
      | 2, 1 => exact he21
      | 2, 2 => change ⟪e2, e2⟫_ℝ = 11 / 3; rw [real_inner_self_eq_norm_sq, he2_norm]
      | 2, 3 => exact he23
      | 3, 0 => exact he30
      | 3, 1 => exact he31
      | 3, 2 => exact he32
      | 3, 3 => change ⟪e3, e3⟫_ℝ = ‖e3‖ ^ 2; rw [real_inner_self_eq_norm_sq]
    rw [hmat, det_upper4] at hdet4
    linarith
  let m2 : ℤ := round c32
  let w' : E4 := b4 3 - (m2 : ℝ) • b4 2
  let m1 : ℤ := round (⟪w', e1⟫_ℝ / 3)
  let w'' : E4 := w' - (m1 : ℝ) • b4 1
  let m0 : ℤ := round (⟪w'', e0⟫_ℝ / 4)
  let U5 : Matrix (Fin 4) (Fin 4) ℤ :=
    !![1, 0, 0, -m0;
       0, 1, 0, -m1;
       0, 0, 1, -m2;
       0, 0, 0, 1]
  have hU5_det : U5.det = 1 ∨ U5.det = -1 := by left; dsimp only [U5]; rw [det_upper4]; ring
  have h5_props := unimodular_basis_props b4 U5 hU5_det
  let b5 := transformBasis b4 (U5.map (Int.cast : ℤ → ℝ))
  have hb5_li : LinearIndependent ℝ b5 := h5_props.2.1 hb4_li
  have hb5_span : latticeSpan b5 = latticeSpan b := h5_props.2.2.1.trans hb4_span
  have hb5_det : (gramMatrix b5).det = 121 := by rw [h5_props.2.2.2.1, hb4_det]
  have hb5_0 : b5 0 = b4 0 := by
    dsimp only [b5, transformBasis, U5]
    simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_one, zero_smul, one_smul, add_zero]
  have hb5_1 : b5 1 = b4 1 := by
    dsimp only [b5, transformBasis, U5]
    simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_one, zero_smul, one_smul,
      add_zero, zero_add]
  have hb5_2 : b5 2 = b4 2 := by
    dsimp only [b5, transformBasis, U5]
    simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_one, zero_smul, one_smul,
      add_zero, zero_add]
  have hb5_3_eq : b5 3 = w'' - (m0 : ℝ) • b4 0 := by
    dsimp only [b5, transformBasis, U5, w'', w']
    simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Int.cast_neg, Int.cast_one, one_smul]
    module
  have hb5_3_norm : ‖b5 3‖ ^ 2 = 4 := by
    let r2 : ℝ := c32 - (m2 : ℝ)
    let r1 : ℝ := ⟪w', e1⟫_ℝ / 3 - (m1 : ℝ)
    let r0 : ℝ := ⟪w'', e0⟫_ℝ / 4 - (m0 : ℝ)
    have hr2 : |r2| ≤ 1 / 2 := abs_sub_round _
    have hr1 : |r1| ≤ 1 / 2 := abs_sub_round _
    have hr0 : |r0| ≤ 1 / 2 := abs_sub_round _
    have hdecomp : b5 3 = e3 + r2 • e2 + r1 • e1 + r0 • e0 := by
      have hw'1 : ⟪w', e1⟫_ℝ = 3 * (c31 - (m2 : ℝ) * c21) := by
        dsimp only [w', c31, c21]
        rw [inner_sub_left, real_inner_smul_left]; ring
      have hw''0 : ⟪w'', e0⟫_ℝ = 4 * (c30 - (m2 : ℝ) * c20 - (m1 : ℝ) * c10) := by
        dsimp only [w'', w', c30, c20, c10]
        rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]; ring
      rw [hb5_3_eq]
      dsimp only [w'', w', r2, r1, r0]
      rw [hw'1, hw''0]
      dsimp only [e3, e2, e1, e0]
      module
    have hnorm_sum : ‖b5 3‖ ^ 2 = ‖e3‖ ^ 2 + r2 ^ 2 * ‖e2‖ ^ 2 + r1 ^ 2 * ‖e1‖ ^ 2 + r0 ^ 2 * ‖e0‖ ^ 2 := by
      rw [hdecomp]
      have h1 : ⟪e3 + r2 • e2 + r1 • e1, r0 • e0⟫_ℝ = 0 := by
        simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, he30, he20, he10]
        ring
      have h2 : ⟪e3 + r2 • e2, r1 • e1⟫_ℝ = 0 := by
        simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, he31, he21]
        ring
      have h3 : ⟪e3, r2 • e2⟫_ℝ = 0 := by rw [real_inner_smul_right, he32, mul_zero]
      rw [norm_add_sq_real, h1, norm_add_sq_real, h2, norm_add_sq_real, h3]
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have hlt6 : ‖b5 3‖ ^ 2 < 6 := by
      rw [hnorm_sum, he3_norm, he2_norm, he1_norm, he0_norm]
      have h2' : r2 ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [hr2, abs_nonneg r2]
      have h1' : r1 ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [hr1, abs_nonneg r1]
      have h0' : r0 ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [hr0, abs_nonneg r0]
      linarith
    have hmem : b5 3 ∈ latticeSpan b := by
      rw [← hb5_span]; exact ⟨fun j => if j = 3 then 1 else 0, by simp [latticeShift]⟩
    exact norm_sq_eq_four_of_lt_six hb hmin hmem (hb5_li.ne_zero 3) hlt6
  refine ⟨b5, hb5_li, hb5_span, hb5_det, fun i => ?_, by rw [hb5_0, hb5_1]; exact hb4_01⟩
  match i with
  | 0 => rw [hb5_0]; exact hb4_n0
  | 1 => rw [hb5_1]; exact hb4_n1
  | 2 => rw [hb5_2]; exact hb4_n2
  | 3 => exact hb5_3_norm

/-- Part 2 of `Sec3PropStmt`: classification of covolume-11 lattices `H` and `M = √11 H*`. -/
private lemma sec3_covol11_classification (hG : G_LatticeMinBounds)
    (b : Fin 4 → E4) (hb : EvenIntegralBasis b)
    (hdet : (gramMatrix b).det = 121)
    (hmin : ∀ n : Fin 4 → ℤ, n ≠ 0 → 4 ≤ ‖latticeShift b n‖ ^ 2)
    (helem : ∀ w ∈ dualLattice b, (11 : ℝ) • w ∈ latticeSpan b) :
    (∃ bH : Fin 4 → E4, LinearIndependent ℝ bH ∧
        latticeSpan bH = latticeSpan b ∧ gramMatrix bH = gramB11) ∧
    (∃ bM : Fin 4 → E4, LinearIndependent ℝ bM ∧
        latticeSpan bM = {v | ∃ w ∈ dualLattice b, v = Real.sqrt 11 • w} ∧
        gramMatrix bM = gramB11) := by
  have hdet' : (gramMatrix b).det = ((11 : ℕ) : ℝ) ^ 2 := by norm_num; exact hdet
  obtain ⟨b3, hb3_li, hb3_span, hb3_det, h0, h1, h2⟩ :=
    exists_short_triple_basis hG b hb 11 (by norm_num) hdet' hmin
  let v3 : Fin 3 → E4 := fun i => b3 i.castSucc
  have hv3_li : LinearIndependent ℝ v3 := hb3_li.comp Fin.castSucc (Fin.castSucc_injective _)
  have hv3_mem : ∀ r : Fin 3, v3 r ∈ latticeSpan b := fun r => by
    rw [← hb3_span]
    exact ⟨fun j => if j = r.castSucc then 1 else 0, by simp [latticeShift, v3]⟩
  have hv3_norm : ∀ r : Fin 3, ‖v3 r‖ ^ 2 = 4 := fun r => by fin_cases r; exacts [h0, h1, h2]
  obtain ⟨u0, w0, t0, m0, hu0, hw0, ht0, hu01, hu02, hw01, hw02, ht01, ht02, _, heq0, hge0, hle0⟩ :=
    triple_gram_bounds hG b hb 11 ⟨5, by norm_num⟩ hdet' hmin helem v3 hv3_li hv3_mem hv3_norm
  have hm0 : m0 = 2 := by omega
  rw [hm0] at heq0
  have hclass0 := triple_det_eq_44 u0 w0 t0 hu01 hu02 hw01 hw02 ht01 ht02 (by omega)
  have hex_b4 : ∃ b4 : Fin 4 → E4,
      LinearIndependent ℝ b4 ∧ latticeSpan b4 = latticeSpan b ∧
      (gramMatrix b4).det = 121 ∧
      ‖b4 0‖ ^ 2 = 4 ∧ ‖b4 1‖ ^ 2 = 4 ∧ ‖b4 2‖ ^ 2 = 4 ∧
      |⟪b4 0, b4 1⟫_ℝ| = 2 := by
    rcases hclass0 with ⟨h2u, _, _⟩ | ⟨h2w, _, _⟩ | ⟨h2t, _, _⟩
    · refine ⟨b3, hb3_li, hb3_span, by norm_num at hb3_det; exact hb3_det, h0, h1, h2, ?_⟩
      change |⟪v3 0, v3 1⟫_ℝ| = 2; rw [hu0]; exact_mod_cast h2u
    · let P : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]
      have hP : P.det = 1 ∨ P.det = -1 := by decide
      have hp := unimodular_basis_props b3 P hP
      let b4 := transformBasis b3 (P.map (Int.cast : ℤ → ℝ))
      have hb4_0 : b4 0 = b3 0 := by
        dsimp only [b4, transformBasis, P]
        simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_one, zero_smul, one_smul, add_zero]
      have hb4_1 : b4 1 = b3 2 := by
        dsimp only [b4, transformBasis, P]
        simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_one, zero_smul, one_smul,
          add_zero, zero_add]
      have hb4_2 : b4 2 = b3 1 := by
        dsimp only [b4, transformBasis, P]
        simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_one, zero_smul, one_smul,
          add_zero, zero_add]
      refine ⟨b4, hp.2.1 hb3_li, hp.2.2.1.trans hb3_span,
        by rw [hp.2.2.2.1, hb3_det]; norm_num,
        by rw [hb4_0]; exact h0, by rw [hb4_1]; exact h2, by rw [hb4_2]; exact h1, ?_⟩
      rw [hb4_0, hb4_1]; change |⟪v3 0, v3 2⟫_ℝ| = 2; rw [hw0]; exact_mod_cast h2w
    · let P : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1]
      have hP : P.det = 1 ∨ P.det = -1 := by decide
      have hp := unimodular_basis_props b3 P hP
      let b4 := transformBasis b3 (P.map (Int.cast : ℤ → ℝ))
      have hb4_0 : b4 0 = b3 2 := by
        dsimp only [b4, transformBasis, P]
        simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_one, zero_smul, one_smul,
          add_zero, zero_add]
      have hb4_1 : b4 1 = b3 1 := by
        dsimp only [b4, transformBasis, P]
        simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_one, zero_smul, one_smul,
          add_zero, zero_add]
      have hb4_2 : b4 2 = b3 0 := by
        dsimp only [b4, transformBasis, P]
        simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_one, zero_smul, one_smul,
          add_zero]
      refine ⟨b4, hp.2.1 hb3_li, hp.2.2.1.trans hb3_span,
        by rw [hp.2.2.2.1, hb3_det]; norm_num,
        by rw [hb4_0]; exact h2, by rw [hb4_1]; exact h1, by rw [hb4_2]; exact h0, ?_⟩
      rw [hb4_0, hb4_1, real_inner_comm]; change |⟪v3 1, v3 2⟫_ℝ| = 2; rw [ht0]; exact_mod_cast h2t
  obtain ⟨b4, hb4_li, hb4_span, hb4_det, hb4_n0, hb4_n1, hb4_n2, hb4_01⟩ := hex_b4
  have hdet_v4_44 : (gramMatrix (fun i : Fin 3 => b4 i.castSucc)).det = 44 := by
    let v4 : Fin 3 → E4 := fun i => b4 i.castSucc
    have hv4_li : LinearIndependent ℝ v4 := hb4_li.comp Fin.castSucc (Fin.castSucc_injective _)
    have hv4_mem : ∀ r : Fin 3, v4 r ∈ latticeSpan b := fun r => by
      rw [← hb4_span]; exact ⟨fun j => if j = r.castSucc then 1 else 0, by simp [latticeShift, v4]⟩
    have hv4_norm : ∀ r : Fin 3, ‖v4 r‖ ^ 2 = 4 := fun r => by fin_cases r; exacts [hb4_n0, hb4_n1, hb4_n2]
    obtain ⟨_, _, _, m4, _, _, _, _, _, _, _, _, _, hdet_v4, heq4, hge4, hle4⟩ :=
      triple_gram_bounds hG b hb 11 ⟨5, by norm_num⟩ hdet' hmin helem v4 hv4_li hv4_mem hv4_norm
    have hm4 : m4 = 2 := by omega
    rw [hdet_v4, heq4, hm4]; norm_num
  obtain ⟨b5, hb5_li, hb5_span, hb5_det, hb5_norm, h01_5⟩ :=
    complete_fourth_short_vec_11 b b4 hb hmin hb4_li hb4_span hb4_det hb4_n0 hb4_n1 hb4_n2 hb4_01 hdet_v4_44
  have hb5_mem : ∀ i : Fin 4, b5 i ∈ latticeSpan b := fun i => by
    rw [← hb5_span]; exact ⟨fun j => if j = i then 1 else 0, by simp [latticeShift]⟩
  have hb5_triple : ∀ (f : Fin 3 → Fin 4), Function.Injective f →
      ∃ u w t : ℤ,
        ⟪b5 (f 0), b5 (f 1)⟫_ℝ = (u : ℝ) ∧ ⟪b5 (f 0), b5 (f 2)⟫_ℝ = (w : ℝ) ∧
        ⟪b5 (f 1), b5 (f 2)⟫_ℝ = (t : ℝ) ∧
        ((|u| = 2 ∧ |w| ≤ 1 ∧ |t| ≤ 1) ∨ (|w| = 2 ∧ |u| ≤ 1 ∧ |t| ≤ 1) ∨ (|t| = 2 ∧ |u| ≤ 1 ∧ |w| ≤ 1)) := by
    intro f hf
    obtain ⟨u, w, t, m, hu, hw, ht, hu1, hu2, hw1, hw2, ht1, ht2, _, heq, hge, hle⟩ :=
      triple_gram_bounds hG b hb 11 ⟨5, by norm_num⟩ hdet' hmin helem (b5 ∘ f)
        (hb5_li.comp f hf) (fun r => hb5_mem (f r)) (fun r => hb5_norm (f r))
    have hm2 : m = 2 := by omega
    rw [hm2] at heq
    exact ⟨u, w, t, hu, hw, ht, triple_det_eq_44 u w t hu1 hu2 hw1 hw2 ht1 ht2 (by omega)⟩
  obtain ⟨g01, g02, g12, hg01, hg02, hg12, hc012⟩ := hb5_triple ![0, 1, 2] (by decide)
  have hg01_abs : |g01| = 2 := by exact_mod_cast (by rw [← hg01]; exact h01_5 : |(g01 : ℝ)| = 2)
  have h02_12 : |g02| ≤ 1 ∧ |g12| ≤ 1 := by
    rcases hc012 with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> omega
  obtain ⟨g01', g03, g13, hg01', hg03, hg13, hc013⟩ := hb5_triple ![0, 1, 3] (by decide)
  have hg01'_abs : |g01'| = 2 := by exact_mod_cast (by rw [← hg01']; exact h01_5 : |(g01' : ℝ)| = 2)
  have h03_13 : |g03| ≤ 1 ∧ |g13| ≤ 1 := by
    rcases hc013 with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> omega
  obtain ⟨g02', g03', g23, hg02', hg03', hg23, hc023⟩ := hb5_triple ![0, 2, 3] (by decide)
  have hg02'_eq : g02' = g02 := by exact_mod_cast (hg02'.symm.trans hg02)
  have hg03'_eq : g03' = g03 := by exact_mod_cast (hg03'.symm.trans hg03)
  have hg23_abs : |g23| = 2 := by
    rw [hg02'_eq, hg03'_eq] at hc023
    rcases hc023 with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega
  let s1 : ℤ := if g01 = 2 then 1 else -1
  let s3 : ℤ := if g23 = 2 then 1 else -1
  let Usign : Matrix (Fin 4) (Fin 4) ℤ := Matrix.diagonal ![1, s1, 1, s3]
  have hUsign_det : Usign.det = 1 ∨ Usign.det = -1 := by
    rw [Matrix.det_diagonal]; simp only [Fin.prod_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, one_mul, mul_one]
    dsimp only [s1, s3]; split_ifs <;> simp
  have h6_props := unimodular_basis_props b5 Usign hUsign_det
  let b6 := transformBasis b5 (Usign.map (Int.cast : ℤ → ℝ))
  have hb6_li : LinearIndependent ℝ b6 := h6_props.2.1 hb5_li
  have hb6_span : latticeSpan b6 = latticeSpan b := h6_props.2.2.1.trans hb5_span
  have hb6_det : (gramMatrix b6).det = 121 := by rw [h6_props.2.2.2.1, hb5_det]
  have hb6_0 : b6 0 = b5 0 := by
    dsimp only [b6, transformBasis, Usign]
    simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.diagonal_apply, Fin.isValue,
      Matrix.cons_val_zero, ↓reduceIte, Fin.reduceEq, Int.cast_zero, Int.cast_one,
      zero_smul, one_smul, add_zero]
  have hb6_1 : b6 1 = (s1 : ℝ) • b5 1 := by
    dsimp only [b6, transformBasis, Usign]
    simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.diagonal_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq, Int.cast_zero,
      zero_smul, add_zero, zero_add]
  have hb6_2 : b6 2 = b5 2 := by
    dsimp only [b6, transformBasis, Usign]
    simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.diagonal_apply, Fin.isValue,
      Matrix.cons_val, ↓reduceIte, Fin.reduceEq, Int.cast_zero, Int.cast_one,
      zero_smul, one_smul, add_zero, zero_add]
  have hb6_3 : b6 3 = (s3 : ℝ) • b5 3 := by
    dsimp only [b6, transformBasis, Usign]
    simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.diagonal_apply, Fin.isValue,
      Matrix.cons_val, ↓reduceIte, Fin.reduceEq, Int.cast_zero, zero_smul, zero_add]
  let aZ : ℤ := g02
  let bZ : ℤ := s3 * g03
  let cZ : ℤ := s1 * g12
  let dZ : ℤ := s1 * s3 * g13
  have hb6_gram : gramMatrix b6 = (block11 aZ bZ cZ dZ).map (Int.cast : ℤ → ℝ) := by
    have hs1_sq : (s1 : ℝ) * (s1 : ℝ) = 1 := by dsimp only [s1]; split_ifs <;> norm_num
    have hs3_sq : (s3 : ℝ) * (s3 : ℝ) = 1 := by dsimp only [s3]; split_ifs <;> norm_num
    have hs1_g01 : (s1 : ℝ) * (g01 : ℝ) = 2 := by
      have h : g01 = 2 ∨ g01 = -2 := abs_eq (by norm_num) |>.mp hg01_abs
      dsimp only [s1]; rcases h with rfl | rfl <;> norm_num
    have hs3_g23 : (s3 : ℝ) * (g23 : ℝ) = 2 := by
      have h : g23 = 2 ∨ g23 = -2 := abs_eq (by norm_num) |>.mp hg23_abs
      dsimp only [s3]; rcases h with rfl | rfl <;> norm_num
    have h01_e : ⟪b5 0, b5 1⟫_ℝ = (g01 : ℝ) := hg01
    have h02_e : ⟪b5 0, b5 2⟫_ℝ = (g02 : ℝ) := hg02
    have h12_e : ⟪b5 1, b5 2⟫_ℝ = (g12 : ℝ) := hg12
    have h03_e : ⟪b5 0, b5 3⟫_ℝ = (g03 : ℝ) := hg03
    have h13_e : ⟪b5 1, b5 3⟫_ℝ = (g13 : ℝ) := hg13
    have h23_e : ⟪b5 2, b5 3⟫_ℝ = (g23 : ℝ) := hg23
    ext i j
    match i, j with
    | 0, 0 => change ⟪b6 0, b6 0⟫_ℝ = 4; rw [hb6_0, real_inner_self_eq_norm_sq, hb5_norm]
    | 0, 1 => change ⟪b6 0, b6 1⟫_ℝ = 2; rw [hb6_0, hb6_1, real_inner_smul_right, h01_e, hs1_g01]
    | 0, 2 => change ⟪b6 0, b6 2⟫_ℝ = (aZ : ℝ); rw [hb6_0, hb6_2, h02_e]
    | 0, 3 => change ⟪b6 0, b6 3⟫_ℝ = (bZ : ℝ); rw [hb6_0, hb6_3, real_inner_smul_right, h03_e]; dsimp only [bZ]; push_cast; ring
    | 1, 0 => change ⟪b6 1, b6 0⟫_ℝ = 2; rw [hb6_0, hb6_1, real_inner_smul_left, real_inner_comm, h01_e, hs1_g01]
    | 1, 1 => change ⟪b6 1, b6 1⟫_ℝ = 4; rw [hb6_1, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hb5_norm, ← mul_assoc, hs1_sq, one_mul]
    | 1, 2 => change ⟪b6 1, b6 2⟫_ℝ = (cZ : ℝ); rw [hb6_1, hb6_2, real_inner_smul_left, h12_e]; dsimp only [cZ]; push_cast; ring
    | 1, 3 => change ⟪b6 1, b6 3⟫_ℝ = (dZ : ℝ); rw [hb6_1, hb6_3, real_inner_smul_left, real_inner_smul_right, h13_e]; dsimp only [dZ]; push_cast; ring
    | 2, 0 => change ⟪b6 2, b6 0⟫_ℝ = (aZ : ℝ); rw [hb6_0, hb6_2, real_inner_comm, h02_e]
    | 2, 1 => change ⟪b6 2, b6 1⟫_ℝ = (cZ : ℝ); rw [hb6_1, hb6_2, real_inner_smul_right, real_inner_comm, h12_e]; dsimp only [cZ]; push_cast; ring
    | 2, 2 => change ⟪b6 2, b6 2⟫_ℝ = 4; rw [hb6_2, real_inner_self_eq_norm_sq, hb5_norm]
    | 2, 3 => change ⟪b6 2, b6 3⟫_ℝ = 2; rw [hb6_2, hb6_3, real_inner_smul_right, h23_e, hs3_g23]
    | 3, 0 => change ⟪b6 3, b6 0⟫_ℝ = (bZ : ℝ); rw [hb6_0, hb6_3, real_inner_smul_left, real_inner_comm, h03_e]; dsimp only [bZ]; push_cast; ring
    | 3, 1 => change ⟪b6 3, b6 1⟫_ℝ = (dZ : ℝ); rw [hb6_1, hb6_3, real_inner_smul_left, real_inner_smul_right, real_inner_comm, h13_e]; dsimp only [dZ]; push_cast; ring
    | 3, 2 => change ⟪b6 3, b6 2⟫_ℝ = 2; rw [hb6_2, hb6_3, real_inner_smul_left, real_inner_comm, h23_e, hs3_g23]
    | 3, 3 => change ⟪b6 3, b6 3⟫_ℝ = 4; rw [hb6_3, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hb5_norm, ← mul_assoc, hs3_sq, one_mul]
  have hblock_det : (block11 aZ bZ cZ dZ).det = 121 := by
    have hmap : (block11 aZ bZ cZ dZ).map (Int.cast : ℤ → ℝ) =
        (Int.castRingHom ℝ).mapMatrix (block11 aZ bZ cZ dZ) := rfl
    have h1 : (((block11 aZ bZ cZ dZ).det : ℤ) : ℝ) = 121 := by
      rw [← hb6_det, hb6_gram, hmap, ← RingHom.map_det]; rfl
    exact_mod_cast h1
  have hblock_min : ∀ i j : Fin 4,
      (11 : ℤ) ∣ ((block11 aZ bZ cZ dZ).submatrix i.succAbove j.succAbove).det := by
    have helem6 : ∀ w ∈ dualLattice b6, ((11 : ℕ) : ℝ) • w ∈ latticeSpan b6 := by
      rw [dualLattice_eq_of_latticeSpan_eq hb6_span, hb6_span]
      intro w hw; simpa using helem w hw
    have hadj := gram_adjugate_dvd b6 hb6_li (block11 aZ bZ cZ dZ) hb6_gram 11
      (by rw [hb6_det]; norm_num) helem6
    intro i j
    obtain ⟨q, hq⟩ := hadj j i
    have hmin_eq := adjugate_eq_signed_minor4 (block11 aZ bZ cZ dZ) i j
    rcases neg_one_pow_eq_or ℤ ((i : ℕ) + (j : ℕ)) with hs | hs
    · rw [hs, one_mul] at hmin_eq; exact ⟨q, by push_cast at hq; linarith⟩
    · rw [hs, neg_one_mul] at hmin_eq; exact ⟨-q, by push_cast at hq; linarith⟩
  have habcd : -1 ≤ aZ ∧ aZ ≤ 1 ∧ -1 ≤ bZ ∧ bZ ≤ 1 ∧ -1 ≤ cZ ∧ cZ ≤ 1 ∧ -1 ≤ dZ ∧ dZ ≤ 1 := by
    have hs1_bd : s1 = 1 ∨ s1 = -1 := by dsimp only [s1]; split_ifs <;> simp
    have hs3_bd : s3 = 1 ∨ s3 = -1 := by dsimp only [s3]; split_ifs <;> simp
    have hg02_b : -1 ≤ g02 ∧ g02 ≤ 1 := abs_le.mp h02_12.1
    have hg12_b : -1 ≤ g12 ∧ g12 ≤ 1 := abs_le.mp h02_12.2
    have hg03_b : -1 ≤ g03 ∧ g03 ≤ 1 := abs_le.mp h03_13.1
    have hg13_b : -1 ≤ g13 ∧ g13 ≤ 1 := abs_le.mp h03_13.2
    dsimp only [aZ, bZ, cZ, dZ]
    rcases hs1_bd with h1 | h1 <;> rcases hs3_bd with h3 | h3 <;> rw [h1, h3] <;> omega
  obtain ⟨k, hk⟩ := classify_block11 aZ bZ cZ dZ
    habcd.1 habcd.2.1 habcd.2.2.1 habcd.2.2.2.1 habcd.2.2.2.2.1 habcd.2.2.2.2.2.1
    habcd.2.2.2.2.2.2.1 habcd.2.2.2.2.2.2.2 hblock_det hblock_min
  let U7 : Matrix (Fin 4) (Fin 4) ℤ := blockDiag2 (d6Mat k)
  have hU7_det : U7.det = 1 ∨ U7.det = -1 := by
    have hdet7 : U7.det = (d6Mat k).det := by
      dsimp only [U7, blockDiag2]
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def,
        Fin.isValue, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num; ring
    rw [hdet7]; exact (d6Mat_props k).1
  have h7_props := unimodular_basis_props b6 U7 hU7_det
  let bH := transformBasis b6 (U7.map (Int.cast : ℤ → ℝ))
  have hbH_li : LinearIndependent ℝ bH := h7_props.2.1 hb6_li
  have hbH_span : latticeSpan bH = latticeSpan b := h7_props.2.2.1.trans hb6_span
  have hbH_gram : gramMatrix bH = gramB11 := by
    rw [gramMatrix_transformBasis, hb6_gram]
    have h1 : (U7.map (Int.cast : ℤ → ℝ))ᵀ * (block11 aZ bZ cZ dZ).map (Int.cast : ℤ → ℝ) *
        U7.map (Int.cast : ℤ → ℝ) =
        (U7ᵀ * block11 aZ bZ cZ dZ * U7).map (Int.cast : ℤ → ℝ) := by
      ext i j; simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
    rw [h1, hk]
    ext i j; fin_cases i <;> fin_cases j <;> simp [gramB11Z, gramB11]
  -- Construct bM for M = √11 • dualLattice b via diagonal sign flips diag(1, -1, -1, 1)
  let sg : Fin 4 → ℝ := ![1, -1, -1, 1]
  let bM : Fin 4 → E4 := fun i => (sg i * Real.sqrt 11) • dualBasis bH hbH_li i
  have hbM_li : LinearIndependent ℝ bM := by
    have hdual := dualBasis_linearIndependent bH hbH_li
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : ∑ j : Fin 4, (c j * (sg j * Real.sqrt 11)) • dualBasis bH hbH_li j = 0 := by
      simpa [bM, smul_smul] using hc
    have hci := Fintype.linearIndependent_iff.mp hdual _ h0 i
    have hne : sg i * Real.sqrt 11 ≠ 0 := by
      have hsqrt : Real.sqrt 11 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      fin_cases i <;> simp [sg, hsqrt]
    exact (mul_eq_zero.mp hci).resolve_right hne
  have hbM_span : latticeSpan bM = {v | ∃ w ∈ dualLattice b, v = Real.sqrt 11 • w} := by
    have hdual_eq : dualLattice bH = dualLattice b := dualLattice_eq_of_latticeSpan_eq hbH_span
    ext v
    constructor
    · rintro ⟨n, rfl⟩
      let sZ : Fin 4 → ℤ := ![1, -1, -1, 1]
      refine ⟨latticeShift (dualBasis bH hbH_li) (fun i => sZ i * n i), ?_, ?_⟩
      · rw [← hdual_eq, ← dualBasis_span_eq_dualLattice bH hbH_li]
        exact ⟨fun i => sZ i * n i, rfl⟩
      · unfold latticeShift bM
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, smul_smul]
        congr 1; fin_cases i <;> simp [sg, sZ] <;> ring
    · rintro ⟨w, hw, rfl⟩
      rw [← hdual_eq, ← dualBasis_span_eq_dualLattice bH hbH_li] at hw
      obtain ⟨n, rfl⟩ := hw
      let sZ : Fin 4 → ℤ := ![1, -1, -1, 1]
      refine ⟨fun i => sZ i * n i, ?_⟩
      unfold latticeShift bM
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, smul_smul]
      congr 1; fin_cases i <;> simp [sg, sZ] <;> ring
  have hbM_gram : gramMatrix bM = gramB11 := by
    let DM : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal sg
    have hinv_eq : gramB11⁻¹ = (1 / 11 : ℝ) • (DM * gramB11 * DM) := by
      apply Matrix.inv_eq_right_inv
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.diagonal_apply, Fin.sum_univ_four,
          gramB11, DM, sg, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Matrix.one_apply, smul_eq_mul]; norm_num)
    ext i j
    change ⟪bM i, bM j⟫_ℝ = gramB11 i j
    dsimp only [bM]
    rw [real_inner_smul_left, real_inner_smul_right]
    have hdij : ⟪dualBasis bH hbH_li i, dualBasis bH hbH_li j⟫_ℝ = gramB11⁻¹ i j := by
      have h := congr_fun (congr_fun (gramMatrix_dualBasis bH hbH_li) i) j
      rw [hbH_gram] at h
      exact h
    rw [hdij, hinv_eq]
    have hsq11 : Real.sqrt 11 * Real.sqrt 11 = 11 := Real.mul_self_sqrt (by norm_num)
    have hmul : sg i * Real.sqrt 11 * (sg j * Real.sqrt 11 * ((1 / 11 : ℝ) • (DM * gramB11 * DM)) i j) =
        (sg i * sg j) * (DM * gramB11 * DM) i j := by
      simp only [Matrix.smul_apply, smul_eq_mul]
      calc sg i * Real.sqrt 11 * (sg j * Real.sqrt 11 * (1 / 11 * (DM * gramB11 * DM) i j))
          = sg i * sg j * (Real.sqrt 11 * Real.sqrt 11 / 11) * (DM * gramB11 * DM) i j := by ring
        _ = sg i * sg j * (DM * gramB11 * DM) i j := by rw [hsq11]; ring
    rw [hmul]
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four,
        gramB11, DM, sg, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; norm_num)
  exact ⟨⟨bH, hbH_li, hbH_span, hbH_gram⟩, ⟨bM, hbM_li, hbM_span, hbM_gram⟩⟩

/-- **Key Lemma 1 (§3 Proposition):** Exclusion of `p = 13`, unique Gram matrix
`gramB11` for `H` and `M` at `p = 11`, and squared covering radius `≤ 23 / 9`. -/
theorem sec3_proposition (hG : G_LatticeMinBounds) : Sec3PropStmt := by
  refine ⟨?_, sec3_covol11_classification hG, gramB11_covering_radius⟩
  intro b hb hdet hmin helem
  have hdet' : (gramMatrix b).det = ((13 : ℕ) : ℝ) ^ 2 := by norm_num; exact hdet
  obtain ⟨b3, hb3_li, hb3_span, _, h0, h1, h2⟩ :=
    exists_short_triple_basis hG b hb 13 le_rfl hdet' hmin
  let v : Fin 3 → E4 := fun i => b3 i.castSucc
  have hv_li : LinearIndependent ℝ v := hb3_li.comp Fin.castSucc (Fin.castSucc_injective _)
  have hv_mem : ∀ r : Fin 3, v r ∈ latticeSpan b := fun r => by
    rw [← hb3_span]
    exact ⟨fun j => if j = r.castSucc then 1 else 0, by simp [latticeShift, v]⟩
  have hv_norm : ∀ r : Fin 3, ‖v r‖ ^ 2 = 4 := fun r => by fin_cases r; exacts [h0, h1, h2]
  obtain ⟨u, w, t, m, _, _, _, hu1, hu2, hw1, hw2, ht1, ht2, _, heq, hge32, hle64⟩ :=
    triple_gram_bounds hG b hb 13 ⟨6, by norm_num⟩ hdet' hmin helem v hv_li hv_mem hv_norm
  have hm2 : m = 2 := by omega
  rw [hm2] at heq
  exact triple_det_ne_52 u w t hu1 hu2 hw1 hw2 ht1 ht2 (by omega)

/-! ## Part 5: 1D Periodic Smooth Partition of Unity, Tensor Fubini, and `sec3_covol11_excluded` -/

/-- Elementary lower bound `x - x³ / 6 ≤ sin x` for `x ≥ 0`. -/
private lemma sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hcos : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    let f : ℝ → ℝ := fun u => Real.cos u - (1 - u ^ 2 / 2)
    have hf_deriv : ∀ u : ℝ, HasDerivAt f (-Real.sin u + u) u := fun u => by
      have h1 := Real.hasDerivAt_cos u
      have h2 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2) (0 - 2 * u ^ (2 - 1) / 2) u :=
        (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)
      convert h1.sub h2 using 1; ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hf_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (hf_deriv u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hf_deriv u).deriv]
          have hle : Real.sin u ≤ u := Real.sin_le (le_of_lt (by simpa [interior_Ici] using hu))
          linarith)
    have h0 : f 0 ≤ f t := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
    dsimp only [f] at h0; simp at h0; linarith
  let g : ℝ → ℝ := fun u => Real.sin u - (u - u ^ 3 / 6)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (Real.cos u - (1 - u ^ 2 / 2)) u := fun u => by
    have h1 := Real.hasDerivAt_sin u
    have h2 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6) (1 - 3 * u ^ (3 - 1) / 6) u :=
      (hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)
    convert h1.sub h2 using 1; ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
      (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hg_deriv u).deriv]
        have := hcos u (le_of_lt (by simpa [interior_Ici] using hu))
        linarith)
  have h0 : g 0 ≤ g x := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  dsimp only [g] at h0; simp at h0; linarith

/-- Smooth 1-periodic bump function on `ℝ` equal to `1` for `dist(t, ℤ) ≤ 1/(2N)` and
vanishing for `dist(t, ℤ) ≥ 1/N`. -/
private def bumpN (N : ℕ) (hN : 3 ≤ N) : ContDiffBump (0 : ℝ) :=
  { rIn := 5 / ((N : ℝ) ^ 2)
    rOut := 6 / ((N : ℝ) ^ 2)
    rIn_pos := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      positivity
    rIn_lt_rOut := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hpos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
      exact div_lt_div_of_pos_right (by norm_num) hpos }

private def etaPer (N : ℕ) (hN : 3 ≤ N) (t : ℝ) : ℝ :=
  bumpN N hN (1 - Real.cos (2 * Real.pi * t))

private lemma etaPer_contDiff (N : ℕ) (hN : 3 ≤ N) : ContDiff ℝ ∞ (etaPer N hN) :=
  (bumpN N hN).contDiff.comp
    (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

private lemma etaPer_periodic (N : ℕ) (hN : 3 ≤ N) (t : ℝ) (m : ℤ) :
    etaPer N hN (t + (m : ℝ)) = etaPer N hN t := by
  dsimp only [etaPer]
  have hcos : Real.cos (2 * Real.pi * (t + (m : ℝ))) = Real.cos (2 * Real.pi * t) := by
    have : 2 * Real.pi * (t + (m : ℝ)) = 2 * Real.pi * t + (m : ℝ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_add_int_mul_two_pi]
  rw [hcos]

private lemma etaPer_nonneg (N : ℕ) (hN : 3 ≤ N) (t : ℝ) : 0 ≤ etaPer N hN t :=
  (bumpN N hN).nonneg

private lemma etaPer_eq_one_of_near (N : ℕ) (hN : 3 ≤ N) (t : ℝ) (m : ℤ)
    (h : |t - (m : ℝ)| ≤ 1 / (2 * (N : ℝ))) : etaPer N hN t = 1 := by
  have hcos : 1 - Real.cos (2 * Real.pi * t) = 2 * Real.sin (Real.pi * (t - (m : ℝ))) ^ 2 := by
    have h1 : Real.cos (2 * Real.pi * t) = Real.cos (2 * (Real.pi * (t - (m : ℝ)))) := by
      have : 2 * Real.pi * t = 2 * (Real.pi * (t - (m : ℝ))) + (m : ℝ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_add_int_mul_two_pi]
    rw [h1, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (Real.pi * (t - (m : ℝ)))]
  apply (bumpN N hN).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, hcos, abs_of_nonneg (by positivity)]
  dsimp only [bumpN]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpi_lt : Real.pi ≤ 3.15 := Real.pi_lt_d2.le
  have hsin : |Real.sin (Real.pi * (t - (m : ℝ)))| ≤ 3.15 / (2 * (N : ℝ)) := by
    calc |Real.sin (Real.pi * (t - (m : ℝ)))|
        ≤ |Real.pi * (t - (m : ℝ))| := Real.abs_sin_le_abs
      _ = Real.pi * |t - (m : ℝ)| := by rw [abs_mul, abs_of_pos Real.pi_pos]
      _ ≤ 3.15 * (1 / (2 * (N : ℝ))) :=
          mul_le_mul hpi_lt h (abs_nonneg _) (by norm_num)
      _ = 3.15 / (2 * (N : ℝ)) := by ring
  have hsq : Real.sin (Real.pi * (t - (m : ℝ))) ^ 2 ≤ (3.15 / (2 * (N : ℝ))) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  have hnum : 2 * (3.15 / (2 * (N : ℝ))) ^ 2 ≤ 5 / (N : ℝ) ^ 2 := by
    have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    rw [div_pow, mul_pow]
    field_simp [hNpos.ne', hN2.ne']; norm_num
  linarith

private lemma etaPer_ne_zero_imp (N : ℕ) (hN : 3 ≤ N) (t : ℝ) (ht : etaPer N hN t ≠ 0) :
    ∃ m : ℤ, |t - (m : ℝ)| < 1 / (N : ℝ) := by
  let m : ℤ := round t
  refine ⟨m, ?_⟩
  let s : ℝ := |t - (m : ℝ)|
  have hs0 : 0 ≤ s := abs_nonneg _
  have hs_half : s ≤ 1 / 2 := by simpa [s, m, abs_sub_comm] using abs_sub_round t
  have hcos : 1 - Real.cos (2 * Real.pi * t) = 2 * Real.sin (Real.pi * s) ^ 2 := by
    have h1 : Real.cos (2 * Real.pi * t) = Real.cos (2 * (Real.pi * (t - (m : ℝ)))) := by
      have : 2 * Real.pi * t = 2 * (Real.pi * (t - (m : ℝ))) + (m : ℝ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_add_int_mul_two_pi]
    have hsq_eq : Real.sin (Real.pi * (t - (m : ℝ))) ^ 2 = Real.sin (Real.pi * s) ^ 2 := by
      dsimp only [s]
      rcases le_or_gt 0 (t - (m : ℝ)) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, mul_neg, Real.sin_neg, neg_sq]
    rw [h1, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (Real.pi * (t - (m : ℝ))), hsq_eq]
  have hlt_out : 1 - Real.cos (2 * Real.pi * t) < 6 / (N : ℝ) ^ 2 := by
    by_contra hge; push Not at hge
    apply ht
    apply (bumpN N hN).zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by rw [hcos]; positivity)]
    exact hge
  rw [hcos] at hlt_out
  have hsin_lb : 1.8 * s ≤ Real.sin (Real.pi * s) := by
    have h1 := sin_ge_sub_cube (mul_nonneg Real.pi_pos.le hs0)
    have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hpis_le : Real.pi * s ≤ 3.15 / 2 := by nlinarith
    have hfactor : 1.8 ≤ Real.pi * (1 - (Real.pi * s) ^ 2 / 6) := by
      have hsq : (Real.pi * s) ^ 2 ≤ (3.15 / 2) ^ 2 := by nlinarith [mul_nonneg Real.pi_pos.le hs0]
      nlinarith
    have : 1.8 * s ≤ Real.pi * s - (Real.pi * s) ^ 3 / 6 := by
      have heq : Real.pi * s - (Real.pi * s) ^ 3 / 6 = Real.pi * (1 - (Real.pi * s) ^ 2 / 6) * s := by ring
      rw [heq]; nlinarith
    linarith
  have hsq_lb : 6 * s ^ 2 ≤ 2 * Real.sin (Real.pi * s) ^ 2 := by
    have : (1.8 * s) ^ 2 ≤ Real.sin (Real.pi * s) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hsin_lb 2
    nlinarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hs_sq : s ^ 2 < (1 / (N : ℝ)) ^ 2 := by
    have hdiv : 6 / (N : ℝ) ^ 2 = 6 * (1 / (N : ℝ) ^ 2) := by ring
    rw [div_pow, one_pow]
    linarith
  by_contra hge; push Not at hge
  have : (1 / (N : ℝ)) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
  linarith

private def sumEtaPer (N : ℕ) (hN : 3 ≤ N) (t : ℝ) : ℝ :=
  ∑ k : Fin N, etaPer N hN (t - (k.val : ℝ) / (N : ℝ))

private lemma sumEtaPer_ge_one (N : ℕ) (hN : 3 ≤ N) (t : ℝ) : 1 ≤ sumEtaPer N hN t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let q : ℤ := round (t * (N : ℝ))
  have hq : |t * (N : ℝ) - (q : ℝ)| ≤ 1 / 2 := by
    simpa [q, abs_sub_comm] using abs_sub_round (t * (N : ℝ))
  let m : ℤ := q / (N : ℤ)
  let r : ℤ := q % (N : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg q (by omega)
  have hrN : r < (N : ℤ) := Int.emod_lt_of_pos q (by omega)
  have hqr : q = (N : ℤ) * m + r := by
    have := Int.emod_add_mul_ediv q (N : ℤ)
    dsimp only [m, r]; linarith
  let k0 : Fin N := ⟨r.toNat, by omega⟩
  have hk0_eq : (k0.val : ℝ) = (r : ℝ) := by
    change ((r.toNat : ℕ) : ℝ) = (r : ℝ); exact_mod_cast (by omega : (r.toNat : ℤ) = r)
  have hnear : |(t - (k0.val : ℝ) / (N : ℝ)) - (m : ℝ)| ≤ 1 / (2 * (N : ℝ)) := by
    have heq : (t - (k0.val : ℝ) / (N : ℝ)) - (m : ℝ) = (t * (N : ℝ) - (q : ℝ)) / (N : ℝ) := by
      rw [hk0_eq, hqr]; push_cast; field_simp [hNpos.ne']; ring
    rw [heq, abs_div, abs_of_pos hNpos]
    have : |t * (N : ℝ) - (q : ℝ)| / (N : ℝ) ≤ (1 / 2) / (N : ℝ) :=
      div_le_div_of_nonneg_right hq hNpos.le
    linarith [show (1 / 2 : ℝ) / (N : ℝ) = 1 / (2 * (N : ℝ)) by ring]
  have h1 : etaPer N hN (t - (k0.val : ℝ) / (N : ℝ)) = 1 :=
    etaPer_eq_one_of_near N hN _ m hnear
  calc (1 : ℝ) = etaPer N hN (t - (k0.val : ℝ) / (N : ℝ)) := h1.symm
    _ ≤ ∑ k : Fin N, etaPer N hN (t - (k.val : ℝ) / (N : ℝ)) :=
        Finset.single_le_sum (f := fun k : Fin N => etaPer N hN (t - (k.val : ℝ) / (N : ℝ)))
          (fun k _ => etaPer_nonneg N hN _) (Finset.mem_univ k0)

private def psiN (N : ℕ) (hN : 3 ≤ N) (k : Fin N) (t : ℝ) : ℝ :=
  etaPer N hN (t - (k.val : ℝ) / (N : ℝ)) / sumEtaPer N hN t

private lemma psiN_contDiff (N : ℕ) (hN : 3 ≤ N) (k : Fin N) : ContDiff ℝ ∞ (psiN N hN k) := by
  refine ContDiff.div ?_ ?_ (fun t => (lt_of_lt_of_le zero_lt_one (sumEtaPer_ge_one N hN t)).ne')
  · exact (etaPer_contDiff N hN).comp (contDiff_id.sub contDiff_const)
  · exact ContDiff.sum fun j _ => (etaPer_contDiff N hN).comp (contDiff_id.sub contDiff_const)

private lemma psiN_periodic (N : ℕ) (hN : 3 ≤ N) (k : Fin N) (t : ℝ) (m : ℤ) :
    psiN N hN k (t + (m : ℝ)) = psiN N hN k t := by
  dsimp only [psiN, sumEtaPer]
  have hshift : ∀ j : Fin N, etaPer N hN (t + (m : ℝ) - (j.val : ℝ) / (N : ℝ)) =
      etaPer N hN (t - (j.val : ℝ) / (N : ℝ)) := fun j => by
    have : t + (m : ℝ) - (j.val : ℝ) / (N : ℝ) = (t - (j.val : ℝ) / (N : ℝ)) + (m : ℝ) := by ring
    rw [this, etaPer_periodic]
  simp_rw [hshift]

private lemma psiN_sum_eq_one (N : ℕ) (hN : 3 ≤ N) (t : ℝ) :
    ∑ k : Fin N, psiN N hN k t = 1 := by
  dsimp only [psiN]
  rw [← Finset.sum_div]
  exact div_self (lt_of_lt_of_le zero_lt_one (sumEtaPer_ge_one N hN t)).ne'

private lemma psiN_ne_zero_imp (N : ℕ) (hN : 3 ≤ N) (k : Fin N) (t : ℝ)
    (ht : psiN N hN k t ≠ 0) :
    ∃ m : ℤ, |t - ((k.val : ℝ) / (N : ℝ) + (m : ℝ))| < 1 / (N : ℝ) := by
  have heta : etaPer N hN (t - (k.val : ℝ) / (N : ℝ)) ≠ 0 := by
    intro h0; apply ht; simp [psiN, h0]
  obtain ⟨m, hm⟩ := etaPer_ne_zero_imp N hN _ heta
  exact ⟨m, by simpa [sub_sub] using hm⟩

private lemma psiN_zero_of_ne_zero (N : ℕ) (hN : 3 ≤ N) (k : Fin N) (hk : k.val ≠ 0) :
    psiN N hN k 0 = 0 := by
  by_contra hne
  obtain ⟨m, hm⟩ := psiN_ne_zero_imp N hN k 0 hne
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1 : |((k.val : ℝ) + (m : ℝ) * (N : ℝ))| < 1 := by
    have heq : (0 : ℝ) - ((k.val : ℝ) / (N : ℝ) + (m : ℝ)) =
        -(((k.val : ℝ) + (m : ℝ) * (N : ℝ)) / (N : ℝ)) := by field_simp [hNpos.ne']; ring
    rw [heq, abs_neg, abs_div, abs_of_pos hNpos, div_lt_div_iff_of_pos_right hNpos] at hm
    exact hm
  have hZ : |(k.val : ℤ) + m * (N : ℤ)| < 1 := by exact_mod_cast h1
  have h0 : (k.val : ℤ) + m * (N : ℤ) = 0 := by rw [abs_lt] at hZ; omega
  have hlt : k.val < N := k.isLt
  have hge1 : 1 ≤ k.val := by omega
  rcases (by omega : m ≤ -1 ∨ m ≥ 0) with hm1 | hm0 <;> nlinarith

private lemma psiN_zero_at_zero (N : ℕ) (hN : 3 ≤ N) :
    psiN N hN ⟨0, by omega⟩ 0 = 1 := by
  have hsum := psiN_sum_eq_one N hN 0
  rw [Finset.sum_eq_single ⟨0, by omega⟩] at hsum
  · exact hsum
  · intro k _ hkne
    exact psiN_zero_of_ne_zero N hN k (fun h0 => hkne (Fin.ext h0))
  · intro h; exact absurd (Finset.mem_univ _) h

/-- 1D Fourier coefficient on `[0, 1]`. -/
private def c1D (f : ℝ → ℝ) (n : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (f t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))

private lemma c1D_ibp (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hper : ∀ t : ℝ, f (t + 1) = f t) (n : ℤ) (hn : n ≠ 0) :
    c1D f n = (1 / (2 * Real.pi * Complex.I * (n : ℂ))) * c1D (deriv f) n := by
  let α : ℂ := -2 * Real.pi * Complex.I * (n : ℂ)
  have hα : α ≠ 0 := by
    dsimp only [α]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hnC
  let u : ℝ → ℂ := fun t => (f t : ℂ)
  let u' : ℝ → ℂ := fun t => ((deriv f t : ℝ) : ℂ)
  let v : ℝ → ℂ := fun t => Complex.exp (α * (t : ℂ)) / α
  let v' : ℝ → ℂ := fun t => Complex.exp (α * (t : ℂ))
  have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := fun t _ => by
    have hd : HasDerivAt f (deriv f t) t := (hf.differentiable (by decide) t).hasDerivAt
    exact hd.ofReal_comp
  have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => α * (s : ℂ)) α t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (α * (s : ℂ))) (Complex.exp (α * (t : ℂ)) * α) t :=
      h1.cexp
    convert h2.div_const α using 1
    exact (mul_div_cancel_right₀ _ hα).symm
  have hu'_cont : Continuous u' :=
    Complex.continuous_ofReal.comp ((hf.continuous_deriv (by decide)))
  have hv'_cont : Continuous v' :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'_cont.intervalIntegrable 0 1) (hv'_cont.intervalIntegrable 0 1)
  have hbdry : u 1 * v 1 - u 0 * v 0 = 0 := by
    have hf1 : f 1 = f 0 := by simpa using hper 0
    have hexp1 : Complex.exp (α * (1 : ℂ)) = 1 := by
      have : α * (1 : ℂ) = ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [α]; push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    dsimp only [u, v]; rw [hf1, Complex.ofReal_one, hexp1, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, sub_self]
  rw [hbdry, zero_sub] at hibp
  dsimp only [c1D]
  have hmul : ∫ t in (0 : ℝ)..1, u' t * v t =
      (1 / α) * ∫ t in (0 : ℝ)..1, u' t * v' t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [v, v']; ring
  have hleft : (∫ t in (0 : ℝ)..1, (f t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) =
      ∫ t in (0 : ℝ)..1, u t * v' t := rfl
  have hright : (∫ t in (0 : ℝ)..1, ((deriv f t : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) =
      ∫ t in (0 : ℝ)..1, u' t * v' t := rfl
  rw [hleft, hright, hibp, hmul]
  have hneg : -(1 / α) = 1 / (2 * Real.pi * Complex.I * (n : ℂ)) := by
    dsimp only [α]; field_simp [hα]
  rw [← neg_mul, hneg]

private lemma deriv_periodic (f : ℝ → ℝ) (hper : ∀ t : ℝ, f (t + 1) = f t) (t : ℝ) :
    deriv f (t + 1) = deriv f t := by
  have h1 : deriv (fun s => f (s + 1)) t = deriv f (t + 1) := deriv_comp_add_const f 1 t
  have h2 : (fun s => f (s + 1)) = f := funext hper
  rw [← h1, h2]

private lemma c1D_decay (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hper : ∀ t : ℝ, f (t + 1) = f t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ‖c1D f n‖ ≤ C / (1 + (n : ℝ) ^ 2) := by
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hf'' : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp hf').2
  have hper' : ∀ t : ℝ, deriv f (t + 1) = deriv f t := deriv_periodic f hper
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf''.continuous.continuousOn
  let C : ℝ := max (max M0 M2) 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hM0C : M0 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM2C : M2 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hbd_int : ∀ (g : ℝ → ℝ), (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g t‖ ≤ C) →
      ∀ n : ℤ, ‖c1D g n‖ ≤ C := fun g hg n => by
    dsimp only [c1D]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := C)
      (f := fun t => (g t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)))
      (fun t ht => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))‖ = 1 := by
          have : -2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ) =
              (((-2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) * Complex.I) := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hexp, mul_one, Complex.norm_real]
        exact hg t ⟨ht.1.le, ht.2⟩)
    simpa using h1
  refine ⟨C, hC0, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn; simp only [Int.cast_zero, sq, mul_zero, add_zero, div_one]
    exact hbd_int f (fun t ht => le_trans (hM0 t ht) hM0C) 0
  · rw [c1D_ibp f hf hper n hn, c1D_ibp (deriv f) hf' hper' n hn, ← mul_assoc, norm_mul, norm_mul]
    have hnorm_fac : ‖(1 : ℂ) / (2 * Real.pi * Complex.I * (n : ℂ))‖ = 1 / (2 * Real.pi * |(n : ℝ)|) := by
      rw [norm_div, norm_one, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
        Complex.norm_intCast]
    rw [hnorm_fac]
    have h2 := hbd_int (deriv (deriv f)) (fun t ht => le_trans (hM2 t ht) hM2C) n
    have hden_ge : 1 + (n : ℝ) ^ 2 ≤ (2 * Real.pi * |(n : ℝ)|) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [sq_abs (n : ℝ)]
      have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
      rw [mul_pow, mul_pow, sq_abs]
      nlinarith
    have hpos1 : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by positivity
    have hinv_le : 1 / (2 * Real.pi * |(n : ℝ)|) * (1 / (2 * Real.pi * |(n : ℝ)|)) ≤
        1 / (1 + (n : ℝ) ^ 2) := by
      have heq : 1 / (2 * Real.pi * |(n : ℝ)|) * (1 / (2 * Real.pi * |(n : ℝ)|)) =
          1 / (2 * Real.pi * |(n : ℝ)|) ^ 2 := by ring
      rw [heq]; exact one_div_le_one_div_of_le hpos1 hden_ge
    calc 1 / (2 * Real.pi * |(n : ℝ)|) * (1 / (2 * Real.pi * |(n : ℝ)|)) * ‖c1D (deriv (deriv f)) n‖
        ≤ (1 / (1 + (n : ℝ) ^ 2)) * C :=
          mul_le_mul hinv_le h2 (norm_nonneg _) (by positivity)
      _ = C / (1 + (n : ℝ) ^ 2) := by ring

private lemma summable_inv_one_add_sq_int : Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ => (1 + (n : ℝ) ^ 2)⁻¹) := by
    refine summable_of_sum_range_le (c := 3) (fun n => by positivity) fun k => ?_
    have hterm : ∀ i : ℕ, (1 + (i : ℝ) ^ 2)⁻¹ ≤
        3 * (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) := fun i => by
      have hp1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hp2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
      have hp3 : (0 : ℝ) < 1 + (i : ℝ) ^ 2 := by positivity
      have hquad : ((i : ℝ) + 1) * ((i : ℝ) + 2) ≤ 3 * (1 + (i : ℝ) ^ 2) := by
        have hZ : (i : ℤ) = 0 ∨ 1 ≤ (i : ℤ) := by omega
        rcases hZ with h0 | h1
        · have : (i : ℝ) = 0 := by exact_mod_cast h0
          rw [this]; norm_num
        · have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast h1
          nlinarith
      rw [inv_eq_one_div]
      have hdiff : 3 * (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) =
          3 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
        field_simp [hp1.ne', hp2.ne']; ring
      rw [hdiff, div_le_div_iff₀ hp3 (mul_pos hp1 hp2)]
      linarith
    calc ∑ i ∈ Finset.range k, (1 + (i : ℝ) ^ 2)⁻¹
        ≤ ∑ i ∈ Finset.range k, 3 * (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = 3 * ∑ i ∈ Finset.range k, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) := by
          rw [← Finset.mul_sum]
      _ = 3 * (1 - 1 / ((k : ℝ) + 1)) := by
          congr 1
          have htele := Finset.sum_range_sub' (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) k
          have h1 : ∀ i : ℕ, (1 : ℝ) / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2) =
              (1 : ℝ) / ((i : ℝ) + 1) - 1 / ((((i + 1 : ℕ) : ℝ)) + 1) := fun i => by
            push_cast; ring
          simp_rw [h1]
          rw [htele]
          norm_num
      _ ≤ 3 := by
          have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
          linarith
  exact ⟨hnat, by simpa using hnat⟩

private lemma summable_pi_fin_prod {d : ℕ} {g : Fin d → ℤ → ℝ}
    (hg_nn : ∀ i n, 0 ≤ g i n) (hg : ∀ i, Summable (g i)) :
    Summable (fun v : Fin d → ℤ => ∏ i : Fin d, g i (v i)) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    have htail : Summable (fun w : Fin d → ℤ => ∏ i : Fin d, g i.succ (w i)) :=
      ih (fun i n => hg_nn i.succ n) (fun i => hg i.succ)
    have hprod : Summable (fun p : ℤ × (Fin d → ℤ) => g 0 p.1 * ∏ i : Fin d, g i.succ (p.2 i)) :=
      Summable.mul_of_nonneg (hg 0) htail (fun n => hg_nn 0 n)
        (fun w => Finset.prod_nonneg fun i _ => hg_nn i.succ (w i))
    let e : (Fin (d + 1) → ℤ) ≃ ℤ × (Fin d → ℤ) :=
      { toFun := fun v => (v 0, fun i => v i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun v => by ext i; refine Fin.cases rfl (fun j => rfl) i
        right_inv := fun p => by ext <;> simp }
    have heq : (fun v : Fin (d + 1) → ℤ => ∏ i : Fin (d + 1), g i (v i)) =
        (fun p : ℤ × (Fin d → ℤ) => g 0 p.1 * ∏ i : Fin d, g i.succ (p.2 i)) ∘ e := by
      ext v; simp [e, Fin.prod_univ_succ]
    rw [heq]
    exact hprod.comp_injective e.injective

/-- Fubini factorization of `torusFourierCoeff` on `unitCube 4` for a tensor product. -/
private lemma torusFourierCoeff_prod (f : Fin 4 → ℝ → ℝ) (v : Fin 4 → ℤ) :
    torusFourierCoeff (fun x : Fin 4 → ℝ => ∏ i : Fin 4, (f i (x i) : ℂ)) v =
      ∏ i : Fin 4, c1D (f i) (v i) := by
  dsimp only [torusFourierCoeff, unitCube]
  have hmeas : (volume : Measure (Fin 4 → ℝ)).restrict (Set.univ.pi fun _ : Fin 4 => Set.Icc (0 : ℝ) 1) =
      Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib]
    change Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ)) (Set.univ.pi fun i => s i ∩ Set.Icc (0 : ℝ) 1) = _
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Measure.restrict_apply (hs i)]
  rw [hmeas]
  let g : Fin 4 → ℝ → ℂ := fun i t =>
    (f i t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (v i : ℂ) * (t : ℂ))
  have hfun : (fun x : Fin 4 → ℝ =>
      (∏ i : Fin 4, (f i (x i) : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin 4, (v i : ℂ) * (x i : ℂ))) =
      fun x : Fin 4 → ℝ => ∏ i : Fin 4, g i (x i) := by
    ext x
    rw [Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [g]; ring_nf
  rw [hfun]
  have hfub := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin 4 => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) g
  rw [hfub]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  rfl

private lemma c1D_const_one (n : ℤ) :
    c1D (fun _ => 1) n = if n = 0 then 1 else 0 := by
  dsimp only [c1D]
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte, Complex.ofReal_one, one_mul]
    let α : ℂ := -2 * Real.pi * Complex.I * (n : ℂ)
    have hα : α ≠ 0 := by
      dsimp only [α]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hnC
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp (α * (s : ℂ)) / α)
          (Complex.exp (α * (t : ℂ))) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => α * (s : ℂ)) α t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
      convert h1.cexp.div_const α using 1
      exact (mul_div_cancel_right₀ _ hα).symm
    have hcont : Continuous (fun t : ℝ => Complex.exp (α * (t : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
    have hexp1 : Complex.exp α = 1 := by
      have : α = ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [α]; push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [hexp1]

/-- If a bounded integer array `a : ℤ⁴ → ℤ` has `ArraySupp a ⊆ ℤ⁴` and isolated origin mass `ρ`,
then `(a 0 : ℝ) = ρ`. -/
private lemma array_supp_int_imp_mass_eq
    (a : (Fin 4 → ℤ) → ℤ) (ρ : ℝ)
    (hB : ∃ B : ℕ, ∀ v, |a v| ≤ (B : ℤ))
    (hIso : HasIsolatedOriginMass a ρ)
    (hsupp_int : ∀ x : Fin 4 → ℝ, x ∈ ArraySupp a → ∀ i : Fin 4, ∃ m : ℤ, x i = (m : ℝ)) :
    (a 0 : ℝ) = ρ := by
  obtain ⟨r0, hr0_pos, hr0_iso⟩ := hIso
  have hcov_r : ∀ x : Fin 4 → ℝ, ∃ r : ℝ, 0 < r ∧
      ((∀ i : Fin 4, ∃ m : ℤ, x i = (m : ℝ)) ∧ r = r0 ∨
       (∀ φ : (Fin 4 → ℝ) → ℂ, SmoothPeriodic φ →
          (∀ y : Fin 4 → ℝ, φ y ≠ 0 → ∃ m : Fin 4 → ℤ, ∀ i, |y i - (x i + m i)| < r) →
          arrayPairing a φ = 0)) := by
    intro x
    by_cases hint : ∀ i : Fin 4, ∃ m : ℤ, x i = (m : ℝ)
    · exact ⟨r0, hr0_pos, Or.inl ⟨hint, rfl⟩⟩
    · have hnot : ¬ x ∈ ArraySupp a := fun hx => hint (hsupp_int x hx)
      have hnot' : NotInArraySupp a x := not_not.mp hnot
      obtain ⟨r, hr_pos, hr_zero⟩ := hnot'
      exact ⟨r, hr_pos, Or.inr hr_zero⟩
  choose rad hrad_pos hrad_spec using hcov_r
  have hcompact : IsCompact (unitCube 4) := isCompact_univ_pi fun _ => isCompact_Icc
  have hopen : ∀ x : Fin 4 → ℝ, IsOpen (Metric.ball x (rad x)) := fun _ => Metric.isOpen_ball
  have hcover : unitCube 4 ⊆ ⋃ x : Fin 4 → ℝ, Metric.ball x (rad x) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hrad_pos x)⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric hcompact hopen hcover
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max (1 / r0) (1 / δ))
  let N : ℕ := max N0 3
  have hN3 : 3 ≤ N := le_max_right _ _
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1N_lt_r0 : 1 / (N : ℝ) < r0 := by
    have h1 : 1 / r0 < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _)
      (lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left N0 3))
    rw [div_lt_iff₀ hr0_pos] at h1
    rw [div_lt_iff₀ hNpos]; linarith
  have h1N_lt_δ : 1 / (N : ℝ) < δ := by
    have h1 : 1 / δ < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _)
      (lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left N0 3))
    rw [div_lt_iff₀ hδ_pos] at h1
    rw [div_lt_iff₀ hNpos]; linarith
  let Φ : (Fin 4 → Fin N) → (Fin 4 → ℝ) → ℂ :=
    fun k x => ∏ i : Fin 4, (psiN N hN3 (k i) (x i) : ℂ)
  have hΦ_smooth : ∀ k : Fin 4 → Fin N, SmoothPeriodic (Φ k) := fun k => by
    refine ⟨?_, ?_⟩
    · have hcoord : ∀ i : Fin 4, ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => (psiN N hN3 (k i) (x i) : ℂ)) :=
        fun i => Complex.ofRealCLM.contDiff.comp
          ((psiN_contDiff N hN3 (k i)).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff)
      have heq : Φ k = fun x =>
          (psiN N hN3 (k 0) (x 0) : ℂ) * ((psiN N hN3 (k 1) (x 1) : ℂ) *
            ((psiN N hN3 (k 2) (x 2) : ℂ) * (psiN N hN3 (k 3) (x 3) : ℂ))) := by
        ext x; dsimp only [Φ]; rw [Fin.prod_univ_four]; ring
      rw [heq]
      exact (hcoord 0).mul ((hcoord 1).mul ((hcoord 2).mul (hcoord 3)))
    · intro x m
      dsimp only [Φ]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [psiN_periodic]
  have hΦ_sum_one : ∀ x : Fin 4 → ℝ, ∑ k : Fin 4 → Fin N, Φ k x = 1 := fun x => by
    dsimp only [Φ]
    rw [← Fintype.prod_sum (fun i j => (psiN N hN3 j (x i) : ℂ))]
    refine Finset.prod_eq_one fun i _ => ?_
    exact_mod_cast psiN_sum_eq_one N hN3 (x i)
  have hΦ_summable : ∀ k : Fin 4 → Fin N,
      Summable (fun v : Fin 4 → ℤ => (a v : ℂ) * torusFourierCoeff (Φ k) (-v)) := fun k => by
    obtain ⟨B, hB⟩ := hB
    have hdec : ∀ i : Fin 4, ∃ C : ℝ, 0 ≤ C ∧
        ∀ n : ℤ, ‖c1D (psiN N hN3 (k i)) n‖ ≤ C / (1 + (n : ℝ) ^ 2) := fun i =>
      c1D_decay (psiN N hN3 (k i)) (psiN_contDiff N hN3 (k i))
        (fun t => by simpa using psiN_periodic N hN3 (k i) t 1)
    choose C hC0 hCbd using hdec
    have hsum_bd : Summable (fun v : Fin 4 → ℤ =>
        (B : ℝ) * ∏ i : Fin 4, (C i / (1 + ((-v i : ℤ) : ℝ) ^ 2))) := by
      refine Summable.mul_left (B : ℝ) ?_
      refine summable_pi_fin_prod (g := fun i n => C i / (1 + ((-n : ℤ) : ℝ) ^ 2))
        (fun i n => div_nonneg (hC0 i) (by positivity)) (fun i => ?_)
      have h1 : (fun n : ℤ => C i / (1 + ((-n : ℤ) : ℝ) ^ 2)) =
          fun n : ℤ => C i * (1 + (n : ℝ) ^ 2)⁻¹ := by
        ext n; simp [div_eq_mul_inv]
      rw [h1]
      exact summable_inv_one_add_sq_int.mul_left (C i)
    refine Summable.of_norm_bounded hsum_bd fun v => ?_
    rw [norm_mul, torusFourierCoeff_prod, norm_prod]
    have ha_bd : ‖(a v : ℂ)‖ ≤ (B : ℝ) := by
      rw [Complex.norm_intCast]; exact_mod_cast hB v
    have hprod_bd : ∏ i : Fin 4, ‖c1D (psiN N hN3 (k i)) (-v i)‖ ≤
        ∏ i : Fin 4, (C i / (1 + ((-v i : ℤ) : ℝ) ^ 2)) := by
      simp only [Fin.prod_univ_four]
      have h0 := hCbd 0 (-v 0); have h1 := hCbd 1 (-v 1)
      have h2 := hCbd 2 (-v 2); have h3 := hCbd 3 (-v 3)
      have hn0 : 0 ≤ ‖c1D (psiN N hN3 (k 0)) (-v 0)‖ := norm_nonneg _
      have hn1 : 0 ≤ ‖c1D (psiN N hN3 (k 1)) (-v 1)‖ := norm_nonneg _
      have hn2 : 0 ≤ ‖c1D (psiN N hN3 (k 2)) (-v 2)‖ := norm_nonneg _
      have hn3 : 0 ≤ ‖c1D (psiN N hN3 (k 3)) (-v 3)‖ := norm_nonneg _
      have hb0 : 0 ≤ C 0 / (1 + ((-v 0 : ℤ) : ℝ) ^ 2) := div_nonneg (hC0 0) (by positivity)
      have hb1 : 0 ≤ C 1 / (1 + ((-v 1 : ℤ) : ℝ) ^ 2) := div_nonneg (hC0 1) (by positivity)
      have hb2 : 0 ≤ C 2 / (1 + ((-v 2 : ℤ) : ℝ) ^ 2) := div_nonneg (hC0 2) (by positivity)
      have hb3 : 0 ≤ C 3 / (1 + ((-v 3 : ℤ) : ℝ) ^ 2) := div_nonneg (hC0 3) (by positivity)
      exact mul_le_mul (mul_le_mul (mul_le_mul h0 h1 hn1 hb0) h2 hn2 (mul_nonneg hb0 hb1))
        h3 hn3 (mul_nonneg (mul_nonneg hb0 hb1) hb2)
    exact mul_le_mul ha_bd hprod_bd (Finset.prod_nonneg fun i _ => norm_nonneg _) (by positivity)
  let k0 : Fin 4 → Fin N := fun _ => ⟨0, by omega⟩
  have hpair_k0 : arrayPairing a (Φ k0) = (ρ : ℂ) := by
    have hsupp : ∀ y : Fin 4 → ℝ, Φ k0 y ≠ 0 → ∃ m : Fin 4 → ℤ, ∀ i, |y i - (m i : ℝ)| < r0 := by
      intro y hy
      have hcoord : ∀ i : Fin 4, ∃ m : ℤ, |y i - (m : ℝ)| < r0 := fun i => by
        have hne : psiN N hN3 ⟨0, by omega⟩ (y i) ≠ 0 := by
          intro h0; apply hy; dsimp only [Φ, k0]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
        obtain ⟨m, hm⟩ := psiN_ne_zero_imp N hN3 ⟨0, by omega⟩ (y i) hne
        simp only [Nat.cast_zero, zero_div, zero_add] at hm
        exact ⟨m, lt_trans hm h1N_lt_r0⟩
      choose m hm using hcoord
      exact ⟨m, hm⟩
    have heq := hr0_iso (Φ k0) (hΦ_smooth k0) hsupp
    have hval0 : Φ k0 0 = 1 := by
      dsimp only [Φ, k0]
      exact Finset.prod_eq_one fun i _ => by simp [psiN_zero_at_zero N hN3]
    rw [heq, hval0, mul_one]
  have hpair_ne : ∀ k : Fin 4 → Fin N, k ≠ k0 → arrayPairing a (Φ k) = 0 := by
    intro k hk
    let ck : Fin 4 → ℝ := fun i => ((k i).val : ℝ) / (N : ℝ)
    have hck_mem : ck ∈ unitCube 4 := fun i _ => by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hNpos]; exact_mod_cast (k i).isLt.le
    obtain ⟨x, hx_sub⟩ := hleb ck hck_mem
    have hsupp_x : ∀ y : Fin 4 → ℝ, Φ k y ≠ 0 → ∃ m : Fin 4 → ℤ, ∀ i, |y i - (x i + m i)| < rad x := by
      intro y hy
      have hcoord : ∀ i : Fin 4, ∃ m : ℤ, |y i - (ck i + (m : ℝ))| < 1 / (N : ℝ) := fun i => by
        have hne : psiN N hN3 (k i) (y i) ≠ 0 := by
          intro h0; apply hy; dsimp only [Φ]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
        exact psiN_ne_zero_imp N hN3 (k i) (y i) hne
      choose m hm using hcoord
      refine ⟨m, ?_⟩
      let y' : Fin 4 → ℝ := fun i => y i - (m i : ℝ)
      have hy'_ball : y' ∈ Metric.ball ck δ := by
        rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
        intro i
        rw [Real.dist_eq]
        have heq : y' i - ck i = y i - (ck i + (m i : ℝ)) := by dsimp only [y']; ring
        rw [heq]; exact lt_trans (hm i) h1N_lt_δ
      have hy'_x : y' ∈ Metric.ball x (rad x) := hx_sub hy'_ball
      rw [Metric.mem_ball, dist_pi_lt_iff (hrad_pos x)] at hy'_x
      intro i
      have hi := hy'_x i
      rw [Real.dist_eq] at hi
      have heq : y i - (x i + (m i : ℝ)) = y' i - x i := by dsimp only [y']; ring
      rw [heq]; exact hi
    rcases hrad_spec x with ⟨hx_int, hrad_eq⟩ | hzero
    · choose q hq using hx_int
      have hsupp0 : ∀ y : Fin 4 → ℝ, Φ k y ≠ 0 → ∃ m : Fin 4 → ℤ, ∀ i, |y i - (m i : ℝ)| < r0 := by
        intro y hy
        obtain ⟨m, hm⟩ := hsupp_x y hy
        refine ⟨fun i => q i + m i, fun i => ?_⟩
        have hi := hm i
        rw [hrad_eq, hq i] at hi
        simpa [Int.cast_add] using hi
      have heq := hr0_iso (Φ k) (hΦ_smooth k) hsupp0
      have hval0 : Φ k 0 = 0 := by
        have hex : ∃ i : Fin 4, (k i).val ≠ 0 := by
          by_contra hall; push Not at hall
          apply hk; ext i; exact hall i
        obtain ⟨i, hi⟩ := hex
        dsimp only [Φ]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [psiN_zero_of_ne_zero N hN3 (k i) hi])
      rw [heq, hval0, mul_zero]
    · exact hzero (Φ k) (hΦ_smooth k) hsupp_x
  have hsum_lhs : ∑ k : Fin 4 → Fin N, arrayPairing a (Φ k) = (ρ : ℂ) := by
    rw [Finset.sum_eq_single k0]
    · exact hpair_k0
    · intro k _ hkne; exact hpair_ne k hkne
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_rhs : ∑ k : Fin 4 → Fin N, arrayPairing a (Φ k) = (a 0 : ℂ) := by
    unfold arrayPairing
    rw [← Summable.tsum_finsetSum (fun k _ => hΦ_summable k)]
    have hcoeff : ∀ v : Fin 4 → ℤ,
        ∑ k : Fin 4 → Fin N, (a v : ℂ) * torusFourierCoeff (Φ k) (-v) =
          if v = 0 then (a 0 : ℂ) else 0 := fun v => by
      rw [← Finset.mul_sum]
      have htorus : ∑ k : Fin 4 → Fin N, torusFourierCoeff (Φ k) (-v) =
          torusFourierCoeff (fun _ => 1) (-v) := by
        unfold torusFourierCoeff
        let f_int : (Fin 4 → Fin N) → (Fin 4 → ℝ) → ℂ := fun k x =>
          Φ k x * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin 4, ((-v i : ℤ) : ℂ) * (x i : ℂ))
        have hint : ∀ k : Fin 4 → Fin N, IntegrableOn (f_int k) (unitCube 4) := fun k => by
          refine ContinuousOn.integrableOn_compact hcompact (Continuous.continuousOn ?_)
          have hterm : ∀ i : Fin 4, Continuous (fun x : Fin 4 → ℝ => ((-v i : ℤ) : ℂ) * (x i : ℂ)) :=
            fun i => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i))
          have hsum_cont : Continuous (fun x : Fin 4 → ℝ => ∑ i : Fin 4, ((-v i : ℤ) : ℂ) * (x i : ℂ)) := by
            have heq : (fun x : Fin 4 → ℝ => ∑ i : Fin 4, ((-v i : ℤ) : ℂ) * (x i : ℂ)) =
                fun x => (((-v 0 : ℤ) : ℂ) * (x 0 : ℂ) + ((-v 1 : ℤ) : ℂ) * (x 1 : ℂ)) +
                         (((-v 2 : ℤ) : ℂ) * (x 2 : ℂ) + ((-v 3 : ℤ) : ℂ) * (x 3 : ℂ)) := by
              ext x; rw [Fin.sum_univ_four]; ring
            rw [heq]
            exact ((hterm 0).add (hterm 1)).add ((hterm 2).add (hterm 3))
          exact (hΦ_smooth k).1.continuous.mul
            (Complex.continuous_exp.comp (continuous_const.mul hsum_cont))
        have hsum_int : ∀ s : Finset (Fin 4 → Fin N),
            (∑ k ∈ s, ∫ x in unitCube 4, f_int k x) =
              ∫ x in unitCube 4, ∑ k ∈ s, f_int k x := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert k s hks ih =>
            have hs_int : IntegrableOn (fun x => ∑ k' ∈ s, f_int k' x) (unitCube 4) := by
              clear ih hks
              induction s using Finset.induction_on with
              | empty => simp
              | insert k' s' hk' ih' =>
                have : (fun x => ∑ j ∈ insert k' s', f_int j x) =
                    fun x => f_int k' x + ∑ j ∈ s', f_int j x := by
                  ext x; exact Finset.sum_insert hk'
                rw [this]
                exact (hint k').add ih'
            rw [Finset.sum_insert hks, ih, ← MeasureTheory.integral_add (hint k) hs_int]
            refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun x _ => ?_
            exact (Finset.sum_insert (f := fun k' => f_int k' x) hks).symm
        change (∑ k ∈ Finset.univ, ∫ x in unitCube 4, f_int k x) = _
        rw [hsum_int Finset.univ]
        refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun x _ => ?_
        dsimp only [f_int]
        rw [← Finset.sum_mul, hΦ_sum_one x]
        simp only [Pi.neg_apply]
      have hone_coeff : torusFourierCoeff (fun _ => 1) (-v) = if v = 0 then 1 else 0 := by
        have h1 : (fun _ : Fin 4 → ℝ => (1 : ℂ)) =
            fun x => ∏ i : Fin 4, (((fun _ : Fin 4 => fun _ : ℝ => (1 : ℝ)) i (x i)) : ℂ) := by
          ext; simp
        rw [h1, torusFourierCoeff_prod (fun _ _ => (1 : ℝ)) (-v)]
        simp_rw [c1D_const_one]
        by_cases hv : v = 0
        · subst hv; simp
        · simp only [hv, ↓reduceIte]
          have hex : ∃ i : Fin 4, v i ≠ 0 := by
            by_contra hall; push Not at hall; exact hv (funext hall)
          obtain ⟨i, hi⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [htorus, hone_coeff]
      split_ifs with hv
      · subst hv; simp
      · simp
    simp_rw [hcoeff]
    rw [tsum_ite_eq]
  have heqC : ((a 0 : ℤ) : ℂ) = (ρ : ℂ) := hsum_rhs.symm.trans hsum_lhs
  have := congrArg Complex.re heqC
  simpa using this

/-- **§3 Exclusion of covolume 11 at the unit gap:** No bounded integer array on `M / 2`
with covolume `11` (`11 M* ⊆ M`, `min(√11 M*) = 4`) can have isolated origin mass `11 / 32`
and the unit Fourier gap on `2M*`. -/
theorem sec3_covol11_excluded
    (hG : G_LatticeMinBounds)
    (b : Fin 4 → E4) (hb : EvenIntegralBasis b)
    (hdet : (gramMatrix b).det = 121)
    (helem : ∀ w ∈ dualLattice b, (11 : ℝ) • w ∈ latticeSpan b)
    (hminH : ∀ w ∈ dualLattice b, w ≠ 0 → (4 : ℝ) ≤ ‖Real.sqrt 11 • w‖ ^ 2)
    (a : (Fin 4 → ℤ) → ℤ) (hB : ∃ B : ℕ, ∀ v, |a v| ≤ (B : ℤ))
    (hIso : HasIsolatedOriginMass a (11 / 32))
    (hGap : ArrayHasUnitGapForBasis b hb.1 a) : False := by
  let b' : Fin 4 → E4 := fun i => Real.sqrt 11 • dualBasis b hb.1 i
  have hsqrt_pos : 0 < Real.sqrt 11 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hb'_li : LinearIndependent ℝ b' := by
    have hdual := dualBasis_linearIndependent b hb.1
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : ∑ j : Fin 4, (c j * Real.sqrt 11) • dualBasis b hb.1 j = 0 := by
      simpa [b', smul_smul] using hc
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hdual _ h0 i)).resolve_right hsqrt_pos.ne'
  have hb'_gram : gramMatrix b' = (11 : ℝ) • (gramMatrix b)⁻¹ := by
    ext i j
    change ⟪Real.sqrt 11 • dualBasis b hb.1 i, Real.sqrt 11 • dualBasis b hb.1 j⟫_ℝ = _
    rw [real_inner_smul_left, real_inner_smul_right]
    have hd := congr_fun (congr_fun (gramMatrix_dualBasis b hb.1) i) j
    change ⟪dualBasis b hb.1 i, dualBasis b hb.1 j⟫_ℝ = (gramMatrix b)⁻¹ i j at hd
    rw [hd, Matrix.smul_apply, smul_eq_mul]
    have : Real.sqrt 11 * (Real.sqrt 11 * (gramMatrix b)⁻¹ i j) =
        Real.sqrt 11 ^ 2 * (gramMatrix b)⁻¹ i j := by ring
    rw [this, hsqrt_sq]
  have hb'_even : EvenIntegralBasis b' := by
    have hdual_mem : ∀ i : Fin 4, dualBasis b hb.1 i ∈ dualLattice b := fun i => by
      rw [← dualBasis_span_eq_dualLattice b hb.1]
      exact ⟨fun j => if j = i then 1 else 0, by simp [latticeShift]⟩
    have hint : ∀ i j : Fin 4, ∃ m : ℤ, ⟪b' i, b' j⟫_ℝ = (m : ℝ) := fun i j => by
      have h11 : (11 : ℝ) • dualBasis b hb.1 i ∈ latticeSpan b := helem _ (hdual_mem i)
      obtain ⟨n, hn⟩ := h11
      refine ⟨n j, ?_⟩
      have h1 : ⟪b' i, b' j⟫_ℝ = ⟪(11 : ℝ) • dualBasis b hb.1 i, dualBasis b hb.1 j⟫_ℝ := by
        dsimp only [b']; rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left]
        have : Real.sqrt 11 * (Real.sqrt 11 * ⟪dualBasis b hb.1 i, dualBasis b hb.1 j⟫_ℝ) =
            Real.sqrt 11 ^ 2 * ⟪dualBasis b hb.1 i, dualBasis b hb.1 j⟫_ℝ := by ring
        rw [this, hsqrt_sq]
      rw [h1, hn]; unfold latticeShift
      rw [sum_inner]
      have hterm : ∀ k : Fin 4, ⟪(n k : ℝ) • b k, dualBasis b hb.1 j⟫_ℝ =
          if j = k then (n k : ℝ) else 0 := fun k => by
        rw [real_inner_smul_left, real_inner_comm, dualBasis_inner]
        split_ifs <;> ring
      simp_rw [hterm]; simp
    refine ⟨hb'_li, fun i => ?_, hint⟩
    obtain ⟨m, hm⟩ := hint i i
    have hbi_norm : ‖b' i‖ ^ 2 = (m : ℝ) := by rw [← real_inner_self_eq_norm_sq]; exact hm
    have h11_mem : (11 : ℝ) • dualBasis b hb.1 i ∈ latticeSpan b := helem _ (hdual_mem i)
    obtain ⟨k, hk⟩ := even_norm_sq_of_mem hb h11_mem
    have h11m : (11 : ℝ) * (m : ℝ) = 2 * (k : ℝ) := by
      have hnsq : ‖(11 : ℝ) • dualBasis b hb.1 i‖ ^ 2 = 11 * ‖b' i‖ ^ 2 := by
        dsimp only [b']
        simp only [norm_smul, mul_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 11),
          Real.norm_of_nonneg hsqrt_pos.le, hsqrt_sq]
        ring
      rw [hbi_norm] at hnsq
      linarith
    have h11mZ : 11 * m = 2 * k := by exact_mod_cast h11m
    refine ⟨m / 2, ?_⟩
    rw [hbi_norm]
    have : m = 2 * (m / 2) := by omega
    exact_mod_cast this
  have hb'_det : (gramMatrix b').det = 121 := by
    rw [hb'_gram, Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, hdet]
    norm_num
  have hb'_min : ∀ n : Fin 4 → ℤ, n ≠ 0 → 4 ≤ ‖latticeShift b' n‖ ^ 2 := by
    intro n hn
    let w : E4 := latticeShift (dualBasis b hb.1) n
    have hw_mem : w ∈ dualLattice b := by
      rw [← dualBasis_span_eq_dualLattice b hb.1]; exact ⟨n, rfl⟩
    have hw_ne : w ≠ 0 := by
      intro h0; apply hn; ext i
      have := Fintype.linearIndependent_iff.mp (dualBasis_linearIndependent b hb.1) (fun j => (n j : ℝ)) h0 i
      exact_mod_cast this
    have heq : latticeShift b' n = Real.sqrt 11 • w := by
      dsimp only [w]; unfold latticeShift b'
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    rw [heq]; exact hminH w hw_mem hw_ne
  have hb'_elem : ∀ w ∈ dualLattice b', (11 : ℝ) • w ∈ latticeSpan b' := by
    intro w hw
    have hsw_mem : Real.sqrt 11 • w ∈ latticeSpan b := by
      choose m hm using hw
      refine ⟨m, ?_⟩
      let diff : E4 := Real.sqrt 11 • w - latticeShift b m
      have horth : ∀ i : Fin 4, ⟪diff, dualBasis b hb.1 i⟫_ℝ = 0 := fun i => by
        dsimp only [diff]
        rw [inner_sub_left, real_inner_smul_left]
        have h1 : Real.sqrt 11 * ⟪w, dualBasis b hb.1 i⟫_ℝ = (m i : ℝ) := by
          have := hm i; dsimp only [b'] at this
          rwa [real_inner_smul_right] at this
        have h2 : ⟪latticeShift b m, dualBasis b hb.1 i⟫_ℝ = (m i : ℝ) := by
          unfold latticeShift; rw [sum_inner]
          have hterm : ∀ k : Fin 4, ⟪(m k : ℝ) • b k, dualBasis b hb.1 i⟫_ℝ =
              if i = k then (m k : ℝ) else 0 := fun k => by
            rw [real_inner_smul_left, real_inner_comm, dualBasis_inner]
            split_ifs <;> ring
          simp_rw [hterm]; simp
        rw [h1, h2, sub_self]
      have hspan : Submodule.span ℝ (Set.range (dualBasis b hb.1)) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card (dualBasis_linearIndependent b hb.1), Fintype.card_fin,
          finrank_euclideanSpace_fin]
      have hmem : diff ∈ Submodule.span ℝ (Set.range (dualBasis b hb.1)) := hspan ▸ Submodule.mem_top
      have h0 : ⟪diff, diff⟫_ℝ = 0 := by
        refine Submodule.span_induction (p := fun y _ => ⟪diff, y⟫_ℝ = 0) ?_ ?_ ?_ ?_ hmem
        · rintro _ ⟨i, rfl⟩; exact horth i
        · exact inner_zero_right diff
        · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
        · intro r x _ hx; rw [real_inner_smul_right, hx, mul_zero]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    have hsw_dual : Real.sqrt 11 • w ∈ dualLattice b := fun i =>
      int_inner_of_mem hb hsw_mem ⟨fun j => if j = i then 1 else 0, by simp [latticeShift]⟩
    rw [← dualBasis_span_eq_dualLattice b hb.1] at hsw_dual
    obtain ⟨n, hn⟩ := hsw_dual
    refine ⟨n, ?_⟩
    have h11 : (11 : ℝ) • w = Real.sqrt 11 • (Real.sqrt 11 • w) := by
      rw [smul_smul, ← sq, hsqrt_sq]
    rw [h11, hn]; unfold latticeShift b'
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  have hprop := sec3_proposition hG
  obtain ⟨⟨bH, _, hbH_span, hbH_gram⟩, _⟩ := hprop.2.1 b' hb'_even hb'_det hb'_min hb'_elem
  have hsupp_int : ∀ x : Fin 4 → ℝ, x ∈ ArraySupp a → ∀ i : Fin 4, ∃ m : ℤ, x i = (m : ℝ) := by
    intro x hx
    by_contra hnot; push Not at hnot
    let y : E4 := Real.sqrt 11 • ∑ i : Fin 4, x i • dualBasis b hb.1 i
    obtain ⟨nH, hnH⟩ := hprop.2.2 bH hbH_gram y
    have hmem' : latticeShift bH nH ∈ latticeSpan b' := by
      rw [← hbH_span]; exact ⟨nH, rfl⟩
    obtain ⟨m, hm⟩ := hmem'
    rw [hm] at hnH
    have hdiff_eq : ∑ i : Fin 4, (2 * (x i - (m i : ℝ))) • dualBasis b hb.1 i =
        (2 / Real.sqrt 11) • (y - latticeShift b' m) := by
      dsimp only [y]; unfold latticeShift b'
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, smul_smul, ← sub_smul, smul_smul]
      congr 1; field_simp [hsqrt_pos.ne']
    have hnorm_lt : ‖∑ i : Fin 4, (2 * (x i - (m i : ℝ))) • dualBasis b hb.1 i‖ ^ 2 < 1 := by
      rw [hdiff_eq, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), div_pow, hsqrt_sq]
      linarith
    have hge1 := hGap x hx hnot m
    linarith
  have heqR : ((a 0 : ℤ) : ℝ) = 11 / 32 :=
    array_supp_int_imp_mass_eq a (11 / 32) hB hIso hsupp_int
  have h32 : (32 : ℝ) * ((a 0 : ℤ) : ℝ) = 11 := by linarith
  have h32Z : 32 * a 0 = 11 := by exact_mod_cast h32
  omega

end HalfIntegralGap.Sec3Covol11_13
