-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Sec3Step

/-!
# Hermite bounds for successive projections

Lift a frame starting with the last step. Each lift adds multiples of the
current shortest vector to the later vectors, so the Gram determinant is
the product of the squared step lengths. The lattice minimum bound then
applies to a family in the starting slice.
-/

@[expose] public section
noncomputable section
namespace AllOrdersGap.Sec3Projections

open scoped InnerProductSpace

variable {n : ℕ} {y : E4} {T : Slice y} {d : ℝ}

/-- Subtract the lift multiples of row zero, then expand along column zero.
The remaining minor is the Gram matrix on the perpendicular slice. -/
private lemma gram_det_lift (z : E4) (v : Fin n → E4) (t : Fin n → ℝ)
    (ho : ∀ i, ⟪v i, z⟫_ℝ = 0) :
    (gramMatrix (Fin.cons z (fun i => v i + t i • z) : Fin (n + 1) → E4)).det =
      ‖z‖ ^ 2 * (gramMatrix v).det := by
  let b : Fin (n + 1) → E4 := Fin.cons z (fun i => v i + t i • z)
  let a : Fin (n + 1) → E4 := Fin.cons z v
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => ⟪a i, b j⟫_ℝ
  have hd : (gramMatrix b).det = M.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 t) 0 (by simp)
    intro i j
    cases i using Fin.cases with
    | zero => simp [gramMatrix, M, a, b]
    | succ i =>
      simp [gramMatrix, M, a, b, inner_add_left, real_inner_smul_left]
  have h00 : M 0 0 = ‖z‖ ^ 2 := by simp [M, a, b]
  have hi0 (i : Fin n) : M i.succ 0 = 0 := by simp [M, a, b, ho]
  have hminor : M.submatrix Fin.succ Fin.succ = gramMatrix v := by
    ext i j
    simp [Matrix.submatrix_apply, M, a, b, gramMatrix, inner_add_right,
      real_inner_smul_right, ho]
  change (gramMatrix b).det = _
  rw [hd, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [h00, hi0, hminor]

/-- A family of phase vectors in the slice with positive Gram determinant `d`. -/
private def HasFrame (T : Slice y) (n : ℕ) (d : ℝ) : Prop :=
  ∃ b : Fin n → E4, (∀ i, b i ∈ T.W) ∧ (∀ i, ∃ k : ℤ, Phase T.S y k (b i)) ∧
    (gramMatrix b).det = d ∧ 0 < d

private lemma frame_one (Z : T.Step) : HasFrame T 1 (‖Z.z‖ ^ 2) := by
  refine ⟨fun _ => Z.z, fun _ => Z.mem, fun _ => ⟨Z.u, Z.ph⟩, ?_,
    sq_pos_of_pos (norm_pos_iff.mpr Z.ne)⟩
  simp [gramMatrix]

private lemma HasFrame.lift (Z : T.Step) (h : HasFrame Z.next n d) :
    HasFrame T (n + 1) (‖Z.z‖ ^ 2 * d) := by
  obtain ⟨v, hv, hp, hd, hpos⟩ := h
  choose k hk using hp
  choose t ht using fun i => Z.lift (hk i)
  refine ⟨Fin.cons Z.z (fun i => v i + t i • Z.z), ?_, ?_, ?_,
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr Z.ne)) hpos⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using Z.mem
    | succ i => simpa only [Fin.cons_succ] using Z.lift_mem (hv i) (t i)
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨Z.u, by simpa only [Fin.cons_zero] using Z.ph⟩
    | succ i => exact ⟨k i, by simpa only [Fin.cons_succ] using ht i⟩
  · rw [gram_det_lift _ _ _ (fun i => Z.perp_ortho (hv i)), hd]

/-- Positivity of the determinant gives independence. Every nontrivial integer
combination then has a phase and is subject to the slice minimum. -/
private lemma HasFrame.minimum (h : HasFrame T n d) (Z : T.Step) :
    ∃ b : Fin n → E4, LinearIndependent ℝ b ∧ (gramMatrix b).det = d ∧
      ∀ c : Fin n → ℤ, c ≠ 0 → ‖Z.z‖ ^ 2 ≤ ‖∑ i, (c i : ℝ) • b i‖ ^ 2 := by
  obtain ⟨b, hb, hp, hd, hpos⟩ := h
  have hli : LinearIndependent ℝ b :=
    Matrix.linearIndependent_of_det_gram_ne_zero (hd.trans_ne hpos.ne')
  refine ⟨b, hli, hd, ?_⟩
  intro c hc
  choose k hk using hp
  have ph (s : Finset (Fin n)) :
      Phase T.S y (∑ i ∈ s, c i * k i) (∑ i ∈ s, (c i : ℝ) • b i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (Phase.zero (S := T.S) (x := y))
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact ((hk i).mul (c i)).add ih
  apply Z.min (T.W.sum_mem fun i _ => T.W.smul_mem _ (hb i)) (ph Finset.univ)
  intro he
  apply hc
  funext i
  have hi := Fintype.linearIndependent_iff.mp hli (fun j => (c j : ℝ)) he i
  exact_mod_cast hi

theorem hermite4 (hG : G_LatticeMinBounds) {y : E4} {T : Slice y}
    (A : T.Step) (B : A.next.Step) (C : B.next.Step) (D : C.next.Step) :
    (‖A.z‖ ^ 2) ^ 4 ≤ 4 * (‖A.z‖ ^ 2 * ‖B.z‖ ^ 2 * ‖C.z‖ ^ 2 * ‖D.z‖ ^ 2) := by
  obtain ⟨b, hb, hd, hmin⟩ := ((((frame_one D).lift C).lift B).lift A).minimum A
  obtain ⟨c, hc, hle⟩ := hG.2.2 b hb
  rw [hd] at hle
  simpa only [mul_assoc] using (pow_le_pow_left₀ (sq_nonneg _) (hmin c hc) 4).trans hle

theorem hermite3 (hG : G_LatticeMinBounds) {y : E4} {T : Slice y}
    (B : T.Step) (C : B.next.Step) (D : C.next.Step) :
    (‖B.z‖ ^ 2) ^ 3 ≤ 2 * (‖B.z‖ ^ 2 * ‖C.z‖ ^ 2 * ‖D.z‖ ^ 2) := by
  obtain ⟨b, hb, hd, hmin⟩ := (((frame_one D).lift C).lift B).minimum B
  obtain ⟨c, hc, hle⟩ := hG.2.1 b hb
  rw [hd] at hle
  simpa only [mul_assoc] using (pow_le_pow_left₀ (sq_nonneg _) (hmin c hc) 3).trans hle

theorem hermite2 (hG : G_LatticeMinBounds) {y : E4} {T : Slice y}
    (C : T.Step) (D : C.next.Step) :
    3 * (‖C.z‖ ^ 2) ^ 2 ≤ 4 * (‖C.z‖ ^ 2 * ‖D.z‖ ^ 2) := by
  obtain ⟨b, hb, hd, hmin⟩ := ((frame_one D).lift C).minimum C
  obtain ⟨c, hc, hle⟩ := hG.1 b hb
  rw [hd] at hle
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (hmin c hc) 2)
    (by norm_num : (0 : ℝ) ≤ 3)).trans hle

end AllOrdersGap.Sec3Projections
