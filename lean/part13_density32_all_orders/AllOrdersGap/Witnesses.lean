-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Statements

/-!
# Examples and the number of checkerboard roots

The lattice examples below include a root and a half-integer point.
The torus examples give membership and nonmembership in the target
subgroup. The finite enumeration proves that the integral root set
has 24 elements.

The identity isometry witnesses rigidity of the checkerboard.
-/

@[expose] public section
noncomputable section

namespace AllOrdersGap

open Real
open scoped InnerProductSpace Classical

lemma zero_mem_D4 : (0 : E4) ∈ D4 := by
  refine ⟨0, fun i => by simp, ?_⟩
  simp

lemma root01_mem_D4Roots : intVec ![1, 1, 0, 0] ∈ D4Roots := by
  refine ⟨⟨![1, 1, 0, 0], fun i => by fin_cases i <;> rfl, by decide⟩, ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  simp [intVec, Fin.sum_univ_four]
  norm_num

lemma half_vec_mem_P4 : WithLp.toLp 2 (fun _ : Fin 4 => (1 / 2 : ℝ)) ∈ P4 := by
  right
  exact ⟨0, fun _ => by simp⟩

lemma zero_mem_Lambda : (0 : E4) ∈ Lambda :=
  ⟨0, zero_mem_D4, by simp⟩

lemma zero_mem_FourPScaled : (0 : E4) ∈ FourPScaled :=
  ⟨0, Or.inl ⟨0, fun _ => by simp⟩, by simp⟩

lemma zero_inU : InU 0 := by
  unfold InU
  simpa using zero_mem_D4

lemma quarter_1100_inU : InU (WithLp.toLp 2 ![1 / 4, 1 / 4, 0, 0]) := by
  unfold InU
  refine ⟨![1, 1, 0, 0], fun i => ?_, by decide⟩
  fin_cases i <;> simp

lemma third_1000_not_inU : ¬ InU (WithLp.toLp 2 ![1 / 3, 0, 0, 0]) := by
  intro ⟨z, hz, _⟩
  have h0 := hz 0
  simp at h0
  have h1 : (4 : ℝ) = 3 * (z 0 : ℝ) := by linarith
  have h2 : (4 : ℤ) = 3 * z 0 := by exact_mod_cast h1
  omega

/-- Fast 4-tuple representation of `Fin 4 → ℤ`. -/
def vec4OfTuple (t : ℤ × ℤ × ℤ × ℤ) : Fin 4 → ℤ :=
  ![t.1, t.2.1, t.2.2.1, t.2.2.2]

private def box3 : List ℤ := [-1, 0, 1]

private def countRootsSlice (a : ℤ) : ℤ :=
  box3.foldl (fun acc b =>
    box3.foldl (fun acc c =>
      box3.foldl (fun acc d =>
        acc + if (a + b + c + d) % 2 = 0 ∧ a * a + b * b + c * c + d * d = 2 then 1 else 0)
      acc) acc) 0

private lemma countRootsSlice_m1 : countRootsSlice (-1) = 6 := by decide
private lemma countRootsSlice_0  : countRootsSlice 0 = 12 := by decide
private lemma countRootsSlice_1  : countRootsSlice 1 = 6 := by decide

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (g : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + g x) init = init + (l.map g).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma finset_Icc1_eq : (Finset.Icc (-1 : ℤ) 1) = box3.toFinset := by decide

private lemma sum_Icc1_eq_foldl (g : ℤ → ℤ) (init : ℤ) :
    box3.foldl (fun acc x => acc + g x) init = init + ∑ x ∈ Finset.Icc (-1 : ℤ) 1, g x := by
  rw [foldl_add_eq_sum, finset_Icc1_eq, List.sum_toFinset _ (by decide : box3.Nodup)]

lemma d4RootsInt_card : d4RootsInt.card = 24 := by
  have hfilt : d4RootsInt =
      ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-1 : ℤ) 1).filter
        fun z => (∑ i : Fin 4, z i) % 2 = 0 ∧ ∑ i : Fin 4, z i ^ 2 = 2) := by
    ext z
    simp only [d4RootsInt, d4Box5, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hp, _⟩, h2⟩
      refine ⟨fun i => ?_, hp, h2⟩
      have hle : z i ^ 2 ≤ 2 := by
        have hterm : z i ^ 2 ≤ ∑ j : Fin 4, z j ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
        omega
      constructor <;> nlinarith
    · rintro ⟨hm, hp, h2⟩
      exact ⟨⟨fun i => by have := hm i; omega, hp, by omega⟩, h2⟩
  have hcast : ((d4RootsInt.card : ℕ) : ℤ) =
      ∑ z ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-1 : ℤ) 1),
        if (∑ i : Fin 4, z i) % 2 = 0 ∧ ∑ i : Fin 4, z i ^ 2 = 2 then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter, ← hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  suffices h : ((d4RootsInt.card : ℕ) : ℤ) = 24 by exact_mod_cast h
  rw [hcast]
  let S := Finset.Icc (-1 : ℤ) 1
  have heq : (Fintype.piFinset fun _ : Fin 4 => S) =
      (S ×ˢ (S ×ˢ (S ×ˢ S))).image vec4OfTuple := by
    ext z
    simp only [Fintype.mem_piFinset, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hz
      refine ⟨z 0, z 1, z 2, z 3, ⟨hz 0, hz 1, hz 2, hz 3⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    · rintro ⟨a, b, c, d, ⟨ha, hb, hc, hd⟩, rfl⟩ i
      fin_cases i <;> assumption
  rw [heq, Finset.sum_image]
  · simp only [Finset.sum_product, vec4OfTuple, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, sq]
    have hslice : ∀ a : ℤ,
        (∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
          if (a + b + c + d) % 2 = 0 ∧ a * a + b * b + c * c + d * d = 2 then (1 : ℤ) else 0) =
        countRootsSlice a := fun a => by
      unfold countRootsSlice
      simp only [sum_Icc1_eq_foldl, zero_add]; rfl
    simp_rw [hslice]
    have hS : ∑ a ∈ S, countRootsSlice a =
        countRootsSlice (-1) + countRootsSlice 0 + countRootsSlice 1 := by
      dsimp only [S]; rw [finset_Icc1_eq, List.sum_toFinset _ (by decide : box3.Nodup)]
      simp [box3]; ring
    rw [hS, countRootsSlice_m1, countRootsSlice_0, countRootsSlice_1]
    norm_num
  · intro x _ y _ hxy
    have h0 := congr_fun hxy 0
    have h1 := congr_fun hxy 1
    have h2 := congr_fun hxy 2
    have h3 := congr_fun hxy 3
    simp only [vec4OfTuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    rcases x with ⟨a1, b1, c1, d1⟩
    rcases y with ⟨a2, b2, c2, d2⟩
    simp only at h0 h1 h2 h3
    subst h0; subst h1; subst h2; subst h3; rfl

lemma checkerboard_rigid : checkerboard.Rigid :=
  ⟨IsometryEquiv.refl E4, Equiv.refl D4, fun _ => rfl⟩

end AllOrdersGap
