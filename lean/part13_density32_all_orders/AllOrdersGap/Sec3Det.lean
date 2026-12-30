-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Sec3Step
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Determinant and section area in the projection argument

The four splitting vectors are an integral basis of the checkerboard. Their
pairing matrix with the successive perpendiculars is triangular. In the last
two dimensions the integral Gram determinant is positive and is zero or three
modulo four. This gives the area estimate without computing an index.
-/

@[expose] public section
noncomputable section
namespace AllOrdersGap.Sec3Projections

open scoped InnerProductSpace Matrix
open Module

private def rows (v : Fin 4 → E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => v i j

private lemma row_pair (v z : Fin 4 → E4) (i j : Fin 4) :
    (rows v * (rows z)ᵀ) i j = ⟪v i,z j⟫_ℝ := by
  simp [rows, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private def base : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,0,-1; 0,1,0,-1; 0,0,1,-1; 0,0,0,2]

private lemma base_mem (i : Fin 4) : WithLp.toLp 2 (base i) ∈ D4 := by
  let M : Matrix (Fin 4) (Fin 4) ℤ := !![1,0,0,-1; 0,1,0,-1; 0,0,1,-1; 0,0,0,2]
  refine ⟨M i, ?_, ?_⟩
  · intro j
    fin_cases i <;> fin_cases j <;> norm_num [base, M]
  · rw [Int.even_iff]
    fin_cases i <;> decide

private lemma base_det : base.det = 2 := by
  have hu : base.IsUpperTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [id] at h)
  rw [Matrix.det_of_isUpperTriangular hu, Fin.prod_univ_four]
  norm_num [base]

private lemma base_coord {v : E4} (h : v ∈ D4) :
    ∃ c : Fin 4 → ℤ, ∀ j, v j = ∑ i, (c i : ℝ) * base i j := by
  obtain ⟨u,hu,t,ht⟩ := h
  have he := congrArg (Int.cast : ℤ → ℝ) ht
  simp only [Fin.sum_univ_four, Int.cast_add] at he
  refine ⟨![u 0,u 1,u 2,t], ?_⟩
  intro j
  fin_cases j <;> simp [hu, Fin.sum_univ_four, base]; linarith

private lemma d4_det (v : Fin 4 → E4) (hv : ∀ i, v i ∈ D4)
    (hspan : ∀ w ∈ D4, ∃ c : Fin 4 → ℤ, ∀ j, w j = ∑ i, (c i : ℝ) * v i j) :
    (rows v).det ^ 2 = 4 := by
  choose f hf using fun i => base_coord (hv i)
  choose g hg using fun i => hspan _ (base_mem i)
  let F : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of f
  let G : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of g
  have hF : rows v = F.map (Int.cast : ℤ → ℝ) * base := by
    ext i j
    rw [Matrix.mul_apply]
    exact hf i j
  have hG : base = G.map (Int.cast : ℤ → ℝ) * rows v := by
    ext i j
    rw [Matrix.mul_apply]
    exact hg i j
  have h1 := congrArg Matrix.det hF
  have h2 := congrArg Matrix.det hG
  rw [Matrix.det_mul, ← Int.cast_det, base_det] at h1
  rw [Matrix.det_mul, ← Int.cast_det, base_det, h1] at h2
  have hfg : (F.det : ℝ) * G.det = 1 := by linarith only [h2]
  have hone : F.det * G.det = 1 := by exact_mod_cast hfg
  have hd : F.det ∣ 1 := ⟨G.det, hone.symm⟩
  have habs := Int.isUnit_iff_abs_eq.mp (isUnit_of_dvd_one hd)
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp habs with h | h <;> rw [h1,h] <;> norm_num

private lemma tri_det (v z : Fin 4 → E4)
    (h10 : ⟪v 1,z 0⟫_ℝ = 0)
    (h20 : ⟪v 2,z 0⟫_ℝ = 0) (h21 : ⟪v 2,z 1⟫_ℝ = 0)
    (h30 : ⟪v 3,z 0⟫_ℝ = 0) (h31 : ⟪v 3,z 1⟫_ℝ = 0) (h32 : ⟪v 3,z 2⟫_ℝ = 0) :
    (rows v).det * (rows z).det =
      ⟪v 0,z 0⟫_ℝ * ⟪v 1,z 1⟫_ℝ * ⟪v 2,z 2⟫_ℝ * ⟪v 3,z 3⟫_ℝ := by
  have hu : (rows v * (rows z)ᵀ).IsUpperTriangular := by
    intro i j h
    rw [row_pair]
    change j < i at h
    rcases (show ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by decide) i with rfl|rfl|rfl|rfl <;>
      rcases (show ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by decide) j with rfl|rfl|rfl|rfl <;>
      first | assumption | omega
  have he := Matrix.det_of_isUpperTriangular hu
  rw [Matrix.det_mul, Matrix.det_transpose, Fin.prod_univ_four] at he
  simpa only [row_pair] using he

variable {y : E4} {T : Slice y}

lemma last_order (D : T.Step) (hdim : finrank ℝ T.W = 1) : D.d = 1 := by
  have hw := Submodule.finrank_eq_zero.mp (D.dim (m := 0) hdim)
  have hd : (D.d : ℤ) ∣ 1 := by
    apply (D.ord 1).mp
    intro v hv
    have h := D.next.mem v hv
    rw [hw, Submodule.mem_bot] at h
    exact ⟨0,by simp [h]⟩
  have hd' : D.d ∣ 1 := by exact_mod_cast hd
  exact Nat.eq_one_of_dvd_one hd'

/-- The determinant identity for the four perpendiculars, with no basis choice
or covolume postulate beyond the defining splitting properties. -/
lemma stepDet (A : T.Step) (B : A.next.Step) (C : B.next.Step) (D : C.next.Step)
    (hS : T.S = D4) (hdim : finrank ℝ T.W = 4) :
    4 * (T.N : ℝ) ^ 2 * (‖A.z‖ ^ 2 * ‖B.z‖ ^ 2 * ‖C.z‖ ^ 2 * ‖D.z‖ ^ 2) = 1 := by
  have h3 := A.dim (m := 3) hdim
  have h2 := B.dim (m := 2) h3
  have h1 := C.dim (m := 1) h2
  have h0 := Submodule.finrank_eq_zero.mp (D.dim (m := 0) h1)
  let v : Fin 4 → E4 := ![A.v,B.v,C.v,D.v]
  let z : Fin 4 → E4 := ![A.z,B.z,C.z,D.z]
  have hv : ∀ i, v i ∈ D4 := by
    intro i
    fin_cases i
    · exact T.sub A.hv
    · exact A.next.sub B.hv
    · exact B.next.sub C.hv
    · exact C.next.sub D.hv
  have hvdet : (rows v).det ^ 2 = 4 := by
    apply d4_det v hv
    intro w hw
    obtain ⟨a,ha⟩ := A.split w (hS.symm ▸ hw)
    obtain ⟨b,hb⟩ := B.split _ ha
    obtain ⟨c,hc⟩ := C.split _ hb
    obtain ⟨d,hd⟩ := D.split _ hc
    have he := D.next.mem _ hd
    rw [h0, Submodule.mem_bot] at he
    refine ⟨![a,b,c,d], fun j => ?_⟩
    have hj := congrArg (fun t : E4 => t j) he
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hj
    simp only [v, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith only [hj]
  have hzdet := tri_det z z (A.perp_ortho B.mem)
    (A.perp_ortho C.mem.2) (B.perp_ortho C.mem)
    (A.perp_ortho D.mem.2.2) (B.perp_ortho D.mem.2) (C.perp_ortho D.mem)
  simp only [real_inner_self_eq_norm_sq, ← sq] at hzdet
  have hp := tri_det v z B.hv.2 C.hv.1.2 C.hv.2 D.hv.1.1.2 D.hv.1.2 D.hv.2
  have hN : T.N = A.l * B.l * C.l * D.l := by
    have hb : A.d = B.l * B.d := B.prod
    have hc : B.d = C.l * C.d := C.prod
    have hd : C.d = D.l * D.d := D.prod
    rw [A.prod,hb,hc,hd,last_order D h1]
    ring
  have hn : (T.N : ℝ) * ((rows v).det * (rows z).det) = 1 := by
    rw [hp, hN]
    simp only [Nat.cast_mul, v, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc
      _ = ((A.l : ℝ) * ⟪A.v,A.z⟫_ℝ) * ((B.l : ℝ) * ⟪B.v,B.z⟫_ℝ) *
          ((C.l : ℝ) * ⟪C.v,C.z⟫_ℝ) * ((D.l : ℝ) * ⟪D.v,D.z⟫_ℝ) := by ring
      _ = 1 := by rw [A.pair,B.pair,C.pair,D.pair]; norm_num
  have hsq := congrArg (fun t : ℝ => t ^ 2) hn
  simp only [mul_pow, hvdet, hzdet, one_pow] at hsq
  change 4 * (T.N : ℝ) ^ 2 * (‖z 0‖ ^ 2 * ‖z 1‖ ^ 2 * ‖z 2‖ ^ 2 * ‖z 3‖ ^ 2) = 1
  linarith only [hsq]

private lemma tail_line (D : T.Step) (hd : finrank ℝ T.W = 1) (w : E4) (hw : w ∈ T.W) :
    ∃ r : ℝ, w = r • D.v := by
  let r := ⟪w,D.z⟫_ℝ / ⟪D.v,D.z⟫_ℝ
  have hr : r * ⟪D.v,D.z⟫_ℝ = ⟪w,D.z⟫_ℝ := div_mul_cancel₀ _ D.pair_ne
  have hm : w - r • D.v ∈ D.next.W := by
    refine ⟨Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ?_,
      T.W.sub_mem hw (T.W.smul_mem _ (T.mem _ D.hv))⟩
    rw [inner_sub_left, real_inner_smul_left, hr, sub_self]
  rw [Submodule.finrank_eq_zero.mp (D.dim (m := 0) hd), Submodule.mem_bot] at hm
  exact ⟨r,sub_eq_zero.mp hm⟩

private lemma area_pair {v w z : E4} (horth : ⟪w,z⟫_ℝ = 0)
    {a b : ℝ} (hv : v = a • z + b • w) :
    (‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v,w⟫_ℝ ^ 2) * ‖z‖ ^ 2 = ⟪v,z⟫_ℝ ^ 2 * ‖w‖ ^ 2 := by
  have hzw : ⟪z,w⟫_ℝ = 0 := (real_inner_comm _ _).trans horth
  rw [hv,norm_add_sq_real]
  simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right,
    horth,hzw,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

private lemma gram_int {v w : E4} (hv : v ∈ D4) (hw : w ∈ D4) :
    ∃ k : ℤ, ⟪v,w⟫_ℝ = (k : ℝ) := by
  obtain ⟨i,hi,_⟩ := hv
  obtain ⟨j,hj,_⟩ := hw
  exact ⟨∑ r, j r * i r, by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hi,hj]⟩

private lemma gram_even {v : E4} (hv : v ∈ D4) :
    ∃ k : ℤ, ‖v‖ ^ 2 = 2 * (k : ℝ) := by
  obtain ⟨i,hi,he⟩ := hv
  have h : Even (∑ j, i j ^ 2) := by
    have hdiff : Even (∑ j, (i j ^ 2 - i j)) := by
      apply Finset.even_sum
      intro j _
      rw [sq, ← mul_sub_one]
      rcases Int.even_or_odd (i j) with h | h
      · exact h.mul_right _
      · exact (h.sub_odd (by decide : Odd (1 : ℤ))).mul_left _
    rw [Finset.sum_sub_distrib] at hdiff
    simpa using hdiff.add he
  obtain ⟨k,hk⟩ := h
  refine ⟨k, ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  simp only [hi,Real.norm_eq_abs,sq_abs]
  have heq := congrArg (Int.cast : ℤ → ℝ) hk
  push_cast at heq
  rw [heq,two_mul]

private lemma even_area_ge {v w : E4} (hv : v ∈ D4) (hw : w ∈ D4)
    (hpos : 0 < ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v,w⟫_ℝ ^ 2) :
    3 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v,w⟫_ℝ ^ 2 := by
  obtain ⟨a,ha⟩ := gram_even hv
  obtain ⟨b,hb⟩ := gram_even hw
  obtain ⟨c,hc⟩ := gram_int hv hw
  rw [ha,hb,hc] at hpos ⊢
  have hp : (0 : ℤ) < 2 * a * (2 * b) - c ^ 2 := by exact_mod_cast hpos
  have hh : (3 : ℤ) ≤ 2 * a * (2 * b) - c ^ 2 := by
    rcases Int.even_or_odd c with ⟨q,hq⟩ | ⟨q,hq⟩
    · rw [hq, show 2 * a * (2 * b) - (q + q) ^ 2 = 4 * (a*b-q^2) by ring] at hp ⊢
      omega
    · rw [hq, show 2 * a * (2 * b) - (2*q+1) ^ 2 = 4 * (a*b-q^2-q) - 1 by ring] at hp ⊢
      omega
  exact_mod_cast hh

/-- On a two-dimensional remaining section, the orthogonal squared lengths
are bounded by the reciprocal area of the lattice of phase constraints. -/
lemma stepArea (C : T.Step) (D : C.next.Step) (hdim : finrank ℝ T.W = 2) :
    3 * (T.N : ℝ) ^ 2 * (‖C.z‖ ^ 2 * ‖D.z‖ ^ 2) ≤ 1 := by
  have hd := C.dim (m := 1) hdim
  let a := ⟪C.v,C.z⟫_ℝ / ‖C.z‖ ^ 2
  have ha : a * ‖C.z‖ ^ 2 = ⟪C.v,C.z⟫_ℝ :=
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr C.ne))
  have hm : C.v - a • C.z ∈ C.next.W := by
    refine ⟨Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ?_,
      T.W.sub_mem (T.mem C.v C.hv) (T.W.smul_mem _ C.mem)⟩
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ha, sub_self]
  obtain ⟨b,hb⟩ := tail_line D hd _ hm
  have hv : C.v = a • C.z + b • D.v := by rw [← hb]; abel
  have harea := area_pair (w := D.v) (z := C.z) D.hv.2 hv
  have hdprod : ‖D.v‖ ^ 2 * ‖D.z‖ ^ 2 = ⟪D.v,D.z⟫_ℝ ^ 2 := by
    obtain ⟨r,hr⟩ := tail_line D hd _ D.mem
    rw [hr,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  let G := ‖C.v‖ ^ 2 * ‖D.v‖ ^ 2 - ⟪C.v,D.v⟫_ℝ ^ 2
  have he : G * (T.N : ℝ) ^ 2 * (‖C.z‖ ^ 2 * ‖D.z‖ ^ 2) = 1 := by
    have hn : T.N = C.l * D.l := by
      have hh : C.d = D.l * D.d := D.prod
      rw [C.prod, hh, last_order D hd, mul_one]
    rw [hn, Nat.cast_mul]
    calc
      _ = (G * ‖C.z‖ ^ 2) * ‖D.z‖ ^ 2 * ((C.l : ℝ) * D.l) ^ 2 := by ring
      _ = ((C.l : ℝ) * ⟪C.v,C.z⟫_ℝ) ^ 2 * ((D.l : ℝ) * ⟪D.v,D.z⟫_ℝ) ^ 2 := by
        unfold G
        rw [harea,mul_assoc (⟪C.v,C.z⟫_ℝ ^ 2),hdprod]
        ring
      _ = 1 := by rw [C.pair,D.pair]; norm_num
  have hg : 0 < G := by
    by_contra! h
    have hle := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h
      (sq_nonneg (T.N : ℝ))) (mul_nonneg (sq_nonneg ‖C.z‖) (sq_nonneg ‖D.z‖))
    linarith only [hle,he]
  have h3 : 3 ≤ G := even_area_ge (T.sub C.hv) (C.next.sub D.hv) hg
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans he.le

end AllOrdersGap.Sec3Projections
