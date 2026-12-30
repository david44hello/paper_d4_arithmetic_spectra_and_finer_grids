-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IntegralSquaredDist.Witnesses

@[expose] public section

/-!
# Basic Geometry of `D₄`, `P₄ = D₄*`, Hadamard Isometry, AH Rounding, and Density Helpers

Proves foundational geometric properties used in Sections 2–4:
- `hadamard_iso`: orthogonal transformation of `ℝ⁴` (two normalized 2×2 Hadamard blocks)
  mapping `(1 / √2) • D4` bijectively onto `P4`.
- `ah_rounding_lemma` (AH §1): every `x ∈ ℝ⁴` at distance `≥ 1` from `D4` lies in `P4 \ D4`.
- `D4_mem_add`, `D4_mem_neg`, `D4_mem_sub`, `P4_mem_add`, `P4_mem_neg`, `P4_mem_sub`.
- `D4_min_sq_norm`: every nonzero `v ∈ D4` has `‖v‖² ≥ 2`.
- `P4_min_sq_norm`: every nonzero `v ∈ P4` has `‖v‖² ≥ 1`.
- `D4_roots_24` and `P4_units_24`: exact 24 nearest neighbors in `D4` (at squared norm `2`)
  and in `P4` (at norm `1`).
- `density_translate`: translation preserves centered-ball density.
- `density_moved`: bounded point displacements preserve centered-ball density.
-/

namespace IntegralSquaredDist

open Filter MeasureTheory Topology
open scoped ENNReal RealInnerProductSpace

/-- Explicit constructor for a point in `E4` from its 4 coordinates. -/
noncomputable def mkE4 (a b c d : ℝ) : E4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm ![a, b, c, d]

@[simp] lemma mkE4_0 (a b c d : ℝ) : mkE4 a b c d 0 = a := rfl
@[simp] lemma mkE4_1 (a b c d : ℝ) : mkE4 a b c d 1 = b := rfl
@[simp] lemma mkE4_2 (a b c d : ℝ) : mkE4 a b c d 2 = c := rfl
@[simp] lemma mkE4_3 (a b c d : ℝ) : mkE4 a b c d 3 = d := rfl

lemma norm_sq_E4 (x : E4) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]

lemma inner_E4 (x y : E4) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  simp only [star_trivial]
  ring

/-! ## Two normalized 2×2 Hadamard blocks: `D₄ / √2 ≅ P₄` -/

/-- Linear map of two normalized 2×2 Hadamard blocks on `ℝ⁴`. -/
noncomputable def hadamardLin : E4 →ₗ[ℝ] E4 where
  toFun x := mkE4
    ((x 0 + x 1) / Real.sqrt 2)
    ((x 0 - x 1) / Real.sqrt 2)
    ((x 2 + x 3) / Real.sqrt 2)
    ((x 2 - x 3) / Real.sqrt 2)
  map_add' x y := by
    ext i
    fin_cases i <;> simp [mkE4] <;> ring
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [mkE4] <;> ring

lemma hadamardLin_invol (x : E4) : hadamardLin (hadamardLin x) = x := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i
  · change ((x 0 + x 1) / Real.sqrt 2 + (x 0 - x 1) / Real.sqrt 2) / Real.sqrt 2 = x 0
    field_simp [hs]; rw [hs2]; ring
  · change ((x 0 + x 1) / Real.sqrt 2 - (x 0 - x 1) / Real.sqrt 2) / Real.sqrt 2 = x 1
    field_simp [hs]; rw [hs2]; ring
  · change ((x 2 + x 3) / Real.sqrt 2 + (x 2 - x 3) / Real.sqrt 2) / Real.sqrt 2 = x 2
    field_simp [hs]; rw [hs2]; ring
  · change ((x 2 + x 3) / Real.sqrt 2 - (x 2 - x 3) / Real.sqrt 2) / Real.sqrt 2 = x 3
    field_simp [hs]; rw [hs2]; ring

lemma hadamardLin_norm (x : E4) : ‖hadamardLin x‖ = ‖x‖ := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : ‖hadamardLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_E4, norm_sq_E4]
    simp only [hadamardLin, LinearMap.coe_mk, AddHom.coe_mk, mkE4_0, mkE4_1, mkE4_2, mkE4_3]
    have hdiv : ∀ u : ℝ, (u / Real.sqrt 2) ^ 2 = u ^ 2 / 2 := fun u => by
      rw [div_pow, hs2]
    rw [hdiv, hdiv, hdiv, hdiv]
    ring
  nlinarith [norm_nonneg (hadamardLin x), norm_nonneg x]

/-- Orthogonal transformation `hadamardIso : E4 ≃ₗᵢ[ℝ] E4` mapping `(1 / √2) • D4` onto `P4`. -/
noncomputable def hadamardIso : E4 ≃ₗᵢ[ℝ] E4 where
  toLinearEquiv :=
    { toLinearMap := hadamardLin
      invFun := hadamardLin
      left_inv := hadamardLin_invol
      right_inv := hadamardLin_invol }
  norm_map' := hadamardLin_norm

/-- `hadamardIso` maps `(1 / √2) • D4` bijectively onto `P4`. -/
theorem hadamardIso_image_D4_div_sqrt2 :
    (fun x : E4 => hadamardIso ((1 / Real.sqrt 2 : ℝ) • x)) '' D4 = P4 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  ext y
  constructor
  · rintro ⟨x, ⟨hxint, m, hxm⟩, rfl⟩
    choose k hk using hxint
    have hsum : k 0 + k 1 + k 2 + k 3 = 2 * m := by
      have : ((k 0 + k 1 + k 2 + k 3 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
        push_cast
        have h1 : (∑ i : Fin 4, x i) = x 0 + x 1 + x 2 + x 3 := Fin.sum_univ_four _
        rw [← hk 0, ← hk 1, ← hk 2, ← hk 3, ← h1]
        exact hxm
      exact_mod_cast this
    have hval0 : hadamardIso ((1 / Real.sqrt 2 : ℝ) • x) 0 = ((k 0 + k 1 : ℤ) : ℝ) / 2 := by
      simp only [hadamardIso, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, hadamardLin,
        LinearMap.coe_mk, AddHom.coe_mk, mkE4_0, PiLp.smul_apply, smul_eq_mul, hk 0, hk 1]
      push_cast; field_simp [hs]; rw [hs2]; ring
    have hval1 : hadamardIso ((1 / Real.sqrt 2 : ℝ) • x) 1 = ((k 0 - k 1 : ℤ) : ℝ) / 2 := by
      simp only [hadamardIso, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, hadamardLin,
        LinearMap.coe_mk, AddHom.coe_mk, mkE4_1, PiLp.smul_apply, smul_eq_mul, hk 0, hk 1]
      push_cast; field_simp [hs]; rw [hs2]; ring
    have hval2 : hadamardIso ((1 / Real.sqrt 2 : ℝ) • x) 2 = ((k 2 + k 3 : ℤ) : ℝ) / 2 := by
      simp only [hadamardIso, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, hadamardLin,
        LinearMap.coe_mk, AddHom.coe_mk, mkE4_2, PiLp.smul_apply, smul_eq_mul, hk 2, hk 3]
      push_cast; field_simp [hs]; rw [hs2]; ring
    have hval3 : hadamardIso ((1 / Real.sqrt 2 : ℝ) • x) 3 = ((k 2 - k 3 : ℤ) : ℝ) / 2 := by
      simp only [hadamardIso, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, hadamardLin,
        LinearMap.coe_mk, AddHom.coe_mk, mkE4_3, PiLp.smul_apply, smul_eq_mul, hk 2, hk 3]
      push_cast; field_simp [hs]; rw [hs2]; ring
    by_cases hpar : Even (k 0 + k 1)
    · left
      intro i
      rcases hpar with ⟨a, ha⟩
      have hpar1 : ∃ b : ℤ, k 0 - k 1 = 2 * b := ⟨a - k 1, by omega⟩
      have hpar2 : ∃ c : ℤ, k 2 + k 3 = 2 * c := ⟨m - a, by omega⟩
      have hpar3 : ∃ d : ℤ, k 2 - k 3 = 2 * d := ⟨m - a - k 3, by omega⟩
      rcases hpar1 with ⟨b, hb⟩; rcases hpar2 with ⟨c, hc⟩; rcases hpar3 with ⟨d, hd⟩
      fin_cases i
      · refine ⟨a, ?_⟩; dsimp only [Fin.zero_eta, Fin.isValue]; rw [hval0]; have : k 0 + k 1 = 2 * a := by omega
        rw [this]; push_cast; ring
      · refine ⟨b, ?_⟩; dsimp only [Fin.mk_one, Fin.isValue]; rw [hval1, hb]; push_cast; ring
      · refine ⟨c, ?_⟩; dsimp only [Fin.isValue]; change hadamardIso ((1 / Real.sqrt 2 : ℝ) • x) 2 = _; rw [hval2, hc]; push_cast; ring
      · refine ⟨d, ?_⟩; dsimp only [Fin.isValue]; change hadamardIso ((1 / Real.sqrt 2 : ℝ) • x) 3 = _; rw [hval3, hd]; push_cast; ring
    · right
      intro i
      have hodd0 : ∃ a : ℤ, k 0 + k 1 = 2 * a + 1 := by
        obtain ⟨a, ha⟩ := Int.not_even_iff_odd.mp hpar; exact ⟨a, ha⟩
      rcases hodd0 with ⟨a, ha⟩
      have hodd1 : ∃ b : ℤ, k 0 - k 1 = 2 * b + 1 := ⟨a - k 1, by omega⟩
      have hodd2 : ∃ c : ℤ, k 2 + k 3 = 2 * c + 1 := ⟨m - a - 1, by omega⟩
      have hodd3 : ∃ d : ℤ, k 2 - k 3 = 2 * d + 1 := ⟨m - a - 1 - k 3, by omega⟩
      rcases hodd1 with ⟨b, hb⟩; rcases hodd2 with ⟨c, hc⟩; rcases hodd3 with ⟨d, hd⟩
      fin_cases i
      · refine ⟨a, ?_⟩; change hadamardIso ((1 / Real.sqrt 2 : ℝ) • x) 0 = _; rw [hval0, ha]; push_cast; ring
      · refine ⟨b, ?_⟩; change hadamardIso ((1 / Real.sqrt 2 : ℝ) • x) 1 = _; rw [hval1, hb]; push_cast; ring
      · refine ⟨c, ?_⟩; change hadamardIso ((1 / Real.sqrt 2 : ℝ) • x) 2 = _; rw [hval2, hc]; push_cast; ring
      · refine ⟨d, ?_⟩; change hadamardIso ((1 / Real.sqrt 2 : ℝ) • x) 3 = _; rw [hval3, hd]; push_cast; ring
  · intro hy
    refine ⟨Real.sqrt 2 • hadamardIso y, ?_, ?_⟩
    · have h0 : (Real.sqrt 2 • hadamardIso y) 0 = y 0 + y 1 := by
        simp only [PiLp.smul_apply, smul_eq_mul, hadamardIso, LinearIsometryEquiv.coe_mk,
          LinearEquiv.coe_mk, hadamardLin, LinearMap.coe_mk, AddHom.coe_mk, mkE4_0]
        field_simp [hs]
      have h1 : (Real.sqrt 2 • hadamardIso y) 1 = y 0 - y 1 := by
        simp only [PiLp.smul_apply, smul_eq_mul, hadamardIso, LinearIsometryEquiv.coe_mk,
          LinearEquiv.coe_mk, hadamardLin, LinearMap.coe_mk, AddHom.coe_mk, mkE4_1]
        field_simp [hs]
      have h2 : (Real.sqrt 2 • hadamardIso y) 2 = y 2 + y 3 := by
        simp only [PiLp.smul_apply, smul_eq_mul, hadamardIso, LinearIsometryEquiv.coe_mk,
          LinearEquiv.coe_mk, hadamardLin, LinearMap.coe_mk, AddHom.coe_mk, mkE4_2]
        field_simp [hs]
      have h3 : (Real.sqrt 2 • hadamardIso y) 3 = y 2 - y 3 := by
        simp only [PiLp.smul_apply, smul_eq_mul, hadamardIso, LinearIsometryEquiv.coe_mk,
          LinearEquiv.coe_mk, hadamardLin, LinearMap.coe_mk, AddHom.coe_mk, mkE4_3]
        field_simp [hs]
      rcases hy with hyZ | hyH
      · choose k hk using hyZ
        refine ⟨fun i => ?_, ⟨k 0 + k 2, ?_⟩⟩
        · fin_cases i
          · exact ⟨k 0 + k 1, by change (Real.sqrt 2 • hadamardIso y) 0 = _; rw [h0, hk 0, hk 1]; push_cast; ring⟩
          · exact ⟨k 0 - k 1, by change (Real.sqrt 2 • hadamardIso y) 1 = _; rw [h1, hk 0, hk 1]; push_cast; ring⟩
          · exact ⟨k 2 + k 3, by change (Real.sqrt 2 • hadamardIso y) 2 = _; rw [h2, hk 2, hk 3]; push_cast; ring⟩
          · exact ⟨k 2 - k 3, by change (Real.sqrt 2 • hadamardIso y) 3 = _; rw [h3, hk 2, hk 3]; push_cast; ring⟩
        · rw [Fin.sum_univ_four, h0, h1, h2, h3, hk 0, hk 1, hk 2, hk 3]
          push_cast; ring
      · choose k hk using hyH
        refine ⟨fun i => ?_, ⟨k 0 + k 2 + 1, ?_⟩⟩
        · fin_cases i
          · exact ⟨k 0 + k 1 + 1, by change (Real.sqrt 2 • hadamardIso y) 0 = _; rw [h0, hk 0, hk 1]; push_cast; ring⟩
          · exact ⟨k 0 - k 1, by change (Real.sqrt 2 • hadamardIso y) 1 = _; rw [h1, hk 0, hk 1]; push_cast; ring⟩
          · exact ⟨k 2 + k 3 + 1, by change (Real.sqrt 2 • hadamardIso y) 2 = _; rw [h2, hk 2, hk 3]; push_cast; ring⟩
          · exact ⟨k 2 - k 3, by change (Real.sqrt 2 • hadamardIso y) 3 = _; rw [h3, hk 2, hk 3]; push_cast; ring⟩
        · rw [Fin.sum_univ_four, h0, h1, h2, h3, hk 0, hk 1, hk 2, hk 3]
          push_cast; ring
    · dsimp only
      rw [smul_smul, one_div_mul_cancel hs, one_smul]
      exact hadamardLin_invol y

/-! ## AH §1 Rounding Lemma: `dist(x, D₄) ≥ 1 → x ∈ P₄ \ D₄` -/

/-- Every point `x ∈ ℝ⁴` at distance `≥ 1` from every point of `D₄` belongs to `P₄ \ D₄`. -/
theorem ah_rounding_lemma (x : E4) (hx : ∀ d ∈ D4, 1 ≤ ‖x - d‖) :
    x ∈ P4 ∧ x ∉ D4 := by
  have hxnot : x ∉ D4 := by
    intro hmem
    have h1 := hx x hmem
    rw [sub_self, norm_zero] at h1
    linarith
  refine ⟨?_, hxnot⟩
  -- Round each coordinate `x i` to nearest integer `k i = round (x i)`
  let k : Fin 4 → ℤ := fun i => round (x i)
  let r : Fin 4 → ℝ := fun i => x i - (k i : ℝ)
  have hr_abs : ∀ i : Fin 4, |r i| ≤ 1 / 2 := fun i => abs_sub_round (x i)
  let kvec : E4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i => (k i : ℝ))
  have hk_sq : ‖x - kvec‖ ^ 2 = ∑ i : Fin 4, (r i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [kvec, r]
  by_cases hpar : Even (∑ i : Fin 4, k i)
  · -- Even parity: `kvec ∈ D4`, so `∑ r_i² ≥ 1` while each `r_i² ≤ 1/4`, forcing `|r_i| = 1/2` for all `i`.
    have hkD4 : kvec ∈ D4 := by
      rcases hpar with ⟨m, hm⟩
      refine ⟨fun i => ⟨k i, by simp [kvec]⟩, ⟨m, ?_⟩⟩
      have : (∑ i : Fin 4, kvec i) = ((∑ i : Fin 4, k i : ℤ) : ℝ) := by
        simp [kvec]
      rw [this, hm]; push_cast; ring
    have hge1 : 1 ≤ ∑ i : Fin 4, (r i) ^ 2 := by
      have h1 := hx kvec hkD4
      rw [← hk_sq]
      nlinarith [norm_nonneg (x - kvec)]
    have hle_quarter : ∀ i : Fin 4, (r i) ^ 2 ≤ 1 / 4 := fun i => by
      have h := hr_abs i
      nlinarith [abs_nonneg (r i), sq_abs (r i)]
    have heq_quarter : ∀ i : Fin 4, (r i) ^ 2 = 1 / 4 := by
      intro i
      have hsum_le : ∑ j : Fin 4, (r j) ^ 2 ≤ 1 := by
        calc ∑ j : Fin 4, (r j) ^ 2 ≤ ∑ _j : Fin 4, (1 / 4 : ℝ) :=
              Finset.sum_le_sum fun j _ => hle_quarter j
          _ = 1 := by norm_num
      have hsum_eq : ∑ j : Fin 4, (r j) ^ 2 = 1 := le_antisymm hsum_le hge1
      by_contra hne
      have hlt : (r i) ^ 2 < 1 / 4 := lt_of_le_of_ne (hle_quarter i) hne
      have hstrict : ∑ j : Fin 4, (r j) ^ 2 < ∑ _j : Fin 4, (1 / 4 : ℝ) :=
        Finset.sum_lt_sum (fun j _ => hle_quarter j) ⟨i, Finset.mem_univ i, hlt⟩
      norm_num at hstrict
      linarith
    right
    intro i
    have habs : |r i| = 1 / 2 := by
      have h1 := heq_quarter i
      have h2 : |r i| ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (r i)]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp habs with hpos | hneg
    · refine ⟨k i, ?_⟩
      dsimp [r] at hpos; linarith
    · refine ⟨k i - 1, ?_⟩
      dsimp [r] at hneg; push_cast; linarith
  · -- Odd parity: pick `j` maximizing `|r j|` and flip `k j` by `±1` toward `x j` to restore even parity.
    obtain ⟨j, _, hjmax⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 4 => |r i|)
      ⟨0, Finset.mem_univ 0⟩
    let sgn : ℤ := if 0 ≤ r j then 1 else -1
    let k' : Fin 4 → ℤ := Function.update k j (k j + sgn)
    let k'vec : E4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i => (k' i : ℝ))
    have hk'D4 : k'vec ∈ D4 := by
      have hodd : Odd (∑ i : Fin 4, k i) := Int.not_even_iff_odd.mp hpar
      rcases hodd with ⟨m, hm⟩
      have hsum' : ∑ i : Fin 4, k' i = (∑ i : Fin 4, k i) + sgn := by
        simp only [k']
        rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
        have := Finset.add_sum_erase Finset.univ k (Finset.mem_univ j)
        omega
      have heven' : ∃ m' : ℤ, ∑ i : Fin 4, k' i = 2 * m' := by
        dsimp [sgn] at hsum' ⊢
        split_ifs at hsum' ⊢
        · exact ⟨m + 1, by omega⟩
        · exact ⟨m, by omega⟩
      rcases heven' with ⟨m', hm'⟩
      refine ⟨fun i => ⟨k' i, by simp [k'vec]⟩, ⟨m', ?_⟩⟩
      have : (∑ i : Fin 4, k'vec i) = ((∑ i : Fin 4, k' i : ℤ) : ℝ) := by simp [k'vec]
      rw [this, hm']; push_cast; ring
    have hge1 : 1 ≤ ‖x - k'vec‖ ^ 2 := by
      have h1 := hx k'vec hk'D4
      nlinarith [norm_nonneg (x - k'vec)]
    have hj_term : (x j - k'vec j) ^ 2 = (1 - |r j|) ^ 2 := by
      have hkj : k'vec j = (k j : ℝ) + (sgn : ℝ) := by
        simp [k'vec, k']
      rw [hkj]
      have hsub : x j - ((k j : ℝ) + (sgn : ℝ)) = r j - (sgn : ℝ) := by dsimp [r]; ring
      rw [hsub]
      dsimp [sgn]
      split_ifs with h0
      · rw [abs_of_nonneg h0]; push_cast; ring
      · rw [abs_of_neg (not_le.mp h0)]; push_cast; ring
    have hother : ∀ i : Fin 4, i ≠ j → (x i - k'vec i) ^ 2 = (r i) ^ 2 := by
      intro i hij
      have hki : k'vec i = (k i : ℝ) := by simp [k'vec, k', hij]
      rw [hki]
    have hsq' : ‖x - k'vec‖ ^ 2 = (1 - |r j|) ^ 2 + ∑ i ∈ Finset.univ.erase j, (r i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hj_term]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hother i hij]
    have hrest_le : ∑ i ∈ Finset.univ.erase j, (r i) ^ 2 ≤ 3 * |r j| ^ 2 := by
      calc ∑ i ∈ Finset.univ.erase j, (r i) ^ 2
          ≤ ∑ _i ∈ Finset.univ.erase j, |r j| ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi : |r i| ≤ |r j| := hjmax i (Finset.mem_univ i)
            rw [← sq_abs]
            nlinarith [abs_nonneg (r i), abs_nonneg (r j)]
        _ = 3 * |r j| ^ 2 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
            norm_num
    have ht_le : |r j| ≤ 1 / 2 := hr_abs j
    have ht_nonneg : 0 ≤ |r j| := abs_nonneg (r j)
    -- `1 ≤ (1 - t)² + 3t² = 1 - 2t + 4t²` with `0 ≤ t ≤ 1/2` forces `t = 0` or `t = 1/2`!
    have ht_quad : 0 ≤ |r j| * (2 * |r j| - 1) := by linarith
    have ht_cases : |r j| = 0 ∨ |r j| = 1 / 2 := by
      by_cases h0 : |r j| = 0
      · exact Or.inl h0
      · right
        have hpos : 0 < |r j| := lt_of_le_of_ne ht_nonneg (Ne.symm h0)
        have : 2 * |r j| - 1 ≥ 0 := by nlinarith
        linarith
    rcases ht_cases with ht0 | hthalf
    · left
      intro i
      have hi0 : |r i| = 0 := le_antisymm (le_trans (hjmax i (Finset.mem_univ i)) (le_of_eq ht0)) (abs_nonneg _)
      have hri0 : r i = 0 := abs_eq_zero.mp hi0
      refine ⟨k i, ?_⟩
      dsimp [r] at hri0; linarith
    · -- `t = 1/2`, so equality must hold in `hrest_le`, forcing `|r i| = 1/2` for all `i`!
      have heq_sum : ∑ i ∈ Finset.univ.erase j, (r i) ^ 2 = 3 / 4 := by
        have h1 : 3 / 4 ≤ ∑ i ∈ Finset.univ.erase j, (r i) ^ 2 := by
          rw [hthalf] at hsq'
          linarith
        have h2 : ∑ i ∈ Finset.univ.erase j, (r i) ^ 2 ≤ 3 / 4 := by
          rw [hthalf] at hrest_le
          linarith
        exact le_antisymm h2 h1
      have hall_half : ∀ i : Fin 4, |r i| = 1 / 2 := by
        intro i
        by_cases hij : i = j
        · rw [hij, hthalf]
        · by_contra hne
          have hlt : |r i| < 1 / 2 := lt_of_le_of_ne (hr_abs i) hne
          have hsq_lt : (r i) ^ 2 < 1 / 4 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (r i)]
          have hstrict : ∑ m ∈ Finset.univ.erase j, (r m) ^ 2 <
              ∑ _m ∈ Finset.univ.erase j, (1 / 4 : ℝ) :=
            Finset.sum_lt_sum
              (fun m _ => by rw [← sq_abs]; nlinarith [hr_abs m, abs_nonneg (r m)])
              ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩, hsq_lt⟩
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j)] at hstrict
          have h34 : (3 : ℕ) • (1 / 4 : ℝ) = 3 / 4 := by norm_num
          change ∑ m ∈ Finset.univ.erase j, r m ^ 2 < (3 : ℕ) • (1 / 4 : ℝ) at hstrict
          linarith
      right
      intro i
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp (hall_half i) with hpos | hneg
      · refine ⟨k i, ?_⟩; dsimp [r] at hpos; linarith
      · refine ⟨k i - 1, ?_⟩; dsimp [r] at hneg; push_cast; linarith

/-! ## Subgroup / lattice basics and minimal norms of `D4` and `P4` -/

/-- `D4` is closed under addition. -/
theorem D4_add_mem {x y : E4} (hx : x ∈ D4) (hy : y ∈ D4) : x + y ∈ D4 := by
  rcases hx with ⟨hxint, mx, hmx⟩
  rcases hy with ⟨hyint, my, hmy⟩
  refine ⟨fun i => ?_, ⟨mx + my, ?_⟩⟩
  · rcases hxint i with ⟨kx, hkx⟩; rcases hyint i with ⟨ky, hky⟩
    exact ⟨kx + ky, by simp [hkx, hky]⟩
  · have hsum : (∑ i : Fin 4, (x + y) i) = (∑ i : Fin 4, x i) + (∑ i : Fin 4, y i) := by
      simp [Finset.sum_add_distrib]
    rw [hsum, hmx, hmy]; push_cast; ring

/-- `D4` is closed under negation. -/
theorem D4_neg_mem {x : E4} (hx : x ∈ D4) : -x ∈ D4 := by
  rcases hx with ⟨hxint, mx, hmx⟩
  refine ⟨fun i => ?_, ⟨-mx, ?_⟩⟩
  · rcases hxint i with ⟨kx, hkx⟩
    exact ⟨-kx, by simp [hkx]⟩
  · have hsum : (∑ i : Fin 4, (-x) i) = -(∑ i : Fin 4, x i) := by
      simp [Finset.sum_neg_distrib]
    rw [hsum, hmx]; push_cast; ring

/-- `D4` is closed under subtraction. -/
theorem D4_sub_mem {x y : E4} (hx : x ∈ D4) (hy : y ∈ D4) : x - y ∈ D4 := by
  rw [sub_eq_add_neg]; exact D4_add_mem hx (D4_neg_mem hy)

/-- Every nonzero vector of `D4` has squared norm at least `2`. -/
theorem D4_min_sq_norm {x : E4} (hx : x ∈ D4) (hne : x ≠ 0) : 2 ≤ ‖x‖ ^ 2 := by
  rcases hx with ⟨hxint, m, hm⟩
  choose k hk using hxint
  have hsum : k 0 + k 1 + k 2 + k 3 = 2 * m := by
    have : ((k 0 + k 1 + k 2 + k 3 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
      push_cast
      have h1 : (∑ i : Fin 4, x i) = x 0 + x 1 + x 2 + x 3 := Fin.sum_univ_four _
      rw [← hk 0, ← hk 1, ← hk 2, ← hk 3, ← h1]
      exact hm
    exact_mod_cast this
  have hsq : ‖x‖ ^ 2 = ((k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 : ℤ) : ℝ) := by
    rw [norm_sq_E4, hk 0, hk 1, hk 2, hk 3]; push_cast; ring
  have hpos : (0 : ℤ) < k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := by
    have hnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    rw [hsq] at hnorm
    exact_mod_cast hnorm
  have heven : Even (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) := by
    have hmod : ∀ a : ℤ, (a ^ 2 - a) % 2 = 0 := fun a => by
      rcases Int.even_or_odd a with ⟨t, ht⟩ | ⟨t, ht⟩
      · have h1 : a ^ 2 - a = 2 * (2 * t ^ 2 - t) := by rw [ht]; ring
        omega
      · have h1 : a ^ 2 - a = 2 * (2 * t ^ 2 + t) := by rw [ht]; ring
        omega
    have hdiff : ((k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) - (k 0 + k 1 + k 2 + k 3)) % 2 = 0 := by
      have h0 := hmod (k 0); have h1 := hmod (k 1); have h2 := hmod (k 2); have h3 := hmod (k 3)
      omega
    rw [Int.even_iff]
    omega
  rcases heven with ⟨t, ht⟩
  have hge2 : (2 : ℤ) ≤ k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := by omega
  rw [hsq]
  exact_mod_cast hge2

/-- Every nonzero vector of `P4` has squared norm at least `1`. -/
theorem P4_min_sq_norm {x : E4} (hx : x ∈ P4) (hne : x ≠ 0) : 1 ≤ ‖x‖ ^ 2 := by
  have hmem : x ∈ (fun v : E4 => hadamardIso ((1 / Real.sqrt 2 : ℝ) • v)) '' D4 := by
    rw [hadamardIso_image_D4_div_sqrt2]; exact hx
  rcases hmem with ⟨v, hvD4, rfl⟩
  have hvne : v ≠ 0 := by
    intro h0; apply hne; simp [h0]
  have h2 := D4_min_sq_norm hvD4 hvne
  rw [hadamardIso.norm_map, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))), mul_pow, one_div_pow,
    Real.sq_sqrt (by norm_num)]
  linarith

/-- Every inner product `⟪p, d⟫` with `p ∈ P4` and `d ∈ D4` is an integer (`P4 = D4*`). -/
theorem inner_P4_D4_int {p d : E4} (hp : p ∈ P4) (hd : d ∈ D4) :
    ∃ z : ℤ, ⟪p, d⟫ = (z : ℝ) := by
  rcases hd with ⟨hdint, md, hmd⟩
  choose kd hkd using hdint
  have hsumd : kd 0 + kd 1 + kd 2 + kd 3 = 2 * md := by
    have : ((kd 0 + kd 1 + kd 2 + kd 3 : ℤ) : ℝ) = ((2 * md : ℤ) : ℝ) := by
      push_cast
      have h1 : (∑ i : Fin 4, d i) = d 0 + d 1 + d 2 + d 3 := Fin.sum_univ_four _
      rw [← hkd 0, ← hkd 1, ← hkd 2, ← hkd 3, ← h1]
      exact hmd
    exact_mod_cast this
  rcases hp with hpZ | hpH
  · choose kp hkp using hpZ
    refine ⟨kp 0 * kd 0 + kp 1 * kd 1 + kp 2 * kd 2 + kp 3 * kd 3, ?_⟩
    rw [inner_E4, hkp 0, hkp 1, hkp 2, hkp 3, hkd 0, hkd 1, hkd 2, hkd 3]
    push_cast; ring
  · choose kp hkp using hpH
    refine ⟨kp 0 * kd 0 + kp 1 * kd 1 + kp 2 * kd 2 + kp 3 * kd 3 + md, ?_⟩
    rw [inner_E4, hkp 0, hkp 1, hkp 2, hkp 3, hkd 0, hkd 1, hkd 2, hkd 3]
    have hmd_cast : ((2 * md : ℤ) : ℝ) = ((kd 0 + kd 1 + kd 2 + kd 3 : ℤ) : ℝ) := by
      rw [hsumd]
    push_cast at hmd_cast ⊢
    linarith

/-! ## Density preservation under translation and bounded shifts -/

/-- Translating a counting configuration preserves centered-ball density. -/
theorem density_translate (X : CountingConfig) (t : E4) (ρ : ℝ)
    (hdens : X.HasDensity ρ) :
    (X.translate t).HasDensity ρ := by
  have hvol_ratio : ∀ c : ℝ,
      Tendsto (fun R : ℝ => volume.real (Metric.ball (0 : E4) (R + c)) /
          volume.real (Metric.ball (0 : E4) R)) atTop (nhds 1) := by
    intro c
    have hev : ∀ᶠ R : ℝ in atTop,
        volume.real (Metric.ball (0 : E4) (R + c)) / volume.real (Metric.ball (0 : E4) R) =
          (1 + c / R) ^ 4 := by
      filter_upwards [Filter.eventually_gt_atTop (max 1 (|c| + 1))] with R hR
      have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_of_lt hR))
      have hRc : 0 ≤ R + c := by
        have h1 : |c| + 1 < R := lt_of_le_of_lt (le_max_right _ _) hR
        linarith [neg_abs_le c]
      rw [volume_ball_E4 (R + c) hRc, volume_ball_E4 R (le_of_lt hR0)]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hRne : R ≠ 0 := ne_of_gt hR0
      field_simp [hpi, hRne]
    have hlim : Tendsto (fun R : ℝ => (1 + c / R) ^ 4) atTop (nhds ((1 + 0) ^ 4)) := by
      refine Tendsto.pow ?_ 4
      exact tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero, one_pow] at hlim
    exact hlim.congr' (hev.mono fun _ h => h.symm)
  have hcount_le : ∀ R : ℝ,
      (X.translate t).countInBall R ≤ X.countInBall (R + ‖t‖) := by
    intro R
    unfold CountingConfig.countInBall
    let S1 := ((X.translate t).locallyFinite R).toFinset
    let S2 := (X.locallyFinite (R + ‖t‖)).toFinset
    calc ∑ x ∈ S1, (X.translate t).mult x
        = ∑ x ∈ S1, X.mult (x - t) := rfl
      _ = ∑ y ∈ S1.image (fun x => x - t), X.mult y := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact sub_left_inj.mp hab
      _ ≤ ∑ y ∈ S2, X.mult y := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro y hy
          rw [Finset.mem_image] at hy
          rcases hy with ⟨x, hx, rfl⟩
          rw [Set.Finite.mem_toFinset] at hx ⊢
          refine ⟨?_, hx.2⟩
          have hx1 : ‖x‖ < R := by
            have := Metric.mem_ball.mp hx.1
            rwa [dist_zero_right] at this
          rw [Metric.mem_ball, dist_zero_right]
          calc ‖x - t‖ ≤ ‖x‖ + ‖t‖ := norm_sub_le x t
            _ < R + ‖t‖ := by linarith
  have hcount_ge : ∀ R : ℝ,
      X.countInBall (R - ‖t‖) ≤ (X.translate t).countInBall R := by
    intro R
    unfold CountingConfig.countInBall
    let S1 := (X.locallyFinite (R - ‖t‖)).toFinset
    let S2 := ((X.translate t).locallyFinite R).toFinset
    calc ∑ y ∈ S1, X.mult y
        = ∑ y ∈ S1, (X.translate t).mult (y + t) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp [CountingConfig.translate]
      _ = ∑ x ∈ S1.image (fun y => y + t), (X.translate t).mult x := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact add_right_cancel hab
      _ ≤ ∑ x ∈ S2, (X.translate t).mult x := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro x hx
          rw [Finset.mem_image] at hx
          rcases hx with ⟨y, hy, rfl⟩
          rw [Set.Finite.mem_toFinset] at hy ⊢
          refine ⟨?_, by simpa [CountingConfig.translate] using hy.2⟩
          have hy1 : ‖y‖ < R - ‖t‖ := by
            have := Metric.mem_ball.mp hy.1
            rwa [dist_zero_right] at this
          rw [Metric.mem_ball, dist_zero_right]
          calc ‖y + t‖ ≤ ‖y‖ + ‖t‖ := norm_add_le y t
            _ < (R - ‖t‖) + ‖t‖ := by linarith
            _ = R := sub_add_cancel R ‖t‖
  have hlower : Tendsto (fun R : ℝ =>
      ((X.countInBall (R - ‖t‖) : ℝ) / volume.real (Metric.ball (0 : E4) (R - ‖t‖))) *
        (volume.real (Metric.ball (0 : E4) (R - ‖t‖)) / volume.real (Metric.ball (0 : E4) R)))
      atTop (nhds (ρ * 1)) := by
    refine Tendsto.mul ?_ ?_
    · exact hdens.comp (Filter.tendsto_atTop_add_const_right atTop (-‖t‖) tendsto_id)
    · simpa [sub_eq_add_neg] using hvol_ratio (-‖t‖)
  have hupper : Tendsto (fun R : ℝ =>
      ((X.countInBall (R + ‖t‖) : ℝ) / volume.real (Metric.ball (0 : E4) (R + ‖t‖))) *
        (volume.real (Metric.ball (0 : E4) (R + ‖t‖)) / volume.real (Metric.ball (0 : E4) R)))
      atTop (nhds (ρ * 1)) := by
    refine Tendsto.mul ?_ ?_
    · exact hdens.comp (Filter.tendsto_atTop_add_const_right atTop ‖t‖ tendsto_id)
    · exact hvol_ratio ‖t‖
  rw [mul_one] at hlower hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (‖t‖ + 1)] with R hR
    have hR0 : 0 < R := by linarith [norm_nonneg t]
    have hRm : 0 < R - ‖t‖ := by linarith
    have hv1 : 0 < volume.real (Metric.ball (0 : E4) (R - ‖t‖)) := by
      rw [volume_ball_E4 _ (le_of_lt hRm)]; positivity
    have hv2 : 0 < volume.real (Metric.ball (0 : E4) R) := by
      rw [volume_ball_E4 _ (le_of_lt hR0)]; positivity
    rw [div_mul_div_cancel₀ (ne_of_gt hv1)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcount_ge R) (le_of_lt hv2)
  · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := by linarith
    have hRp : 0 < R + ‖t‖ := by linarith [norm_nonneg t]
    have hv1 : 0 < volume.real (Metric.ball (0 : E4) (R + ‖t‖)) := by
      rw [volume_ball_E4 _ (le_of_lt hRp)]; positivity
    have hv2 : 0 < volume.real (Metric.ball (0 : E4) R) := by
      rw [volume_ball_E4 _ (le_of_lt hR0)]; positivity
    rw [div_mul_div_cancel₀ (ne_of_gt hv1)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcount_le R) (le_of_lt hv2)

end IntegralSquaredDist
