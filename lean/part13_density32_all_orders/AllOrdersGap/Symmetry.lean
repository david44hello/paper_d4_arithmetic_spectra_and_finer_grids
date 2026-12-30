-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Statements
public import AllOrdersGap.LatticeBasic

/-!
# Symmetry Group of `D₄`/`P₄`/`FPoly` and Transverse Rejection Soundness

Four tools for §§2, 4 and 5.
1. Signed permutations and the normalized Hadamard involution preserve
   the checkerboard, its dual, the root set, the torsion data and the
   primitive average. They preserve the two root exclusions and
   transport projected strict inequalities between matching sections.
2. Every primitive `w ∈ P4` of squared norm `k` has an image `w'` under
   such a symmetry with `W = 2 w'` satisfying `CanonicalDirW W (4 * k)`.
3. **CRT unit lifting:** For `h ∣ n` (`n > 0`) and `Nat.Coprime a h`, there exists `k` with
   `Nat.Coprime k n` and `k ≡ a [MOD h]`.
4. **Transverse rejection soundness (shared by §2 at `31/250` and §4 at `49/400`):**
   - `TransverseLiftRejected B h u num den → ProjDistSqLt S x n (num / den)`
   - `TransverseRootRejected B h u → ¬ NoExcludedRootPatterns x`.
-/

@[expose] public section
noncomputable section

namespace AllOrdersGap.Symmetry

open Real AllOrdersGap.LatticeBasic
open scoped InnerProductSpace BigOperators Classical Matrix

/-! ## 1. CRT Unit Lifting (`h ∣ n` and `(a, h) = 1` → `∃ k, (k, n) = 1 ∧ k ≡ a [MOD h]`) -/

/-- Lift a unit `a` modulo `h` (`h ∣ n`, `0 < n`) to a unit `k` modulo `n` with `k ≡ a [MOD h]`.
Standard CRT construction: `k = a + h * m` where `m` is chosen so `p ∤ a + h * m` for each
prime `p ∣ n` not dividing `h` (take `m = ∏_{p ∣ n, p ∤ h, p ∣ a} p`? Even simpler:
`m = ∏_{p ∈ n.primeFactors, ¬ p ∣ h ∧ ¬ p ∣ a} p`, then if `p ∣ n, p ∤ h`:
if `p ∣ a`, `p ∤ m` so `p ∤ a + h*m`; if `p ∤ a`, `p ∣ m` so `p ∤ a + h*m`!). -/
theorem exists_coprime_lift {h n a : ℕ} (_hh : 0 < h) (hn : 0 < n) (_hdvd : h ∣ n)
    (hcop : Nat.Coprime a h) :
    ∃ k : ℕ, Nat.Coprime k n ∧ k % h = a % h := by
  let S : Finset ℕ := n.primeFactors.filter fun p => ¬ (p ∣ h) ∧ ¬ (p ∣ a)
  let m : ℕ := ∏ p ∈ S, p
  let k : ℕ := a + h * m
  refine ⟨k, ?_, ?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hgt : 1 < Nat.gcd k n := by
      have hpos : 0 < Nat.gcd k n := Nat.gcd_pos_of_pos_right k hn
      omega
    obtain ⟨p, hp_prime, hp_gcd⟩ := Nat.exists_prime_and_dvd hne
    have hp_k : p ∣ k := hp_gcd.trans (Nat.gcd_dvd_left k n)
    have hp_n : p ∣ n := hp_gcd.trans (Nat.gcd_dvd_right k n)
    have hp_pf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_n, hn.ne'⟩
    by_cases hph : p ∣ h
    · -- Then p ∣ a since k = a + h * m
      have hpa : p ∣ a := (Nat.dvd_add_left (dvd_mul_of_dvd_left hph m)).mp hp_k
      have h1 : p ∣ Nat.gcd a h := Nat.dvd_gcd hpa hph
      rw [hcop.gcd_eq_one] at h1
      exact hp_prime.not_dvd_one h1
    · by_cases hpa : p ∣ a
      · -- p ∤ h and p ∣ a: so p ∉ S, hence p ∤ m, hence p ∤ h * m, contradiction!
        have hp_hm : p ∣ h * m := (Nat.dvd_add_right hpa).mp hp_k
        have hp_m : p ∣ m := (hp_prime.dvd_mul.mp hp_hm).resolve_left hph
        have hex_q : ∃ q ∈ S, p ∣ q :=
          (hp_prime.prime.dvd_finsetProd_iff (S := S) fun q => q).mp hp_m
        obtain ⟨q, hqS, hpq⟩ := hex_q
        have hq_info := Finset.mem_filter.mp hqS
        have hqp := Nat.prime_of_mem_primeFactors hq_info.1
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hqp).mp hpq
        subst heq
        exact hq_info.2.2 hpa
      · -- p ∤ h and p ∤ a: so p ∈ S, hence p ∣ m, hence p ∣ h * m, hence p ∣ a, contradiction!
        have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp_pf, hph, hpa⟩
        have hp_m : p ∣ m := Finset.dvd_prod_of_mem _ hpS
        have hp_hm : p ∣ h * m := dvd_mul_of_dvd_right hp_m h
        exact hpa ((Nat.dvd_add_left hp_hm).mp hp_k)
  · simp [k, Nat.add_mul_mod_self_left]

/-! ## 2. Normalized Hadamard `H4` and Signed Permutations -/

/-- Normalized Hadamard involution `H₄(x) = (1/2)(x₀+x₁+x₂+x₃, x₀+x₁-x₂-x₃, x₀-x₁+x₂-x₃, x₀-x₁-x₂+x₃)`. -/
def H4Lin : E4 ≃ₗᵢ[ℝ] E4 where
  toFun x := WithLp.toLp 2
    ![(x 0 + x 1 + x 2 + x 3) / 2, (x 0 + x 1 - x 2 - x 3) / 2,
      (x 0 - x 1 + x 2 - x 3) / 2, (x 0 - x 1 - x 2 + x 3) / 2]
  invFun x := WithLp.toLp 2
    ![(x 0 + x 1 + x 2 + x 3) / 2, (x 0 + x 1 - x 2 - x 3) / 2,
      (x 0 - x 1 + x 2 - x 3) / 2, (x 0 - x 1 - x 2 + x 3) / 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by ext i; fin_cases i <;> simp <;> ring
  right_inv x := by ext i; fin_cases i <;> simp <;> ring
  norm_map' x := by
    change ‖WithLp.toLp 2
        ![(x 0 + x 1 + x 2 + x 3) / 2, (x 0 + x 1 - x 2 - x 3) / 2,
          (x 0 - x 1 + x 2 - x 3) / 2, (x 0 - x 1 - x 2 + x 3) / 2]‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2
        ![(x 0 + x 1 + x 2 + x 3) / 2, (x 0 + x 1 - x 2 - x 3) / 2,
          (x 0 - x 1 + x 2 - x 3) / 2, (x 0 - x 1 - x 2 + x 3) / 2]‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    nlinarith [norm_nonneg x, norm_nonneg (WithLp.toLp 2
        ![(x 0 + x 1 + x 2 + x 3) / 2, (x 0 + x 1 - x 2 - x 3) / 2,
          (x 0 - x 1 + x 2 - x 3) / 2, (x 0 - x 1 - x 2 + x 3) / 2])]

/-- Signed coordinate permutation linear isometry `(σ, s) ↦ (i ↦ s i * x (σ i))`. -/
def signedPermLin (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    E4 ≃ₗᵢ[ℝ] E4 where
  toFun x := WithLp.toLp 2 fun i => (s i : ℝ) * x (σ i)
  invFun x := WithLp.toLp 2 fun i => (s (σ.symm i) : ℝ) * x (σ.symm i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by ext i; simp [mul_left_comm]
  left_inv x := by
    ext i
    rcases hs (σ.symm i) with h | h <;> simp [h]
  right_inv x := by
    ext i
    rcases hs i with h | h <;> simp [h]
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun i : Fin 4 => (s i : ℝ) * x (σ i))‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (fun i : Fin 4 => (s i : ℝ) * x (σ i))‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      have hterm : ∀ i : Fin 4, ((s i : ℝ) * x (σ i)) ^ 2 = x (σ i) ^ 2 := fun i => by
        rcases hs i with h | h <;> simp [h]
      simp_rw [hterm]
      exact Equiv.sum_comp σ (fun i => x i ^ 2)
    nlinarith [norm_nonneg x, norm_nonneg (WithLp.toLp 2 (fun i : Fin 4 => (s i : ℝ) * x (σ i)))]

/-- An orthogonal symmetry `g : E4 ≃ₗᵢ[ℝ] E4` is a `D4`-symmetry if it preserves `D4`, `P4`,
and `FPoly` (satisfied by all signed coordinate permutations, `H4Lin`, and their compositions). -/
structure IsD4Sym (g : E4 ≃ₗᵢ[ℝ] E4) : Prop where
  maps_D4 : ∀ v : E4, g v ∈ D4 ↔ v ∈ D4
  maps_P4 : ∀ w : E4, g w ∈ P4 ↔ w ∈ P4
  preserves_F : ∀ x : E4, FPoly (g x) = FPoly x

lemma IsD4Sym.refl : IsD4Sym (LinearIsometryEquiv.refl ℝ E4) :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => rfl⟩

lemma IsD4Sym.symm {g : E4 ≃ₗᵢ[ℝ] E4} (hg : IsD4Sym g) : IsD4Sym g.symm :=
  ⟨fun v => by simpa using (hg.maps_D4 (g.symm v)).symm,
   fun w => by simpa using (hg.maps_P4 (g.symm w)).symm,
   fun x => by simpa using (hg.preserves_F (g.symm x)).symm⟩

lemma IsD4Sym.trans {g₁ g₂ : E4 ≃ₗᵢ[ℝ] E4} (h1 : IsD4Sym g₁) (h2 : IsD4Sym g₂) :
    IsD4Sym (g₁.trans g₂) :=
  ⟨fun v => (h2.maps_D4 (g₁ v)).trans (h1.maps_D4 v),
   fun w => (h2.maps_P4 (g₁ w)).trans (h1.maps_P4 w),
   fun x => (h2.preserves_F (g₁ x)).trans (h1.preserves_F x)⟩

lemma IsD4Sym.preserves_PrimAvg {g : E4 ≃ₗᵢ[ℝ] E4} (hg : IsD4Sym g) (x : E4) (n : ℕ) :
    PrimAvg (g x) n = PrimAvg x n := by
  unfold PrimAvg
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_smul, hg.preserves_F]

lemma IsD4Sym.preserves_InU {g : E4 ≃ₗᵢ[ℝ] E4} (hg : IsD4Sym g) (x : E4) :
    InU (g x) ↔ InU x := by
  unfold InU
  rw [← map_smul]
  exact hg.maps_D4 _

lemma IsD4Sym.preserves_TorusOrder {g : E4 ≃ₗᵢ[ℝ] E4} (hg : IsD4Sym g) (x : E4) (n : ℕ) :
    TorusOrder (g x) n ↔ TorusOrder x n := by
  unfold TorusOrder
  simp only [← map_smul, hg.maps_P4]

lemma IsD4Sym.preserves_Admissible {g : E4 ≃ₗᵢ[ℝ] E4} (hg : IsD4Sym g) (x : E4) (n : ℕ) :
    Admissible (g x) n ↔ Admissible x n := by
  unfold Admissible
  rw [hg.preserves_TorusOrder]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun k hk w hw => ?_⟩
    have h := h3 k hk (g w) ((hg.maps_P4 w).mpr hw)
    rw [← map_smul, ← map_sub, g.norm_map] at h
    exact h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun k hk w hw => ?_⟩
    have h := h3 k hk (g.symm w) ((hg.symm.maps_P4 w).mpr hw)
    have hnorm : ‖(k : ℝ) • g x - w‖ = ‖(k : ℝ) • x - g.symm w‖ := by
      rw [← g.symm.norm_map, map_sub, map_smul, LinearIsometryEquiv.symm_apply_apply]
    rw [hnorm]; exact h

lemma IsD4Sym.preserves_Obstruction {g : E4 ≃ₗᵢ[ℝ] E4} (hg : IsD4Sym g) (x : E4) (n : ℕ) :
    Obstruction (g x) n ↔ Obstruction x n := by
  unfold Obstruction
  rw [hg.preserves_Admissible, hg.preserves_InU, hg.preserves_PrimAvg]

lemma IsD4Sym.preserves_NoExcludedRootPatterns {g : E4 ≃ₗᵢ[ℝ] E4} (hg : IsD4Sym g) (x : E4) :
    NoExcludedRootPatterns (g x) ↔ NoExcludedRootPatterns x := by
  have hroot : ∀ r : E4, g r ∈ D4Roots ↔ r ∈ D4Roots := fun r => by
    simp only [D4Roots, Set.mem_ofPred_eq, hg.maps_D4, g.norm_map]
  unfold NoExcludedRootPatterns
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun r hr => ?_, fun r₁ hr₁ r₂ hr₂ hip => ?_⟩
    · have := h1 (g r) ((hroot r).mpr hr)
      rwa [g.inner_map_map] at this
    · have := h2 (g r₁) ((hroot r₁).mpr hr₁) (g r₂) ((hroot r₂).mpr hr₂) (by rwa [g.inner_map_map])
      rwa [g.inner_map_map, g.inner_map_map] at this
  · rintro ⟨h1, h2⟩
    refine ⟨fun r hr => ?_, fun r₁ hr₁ r₂ hr₂ hip => ?_⟩
    · have := h1 (g.symm r) ((hroot (g.symm r)).mp (by simpa using hr))
      have hip1 : ⟪g.symm r, x⟫_ℝ = ⟪r, g x⟫_ℝ := by
        rw [← g.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      rwa [hip1] at this
    · have := h2 (g.symm r₁) ((hroot (g.symm r₁)).mp (by simpa using hr₁))
        (g.symm r₂) ((hroot (g.symm r₂)).mp (by simpa using hr₂))
        (by rwa [g.symm.inner_map_map])
      have hip1 : ⟪g.symm r₁, x⟫_ℝ = ⟪r₁, g x⟫_ℝ := by
        rw [← g.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      have hip2 : ⟪g.symm r₂, x⟫_ℝ = ⟪r₂, g x⟫_ℝ := by
        rw [← g.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      rwa [hip1, hip2] at this

lemma IsD4Sym.preserves_PrimitiveInP {g : E4 ≃ₗᵢ[ℝ] E4} (hg : IsD4Sym g) (w : E4) :
    PrimitiveInP (g w) ↔ PrimitiveInP w := by
  unfold PrimitiveInP
  simp only [hg.maps_P4, map_ne_zero_iff g g.injective, ← map_smul]

lemma IsD4Sym.preserves_RestrictedOrder_perp {g : E4 ≃ₗᵢ[ℝ] E4} (hg : IsD4Sym g)
    (w x : E4) (h : ℕ) :
    RestrictedOrder {v ∈ D4 | ⟪v, g w⟫_ℝ = 0} (g x) h ↔
    RestrictedOrder {v ∈ D4 | ⟪v, w⟫_ℝ = 0} x h := by
  have heq : ∀ k : ℕ,
      (∀ v ∈ {v ∈ D4 | ⟪v, g w⟫_ℝ = 0}, ∃ m : ℤ, (k : ℝ) * ⟪v, g x⟫_ℝ = (m : ℝ)) ↔
      (∀ v ∈ {v ∈ D4 | ⟪v, w⟫_ℝ = 0}, ∃ m : ℤ, (k : ℝ) * ⟪v, x⟫_ℝ = (m : ℝ)) := by
    intro k
    constructor
    · intro hk v ⟨hvD, hvw⟩
      have := hk (g v) ⟨(hg.maps_D4 v).mpr hvD, by rwa [g.inner_map_map]⟩
      rwa [g.inner_map_map] at this
    · intro hk v ⟨hvD, hvw⟩
      have hvw' : ⟪g.symm v, w⟫_ℝ = 0 := by
        rw [← g.inner_map_map, LinearIsometryEquiv.apply_symm_apply]; exact hvw
      have := hk (g.symm v) ⟨(hg.symm.maps_D4 v).mpr hvD, hvw'⟩
      have hgx : ⟪g.symm v, x⟫_ℝ = ⟪v, g x⟫_ℝ := by
        rw [← g.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      rwa [hgx] at this
  unfold RestrictedOrder
  simp only [heq]

lemma IsD4Sym.preserves_ProjDistSqLt_perp {g : E4 ≃ₗᵢ[ℝ] E4} (hg : IsD4Sym g)
    (w x : E4) (n : ℕ) (c : ℝ) :
    ProjDistSqLt {v ∈ D4 | ⟪v, g w⟫_ℝ = 0} (g x) n c ↔
    ProjDistSqLt {v ∈ D4 | ⟪v, w⟫_ℝ = 0} x n c := by
  unfold ProjDistSqLt HasPhaseLift
  constructor
  · rintro ⟨k, hk, z, hz, hzn⟩
    refine ⟨k, hk, g.symm z, fun v ⟨hvD, hvw⟩ => ?_, by rwa [g.symm.norm_map]⟩
    have := hz (g v) ⟨(hg.maps_D4 v).mpr hvD, by rwa [g.inner_map_map]⟩
    have h1 : ⟪g v, z⟫_ℝ = ⟪v, g.symm z⟫_ℝ := by
      rw [← g.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
    rwa [h1, g.inner_map_map] at this
  · rintro ⟨k, hk, z, hz, hzn⟩
    refine ⟨k, hk, g z, fun v ⟨hvD, hvw⟩ => ?_, by rwa [g.norm_map]⟩
    have hvw' : ⟪g.symm v, w⟫_ℝ = 0 := by
      rw [← g.inner_map_map, LinearIsometryEquiv.apply_symm_apply]; exact hvw
    have := hz (g.symm v) ⟨(hg.symm.maps_D4 v).mpr hvD, hvw'⟩
    have h1 : ⟪g.symm v, z⟫_ℝ = ⟪v, g z⟫_ℝ := by
      rw [← g.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    have h2 : ⟪g.symm v, x⟫_ℝ = ⟪v, g x⟫_ℝ := by
      rw [← g.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    rwa [h1, h2] at this

/-! ## 3. Transverse Lift & Root Rejection Soundness (Shared by §§2 and 4) -/

/-- Exact `4 × 4` block-lower-triangular determinant: if `M 0 3 = M 1 3 = M 2 3 = 0`,
then `M.det = det3 (top-left 3×3) * M 3 3`. -/
private lemma det_block_lower_3_1 (M : Matrix (Fin 4) (Fin 4) ℤ)
    (h03 : M 0 3 = 0) (h13 : M 1 3 = 0) (h23 : M 2 3 = 0) :
    M.det = det3 (Matrix.of fun r s : Fin 3 => M r.castSucc s.castSucc) * M 3 3 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.det_fin_three,
    Fin.succAbove, Fin.castSucc_zero, Fin.castSucc_one, Fin.val_zero, Fin.val_one, Fin.val_two,
    det3, Matrix.of_apply,
    show (0 : Fin 4) < 1 by decide, show (0 : Fin 4) < 2 by decide,
    show (0 : Fin 4) < 3 by decide, show (1 : Fin 4) < 2 by decide,
    show (1 : Fin 4) < 3 by decide, show (2 : Fin 4) < 3 by decide,
    show ¬ (1 : Fin 4) < 1 by decide, show ¬ (2 : Fin 4) < 1 by decide,
    show ¬ (2 : Fin 4) < 2 by decide,
    show ¬ (0 : Fin 4) < 0 by decide, show ¬ (1 : Fin 4) < 0 by decide,
    show ¬ (2 : Fin 4) < 0 by decide,
    ↓reduceIte, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc,
    Fin.reduceCastSucc, Fin.isValue, show ((3 : Fin 4) : ℕ) = 3 by rfl]
  rw [h03, h13, h23]
  norm_num
  ring

private lemma bezout_four {a b c d : ℤ}
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) (Nat.gcd c.natAbs d.natAbs) = 1) :
    ∃ u0 u1 u2 u3 : ℤ, u0 * a + u1 * b + u2 * c + u3 * d = 1 := by
  let g1 : ℤ := (Nat.gcd a.natAbs b.natAbs : ℤ)
  let g2 : ℤ := (Nat.gcd c.natAbs d.natAbs : ℤ)
  have h1 : g1 = a * Int.gcdA a b + b * Int.gcdB a b := by
    simpa [g1, Int.gcd] using Int.gcd_eq_gcd_ab a b
  have h2 : g2 = c * Int.gcdA c d + d * Int.gcdB c d := by
    simpa [g2, Int.gcd] using Int.gcd_eq_gcd_ab c d
  have h3 : (1 : ℤ) = g1 * Int.gcdA g1 g2 + g2 * Int.gcdB g1 g2 := by
    have hg : (Int.gcd g1 g2 : ℤ) = 1 := by
      have : Int.gcd g1 g2 = 1 := by
        simpa [g1, g2, Int.gcd] using hgcd
      exact_mod_cast this
    simpa [hg] using Int.gcd_eq_gcd_ab g1 g2
  refine ⟨Int.gcdA g1 g2 * Int.gcdA a b, Int.gcdA g1 g2 * Int.gcdB a b,
          Int.gcdB g1 g2 * Int.gcdA c d, Int.gcdB g1 g2 * Int.gcdB c d, ?_⟩
  linear_combination -h3 - Int.gcdA g1 g2 * h1 - Int.gcdB g1 g2 * h2

/-- Every vector `v ∈ D₄ ∩ W^⊥` is an integer linear combination of any section basis `b`
with `det3 (Gram(b)) = dot4 W W`. -/
lemma section_basis_span_D4_perp {W : Fin 4 → ℤ} {b : Fin 3 → Fin 4 → ℤ}
    (hb : IsSectionBasis W b) (hW_prim : CanonicalDirW W (dot4 W W)) :
    ∀ v : Fin 4 → ℤ, (∑ i : Fin 4, v i) % 2 = 0 → dot4 v W = 0 →
      ∃ c : Fin 3 → ℤ, v = fun i => ∑ r : Fin 3, c r * b r i := by
  intro v hv_ev hv_dot
  -- Step 1: construct b4 ∈ D4 with dot4 b4 W = 2 via 4-argument Bezout
  have hpar := hW_prim.2.2.2.2.2.2.2.1
  have hgcd := hW_prim.2.2.2.2.2.2.2.2
  obtain ⟨u0, u1, u2, u3, hbez⟩ := bezout_four hgcd
  let b4 : Fin 4 → ℤ := ![u0, u1, u2, 2 * u3 - u0 - u1 - u2]
  have hb4_ev : (∑ i : Fin 4, b4 i) % 2 = 0 := by
    simp only [Fin.sum_univ_four, b4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  have hb4_W : dot4 b4 W = 2 := by
    have h0 : 2 * ((W 0 - W 3) / 2) = W 0 - W 3 := by have := hpar 3; omega
    have h1 : 2 * ((W 1 - W 3) / 2) = W 1 - W 3 := by have := hpar 1; have := hpar 3; omega
    have h2 : 2 * ((W 2 - W 3) / 2) = W 2 - W 3 := by have := hpar 2; have := hpar 3; omega
    simp only [dot4, Fin.sum_univ_four, b4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination 2 * hbez - u0 * h0 - u1 * h1 - u2 * h2
  -- Step 2: form A (rows b0, b1, b2, b4) and Q (rows b0, b1, b2, W); prove A.det = ±2
  let A : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![b 0, b 1, b 2, b4]
  let Q : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![b 0, b 1, b 2, W]
  have hQQ_det : (Q * Qᵀ).det = (dot4 W W) ^ 2 := by
    have h03 : (Q * Qᵀ) 0 3 = 0 := by simpa [Q, Matrix.mul_apply, dot4] using (hb.1 0).2
    have h13 : (Q * Qᵀ) 1 3 = 0 := by simpa [Q, Matrix.mul_apply, dot4] using (hb.1 1).2
    have h23 : (Q * Qᵀ) 2 3 = 0 := by simpa [Q, Matrix.mul_apply, dot4] using (hb.1 2).2
    rw [det_block_lower_3_1 (Q * Qᵀ) h03 h13 h23]
    have htl : (Matrix.of fun r s : Fin 3 => (Q * Qᵀ) r.castSucc s.castSucc) =
        Matrix.of fun r s : Fin 3 => dot4 (b r) (b s) := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [Q, Matrix.mul_apply, dot4]
    have h33 : (Q * Qᵀ) 3 3 = dot4 W W := by simp [Q, Matrix.mul_apply, dot4]
    rw [htl, hb.2, h33, sq]
  have hAQ_det : (A * Qᵀ).det = 2 * dot4 W W := by
    have h03 : (A * Qᵀ) 0 3 = 0 := by simpa [A, Q, Matrix.mul_apply, dot4] using (hb.1 0).2
    have h13 : (A * Qᵀ) 1 3 = 0 := by simpa [A, Q, Matrix.mul_apply, dot4] using (hb.1 1).2
    have h23 : (A * Qᵀ) 2 3 = 0 := by simpa [A, Q, Matrix.mul_apply, dot4] using (hb.1 2).2
    rw [det_block_lower_3_1 (A * Qᵀ) h03 h13 h23]
    have htl : (Matrix.of fun r s : Fin 3 => (A * Qᵀ) r.castSucc s.castSucc) =
        Matrix.of fun r s : Fin 3 => dot4 (b r) (b s) := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [A, Q, Matrix.mul_apply, dot4]
    have h33 : (A * Qᵀ) 3 3 = 2 := by simpa [A, Q, Matrix.mul_apply, dot4] using hb4_W
    rw [htl, hb.2, h33]; ring
  have hQ_sq : Q.det ^ 2 = (dot4 W W) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at hQQ_det
    exact hQQ_det
  have hAQ : A.det * Q.det = 2 * dot4 W W := by
    rw [← Matrix.det_transpose Q, ← Matrix.det_mul]; exact hAQ_det
  have hA_sq : A.det ^ 2 = 4 := by
    have hWpos : dot4 W W ≠ 0 := hW_prim.2.2.2.2.2.1.ne'
    have h1 : (A.det ^ 2 - 4) * (dot4 W W) ^ 2 = 0 := by
      calc (A.det ^ 2 - 4) * (dot4 W W) ^ 2
          = A.det ^ 2 * Q.det ^ 2 - 4 * (dot4 W W) ^ 2 := by rw [hQ_sq]; ring
        _ = (A.det * Q.det) ^ 2 - (2 * dot4 W W) ^ 2 := by ring
        _ = 0 := by rw [hAQ]; ring
    have h2 := mul_eq_zero.mp h1 |>.resolve_right (pow_ne_zero 2 hWpos)
    omega
  -- Step 3: replace col 3 of A by half-row-sum to get unimodular A' (det = ±1)
  let E : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of ![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1], ![0, 0, 0, 1]]
  let D2 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.diagonal ![1, 1, 1, 2]
  let A' : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun r i =>
    if i = 3 then (∑ j : Fin 4, A r j) / 2 else A r i
  have hrow_ev : ∀ r : Fin 4, (∑ j : Fin 4, A r j) % 2 = 0 := fun r => by
    fin_cases r
    · exact (hb.1 0).1
    · exact (hb.1 1).1
    · exact (hb.1 2).1
    · exact hb4_ev
  have hAE : A * E = A' * D2 := by
    ext r i
    fin_cases i
    · simp [E, D2, A', Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_four]
    · simp [E, D2, A', Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_four]
    · simp [E, D2, A', Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_four]
    · have h := hrow_ev r
      simp only [Fin.sum_univ_four] at h
      simp [E, D2, A', Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_four]
      omega
  have hE_det : E.det = 1 := by decide
  have hD2_det : D2.det = 2 := by decide
  have hA'_sq : A'.det ^ 2 = 1 := by
    have hdet := congr_arg Matrix.det hAE
    rw [Matrix.det_mul, Matrix.det_mul, hE_det, hD2_det, mul_one] at hdet
    rw [hdet] at hA_sq
    linarith only [hA_sq]
  -- Step 4: solve c4 ᵥ* A' = v' using adjugate of A', then show c4 3 = 0
  let v' : Fin 4 → ℤ := ![v 0, v 1, v 2, (∑ j : Fin 4, v j) / 2]
  let c4 : Fin 4 → ℤ := A'.det • (A'.transpose.adjugate *ᵥ v')
  have hc4_A' : ∀ i : Fin 4, ∑ r : Fin 4, c4 r * A' r i = v' i := by
    have hmul : A'.transpose *ᵥ c4 = v' := by
      simp only [c4, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
        Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.det_transpose, smul_smul, ← sq, hA'_sq, one_smul]
    intro i
    have hi := congr_fun hmul i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
  have hc4_A : ∀ i : Fin 4, ∑ r : Fin 4, c4 r * A r i = v i := by
    have h0 : ∑ r : Fin 4, c4 r * A r 0 = v 0 := by simpa [A', v'] using hc4_A' 0
    have h1 : ∑ r : Fin 4, c4 r * A r 1 = v 1 := by simpa [A', v'] using hc4_A' 1
    have h2 : ∑ r : Fin 4, c4 r * A r 2 = v 2 := by simpa [A', v'] using hc4_A' 2
    have h3 : ∑ r : Fin 4, c4 r * A r 3 = v 3 := by
      have hsum3 : ∑ r : Fin 4, c4 r * ((∑ j : Fin 4, A r j) / 2) = (∑ j : Fin 4, v j) / 2 := by
        simpa [A', v'] using hc4_A' 3
      have h2sum : ∑ r : Fin 4, c4 r * (∑ j : Fin 4, A r j) = ∑ j : Fin 4, v j := by
        have hv2 : 2 * ((∑ j : Fin 4, v j) / 2) = ∑ j : Fin 4, v j := by omega
        rw [← hv2, ← hsum3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hr2 : 2 * ((∑ j : Fin 4, A r j) / 2) = ∑ j : Fin 4, A r j := by
          have := hrow_ev r; omega
        rw [mul_left_comm (2 : ℤ), hr2]
      have hswap : ∑ r : Fin 4, c4 r * (∑ j : Fin 4, A r j) =
          (∑ r : Fin 4, c4 r * A r 0) + (∑ r : Fin 4, c4 r * A r 1) +
          (∑ r : Fin 4, c4 r * A r 2) + (∑ r : Fin 4, c4 r * A r 3) := by
        simp only [Fin.sum_univ_four, mul_add, Finset.sum_add_distrib]
      rw [hswap, h0, h1, h2] at h2sum
      simp only [Fin.sum_univ_four] at h2sum ⊢
      exact add_left_cancel h2sum
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hc4_3 : c4 3 = 0 := by
    have hdot : ∑ r : Fin 4, c4 r * dot4 (A r) W = dot4 v W := by
      simp only [dot4, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hc4_A i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hv_dot, Fin.sum_univ_four] at hdot
    have hA0 : dot4 (A 0) W = 0 := (hb.1 0).2
    have hA1 : dot4 (A 1) W = 0 := (hb.1 1).2
    have hA2 : dot4 (A 2) W = 0 := (hb.1 2).2
    have hA3 : dot4 (A 3) W = 2 := hb4_W
    rw [hA0, hA1, hA2, hA3] at hdot
    omega
  refine ⟨fun r => c4 r.castSucc, funext fun i => ?_⟩
  rw [← hc4_A i, Fin.sum_univ_four, hc4_3, zero_mul, add_zero, Fin.sum_univ_three]
  rfl

/-- Soundness of `TransverseLiftRejected`: if `(b, B)` is a section basis of `S = D₄ ∩ W^⊥`,
`h ∣ n`, `h * ⟪b_r, x⟫ ≡ u_r (mod h)`, and `TransverseLiftRejected B h u num den` holds,
then `ProjDistSqLt S x n (num / den)`. -/
theorem transverseLiftRejected_sound {W : Fin 4 → ℤ} {b : Fin 3 → Fin 4 → ℤ}
    {x : E4} {n h : ℕ} {u : Fin 3 → ℤ} {num den : ℤ}
    (hden : 0 < den) (hh : 0 < h) (hn : 0 < n) (hdvd : h ∣ n)
    (hb : IsSectionBasis W b) (hW_prim : CanonicalDirW W (dot4 W W))
    (hu : ∀ r : Fin 3, ∃ m : ℤ, (h : ℝ) * ⟪intVec (b r), x⟫_ℝ = (u r : ℝ) + (h : ℝ) * (m : ℝ))
    (hrej : TransverseLiftRejected (Matrix.of fun r s => dot4 (b r) (b s)) h u num den) :
    ProjDistSqLt {v ∈ D4 | ⟪v, ((1 / 2 : ℝ) • intVec W)⟫_ℝ = 0} x n ((num : ℝ) / (den : ℝ)) := by
  set B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun r s => dot4 (b r) (b s)
  obtain ⟨a, _, _, ha_cop, z, e, hz_mod, _, _, hquad⟩ := hrej
  obtain ⟨k, hk_cop, hk_mod⟩ := exists_coprime_lift hh hn hdvd ha_cop
  -- Define y = (1 / (h * det3 B)) • ∑ r, (adj(B) * (z + h e))_r • intVec (b r)
  let wv : Fin 3 → ℤ := fun r => z r + (h : ℤ) * e r
  let D : ℤ := det3 B
  have hD_pos : 0 < D := by
    have h1 := hb.2
    have h2 := hW_prim.2.2.2.2.2.1
    change det3 B = dot4 W W at h1
    omega
  let c00 := B 1 1 * B 2 2 - B 1 2 * B 2 1
  let c01 := -(B 1 0 * B 2 2 - B 1 2 * B 2 0)
  let c02 := B 1 0 * B 2 1 - B 1 1 * B 2 0
  let c10 := -(B 0 1 * B 2 2 - B 0 2 * B 2 1)
  let c11 := B 0 0 * B 2 2 - B 0 2 * B 2 0
  let c12 := -(B 0 0 * B 2 1 - B 0 1 * B 2 0)
  let c20 := B 0 1 * B 1 2 - B 0 2 * B 1 1
  let c21 := -(B 0 0 * B 1 2 - B 0 2 * B 1 0)
  let c22 := B 0 0 * B 1 1 - B 0 1 * B 1 0
  let adj : Fin 3 → ℤ :=
    ![c00 * wv 0 + c01 * wv 1 + c02 * wv 2,
      c10 * wv 0 + c11 * wv 1 + c12 * wv 2,
      c20 * wv 0 + c21 * wv 1 + c22 * wv 2]
  -- Algebraic identities: B * adj = D • wv (since B is symmetric) and adjᵀ B adj = D * quadAdj3 B wv!
  have hB_symm : ∀ r s : Fin 3, B r s = B s r := fun r s => by
    simp only [B, Matrix.of_apply, dot4]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hB_adj : ∀ r : Fin 3, ∑ s : Fin 3, B r s * adj s = D * wv r := by
    intro r
    have hs01 := hB_symm 0 1; have hs02 := hB_symm 0 2; have hs12 := hB_symm 1 2
    rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) r with rfl | rfl | rfl <;>
      simp only [Fin.sum_univ_three, adj, D, det3, c00, c01, c02, c10, c11, c12, c20, c21, c22,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      (rw [← hs01, ← hs02, ← hs12]; ring)
  -- Construct lifting vector y ∈ E4
  let y : E4 := ((1 : ℝ) / ((h : ℝ) * (D : ℝ))) • ∑ s : Fin 3, (adj s : ℝ) • intVec (b s)
  refine ⟨k, hk_cop, y, ?_, ?_⟩
  · -- Verify HasPhaseLift on all v ∈ S = D4 ∩ W^⊥
    intro v ⟨hvD, hvw⟩
    obtain ⟨vz, hvz, hvev⟩ := hvD
    have hv_mod2 : (∑ i : Fin 4, vz i) % 2 = 0 := Int.even_iff.mp hvev
    have hv_dot : dot4 vz W = 0 := by
      have h1 : ⟪intVec vz, (1 / 2 : ℝ) • intVec W⟫_ℝ = 0 := by
        have hv_eq : v = intVec vz := by ext i; exact hvz i
        rw [← hv_eq]; exact hvw
      rw [inner_smul_right, mul_eq_zero] at h1
      have h2 : ⟪intVec vz, intVec W⟫_ℝ = 0 := h1.resolve_left (by norm_num)
      have h3 : (dot4 vz W : ℝ) = ⟪intVec vz, intVec W⟫_ℝ := by
        simp only [dot4, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, intVec]
        push_cast; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      exact_mod_cast (h3.trans h2)
    obtain ⟨c, hc⟩ := section_basis_span_D4_perp hb hW_prim vz hv_mod2 hv_dot
    have hv_comb : v = ∑ r : Fin 3, (c r : ℝ) • intVec (b r) := by
      ext i; rw [hvz i, congr_fun hc i]
      simp only [intVec, Int.cast_sum, Int.cast_mul]
      rfl
    -- Check phase on each basis vector intVec (b r)
    have hphase_b : ∀ r : Fin 3, ∃ m : ℤ, ⟪intVec (b r), y⟫_ℝ = (k : ℝ) * ⟪intVec (b r), x⟫_ℝ + (m : ℝ) := by
      intro r
      have hip_y : ⟪intVec (b r), y⟫_ℝ = (wv r : ℝ) / (h : ℝ) := by
        simp only [y, inner_smul_right, inner_sum]
        have hinner_b : ∀ s : Fin 3, ⟪intVec (b r), intVec (b s)⟫_ℝ = (B r s : ℝ) := by
          intro s
          simp only [B, Matrix.of_apply, dot4, EuclideanSpace.inner_eq_star_dotProduct,
            star_trivial, dotProduct, intVec]
          push_cast; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        simp_rw [hinner_b]
        have hsum_eq : ∑ s : Fin 3, (adj s : ℝ) * (B r s : ℝ) = (D : ℝ) * (wv r : ℝ) := by
          have := congr_arg ((↑) : ℤ → ℝ) (hB_adj r)
          push_cast at this
          rw [← this]; refine Finset.sum_congr rfl fun s _ => mul_comm _ _
        rw [hsum_eq]
        have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
        have hhR : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
        field_simp
      obtain ⟨m₀, hm₀⟩ := hu r
      obtain ⟨q, hq⟩ := hz_mod r
      -- k ≡ a (mod h), so k - a = t * h for some integer t
      have hka : (h : ℤ) ∣ (k : ℤ) - (a : ℤ) := by
        have : (k : ℤ) % (h : ℤ) = (a : ℤ) % (h : ℤ) := by exact_mod_cast hk_mod
        exact Int.modEq_iff_dvd.mp (show (a : ℤ) ≡ k [ZMOD h] from this.symm)
      obtain ⟨t, ht⟩ := hka
      have hhR : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
      refine ⟨e r - q - t * u r - (k : ℤ) * m₀, ?_⟩
      rw [hip_y]
      have h1 : (h : ℝ) * ⟪intVec (b r), x⟫_ℝ = (u r : ℝ) + (h : ℝ) * (m₀ : ℝ) := hm₀
      have h2 : (a : ℝ) * (u r : ℝ) - (z r : ℝ) = (h : ℝ) * (q : ℝ) := by exact_mod_cast hq
      have h3 : (k : ℝ) - (a : ℝ) = (h : ℝ) * (t : ℝ) := by exact_mod_cast ht
      have h4 : (wv r : ℝ) = (z r : ℝ) + (h : ℝ) * (e r : ℝ) := by simp [wv]
      push_cast
      rw [div_eq_iff hhR]
      linear_combination h4 - h2 - (u r : ℝ) * h3 - (k : ℝ) * h1
    choose mb hmb using hphase_b
    refine ⟨∑ r : Fin 3, c r * mb r, ?_⟩
    rw [hv_comb, sum_inner]
    simp_rw [inner_smul_left, RCLike.conj_to_real, hmb]
    push_cast
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]
    congr 1
    rw [sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by
      rw [inner_smul_left, RCLike.conj_to_real]; ring
  · -- Verify ‖y‖² = quadAdj3 B wv / (h² * D) < num / den
    have hnorm_sq : ‖y‖ ^ 2 = (quadAdj3 B wv : ℝ) / ((h : ℝ) ^ 2 * (D : ℝ)) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [y, inner_smul_left, inner_smul_right, RCLike.conj_to_real, sum_inner, inner_sum]
      have hinner_b : ∀ r s : Fin 3, ⟪intVec (b r), intVec (b s)⟫_ℝ = (B r s : ℝ) := by
        intro r s
        simp only [B, Matrix.of_apply, dot4, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, dotProduct, intVec]
        push_cast; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      simp_rw [hinner_b]
      have hpull :
          (1 / ((h : ℝ) * (D : ℝ))) * ∑ r : Fin 3, (adj r : ℝ) *
            ((1 / ((h : ℝ) * (D : ℝ))) * ∑ s : Fin 3, (adj s : ℝ) * (B s r : ℝ)) =
          (1 / ((h : ℝ) * (D : ℝ))) ^ 2 * ∑ r : Fin 3, (adj r : ℝ) *
            ∑ s : Fin 3, (adj s : ℝ) * (B r s : ℝ) := by
        rw [sq, mul_assoc]; congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_left_comm (adj r : ℝ)]
        congr 2
        exact Finset.sum_congr rfl fun s _ => by rw [hB_symm s r]
      rw [hpull]
      have hquad_eq : ∑ r : Fin 3, (adj r : ℝ) * ∑ s : Fin 3, (adj s : ℝ) * (B r s : ℝ) =
          (D : ℝ) * (quadAdj3 B wv : ℝ) := by
        have h1 : ∀ r : Fin 3, ∑ s : Fin 3, (adj s : ℝ) * (B r s : ℝ) = (D : ℝ) * (wv r : ℝ) := by
          intro r
          have := congr_arg ((↑) : ℤ → ℝ) (hB_adj r)
          push_cast at this
          rw [← this]; refine Finset.sum_congr rfl fun s _ => mul_comm _ _
        simp_rw [h1]
        have h2 : ∑ r : Fin 3, (adj r : ℝ) * ((D : ℝ) * (wv r : ℝ)) =
            (D : ℝ) * ∑ r : Fin 3, (wv r : ℝ) * (adj r : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        rw [h2]
        congr 1
        simp only [Fin.sum_univ_three, quadAdj3, adj, c00, c01, c02, c10, c11, c12, c20, c21, c22,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        push_cast; ring
      rw [hquad_eq]
      have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
      have hhR : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
      field_simp
    rw [hnorm_sq]
    have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hh_posR : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
    rw [div_lt_div_iff₀ (by positivity) hdenR]
    have hquadR : (den : ℝ) * (quadAdj3 B wv : ℝ) < (num : ℝ) * (h : ℝ) ^ 2 * (D : ℝ) := by
      exact_mod_cast hquad
    linarith

/-- Soundness of `TransverseRootRejected`: if `(b, B)` is a section basis and `h * ⟪b_r, x⟫ ≡ u_r (mod h)`,
then `TransverseRootRejected B h u` contradicts `NoExcludedRootPatterns x`. -/
theorem transverseRootRejected_sound {W : Fin 4 → ℤ} {b : Fin 3 → Fin 4 → ℤ}
    {x : E4} {h : ℕ} {u : Fin 3 → ℤ}
    (hh : 0 < h) (hb : IsSectionBasis W b)
    (hu : ∀ r : Fin 3, ∃ m : ℤ, (h : ℝ) * ⟪intVec (b r), x⟫_ℝ = (u r : ℝ) + (h : ℝ) * (m : ℝ))
    (hrej : TransverseRootRejected (Matrix.of fun r s => dot4 (b r) (b s)) h u)
    (hno : NoExcludedRootPatterns x) : False := by
  set B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun r s => dot4 (b r) (b s)
  have hB_symm : ∀ r s : Fin 3, B r s = B s r := fun r s => by
    simp only [B, Matrix.of_apply, dot4]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hmkRoot : ∀ c : Fin 3 → ℤ, (∑ r, ∑ s, c r * B r s * c s) = 2 →
      let v : E4 := ∑ r : Fin 3, (c r : ℝ) • intVec (b r)
      v ∈ D4Roots ∧ ∃ m : ℤ, (h : ℝ) * ⟪v, x⟫_ℝ = ((∑ r : Fin 3, c r * u r : ℤ) : ℝ) + (h : ℝ) * (m : ℝ) := by
    intro c hc2 v
    constructor
    · refine ⟨⟨fun i => ∑ r : Fin 3, c r * b r i, fun i => ?_, ?_⟩, ?_⟩
      · simp only [v, intVec, Int.cast_sum, Int.cast_mul]
        rfl
      · rw [Int.even_iff]
        have hsum : ∑ i : Fin 4, ∑ r : Fin 3, c r * b r i = ∑ r : Fin 3, c r * ∑ i : Fin 4, b r i := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
        rw [hsum]
        have heach : ∀ r : Fin 3, (c r * ∑ i : Fin 4, b r i) % 2 = 0 := fun r => by
          rw [Int.mul_emod, (hb.1 r).1, mul_zero, Int.zero_emod]
        simp only [Fin.sum_univ_three]
        have h0 := heach 0; have h1 := heach 1; have h2 := heach 2; omega
      · rw [← real_inner_self_eq_norm_sq]
        simp only [v, sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        have hinner_b : ∀ r s : Fin 3, ⟪intVec (b r), intVec (b s)⟫_ℝ = (B r s : ℝ) := by
          intro r s
          simp only [B, Matrix.of_apply, dot4, EuclideanSpace.inner_eq_star_dotProduct,
            star_trivial, dotProduct, intVec]
          push_cast; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        simp_rw [hinner_b]
        have := congr_arg ((↑) : ℤ → ℝ) hc2
        push_cast at this
        rw [← this]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by rw [hB_symm s r]; ring
    · choose mb hmb using hu
      refine ⟨∑ r : Fin 3, c r * mb r, ?_⟩
      simp only [v, sum_inner, inner_smul_left, RCLike.conj_to_real, Finset.mul_sum]
      have h1 : ∀ r : Fin 3, (h : ℝ) * ((c r : ℝ) * ⟪intVec (b r), x⟫_ℝ) =
          (c r : ℝ) * ((u r : ℝ) + (h : ℝ) * (mb r : ℝ)) := fun r => by
        rw [← hmb r]; ring
      simp_rw [h1]
      push_cast
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ => by ring
  rcases hrej with ⟨c, _, hc2, h2dvd, hndvd⟩ | ⟨c₁, c₂, _, _, hc1, hc2, hc12, hmod⟩
  · -- Half phase on root v
    obtain ⟨hvR, m, hm⟩ := hmkRoot c hc2
    obtain ⟨k, hk⟩ := h2dvd
    have hhR : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
    have h2ip : 2 * ⟪∑ r : Fin 3, (c r : ℝ) • intVec (b r), x⟫_ℝ = ((k + 2 * m : ℤ) : ℝ) := by
      have hkR : 2 * ((∑ r : Fin 3, c r * u r : ℤ) : ℝ) = (h : ℝ) * (k : ℝ) := by exact_mod_cast hk
      apply mul_left_cancel₀ hhR
      push_cast; linarith
    have hk_odd : Odd (k + 2 * m) := by
      rw [Int.odd_iff]
      by_contra hne
      have hk_even : k % 2 = 0 := by omega
      obtain ⟨q, rfl⟩ := Int.even_iff.mpr hk_even
      apply hndvd
      exact ⟨q, by linarith⟩
    exact hno.1 _ hvR ⟨k + 2 * m, h2ip, hk_odd⟩
  · -- Triangle third phase on roots v₁, v₂ with inner product -1
    obtain ⟨hv1R, m₁, hm₁⟩ := hmkRoot c₁ hc1
    obtain ⟨hv2R, m₂, hm₂⟩ := hmkRoot c₂ hc2
    have hip12 : ⟪∑ r : Fin 3, (c₁ r : ℝ) • intVec (b r),
                  ∑ s : Fin 3, (c₂ s : ℝ) • intVec (b s)⟫_ℝ = -1 := by
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hinner_b : ∀ r s : Fin 3, ⟪intVec (b r), intVec (b s)⟫_ℝ = (B r s : ℝ) := by
        intro r s
        simp only [B, Matrix.of_apply, dot4, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, dotProduct, intVec]
        push_cast; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      simp_rw [hinner_b]
      have := congr_arg ((↑) : ℤ → ℝ) hc12
      push_cast at this
      rw [← this, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_comm, Finset.sum_mul]
    have hhR : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
    have hhZ : (h : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hh.ne'
    rcases hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · let q₁ := (3 * ∑ r : Fin 3, c₁ r * u r) / (3 * (h : ℤ))
      let q₂ := (3 * ∑ r : Fin 3, c₂ r * u r) / (3 * (h : ℤ))
      have heq1 : 3 * ∑ r : Fin 3, c₁ r * u r = (h : ℤ) * (3 * q₁ + 1) := by
        have := Int.mul_ediv_add_emod (3 * ∑ r : Fin 3, c₁ r * u r) (3 * (h : ℤ))
        rw [h1] at this; dsimp [q₁]; linarith
      have heq2 : 3 * ∑ r : Fin 3, c₂ r * u r = (h : ℤ) * (3 * q₂ + 1) := by
        have := Int.mul_ediv_add_emod (3 * ∑ r : Fin 3, c₂ r * u r) (3 * (h : ℤ))
        rw [h2] at this; dsimp [q₂]; linarith
      refine hno.2 _ hv1R _ hv2R hip12 ⟨3 * q₁ + 1 + 3 * m₁, 3 * q₂ + 1 + 3 * m₂, ?_, ?_, Or.inl ⟨by omega, by omega⟩⟩
      · apply mul_left_cancel₀ hhR
        have h1R : 3 * ((∑ r : Fin 3, c₁ r * u r : ℤ) : ℝ) = (h : ℝ) * (3 * q₁ + 1 : ℝ) := by
          exact_mod_cast heq1
        push_cast; linarith
      · apply mul_left_cancel₀ hhR
        have h2R : 3 * ((∑ r : Fin 3, c₂ r * u r : ℤ) : ℝ) = (h : ℝ) * (3 * q₂ + 1 : ℝ) := by
          exact_mod_cast heq2
        push_cast; linarith
    · let q₁ := (3 * ∑ r : Fin 3, c₁ r * u r) / (3 * (h : ℤ))
      let q₂ := (3 * ∑ r : Fin 3, c₂ r * u r) / (3 * (h : ℤ))
      have heq1 : 3 * ∑ r : Fin 3, c₁ r * u r = (h : ℤ) * (3 * q₁ + 2) := by
        have := Int.mul_ediv_add_emod (3 * ∑ r : Fin 3, c₁ r * u r) (3 * (h : ℤ))
        rw [h1] at this; dsimp [q₁]; linarith
      have heq2 : 3 * ∑ r : Fin 3, c₂ r * u r = (h : ℤ) * (3 * q₂ + 2) := by
        have := Int.mul_ediv_add_emod (3 * ∑ r : Fin 3, c₂ r * u r) (3 * (h : ℤ))
        rw [h2] at this; dsimp [q₂]; linarith
      refine hno.2 _ hv1R _ hv2R hip12 ⟨3 * q₁ + 2 + 3 * m₁, 3 * q₂ + 2 + 3 * m₂, ?_, ?_, Or.inr ⟨by omega, by omega⟩⟩
      · apply mul_left_cancel₀ hhR
        have h1R : 3 * ((∑ r : Fin 3, c₁ r * u r : ℤ) : ℝ) = (h : ℝ) * (3 * q₁ + 2 : ℝ) := by
          exact_mod_cast heq1
        push_cast; linarith
      · apply mul_left_cancel₀ hhR
        have h2R : 3 * ((∑ r : Fin 3, c₂ r * u r : ℤ) : ℝ) = (h : ℝ) * (3 * q₂ + 2 : ℝ) := by
          exact_mod_cast heq2
        push_cast; linarith

private def h4Int (z : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![(z 0 + z 1 + z 2 + z 3) / 2, (z 0 + z 1 - z 2 - z 3) / 2,
    (z 0 - z 1 + z 2 - z 3) / 2, (z 0 - z 1 - z 2 + z 3) / 2]

private lemma h4_has8_of_sq10_pos {b c d : ℤ} (h : b * b + c * c + d * d = 10) :
    |4 + b + c + d| = 8 ∨ |4 + b - c - d| = 8 ∨
    |4 - b + c - d| = 8 ∨ |4 - b - c + d| = 8 := by
  have hb : -3 ≤ b ∧ b ≤ 3 := by constructor <;> nlinarith
  have hc : -3 ≤ c ∧ c ≤ 3 := by constructor <;> nlinarith
  have hd : -3 ≤ d ∧ d ≤ 3 := by constructor <;> nlinarith
  have hmem : ∀ u : ℤ, -3 ≤ u → u ≤ 3 → u ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ) := by
    intro u h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hall : ([-3, -2, -1, 0, 1, 2, 3] : List ℤ).all (fun x =>
    ([-3, -2, -1, 0, 1, 2, 3] : List ℤ).all (fun y =>
      ([-3, -2, -1, 0, 1, 2, 3] : List ℤ).all (fun w =>
        !(decide (x * x + y * y + w * w = 10)) ||
          (decide (|4 + x + y + w| = 8) || decide (|4 + x - y - w| = 8) ||
           decide (|4 - x + y - w| = 8) || decide (|4 - x - y + w| = 8))))) = true := by
    decide
  have h1 := List.all_eq_true.mp hall b (hmem b hb.1 hb.2)
  have h2 := List.all_eq_true.mp h1 c (hmem c hc.1 hc.2)
  have h3 := List.all_eq_true.mp h2 d (hmem d hd.1 hd.2)
  simp only [h, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    decide_eq_true_eq] at h3
  rcases h3 with ((h3 | h3) | h3) | h3 <;> tauto

private lemma h4_has8_of_sq10 {a b c d : ℤ} (ha : a = 4 ∨ a = -4)
    (h : b * b + c * c + d * d = 10) :
    |a + b + c + d| = 8 ∨ |a + b - c - d| = 8 ∨
    |a - b + c - d| = 8 ∨ |a - b - c + d| = 8 := by
  rcases ha with rfl | rfl
  · exact h4_has8_of_sq10_pos h
  · have h' : (-b) * (-b) + (-c) * (-c) + (-d) * (-d) = 10 := by linarith
    rcases h4_has8_of_sq10_pos h' with h1 | h1 | h1 | h1
    · left; rw [show -4 + b + c + d = -(4 + -b + -c + -d) by ring, abs_neg]; exact h1
    · right; left; rw [show -4 + b - c - d = -(4 + -b - -c - -d) by ring, abs_neg]; exact h1
    · right; right; left; rw [show -4 - b + c - d = -(4 - -b + -c - -d) by ring, abs_neg]; exact h1
    · right; right; right; rw [show -4 - b - c + d = -(4 - -b - -c + -d) by ring, abs_neg]; exact h1

private lemma h4Int_preserves_has4_mp {z : Fin 4 → ℤ}
    (_hpar : (∑ i : Fin 4, z i) % 2 = 0) (h26 : ∑ i : Fin 4, z i ^ 2 = 26)
    (h4 : ∃ i : Fin 4, |z i| = 4) : ∃ i : Fin 4, |h4Int z i| = 4 := by
  have h8 : |z 0 + z 1 + z 2 + z 3| = 8 ∨ |z 0 + z 1 - z 2 - z 3| = 8 ∨
      |z 0 - z 1 + z 2 - z 3| = 8 ∨ |z 0 - z 1 - z 2 + z 3| = 8 := by
    simp only [Fin.sum_univ_four, sq] at h26
    rcases h4 with ⟨i, hi⟩
    have ha : z i = 4 ∨ z i = -4 := abs_eq (by norm_num : (0 : ℤ) ≤ 4) |>.mp hi
    rcases (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) i with rfl | rfl | rfl | rfl
    · have h10 : z 1 * z 1 + z 2 * z 2 + z 3 * z 3 = 10 := by
        rcases ha with h | h <;> rw [h] at h26 <;> linarith
      exact h4_has8_of_sq10 ha h10
    · have h10 : z 0 * z 0 + z 2 * z 2 + z 3 * z 3 = 10 := by
        rcases ha with h | h <;> rw [h] at h26 <;> linarith
      rcases h4_has8_of_sq10 ha h10 with h | h | h | h
      · left; rwa [show z 0 + z 1 + z 2 + z 3 = z 1 + z 0 + z 2 + z 3 by ring]
      · right; left; rwa [show z 0 + z 1 - z 2 - z 3 = z 1 + z 0 - z 2 - z 3 by ring]
      · right; right; right; rw [show z 0 - z 1 - z 2 + z 3 = -(z 1 - z 0 + z 2 - z 3) by ring, abs_neg]; exact h
      · right; right; left; rw [show z 0 - z 1 + z 2 - z 3 = -(z 1 - z 0 - z 2 + z 3) by ring, abs_neg]; exact h
    · have h10 : z 0 * z 0 + z 1 * z 1 + z 3 * z 3 = 10 := by
        rcases ha with h | h <;> rw [h] at h26 <;> linarith
      rcases h4_has8_of_sq10 ha h10 with h | h | h | h
      · left; rwa [show z 0 + z 1 + z 2 + z 3 = z 2 + z 0 + z 1 + z 3 by ring]
      · right; right; left; rwa [show z 0 - z 1 + z 2 - z 3 = z 2 + z 0 - z 1 - z 3 by ring]
      · right; right; right; rw [show z 0 - z 1 - z 2 + z 3 = -(z 2 - z 0 + z 1 - z 3) by ring, abs_neg]; exact h
      · right; left; rw [show z 0 + z 1 - z 2 - z 3 = -(z 2 - z 0 - z 1 + z 3) by ring, abs_neg]; exact h
    · have h10 : z 0 * z 0 + z 1 * z 1 + z 2 * z 2 = 10 := by
        rcases ha with h | h <;> rw [h] at h26 <;> linarith
      rcases h4_has8_of_sq10 ha h10 with h | h | h | h
      · left; rwa [show z 0 + z 1 + z 2 + z 3 = z 3 + z 0 + z 1 + z 2 by ring]
      · right; right; right; rwa [show z 0 - z 1 - z 2 + z 3 = z 3 + z 0 - z 1 - z 2 by ring]
      · right; right; left; rw [show z 0 - z 1 + z 2 - z 3 = -(z 3 - z 0 + z 1 - z 2) by ring, abs_neg]; exact h
      · right; left; rw [show z 0 + z 1 - z 2 - z 3 = -(z 3 - z 0 - z 1 + z 2) by ring, abs_neg]; exact h
  have half_abs : ∀ a : ℤ, |a| = 8 → |a / 2| = 4 := by
    intro a ha
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 8)).mp ha with rfl | rfl <;> decide
  rcases h8 with h | h | h | h
  · exact ⟨0, half_abs _ h⟩
  · exact ⟨1, half_abs _ h⟩
  · exact ⟨2, half_abs _ h⟩
  · exact ⟨3, half_abs _ h⟩

private lemma h4Int_invol {z : Fin 4 → ℤ} (hpar : (∑ i : Fin 4, z i) % 2 = 0) :
    h4Int (h4Int z) = z := by
  simp only [Fin.sum_univ_four] at hpar
  ext i; fin_cases i <;> simp [h4Int] <;> omega

private lemma h4Int_par {z : Fin 4 → ℤ} (hpar : (∑ i : Fin 4, z i) % 2 = 0) :
    (∑ i : Fin 4, h4Int z i) % 2 = 0 := by
  simp only [Fin.sum_univ_four] at hpar ⊢
  simp [h4Int]; omega

private lemma h4Int_norm_sq {z : Fin 4 → ℤ} (hpar : (∑ i : Fin 4, z i) % 2 = 0) :
    ∑ i : Fin 4, (h4Int z i) ^ 2 = ∑ i : Fin 4, z i ^ 2 := by
  simp only [Fin.sum_univ_four] at hpar ⊢
  simp only [h4Int, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h0 : 2 * ((z 0 + z 1 + z 2 + z 3) / 2) = z 0 + z 1 + z 2 + z 3 := by omega
  have h1 : 2 * ((z 0 + z 1 - z 2 - z 3) / 2) = z 0 + z 1 - z 2 - z 3 := by omega
  have h2 : 2 * ((z 0 - z 1 + z 2 - z 3) / 2) = z 0 - z 1 + z 2 - z 3 := by omega
  have h3 : 2 * ((z 0 - z 1 - z 2 + z 3) / 2) = z 0 - z 1 - z 2 + z 3 := by omega
  linarith only [congrArg (fun t : ℤ => t ^ 2) h0, congrArg (fun t : ℤ => t ^ 2) h1,
    congrArg (fun t : ℤ => t ^ 2) h2, congrArg (fun t : ℤ => t ^ 2) h3]

private lemma H4Lin_intVec {z : Fin 4 → ℤ} (hpar : (∑ i : Fin 4, z i) % 2 = 0) :
    H4Lin (intVec z) = intVec (h4Int z) := by
  simp only [Fin.sum_univ_four] at hpar
  have h0 : 2 * ((z 0 + z 1 + z 2 + z 3) / 2) = z 0 + z 1 + z 2 + z 3 := by omega
  have h1 : 2 * ((z 0 + z 1 - z 2 - z 3) / 2) = z 0 + z 1 - z 2 - z 3 := by omega
  have h2 : 2 * ((z 0 - z 1 + z 2 - z 3) / 2) = z 0 - z 1 + z 2 - z 3 := by omega
  have h3 : 2 * ((z 0 - z 1 - z 2 + z 3) / 2) = z 0 - z 1 - z 2 + z 3 := by omega
  ext i
  rcases (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) i with rfl | rfl | rfl | rfl <;> simp only [H4Lin, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, intVec, h4Int,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · have : (2 : ℝ) * (((z 0 + z 1 + z 2 + z 3) / 2 : ℤ) : ℝ) = (z 0 : ℝ) + z 1 + z 2 + z 3 := by
      exact_mod_cast h0
    linarith
  · have : (2 : ℝ) * (((z 0 + z 1 - z 2 - z 3) / 2 : ℤ) : ℝ) = (z 0 : ℝ) + z 1 - z 2 - z 3 := by
      exact_mod_cast h1
    linarith
  · have : (2 : ℝ) * (((z 0 - z 1 + z 2 - z 3) / 2 : ℤ) : ℝ) = (z 0 : ℝ) - z 1 + z 2 - z 3 := by
      exact_mod_cast h2
    linarith
  · have : (2 : ℝ) * (((z 0 - z 1 - z 2 + z 3) / 2 : ℤ) : ℝ) = (z 0 : ℝ) - z 1 - z 2 + z 3 := by
      exact_mod_cast h3
    linarith

/-- `H4Lin` is a `D4`-symmetry (preserves `D4`, `P4`, and `FPoly`). -/
theorem H4Lin_isD4Sym : IsD4Sym H4Lin := by
  have hinvol : ∀ x : E4, H4Lin (H4Lin x) = x := fun x => by
    ext i; fin_cases i <;>
      simp [H4Lin] <;> ring
  have hD4_mp : ∀ v : E4, v ∈ D4 → H4Lin v ∈ D4 := by
    rintro v ⟨z, hz, hev⟩
    have hv : v = intVec z := by ext i; exact hz i
    have hpar : (∑ i : Fin 4, z i) % 2 = 0 := Int.even_iff.mp hev
    rw [hv, H4Lin_intVec hpar]
    exact ⟨h4Int z, fun _ => rfl, Int.even_iff.mpr (h4Int_par hpar)⟩
  have hP4_mp : ∀ w : E4, w ∈ P4 → H4Lin w ∈ P4 := by
    intro w hw
    have hcases : ∀ z : Fin 4 → ℤ, ∀ c : ℤ,
        (∀ i : Fin 4, w i = (z i : ℝ) + (c : ℝ) / 2) → H4Lin w ∈ P4 := by
      intro z c hwc
      by_cases hpar : (z 0 + z 1 + z 2 + z 3) % 2 = 0
      · left
        refine ⟨![(z 0 + z 1 + z 2 + z 3) / 2 + c, (z 0 + z 1 - z 2 - z 3) / 2,
                  (z 0 - z 1 + z 2 - z 3) / 2, (z 0 - z 1 - z 2 + z 3) / 2], fun i => ?_⟩
        have h0 : 2 * ((z 0 + z 1 + z 2 + z 3) / 2) = z 0 + z 1 + z 2 + z 3 := by omega
        have h1 : 2 * ((z 0 + z 1 - z 2 - z 3) / 2) = z 0 + z 1 - z 2 - z 3 := by omega
        have h2 : 2 * ((z 0 - z 1 + z 2 - z 3) / 2) = z 0 - z 1 + z 2 - z 3 := by omega
        have h3 : 2 * ((z 0 - z 1 - z 2 + z 3) / 2) = z 0 - z 1 - z 2 + z 3 := by omega
        rcases (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) i with rfl | rfl | rfl | rfl <;> simp only [H4Lin, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_add] <;>
          rw [hwc 0, hwc 1, hwc 2, hwc 3]
        · have : (2 : ℝ) * (((z 0 + z 1 + z 2 + z 3) / 2 : ℤ) : ℝ) = (z 0 : ℝ) + z 1 + z 2 + z 3 := by exact_mod_cast h0
          linarith
        · have : (2 : ℝ) * (((z 0 + z 1 - z 2 - z 3) / 2 : ℤ) : ℝ) = (z 0 : ℝ) + z 1 - z 2 - z 3 := by exact_mod_cast h1
          linarith
        · have : (2 : ℝ) * (((z 0 - z 1 + z 2 - z 3) / 2 : ℤ) : ℝ) = (z 0 : ℝ) - z 1 + z 2 - z 3 := by exact_mod_cast h2
          linarith
        · have : (2 : ℝ) * (((z 0 - z 1 - z 2 + z 3) / 2 : ℤ) : ℝ) = (z 0 : ℝ) - z 1 - z 2 + z 3 := by exact_mod_cast h3
          linarith
      · right
        refine ⟨![(z 0 + z 1 + z 2 + z 3 - 1) / 2 + c, (z 0 + z 1 - z 2 - z 3 - 1) / 2,
                  (z 0 - z 1 + z 2 - z 3 - 1) / 2, (z 0 - z 1 - z 2 + z 3 - 1) / 2], fun i => ?_⟩
        have h0 : 2 * ((z 0 + z 1 + z 2 + z 3 - 1) / 2) + 1 = z 0 + z 1 + z 2 + z 3 := by omega
        have h1 : 2 * ((z 0 + z 1 - z 2 - z 3 - 1) / 2) + 1 = z 0 + z 1 - z 2 - z 3 := by omega
        have h2 : 2 * ((z 0 - z 1 + z 2 - z 3 - 1) / 2) + 1 = z 0 - z 1 + z 2 - z 3 := by omega
        have h3 : 2 * ((z 0 - z 1 - z 2 + z 3 - 1) / 2) + 1 = z 0 - z 1 - z 2 + z 3 := by omega
        rcases (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) i with rfl | rfl | rfl | rfl <;> simp only [H4Lin, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_add] <;>
          rw [hwc 0, hwc 1, hwc 2, hwc 3]
        · have : (2 : ℝ) * (((z 0 + z 1 + z 2 + z 3 - 1) / 2 : ℤ) : ℝ) + 1 = (z 0 : ℝ) + z 1 + z 2 + z 3 := by exact_mod_cast h0
          linarith
        · have : (2 : ℝ) * (((z 0 + z 1 - z 2 - z 3 - 1) / 2 : ℤ) : ℝ) + 1 = (z 0 : ℝ) + z 1 - z 2 - z 3 := by exact_mod_cast h1
          linarith
        · have : (2 : ℝ) * (((z 0 - z 1 + z 2 - z 3 - 1) / 2 : ℤ) : ℝ) + 1 = (z 0 : ℝ) - z 1 + z 2 - z 3 := by exact_mod_cast h2
          linarith
        · have : (2 : ℝ) * (((z 0 - z 1 - z 2 + z 3 - 1) / 2 : ℤ) : ℝ) + 1 = (z 0 : ℝ) - z 1 - z 2 + z 3 := by exact_mod_cast h3
          linarith
    rcases hw with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact hcases z 0 (fun i => by simp [hz i])
    · exact hcases z 1 (fun i => by simp [hz i])
  refine ⟨fun v => ⟨fun h => by simpa [hinvol] using hD4_mp _ h, hD4_mp v⟩,
          fun w => ⟨fun h => by simpa [hinvol] using hP4_mp _ h, hP4_mp w⟩,
          fun x => ?_⟩
  unfold FPoly
  refine Finset.sum_bij (fun z _ => h4Int z) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [d4Box5, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hz ⊢
    rcases hz with ⟨_, hpar, h30⟩
    have hnorm := h4Int_norm_sq hpar
    refine ⟨fun i => ?_, h4Int_par hpar, by omega⟩
    have hle30 : (h4Int z i) ^ 2 ≤ 30 := by
      have hterm : (h4Int z i) ^ 2 ≤ ∑ j : Fin 4, (h4Int z j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (h4Int z j)) (Finset.mem_univ i)
      omega
    constructor <;> nlinarith
  · intro z₁ hz₁ z₂ hz₂ heq
    have hp1 := (Finset.mem_filter.mp hz₁).2.1
    have hp2 := (Finset.mem_filter.mp hz₂).2.1
    rw [← h4Int_invol hp1, ← h4Int_invol hp2, heq]
  · intro z hz
    have hpar := (Finset.mem_filter.mp hz).2.1
    have h30 := (Finset.mem_filter.mp hz).2.2
    refine ⟨h4Int z, ?_, h4Int_invol hpar⟩
    simp only [d4Box5, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    have hnorm := h4Int_norm_sq hpar
    refine ⟨fun i => ?_, h4Int_par hpar, by omega⟩
    have hle30 : (h4Int z i) ^ 2 ≤ 30 := by
      have hterm : (h4Int z i) ^ 2 ≤ ∑ j : Fin 4, (h4Int z j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (h4Int z j)) (Finset.mem_univ i)
      omega
    constructor <;> nlinarith
  · intro z hz
    have hpar := (Finset.mem_filter.mp hz).2.1
    have hnorm := h4Int_norm_sq hpar
    have hc : cTable (h4Int z) = cTable z := by
      unfold cTable
      simp only [hpar, h4Int_par hpar, ne_eq, not_true_eq_false, ↓reduceIte, hnorm]
      by_cases h26 : ∑ i : Fin 4, z i ^ 2 = 26
      · simp only [h26]
        have hiff : (∃ i : Fin 4, |h4Int z i| = 4) ↔ (∃ i : Fin 4, |z i| = 4) := by
          constructor
          · intro h
            have := h4Int_preserves_has4_mp (h4Int_par hpar) (by rw [hnorm, h26]) h
            rwa [h4Int_invol hpar] at this
          · exact h4Int_preserves_has4_mp hpar h26
        simp [hiff]
      · split <;> first | rfl | exact (h26 (by assumption)).elim
    have hip : ⟪intVec z, H4Lin x⟫_ℝ = ⟪intVec (h4Int z), x⟫_ℝ := by
      rw [← H4Lin.inner_map_map, hinvol, H4Lin_intVec hpar]
    rw [hc, hip]

/-- Every signed coordinate permutation is a `D4`-symmetry (preserves `D4`, `P4`, and `FPoly`). -/
theorem signedPermLin_isD4Sym (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) : IsD4Sym (signedPermLin σ s hs) := by
  let g := signedPermLin σ s hs
  let act (z : Fin 4 → ℤ) : Fin 4 → ℤ := fun i => s i * z (σ i)
  let actInv (z : Fin 4 → ℤ) : Fin 4 → ℤ := fun i => s (σ.symm i) * z (σ.symm i)
  have hact_inv : ∀ z, actInv (act z) = z := fun z => by
    ext i; simp only [act, actInv]
    rcases hs (σ.symm i) with h | h <;> simp [h]
  have hinv_act : ∀ z, act (actInv z) = z := fun z => by
    ext i; simp only [act, actInv]
    rcases hs i with h | h <;> simp [h]
  have hact_par : ∀ z, (∑ i : Fin 4, act z i) % 2 = (∑ i : Fin 4, z i) % 2 := fun z => by
    have h1 : (∑ i : Fin 4, act z i) - (∑ i : Fin 4, z (σ i)) =
        ∑ i : Fin 4, (s i - 1) * z (σ i) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by simp [act]; ring
    have hev : (∑ i : Fin 4, (s i - 1) * z (σ i)) % 2 = 0 := by
      have heach : ∀ i : Fin 4, ((s i - 1) * z (σ i)) % 2 = 0 := fun i => by
        rcases hs i with h | h <;> simp [h]
      simp only [Fin.sum_univ_four]
      have h0 := heach 0; have h1 := heach 1; have h2 := heach 2; have h3 := heach 3; omega
    have hperm : ∑ i : Fin 4, z (σ i) = ∑ i : Fin 4, z i := Equiv.sum_comp σ z
    omega
  have hact_sq : ∀ z, ∑ i : Fin 4, (act z i) ^ 2 = ∑ i : Fin 4, z i ^ 2 := fun z => by
    have hterm : ∀ i : Fin 4, (act z i) ^ 2 = z (σ i) ^ 2 := fun i => by
      simp only [act]; rcases hs i with h | h <;> simp [h]
    simp_rw [hterm]
    exact Equiv.sum_comp σ (fun i => z i ^ 2)
  have hact_abs : ∀ z i, |act z i| = |z (σ i)| := fun z i => by
    simp only [act]; rcases hs i with h | h <;> simp [h]
  have hg_intVec : ∀ z, g (intVec z) = intVec (act z) := fun z => by
    ext i; simp [g, signedPermLin, intVec, act]
  have hgs_intVec : ∀ z, g.symm (intVec z) = intVec (actInv z) := fun z => by
    apply g.injective; rw [LinearIsometryEquiv.apply_symm_apply, hg_intVec, hinv_act]
  have hD4_mp : ∀ v, v ∈ D4 → g v ∈ D4 := by
    rintro v ⟨z, hz, hev⟩
    have hv : v = intVec z := by ext i; exact hz i
    rw [hv, hg_intVec]
    exact ⟨act z, fun _ => rfl, Int.even_iff.mpr (by rw [hact_par, Int.even_iff.mp hev])⟩
  have hD4_mpr : ∀ v, g v ∈ D4 → v ∈ D4 := by
    rintro v ⟨z, hz, hev⟩
    have hgv : g v = intVec z := by ext i; exact hz i
    have hv : v = intVec (actInv z) := by
      have := congr_arg g.symm hgv
      simpa [hgs_intVec] using this
    rw [hv]
    refine ⟨actInv z, fun _ => rfl, Int.even_iff.mpr ?_⟩
    have := hact_par (actInv z)
    rw [hinv_act, Int.even_iff.mp hev] at this
    exact this.symm
  have hP4_one : ∀ (τ : Equiv.Perm (Fin 4)) (t : Fin 4 → ℤ) (ht : ∀ i, t i = 1 ∨ t i = -1),
      ∀ w ∈ P4, signedPermLin τ t ht w ∈ P4 := by
    intro τ t ht w hw
    rcases hw with ⟨z, hz⟩ | ⟨z, hz⟩
    · left
      refine ⟨fun i => t i * z (τ i), fun i => ?_⟩
      simp [signedPermLin, hz (τ i)]
    · right
      refine ⟨fun i => if t i = 1 then z (τ i) else -z (τ i) - 1, fun i => ?_⟩
      simp only [signedPermLin, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, hz (τ i)]
      rcases ht i with h | h <;> simp [h]; ring
  have hgs_eq : g.symm = signedPermLin σ.symm (fun i => s (σ.symm i)) (fun i => hs (σ.symm i)) := by
    apply LinearIsometryEquiv.ext; intro x; apply g.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext i
    simp only [g, signedPermLin, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
    rcases hs i with h | h <;> simp [h]
  refine ⟨fun v => ⟨hD4_mpr v, hD4_mp v⟩,
          fun w => ⟨fun h => by
            have := hP4_one σ.symm (fun i => s (σ.symm i)) (fun i => hs (σ.symm i)) (g w) h
            rw [← hgs_eq, LinearIsometryEquiv.symm_apply_apply] at this; exact this,
            hP4_one σ s hs w⟩,
          fun x => ?_⟩
  unfold FPoly
  refine Finset.sum_bij (fun z _ => actInv z) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [d4Box5, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hz ⊢
    rcases hz with ⟨hbox, hpar, h30⟩
    refine ⟨fun i => ?_, ?_, ?_⟩
    · have h1 := hbox (σ.symm i)
      simp only [actInv]; rcases hs (σ.symm i) with h | h <;> simp [h] <;> omega
    · have := hact_par (actInv z); rw [hinv_act, hpar] at this; exact this.symm
    · have := hact_sq (actInv z); rw [hinv_act] at this; omega
  · intro z₁ _ z₂ _ heq
    have := congr_arg act heq; rwa [hinv_act, hinv_act] at this
  · intro z hz
    refine ⟨act z, ?_, hact_inv z⟩
    simp only [d4Box5, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hz ⊢
    rcases hz with ⟨hbox, hpar, h30⟩
    refine ⟨fun i => ?_, by rw [hact_par, hpar], by rw [hact_sq]; exact h30⟩
    have h1 := hbox (σ i)
    simp only [act]; rcases hs i with h | h <;> simp [h] <;> omega
  · intro z _
    have hc : cTable (actInv z) = cTable z := by
      have hp : (∑ i : Fin 4, actInv z i) % 2 = (∑ i : Fin 4, z i) % 2 := by
        have := hact_par (actInv z); rw [hinv_act] at this; exact this.symm
      have hsq : ∑ i : Fin 4, (actInv z i) ^ 2 = ∑ i : Fin 4, z i ^ 2 := by
        have := hact_sq (actInv z); rw [hinv_act] at this; exact this.symm
      have h4 : (∃ i : Fin 4, |actInv z i| = 4) ↔ (∃ i : Fin 4, |z i| = 4) := by
        constructor
        · rintro ⟨i, hi⟩
          refine ⟨σ.symm i, ?_⟩
          have := hact_abs (actInv z) (σ.symm i)
          rw [hinv_act] at this
          simp only [actInv] at hi
          rcases hs (σ.symm i) with h | h <;> simp [h] at hi ⊢ <;> exact hi
        · rintro ⟨i, hi⟩
          refine ⟨σ i, ?_⟩
          simp only [actInv, Equiv.symm_apply_apply]
          rcases hs i with h | h <;> simp [h] <;> exact hi
      unfold cTable
      simp only [hp, hsq, h4]
    have hip : ⟪intVec z, g x⟫_ℝ = ⟪intVec (actInv z), x⟫_ℝ := by
      rw [← g.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply, hgs_intVec]
    rw [hc, hip]

/-- Helper: every `v ∈ P4` can be written as `(1/2) • intVec W` with all `W i` of equal parity. -/
private lemma mem_P4_half_intVec {v : E4} (hv : v ∈ P4) :
    ∃ W : Fin 4 → ℤ, v = (1 / 2 : ℝ) • intVec W ∧ ∀ i : Fin 4, W i % 2 = W 0 % 2 := by
  rcases hv with ⟨z, hz⟩ | ⟨z, hz⟩
  · refine ⟨fun i => 2 * z i, ?_, fun i => by dsimp; omega⟩
    ext i; simp [intVec, hz i]
  · refine ⟨fun i => 2 * z i + 1, ?_, fun i => by dsimp; omega⟩
    ext i; simp only [PiLp.smul_apply, intVec, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, Int.cast_one, hz i]; ring

/-- Helper: integer vector `W` with equal coordinate parities satisfies `(1/2) • intVec W ∈ P4`. -/
private lemma half_intVec_mem_P4 {W : Fin 4 → ℤ} (hpar : ∀ i : Fin 4, W i % 2 = W 0 % 2) :
    (1 / 2 : ℝ) • intVec W ∈ P4 := by
  by_cases hev : W 0 % 2 = 0
  · left
    refine ⟨fun i => W i / 2, fun i => ?_⟩
    have hi : 2 * (W i / 2) = W i := by have := hpar i; omega
    have hiR : (2 : ℝ) * ((W i / 2 : ℤ) : ℝ) = (W i : ℝ) := by exact_mod_cast hi
    simp only [PiLp.smul_apply, intVec, smul_eq_mul]; linarith
  · right
    refine ⟨fun i => (W i - 1) / 2, fun i => ?_⟩
    have hi : 2 * ((W i - 1) / 2) + 1 = W i := by have := hpar i; omega
    have hiR : (2 : ℝ) * (((W i - 1) / 2 : ℤ) : ℝ) + 1 = (W i : ℝ) := by exact_mod_cast hi
    simp only [PiLp.smul_apply, intVec, smul_eq_mul]; linarith

/-- **Canonical direction reduction (`AV` §8 / §§2, 4):**
Every primitive `w ∈ P4` with `‖w‖² = k` is mapped by some `D4`-symmetry `g`
to `(1/2) • intVec W` with `CanonicalDirW W (4 * k)`. -/
theorem exists_canonical_dir_sym {w : E4} (hw : PrimitiveInP w) {k : ℕ} (hk : ‖w‖ ^ 2 = (k : ℝ)) :
    ∃ (g : E4 ≃ₗᵢ[ℝ] E4) (W : Fin 4 → ℤ), IsD4Sym g ∧
      g w = (1 / 2 : ℝ) • intVec W ∧ CanonicalDirW W (4 * k) := by
  have hnorm_W : ∀ (g : E4 ≃ₗᵢ[ℝ] E4) (W : Fin 4 → ℤ), g w = (1 / 2 : ℝ) • intVec W →
      dot4 W W = 4 * (k : ℤ) := by
    intro g W hgw
    have h1 : ‖g w‖ ^ 2 = (k : ℝ) := by rw [g.norm_map, hk]
    rw [hgw, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
    have h2 : ‖intVec W‖ ^ 2 = (dot4 W W : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [intVec, dot4, Real.norm_eq_abs, sq_abs]
      push_cast; refine Finset.sum_congr rfl fun i _ => by ring
    have h3 : (dot4 W W : ℝ) = 4 * (k : ℝ) := by linarith
    exact_mod_cast h3
  -- Define finite set of achievable first coordinates W 0 in [-4k-1, 4k+1]
  let P_coord (m : ℤ) : Prop :=
    ∃ (g : E4 ≃ₗᵢ[ℝ] E4) (W : Fin 4 → ℤ), IsD4Sym g ∧ g w = (1 / 2 : ℝ) • intVec W ∧ W 0 = m
  let S : Finset ℤ := (Finset.Icc (-(4 * (k : ℤ) + 1)) (4 * (k : ℤ) + 1)).filter P_coord
  have hW0_in_S : ∀ (g : E4 ≃ₗᵢ[ℝ] E4) (W : Fin 4 → ℤ), IsD4Sym g →
      g w = (1 / 2 : ℝ) • intVec W → W 0 ∈ S := by
    intro g W hg hgw
    have hdot := hnorm_W g W hgw
    have hsq : W 0 ^ 2 ≤ 4 * (k : ℤ) := by
      have hterm : W 0 ^ 2 ≤ dot4 W W := by
        simp only [dot4, Fin.sum_univ_four, sq]; nlinarith
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩, g, W, hg, hgw, rfl⟩
  have hSne : S.Nonempty := by
    obtain ⟨W0, hW0, _⟩ := mem_P4_half_intVec hw.1
    exact ⟨W0 0, hW0_in_S (LinearIsometryEquiv.refl ℝ E4) W0 IsD4Sym.refl (by simpa using hW0)⟩
  let M : ℤ := S.max' hSne
  have hM_max : ∀ (g : E4 ≃ₗᵢ[ℝ] E4) (W : Fin 4 → ℤ), IsD4Sym g →
      g w = (1 / 2 : ℝ) • intVec W → W 0 ≤ M := fun g W hg hgw =>
    Finset.le_max' S (W 0) (hW0_in_S g W hg hgw)
  obtain ⟨g₀, W₀, hg₀, hgw₀, hW₀0⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  -- Step 1: make W 1, W 2, W 3 ≥ 0 preserving W 0 = M
  let s1 : Fin 4 → ℤ := ![1, if 0 ≤ W₀ 1 then 1 else -1, if 0 ≤ W₀ 2 then 1 else -1, if 0 ≤ W₀ 3 then 1 else -1]
  have hs1 : ∀ i, s1 i = 1 ∨ s1 i = -1 := fun i => by fin_cases i <;> simp [s1] <;> omega
  let g₁ := g₀.trans (signedPermLin (Equiv.refl _) s1 hs1)
  have hg₁ : IsD4Sym g₁ := hg₀.trans (signedPermLin_isD4Sym _ s1 hs1)
  let W₁ : Fin 4 → ℤ := fun i => s1 i * W₀ i
  have hgw₁ : g₁ w = (1 / 2 : ℝ) • intVec W₁ := by
    ext i
    simp only [g₁, LinearIsometryEquiv.trans_apply, hgw₀, signedPermLin,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Equiv.refl_apply, PiLp.smul_apply, intVec, smul_eq_mul, W₁, Int.cast_mul]
    ring
  have hW₁_nn : 0 ≤ W₁ 1 ∧ 0 ≤ W₁ 2 ∧ 0 ≤ W₁ 3 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [W₁, s1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      split_ifs <;> omega
  have hW₁0 : W₁ 0 = M := by simp [W₁, s1, hW₀0, M]
  -- Step 2: sort W₁ 1, W₁ 2, W₁ 3 into descending order via a permutation fixing 0
  have hex_perm : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧
      W₁ (σ 3) ≤ W₁ (σ 2) ∧ W₁ (σ 2) ≤ W₁ (σ 1) ∧ 0 ≤ W₁ (σ 3) := by
    have hstep1 : ∃ τ : Equiv.Perm (Fin 4), τ 0 = 0 ∧
        W₁ (τ 3) ≤ W₁ (τ 1) ∧ W₁ (τ 3) ≤ W₁ (τ 2) ∧ 0 ≤ W₁ (τ 1) ∧ 0 ≤ W₁ (τ 2) ∧ 0 ≤ W₁ (τ 3) := by
      rcases le_total (W₁ 1) (W₁ 2) with h12 | h21
      · rcases le_total (W₁ 1) (W₁ 3) with h13 | h31
        · exact ⟨Equiv.swap 1 3, rfl, h13, h12, hW₁_nn.2.2, hW₁_nn.2.1, hW₁_nn.1⟩
        · exact ⟨1, rfl, h31, h31.trans h12, hW₁_nn⟩
      · rcases le_total (W₁ 2) (W₁ 3) with h23 | h32
        · exact ⟨Equiv.swap 2 3, rfl, h21, h23, hW₁_nn.1, hW₁_nn.2.2, hW₁_nn.2.1⟩
        · exact ⟨1, rfl, h32.trans h21, h32, hW₁_nn⟩
    obtain ⟨τ, hτ0, h31, h32, hp1, hp2, hp3⟩ := hstep1
    rcases le_total (W₁ (τ 2)) (W₁ (τ 1)) with h21 | h12
    · exact ⟨τ, hτ0, h32, h21, hp3⟩
    · refine ⟨(Equiv.swap (1 : Fin 4) 2).trans τ, ?_, ?_, ?_, ?_⟩
      · exact hτ0
      · exact h31
      · exact h12
      · exact hp3
  obtain ⟨σ, hσ0, h32, h21, h3nn⟩ := hex_perm
  let g := g₁.trans (signedPermLin σ (fun _ => 1) (fun _ => Or.inl rfl))
  have hg : IsD4Sym g := hg₁.trans (signedPermLin_isD4Sym σ _ _)
  let W : Fin 4 → ℤ := fun i => W₁ (σ i)
  have hgw : g w = (1 / 2 : ℝ) • intVec W := by
    ext i
    simp only [g, LinearIsometryEquiv.trans_apply, hgw₁, signedPermLin,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.smul_apply, intVec, smul_eq_mul, W, Int.cast_one, one_mul]
  have hW0 : W 0 = M := by simp [W, hσ0, hW₁0]
  -- Check W 1 ≤ W 0 by maximality of M (swap 0 and 1)
  have h10 : W 1 ≤ W 0 := by
    let g_sw := g.trans (signedPermLin (Equiv.swap (0 : Fin 4) 1) (fun _ => 1) (fun _ => Or.inl rfl))
    have hg_sw : IsD4Sym g_sw := hg.trans (signedPermLin_isD4Sym _ _ _)
    let W_sw : Fin 4 → ℤ := fun i => W (Equiv.swap (0 : Fin 4) 1 i)
    have hgw_sw : g_sw w = (1 / 2 : ℝ) • intVec W_sw := by
      ext i
      simp only [g_sw, LinearIsometryEquiv.trans_apply, hgw, signedPermLin,
        LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        PiLp.smul_apply, intVec, smul_eq_mul, W_sw, Int.cast_one, one_mul]
    have hle := hM_max g_sw W_sw hg_sw hgw_sw
    simp only [W_sw, Equiv.swap_apply_left] at hle
    omega
  -- Check parity of W from g w ∈ P4
  have hpar : ∀ i : Fin 4, W i % 2 = W 0 % 2 := by
    have hgwP : g w ∈ P4 := (hg.maps_P4 w).mpr hw.1
    obtain ⟨W', hW', hpar'⟩ := mem_P4_half_intVec hgwP
    have hWeq : W = W' := by
      ext i
      have hi := congr_fun (congr_arg WithLp.ofLp (hgw.symm.trans hW')) i
      simp only [PiLp.smul_apply, intVec, smul_eq_mul] at hi
      have : (W i : ℝ) = (W' i : ℝ) := by linarith
      exact_mod_cast this
    rw [hWeq]; exact hpar'
  -- Check W 1 + W 2 + W 3 ≤ W 0 by maximality of M under H4Lin
  have hH4_ineq : W 1 + W 2 + W 3 ≤ W 0 := by
    let g_h := g.trans H4Lin
    have hg_h : IsD4Sym g_h := hg.trans H4Lin_isD4Sym
    have hsum_ev : (W 0 + W 1 + W 2 + W 3) % 2 = 0 := by
      have h1 := hpar 1; have h2 := hpar 2; have h3 := hpar 3; omega
    let W_h : Fin 4 → ℤ := h4Int W
    have hgw_h : g_h w = (1 / 2 : ℝ) • intVec W_h := by
      have hsum_ev' : (∑ i : Fin 4, W i) % 2 = 0 := by simpa [Fin.sum_univ_four] using hsum_ev
      simp only [g_h, LinearIsometryEquiv.trans_apply, hgw, map_smul, H4Lin_intVec hsum_ev', W_h]
    have hle := hM_max g_h W_h hg_h hgw_h
    simp only [W_h, h4Int, Matrix.cons_val_zero] at hle
    omega
  -- Check 0 < dot4 W W ≤ 4k
  have hdot_eq : dot4 W W = 4 * (k : ℤ) := hnorm_W g W hgw
  have hdot_pos : 0 < dot4 W W := by
    have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw.2.1
    have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_ne_zero hw_ne
    rw [hk] at hpos
    have hk_pos : 0 < k := by exact_mod_cast hpos
    omega
  -- Check primitivity gcd = 1 from PrimitiveInP (g w)
  have hgcd1 : Nat.gcd (Nat.gcd ((W 0 - W 3) / 2).natAbs ((W 1 - W 3) / 2).natAbs)
      (Nat.gcd ((W 2 - W 3) / 2).natAbs (W 3).natAbs) = 1 := by
    set d := Nat.gcd (Nat.gcd ((W 0 - W 3) / 2).natAbs ((W 1 - W 3) / 2).natAbs)
      (Nat.gcd ((W 2 - W 3) / 2).natAbs (W 3).natAbs)
    have hd_dvd_3 : (d : ℤ) ∣ W 3 :=
      Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
    have hd_dvd_0 : (d : ℤ) ∣ (W 0 - W 3) / 2 :=
      Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
    have hd_dvd_1 : (d : ℤ) ∣ (W 1 - W 3) / 2 :=
      Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    have hd_dvd_2 : (d : ℤ) ∣ (W 2 - W 3) / 2 :=
      Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
    obtain ⟨q3, hq3⟩ := hd_dvd_3
    obtain ⟨r0, hr0⟩ := hd_dvd_0
    obtain ⟨r1, hr1⟩ := hd_dvd_1
    obtain ⟨r2, hr2⟩ := hd_dvd_2
    have hW_div : ∀ i : Fin 4, ∃ q : ℤ, W i = (d : ℤ) * q ∧ q % 2 = q3 % 2 := by
      intro i
      rcases (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) i with rfl | rfl | rfl | rfl
      · refine ⟨2 * r0 + q3, ?_, by omega⟩
        have h0 : 2 * ((W 0 - W 3) / 2) = W 0 - W 3 := by have := hpar 3; omega
        linear_combination -h0 + 2 * hr0 + hq3
      · refine ⟨2 * r1 + q3, ?_, by omega⟩
        have h1 : 2 * ((W 1 - W 3) / 2) = W 1 - W 3 := by have := hpar 1; have := hpar 3; omega
        linear_combination -h1 + 2 * hr1 + hq3
      · refine ⟨2 * r2 + q3, ?_, by omega⟩
        have h2 : 2 * ((W 2 - W 3) / 2) = W 2 - W 3 := by have := hpar 2; have := hpar 3; omega
        linear_combination -h2 + 2 * hr2 + hq3
      · exact ⟨q3, hq3, rfl⟩
    choose q hq_eq hq_par using hW_div
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hW0_all : ∀ i : Fin 4, W i = 0 := fun i => by rw [hq_eq i, hd0]; simp
      have : dot4 W W = 0 := by simp [dot4, hW0_all]
      omega
    have hq_mem : (1 / 2 : ℝ) • intVec q ∈ P4 :=
      half_intVec_mem_P4 fun i => by rw [hq_par i, hq_par 0]
    have hscaled : ((d : ℝ)⁻¹) • (g w) = (1 / 2 : ℝ) • intVec q := by
      rw [hgw, smul_smul]
      ext i
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hqi : (W i : ℝ) = (d : ℝ) * (q i : ℝ) := by exact_mod_cast hq_eq i
      simp only [PiLp.smul_apply, intVec, smul_eq_mul, hqi]
      field_simp
    have hprim_g : PrimitiveInP (g w) := (hg.preserves_PrimitiveInP w).mpr hw
    have hdiv_mem : ((d : ℝ)⁻¹) • (g w) ∈ P4 := hscaled ▸ hq_mem
    by_contra hd
    exact hprim_g.2.2 d (by omega) hdiv_mem
  exact ⟨g, W, hg, hgw, ⟨h3nn, h32, h21, h10, hH4_ineq, hdot_pos, hdot_eq.le, hpar, hgcd1⟩⟩

end AllOrdersGap.Symmetry
