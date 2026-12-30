-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Statements
public import AllOrdersGap.SectionUnits
public import AllOrdersGap.Sec5RootGcd
public import AllOrdersGap.LatticeBasic
public import AllOrdersGap.Symmetry

/-!
# Section 5b: Canonical Tuple Reduction, Ramanujan Numerator Identity, and `Theorem 1`

Proves:
1. For `n ≥ 2`, `x = M₀ a / (2n)` and `FPoly(kx)` periodic in `k` modulo `n`,
   `(1024000000 : ℝ) * (Nat.totient (2 * n) : ℝ) * PrimAvg x n = (sec5Numerator n a : ℝ)`.
2. **`exists_canonical_sec5_tuple`:** An obstruction of qualifying order that
   avoids both root patterns reduces by symmetries and a unit to a tuple
   `(b, a)` satisfying `Sec5DivisorBound n b` and `Sec5SurvivingTuple n b a` with
   `x' = M₀ a / (2n)`.
3. **`theorem1` (`Theorem1Stmt`):** Combines `OrderLemmaStmt`, `AV_RootPhaseExclusions`, `exists_canonical_sec5_tuple`,
   `sec5_numerator_eq_primAvg`, `Section5FinalCheck`, `AR_ObstructionOfNonCheckerboard`,
   and `LatticeBasic.rigid_of_isFourPScaledTranslate`.
-/

@[expose] public section
noncomputable section

namespace AllOrdersGap.Sec5Theorem1

open Real AllOrdersGap.Sec5RootGcd AllOrdersGap.LatticeBasic AllOrdersGap.Symmetry
open AllOrdersGap.SectionUnits
open scoped InnerProductSpace BigOperators

/-- For `n ≥ 2`, `x = M₀ a / (2n)` and `FPoly(kx)` periodic in `k` modulo `n`,
`(1024000000 : ℝ) * (Nat.totient (2 * n) : ℝ) * PrimAvg x n = (sec5Numerator n a : ℝ)`. -/
theorem sec5_numerator_eq_primAvg {n : ℕ} (hn : 1 < n) (a : Fin 4 → ℤ)
    {x : E4} (hx : x = (1 / (2 * (n : ℝ))) • M0Real (intVec a))
    (hperiodic : ∀ k₁ k₂ : ℕ, k₁ % n = k₂ % n → FPoly ((k₁ : ℝ) • x) = FPoly ((k₂ : ℝ) • x)) :
    (1024000000 : ℝ) * (Nat.totient (2 * n) : ℝ) * PrimAvg x n = (sec5Numerator n a : ℝ) := by
  have h2n_pos : 0 < 2 * n := by omega
  have hn_pos : 0 < n := by omega
  -- Step 1: units mod 2n reduce uniformly onto units mod n
  have huniform : (Nat.totient (2 * n) : ℝ) * PrimAvg x n =
      ∑ l ∈ (Finset.Icc 1 (2 * n)).filter (fun l => Nat.Coprime l (2 * n)),
        FPoly ((l : ℝ) • x) := by
    unfold PrimAvg
    set S1 := (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n)
    set S2 := (Finset.Icc 1 (2 * n)).filter (fun l => Nat.Coprime l (2 * n))
    have hphi_pos : (Nat.totient n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hn_pos).ne'
    by_cases heven : 2 ∣ n
    · -- Even n: φ(2n) = 2 φ(n), and S2 splits into S1 ∪ (S1 + n)
      have htot2 : Nat.totient (2 * n) = 2 * Nat.totient n := by
        exact Nat.totient_mul_of_dvd heven
      have hcop_iff : ∀ l : ℕ, Nat.Coprime l (2 * n) ↔ Nat.Coprime l n := fun l => by
        constructor
        · intro h; exact h.coprime_dvd_right (dvd_mul_left n 2)
        · intro h
          have h2 : Nat.Coprime l 2 := h.coprime_dvd_right heven
          exact h2.mul_right h
      have hS2_split : S2 = S1 ∪ S1.image (· + n) := by
        ext l
        simp only [S2, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨h1, h2⟩, hcop⟩
          rw [hcop_iff] at hcop
          by_cases hle : l ≤ n
          · left; exact ⟨⟨h1, hle⟩, hcop⟩
          · right
            refine ⟨l - n, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
            have heq : l = (l - n) + n := by omega
            rw [heq] at hcop
            rwa [Nat.coprime_add_self_left] at hcop
        · rintro (⟨⟨h1, h2⟩, hcop⟩ | ⟨k, ⟨⟨h1, h2⟩, hcop⟩, rfl⟩)
          · exact ⟨⟨h1, by omega⟩, (hcop_iff l).mpr hcop⟩
          · refine ⟨⟨by omega, by omega⟩, (hcop_iff _).mpr ?_⟩
            rwa [Nat.coprime_add_self_left]
      have hdisj : Disjoint S1 (S1.image (· + n)) := by
        rw [Finset.disjoint_left]
        intro l hl1 hl2
        simp only [S1, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hl1 hl2
        rcases hl2 with ⟨k, ⟨⟨hk1, _⟩, _⟩, rfl⟩
        omega
      rw [hS2_split, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => by omega)]
      have hshift : ∑ k ∈ S1, FPoly (((k + n : ℕ) : ℝ) • x) = ∑ k ∈ S1, FPoly ((k : ℝ) • x) :=
        Finset.sum_congr rfl fun k _ => hperiodic (k + n) k (by simp)
      rw [hshift, htot2]
      push_cast; field_simp; ring
    · -- Odd n: φ(2n) = φ(n), and k ↦ (if k % 2 = 1 then k else k + n) is a bijection S1 → S2
      have hcop2n : Nat.Coprime 2 n := (Nat.prime_two.coprime_iff_not_dvd).mpr heven
      have htot2 : Nat.totient (2 * n) = Nat.totient n := by
        rw [Nat.totient_mul hcop2n, Nat.totient_two, one_mul]
      rw [htot2, ← mul_assoc, mul_inv_cancel₀ hphi_pos, one_mul]
      refine Finset.sum_bij (fun k _ => if k % 2 = 1 then k else k + n) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [S1, S2, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        rcases hk with ⟨⟨hk1, hkn⟩, hcop⟩
        have hn_odd : n % 2 = 1 := by omega
        by_cases hkodd : k % 2 = 1
        · simp only [hkodd, ↓reduceIte]
          refine ⟨⟨hk1, by omega⟩, ?_⟩
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ k)).symm.mul_right hcop
        · simp only [hkodd, ↓reduceIte]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have hodd : (k + n) % 2 = 1 := by omega
          have hcop2 : Nat.Coprime (k + n) 2 :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
          have hcopn : Nat.Coprime (k + n) n := by rwa [Nat.coprime_add_self_left]
          exact hcop2.mul_right hcopn
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [S1, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
        split_ifs at heq with h1 h2 <;> omega
      · intro l hl
        simp only [S2, S1, Finset.mem_filter, Finset.mem_Icc] at hl ⊢
        rcases hl with ⟨⟨hl1, hl2n⟩, hcop⟩
        have hl_odd : l % 2 = 1 := by
          have h2 : Nat.Coprime l 2 := hcop.coprime_dvd_right (dvd_mul_right 2 n)
          have hnd : ¬ 2 ∣ l := fun hd => by
            have := Nat.dvd_gcd hd dvd_rfl; rw [h2.gcd_eq_one] at this; omega
          omega
        have hcopn : Nat.Coprime l n := hcop.coprime_dvd_right (dvd_mul_left n 2)
        have hn_odd : n % 2 = 1 := by omega
        by_cases hle : l ≤ n
        · exact ⟨l, ⟨⟨hl1, hle⟩, hcopn⟩, by simp [hl_odd]⟩
        · refine ⟨l - n, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
          · have heq : l = (l - n) + n := by omega
            rw [heq] at hcopn
            rwa [Nat.coprime_add_self_left] at hcopn
          · have hpar : (l - n) % 2 = 0 := by omega
            simp [hpar]; omega
      · intro k _
        split_ifs with h1
        · rfl
        · exact (hperiodic (k + n) k (by simp)).symm
  rw [mul_assoc, huniform]
  unfold FPoly sec5Numerator
  rw [Finset.sum_comm, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun v _ => ?_
  have hinner : ∀ l : ℕ,
      2 * Real.pi * ⟪intVec v, (l : ℝ) • x⟫_ℝ =
      2 * Real.pi * ((l : ℤ) * dot4 (M0Int v) a : ℝ) / ((2 * n : ℕ) : ℝ) := by
    intro l
    rw [inner_smul_right, hx, inner_smul_right, ← M0Real_inner]
    have hM0 : M0Real (intVec v) = intVec (M0Int v) := by
      ext i; fin_cases i <;> simp [M0Real, M0Int, intVec]
    rw [hM0]
    have hdot : ⟪intVec (M0Int v), intVec a⟫_ℝ = (dot4 (M0Int v) a : ℝ) := by
      simp only [dot4, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, intVec]
      push_cast; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hdot]; push_cast; ring
  have hfactor :
      1024000000 * ∑ l ∈ (Finset.Icc 1 (2 * n)).filter (fun l => Nat.Coprime l (2 * n)),
        ((cTable v : ℝ) / 1024000000) * Real.cos (2 * Real.pi * ⟪intVec v, (l : ℝ) • x⟫_ℝ) =
      (cTable v : ℝ) * ∑ l ∈ (Finset.Icc 1 (2 * n)).filter (fun l => Nat.Coprime l (2 * n)),
        Real.cos (2 * Real.pi * ((l : ℤ) * dot4 (M0Int v) a : ℝ) / ((2 * n : ℕ) : ℝ)) := by
    rw [← Finset.mul_sum, Finset.mul_sum]
    have hpull : (1024000000 : ℝ) * ((cTable v : ℝ) / 1024000000) = (cTable v : ℝ) := by ring
    rw [← Finset.mul_sum, ← mul_assoc, hpull]
    congr 1
    refine Finset.sum_congr rfl fun l _ => by rw [hinner l]
  rw [hfactor, sum_cos_coprime_eq_ramanujanSum (2 * n) h2n_pos (dot4 (M0Int v) a)]

/-! ## Elementary `D4`-Symmetries Acting as Signed Permutations in `M0Real` Coordinates -/

private lemma P4_add {u v : E4} (hu : u ∈ P4) (hv : v ∈ P4) : u + v ∈ P4 := by
  rcases hu with ⟨zu, hzu⟩ | ⟨zu, hzu⟩ <;> rcases hv with ⟨zv, hzv⟩ | ⟨zv, hzv⟩
  · left; exact ⟨fun i => zu i + zv i, fun i => by simp [hzu i, hzv i]⟩
  · right; exact ⟨fun i => zu i + zv i, fun i => by simp [hzu i, hzv i]; ring⟩
  · right; exact ⟨fun i => zu i + zv i, fun i => by simp [hzu i, hzv i]; ring⟩
  · left; exact ⟨fun i => zu i + zv i + 1, fun i => by simp [hzu i, hzv i]; ring⟩

private lemma P4_neg {u : E4} (hu : u ∈ P4) : -u ∈ P4 := by
  rcases hu with ⟨zu, hzu⟩ | ⟨zu, hzu⟩
  · left; exact ⟨fun i => -zu i, fun i => by simp [hzu i]⟩
  · right; exact ⟨fun i => -zu i - 1, fun i => by simp [hzu i]; ring⟩

private lemma P4_sub {u v : E4} (hu : u ∈ P4) (hv : v ∈ P4) : u - v ∈ P4 := by
  rw [sub_eq_add_neg]; exact P4_add hu (P4_neg hv)

private lemma P4_nsmul (m : ℕ) {u : E4} (hu : u ∈ P4) : (m : ℝ) • u ∈ P4 := by
  induction m with
  | zero => left; exact ⟨0, fun i => by simp⟩
  | succ k ih =>
    rw [Nat.cast_succ, add_smul, one_smul]; exact P4_add ih hu


private lemma dot4_M0Int_eq_two_n_inner {n : ℕ} (hn : 0 < n) (a : Fin 4 → ℤ) {x : E4}
    (hx : x = (1 / (2 * (n : ℝ))) • M0Real (intVec a)) (v : Fin 4 → ℤ) :
    (dot4 (M0Int v) a : ℝ) = 2 * (n : ℝ) * ⟪intVec v, x⟫_ℝ := by
  rw [hx, inner_smul_right, ← M0Real_inner]
  have hM : M0Real (intVec v) = intVec (M0Int v) := by
    ext i; fin_cases i <;> simp [M0Real, M0Int, intVec]
  rw [hM]
  have hdot : ⟪intVec (M0Int v), intVec a⟫_ℝ = (dot4 (M0Int v) a : ℝ) := by
    simp only [dot4, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, intVec]
    push_cast; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hdot]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

/-- Elementary `D4`-symmetries acting on `y = M0Real x`:
flip `y_1`, flip `y_2`, flip `y_3`, swap `y_1 ↔ y_2`, swap `y_2 ↔ y_3`. -/
private def yFlip1 : E4 ≃ₗᵢ[ℝ] E4 := signedPermLin (Equiv.swap 0 1) ![1, 1, 1, 1] (by intro i; fin_cases i <;> left <;> rfl)
private def yFlip2 : E4 ≃ₗᵢ[ℝ] E4 := signedPermLin (Equiv.swap 2 3) ![1, 1, -1, -1] (by intro i; fin_cases i <;> simp)
private def yFlip3 : E4 ≃ₗᵢ[ℝ] E4 := signedPermLin (Equiv.swap 2 3) ![1, 1, 1, 1] (by intro i; fin_cases i <;> left <;> rfl)
private def ySwap12 : E4 ≃ₗᵢ[ℝ] E4 := H4Lin
private def ySwap23 : E4 ≃ₗᵢ[ℝ] E4 := signedPermLin 1 ![1, 1, 1, -1] (by intro i; fin_cases i <;> simp)

private lemma yFlip1_sym : IsD4Sym yFlip1 := signedPermLin_isD4Sym _ _ _
private lemma yFlip2_sym : IsD4Sym yFlip2 := signedPermLin_isD4Sym _ _ _
private lemma yFlip3_sym : IsD4Sym yFlip3 := signedPermLin_isD4Sym _ _ _
private lemma ySwap12_sym : IsD4Sym ySwap12 := H4Lin_isD4Sym
private lemma ySwap23_sym : IsD4Sym ySwap23 := signedPermLin_isD4Sym _ _ _

private lemma M0Real_yFlip1 (x : E4) :
    M0Real (yFlip1 x) = WithLp.toLp 2 ![M0Real x 0, -M0Real x 1, M0Real x 2, M0Real x 3] := by
  ext i; fin_cases i <;> simp [M0Real, yFlip1, signedPermLin, Equiv.swap_apply_def]; ring

private lemma M0Real_yFlip2 (x : E4) :
    M0Real (yFlip2 x) = WithLp.toLp 2 ![M0Real x 0, M0Real x 1, -M0Real x 2, M0Real x 3] := by
  ext i; fin_cases i <;> simp [M0Real, yFlip2, signedPermLin, Equiv.swap_apply_def]; ring

private lemma M0Real_yFlip3 (x : E4) :
    M0Real (yFlip3 x) = WithLp.toLp 2 ![M0Real x 0, M0Real x 1, M0Real x 2, -M0Real x 3] := by
  ext i; fin_cases i <;> simp [M0Real, yFlip3, signedPermLin, Equiv.swap_apply_def]; ring

private lemma M0Real_ySwap12 (x : E4) :
    M0Real (ySwap12 x) = WithLp.toLp 2 ![M0Real x 0, M0Real x 2, M0Real x 1, M0Real x 3] := by
  ext i; fin_cases i <;> simp [M0Real, ySwap12, H4Lin] <;> ring

private lemma M0Real_ySwap23 (x : E4) :
    M0Real (ySwap23 x) = WithLp.toLp 2 ![M0Real x 0, M0Real x 1, M0Real x 3, M0Real x 2] := by
  ext i; fin_cases i <;> simp [M0Real, ySwap23, signedPermLin]; ring

/-! ## The least root gcd and the divisor bound -/

private lemma int_root {v : Fin 4 → ℤ} (hv : v ∈ d4RootsInt) : intVec v ∈ D4Roots := by
  obtain ⟨hv, hs⟩ := Finset.mem_filter.mp hv
  refine ⟨⟨v, fun _ => rfl, Int.even_iff.mpr (Finset.mem_filter.mp hv).2.1⟩, ?_⟩
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, intVec]
  exact_mod_cast hs

private lemma root_bound {v : Fin 4 → ℤ} (hs : ∑ i, v i ^ 2 = 2) (j : Fin 4) :
    v j = -1 ∨ v j = 0 ∨ v j = 1 := by
  have h : v j ^ 2 ≤ 2 :=
    (Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg (v i))
      (Finset.mem_univ j)).trans_eq hs
  have h' : -1 ≤ v j ∧ v j ≤ 1 := by constructor <;> nlinarith
  omega

private lemma root_int {r : E4} (hr : r ∈ D4Roots) :
    ∃ v ∈ d4RootsInt, r = intVec v := by
  obtain ⟨⟨v, hv, he⟩, hs⟩ := hr
  have hr' : r = intVec v := by ext i; exact hv i
  rw [hr'] at hs
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, intVec] at hs
  have hs' : ∑ i, v i ^ 2 = 2 := by exact_mod_cast hs
  refine ⟨v, ?_, hr'⟩
  simp only [d4RootsInt, d4Box5, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨⟨fun i => ?_, Int.even_iff.mp he, by omega⟩, hs'⟩
  have := root_bound hs' i
  omega

private def rootNum (n : ℕ) (x r : E4) : ℤ := round ((n : ℝ) * ⟪r, x⟫_ℝ)

private lemma rootNum_eq {n : ℕ} {x r : E4} (h : TorusOrder x n) (hr : r ∈ D4Roots) :
    (n : ℝ) * ⟪r, x⟫_ℝ = (rootNum n x r : ℝ) := by
  obtain ⟨m, hm⟩ := inner_lattice hr.1 h.2.1
  rw [inner_smul_right] at hm
  simp only [rootNum, hm, round_intCast]

private def Lower (n b : ℕ) (x : E4) : Prop :=
  ∀ r ∈ D4Roots, b ≤ Nat.gcd n (rootNum n x r).natAbs

private lemma divisor_bound {n b : ℕ} {x : E4} (hord : TorusOrder x n) (hn : 1 < n)
    (hb_pos : 1 ≤ b) (hb_dvd : b ∣ n) (hmin : Lower n b x) : Sec5DivisorBound n b := by
  have hn_pos := hord.1
  let rootGcd (v : Fin 4 → ℤ) := Nat.gcd n (rootNum n x (intVec v)).natAbs
  have hpair (p q : ℕ) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) :
      ∃ g : ℕ, b ≤ g ∧ g ∣ n ∧ ¬ p ∣ g ∧ ¬ q ∣ g := by
    have hdiv {p : ℕ} (hp : p ∈ n.primeFactors) : ((n / p : ℕ) : ℝ) • x ∉ P4 :=
      hord.2.2 _ (Nat.div_pos (Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_primeFactors hp))
        (Nat.prime_of_mem_primeFactors hp).pos)
        (Nat.div_lt_self hn_pos (Nat.prime_of_mem_primeFactors hp).one_lt)
    obtain ⟨v, hv, hvp, hvq⟩ := exists_root_nonvanishing_both (hdiv hp) (hdiv hq)
    have ht {p : ℕ} (hp : p ∈ n.primeFactors)
        (hnv : ¬ RootZeroAt (((n / p : ℕ) : ℝ) • x) v) : ¬ p ∣ rootGcd v := by
      intro hd
      obtain ⟨m, hm⟩ := Int.natCast_dvd.mpr (hd.trans (Nat.gcd_dvd_right _ _))
      apply hnv
      refine ⟨m, ?_⟩
      rw [inner_smul_right]
      apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
      have he : (p : ℝ) * ((n / p : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
      rw [← mul_assoc, he, rootNum_eq hord (int_root hv)]
      exact_mod_cast hm
    exact ⟨rootGcd v, hmin _ (int_root hv), Nat.gcd_dvd_left _ _, ht hp hvp, ht hq hvq⟩
  refine ⟨hb_pos, hb_dvd, ?_, ?_⟩
  · intro hc
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn.ne'
    have hpn := Nat.mem_primeFactors.mpr ⟨hp, hd, hn_pos.ne'⟩
    have htwo : ∃ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors, r = p ∨ r = q := by
      by_cases hs : ∀ r ∈ n.primeFactors, r = p
      · exact ⟨p, hpn, fun r hr => .inl (hs r hr)⟩
      push Not at hs
      obtain ⟨q, hq, hne⟩ := hs
      have he : {p, q} = n.primeFactors := Finset.eq_of_subset_of_card_le
        (by
          intro r hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl <;> assumption)
        (by rwa [Finset.card_pair hne.symm])
      exact ⟨q, hq, by rw [← he]; simp⟩
    obtain ⟨q, hq, hr⟩ := htwo
    obtain ⟨g, hbg, hgn, hpg, hqg⟩ := hpair p q hpn hq
    suffices g = 1 by omega
    by_contra hne
    obtain ⟨r, hrp, hrg⟩ := Nat.exists_prime_and_dvd hne
    rcases hr r (Nat.mem_primeFactors.mpr ⟨hrp, hrg.trans hgn, hn_pos.ne'⟩) with rfl | rfl
    · exact hpg hrg
    · exact hqg hrg
  · intro p hp q hq hpq
    obtain ⟨g, hbg, hgn, hndp, hndq⟩ := hpair p q hp hq
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hcop_p : Nat.Coprime g (p ^ n.factorization p) :=
      ((hpp.coprime_iff_not_dvd.mpr hndp).symm).pow_right _
    have hcop_q : Nat.Coprime g (q ^ n.factorization q) :=
      ((hqp.coprime_iff_not_dvd.mpr hndq).symm).pow_right _
    have hcop_pq : Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
      ((Nat.coprime_primes hpp hqp).mpr hpq).pow _ _
    have hdvd_pq : p ^ n.factorization p * q ^ n.factorization q ∣ n :=
      hcop_pq.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd n p) (Nat.ordProj_dvd n q)
    have hdvd_all : g * (p ^ n.factorization p * q ^ n.factorization q) ∣ n :=
      (hcop_p.mul_right hcop_q).mul_dvd_of_dvd_of_dvd hgn hdvd_pq
    have hle_gv : g * (p ^ n.factorization p * q ^ n.factorization q) ≤ n :=
      Nat.le_of_dvd hn_pos hdvd_all
    exact le_trans (Nat.mul_le_mul_right _ hbg) hle_gv


/-- Move the support of a root to the first two places and make both signs positive. -/
private lemma move_root {v : Fin 4 → ℤ} (hv : v ∈ d4RootsInt) :
    ∃ g : E4 ≃ₗᵢ[ℝ] E4, IsD4Sym g ∧ g (intVec v) = intVec ![1, 1, 0, 0] := by
  have hs := (Finset.mem_filter.mp hv).2
  let S := Finset.univ.filter fun i => v i ≠ 0
  have hcard : S.card = 2 := by
    have he : ∑ i, v i ^ 2 = (S.card : ℤ) := by
      calc
        _ = ∑ i : Fin 4, if v i ≠ 0 then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases root_bound hs i with h | h | h <;> simp [h]
        _ = _ := by rw [← Finset.sum_filter]; simp [S]
    omega
  obtain ⟨i, j, hij, hS⟩ := Finset.card_eq_two.mp hcard
  let τ := Equiv.swap (0 : Fin 4) i
  have hτ : τ 0 = i := Equiv.swap_apply_left _ _
  have hne : 0 ≠ τ.symm j := by
    intro h
    exact hij (hτ.symm.trans ((congrArg τ h).trans (τ.apply_symm_apply j)))
  let σ := (Equiv.swap 1 (τ.symm j)).trans τ
  have h0 : σ 0 = i := by
    simp only [σ, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hne, hτ]
  have h1 : σ 1 = j := by simp [σ]
  have hz (k : Fin 4) : v (σ k) ≠ 0 ↔ k = 0 ∨ k = 1 := by
    have he : v (σ k) ≠ 0 ↔ σ k ∈ S := by simp [S]
    rw [he, hS, Finset.mem_insert, Finset.mem_singleton, ← h0, ← h1,
      σ.injective.eq_iff, σ.injective.eq_iff]
  let s : Fin 4 → ℤ := fun k => if v (σ k) = -1 then -1 else 1
  have hsign : ∀ k, s k = 1 ∨ s k = -1 := by intro k; dsimp [s]; split <;> simp
  refine ⟨signedPermLin σ s hsign, signedPermLin_isD4Sym σ s hsign, ?_⟩
  ext k
  change (s k : ℝ) * (v (σ k) : ℝ) = ((![1, 1, 0, 0] : Fin 4 → ℤ) k : ℝ)
  have ht := hz k
  dsimp [s]
  rcases root_bound hs (σ k) with h | h | h <;> rw [h] at ht ⊢ <;>
    fin_cases k <;> simp at ht ⊢

private lemma Lower.symmetry {g : E4 ≃ₗᵢ[ℝ] E4} {x : E4} {n b : ℕ}
    (h : Lower n b x) (hg : IsD4Sym g) : Lower n b (g x) := by
  intro r hr
  have hr' : g.symm r ∈ D4Roots :=
    ⟨(hg.symm.maps_D4 _).mpr hr.1, by rw [g.symm.norm_map]; exact hr.2⟩
  have he : ⟪g.symm r, x⟫_ℝ = ⟪r, g x⟫_ℝ := by
    simpa using (g.inner_map_map (g.symm r) x).symm
  simpa only [rootNum, he] using h _ hr'

/-- Invert the primitive part of a signed numerator and lift back to a unit mod n. -/
private lemma normalize_unit {n b : ℕ} {m0 : ℤ} (hn_pos : 0 < n)
    (hm0_gcd : Nat.gcd n m0.natAbs = b) :
    ∃ u : ℕ, u.Coprime n ∧ (n : ℤ) ∣ (u : ℤ) * m0 - (b : ℤ) := by
  have hb_pos : 0 < b := hm0_gcd ▸ Nat.gcd_pos_of_pos_left _ hn_pos
  have hb_dvd : b ∣ n := hm0_gcd ▸ Nat.gcd_dvd_left _ _
  let n' : ℕ := n / b
  have hn'_pos : 0 < n' := Nat.div_pos (Nat.le_of_dvd hn_pos hb_dvd) hb_pos
  have hn_eq : n = b * n' := (Nat.mul_div_cancel' hb_dvd).symm
  have hb_dvd_m0 : (b : ℤ) ∣ m0 := Int.natCast_dvd.mpr (hm0_gcd ▸ Nat.gcd_dvd_right _ _)
  obtain ⟨m0', hm0'⟩ := hb_dvd_m0
  have hcop_m0' : Nat.Coprime m0'.natAbs n' := by
    have h1 : Nat.gcd (b * n') (b * m0'.natAbs) = b := by
      rw [← hn_eq]
      have : b * m0'.natAbs = m0.natAbs := by
        rw [hm0', Int.natAbs_mul, Int.natAbs_natCast]
      rw [this]; exact hm0_gcd
    rw [Nat.gcd_mul_left] at h1
    have h2 : Nat.gcd n' m0'.natAbs = 1 := Nat.eq_of_mul_eq_mul_left hb_pos (by simpa using h1)
    exact Nat.coprime_comm.mp h2
  have hbez := Int.gcd_eq_gcd_ab m0' (n' : ℤ)
  have hgcd_z : (Int.gcd m0' (n' : ℤ) : ℤ) = 1 := by
    have : Int.gcd m0' (n' : ℤ) = 1 := by
      simpa [Int.gcd] using hcop_m0'
    exact_mod_cast this
  rw [hgcd_z] at hbez
  let u0_z : ℤ := (Int.gcdA m0' (n' : ℤ)) % (n' : ℤ)
  have hu0_nn : 0 ≤ u0_z := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hn'_pos.ne')
  let u0 : ℕ := u0_z.toNat
  have hu0_cast : (u0 : ℤ) = u0_z := Int.toNat_of_nonneg hu0_nn
  have hu0_mul : (n' : ℤ) ∣ (u0 : ℤ) * m0' - 1 := by
    have hmod : (u0 : ℤ) % (n' : ℤ) = Int.gcdA m0' (n' : ℤ) % (n' : ℤ) := by
      rw [hu0_cast, Int.emod_emod]
    have hd1 : (n' : ℤ) ∣ (u0 : ℤ) - Int.gcdA m0' (n' : ℤ) :=
      Int.modEq_iff_dvd.mp (show Int.gcdA m0' (n' : ℤ) ≡ u0 [ZMOD n'] from hmod.symm)
    obtain ⟨t, ht⟩ := hd1
    refine ⟨t * m0' - Int.gcdB m0' (n' : ℤ), ?_⟩
    linear_combination m0' * ht - hbez
  have hu0_cop : Nat.Coprime u0 n' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hpp, hpg⟩ := Nat.exists_prime_and_dvd hne1
    have hpu : (p : ℤ) ∣ (u0 : ℤ) := Int.natCast_dvd_natCast.mpr (hpg.trans (Nat.gcd_dvd_left _ _))
    have hpn' : (p : ℤ) ∣ (n' : ℤ) := Int.natCast_dvd_natCast.mpr (hpg.trans (Nat.gcd_dvd_right _ _))
    have hp1 : (p : ℤ) ∣ 1 := by
      obtain ⟨q, hq⟩ := hpn'.trans hu0_mul
      obtain ⟨r, hr⟩ := hpu
      exact ⟨r * m0' - q, by linear_combination hr * m0' - hq⟩
    have : p ∣ 1 := Int.natCast_dvd_natCast.mp hp1
    exact hpp.not_dvd_one this
  obtain ⟨u, hu_cop, hu_mod⟩ := exists_coprime_lift hn'_pos hn_pos (Nat.div_dvd_of_dvd hb_dvd) hu0_cop
  obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp (show u0 ≡ u [MOD n'] from hu_mod.symm)
  obtain ⟨q, hq⟩ := hu0_mul
  refine ⟨u, hu_cop, q + t * m0', ?_⟩
  have hnZ : (n : ℤ) = b * (n' : ℤ) := by exact_mod_cast hn_eq
  rw [hm0', hnZ]
  linear_combination (b : ℤ) * hq + (b : ℤ) * m0' * ht


/-! ## Change of generator and translation by a lattice vector -/

private lemma phase_descent {x y w z : E4} {u v : ℕ}
    (hw : w ∈ P4) (hz : z ∈ P4)
    (hy : y = (u : ℝ) • x + w) (hx : x = (v : ℝ) • y + z)
    (hr : NoExcludedRootPatterns x) : NoExcludedRootPatterns y := by
  have pull (r : E4) (hr' : r ∈ D4Roots) (d m : ℤ)
      (hm : (d : ℝ) * ⟪r, y⟫_ℝ = (m : ℝ)) :
      ∃ a : ℤ, (d : ℝ) * ⟪r, x⟫_ℝ = (a : ℝ) ∧ m % d = ((u : ℤ) * a) % d := by
    obtain ⟨j, hj⟩ := inner_lattice hr'.1 hz
    obtain ⟨k, hk⟩ := inner_lattice hr'.1 hw
    let a : ℤ := (v : ℤ) * m + d * j
    have ha : (d : ℝ) * ⟪r, x⟫_ℝ = (a : ℝ) := by
      rw [hx, inner_add_right, inner_smul_right, hj]
      dsimp [a]
      push_cast
      linear_combination (v : ℝ) * hm
    have he : m = (u : ℤ) * a + d * k := by
      have he' : (m : ℝ) = (u : ℝ) * (a : ℝ) + (d : ℝ) * (k : ℝ) := by
        rw [hy, inner_add_right, inner_smul_right, hk] at hm
        linear_combination (u : ℝ) * ha - hm
      exact_mod_cast he'
    exact ⟨a, ha, by rw [he, Int.add_mul_emod_self_left]⟩
  constructor
  · rintro r hr' ⟨m, hm, hodd⟩
    obtain ⟨a, ha, he⟩ := pull r hr' 2 m (by simpa using hm)
    apply hr.1 r hr'
    refine ⟨a, by simpa using ha, ?_⟩
    rw [Int.odd_iff] at hodd ⊢
    rw [Int.mul_emod] at he
    by_contra hne
    have h0 : a % 2 = 0 := by omega
    rw [h0, mul_zero] at he
    omega
  · rintro r hr' s hs hrs ⟨m, k, hm, hk, hres⟩
    obtain ⟨a, ha, he⟩ := pull r hr' 3 m (by simpa using hm)
    obtain ⟨c, hc, hf⟩ := pull s hs 3 k (by simpa using hk)
    apply hr.2 r hr' s hs hrs
    refine ⟨a, c, by simpa using ha, by simpa using hc, ?_⟩
    rw [Int.mul_emod] at he hf
    have hu : (u : ℤ) % 3 = 0 ∨ (u : ℤ) % 3 = 1 ∨ (u : ℤ) % 3 = 2 := by omega
    rcases hu with h | h | h <;> rw [h] at he hf <;> omega


/-- Properties carried throughout the changes of representative. -/
private structure Prepared (n b : ℕ) (A : ℝ) (x : E4) : Prop where
  adm : Admissible x n
  root : NoExcludedRootPatterns x
  lower : Lower n b x
  avg : PrimAvg x n = A

private lemma Prepared.symmetry {n b : ℕ} {A : ℝ} {x : E4} {g : E4 ≃ₗᵢ[ℝ] E4}
    (h : Prepared n b A x) (hg : IsD4Sym g) : Prepared n b A (g x) :=
  ⟨(hg.preserves_Admissible x n).mpr h.adm, (hg.preserves_NoExcludedRootPatterns x).mpr h.root,
   h.lower.symmetry hg, (hg.preserves_PrimAvg x n).trans h.avg⟩

private lemma Prepared.change {n b u : ℕ} {A : ℝ} {x w : E4} (h : Prepared n b A x)
    (hu : u.Coprime n) (hw : w ∈ P4) : Prepared n b A ((u : ℝ) • x + w) := by
  let y := (u : ℝ) • x + w
  have hord := h.adm.2.1
  obtain ⟨v, _, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime hu h.adm.1
  let q := u * v / n
  have huv : u * v = 1 + n * q := by
    have := Nat.mod_add_div (u * v) n
    rwa [hv, eq_comm] at this
  let z := -((q : ℝ) • ((n : ℝ) • x) + (v : ℝ) • w)
  have hz : z ∈ P4 := P4_neg (P4_add (P4_nsmul q hord.2.1) (P4_nsmul v hw))
  have hx : x = (v : ℝ) • y + z := by
    have he : (v : ℝ) * (u : ℝ) = 1 + (n : ℝ) * (q : ℝ) := by
      rw [mul_comm]
      exact_mod_cast huv
    dsimp only [y, z]
    rw [smul_add, smul_smul, he, add_smul, one_smul, smul_smul, mul_comm (q : ℝ)]
    abel
  have hy : TorusOrder y n := by
    refine ⟨hord.1, ?_, ?_⟩
    · dsimp only [y]
      rw [smul_add, smul_comm (n : ℝ) (u : ℝ)]
      exact P4_add (P4_nsmul u hord.2.1) (P4_nsmul n hw)
    · intro k hk hkn hky
      apply hord.2.2 k hk hkn
      rw [hx, smul_add, smul_comm (k : ℝ) (v : ℝ)]
      exact P4_add (P4_nsmul v hky) (P4_nsmul k hz)
  refine ⟨⟨h.adm.1, hy, ?_⟩, phase_descent hw hz rfl hx h.root, ?_, ?_⟩
  · intro k hk p hp
    rw [smul_add, smul_smul, ← Nat.cast_mul, add_sub_assoc, ← neg_sub, ← sub_eq_add_neg]
    exact h.adm.2.2 _ (hk.mul_left hu) _ (P4_sub hp (P4_nsmul k hw))
  · intro r hr
    obtain ⟨m, hm⟩ := inner_lattice hr.1 hw
    have he : rootNum n y r = (u : ℤ) * rootNum n x r + (n : ℤ) * m := by
      have he' : (rootNum n y r : ℝ) =
          (u : ℝ) * (rootNum n x r : ℝ) + (n : ℝ) * (m : ℝ) := by
        rw [← rootNum_eq hy hr, ← rootNum_eq hord hr]
        dsimp only [y]
        rw [inner_add_right, inner_smul_right, hm]
        ring
      exact_mod_cast he'
    let d := Nat.gcd n (rootNum n x r).natAbs
    have hd : d ∣ n := Nat.gcd_dvd_left _ _
    apply (h.lower r hr).trans
    apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hord.1)
    apply Nat.dvd_gcd hd
    apply Int.natCast_dvd.mp
    rw [show rootNum n ((u : ℝ) • x + w) r = _ from he]
    exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) _)
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _)
  · refine Eq.trans ?_ ((unit_average h.adm hu).trans h.avg)
    unfold PrimAvg
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_add, FPoly_add_P4 _ _ (P4_nsmul k hw)]


/-! ## Center and sort the last three coordinates in the M₀ basis -/

private def row (i : Fin 4) : Fin 4 → ℤ :=
  ![![1,1,0,0], ![1,-1,0,0], ![0,0,1,1], ![0,0,1,-1]] i

private lemma row_mem (i : Fin 4) : row i ∈ d4RootsInt := by
  simp only [d4RootsInt, d4Box5, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  fin_cases i <;>
    exact ⟨⟨fun j => by fin_cases j <;> decide, by decide, by decide⟩, by decide⟩

private lemma row_inner (x : E4) (i : Fin 4) : M0Real x i = ⟪intVec (row i), x⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;> simp [M0Real, row, dotProduct, intVec, Fin.sum_univ_four] <;> ring

private lemma row_value {n : ℕ} {x : E4} {a : Fin 4 → ℤ}
    (ha : M0Real ((n : ℝ) • x) = intVec a) (i : Fin 4) :
    rootNum n x (intVec (row i)) = a i := by
  unfold rootNum
  rw [← inner_smul_right, ← row_inner, ha]
  exact round_intCast _

private lemma first_coordinate {n : ℕ} {x : E4} (hx : Admissible x n)
    (hr : NoExcludedRootPatterns x) :
    ∃ (b : ℕ) (y : E4), Sec5DivisorBound n b ∧ Prepared n b (PrimAvg x n) y ∧
      (n : ℤ) ∣ rootNum n y (intVec (row 0)) - (b : ℤ) := by
  let f (v : Fin 4 → ℤ) := Nat.gcd n (rootNum n x (intVec v)).natAbs
  obtain ⟨v, hv, hm⟩ := d4RootsInt.exists_min_image f ⟨_, row_mem 0⟩
  let b := f v
  have hl : Lower n b x := by
    intro r hr'
    obtain ⟨w, hw, rfl⟩ := root_int hr'
    exact hm w hw
  have hp : Prepared n b (PrimAvg x n) x := ⟨hx, hr, hl, rfl⟩
  have hd := divisor_bound hx.2.1 hx.1 (Nat.gcd_pos_of_pos_left _ hx.2.1.1)
    (Nat.gcd_dvd_left _ _) hl
  obtain ⟨g, hg, hgv⟩ := move_root hv
  have hg0 : g (intVec v) = intVec (row 0) := hgv
  have he : rootNum n (g x) (intVec (row 0)) = rootNum n x (intVec v) := by
    rw [← hg0, rootNum, rootNum, g.inner_map_map]
  obtain ⟨u, hu, hum⟩ := normalize_unit (m0 := rootNum n x (intVec v)) (b := b) hx.2.1.1 rfl
  have h0 : (0 : E4) ∈ P4 := Or.inl ⟨0, fun i => by simp⟩
  have hp' : Prepared n b (PrimAvg x n) ((u : ℝ) • g x) := by
    simpa only [add_zero] using (hp.symmetry hg).change hu h0
  refine ⟨b, _, hd, hp', ?_⟩
  have hm' : rootNum n ((u : ℝ) • g x) (intVec (row 0)) =
      (u : ℤ) * rootNum n (g x) (intVec (row 0)) := by
    have hR := int_root (row_mem 0)
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_mul, Int.cast_natCast, ← rootNum_eq hp'.adm.2.1 hR,
      ← rootNum_eq (hp.symmetry hg).adm.2.1 hR, inner_smul_right]
    ring
  rwa [hm', he]

private lemma center {n : ℕ} {x r : E4} (hx : TorusOrder x n)
    (hroot : NoExcludedRootPatterns x) (hr : r ∈ D4Roots) :
    ∃ (i : ℕ) (q : ℤ), 2 * i < n ∧
      (rootNum n x r = (i : ℤ) + (n : ℤ) * q ∨ -rootNum n x r = (i : ℤ) + (n : ℤ) * q) := by
  let z := rootNum n x r
  let t := z % (n : ℤ)
  let k := z / (n : ℤ)
  have hn : 0 < (n : ℤ) := by exact_mod_cast hx.1
  have ht : 0 ≤ t := Int.emod_nonneg _ hn.ne'
  have htn : t < (n : ℤ) := Int.emod_lt_of_pos _ hn
  have he : t + (n : ℤ) * k = z := Int.emod_add_mul_ediv _ _
  have hne : 2 * t ≠ (n : ℤ) := by
    intro heq
    apply hroot.1 r hr
    refine ⟨2 * k + 1, ?_, ⟨k, rfl⟩⟩
    have he' : 2 * z = (n : ℤ) * (2 * k + 1) := by linear_combination heq - 2 * he
    have heR : 2 * (z : ℝ) = (n : ℝ) * ((2 * k + 1 : ℤ) : ℝ) := by exact_mod_cast he'
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr hx.1.ne')
    rw [mul_left_comm, rootNum_eq hx hr]
    exact heR
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨t.toNat, k, by omega, Or.inl ?_⟩
    rw [Int.toNat_of_nonneg ht]
    exact he.symm
  · refine ⟨((n : ℤ) - t).toNat, -k - 1, by omega, Or.inr ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    change -z = _
    linear_combination he

private def AtCoords (n b : ℕ) (A : ℝ) (t d e f : ℤ) : Prop :=
  ∃ x, Prepared n b A x ∧ M0Real ((n : ℝ) • x) = intVec ![t, d, e, f]

section
variable {n b : ℕ} {A : ℝ} {t d e f : ℤ}

private lemma AtCoords.flip1 (h : AtCoords n b A t d e f) :
    AtCoords n b A t (-d) e f := by
  obtain ⟨x, hx, he⟩ := h
  refine ⟨_, hx.symmetry yFlip1_sym, ?_⟩
  rw [← map_smul, M0Real_yFlip1, he]
  ext i; fin_cases i <;> simp [intVec]

private lemma AtCoords.flip2 (h : AtCoords n b A t d e f) :
    AtCoords n b A t d (-e) f := by
  obtain ⟨x, hx, he⟩ := h
  refine ⟨_, hx.symmetry yFlip2_sym, ?_⟩
  rw [← map_smul, M0Real_yFlip2, he]
  ext i; fin_cases i <;> simp [intVec]

private lemma AtCoords.flip3 (h : AtCoords n b A t d e f) :
    AtCoords n b A t d e (-f) := by
  obtain ⟨x, hx, he⟩ := h
  refine ⟨_, hx.symmetry yFlip3_sym, ?_⟩
  rw [← map_smul, M0Real_yFlip3, he]
  ext i; fin_cases i <;> simp [intVec]

private lemma AtCoords.swap12 (h : AtCoords n b A t d e f) :
    AtCoords n b A t e d f := by
  obtain ⟨x, hx, he⟩ := h
  refine ⟨_, hx.symmetry ySwap12_sym, ?_⟩
  rw [← map_smul, M0Real_ySwap12, he]
  ext i; fin_cases i <;> simp [intVec]

private lemma AtCoords.swap23 (h : AtCoords n b A t d e f) :
    AtCoords n b A t d f e := by
  obtain ⟨x, hx, he⟩ := h
  refine ⟨_, hx.symmetry ySwap23_sym, ?_⟩
  rw [← map_smul, M0Real_ySwap23, he]
  ext i; fin_cases i <;> simp [intVec]

private lemma sorted_coords {i j k : ℕ} {p q r : ℤ} (hi : 2 * i < n)
    (hj : 2 * j < n) (hk : 2 * k < n)
    (h : AtCoords n b A t (i + (n : ℤ) * p) (j + (n : ℤ) * q) (k + (n : ℤ) * r)) :
    ∃ (u v w : ℕ) (a c d : ℤ), u ≤ v ∧ v ≤ w ∧ 2 * w < n ∧
      AtCoords n b A t (u + (n : ℤ) * a) (v + (n : ℤ) * c) (w + (n : ℤ) * d) := by
  rcases le_total i j with hij | hji
  · rcases le_total j k with hjk | hkj
    · exact ⟨i,j,k,p,q,r,hij,hjk,hk,h⟩
    rcases le_total i k with hik | hki
    · exact ⟨i,k,j,p,r,q,hik,hkj,hj,h.swap23⟩
    · exact ⟨k,i,j,r,p,q,hki,hij,hj,h.swap23.swap12⟩
  · rcases le_total i k with hik | hki
    · exact ⟨j,i,k,q,p,r,hji,hik,hk,h.swap12⟩
    rcases le_total j k with hjk | hkj
    · exact ⟨j,k,i,q,r,p,hjk,hki,hi,h.swap12.swap23⟩
    · exact ⟨k,j,i,r,q,p,hkj,hji,hi,h.swap12.swap23.swap12⟩

end


private lemma centered_coords {n b : ℕ} {x : E4} {A : ℝ} (h : Prepared n b A x)
    (h0 : (n : ℤ) ∣ rootNum n x (intVec (row 0)) - (b : ℤ)) :
    ∃ (i j k : ℕ) (s p q r : ℤ), i ≤ j ∧ j ≤ k ∧ 2 * k < n ∧
      AtCoords n b A (b + (n : ℤ) * s) (i + (n : ℤ) * p) (j + (n : ℤ) * q) (k + (n : ℤ) * r) := by
  let a (l : Fin 4) := rootNum n x (intVec (row l))
  obtain ⟨s, hs⟩ := h0
  have hs' : a 0 = b + (n : ℤ) * s := by dsimp [a]; omega
  have hinit : AtCoords n b A (b + (n : ℤ) * s) (a 1) (a 2) (a 3) := by
    rw [← hs']
    refine ⟨x, h, ?_⟩
    ext l
    rw [row_inner, inner_smul_right, rootNum_eq h.adm.2.1 (int_root (row_mem l))]
    fin_cases l <;> rfl
  obtain ⟨i, p, hi, hp⟩ := center h.adm.2.1 h.root (int_root (row_mem 1))
  obtain ⟨j, q, hj, hq⟩ := center h.adm.2.1 h.root (int_root (row_mem 2))
  obtain ⟨k, r, hk, hr⟩ := center h.adm.2.1 h.root (int_root (row_mem 3))
  have h1 : AtCoords n b A (b + (n : ℤ) * s) (i + (n : ℤ) * p) (a 2) (a 3) := by
    rcases hp with he | he <;> rw [← he]
    · exact hinit
    · exact hinit.flip1
  have h2 : AtCoords n b A (b + (n : ℤ) * s) (i + (n : ℤ) * p) (j + (n : ℤ) * q) (a 3) := by
    rcases hq with he | he <;> rw [← he]
    · exact h1
    · exact h1.flip2
  have h3 : AtCoords n b A (b + (n : ℤ) * s) (i + (n : ℤ) * p) (j + (n : ℤ) * q)
      (k + (n : ℤ) * r) := by
    rcases hr with he | he <;> rw [← he]
    · exact h2
    · exact h2.flip3
  obtain ⟨i', j', k', p', q', r', hij, hjk, hk', he⟩ := sorted_coords hi hj hk h3
  exact ⟨i', j', k', s, p', q', r', hij, hjk, hk', he⟩

private lemma M_smul (c : ℝ) (x : E4) : M0Real (c • x) = c • M0Real x := by
  ext i; fin_cases i <;> simp [M0Real, mul_add, mul_sub]

private lemma M_sub (x y : E4) : M0Real (x - y) = M0Real x - M0Real y := by
  ext i; fin_cases i <;> simp [M0Real] <;> ring

private lemma M_half (x : E4) : M0Real ((1 / 2 : ℝ) • M0Real x) = x := by
  rw [M_smul, M0Real_invol, smul_smul, one_div_mul_cancel (by norm_num), one_smul]

private lemma from_coords {n : ℕ} {x : E4} {a : Fin 4 → ℤ} (hn : 0 < n)
    (he : M0Real ((n : ℝ) • x) = intVec a) :
    x = (1 / (2 * (n : ℝ))) • M0Real (intVec a) := by
  rw [← he, M0Real_invol, smul_smul, smul_smul, mul_assoc,
    one_div_mul_cancel (by positivity), one_smul]

private lemma coords_even {n : ℕ} {x : E4} {a : Fin 4 → ℤ} (hx : TorusOrder x n)
    (he : M0Real ((n : ℝ) • x) = intVec a) : Even (∑ l, a l) := by
  have h := M0Real_maps_P4_to_D4 hx.2.1
  rw [he] at h
  obtain ⟨v, hv, hsum⟩ := h
  have heq : a = v := funext fun l => Int.cast_injective (α := ℝ) (hv l)
  rwa [heq]

/-- Retain one multiple of n in the fourth coordinate so the removed vector is in D₄. -/
private lemma parity_shift {n b i j k : ℕ} {s p q r : ℤ} {A : ℝ}
    (h : AtCoords n b A (b + (n : ℤ) * s) (i + (n : ℤ) * p)
      (j + (n : ℤ) * q) (k + (n : ℤ) * r)) :
    ∃ eps : ℕ, (eps = 0 ∨ eps = 1) ∧
      AtCoords n b A b i j ((k + n * eps : ℕ) : ℤ) := by
  obtain ⟨x, hx, he⟩ := h
  let eps := ((s + p + q + r) % 2).toNat
  let z : Fin 4 → ℤ := ![s, p, q, r - (eps : ℤ)]
  have hz : intVec z ∈ D4 := by
    refine ⟨z, fun _ => rfl, Int.even_iff.mpr ?_⟩
    simp [z, Fin.sum_univ_four, eps]
    omega
  let w := (1 / 2 : ℝ) • M0Real (intVec z)
  have hw : w ∈ P4 := M0Real_maps_D4_to_2P4 hz
  have hw' : M0Real w = intVec z := M_half _
  have hy : Prepared n b A (x - w) := by
    simpa only [Nat.cast_one, one_smul, sub_eq_add_neg] using
      hx.change (Nat.coprime_one_left n) (P4_neg hw)
  refine ⟨eps, by dsimp [eps]; omega, _, hy, ?_⟩
  rw [smul_sub, M_sub, he, M_smul, hw']
  ext l
  fin_cases l <;> simp [intVec, z]; ring


/-! ## Exact order and distance tests -/

/-- After division by a common divisor, only the parity of the sum can
obstruct the resulting integer vector from lying in D₄. -/
private lemma return_of_even {n g : ℕ} {x : E4} {a : Fin 4 → ℕ}
    (hg : 0 < g) (hgn : g ∣ n) (hga : ∀ l, g ∣ a l)
    (hx : M0Real ((n : ℝ) • x) = intVec (fun l => (a l : ℤ)))
    (c : ℕ) (hc : Even (c * ((∑ l, a l) / g))) :
    ((c * (n / g) : ℕ) : ℝ) • x ∈ P4 := by
  let v (l : Fin 4) : ℤ := ((c * (a l / g) : ℕ) : ℤ)
  have hsum : (∑ l, a l) / g = ∑ l, a l / g := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.mul_div_cancel' (Finset.dvd_sum fun i _ => hga i), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (Nat.mul_div_cancel' (hga i)).symm
  have hev : Even (∑ l, v l) := by
    rw [hsum, Finset.mul_sum] at hc
    dsimp only [v]
    rw [← Nat.cast_sum]
    exact (Int.even_natCast _).mpr hc
  let y := ((c * (n / g) : ℕ) : ℝ) • x
  have hy : M0Real y = intVec v := by
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
    apply smul_right_injective E4 hgR
    dsimp only [y]
    rw [← M_smul, smul_smul, ← Nat.cast_mul, mul_left_comm, Nat.mul_div_cancel' hgn,
      Nat.cast_mul, ← smul_smul, M_smul, hx]
    ext i
    have hi : g * (c * (a i / g)) = c * a i := by
      rw [mul_left_comm, Nat.mul_div_cancel' (hga i)]
    simp only [intVec, v, PiLp.smul_apply, smul_eq_mul, Int.cast_natCast]
    exact_mod_cast hi.symm
  have hD : M0Real y ∈ D4 := by rw [hy]; exact ⟨v, fun _ => rfl, hev⟩
  have hP := M0Real_maps_D4_to_2P4 hD
  rwa [M0Real_invol, smul_smul, one_div_mul_cancel (by norm_num), one_smul] at hP

private lemma order_test {n b i j k : ℕ} {x : E4} (hx : TorusOrder x n)
    (he : M0Real ((n : ℝ) • x) = intVec ![(b : ℤ), (i : ℤ), (j : ℤ), (k : ℤ)])
    (hev : Even (b + i + j + k)) :
    let g := Nat.gcd n (Nat.gcd b (Nat.gcd i (Nat.gcd j k)))
    (if Even ((b + i + j + k) / g) then n / g else 2 * n / g) = n := by
  let g := Nat.gcd n (Nat.gcd b (Nat.gcd i (Nat.gcd j k)))
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx.1
  have hn : g ∣ n := Nat.gcd_dvd_left _ _
  have hd : g ∣ Nat.gcd b (Nat.gcd i (Nat.gcd j k)) := Nat.gcd_dvd_right _ _
  simp only [Nat.dvd_gcd_iff] at hd
  let a : Fin 4 → ℕ := ![b, i, j, k]
  have ha : ∀ l, g ∣ a l := by
    intro l
    fin_cases l
    · exact hd.1
    · exact hd.2.1
    · exact hd.2.2.1
    · exact hd.2.2.2
  have he' : M0Real ((n : ℝ) • x) = intVec (fun l => (a l : ℤ)) := by
    rw [he]; ext l; fin_cases l <;> rfl
  have hpos := Nat.div_pos (Nat.le_of_dvd hx.1 hn) hg
  have hmin (c : ℕ) (hc : 0 < c) (hp : Even (c * ((b + i + j + k) / g))) :
      n ≤ c * (n / g) := by
    by_contra! hlt
    exact hx.2.2 _ (Nat.mul_pos hc hpos) hlt
      (return_of_even hg hn ha he' c (by simpa [a, Fin.sum_univ_four] using hp))
  change (if Even ((b + i + j + k) / g) then n / g else 2 * n / g) = n
  split_ifs with hp
  · exact le_antisymm (Nat.div_le_self n g) (by simpa using hmin 1 (by decide) (by simpa))
  · have h2 := hmin 2 (by decide) (even_two_mul _)
    have hg2 : g ≤ 2 := by
      apply le_of_mul_le_mul_right _ hpos
      rwa [Nat.mul_div_cancel' hn]
    have hg1 : g ≠ 1 := by
      rintro hg1
      rw [hg1, Nat.div_one] at hp
      exact hp hev
    have heq : g = 2 := by omega
    rw [Nat.mul_div_assoc 2 hn, ← heq, Nat.mul_div_cancel' hn]

private lemma distance_test {x : E4} {n : ℕ} {a : Fin 4 → ℤ}
    (h : Admissible x n) (he : M0Real ((n : ℝ) • x) = intVec a)
    (l : ℕ) (hl : Nat.Coprime l (2 * n)) (q : Fin 4 → ℤ) (hq : Even (∑ r, q r)) :
    (n : ℤ) ^ 2 ≤ 4 * ∑ r, ((l : ℤ) * a r - (n : ℤ) * q r) ^ 2 := by
  let w := (1 / 2 : ℝ) • M0Real (intVec q)
  have hw : w ∈ P4 := M0Real_maps_D4_to_2P4 ⟨q, fun _ => rfl, hq⟩
  have hd := h.2.2 l (hl.coprime_dvd_right (dvd_mul_left n 2)) w hw
  let y := (l : ℝ) • x - w
  let v (r : Fin 4) := (l : ℤ) * a r - (n : ℤ) * q r
  have hy : (n : ℝ) • M0Real y = intVec v := by
    dsimp only [y, w]
    rw [M_sub, M_half, smul_sub, ← M_smul, smul_comm (n : ℝ) (l : ℝ), M_smul, he]
    ext r; simp [intVec, v]
  have hs : ‖intVec v‖ ^ 2 = ((∑ r, v r ^ 2 : ℤ) : ℝ) := by
    simp [EuclideanSpace.norm_sq_eq, intVec, Real.norm_eq_abs, sq_abs]
  rw [← hy, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, M0Real_norm_sq] at hs
  have hd' : (1 / 8 : ℝ) ≤ ‖y‖ ^ 2 := hd
  have hR : (n : ℝ) ^ 2 ≤ 4 * ((∑ r, v r ^ 2 : ℤ) : ℝ) := by
    linarith only [hs, mul_le_mul_of_nonneg_left hd' (sq_nonneg (n : ℝ))]
  exact_mod_cast hR


/-! ## Root tests in integer coordinates -/

private lemma root_test {n b : ℕ} {x : E4} {A : ℝ} {a : Fin 4 → ℤ}
    (h : Prepared n b A x) (he : M0Real ((n : ℝ) • x) = intVec a)
    (v : Fin 4 → ℤ) (hv : v ∈ d4RootsInt) :
    b ≤ Nat.gcd n ((dot4 (M0Int v) a) / 2).natAbs := by
  have hn := h.adm.2.1.1
  have hd := dot4_M0Int_eq_two_n_inner hn a (from_coords hn he) v
  rw [mul_assoc, rootNum_eq h.adm.2.1 (int_root hv)] at hd
  have he' : dot4 (M0Int v) a = 2 * rootNum n x (intVec v) := by exact_mod_cast hd
  rw [he', Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  exact h.lower _ (int_root hv)

private lemma half_test {n : ℕ} {x : E4} {a : Fin 4 → ℤ}
    (hn : 0 < n) (hr : NoExcludedRootPatterns x) (he : M0Real ((n : ℝ) • x) = intVec a)
    (v : Fin 4 → ℤ) (hv : v ∈ d4RootsInt) :
    (dot4 (M0Int v) a) % (2 * (n : ℤ)) ≠ (n : ℤ) := by
  intro hmod
  let q := dot4 (M0Int v) a / (2 * (n : ℤ))
  have hq : (n : ℤ) + 2 * (n : ℤ) * q = dot4 (M0Int v) a := by
    simpa only [hmod] using Int.emod_add_mul_ediv (dot4 (M0Int v) a) (2 * (n : ℤ))
  apply hr.1 _ (int_root hv)
  refine ⟨2 * q + 1, ?_, ⟨q, rfl⟩⟩
  have hd := dot4_M0Int_eq_two_n_inner hn a (from_coords hn he) v
  rw [← hq] at hd
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr hn.ne')
  push_cast at hd ⊢
  linarith only [hd]

private lemma third_residue {n : ℕ} {x : E4} {a : Fin 4 → ℤ} {c : ℤ}
    (hn : 0 < n) (he : M0Real ((n : ℝ) • x) = intVec a)
    (v : Fin 4 → ℤ) (hm : 3 * dot4 (M0Int v) a % (6 * (n : ℤ)) = 2 * c * n) :
    ∃ m : ℤ, 3 * ⟪intVec v, x⟫_ℝ = (m : ℝ) ∧ m % 3 = c % 3 := by
  let q := 3 * dot4 (M0Int v) a / (6 * (n : ℤ))
  have hq : 2 * c * (n : ℤ) + 6 * (n : ℤ) * q = 3 * dot4 (M0Int v) a := by
    simpa only [hm] using Int.emod_add_mul_ediv (3 * dot4 (M0Int v) a) (6 * (n : ℤ))
  refine ⟨c + 3 * q, ?_, Int.add_mul_emod_self_left _ _ _⟩
  have hR := congrArg (Int.cast (R := ℝ)) hq
  push_cast at hR
  rw [dot4_M0Int_eq_two_n_inner hn a (from_coords hn he) v] at hR
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr hn.ne')
  push_cast
  linarith only [hR]

private lemma third_test {n : ℕ} {x : E4} {a : Fin 4 → ℤ}
    (hn : 0 < n) (hr : NoExcludedRootPatterns x) (he : M0Real ((n : ℝ) • x) = intVec a)
    (v : Fin 4 → ℤ) (hv : v ∈ d4RootsInt) (w : Fin 4 → ℤ) (hw : w ∈ d4RootsInt)
    (hd : dot4 v w = -1) :
    ¬ ((3 * dot4 (M0Int v) a % (6 * (n : ℤ)) = 2 * (n : ℤ) ∧
        3 * dot4 (M0Int w) a % (6 * (n : ℤ)) = 2 * (n : ℤ)) ∨
       (3 * dot4 (M0Int v) a % (6 * (n : ℤ)) = 4 * (n : ℤ) ∧
        3 * dot4 (M0Int w) a % (6 * (n : ℤ)) = 4 * (n : ℤ))) := by
  have hip : ⟪intVec v, intVec w⟫_ℝ = -1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, intVec]
    have he' : ∑ i, w i * v i = -1 := by simpa only [dot4, mul_comm] using hd
    exact_mod_cast he'
  intro hmod
  apply hr.2 _ (int_root hv) _ (int_root hw) hip
  rcases hmod with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · obtain ⟨m, hm, h1'⟩ := third_residue (c := 1) hn he v (by simpa using h1)
    obtain ⟨k, hk, h2'⟩ := third_residue (c := 1) hn he w (by simpa using h2)
    exact ⟨m,k,hm,hk,Or.inl ⟨h1',h2'⟩⟩
  · obtain ⟨m, hm, h1'⟩ := third_residue (c := 2) hn he v (by norm_num; exact h1)
    obtain ⟨k, hk, h2'⟩ := third_residue (c := 2) hn he w (by norm_num; exact h2)
    exact ⟨m,k,hm,hk,Or.inr ⟨h1',h2'⟩⟩


private lemma surviving {n b i j k eps : ℕ} {A : ℝ} {x : E4}
    (h : Prepared n b A x) (hij : i ≤ j) (hjk : j ≤ k) (hk : 2 * k < n)
    (heps : eps = 0 ∨ eps = 1)
    (he : M0Real ((n : ℝ) • x) =
      intVec ![(b : ℤ), (i : ℤ), (j : ℤ), ((k + n * eps : ℕ) : ℤ)]) :
    Sec5SurvivingTuple n b ![(b : ℤ), (i : ℤ), (j : ℤ), ((k + n * eps : ℕ) : ℤ)] := by
  have hn := h.adm.2.1.1
  have hev : Even (b + i + j + (k + n * eps)) := by
    apply (Int.even_natCast _).mp
    simpa [Fin.sum_univ_four] using coords_even h.adm.2.1 he
  have hl (l : Fin 4) := h.lower _ (int_root (row_mem l))
  have hcoord (l : Fin 4) :
      b ≤ Nat.gcd n ((![b, i, j, k + n * eps] : Fin 4 → ℕ) l) := by
    have h' := hl l
    rw [row_value he l] at h'
    fin_cases l <;> exact h'
  have hlast : b ≤ Nat.gcd n k := by
    have hm : k + n * eps ≡ k [MOD n] := by simp [Nat.ModEq]
    rw [Nat.gcd_comm, ← hm.gcd_eq, Nat.gcd_comm]
    exact hcoord 3
  refine ⟨i, j, k, eps, ?_, hij, hjk, hk, heps, hcoord 1, hcoord 2, hlast, hev,
    order_test h.adm.2.1 he hev, fun l _ _ hl => distance_test h.adm he l hl (fun r => floorNearest n l (![(b : ℤ), (i : ℤ), (j : ℤ), ((k + n * eps : ℕ) : ℤ)] r)),
    root_test h he, half_test hn h.root he, third_test hn h.root he⟩
  simp

/-- **Canonical §5 tuple reduction:** Every obstruction `(x, n)` with `NoExcludedRootPatterns x`
and `Sec5OrderQualifies n` reduces under `IsD4Sym` and a unit multiplier to a canonical tuple
`(b, a)` satisfying `Sec5DivisorBound n b` and `Sec5SurvivingTuple n b a` with
`x' = M₀ a / (2n)` and `PrimAvg x' n = PrimAvg x n`. -/
theorem exists_canonical_sec5_tuple
    {x : E4} {n : ℕ} (hobs : Obstruction x n) (hroot : NoExcludedRootPatterns x)
    (hqual : Sec5OrderQualifies n) :
    ∃ (x' : E4) (b : ℕ) (a : Fin 4 → ℤ),
      PrimAvg x' n = PrimAvg x n ∧
      (∀ k₁ k₂ : ℕ, k₁ % n = k₂ % n → FPoly ((k₁ : ℝ) • x') = FPoly ((k₂ : ℝ) • x')) ∧
      Sec5DivisorBound n b ∧
      Sec5SurvivingTuple n b a ∧
      x' = (1 / (2 * (n : ℝ))) • M0Real (intVec a) := by
  obtain ⟨b, y, hb, hy, h0⟩ := first_coordinate hobs.1 hroot
  obtain ⟨i, j, k, s, p, q, r, hij, hjk, hk, hc⟩ := centered_coords hy h0
  obtain ⟨eps, heps, z, hz, he⟩ := parity_shift hc
  exact ⟨z, b, _, hz.avg, FPoly_periodic_of_TorusOrder hz.adm.2.1, hb,
    surviving hz hij hjk hk heps he, from_coords (lt_of_lt_of_le (by decide) hqual.1) he⟩

/-- Given the AR obstruction alternative, AV root exclusions, order lemma and §5
sign certificate, every admissible torsion point `x ∉ U` has `A(x) < 0`,
and every translation-bounded unit-gap counting measure on a translate of `Λ = D/√8` is a
translate of `4P/√8` (hence rigidly isometric to `D₄`). -/
theorem theorem1
    (hAR_obs : AR_ObstructionOfNonCheckerboard)
    (hAVr : AV_RootPhaseExclusions)
    (hOrd : OrderLemmaStmt)
    (hSec5 : Section5FinalCheck) : Theorem1Stmt := by
  have htorsion : ∀ (x : E4) (n : ℕ), Admissible x n → ¬ InU x → PrimAvg x n < 0 := by
    intro x n hadm hnotU
    by_contra hge
    push Not at hge
    have hobs : Obstruction x n := ⟨hadm, hnotU, hge⟩
    have hord := hOrd x n hobs
    have hqual : Sec5OrderQualifies n := by
      refine ⟨hord.2.2.2.2.2.1, hord.2.2.2.2.2.2, hord.1, ?_, hord.2.1, ?_, hord.2.2.2.1⟩
      · -- m < 440 in all cases
        by_cases hem : largePrimes n = ∅
        · exact hord.2.2.2.2.1 hem
        · obtain ⟨p, hp⟩ := Finset.ne_empty_iff_nonempty.mp hem
          have hp5 : 5 ≤ p := (Finset.mem_filter.mp hp).2
          have hmp := hord.2.1 p hp
          nlinarith
      · intro p hp q hq hpq
        have := hord.2.2.1 p hp q hq hpq; omega
    obtain ⟨x', b, a, havg, hper, hdiv, hsurv, hx'⟩ :=
      exists_canonical_sec5_tuple hobs (hAVr x n hobs) hqual
    have hnum_neg : sec5Numerator n a < 0 := hSec5 n b a hqual hdiv hsurv
    have hid := sec5_numerator_eq_primAvg hadm.1 a hx' hper
    have hpos_fac : (0 : ℝ) < (1024000000 : ℝ) * (Nat.totient (2 * n) : ℝ) := by
      have : 0 < Nat.totient (2 * n) := Nat.totient_pos.mpr (Nat.mul_pos (by decide) hadm.2.1.1)
      positivity
    have hnumR : (sec5Numerator n a : ℝ) < 0 := by exact_mod_cast hnum_neg
    have hnonneg := mul_nonneg hpos_fac.le (show 0 ≤ PrimAvg x' n by rwa [havg])
    rw [hid] at hnonneg
    exact hnumR.not_ge hnonneg
  refine ⟨htorsion, fun X htb hgap hon => ?_⟩
  have htrans : X.IsFourPScaledTranslate := by
    by_contra hnot
    obtain ⟨x, n, hobs, _⟩ := hAR_obs X htb hgap hon hnot
    linarith [htorsion x n hobs.1 hobs.2.1, hobs.2.2]
  exact ⟨htrans, rigid_of_isFourPScaledTranslate htrans⟩


end AllOrdersGap.Sec5Theorem1
