-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HalfIntegralGap.Statements
public import HalfIntegralGap.LatticeCommon
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Section 4 (Part 2): One Triangular Torus and Exclusion of Covolume Three

Proves:
1. Triangular torus estimates (`qTri`, `QTriLe`, `QTriLt`, `tri_torus_half_le`,
   `tri_torus_no_half_min`, `tri_torus_no_half_avg`) — also exported for §5 (`p = 5`).
2. Root-lattice rounding (`root_unbiased_round`) and primitivity (`root_lattice_primitive`)
   derived internally from `AK_RootLatticeStructure` — also exported for §5 (`p = 5`).
3. `sec4_covol3_lattice`: Any even integral rank-4 lattice `M` of covolume `3` (`det G = 9`)
   admits a basis with Gram matrix `A₂ ⊕ A₂`.
4. `sec4_covol3_excluded`: Excludes covolume `3` at the unit Fourier gap using
   `AQ_FiniteAlphabetSpectrum` and `PrimeDenomLemmaStmt`.
-/

@[expose] public section
noncomputable section

namespace HalfIntegralGap.Sec4Covol3

open Real HalfIntegralGap.LatticeCommon
open scoped InnerProductSpace Matrix Classical ContDiff

/-- The triangular quadratic form `q(t, s) = t² - t s + s² = (t - s/2)² + 3 s² / 4`. -/
def qTri (t s : ℝ) : ℝ := t ^ 2 - t * s + s ^ 2

/-- `Q(t, s) ≤ c`: some integer shift `(i, j) ∈ ℤ²` achieves `q(t - i, s - j) ≤ c`. -/
def QTriLe (t s c : ℝ) : Prop := ∃ i j : ℤ, qTri (t - (i : ℝ)) (s - (j : ℝ)) ≤ c

/-- `Q(t, s) < c`: some integer shift `(i, j) ∈ ℤ²` achieves `q(t - i, s - j) < c`. -/
def QTriLt (t s c : ℝ) : Prop := ∃ i j : ℤ, qTri (t - (i : ℝ)) (s - (j : ℝ)) < c

/-- `Q(t, s) ≥ c`: every integer shift `(i, j) ∈ ℤ²` satisfies `c ≤ q(t - i, s - j)`. -/
def QTriGe (t s c : ℝ) : Prop := ∀ i j : ℤ, c ≤ qTri (t - (i : ℝ)) (s - (j : ℝ))

/-- `(t, s)` has a half modulo `1` if one of `t, s, t - s` equals `1/2` modulo `1`. -/
def TriHasHalf (t s : ℝ) : Prop :=
  HasScalarOrder t 2 ∨ HasScalarOrder s 2 ∨ HasScalarOrder (t - s) 2

/-- `(t, s)` is dyadic if its order modulo `ℤ²` is a power of `2` (allowing `1`). -/
def TriDyadic (t s : ℝ) : Prop :=
  ∃ a : ℕ, (∃ i : ℤ, ((2 ^ a : ℕ) : ℝ) * t = (i : ℝ)) ∧
           (∃ j : ℤ, ((2 ^ a : ℕ) : ℝ) * s = (j : ℝ))

/-! ## Part A: Symmetries and Estimates on One Triangular Torus -/

private lemma qTri_sq (t s : ℝ) : qTri t s = (t - s / 2) ^ 2 + 3 * s ^ 2 / 4 := by
  unfold qTri; ring

private lemma qTri_swap (t s : ℝ) : qTri s t = qTri t s := by
  unfold qTri; ring

private lemma qTri_shear (t s : ℝ) : qTri t (t - s) = qTri t s := by
  unfold qTri; ring

private lemma QTriLe_swap {t s c : ℝ} (h : QTriLe s t c) : QTriLe t s c := by
  obtain ⟨j, i, hij⟩ := h; exact ⟨i, j, by rw [qTri_swap]; exact hij⟩

private lemma QTriLe_shear {t s c : ℝ} (h : QTriLe t (t - s) c) : QTriLe t s c := by
  obtain ⟨i, j, hij⟩ := h
  refine ⟨i, i - j, ?_⟩
  have heq : qTri (t - (i : ℝ)) (s - ((i - j : ℤ) : ℝ)) =
      qTri (t - (i : ℝ)) ((t - s) - (j : ℝ)) := by
    unfold qTri; push_cast; ring
  rw [heq]; exact hij

private lemma QTriLt_swap {t s c : ℝ} (h : QTriLt s t c) : QTriLt t s c := by
  obtain ⟨j, i, hij⟩ := h; exact ⟨i, j, by rw [qTri_swap]; exact hij⟩

private lemma QTriLt_shear {t s c : ℝ} (h : QTriLt t (t - s) c) : QTriLt t s c := by
  obtain ⟨i, j, hij⟩ := h
  refine ⟨i, i - j, ?_⟩
  have heq : qTri (t - (i : ℝ)) (s - ((i - j : ℤ) : ℝ)) =
      qTri (t - (i : ℝ)) ((t - s) - (j : ℝ)) := by
    unfold qTri; push_cast; ring
  rw [heq]; exact hij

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

/-- **§4 Triangular torus (half case):** If `(t, s)` has a half, every odd multiple
`(k t, k s)` has `Q(k t, k s) ≤ 1/4`. -/
theorem tri_torus_half_le (t s : ℝ) (h : TriHasHalf t s) (k : ℕ) (hk : Odd k) :
    QTriLe ((k : ℝ) * t) ((k : ℝ) * s) (1 / 4) := by
  have hbase : ∀ t' s' : ℝ, HasScalarOrder s' 2 → QTriLe t' s' (1 / 4) := by
    intro t' s' hs'
    obtain ⟨m, rfl⟩ := (hasScalarOrder_two_iff s').mp hs'
    let i : ℤ := round t'
    have hfrac : |t' - (i : ℝ)| ≤ 1 / 2 := by
      simpa [i, abs_sub_comm] using abs_sub_round t'
    by_cases hpos : 0 ≤ t' - (i : ℝ)
    · -- Choose s' - m = +1/2, so s'/2 = 1/4 and |(t' - i) - 1/4| ≤ 1/4
      refine ⟨i, m, ?_⟩
      rw [qTri_sq]
      have hsub : ((m : ℝ) + 1 / 2) - (m : ℝ) = 1 / 2 := by ring
      rw [hsub]
      have hle : t' - (i : ℝ) ≤ 1 / 2 := (abs_le.mp hfrac).2
      nlinarith
    · -- Choose s' - (m + 1) = -1/2, so s'/2 = -1/4 and |(t' - i) + 1/4| ≤ 1/4
      refine ⟨i, m + 1, ?_⟩
      rw [qTri_sq]
      have hsub : ((m : ℝ) + 1 / 2) - ((m + 1 : ℤ) : ℝ) = -1 / 2 := by push_cast; ring
      rw [hsub]
      have hge : -(1 / 2 : ℝ) ≤ t' - (i : ℝ) := (abs_le.mp hfrac).1
      nlinarith
  have hodd_half : ∀ θ : ℝ, HasScalarOrder θ 2 → HasScalarOrder ((k : ℝ) * θ) 2 := by
    intro θ hθ
    obtain ⟨m, rfl⟩ := (hasScalarOrder_two_iff θ).mp hθ
    obtain ⟨r, rfl⟩ := hk
    rw [hasScalarOrder_two_iff]
    exact ⟨(2 * r + 1) * m + r, by push_cast; ring⟩
  rcases h with ht | hs | hts
  · exact QTriLe_swap (hbase _ _ (hodd_half t ht))
  · exact hbase _ _ (hodd_half s hs)
  · have hmul : (k : ℝ) * t - (k : ℝ) * s = (k : ℝ) * (t - s) := by ring
    exact QTriLe_shear (by rw [hmul]; exact hbase _ _ (hodd_half (t - s) hts))

/-- Helper: every real number has distance `≤ 1/2` from an integer. -/
private lemma exists_int_dist_le_half (x : ℝ) : ∃ i : ℤ, |x - (i : ℝ)| ≤ 1 / 2 :=
  ⟨round x, by simpa [abs_sub_comm] using abs_sub_round x⟩

/-- Helper: an integer coprime to `M` is a unit in `ZMod M`. -/
private lemma isUnit_intCast_zmod_of_coprime {M : ℕ} [NeZero M] {A : ℤ}
    (h : Nat.Coprime A.natAbs M) : IsUnit (A : ZMod M) := by
  have hnat : IsUnit ((A.natAbs : ℕ) : ZMod M) := (ZMod.isUnit_iff_coprime A.natAbs M).mpr h
  rcases Int.natAbs_eq A with hA | hA
  · rw [hA, Int.cast_natCast]; exact hnat
  · have hA' : A = -((A.natAbs : ℕ) : ℤ) := by omega
    rw [hA', Int.cast_neg, Int.cast_natCast]; exact hnat.neg

/-- **§4 Triangular torus (non-half minimum):** If `(t, s)` is dyadic and has no half,
some odd multiple `(k t, k s)` has `Q(k t, k s) < 1/8` (in fact `≤ 7/64`). -/
theorem tri_torus_no_half_min (t s : ℝ) (hd : TriDyadic t s) (hn : ¬ TriHasHalf t s) :
    ∃ k : ℕ, Odd k ∧ QTriLt ((k : ℝ) * t) ((k : ℝ) * s) (1 / 8) := by
  -- Helper: assuming t = A / 2^a (A odd, a ≥ 2) and s = B / 2^b (b < a, b = 0 or b ≥ 2, B odd if b ≥ 2)
  have hcore : ∀ (t' s' : ℝ) (a : ℕ) (A : ℤ) (b : ℕ) (B : ℤ),
      2 ≤ a → Odd A → t' = (A : ℝ) / ((2 ^ a : ℕ) : ℝ) →
      b < a → (b = 0 ∨ (2 ≤ b ∧ Odd B)) → s' = (B : ℝ) / ((2 ^ b : ℕ) : ℝ) →
      ∃ k : ℕ, Odd k ∧ QTriLt ((k : ℝ) * t') ((k : ℝ) * s') (1 / 8) := by
    intro t' s' a A b B ha hA ht' hba hb hs'
    rcases hb with rfl | ⟨hb2, hB⟩
    · -- b = 0: s' = B ∈ ℤ! A is odd, so A is invertible mod 2^a; find odd k with k * A ≡ 1 (mod 2^a)!
      have hcop : Nat.Coprime A.natAbs (2 ^ a) := by
        apply Nat.Coprime.pow_right
        exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by obtain ⟨r, hr⟩ := hA; omega))
      have hex_k : ∃ k : ℕ, Odd k ∧ ∃ i : ℤ, |(k : ℝ) * t' - (i : ℝ)| ≤ 1 / 4 := by
        let M : ℕ := 2 ^ a
        have hM_pos : 0 < M := by positivity
        have : NeZero M := ⟨hM_pos.ne'⟩
        have hunit : IsUnit ((A : ZMod M)) := isUnit_intCast_zmod_of_coprime hcop
        let k : ℕ := (hunit.unit⁻¹ : (ZMod M)ˣ).val.val
        have hk_mul : (k : ZMod M) * (A : ZMod M) = 1 := by
          have h1 : ((hunit.unit⁻¹ : (ZMod M)ˣ) : ZMod M) * ((hunit.unit : (ZMod M)ˣ) : ZMod M) = 1 := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          have h2 : (k : ZMod M) = ((hunit.unit⁻¹ : (ZMod M)ˣ) : ZMod M) := ZMod.natCast_zmod_val _
          rw [h2, hunit.unit_spec] at *; exact h1
        have hk_odd : Odd k := by
          by_contra hnot
          obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hnot
          have hdvd : (M : ℤ) ∣ (k : ℤ) * A - 1 := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast; rw [hk_mul, sub_self]
          have h2M : (2 : ℤ) ∣ (M : ℤ) := by
            have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
            exact_mod_cast this
          have h2d := dvd_trans h2M hdvd
          have h2k : (2 : ℤ) ∣ (k : ℤ) * A := ⟨(r : ℤ) * A, by push_cast [hr]; ring⟩
          have : (2 : ℤ) ∣ 1 := by
            have := dvd_sub h2k h2d; simp at this
          omega
        have hdvd : (M : ℤ) ∣ (k : ℤ) * A - 1 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [hk_mul, sub_self]
        obtain ⟨i, hi⟩ := hdvd
        refine ⟨k, hk_odd, i, ?_⟩
        rw [ht']
        have hM4 : (4 : ℝ) ≤ (M : ℝ) := by
          have : 4 ≤ 2 ^ a := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
          exact_mod_cast this
        have hdiff : (k : ℝ) * ((A : ℝ) / (M : ℝ)) - (i : ℝ) = 1 / (M : ℝ) := by
          have hiR : (k : ℝ) * (A : ℝ) - 1 = (M : ℝ) * (i : ℝ) := by exact_mod_cast hi
          have hMne : (M : ℝ) ≠ 0 := by positivity
          field_simp [hMne]; linarith
        rw [hdiff, abs_of_pos (by positivity)]
        exact one_div_le_one_div_of_le (by norm_num) hM4
      obtain ⟨k, hk, i, hi⟩ := hex_k
      refine ⟨k, hk, i, (k : ℤ) * B, ?_⟩
      rw [qTri_sq, hs', pow_zero, Nat.cast_one, div_one]
      have hs0 : (k : ℝ) * (B : ℝ) - (((k : ℤ) * B : ℤ) : ℝ) = 0 := by push_cast; ring
      rw [hs0]; nlinarith [sq_abs ((k : ℝ) * t' - (i : ℝ)), abs_nonneg ((k : ℝ) * t' - (i : ℝ))]
    · -- b ≥ 2, B odd, a ≥ b + 1:
      let Mb : ℕ := 2 ^ b
      have hMb_pos : 0 < Mb := by positivity
      have : NeZero Mb := ⟨hMb_pos.ne'⟩
      have hcopB : Nat.Coprime B.natAbs Mb := by
        apply Nat.Coprime.pow_right
        exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by obtain ⟨r, hr⟩ := hB; omega))
      have hunitB : IsUnit (B : ZMod Mb) := isUnit_intCast_zmod_of_coprime hcopB
      let k₀ : ℕ := (hunitB.unit⁻¹ : (ZMod Mb)ˣ).val.val
      have hk0_mul : (k₀ : ZMod Mb) * (B : ZMod Mb) = 1 := by
        have h1 : ((hunitB.unit⁻¹ : (ZMod Mb)ˣ) : ZMod Mb) * ((hunitB.unit : (ZMod Mb)ˣ) : ZMod Mb) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        have h2 : (k₀ : ZMod Mb) = ((hunitB.unit⁻¹ : (ZMod Mb)ˣ) : ZMod Mb) := ZMod.natCast_zmod_val _
        rw [h2, hunitB.unit_spec] at *; exact h1
      have hk0_odd : Odd k₀ := by
        by_contra hnot
        obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hnot
        have hdvd : (Mb : ℤ) ∣ (k₀ : ℤ) * B - 1 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hk0_mul, sub_self]
        have h2Mb : (2 : ℤ) ∣ (Mb : ℤ) := by exact_mod_cast dvd_pow_self 2 (by omega : b ≠ 0)
        have h2d := dvd_trans h2Mb hdvd
        have h2k : (2 : ℤ) ∣ (k₀ : ℤ) * B := ⟨(r : ℤ) * B, by push_cast [hr]; ring⟩
        have : (2 : ℤ) ∣ 1 := by have := dvd_sub h2k h2d; simp at this
        omega
      have hdvdB : (Mb : ℤ) ∣ (k₀ : ℤ) * B - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hk0_mul, sub_self]
      obtain ⟨j₀, hj₀⟩ := hdvdB
      let shift : ℕ := 2 ^ (a - 1)
      have hshift_even : Even shift := by
        have : 1 ≤ a - 1 := by omega
        exact ⟨2 ^ (a - 2), by dsimp only [shift]; rw [← two_mul, ← pow_succ']; congr 1; omega⟩
      have hs_val : (k₀ : ℝ) * s' - (j₀ : ℝ) = 1 / (Mb : ℝ) := by
        rw [hs']
        have hjR : (k₀ : ℝ) * (B : ℝ) - 1 = (Mb : ℝ) * (j₀ : ℝ) := by exact_mod_cast hj₀
        have hMne : (Mb : ℝ) ≠ 0 := by positivity
        change (k₀ : ℝ) * ((B : ℝ) / (Mb : ℝ)) - (j₀ : ℝ) = 1 / (Mb : ℝ)
        field_simp [hMne]; linarith
      have hMb4 : (4 : ℝ) ≤ (Mb : ℝ) := by
        have : 4 ≤ 2 ^ b := calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb2
        exact_mod_cast this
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
        have h2 : (1 / (Mb : ℝ)) ^ 2 ≤ 1 / 16 := by
          have hle : 1 / (Mb : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hMb4
          nlinarith [show (0 : ℝ) ≤ 1 / (Mb : ℝ) by positivity]
        linarith
      · push Not at hle4
        have hk1_odd : Odd (k₀ + shift) := hk0_odd.add_even hshift_even
        have hshift_s : ∃ m_s : ℤ, (shift : ℝ) * s' = (m_s : ℝ) := by
          refine ⟨((2 ^ (a - 1 - b) : ℕ) : ℤ) * B, ?_⟩
          rw [hs']; dsimp only [shift]
          have hpow : (2 ^ (a - 1) : ℕ) = 2 ^ (a - 1 - b) * 2 ^ b := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]; push_cast
          have hne : ((2 : ℝ) ^ b) ≠ 0 := by positivity
          field_simp [hne]
        obtain ⟨m_s, hm_s⟩ := hshift_s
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
          push_cast; linarith [hs_val, hm_s]
        have ht1 : ((k₀ + shift : ℕ) : ℝ) * t' - (i₁ : ℝ) - 1 / (Mb : ℝ) / 2 =
            (θ + (qA : ℝ) + 1 / 2) - (i₁ : ℝ) := by
          push_cast; dsimp only [θ]; rw [add_mul, hshift_t]; ring
        rw [hs1, ht1]
        have h1 : ((θ + (qA : ℝ) + 1 / 2) - (i₁ : ℝ)) ^ 2 ≤ 1 / 16 := by
          nlinarith [sq_abs ((θ + (qA : ℝ) + 1 / 2) - (i₁ : ℝ)),
            abs_nonneg ((θ + (qA : ℝ) + 1 / 2) - (i₁ : ℝ))]
        have h2 : (1 / (Mb : ℝ)) ^ 2 ≤ 1 / 16 := by
          have hle : 1 / (Mb : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hMb4
          nlinarith [show (0 : ℝ) ≤ 1 / (Mb : ℝ) by positivity]
        linarith
  -- Now reduce arbitrary dyadic (t, s) without a half to hcore!
  obtain ⟨N, ⟨iN, hiN⟩, ⟨jN, hjN⟩⟩ := hd
  -- Write t = A / 2^a, s = B / 2^b in lowest dyadic form (a = 0 or A odd; b = 0 or B odd)
  have hred : ∀ (x : ℝ) (M : ℕ) (m : ℤ), ((2 ^ M : ℕ) : ℝ) * x = (m : ℝ) →
      ∃ (e : ℕ) (c : ℤ), (e = 0 ∨ Odd c) ∧ x = (c : ℝ) / ((2 ^ e : ℕ) : ℝ) := by
    intro x M
    induction M with
    | zero => intro m hm; exact ⟨0, m, Or.inl rfl, by simpa using hm⟩
    | succ M ih =>
      intro m hm
      by_cases hodd : Odd m
      · refine ⟨M + 1, m, Or.inr hodd, ?_⟩
        have hpos : ((2 ^ (M + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        rw [eq_div_iff hpos, mul_comm]; exact hm
      · obtain ⟨m', rfl⟩ := Int.not_odd_iff_even.mp hodd
        apply ih m'
        have h2 : ((2 ^ (M + 1) : ℕ) : ℝ) = 2 * ((2 ^ M : ℕ) : ℝ) := by push_cast [pow_succ']; ring
        rw [h2] at hm; push_cast at hm ⊢; linarith
  obtain ⟨a, A, ha_odd, ht_eq⟩ := hred t N iN hiN
  obtain ⟨b, B, hb_odd, hs_eq⟩ := hred s N jN hjN
  -- Neither a nor b can be 1 (else HasScalarOrder 2, contradicting ¬ TriHasHalf)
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
    · -- Both t, s ∈ ℤ: Q(t, s) = 0 < 1/8!
      subst ha0 hb0
      refine ⟨1, odd_one, A, B, ?_⟩
      rw [ht_eq, hs_eq]; simp [qTri]
    · -- a = 0, b ≥ 2: swap t and s!
      have hb2 : 2 ≤ b := by omega
      have hB : Odd B := hb_odd.resolve_left hb0
      obtain ⟨k, hk, hlt⟩ := hcore s t b B 0 A hb2 hB hs_eq (by omega) (Or.inl rfl) (by simpa [ha0] using ht_eq)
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
      · -- a = b ≥ 2, both A and B odd, so A - B is even -> t - s has strictly smaller dyadic order c < a!
        have heq : a = b := by omega
        subst heq
        have hB : Odd B := hb_odd.resolve_left ha0
        have hev_diff : Even (A - B) := hA.sub_odd hB
        obtain ⟨D, hD⟩ := hev_diff
        have hts_eq : ((2 ^ (a - 1) : ℕ) : ℝ) * (t - s) = (D : ℝ) := by
          rw [ht_eq, hs_eq]
          have hpow : (2 ^ a : ℕ) = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
          rw [hpow]; push_cast
          have hne : ((2 : ℝ) ^ (a - 1)) ≠ 0 := by positivity
          have hAB : (A : ℝ) - (B : ℝ) = 2 * (D : ℝ) := by
            have : A - B = 2 * D := by omega
            exact_mod_cast this
          field_simp [hne]; linarith
        obtain ⟨c, C, hc_odd, hts_red⟩ := hred (t - s) (a - 1) D hts_eq
        have hc_ne1 : c ≠ 1 := by
          intro h1; subst h1
          rcases hc_odd with h0 | hodd
          · omega
          · apply hn; right; right; rw [hasScalarOrder_two_iff]
            obtain ⟨r, rfl⟩ := hodd; exact ⟨r, by rw [hts_red]; push_cast; ring⟩
        have hca : c < a := by
          -- Wait: hred produces c ≤ a - 1 < a! Let's make sure hred guarantees e ≤ M!
          -- Better: prove c ≤ a - 1 directly from hts_red and hts_eq!
          by_contra hge; push Not at hge
          -- If c ≥ a, then c ≥ 2, so C is odd, yet 2^{a-1} * (C / 2^c) = D ∈ ℤ -> C = 2^{c-(a-1)} * D is even!
          have hc0 : c ≠ 0 := by omega
          have hC : Odd C := hc_odd.resolve_left hc0
          have hpow : (2 ^ c : ℕ) = 2 ^ (a - 1) * 2 ^ (c - (a - 1)) := by
            rw [← pow_add]; congr 1; omega
          rw [hts_red, hpow] at hts_eq
          have hne1 : ((2 ^ (a - 1) : ℕ) : ℝ) ≠ 0 := by positivity
          have hne2 : ((2 ^ (c - (a - 1)) : ℕ) : ℝ) ≠ 0 := by positivity
          have hCD : (C : ℝ) = ((2 ^ (c - (a - 1)) : ℕ) : ℝ) * (D : ℝ) := by
            push_cast at hts_eq ⊢; field_simp [hne1, hne2] at hts_eq; linarith
          have hCDZ : C = ((2 ^ (c - (a - 1)) : ℕ) : ℤ) * D := by exact_mod_cast hCD
          have h2pow : (2 : ℤ) ∣ ((2 ^ (c - (a - 1)) : ℕ) : ℤ) := by
            exact_mod_cast dvd_pow_self 2 (by omega : c - (a - 1) ≠ 0)
          have h2dvd : (2 : ℤ) ∣ C := hCDZ ▸ dvd_mul_of_dvd_left h2pow D
          obtain ⟨r, hr⟩ := hC; obtain ⟨q, hq⟩ := h2dvd; omega
        have hc_ok : c = 0 ∨ (2 ≤ c ∧ Odd C) := by
          by_cases hc0 : c = 0
          · exact Or.inl hc0
          · exact Or.inr ⟨by omega, hc_odd.resolve_left hc0⟩
        obtain ⟨k, hk, hlt⟩ := hcore t (t - s) a A c C ha2 hA ht_eq hca hc_ok hts_red
        have hmul : (k : ℝ) * (t - s) = (k : ℝ) * t - (k : ℝ) * s := by ring
        rw [hmul] at hlt
        exact ⟨k, hk, QTriLt_shear hlt⟩

/-- Squared distance from a real number to the nearest integer. -/
private noncomputable def minDistIntSq (x : ℝ) : ℝ := (x - (round x : ℝ)) ^ 2

private lemma minDistIntSq_le (x : ℝ) (i : ℤ) : minDistIntSq x ≤ (x - (i : ℝ)) ^ 2 := by
  unfold minDistIntSq
  have habs : |x - (round x : ℝ)| ≤ |x - (i : ℝ)| := by
    by_contra hlt; push Not at hlt
    have h1 : |x - (round x : ℝ)| ≤ 1 / 2 := by
      simpa [abs_sub_comm] using abs_sub_round x
    have h2 : |((i : ℝ) - (round x : ℝ))| < 1 := by
      have htri : |((i : ℝ) - (round x : ℝ))| ≤ |x - (i : ℝ)| + |x - (round x : ℝ)| := by
        have : (i : ℝ) - (round x : ℝ) = (x - (round x : ℝ)) - (x - (i : ℝ)) := by ring
        rw [this]
        have := abs_sub (x - (round x : ℝ)) (x - (i : ℝ))
        linarith
      linarith
    have h3l : -1 < i - round x := by exact_mod_cast (abs_lt.mp h2).1
    have h3r : i - round x < 1 := by exact_mod_cast (abs_lt.mp h2).2
    have heq : i = round x := by omega
    rw [heq] at hlt; exact lt_irrefl _ hlt
  have hsq : |x - (round x : ℝ)| ^ 2 ≤ |x - (i : ℝ)| ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 2
  simpa only [sq_abs] using hsq

private lemma minDistIntSq_add_int (x : ℝ) (m : ℤ) :
    minDistIntSq (x + (m : ℝ)) = minDistIntSq x := by
  unfold minDistIntSq
  rw [round_add_intCast]; push_cast; ring

private lemma minDistIntSq_eq_of_sub_int {x y : ℝ} (h : ∃ m : ℤ, x - y = (m : ℝ)) :
    minDistIntSq x = minDistIntSq y := by
  obtain ⟨m, hm⟩ := h
  have : x = y + (m : ℝ) := by linarith
  rw [this, minDistIntSq_add_int]

private lemma sum_odd_sq (n : ℕ) :
    ∑ j ∈ Finset.range n, ((2 * j + 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) * (4 * (n : ℝ) ^ 2 - 1) / 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_centered_step (L : ℕ) :
    ∑ m ∈ Finset.range L, (2 * (m : ℝ) - (L : ℝ)) = -(L : ℝ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ m ∈ Finset.range L, (2 * (m : ℝ) - ((L + 1 : ℕ) : ℝ)) =
        (∑ m ∈ Finset.range L, (2 * (m : ℝ) - (L : ℝ))) - (L : ℝ) := by
      have : ∑ m ∈ Finset.range L, (2 * (m : ℝ) - ((L + 1 : ℕ) : ℝ)) =
          ∑ m ∈ Finset.range L, ((2 * (m : ℝ) - (L : ℝ)) - 1) := by
        refine Finset.sum_congr rfl fun m _ => by push_cast; ring
      rw [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsplit, ih]; push_cast; ring

private lemma sum_centered_step_sq (L : ℕ) :
    ∑ m ∈ Finset.range L, (2 * (m : ℝ) - (L : ℝ)) ^ 2 = (L : ℝ) * ((L : ℝ) ^ 2 + 2) / 3 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ m ∈ Finset.range L, (2 * (m : ℝ) - ((L + 1 : ℕ) : ℝ)) ^ 2 =
        (∑ m ∈ Finset.range L, (2 * (m : ℝ) - (L : ℝ)) ^ 2) -
        2 * (∑ m ∈ Finset.range L, (2 * (m : ℝ) - (L : ℝ))) + (L : ℝ) := by
      have h1 : ∑ m ∈ Finset.range L, (2 * (m : ℝ) - ((L + 1 : ℕ) : ℝ)) ^ 2 =
          ∑ m ∈ Finset.range L, ((2 * (m : ℝ) - (L : ℝ)) ^ 2 - 2 * (2 * (m : ℝ) - (L : ℝ)) + 1) := by
        refine Finset.sum_congr rfl fun m _ => by push_cast; ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsplit, ih, sum_centered_step L]; push_cast; ring

/-- Mean squared distance to `ℤ` over `L = 2^e` (`e ≥ 1`) equally spaced points is `≤ 1 / 8`. -/
private lemma sum_equally_spaced_minDistIntSq (e : ℕ) (he : 1 ≤ e) (A : ℤ) (hA : Odd A) (c : ℝ) :
    ∑ m ∈ Finset.range (2 ^ e),
      minDistIntSq (c + ((m : ℝ) * (A : ℝ)) / ((2 ^ e : ℕ) : ℝ)) ≤ ((2 ^ e : ℕ) : ℝ) / 8 := by
  let L : ℕ := 2 ^ e
  have hL_pos : 0 < L := by positivity
  have hL2 : 2 ≤ L := calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hL_even : L = 2 * (L / 2) := by
    have : 2 ∣ L := dvd_pow_self 2 (by omega)
    omega
  have : NeZero L := ⟨hL_pos.ne'⟩
  let n₀ : ℤ := ⌊(L : ℝ) * c⌋
  let α : ℝ := Int.fract ((L : ℝ) * c) / (L : ℝ)
  have hα0 : 0 ≤ α := div_nonneg (Int.fract_nonneg _) (by positivity)
  have hα_lt : α ≤ 1 / (L : ℝ) := div_le_div_of_nonneg_right (Int.fract_lt_one _).le (by positivity)
  have hc_eq : c = (n₀ : ℝ) / (L : ℝ) + α := by
    dsimp only [n₀, α]
    have hLne : (L : ℝ) ≠ 0 := by positivity
    have hf := Int.floor_add_fract ((L : ℝ) * c)
    rw [mul_comm (L : ℝ) c] at hf
    field_simp [hLne]; linarith
  have hcop : Nat.Coprime A.natAbs L :=
    Nat.Coprime.pow_right e (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by obtain ⟨r, hr⟩ := hA; omega)))
  have hunit : IsUnit (A : ZMod L) := isUnit_intCast_zmod_of_coprime hcop
  let σ : ZMod L ≃ ZMod L := (Units.mulRight hunit.unit).trans (Equiv.addRight (n₀ : ZMod L))
  have hsum_zmod : ∑ m ∈ Finset.range L, minDistIntSq (c + ((m : ℝ) * (A : ℝ)) / (L : ℝ)) =
      ∑ v ∈ Finset.range L, minDistIntSq (α + (v : ℝ) / (L : ℝ)) := by
    have h1 : ∑ m ∈ Finset.range L, minDistIntSq (c + ((m : ℝ) * (A : ℝ)) / (L : ℝ)) =
        ∑ u : ZMod L, minDistIntSq (c + ((u.val : ℝ) * (A : ℝ)) / (L : ℝ)) := by
      rw [← Finset.sum_coe_sort (Finset.range L)]
      refine Finset.sum_bij (fun (m : {x // x ∈ Finset.range L}) _ => (m.1 : ZMod L))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a _ b _ hab
        ext
        have ha : a.1 < L := Finset.mem_range.mp a.2
        have hb : b.1 < L := Finset.mem_range.mp b.2
        have := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
      · intro u _
        exact ⟨⟨u.val, Finset.mem_range.mpr (ZMod.val_lt u)⟩, Finset.mem_univ _, ZMod.natCast_zmod_val u⟩
      · intro m _
        have hm : m.1 < L := Finset.mem_range.mp m.2
        rw [ZMod.val_natCast_of_lt hm]
    have h2 : ∑ v ∈ Finset.range L, minDistIntSq (α + (v : ℝ) / (L : ℝ)) =
        ∑ w : ZMod L, minDistIntSq (α + (w.val : ℝ) / (L : ℝ)) := by
      rw [← Finset.sum_coe_sort (Finset.range L)]
      refine Finset.sum_bij (fun (m : {x // x ∈ Finset.range L}) _ => (m.1 : ZMod L))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a _ b _ hab
        ext
        have ha : a.1 < L := Finset.mem_range.mp a.2
        have hb : b.1 < L := Finset.mem_range.mp b.2
        have := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
      · intro u _
        exact ⟨⟨u.val, Finset.mem_range.mpr (ZMod.val_lt u)⟩, Finset.mem_univ _, ZMod.natCast_zmod_val u⟩
      · intro m _
        have hm : m.1 < L := Finset.mem_range.mp m.2
        rw [ZMod.val_natCast_of_lt hm]
    rw [h1, h2, ← Equiv.sum_comp σ (fun w : ZMod L => minDistIntSq (α + (w.val : ℝ) / (L : ℝ)))]
    refine Finset.sum_congr rfl fun u _ => ?_
    apply minDistIntSq_eq_of_sub_int
    have hσ_eq : ((σ u).val : ZMod L) = (u.val : ZMod L) * (A : ZMod L) + (n₀ : ZMod L) := by
      rw [ZMod.natCast_zmod_val]
      change u * (hunit.unit : ZMod L) + (n₀ : ZMod L) = _
      rw [hunit.unit_spec, ZMod.natCast_zmod_val]
    have hdvd : (L : ℤ) ∣ ((u.val : ℤ) * A + n₀ - ((σ u).val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [hσ_eq, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q, ?_⟩
    rw [hc_eq]
    have hqR : (u.val : ℝ) * (A : ℝ) + (n₀ : ℝ) - ((σ u).val : ℝ) = (L : ℝ) * (q : ℝ) := by
      exact_mod_cast hq
    have hLne : (L : ℝ) ≠ 0 := by positivity
    field_simp [hLne]; linarith
  rw [hsum_zmod]
  -- Bound each term by (α + v/L)^2 for v < L/2 and (α + v/L - 1)^2 for v ≥ L/2
  let H : ℕ := L / 2
  have hL_eq : L = H + H := by omega
  have hbound : ∑ v ∈ Finset.range L, minDistIntSq (α + (v : ℝ) / (L : ℝ)) ≤
      ∑ w ∈ Finset.range L, (α + (2 * (w : ℝ) - (L : ℝ)) / (2 * (L : ℝ))) ^ 2 := by
    have hsplit1 : ∑ v ∈ Finset.range L, minDistIntSq (α + (v : ℝ) / (L : ℝ)) =
        (∑ v ∈ Finset.range H, minDistIntSq (α + (v : ℝ) / (L : ℝ))) +
        (∑ v ∈ Finset.range H, minDistIntSq (α + ((H + v : ℕ) : ℝ) / (L : ℝ))) := by
      conv_lhs => arg 1; rw [hL_eq]
      exact Finset.sum_range_add _ H H
    have hsplit2 : ∑ w ∈ Finset.range L, (α + (2 * (w : ℝ) - (L : ℝ)) / (2 * (L : ℝ))) ^ 2 =
        (∑ v ∈ Finset.range H, (α + (2 * (v : ℝ) - (L : ℝ)) / (2 * (L : ℝ))) ^ 2) +
        (∑ v ∈ Finset.range H, (α + (2 * ((H + v : ℕ) : ℝ) - (L : ℝ)) / (2 * (L : ℝ))) ^ 2) := by
      conv_lhs => arg 1; rw [hL_eq]
      exact Finset.sum_range_add _ H H
    rw [hsplit1, hsplit2, add_comm (∑ v ∈ Finset.range H, (α + (2 * (v : ℝ) - (L : ℝ)) / (2 * (L : ℝ))) ^ 2)]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun v _ => ?_
      have h1 := minDistIntSq_le (α + (v : ℝ) / (L : ℝ)) 0
      have hLne : (L : ℝ) ≠ 0 := by positivity
      have hH_eq : (2 : ℝ) * (H : ℝ) = (L : ℝ) := by exact_mod_cast (by omega : 2 * H = L)
      have heq : α + (v : ℝ) / (L : ℝ) - ((0 : ℤ) : ℝ) =
          α + (2 * ((H + v : ℕ) : ℝ) - (L : ℝ)) / (2 * (L : ℝ)) := by
        push_cast; field_simp [hLne]; linarith
      rwa [heq] at h1
    · refine Finset.sum_le_sum fun v _ => ?_
      have h1 := minDistIntSq_le (α + ((H + v : ℕ) : ℝ) / (L : ℝ)) 1
      have hLne : (L : ℝ) ≠ 0 := by positivity
      have hH_eq : (2 : ℝ) * (H : ℝ) = (L : ℝ) := by exact_mod_cast (by omega : 2 * H = L)
      have heq : α + ((H + v : ℕ) : ℝ) / (L : ℝ) - ((1 : ℤ) : ℝ) =
          α + (2 * (v : ℝ) - (L : ℝ)) / (2 * (L : ℝ)) := by
        push_cast; field_simp [hLne]; linarith
      rwa [heq] at h1
  refine hbound.trans ?_
  have hexpand : ∑ w ∈ Finset.range L, (α + (2 * (w : ℝ) - (L : ℝ)) / (2 * (L : ℝ))) ^ 2 =
      (L : ℝ) * α ^ 2 + (α / (L : ℝ)) * (∑ w ∈ Finset.range L, (2 * (w : ℝ) - (L : ℝ))) +
      (1 / (4 * (L : ℝ) ^ 2)) * (∑ w ∈ Finset.range L, (2 * (w : ℝ) - (L : ℝ)) ^ 2) := by
    have h1 : ∑ w ∈ Finset.range L, (α + (2 * (w : ℝ) - (L : ℝ)) / (2 * (L : ℝ))) ^ 2 =
        ∑ w ∈ Finset.range L, (α ^ 2 + (α / (L : ℝ)) * (2 * (w : ℝ) - (L : ℝ)) +
          (1 / (4 * (L : ℝ) ^ 2)) * (2 * (w : ℝ) - (L : ℝ)) ^ 2) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      have hLne : (L : ℝ) ≠ 0 := by positivity
      field_simp [hLne]; ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hexpand, sum_centered_step L, sum_centered_step_sq L]
  have hLne : (L : ℝ) ≠ 0 := by positivity
  have hLR : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
  have hquad : (L : ℝ) * α ^ 2 + (α / (L : ℝ)) * -(L : ℝ) = (L : ℝ) * α * (α - 1 / (L : ℝ)) := by
    field_simp [hLne]; ring
  have hquad_le : (L : ℝ) * α * (α - 1 / (L : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) hα0) (sub_nonpos.mpr hα_lt)
  have hmain : (1 / (4 * (L : ℝ) ^ 2)) * ((L : ℝ) * ((L : ℝ) ^ 2 + 2) / 3) ≤ (L : ℝ) / 8 := by
    rw [show (1 / (4 * (L : ℝ) ^ 2)) * ((L : ℝ) * ((L : ℝ) ^ 2 + 2) / 3) =
      ((L : ℝ) ^ 2 + 2) / (12 * (L : ℝ)) by field_simp [hLne]; ring]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- Mean squared distance to `ℤ` over primitive odd residues mod `2^b` (`b ≥ 2`) is strictly `< 1 / 12`. -/
private lemma sum_odd_residues_minDistIntSq (b : ℕ) (hb : 2 ≤ b) (B : ℤ) (hB : Odd B) :
    ∑ r ∈ Finset.range (2 ^ (b - 1)),
      minDistIntSq (((2 * r + 1 : ℕ) : ℝ) * (B : ℝ) / ((2 ^ b : ℕ) : ℝ)) <
      ((2 ^ (b - 1) : ℕ) : ℝ) / 12 := by
  let M : ℕ := 2 ^ b
  let H : ℕ := 2 ^ (b - 1)
  let Q : ℕ := 2 ^ (b - 2)
  have hM_pos : 0 < M := by positivity
  have hH_eq : H = 2 * Q := by dsimp only [H, Q]; rw [← pow_succ']; congr 1; omega
  have hM_eq : M = 2 * H := by dsimp only [M, H]; rw [← pow_succ']; congr 1; omega
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hcop : Nat.Coprime B.natAbs M :=
    Nat.Coprime.pow_right b (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by obtain ⟨r, hr⟩ := hB; omega)))
  have hunit : IsUnit (B : ZMod M) := isUnit_intCast_zmod_of_coprime hcop
  have hB_inv : (B : ZMod M) * ((hunit.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
    have : ((hunit.unit : (ZMod M)ˣ) : ZMod M) * ((hunit.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rwa [hunit.unit_spec] at this
  have hinv_B : ((hunit.unit⁻¹ : (ZMod M)ˣ) : ZMod M) * (B : ZMod M) = 1 := by
    have : ((hunit.unit⁻¹ : (ZMod M)ˣ) : ZMod M) * ((hunit.unit : (ZMod M)ˣ) : ZMod M) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rwa [hunit.unit_spec] at this
  -- Bijection on Finset.range H via multiplication by B on odd residues mod M
  have hbij : ∑ r ∈ Finset.range H, minDistIntSq (((2 * r + 1 : ℕ) : ℝ) * (B : ℝ) / (M : ℝ)) =
      ∑ r ∈ Finset.range H, minDistIntSq (((2 * r + 1 : ℕ) : ℝ) / (M : ℝ)) := by
    let f : ℕ → ℕ := fun r => ((((2 * r + 1 : ℕ) : ZMod M) * (B : ZMod M)).val) / 2
    have hf_odd : ∀ r, Odd ((((2 * r + 1 : ℕ) : ZMod M) * (B : ZMod M)).val) := fun r => by
      by_contra hnot
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnot
      have h2M : (2 : ℤ) ∣ (M : ℤ) := by exact_mod_cast dvd_pow_self 2 (by omega : b ≠ 0)
      have hdvd : (M : ℤ) ∣ ((2 * r + 1 : ℕ) : ℤ) * B - (((((2 * r + 1 : ℕ) : ZMod M) * (B : ZMod M)).val : ℕ) : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val, sub_self]
      have h2d := dvd_trans h2M hdvd
      obtain ⟨qB, hqB⟩ := hB
      have hodd_prod : Odd (((2 * r + 1 : ℕ) : ℤ) * B) := by
        refine ⟨2 * (r : ℤ) * qB + (r : ℤ) + qB, ?_⟩; push_cast [hqB]; ring
      obtain ⟨m, hm⟩ := h2d
      obtain ⟨t, ht⟩ := hodd_prod
      omega
    have hf_val : ∀ r, 2 * f r + 1 = ((((2 * r + 1 : ℕ) : ZMod M) * (B : ZMod M)).val) := fun r => by
      obtain ⟨t, ht⟩ := hf_odd r; dsimp only [f]; omega
    refine Finset.sum_bij (fun r _ => f r) ?_ ?_ ?_ ?_
    · intro r _
      rw [Finset.mem_range]
      have hlt : ((((2 * r + 1 : ℕ) : ZMod M) * (B : ZMod M)).val) < M := ZMod.val_lt _
      have hv := hf_val r
      omega
    · intro r₁ hr₁ r₂ hr₂ heq
      have hval_eq : ((((2 * r₁ + 1 : ℕ) : ZMod M) * (B : ZMod M)).val) =
          ((((2 * r₂ + 1 : ℕ) : ZMod M) * (B : ZMod M)).val) := by
        rw [← hf_val r₁, ← hf_val r₂, heq]
      have hz_eq : ((2 * r₁ + 1 : ℕ) : ZMod M) * (B : ZMod M) =
          ((2 * r₂ + 1 : ℕ) : ZMod M) * (B : ZMod M) := ZMod.val_injective M hval_eq
      have h1 : ((2 * r₁ + 1 : ℕ) : ZMod M) = ((2 * r₂ + 1 : ℕ) : ZMod M) := by
        have := congrArg (· * ((hunit.unit⁻¹ : (ZMod M)ˣ) : ZMod M)) hz_eq
        simpa only [mul_assoc, hB_inv, mul_one] using this
      have hlt1 : 2 * r₁ + 1 < M := by have := Finset.mem_range.mp hr₁; omega
      have hlt2 : 2 * r₂ + 1 < M := by have := Finset.mem_range.mp hr₂; omega
      have h2 := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at h2
      omega
    · intro y hy
      have hlt : 2 * y + 1 < M := by have := Finset.mem_range.mp hy; omega
      let z : ZMod M := ((2 * y + 1 : ℕ) : ZMod M) * ((hunit.unit⁻¹ : (ZMod M)ˣ) : ZMod M)
      have hmul : z * (B : ZMod M) = ((2 * y + 1 : ℕ) : ZMod M) := by
        dsimp only [z]; rw [mul_assoc, hinv_B, mul_one]
      have hz_odd : Odd z.val := by
        by_contra hnot
        obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnot
        have hdvd : (M : ℤ) ∣ (z.val : ℤ) * B - ((2 * y + 1 : ℕ) : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have h1 : (((z.val : ℤ) * B - ((2 * y + 1 : ℕ) : ℤ) : ℤ) : ZMod M) =
              (z.val : ZMod M) * (B : ZMod M) - ((2 * y + 1 : ℕ) : ZMod M) := by
            simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
          rw [h1, ZMod.natCast_zmod_val, hmul, sub_self]
        have h2M : (2 : ℤ) ∣ (M : ℤ) := by exact_mod_cast dvd_pow_self 2 (by omega : b ≠ 0)
        obtain ⟨m, hm⟩ := dvd_trans h2M hdvd
        have h2z : (2 : ℤ) ∣ (z.val : ℤ) * B := ⟨(k : ℤ) * B, by push_cast [hk]; ring⟩
        obtain ⟨t, ht⟩ := h2z
        omega
      refine ⟨z.val / 2, Finset.mem_range.mpr (by have := ZMod.val_lt z; omega), ?_⟩
      have hzv : 2 * (z.val / 2) + 1 = z.val := by obtain ⟨t, ht⟩ := hz_odd; omega
      dsimp only [f]
      rw [hzv, ZMod.natCast_zmod_val, hmul, ZMod.val_natCast_of_lt hlt]; omega
    · intro r _
      apply minDistIntSq_eq_of_sub_int
      have hdvd : (M : ℤ) ∣ ((2 * r + 1 : ℕ) : ℤ) * B - ((2 * f r + 1 : ℕ) : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hf_val r]; push_cast; rw [ZMod.natCast_zmod_val, sub_self]
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      have hqR : ((2 * r + 1 : ℕ) : ℝ) * (B : ℝ) - ((2 * f r + 1 : ℕ) : ℝ) = (M : ℝ) * (q : ℝ) := by
        exact_mod_cast hq
      have hMne : (M : ℝ) ≠ 0 := by positivity
      field_simp [hMne]; linarith
  rw [hbij]
  -- Split range H = range (Q + Q) into j < Q and Q + j (reversed to Q - 1 - j)
  have hsplit : ∑ r ∈ Finset.range H, minDistIntSq (((2 * r + 1 : ℕ) : ℝ) / (M : ℝ)) =
      (∑ j ∈ Finset.range Q, minDistIntSq (((2 * j + 1 : ℕ) : ℝ) / (M : ℝ))) +
      (∑ j ∈ Finset.range Q, minDistIntSq (((2 * (Q + j) + 1 : ℕ) : ℝ) / (M : ℝ))) := by
    conv_lhs => rw [show H = Q + Q by omega, Finset.sum_range_add]
  rw [hsplit]
  have h1 : ∑ j ∈ Finset.range Q, minDistIntSq (((2 * j + 1 : ℕ) : ℝ) / (M : ℝ)) ≤
      ∑ j ∈ Finset.range Q, (((2 * j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2 :=
    Finset.sum_le_sum fun j _ => by simpa using minDistIntSq_le (((2 * j + 1 : ℕ) : ℝ) / (M : ℝ)) 0
  have h2 : ∑ j ∈ Finset.range Q, minDistIntSq (((2 * (Q + j) + 1 : ℕ) : ℝ) / (M : ℝ)) ≤
      ∑ j ∈ Finset.range Q, (((2 * j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2 := by
    have hrev : ∑ j ∈ Finset.range Q, minDistIntSq (((2 * (Q + j) + 1 : ℕ) : ℝ) / (M : ℝ)) =
        ∑ j ∈ Finset.range Q, minDistIntSq (((2 * (Q + (Q - 1 - j)) + 1 : ℕ) : ℝ) / (M : ℝ)) := by
      refine Finset.sum_bij (fun j _ => Q - 1 - j)
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun a ha b hb hab => by
          have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
        (fun y hy => ⟨Q - 1 - y, Finset.mem_range.mpr (by have := Finset.mem_range.mp hy; omega),
          by have := Finset.mem_range.mp hy; omega⟩)
        (fun j hj => by
          have := Finset.mem_range.mp hj
          have : Q - 1 - (Q - 1 - j) = j := by omega
          rw [this])
    rw [hrev]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjQ : j < Q := Finset.mem_range.mp hj
    have hle := minDistIntSq_le (((2 * (Q + (Q - 1 - j)) + 1 : ℕ) : ℝ) / (M : ℝ)) 1
    have hM_4Q : M = 4 * Q := by omega
    have hnum : ((2 * (Q + (Q - 1 - j)) + 1 : ℕ) : ℝ) = (M : ℝ) - ((2 * j + 1 : ℕ) : ℝ) := by
      have : 2 * (Q + (Q - 1 - j)) + 1 + (2 * j + 1) = M := by omega
      have hR : ((2 * (Q + (Q - 1 - j)) + 1 : ℕ) : ℝ) + ((2 * j + 1 : ℕ) : ℝ) = (M : ℝ) := by
        exact_mod_cast this
      linarith
    have heq : (((2 * (Q + (Q - 1 - j)) + 1 : ℕ) : ℝ) / (M : ℝ) - ((1 : ℤ) : ℝ)) ^ 2 =
        (((2 * j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2 := by
      rw [hnum, Int.cast_one]
      have hMne : (M : ℝ) ≠ 0 := by positivity
      field_simp [hMne]; ring
    rwa [heq] at hle
  have hsum_val : 2 * (∑ j ∈ Finset.range Q, (((2 * j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2) =
      ((Q : ℝ) * (4 * (Q : ℝ) ^ 2 - 1) * 2) / (3 * (M : ℝ) ^ 2) := by
    have hdiv : ∑ j ∈ Finset.range Q, (((2 * j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2 =
        (∑ j ∈ Finset.range Q, ((2 * j + 1 : ℕ) : ℝ) ^ 2) / (M : ℝ) ^ 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hdiv, sum_odd_sq Q]; ring
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hM_4Q : (M : ℝ) = 4 * (Q : ℝ) := by exact_mod_cast (by omega : M = 4 * Q)
  have hH_2Q : (H : ℝ) = 2 * (Q : ℝ) := by exact_mod_cast hH_eq
  have hstrict : ((Q : ℝ) * (4 * (Q : ℝ) ^ 2 - 1) * 2) / (3 * (M : ℝ) ^ 2) < (H : ℝ) / 12 := by
    rw [hM_4Q, hH_2Q, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- **§4 Triangular torus (non-half mean):** If `2^N * t, 2^N * s ∈ ℤ` (`N ≥ 1`) and `(t, s)`
has no half, there exist upper bounds `f k` on `Q(k t, k s)` for odd `k` whose average over
all `2^{N-1}` odd residues mod `2^N` is strictly less than `3 / 16`. -/
theorem tri_torus_no_half_avg (N : ℕ) (hN : 1 ≤ N) (t s : ℝ)
    (ht : ∃ i : ℤ, ((2 ^ N : ℕ) : ℝ) * t = (i : ℝ))
    (hs : ∃ j : ℤ, ((2 ^ N : ℕ) : ℝ) * s = (j : ℝ))
    (hn : ¬ TriHasHalf t s) :
    ∃ f : ℕ → ℝ, (∀ k : ℕ, Odd k → QTriLe ((k : ℝ) * t) ((k : ℝ) * s) (f k)) ∧
      (∑ r ∈ Finset.range (2 ^ (N - 1)), f (2 * r + 1)) <
        (3 / 16 : ℝ) * ((2 ^ (N - 1) : ℕ) : ℝ) := by
  -- Helper: lowest dyadic form preserving exponent bound `e ≤ M`
  have hred : ∀ (x : ℝ) (M : ℕ) (m : ℤ), ((2 ^ M : ℕ) : ℝ) * x = (m : ℝ) →
      ∃ (e : ℕ) (c : ℤ), e ≤ M ∧ (e = 0 ∨ Odd c) ∧ x = (c : ℝ) / ((2 ^ e : ℕ) : ℝ) := by
    intro x M
    induction M with
    | zero => intro m hm; exact ⟨0, m, le_rfl, Or.inl rfl, by simpa using hm⟩
    | succ M ih =>
      intro m hm
      by_cases hodd : Odd m
      · refine ⟨M + 1, m, le_rfl, Or.inr hodd, ?_⟩
        have hpos : ((2 ^ (M + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        rw [eq_div_iff hpos, mul_comm]; exact hm
      · obtain ⟨m', rfl⟩ := Int.not_odd_iff_even.mp hodd
        obtain ⟨e, c, heM, he_odd, hx⟩ := ih m' (by
          have h2 : ((2 ^ (M + 1) : ℕ) : ℝ) = 2 * ((2 ^ M : ℕ) : ℝ) := by push_cast [pow_succ']; ring
          rw [h2] at hm; push_cast at hm ⊢; linarith)
        exact ⟨e, c, Nat.le_succ_of_le heM, he_odd, hx⟩
  -- Core case: `2 ≤ a ≤ N`, `A` odd, `b < a`, `b = 0 ∨ (2 ≤ b ∧ B odd)`
  have hcore : ∀ (t' s' : ℝ) (a : ℕ) (A : ℤ) (b : ℕ) (B : ℤ),
      2 ≤ a → a ≤ N → Odd A → t' = (A : ℝ) / ((2 ^ a : ℕ) : ℝ) →
      b < a → (b = 0 ∨ (2 ≤ b ∧ Odd B)) → s' = (B : ℝ) / ((2 ^ b : ℕ) : ℝ) →
      ∃ f : ℕ → ℝ, (∀ k : ℕ, Odd k → QTriLe ((k : ℝ) * t') ((k : ℝ) * s') (f k)) ∧
        (∑ r ∈ Finset.range (2 ^ (N - 1)), f (2 * r + 1)) <
          (3 / 16 : ℝ) * ((2 ^ (N - 1) : ℕ) : ℝ) := by
    intro t' s' a A b B ha haN hA ht' hba hb hs'
    let centerS : ℕ → ℝ := fun k => (k : ℝ) * s' - (round ((k : ℝ) * s') : ℝ)
    let f : ℕ → ℝ := fun k =>
      minDistIntSq ((k : ℝ) * t' - centerS k / 2) + (3 / 4 : ℝ) * (centerS k) ^ 2
    refine ⟨f, fun k _ => ?_, ?_⟩
    · refine ⟨round ((k : ℝ) * t' - centerS k / 2), round ((k : ℝ) * s'), ?_⟩
      dsimp only [f, minDistIntSq, centerS]
      rw [qTri_sq]; exact le_of_eq (by ring)
    · rw [show (∑ r ∈ Finset.range (2 ^ (N - 1)), f (2 * r + 1)) =
          (∑ r ∈ Finset.range (2 ^ (N - 1)),
            minDistIntSq (((2 * r + 1 : ℕ) : ℝ) * t' - centerS (2 * r + 1) / 2)) +
          (3 / 4 : ℝ) * (∑ r ∈ Finset.range (2 ^ (N - 1)), (centerS (2 * r + 1)) ^ 2) by
        dsimp only [f]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]]
      rcases hb with rfl | ⟨hb2, hB⟩
      · -- Case b = 0: centerS k = 0 for all k, and L = 2^(a-1) ≥ 2!
        have hcs0 : ∀ k : ℕ, centerS k = 0 := fun k => by
          dsimp only [centerS]
          rw [hs', pow_zero, Nat.cast_one, div_one]
          have : (k : ℝ) * (B : ℝ) = (((k : ℤ) * B : ℤ) : ℝ) := by push_cast; ring
          rw [this, round_intCast, sub_self]
        have hsum2 : ∑ r ∈ Finset.range (2 ^ (N - 1)), (centerS (2 * r + 1)) ^ 2 = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [hcs0]; norm_num
        -- Partition range (2^(N-1)) into 2^(N-a) blocks of size L = 2^(a-1)
        let L : ℕ := 2 ^ (a - 1)
        let Q : ℕ := 2 ^ (N - a)
        have hN_split : 2 ^ (N - 1) = Q * L := by
          dsimp only [Q, L]; rw [← pow_add]; congr 1; omega
        have hsum1 : ∑ r ∈ Finset.range (2 ^ (N - 1)),
            minDistIntSq (((2 * r + 1 : ℕ) : ℝ) * t' - centerS (2 * r + 1) / 2) ≤
            (1 / 8 : ℝ) * ((2 ^ (N - 1) : ℕ) : ℝ) := by
          have hpart : ∑ r ∈ Finset.range (2 ^ (N - 1)),
              minDistIntSq (((2 * r + 1 : ℕ) : ℝ) * t' - centerS (2 * r + 1) / 2) =
              ∑ q ∈ Finset.range Q, ∑ m ∈ Finset.range L,
                minDistIntSq (((2 * (q * L + m) + 1 : ℕ) : ℝ) * t') := by
            rw [hN_split, ← Finset.sum_product']
            refine Finset.sum_bij (fun r _ => (r / L, r % L))
              (fun r hr => Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by
                have := Finset.mem_range.mp hr; linarith)),
                Finset.mem_range.mpr (Nat.mod_lt r (by positivity))⟩)
              (fun r₁ _ r₂ _ heq => by
                have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
                dsimp only at h1 h2
                have d1 := Nat.div_add_mod r₁ L; have d2 := Nat.div_add_mod r₂ L
                rw [h1, h2] at d1; linarith)
              (fun p hp => by
                rcases Finset.mem_product.mp hp with ⟨hq, hm⟩
                have hq' := Finset.mem_range.mp hq; have hm' := Finset.mem_range.mp hm
                have hLpos : 0 < L := by positivity
                refine ⟨p.1 * L + p.2, Finset.mem_range.mpr (by nlinarith), ?_⟩
                ext
                · dsimp only; rw [mul_comm p.1 L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hm', add_zero]
                · dsimp only; rw [mul_comm p.1 L, Nat.mul_add_mod, Nat.mod_eq_of_lt hm'])
              (fun r _ => by
                rw [hcs0, zero_div, sub_zero]
                have := Nat.div_add_mod r L; rw [mul_comm L] at this; rw [this])
          rw [hpart]
          have hblk : ∀ q ∈ Finset.range Q,
              ∑ m ∈ Finset.range L, minDistIntSq (((2 * (q * L + m) + 1 : ℕ) : ℝ) * t') ≤
              (L : ℝ) / 8 := fun q _ => by
            have heq : ∑ m ∈ Finset.range L, minDistIntSq (((2 * (q * L + m) + 1 : ℕ) : ℝ) * t') =
                ∑ m ∈ Finset.range L,
                  minDistIntSq ((((2 * (q * L) + 1 : ℕ) : ℝ) * t') +
                    ((m : ℝ) * (A : ℝ)) / ((2 ^ (a - 1) : ℕ) : ℝ)) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              congr 1; rw [ht']
              have hpow : (2 ^ a : ℕ) = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
              rw [hpow]; push_cast
              have hne : ((2 : ℝ) ^ (a - 1)) ≠ 0 := by positivity
              field_simp [hne]; ring
            rw [heq]
            exact sum_equally_spaced_minDistIntSq (a - 1) (by omega) A hA _
          calc ∑ q ∈ Finset.range Q, ∑ m ∈ Finset.range L,
                minDistIntSq (((2 * (q * L + m) + 1 : ℕ) : ℝ) * t')
              ≤ ∑ _q ∈ Finset.range Q, ((L : ℝ) / 8) := Finset.sum_le_sum hblk
            _ = (Q : ℝ) * ((L : ℝ) / 8) := by simp
            _ = (1 / 8 : ℝ) * ((2 ^ (N - 1) : ℕ) : ℝ) := by
              rw [hN_split]; push_cast; ring
        have hposN : (0 : ℝ) < ((2 ^ (N - 1) : ℕ) : ℝ) := by positivity
        rw [hsum2, mul_zero, add_zero]; linarith
      · -- Case 2 ≤ b < a ≤ N, B odd:
        -- Term 1: group by r₀ < 2^(b-1), q < 2^(N-a), m < L = 2^(a-b)
        let L : ℕ := 2 ^ (a - b)
        let Hb : ℕ := 2 ^ (b - 1)
        let Qa : ℕ := 2 ^ (N - a)
        have hN_split1 : 2 ^ (N - 1) = (Qa * Hb) * L := by
          dsimp only [Qa, Hb, L]; rw [← pow_add, ← pow_add]; congr 1; omega
        have hsum1 : ∑ r ∈ Finset.range (2 ^ (N - 1)),
            minDistIntSq (((2 * r + 1 : ℕ) : ℝ) * t' - centerS (2 * r + 1) / 2) ≤
            (1 / 8 : ℝ) * ((2 ^ (N - 1) : ℕ) : ℝ) := by
          -- Map r < 2^(N-1) bijectively to ((r / (Hb * L), r % Hb), (r / Hb) % L)
          -- Equivalently r = (q * L + m) * Hb + r₀ = q * (Hb * L) + m * Hb + r₀!
          have hpart : ∑ r ∈ Finset.range (2 ^ (N - 1)),
              minDistIntSq (((2 * r + 1 : ℕ) : ℝ) * t' - centerS (2 * r + 1) / 2) =
              ∑ p ∈ Finset.range Qa ×ˢ Finset.range Hb,
                ∑ m ∈ Finset.range L,
                  minDistIntSq (((2 * ((p.1 * L + m) * Hb + p.2) + 1 : ℕ) : ℝ) * t' -
                    centerS (2 * ((p.1 * L + m) * Hb + p.2) + 1) / 2) := by
            rw [← Finset.sum_product']
            refine Finset.sum_bij (fun r _ => ((r / (Hb * L), r % Hb), (r / Hb) % L)) ?_ ?_ ?_ ?_
            · intro r hr
              have hr' : r < Qa * Hb * L := by rw [← hN_split1]; exact Finset.mem_range.mp hr
              have hHb_pos : 0 < Hb := by positivity
              have hL_pos : 0 < L := by positivity
              refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
                Finset.mem_range.mpr (Nat.mod_lt r hHb_pos)⟩,
                Finset.mem_range.mpr (Nat.mod_lt _ hL_pos)⟩
              exact Nat.div_lt_of_lt_mul (by linarith [mul_assoc Qa Hb L])
            · intro r₁ _ r₂ _ heq
              have hq := congrArg (fun x => x.1.1) heq
              have hr0 := congrArg (fun x => x.1.2) heq
              have hm := congrArg Prod.snd heq
              dsimp only at hq hr0 hm
              have hHb_pos : 0 < Hb := by positivity
              have hL_pos : 0 < L := by positivity
              have hdiv : r₁ / Hb = r₂ / Hb := by
                have e1 : (r₁ / Hb) / L = r₁ / (Hb * L) := Nat.div_div_eq_div_mul r₁ Hb L
                have e2 : (r₂ / Hb) / L = r₂ / (Hb * L) := Nat.div_div_eq_div_mul r₂ Hb L
                have d1 := Nat.div_add_mod (r₁ / Hb) L
                have d2 := Nat.div_add_mod (r₂ / Hb) L
                rw [e1, hq, ← e2, hm] at d1; linarith
              have d1 := Nat.div_add_mod r₁ Hb; have d2 := Nat.div_add_mod r₂ Hb
              rw [hdiv, hr0] at d1; linarith
            · intro p hp
              rcases Finset.mem_product.mp hp with ⟨hp1, hm⟩
              rcases Finset.mem_product.mp hp1 with ⟨hq, hr0⟩
              have hq' := Finset.mem_range.mp hq
              have hr0' := Finset.mem_range.mp hr0
              have hm' := Finset.mem_range.mp hm
              have hHb_pos : 0 < Hb := by positivity
              have hL_pos : 0 < L := by positivity
              let r := (p.1.1 * L + p.2) * Hb + p.1.2
              have hr_lt : r < 2 ^ (N - 1) := by
                rw [hN_split1]
                have h1 : p.1.1 * L + p.2 + 1 ≤ Qa * L := by nlinarith
                have h2 : (p.1.1 * L + p.2 + 1) * Hb ≤ Qa * L * Hb := Nat.mul_le_mul_right Hb h1
                have h3 : (p.1.1 * L + p.2) * Hb + p.1.2 < (p.1.1 * L + p.2 + 1) * Hb := by nlinarith
                have h4 : Qa * L * Hb = Qa * Hb * L := by ring
                omega
              refine ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
              have hr_div_Hb : r / Hb = p.1.1 * L + p.2 := by
                dsimp only [r]; rw [mul_comm _ Hb, Nat.mul_add_div hHb_pos, Nat.div_eq_of_lt hr0', add_zero]
              have hr_mod_Hb : r % Hb = p.1.2 := by
                dsimp only [r]; rw [mul_comm _ Hb, Nat.mul_add_mod, Nat.mod_eq_of_lt hr0']
              have hr_div_HbL : r / (Hb * L) = p.1.1 := by
                rw [← Nat.div_div_eq_div_mul, hr_div_Hb, mul_comm _ L, Nat.mul_add_div hL_pos,
                  Nat.div_eq_of_lt hm', add_zero]
              have hr_mod_L : (r / Hb) % L = p.2 := by
                rw [hr_div_Hb, mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hm']
              ext <;> simp [hr_div_HbL, hr_mod_Hb, hr_mod_L]
            · intro r _
              have hrec : (r / (Hb * L) * L + (r / Hb) % L) * Hb + r % Hb = r := by
                have e1 : (r / Hb) / L = r / (Hb * L) := Nat.div_div_eq_div_mul r Hb L
                have d1 := Nat.div_add_mod (r / Hb) L
                have d2 := Nat.div_add_mod r Hb
                rw [e1, mul_comm L] at d1
                rw [← d1, mul_comm Hb] at d2
                exact d2
              dsimp only; rw [hrec]
          rw [hpart]
          have hblk : ∀ p ∈ Finset.range Qa ×ˢ Finset.range Hb,
              ∑ m ∈ Finset.range L,
                minDistIntSq (((2 * ((p.1 * L + m) * Hb + p.2) + 1 : ℕ) : ℝ) * t' -
                  centerS (2 * ((p.1 * L + m) * Hb + p.2) + 1) / 2) ≤ (L : ℝ) / 8 := by
            intro p _
            let k₀ : ℕ := 2 * (p.1 * L * Hb + p.2) + 1
            have hcs_const : ∀ m : ℕ, centerS (2 * ((p.1 * L + m) * Hb + p.2) + 1) = centerS k₀ := fun m => by
              dsimp only [centerS]
              have hshift_s : ((2 * ((p.1 * L + m) * Hb + p.2) + 1 : ℕ) : ℝ) * s' =
                  (k₀ : ℝ) * s' + (((m : ℤ) * B : ℤ) : ℝ) := by
                rw [hs']
                have h2Hb : (2 * Hb : ℕ) = 2 ^ b := by dsimp only [Hb]; rw [← pow_succ']; congr 1; omega
                have hk_eq : 2 * ((p.1 * L + m) * Hb + p.2) + 1 = k₀ + m * (2 * Hb) := by
                  dsimp only [k₀]; ring
                rw [hk_eq, h2Hb]; push_cast
                have hne : ((2 : ℝ) ^ b) ≠ 0 := by positivity
                field_simp [hne]
              rw [hshift_s, round_add_intCast]; push_cast; ring
            have heq : ∑ m ∈ Finset.range L,
                minDistIntSq (((2 * ((p.1 * L + m) * Hb + p.2) + 1 : ℕ) : ℝ) * t' -
                  centerS (2 * ((p.1 * L + m) * Hb + p.2) + 1) / 2) =
                ∑ m ∈ Finset.range L,
                  minDistIntSq (((k₀ : ℝ) * t' - centerS k₀ / 2) +
                    ((m : ℝ) * (A : ℝ)) / ((2 ^ (a - b) : ℕ) : ℝ)) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [hcs_const m]; congr 1
              rw [ht']
              have h2Hb : (2 * Hb : ℕ) = 2 ^ b := by dsimp only [Hb]; rw [← pow_succ']; congr 1; omega
              have hk_eq : 2 * ((p.1 * L + m) * Hb + p.2) + 1 = k₀ + m * (2 * Hb) := by
                dsimp only [k₀]; ring
              have hpow : (2 ^ a : ℕ) = 2 ^ b * 2 ^ (a - b) := by rw [← pow_add]; congr 1; omega
              rw [hk_eq, h2Hb, hpow]; push_cast
              have hne1 : ((2 : ℝ) ^ b) ≠ 0 := by positivity
              have hne2 : ((2 : ℝ) ^ (a - b)) ≠ 0 := by positivity
              field_simp [hne1, hne2]; ring
            rw [heq]
            exact sum_equally_spaced_minDistIntSq (a - b) (by omega) A hA _
          calc ∑ p ∈ Finset.range Qa ×ˢ Finset.range Hb,
                ∑ m ∈ Finset.range L,
                  minDistIntSq (((2 * ((p.1 * L + m) * Hb + p.2) + 1 : ℕ) : ℝ) * t' -
                    centerS (2 * ((p.1 * L + m) * Hb + p.2) + 1) / 2)
              ≤ ∑ _p ∈ Finset.range Qa ×ˢ Finset.range Hb, ((L : ℝ) / 8) := Finset.sum_le_sum hblk
            _ = ((Qa * Hb : ℕ) : ℝ) * ((L : ℝ) / 8) := by
              rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range, nsmul_eq_mul]
            _ = (1 / 8 : ℝ) * ((2 ^ (N - 1) : ℕ) : ℝ) := by
              rw [hN_split1]; push_cast; ring
        -- Term 2: group by r = q * Hb + r₀ (q < 2^(N-b), r₀ < Hb = 2^(b-1))
        let Qb : ℕ := 2 ^ (N - b)
        have hN_split2 : 2 ^ (N - 1) = Qb * Hb := by
          dsimp only [Qb, Hb]; rw [← pow_add]; congr 1; omega
        have hsum2 : ∑ r ∈ Finset.range (2 ^ (N - 1)), (centerS (2 * r + 1)) ^ 2 <
            (1 / 12 : ℝ) * ((2 ^ (N - 1) : ℕ) : ℝ) := by
          have hpart : ∑ r ∈ Finset.range (2 ^ (N - 1)), (centerS (2 * r + 1)) ^ 2 =
              ∑ q ∈ Finset.range Qb, ∑ r₀ ∈ Finset.range Hb,
                minDistIntSq (((2 * r₀ + 1 : ℕ) : ℝ) * (B : ℝ) / ((2 ^ b : ℕ) : ℝ)) := by
            rw [hN_split2, ← Finset.sum_product']
            refine Finset.sum_bij (fun r _ => (r / Hb, r % Hb))
              (fun r hr => Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by
                have := Finset.mem_range.mp hr; linarith)),
                Finset.mem_range.mpr (Nat.mod_lt r (by positivity))⟩)
              (fun r₁ _ r₂ _ heq => by
                have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
                dsimp only at h1 h2
                have d1 := Nat.div_add_mod r₁ Hb; have d2 := Nat.div_add_mod r₂ Hb
                rw [h1, h2] at d1; linarith)
              (fun p hp => by
                rcases Finset.mem_product.mp hp with ⟨hq, hr0⟩
                have hq' := Finset.mem_range.mp hq; have hr0' := Finset.mem_range.mp hr0
                have hHb_pos : 0 < Hb := by positivity
                refine ⟨p.1 * Hb + p.2, Finset.mem_range.mpr (by nlinarith), ?_⟩
                ext
                · dsimp only; rw [mul_comm p.1 Hb, Nat.mul_add_div hHb_pos, Nat.div_eq_of_lt hr0', add_zero]
                · dsimp only; rw [mul_comm p.1 Hb, Nat.mul_add_mod, Nat.mod_eq_of_lt hr0'])
              (fun r _ => by
                dsimp only [centerS]
                change minDistIntSq (((2 * r + 1 : ℕ) : ℝ) * s') = _
                apply minDistIntSq_eq_of_sub_int
                let qr : ℕ := r / Hb
                refine ⟨(qr : ℤ) * B, ?_⟩
                rw [hs']
                have h2Hb : (2 * Hb : ℕ) = 2 ^ b := by dsimp only [Hb]; rw [← pow_succ']; congr 1; omega
                have hr_eq : 2 * r + 1 = (2 * (r % Hb) + 1) + qr * (2 * Hb) := by
                  have hdiv := Nat.div_add_mod r Hb
                  change Hb * qr + r % Hb = r at hdiv
                  linarith
                rw [hr_eq, h2Hb]; push_cast
                have hne : ((2 : ℝ) ^ b) ≠ 0 := by positivity
                field_simp [hne]; ring)
          rw [hpart, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hinner := sum_odd_residues_minDistIntSq b hb2 B hB
          have hQb_pos : (0 : ℝ) < (Qb : ℝ) := by positivity
          have hmul := mul_lt_mul_of_pos_left hinner hQb_pos
          have heq : (Qb : ℝ) * ((Hb : ℝ) / 12) = (1 / 12 : ℝ) * ((2 ^ (N - 1) : ℕ) : ℝ) := by
            rw [hN_split2]; push_cast; ring
          linarith
        linarith
  -- Now reduce arbitrary (t, s) with 2^N * t, 2^N * s ∈ ℤ to hcore!
  obtain ⟨iN, hiN⟩ := ht
  obtain ⟨jN, hjN⟩ := hs
  obtain ⟨a, A, haN, ha_odd, ht_eq⟩ := hred t N iN hiN
  obtain ⟨b, B, hbN, hb_odd, hs_eq⟩ := hred s N jN hjN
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
      refine ⟨fun _ => 0, fun k _ => ⟨(k : ℤ) * A, (k : ℤ) * B, ?_⟩, ?_⟩
      · rw [ht_eq, hs_eq]; simp [qTri]
      · simp only [Finset.sum_const_zero]; positivity
    · have hb2 : 2 ≤ b := by omega
      have hB : Odd B := hb_odd.resolve_left hb0
      obtain ⟨f, hf, hsum⟩ := hcore s t b B 0 A hb2 hbN hB hs_eq (by omega) (Or.inl rfl)
        (by simpa [ha0] using ht_eq)
      exact ⟨f, fun k hk => QTriLe_swap (hf k hk), hsum⟩
  · have ha2 : 2 ≤ a := by omega
    have hA : Odd A := ha_odd.resolve_left ha0
    by_cases hba : b < a
    · have hb_ok : b = 0 ∨ (2 ≤ b ∧ Odd B) := by
        by_cases hb0 : b = 0
        · exact Or.inl hb0
        · exact Or.inr ⟨by omega, hb_odd.resolve_left hb0⟩
      exact hcore t s a A b B ha2 haN hA ht_eq hba hb_ok hs_eq
    · by_cases hab : a < b
      · have hb2 : 2 ≤ b := by omega
        have hB : Odd B := hb_odd.resolve_left (by omega)
        obtain ⟨f, hf, hsum⟩ := hcore s t b B a A hb2 hbN hB hs_eq hab (Or.inr ⟨ha2, hA⟩) ht_eq
        exact ⟨f, fun k hk => QTriLe_swap (hf k hk), hsum⟩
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
        obtain ⟨c, C, hc_le, hc_odd, hts_red⟩ := hred (t - s) (a - 1) D hts_eq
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
        obtain ⟨f, hf, hsum⟩ := hcore t (t - s) a A c C ha2 haN hA ht_eq hca hc_ok hts_red
        refine ⟨f, fun k hk => ?_, hsum⟩
        have hmul : (k : ℝ) * (t - s) = (k : ℝ) * t - (k : ℝ) * s := by ring
        have hfk := hf k hk
        rw [hmul] at hfk
        exact QTriLe_shear hfk

/-! ## Part B: Internal Root-Lattice Rounding, Primitivity, and `d = 3 ⟹ A₂ ⊕ A₂` -/

/-- **Unbiased rounding in a root basis (§4):** For any `r` vectors of squared norm `2`
and any real linear combination `∑ a_j u_j`, there exist integers `c_j` with squared
rounding error `≤ r / 2`. Proved by 5-line induction on `r`! -/
theorem root_unbiased_round :
    ∀ (r : ℕ) (u : Fin r → E4), (∀ j : Fin r, ‖u j‖ ^ 2 = 2) →
      ∀ a : Fin r → ℝ, ∃ c : Fin r → ℤ,
        ‖(∑ j : Fin r, a j • u j) - (∑ j : Fin r, (c j : ℝ) • u j)‖ ^ 2 ≤ (r : ℝ) / 2 := by
  intro r
  induction r with
  | zero =>
    intro u _ a; exact ⟨Fin.elim0, by simp⟩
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
    -- Weighted average (1-p) ‖x + p v‖² + p ‖x - (1-p) v‖² = ‖x‖² + p(1-p) ‖v‖² ≤ (r+1)/2!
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
      have hgt : ((r + 1 : ℕ) : ℝ) / 2 < (1 - p) * ‖x + p • v‖ ^ 2 + p * ‖x - (1 - p) • v‖ ^ 2 := by
        by_cases hp0' : p = 0
        · rw [hp0'] at hnot ⊢; linarith [hnot.1]
        · have hpp : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp0')
          have h1 : (1 - p) * (((r + 1 : ℕ) : ℝ) / 2) ≤ (1 - p) * ‖x + p • v‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hnot.1.le (sub_nonneg.mpr hp1)
          have h2 : p * (((r + 1 : ℕ) : ℝ) / 2) < p * ‖x - (1 - p) • v‖ ^ 2 :=
            mul_lt_mul_of_pos_left hnot.2 hpp
          linarith
      linarith
    rcases hor with h1 | h2
    · refine ⟨Fin.snoc (α := fun _ => ℤ) c0 k, ?_⟩
      have heq : (∑ j : Fin (r + 1), a j • u j) -
          (∑ j : Fin (r + 1), ((Fin.snoc (α := fun _ => ℤ) c0 k j : ℤ) : ℝ) • u j) =
          x + p • v := by
        simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
        dsimp only [x, p, v]; rw [sub_smul]; abel
      rw [heq]; exact h1
    · refine ⟨Fin.snoc (α := fun _ => ℤ) c0 (k + 1), ?_⟩
      have heq : (∑ j : Fin (r + 1), a j • u j) -
          (∑ j : Fin (r + 1), ((Fin.snoc (α := fun _ => ℤ) c0 (k + 1) j : ℤ) : ℝ) • u j) =
          x - (1 - p) • v := by
        simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
        dsimp only [x, p, v]; push_cast; rw [add_smul, sub_smul, sub_smul, one_smul]; abel
      rw [heq]; exact h2

private lemma zsmul_eq_real_smul (n : ℤ) (v : E4) : n • v = (n : ℝ) • v :=
  (Int.cast_smul_eq_zsmul ℝ n v).symm

/-- Every vector in an even integral rank-4 lattice has even integer squared norm. -/
lemma even_norm_sq_of_evenBasis {b : Fin 4 → E4} (hb : EvenIntegralBasis b) (n : Fin 4 → ℤ) :
    ∃ m : ℤ, ‖latticeShift b n‖ ^ 2 = 2 * (m : ℝ) := by
  choose d hd using hb.2.1
  choose g hg using hb.2.2
  have hsym : ∀ i j : Fin 4, g i j = g j i := fun i j => by
    have : (g i j : ℝ) = (g j i : ℝ) := by rw [← hg i j, ← hg j i, real_inner_comm]
    exact_mod_cast this
  refine ⟨n 0 ^ 2 * d 0 + n 1 ^ 2 * d 1 + n 2 ^ 2 * d 2 + n 3 ^ 2 * d 3 +
      n 0 * n 1 * g 0 1 + n 0 * n 2 * g 0 2 + n 0 * n 3 * g 0 3 +
      n 1 * n 2 * g 1 2 + n 1 * n 3 * g 1 3 + n 2 * n 3 * g 2 3, ?_⟩
  rw [← real_inner_self_eq_norm_sq]
  unfold latticeShift
  rw [sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
  simp only [Fin.sum_univ_four]
  have h00 : ⟪b 0, b 0⟫_ℝ = 2 * (d 0 : ℝ) := by rw [real_inner_self_eq_norm_sq]; exact hd 0
  have h11 : ⟪b 1, b 1⟫_ℝ = 2 * (d 1 : ℝ) := by rw [real_inner_self_eq_norm_sq]; exact hd 1
  have h22 : ⟪b 2, b 2⟫_ℝ = 2 * (d 2 : ℝ) := by rw [real_inner_self_eq_norm_sq]; exact hd 2
  have h33 : ⟪b 3, b 3⟫_ℝ = 2 * (d 3 : ℝ) := by rw [real_inner_self_eq_norm_sq]; exact hd 3
  rw [h00, h11, h22, h33,
    hg 0 1, hg 0 2, hg 0 3, hg 1 0, hg 1 2, hg 1 3, hg 2 0, hg 2 1, hg 2 3, hg 3 0, hg 3 1, hg 3 2,
    hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2]
  push_cast; ring

/-- Helper: `latticeSpan b` coincides with `Submodule.span ℤ (Set.range b)`. -/
private lemma latticeSpan_eq_zspan (b : Fin 4 → E4) :
    latticeSpan b = (Submodule.span ℤ (Set.range b) : Set E4) := by
  ext v; constructor
  · rintro ⟨n, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨n, ?_⟩
    unfold latticeShift
    exact Finset.sum_congr rfl fun i _ => zsmul_eq_real_smul (n i) (b i)
  · intro hv
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨n, rfl⟩ := hv
    refine ⟨n, ?_⟩
    unfold latticeShift
    exact Finset.sum_congr rfl fun i _ => zsmul_eq_real_smul (n i) (b i)

private lemma mem_zspan_of_mem_latticeSpan {b : Fin 4 → E4} {v : E4} (hv : v ∈ latticeSpan b) :
    v ∈ Submodule.span ℤ (Set.range b) := by
  rwa [latticeSpan_eq_zspan] at hv

private lemma mem_latticeSpan_of_mem_zspan {b : Fin 4 → E4} {v : E4}
    (hv : v ∈ Submodule.span ℤ (Set.range b)) : v ∈ latticeSpan b := by
  rwa [latticeSpan_eq_zspan]

/-- **Primitivity of the root sublattice (§4):** In an even integral rank-4 lattice `M`,
the root sublattice `T = span_ℤ(u)` is primitive in `M`. -/
theorem root_lattice_primitive
    {b : Fin 4 → E4} (hb : EvenIntegralBasis b)
    {r : ℕ} (hr : r ≤ 4) {u : Fin r → E4}
    (hu_mem : ∀ j : Fin r, u j ∈ latticeSpan b ∧ ‖u j‖ ^ 2 = 2)
    (hu_gen : ∀ n : Fin 4 → ℤ, ‖latticeShift b n‖ ^ 2 = 2 →
      ∃ c : Fin r → ℤ, latticeShift b n = ∑ j : Fin r, (c j : ℝ) • u j)
    {v : E4} (hvM : v ∈ latticeSpan b) (hvR : v ∈ Submodule.span ℝ (Set.range u)) :
    ∃ c : Fin r → ℤ, v = ∑ j : Fin r, (c j : ℝ) • u j := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hvR
  obtain ⟨a, rfl⟩ := hvR
  obtain ⟨c0, hc0⟩ := root_unbiased_round r u (fun j => (hu_mem j).2) a
  let w : E4 := (∑ j : Fin r, a j • u j) - (∑ j : Fin r, (c0 j : ℝ) • u j)
  have hwM : w ∈ latticeSpan b := by
    apply mem_latticeSpan_of_mem_zspan
    refine Submodule.sub_mem _ (mem_zspan_of_mem_latticeSpan hvM) (Submodule.sum_mem _ fun j _ => ?_)
    have hj : u j ∈ Submodule.span ℤ (Set.range b) := mem_zspan_of_mem_latticeSpan (hu_mem j).1
    rw [← zsmul_eq_real_smul]; exact Submodule.smul_mem _ (c0 j) hj
  obtain ⟨nw, hnw⟩ := hwM
  obtain ⟨m, hm⟩ := even_norm_sq_of_evenBasis hb nw
  have hw_sq : ‖w‖ ^ 2 = 2 * (m : ℝ) := hnw ▸ hm
  have hm_nonneg : 0 ≤ m := by
    have : (0 : ℝ) ≤ 2 * (m : ℝ) := hw_sq ▸ sq_nonneg ‖w‖
    exact_mod_cast (by linarith : (0 : ℝ) ≤ (m : ℝ))
  have hm_le1 : m ≤ 1 := by
    have hrR : (r : ℝ) / 2 ≤ 2 := by
      have : (r : ℝ) ≤ 4 := by exact_mod_cast hr
      linarith
    have : 2 * (m : ℝ) ≤ 2 := by linarith [hw_sq, hc0, hrR]
    exact_mod_cast (by linarith : (m : ℝ) ≤ 1)
  have hm_cases : m = 0 ∨ m = 1 := by omega
  rcases hm_cases with rfl | rfl
  · have hw0 : w = 0 := by
      have : ‖w‖ ^ 2 = 0 := by simpa using hw_sq
      have : ‖w‖ = 0 := sq_eq_zero_iff.mp this
      exact norm_eq_zero.mp this
    exact ⟨c0, sub_eq_zero.mp hw0⟩
  · have hw2 : ‖latticeShift b nw‖ ^ 2 = 2 := by rw [← hnw, hw_sq]; norm_num
    obtain ⟨c1, hc1⟩ := hu_gen nw hw2
    refine ⟨fun j => c0 j + c1 j, ?_⟩
    have hw_eq : w = ∑ j : Fin r, (c1 j : ℝ) • u j := hnw.trans hc1
    have hsum : ∑ j : Fin r, ((c0 j + c1 j : ℤ) : ℝ) • u j =
        (∑ j : Fin r, (c0 j : ℝ) • u j) + (∑ j : Fin r, (c1 j : ℝ) • u j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by push_cast; rw [add_smul]
    rw [hsum, ← hw_eq]; dsimp only [w]; abel

/-- Unimodular determinant preservation: two bases of the same rank-4 lattice have equal Gram det. -/
private lemma gramMatrix_det_eq_of_latticeSpan_eq {b b' : Fin 4 → E4}
    (hb : LinearIndependent ℝ b) (_hb' : LinearIndependent ℝ b')
    (hspan : latticeSpan b' = latticeSpan b) :
    (gramMatrix b').det = (gramMatrix b).det := by
  have hU_ex : ∀ j : Fin 4, ∃ n : Fin 4 → ℤ, b' j = latticeShift b n := fun j => by
    have hj : b' j ∈ latticeSpan b := hspan ▸ ⟨Pi.single j 1, by
      unfold latticeShift; simp [Pi.single_apply]⟩
    exact hj
  have hV_ex : ∀ j : Fin 4, ∃ n : Fin 4 → ℤ, b j = latticeShift b' n := fun j => by
    have hj : b j ∈ latticeSpan b' := hspan.symm ▸ ⟨Pi.single j 1, by
      unfold latticeShift; simp [Pi.single_apply]⟩
    exact hj
  choose U hU using hU_ex
  choose V hV using hV_ex
  let UM : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => U j i
  let VM : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => V j i
  let UR : Matrix (Fin 4) (Fin 4) ℝ := UM.map (Int.cast : ℤ → ℝ)
  let VR : Matrix (Fin 4) (Fin 4) ℝ := VM.map (Int.cast : ℤ → ℝ)
  have hBU : basisMatrix b' = basisMatrix b * UR := by
    ext i j
    simp only [basisMatrix, Matrix.of_apply, Matrix.mul_apply, UR, UM, Matrix.map_apply]
    have hj := congr_fun (congrArg WithLp.ofLp (hU j)) i
    simpa [latticeShift, mul_comm] using hj
  have hBV : basisMatrix b = basisMatrix b' * VR := by
    ext i j
    simp only [basisMatrix, Matrix.of_apply, Matrix.mul_apply, VR, VM, Matrix.map_apply]
    have hj := congr_fun (congrArg WithLp.ofLp (hV j)) i
    simpa [latticeShift, mul_comm] using hj
  have hdet_mul : (UM.det : ℝ) * (VM.det : ℝ) = 1 := by
    have h1 : (basisMatrix b).det = (basisMatrix b).det * (UR.det * VR.det) := by
      calc (basisMatrix b).det = (basisMatrix b' * VR).det := by rw [← hBV]
        _ = (basisMatrix b * UR * VR).det := by rw [← hBU]
        _ = (basisMatrix b).det * (UR.det * VR.det) := by
          rw [Matrix.det_mul, Matrix.det_mul, mul_assoc]
    have hne : (basisMatrix b).det ≠ 0 := basisMatrix_det_ne_zero b hb
    have hUR : UR.det = (UM.det : ℝ) := ((Int.castRingHom ℝ).map_det UM).symm
    have hVR : VR.det = (VM.det : ℝ) := ((Int.castRingHom ℝ).map_det VM).symm
    rw [← hUR, ← hVR]
    have : (basisMatrix b).det * (1 - UR.det * VR.det) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact (hne h0).elim
    · linarith
  have hdetZ : UM.det * VM.det = 1 := by exact_mod_cast hdet_mul
  have hU_sq : (UR.det) ^ 2 = 1 := by
    have hUR : UR.det = (UM.det : ℝ) := ((Int.castRingHom ℝ).map_det UM).symm
    have h1 : UM.det = 1 ∨ UM.det = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdetZ |>.imp And.left And.left
    rw [hUR]; rcases h1 with h | h <;> simp [h]
  rw [gramMatrix_eq_transpose_mul b', gramMatrix_eq_transpose_mul b, hBU,
    Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  nlinarith [hU_sq]

/-- Extending a primitive `r`-tuple `u` in `latticeSpan b` (`1 ≤ r ≤ 4`) to a `ℤ`-basis of
`latticeSpan b` via Smith Normal Form, and projecting the complementary `4 - r` vectors
orthogonally off `span ℝ (range u)`. -/
private lemma extend_primitive_and_project
    {b : Fin 4 → E4} (hb : LinearIndependent ℝ b)
    {r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) {u : Fin r → E4}
    (hu_lin : LinearIndependent ℝ u)
    (hu_mem : ∀ j : Fin r, u j ∈ latticeSpan b)
    (hu_prim : ∀ v ∈ latticeSpan b, v ∈ Submodule.span ℝ (Set.range u) →
      ∃ c : Fin r → ℤ, v = ∑ j : Fin r, (c j : ℝ) • u j) :
    ∃ (w w_perp : Fin (4 - r) → E4),
      (∀ i, w i ∈ latticeSpan b) ∧
      (∀ i, w i - w_perp i ∈ Submodule.span ℝ (Set.range u)) ∧
      (∀ i j, ⟪w_perp i, u j⟫_ℝ = 0) ∧
      LinearIndependent ℝ w_perp ∧
      (gramMatrix u).det * (gramMatrix w_perp).det = (gramMatrix b).det ∧
      (∀ c : Fin (4 - r) → ℤ, c ≠ 0 →
        (∑ i : Fin (4 - r), (c i : ℝ) • w i) ∉ Submodule.span ℝ (Set.range u)) := by
  let M : Submodule ℤ E4 := Submodule.span ℤ (Set.range b)
  have hbZ : LinearIndependent ℤ b := by
    rw [Fintype.linearIndependent_iff] at hb ⊢
    intro g hg i
    have hg' : ∑ j : Fin 4, (g j : ℝ) • b j = 0 := by
      simpa only [zsmul_eq_real_smul] using hg
    exact_mod_cast hb (fun j => (g j : ℝ)) hg' i
  let bM : Module.Basis (Fin 4) ℤ M := Module.Basis.span hbZ
  let T0 : Submodule ℤ E4 := Submodule.span ℤ (Set.range u)
  let T : Submodule ℤ M := T0.comap M.subtype
  obtain ⟨n, snf⟩ := T.smithNormalForm bM
  have hn_le : n ≤ 4 := by
    have := Fintype.card_le_of_injective snf.f snf.f.injective
    simpa using this
  -- Every snf.bM (snf.f i) lies in T by primitivity!
  have hsnf_in_T : ∀ i : Fin n, ((snf.bM (snf.f i) : M) : E4) ∈ T0 := fun i => by
    have hrel := congrArg (fun z : M => (z : E4)) (snf.snf i)
    simp only [Submodule.coe_smul_of_tower] at hrel
    have hne : snf.a i ≠ 0 := by
      intro h0
      have hbi := snf.snf i
      rw [h0, zero_smul] at hbi
      exact snf.bN.ne_zero i (Subtype.ext hbi)
    have hmem_T0 : ((snf.bN i : M) : E4) ∈ T0 := (snf.bN i).2
    have hmem_R : (snf.a i : ℝ) • ((snf.bM (snf.f i) : M) : E4) ∈ Submodule.span ℝ (Set.range u) := by
      rw [← zsmul_eq_real_smul, ← hrel]
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem_T0 ⊢
      obtain ⟨c, hc⟩ := hmem_T0
      exact ⟨fun j => (c j : ℝ), by simpa only [zsmul_eq_real_smul] using hc⟩
    have hmem_R' : ((snf.bM (snf.f i) : M) : E4) ∈ Submodule.span ℝ (Set.range u) := by
      have hinv := Submodule.smul_mem _ ((snf.a i : ℝ)⁻¹) hmem_R
      have hneR : (snf.a i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
      rwa [smul_smul, inv_mul_cancel₀ hneR, one_smul] at hinv
    have hmem_M : ((snf.bM (snf.f i) : M) : E4) ∈ latticeSpan b :=
      mem_latticeSpan_of_mem_zspan (snf.bM (snf.f i)).2
    obtain ⟨c, hc⟩ := hu_prim _ hmem_M hmem_R'
    rw [hc, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨c, Finset.sum_congr rfl fun j _ => zsmul_eq_real_smul (c j) (u j)⟩
  -- Show n = r by comparing ℝ-finrank of span ℝ (range u) and span ℝ (range snf.bN)
  let vN : Fin n → E4 := fun i => ((snf.bN i : M) : E4)
  have hspan_vN : Submodule.span ℝ (Set.range vN) = Submodule.span ℝ (Set.range u) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hmem : vN i ∈ T0 := (snf.bN i).2
      rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      exact ⟨fun j => (c j : ℝ), by simpa only [zsmul_eq_real_smul] using hc⟩
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hjM : u j ∈ M := mem_zspan_of_mem_latticeSpan (hu_mem j)
      have hjT : (⟨u j, hjM⟩ : M) ∈ T := Submodule.subset_span ⟨j, rfl⟩
      have hrep := congrArg (fun z : T => ((z : M) : E4)) (snf.bN.sum_repr ⟨⟨u j, hjM⟩, hjT⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hrep
      rw [SetLike.mem_coe, ← hrep]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [zsmul_eq_real_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hvN_lin : LinearIndependent ℝ vN := by
    -- snf.bM is a ℤ-basis of M, hence ℝ-linearly independent (4 vectors spanning ℝ⁴)
    let eM : Fin 4 → E4 := fun k => ((snf.bM k : M) : E4)
    have heM_span : Submodule.span ℝ (Set.range eM) = ⊤ := by
      have hb_top : Submodule.span ℝ (Set.range b) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hb, Fintype.card_fin, finrank_euclideanSpace_fin]
      rw [eq_top_iff, ← hb_top, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hjM : b j ∈ M := Submodule.subset_span ⟨j, rfl⟩
      have hrep := congrArg (fun z : M => (z : E4)) (snf.bM.sum_repr ⟨b j, hjM⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hrep
      rw [SetLike.mem_coe, ← hrep]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [zsmul_eq_real_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have heM_lin : LinearIndependent ℝ eM := by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, heM_span, finrank_top,
        finrank_euclideanSpace_fin, Fintype.card_fin]
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : ∑ k : Fin 4, (if h : k ∈ Set.range snf.f then
        c h.choose * (snf.a h.choose : ℝ) else 0) • eM k = 0 := by
      have h1 : ∑ i : Fin n, (c i * (snf.a i : ℝ)) • eM (snf.f i) = 0 := by
        rw [← hc]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hrel := congrArg (fun z : M => (z : E4)) (snf.snf j)
        simp only [Submodule.coe_smul_of_tower] at hrel
        change (c j * (snf.a j : ℝ)) • eM (snf.f j) = c j • vN j
        dsimp only [vN, eM]
        rw [hrel, zsmul_eq_real_smul, smul_smul]
      rw [← h1]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 4 => k ∈ Set.range snf.f)]
      have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin 4 => k ∉ Set.range snf.f),
          (if h : k ∈ Set.range snf.f then c h.choose * (snf.a h.choose : ℝ) else 0) • eM k = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hk' := (Finset.mem_filter.mp hk).2
          simp [hk']
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun k hk => (Finset.mem_filter.mp hk).2.choose)
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ heq => by
          have h1 := (Finset.mem_filter.mp hk₁).2.choose_spec
          have h2 := (Finset.mem_filter.mp hk₂).2.choose_spec
          rw [← h1, ← h2, heq])
        (fun j _ => ⟨snf.f j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, rfl⟩⟩,
          snf.f.injective (Exists.choose_spec (⟨j, rfl⟩ : snf.f j ∈ Set.range snf.f))⟩)
        (fun k hk => by
          have hk' := (Finset.mem_filter.mp hk).2
          simp only [hk', ↓reduceDIte, hk'.choose_spec])
    have h0 := Fintype.linearIndependent_iff.mp heM_lin _ hsum (snf.f i)
    have hmem : snf.f i ∈ Set.range snf.f := ⟨i, rfl⟩
    simp only [hmem, ↓reduceDIte] at h0
    have hch : hmem.choose = i := snf.f.injective hmem.choose_spec
    rw [hch] at h0
    have hne : (snf.a i : ℝ) ≠ 0 := by
      refine Int.cast_ne_zero.mpr fun ha0 => ?_
      have hbi := snf.snf i; rw [ha0, zero_smul] at hbi
      exact snf.bN.ne_zero i (Subtype.ext hbi)
    exact (mul_eq_zero.mp h0).resolve_right hne
  have hnr : n = r := by
    have h1 := finrank_span_eq_card hvN_lin
    have h2 := finrank_span_eq_card hu_lin
    rw [hspan_vN] at h1
    simpa [Fintype.card_fin] using h1.symm.trans h2
  -- Enumerate the `4 - r` indices of `Fin 4` outside `Set.range snf.f`
  let rem : Finset (Fin 4) := Finset.univ.filter fun k => k ∉ Set.range snf.f
  have hrem_card : rem.card = 4 - r := by
    have hcomp : rem = Finset.univ \ Finset.univ.image snf.f := by
      ext k; simp [rem]
    rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ snf.f.injective, Finset.card_univ, Fintype.card_fin, hnr]
  let eRem : Fin (4 - r) ≃ rem := (Fintype.equivFinOfCardEq (by simp [hrem_card])).symm
  let w : Fin (4 - r) → E4 := fun i => ((snf.bM (eRem i).1 : M) : E4)
  -- Combined basis B : Fin 4 → E4 made of u and w
  let B : Fin 4 → E4 := fun k =>
    if h : k.val < r then u ⟨k.val, h⟩ else w ⟨k.val - r, by omega⟩
  have hB_span_eq : latticeSpan B = latticeSpan b := by
    rw [latticeSpan_eq_zspan, latticeSpan_eq_zspan]
    congr 1; apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      dsimp only [B]
      split_ifs with h
      · exact mem_zspan_of_mem_latticeSpan (hu_mem ⟨k.val, h⟩)
      · exact (snf.bM (eRem ⟨k.val - r, by omega⟩).1).2
    · intro x hx
      have hrep := congrArg (fun z : M => (z : E4)) (snf.bM.sum_repr ⟨x, hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hrep
      rw [← hrep]
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      by_cases hk : k ∈ Set.range snf.f
      · obtain ⟨i, rfl⟩ := hk
        have hT := hsnf_in_T i
        refine Submodule.span_mono ?_ hT
        rintro _ ⟨j, rfl⟩
        exact ⟨⟨j.val, by omega⟩, by simp [B, j.isLt]⟩
      · have hmem : k ∈ rem := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        let idx := eRem.symm ⟨k, hmem⟩
        have hidx : (eRem idx).1 = k := congrArg Subtype.val (eRem.apply_symm_apply ⟨k, hmem⟩)
        refine Submodule.subset_span ⟨⟨r + idx.val, by omega⟩, ?_⟩
        simp only [B, show ¬ (r + idx.val < r) by omega, ↓reduceDIte]
        have heq : (⟨r + idx.val - r, by omega⟩ : Fin (4 - r)) = idx := by ext; simp
        rw [heq]; dsimp only [w]; rw [hidx]
  have hB_lin : LinearIndependent ℝ B := by
    have hB_top : Submodule.span ℝ (Set.range B) = ⊤ := by
      have hb_top : Submodule.span ℝ (Set.range b) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hb, Fintype.card_fin, finrank_euclideanSpace_fin]
      rw [eq_top_iff, ← hb_top, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hjB : b j ∈ latticeSpan B := hB_span_eq.symm ▸ ⟨Pi.single j 1, by
        unfold latticeShift; simp [Pi.single_apply]⟩
      obtain ⟨c, hc⟩ := hjB
      rw [SetLike.mem_coe, hc]; unfold latticeShift
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hB_top, finrank_top,
      finrank_euclideanSpace_fin, Fintype.card_fin]
  -- Explicit orthogonal projection onto U := span ℝ (range u) via (gramMatrix u)⁻¹!
  let U : Submodule ℝ E4 := Submodule.span ℝ (Set.range u)
  have hGu_det_ne : (gramMatrix u).det ≠ 0 := by
    intro h0
    obtain ⟨c, hc_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hnorm0 : ⟪∑ i : Fin r, c i • u i, ∑ j : Fin r, c j • u j⟫_ℝ = 0 := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [real_inner_smul_left, inner_sum]
      have hi := congr_fun hmul i
      simp only [Matrix.mulVec, dotProduct, gramMatrix, Matrix.of_apply, Pi.zero_apply] at hi
      have hinner : ∑ j : Fin r, ⟪u i, c j • u j⟫_ℝ = 0 := by
        simpa only [real_inner_smul_right, mul_comm] using hi
      rw [hinner, mul_zero]
    have hsum0 : ∑ i : Fin r, c i • u i = 0 := inner_self_eq_zero.mp hnorm0
    exact hc_ne (funext fun i => Fintype.linearIndependent_iff.mp hu_lin c hsum0 i)
  let coeff : Fin (4 - r) → Fin r → ℝ := fun i =>
    (gramMatrix u)⁻¹.mulVec (fun j => ⟪w i, u j⟫_ℝ)
  let w_perp : Fin (4 - r) → E4 := fun i => w i - ∑ j : Fin r, coeff i j • u j
  have hw_sub : ∀ i, w i - w_perp i ∈ U := fun i => by
    have : w i - w_perp i = ∑ j : Fin r, coeff i j • u j := by dsimp only [w_perp]; abel
    rw [this]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hw_orth : ∀ i j, ⟪w_perp i, u j⟫_ℝ = 0 := fun i j => by
    dsimp only [w_perp]
    rw [inner_sub_left, sum_inner]
    have hmul : ∑ k : Fin r, ⟪coeff i k • u k, u j⟫_ℝ =
        ((gramMatrix u) * (gramMatrix u)⁻¹).mulVec (fun l => ⟪w i, u l⟫_ℝ) j := by
      rw [← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, gramMatrix, Matrix.of_apply, coeff]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_left, real_inner_comm (u k) (u j), mul_comm]
    rw [hmul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hGu_det_ne), Matrix.one_mulVec, sub_self]
  -- Orthogonalized basis B_orth : Fin 4 → E4 made of u and w_perp
  let B_orth : Fin 4 → E4 := fun k =>
    if h : k.val < r then u ⟨k.val, h⟩ else w_perp ⟨k.val - r, by omega⟩
  -- B_orth = B * L where L is upper-triangular with 1s on the diagonal (det L = 1)
  let L : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun p q =>
    if p = q then 1
    else if hp : p.val < r then
      if hq : q.val < r then 0 else -coeff ⟨q.val - r, by omega⟩ ⟨p.val, hp⟩
    else 0
  have hL_tri : L.BlockTriangular id := by
    intro p q hpq
    simp only [id_eq] at hpq
    have hne : p ≠ q := ne_of_gt hpq
    simp only [L, Matrix.of_apply, hne, ↓reduceIte]
    split_ifs with hp hq
    · rfl
    · omega
    · rfl
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hL_tri]
    refine Finset.prod_eq_one fun p _ => ?_
    simp [L]
  have hB_orth_eq : basisMatrix B_orth = basisMatrix B * L := by
    ext row q
    simp only [basisMatrix, Matrix.of_apply, Matrix.mul_apply]
    dsimp only [B_orth]
    by_cases hq : q.val < r
    · simp only [hq, ↓reduceDIte]
      have hsum : ∑ p : Fin 4, B p row * L p q = B q row * L q q := by
        refine Finset.sum_eq_single q (fun p _ hpq => ?_) (fun h => (h (Finset.mem_univ q)).elim)
        by_cases hp : p.val < r <;> simp [L, hpq, hq, hp]
      rw [hsum]; simp [L, B, hq]
    · simp only [hq, ↓reduceDIte]
      have hsum : ∑ p : Fin 4, B p row * L p q =
          w ⟨q.val - r, by omega⟩ row -
            ∑ j : Fin r, coeff ⟨q.val - r, by omega⟩ j * u j row := by
        have hsplit : ∑ p : Fin 4, B p row * L p q =
            (∑ p ∈ Finset.univ.filter (fun p : Fin 4 => p.val < r), B p row * L p q) +
            (∑ p ∈ Finset.univ.filter (fun p : Fin 4 => ¬ p.val < r), B p row * L p q) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [hsplit]
        have hpart2 : ∑ p ∈ Finset.univ.filter (fun p : Fin 4 => ¬ p.val < r), B p row * L p q =
            w ⟨q.val - r, by omega⟩ row := by
          rw [Finset.sum_eq_single q]
          · simp [L, B, hq]
          · intro p hp hpq
            have hp' := (Finset.mem_filter.mp hp).2
            simp [L, hpq, hp']
          · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)).elim
        have hpart1 : ∑ p ∈ Finset.univ.filter (fun p : Fin 4 => p.val < r), B p row * L p q =
            -(∑ j : Fin r, coeff ⟨q.val - r, by omega⟩ j * u j row) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun p hp => ⟨p.val, (Finset.mem_filter.mp hp).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun p₁ _ p₂ _ heq => Fin.ext (congrArg (Fin.val : Fin r → ℕ) heq))
            (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
            (fun p hp => by
              have hp' := (Finset.mem_filter.mp hp).2
              have hpq : p ≠ q := fun h => hq (h ▸ hp')
              simp only [B, L, Matrix.of_apply, hp', hpq, hq, ↓reduceDIte, ↓reduceIte]
              ring)
        rw [hpart1, hpart2]; ring
      rw [hsum]
      dsimp only [w_perp]
      rw [PiLp.sub_apply]
      congr 1
      have hsum_apply : ∀ (s : Finset (Fin r)) (f : Fin r → E4),
          (∑ j ∈ s, f j).ofLp row = ∑ j ∈ s, (f j).ofLp row := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hsum_apply]
      refine Finset.sum_congr rfl fun j _ => by simp
  have hgram_orth_det : (gramMatrix B_orth).det = (gramMatrix b).det := by
    have h1 : (gramMatrix B_orth).det = (gramMatrix B).det := by
      rw [gramMatrix_eq_transpose_mul B_orth, gramMatrix_eq_transpose_mul B, hB_orth_eq,
        Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det]
      ring
    rw [h1, gramMatrix_det_eq_of_latticeSpan_eq hb hB_lin hB_span_eq]
  -- Block diagonal Gram matrix of B_orth via equivalence Fin r ⊕ Fin (4 - r) ≃ Fin 4
  let eSum : Fin r ⊕ Fin (4 - r) ≃ Fin 4 :=
    (finSumFinEquiv (m := r) (n := 4 - r)).trans (finCongr (by omega))
  have hgram_reidx : (gramMatrix B_orth).submatrix eSum eSum =
      Matrix.fromBlocks (gramMatrix u) 0 0 (gramMatrix w_perp) := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, gramMatrix, Matrix.of_apply,
        B_orth, eSum, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
        Fin.val_castAdd, i.isLt, j.isLt, ↓reduceDIte, Fin.eta]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, gramMatrix,
        Matrix.of_apply, B_orth, eSum, Equiv.trans_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
        i.isLt, show ¬ (r + j.val < r) by omega, ↓reduceDIte]
      rw [real_inner_comm]; exact hw_orth _ _
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, gramMatrix,
        Matrix.of_apply, B_orth, eSum, Equiv.trans_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
        j.isLt, show ¬ (r + i.val < r) by omega, ↓reduceDIte]
      exact hw_orth _ _
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, gramMatrix, Matrix.of_apply,
        B_orth, eSum, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
        Fin.val_natAdd, show ¬ (r + i.val < r) by omega, show ¬ (r + j.val < r) by omega, ↓reduceDIte]
      congr 1 <;> (congr 1; ext; simp)
  have hdet_prod : (gramMatrix u).det * (gramMatrix w_perp).det = (gramMatrix b).det := by
    rw [← Matrix.det_fromBlocks_zero₁₂, ← hgram_reidx, Matrix.det_submatrix_equiv_self, hgram_orth_det]
  have hw_perp_lin : LinearIndependent ℝ w_perp := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hdet_pos : 0 < (gramMatrix B_orth).det := hgram_orth_det ▸ gramMatrix_det_pos b hb
    have hB_orth_lin : LinearIndependent ℝ B_orth := by
      rw [Fintype.linearIndependent_iff]
      intro d hd k
      have hmul : (basisMatrix B_orth).mulVec d = 0 := by
        ext row
        have := congr_fun (congrArg WithLp.ofLp hd) row
        simpa [Matrix.mulVec, dotProduct, basisMatrix, mul_comm] using this
      have hdet_ne : (basisMatrix B_orth).det ≠ 0 := by
        intro h0
        rw [gramMatrix_eq_transpose_mul, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero] at hdet_pos
        exact lt_irrefl 0 hdet_pos
      have hd0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hmul
      exact congr_fun hd0 k
    let d : Fin 4 → ℝ := fun k => if h : k.val < r then 0 else c ⟨k.val - r, by omega⟩
    have hd_sum : ∑ k : Fin 4, d k • B_orth k = 0 := by
      rw [← hc]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 4 => k.val < r)]
      have hpart1 : ∑ k ∈ Finset.univ.filter (fun k : Fin 4 => k.val < r), d k • B_orth k = 0 :=
        Finset.sum_eq_zero fun k hk => by simp [d, (Finset.mem_filter.mp hk).2]
      rw [hpart1, zero_add]
      refine Finset.sum_bij (fun k hk => ⟨k.val - r, by
          have := (Finset.mem_filter.mp hk).2; have := k.isLt; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ heq => by
          have h1 := (Finset.mem_filter.mp hk₁).2
          have h2 := (Finset.mem_filter.mp hk₂).2
          have hv := congrArg (Fin.val : Fin (4 - r) → ℕ) heq
          dsimp only at hv
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨r + j.val, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
        (fun k hk => by
          have hk' := (Finset.mem_filter.mp hk).2
          simp [d, B_orth, hk'])
    have h0 := Fintype.linearIndependent_iff.mp hB_orth_lin d hd_sum ⟨r + i.val, by have := i.isLt; omega⟩
    simp only [d, show ¬ (r + i.val < r) by omega, ↓reduceDIte] at h0
    have heq : (⟨r + i.val - r, by omega⟩ : Fin (4 - r)) = i := by ext; simp
    rwa [heq] at h0
  refine ⟨w, w_perp, fun i => mem_latticeSpan_of_mem_zspan (snf.bM (eRem i).1).2,
    hw_sub, hw_orth, hw_perp_lin, hdet_prod, ?_⟩
  intro c hc hmemU
  -- If ∑ c_i w_i ∈ U, then ∑ c_i w_perp_i = 0 (projecting orthogonally off U), contradicting hw_perp_lin!
  have hsum_perp : ∑ i : Fin (4 - r), (c i : ℝ) • w_perp i = 0 := by
    have h1 : (∑ i : Fin (4 - r), (c i : ℝ) • w i) - (∑ i : Fin (4 - r), (c i : ℝ) • w_perp i) ∈ U := by
      rw [← Finset.sum_sub_distrib]
      refine Submodule.sum_mem U fun i _ => ?_
      rw [← smul_sub]
      exact Submodule.smul_mem U _ (hw_sub i)
    have h2 : ∑ i : Fin (4 - r), (c i : ℝ) • w_perp i ∈ U := by
      have : ∑ i : Fin (4 - r), (c i : ℝ) • w_perp i =
          (∑ i : Fin (4 - r), (c i : ℝ) • w i) -
            ((∑ i : Fin (4 - r), (c i : ℝ) • w i) - (∑ i : Fin (4 - r), (c i : ℝ) • w_perp i)) := by abel
      rw [this]; exact Submodule.sub_mem U hmemU h1
    have h3 : ∑ i : Fin (4 - r), (c i : ℝ) • w_perp i ∈ Uᗮ := by
      refine Submodule.sum_mem Uᗮ fun i _ => Submodule.smul_mem Uᗮ _ ?_
      rw [Submodule.mem_orthogonal]
      intro x hx
      refine Submodule.span_induction (p := fun y _ => ⟪y, w_perp i⟫_ℝ = 0) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨j, rfl⟩; rw [real_inner_comm]; exact hw_orth i j
      · exact inner_zero_left _
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro s x _ hx; rw [real_inner_smul_left, hx, mul_zero]
    have hself : ⟪∑ i : Fin (4 - r), (c i : ℝ) • w_perp i,
        ∑ i : Fin (4 - r), (c i : ℝ) • w_perp i⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal U _).mp h3 _ h2
    exact inner_self_eq_zero.mp hself
  apply hc; ext i
  exact_mod_cast Fintype.linearIndependent_iff.mp hw_perp_lin (fun j => (c j : ℝ)) hsum_perp i

/-- Finite classification of symmetric 4×4 `{0, -1}` off-diagonal matrices with diagonal `2`
and determinant `9`: only the three `A₂ ⊕ A₂` matchings! -/
private def sym4Det (e01 e02 e03 e12 e13 e23 : Bool) : ℤ :=
  let v : Bool → ℤ := fun b => if b then -1 else 0
  let a := v e01; let b := v e02; let c := v e03
  let d := v e12; let e := v e13; let f := v e23
  -- Explicit expansion of det [[2, a, b, c], [a, 2, d, e], [b, d, 2, f], [c, e, f, 2]]
  16 - 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) +
  4 * (a * b * d + a * c * e + b * c * f + d * e * f) +
  (a ^ 2 * f ^ 2 + b ^ 2 * e ^ 2 + c ^ 2 * d ^ 2) -
  2 * (a * b * e * f + a * c * d * f + b * c * d * e)

private lemma sym4Det_eq_9_iff :
    ∀ e01 e02 e03 e12 e13 e23 : Bool,
      sym4Det e01 e02 e03 e12 e13 e23 = 9 →
      (e01 = true ∧ e23 = true ∧ e02 = false ∧ e03 = false ∧ e12 = false ∧ e13 = false) ∨
      (e02 = true ∧ e13 = true ∧ e01 = false ∧ e03 = false ∧ e12 = false ∧ e23 = false) ∨
      (e03 = true ∧ e12 = true ∧ e01 = false ∧ e02 = false ∧ e13 = false ∧ e23 = false) := by
  intro e01 e02 e03 e12 e13 e23
  cases e01 <;> cases e02 <;> cases e03 <;> cases e12 <;> cases e13 <;> cases e23 <;>
    simp [sym4Det]

private lemma gram4_det_formula (a b c d e f : ℝ) :
    (!![(2 : ℝ), a, b, c; a, 2, d, e; b, d, 2, f; c, e, f, 2]).det =
      16 - 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) +
      4 * (a * b * d + a * c * e + b * c * f + d * e * f) +
      (a ^ 2 * f ^ 2 + b ^ 2 * e ^ 2 + c ^ 2 * d ^ 2) -
      2 * (a * b * e * f + a * c * d * f + b * c * d * e) := by
  simp only [Matrix.det_succ_row_zero, Matrix.submatrix_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  norm_num [Fin.succAbove]
  ring

private lemma perm_neg_A2_A2 {u : Fin 4 → E4} {b : Fin 4 → E4}
    (hu_span : latticeSpan u = latticeSpan b)
    (hu_norm : ∀ j : Fin 4, ‖u j‖ ^ 2 = 2)
    (p0 p1 p2 p3 : Fin 4)
    (hsurj : ({p0, p1, p2, p3} : Finset (Fin 4)) = Finset.univ)
    (hp01 : ⟪u p0, u p1⟫_ℝ = -1) (hp23 : ⟪u p2, u p3⟫_ℝ = -1)
    (hp02 : ⟪u p0, u p2⟫_ℝ = 0) (hp03 : ⟪u p0, u p3⟫_ℝ = 0)
    (hp12 : ⟪u p1, u p2⟫_ℝ = 0) (hp13 : ⟪u p1, u p3⟫_ℝ = 0) :
    ∃ b' : Fin 4 → E4, LinearIndependent ℝ b' ∧ latticeSpan b' = latticeSpan b ∧
      gramMatrix b' = !![2, 1, 0, 0; 1, 2, 0, 0; 0, 0, 2, 1; 0, 0, 1, 2] := by
  let b' : Fin 4 → E4 := ![u p0, -u p1, u p2, -u p3]
  have hG' : gramMatrix b' = !![2, 1, 0, 0; 1, 2, 0, 0; 0, 0, 2, 1; 0, 0, 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp [gramMatrix, b'] <;>
      try simp only [inner_neg_left, inner_neg_right, neg_neg]
    all_goals first
      | (rw [real_inner_self_eq_norm_sq]; exact hu_norm _)
      | (rw [hp01]; norm_num) | (rw [hp23]; norm_num)
      | (rw [real_inner_comm, hp01]; norm_num) | (rw [real_inner_comm, hp23]; norm_num)
      | exact hp02 | exact hp13
      | (rw [hp03]; norm_num) | (rw [hp12]; norm_num)
      | (rw [real_inner_comm]; exact hp02) | (rw [real_inner_comm]; exact hp13)
      | (rw [real_inner_comm, hp03]; norm_num) | (rw [real_inner_comm, hp12]; norm_num)
  have hspan' : latticeSpan b' = latticeSpan b := by
    rw [← hu_span, latticeSpan_eq_zspan, latticeSpan_eq_zspan]
    congr 1; apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> dsimp [b']
      · exact Submodule.subset_span ⟨p0, rfl⟩
      · exact Submodule.neg_mem _ (Submodule.subset_span ⟨p1, rfl⟩)
      · exact Submodule.subset_span ⟨p2, rfl⟩
      · exact Submodule.neg_mem _ (Submodule.subset_span ⟨p3, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hj : j ∈ ({p0, p1, p2, p3} : Finset (Fin 4)) := hsurj ▸ Finset.mem_univ j
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact Submodule.subset_span ⟨0, rfl⟩
      · have : u j = -b' 1 := by simp [b']
        rw [this]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨1, rfl⟩)
      · exact Submodule.subset_span ⟨2, rfl⟩
      · have : u j = -b' 3 := by simp [b']
        rw [this]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨3, rfl⟩)
  have hlin' : LinearIndependent ℝ b' := by
    have hdet' : (gramMatrix b').det = 9 := by
      rw [hG', gram4_det_formula]; norm_num
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hmul : (gramMatrix b').mulVec c = 0 := by
      ext j
      have h0 : ⟪b' j, ∑ k : Fin 4, c k • b' k⟫_ℝ = 0 := by rw [hc, inner_zero_right]
      rw [inner_sum] at h0
      simpa [Matrix.mulVec, dotProduct, gramMatrix, real_inner_smul_right, mul_comm] using h0
    exact congr_fun (Matrix.eq_zero_of_mulVec_eq_zero (by rw [hdet']; norm_num) hmul) i
  exact ⟨b', hlin', hspan', hG'⟩

/-- **§4 Two triangular factors (`d = 3`):** Any even integral rank-4 lattice of covolume `3`
admits a basis with Gram matrix `A₂ ⊕ A₂`. -/
theorem sec4_covol3_lattice
    (hG : G_LatticeMinBounds) (hAK : AK_RootLatticeStructure)
    (b : Fin 4 → E4) (hb : EvenIntegralBasis b) (hdet : (gramMatrix b).det = 9) :
    ∃ b' : Fin 4 → E4, LinearIndependent ℝ b' ∧ latticeSpan b' = latticeSpan b ∧
      gramMatrix b' = !![2, 1, 0, 0; 1, 2, 0, 0; 0, 0, 2, 1; 0, 0, 1, 2] := by
  -- Step 1: Existence of a root via 4D Hermite bound
  have hex_root : ∃ n : Fin 4 → ℤ, ‖latticeShift b n‖ ^ 2 = 2 := by
    obtain ⟨c, hc_ne, hc_bnd⟩ := hG.2.2.1 b hb.1
    rw [hdet] at hc_bnd
    change (‖latticeShift b c‖ ^ 2) ^ 4 ≤ 4 * 9 at hc_bnd
    have hc_nz : latticeShift b c ≠ 0 := fun h0 => by
      apply hc_ne; ext i
      exact_mod_cast Fintype.linearIndependent_iff.mp hb.1 (fun j => (c j : ℝ)) h0 i
    obtain ⟨m, hm⟩ := even_norm_sq_of_evenBasis hb c
    have hm_pos : 0 < m := by
      have : 0 < ‖latticeShift b c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc_nz)
      have : (0 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this
    have hm_lt2 : m < 2 := by
      by_contra hge; push Not at hge
      have hge4 : (4 : ℝ) ≤ ‖latticeShift b c‖ ^ 2 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
        linarith
      have hpow : (4 : ℝ) ^ 4 ≤ (‖latticeShift b c‖ ^ 2) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hge4 4
      linarith
    have hm1 : m = 1 := by omega
    exact ⟨c, by rw [hm, hm1]; norm_num⟩
  -- Step 2: Apply AK to get simple root basis u : Fin r → E4
  obtain ⟨r, hr1, hr4, u, hu_lin, hu_mem, hu_gen, hu_ip⟩ := hAK b hb hex_root
  have hu_prim : ∀ v ∈ latticeSpan b, v ∈ Submodule.span ℝ (Set.range u) →
      ∃ c : Fin r → ℤ, v = ∑ j : Fin r, (c j : ℝ) • u j :=
    fun v hvM hvR => root_lattice_primitive hb hr4 hu_mem hu_gen hvM hvR
  -- Step 3: Exclude r = 1, 2, 3 using orthogonal projection + G_LatticeMinBounds!
  have hr_eq4 : r = 4 := by
    by_contra hr_ne4
    obtain ⟨w, w_perp, hwM, hw_sub, hw_orth, hw_perp_lin, hdet_prod, hw_notU⟩ :=
      extend_primitive_and_project hb.1 hr1 hr4 hu_lin (fun j => (hu_mem j).1) hu_prim
    rw [hdet] at hdet_prod
    have hproj_lb : ∀ c : Fin (4 - r) → ℤ, c ≠ 0 →
        4 - (r : ℝ) / 2 ≤ ‖∑ i : Fin (4 - r), (c i : ℝ) • w_perp i‖ ^ 2 := by
      intro c hc
      let v : E4 := ∑ i : Fin (4 - r), (c i : ℝ) • w i
      let v_perp : E4 := ∑ i : Fin (4 - r), (c i : ℝ) • w_perp i
      let v_U : E4 := v - v_perp
      have hvU_mem : v_U ∈ Submodule.span ℝ (Set.range u) := by
        have heq : v_U = ∑ i : Fin (4 - r), (c i : ℝ) • (w i - w_perp i) := by
          dsimp only [v_U, v, v_perp]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm
        rw [heq]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hw_sub i)
      rw [Submodule.mem_span_range_iff_exists_fun] at hvU_mem
      obtain ⟨a, ha⟩ := hvU_mem
      obtain ⟨t, ht⟩ := root_unbiased_round r u (fun j => (hu_mem j).2) a
      let rem : E4 := v - ∑ j : Fin r, (t j : ℝ) • u j
      have hremM : rem ∈ latticeSpan b := by
        apply mem_latticeSpan_of_mem_zspan
        refine Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => ?_) (Submodule.sum_mem _ fun j _ => ?_)
        · rw [← zsmul_eq_real_smul]; exact Submodule.smul_mem _ _ (mem_zspan_of_mem_latticeSpan (hwM i))
        · rw [← zsmul_eq_real_smul]; exact Submodule.smul_mem _ _ (mem_zspan_of_mem_latticeSpan (hu_mem j).1)
      have hrem_ge4 : 4 ≤ ‖rem‖ ^ 2 := by
        obtain ⟨nrem, hnrem⟩ := hremM
        obtain ⟨m, hm⟩ := even_norm_sq_of_evenBasis hb nrem
        have hsq : ‖rem‖ ^ 2 = 2 * (m : ℝ) := hnrem ▸ hm
        have hrem_notU : rem ∉ Submodule.span ℝ (Set.range u) := by
          intro hU
          apply hw_notU c hc
          change v ∈ Submodule.span ℝ (Set.range u)
          have : v = rem + ∑ j : Fin r, (t j : ℝ) • u j := by dsimp only [rem]; abel
          rw [this]
          exact Submodule.add_mem _ hU (Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
        have hm_ne0 : m ≠ 0 := fun h0 => by
          have : ‖rem‖ ^ 2 = 0 := by rw [hsq, h0]; norm_num
          have hrem0 : rem = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp this)
          exact hrem_notU (hrem0 ▸ Submodule.zero_mem _)
        have hm_ne1 : m ≠ 1 := fun h1 => by
          have h2 : ‖latticeShift b nrem‖ ^ 2 = 2 := by rw [← hnrem, hsq, h1]; norm_num
          obtain ⟨c1, hc1⟩ := hu_gen nrem h2
          exact hrem_notU (by
            rw [hnrem, hc1]
            exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
        have hm_nn : 0 ≤ m := by
          have : (0 : ℝ) ≤ 2 * (m : ℝ) := hsq ▸ sq_nonneg ‖rem‖
          exact_mod_cast (by linarith : (0 : ℝ) ≤ (m : ℝ))
        have hm2 : 2 ≤ m := by omega
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      have hpyth : ‖rem‖ ^ 2 = ‖v_U - ∑ j : Fin r, (t j : ℝ) • u j‖ ^ 2 + ‖v_perp‖ ^ 2 := by
        have hrem_split : rem = (v_U - ∑ j : Fin r, (t j : ℝ) • u j) + v_perp := by
          dsimp only [rem, v_U]; abel
        have horth : ⟪v_U - ∑ j : Fin r, (t j : ℝ) • u j, v_perp⟫_ℝ = 0 := by
          rw [← ha]
          have hdiff : (∑ j : Fin r, a j • u j) - (∑ j : Fin r, (t j : ℝ) • u j) =
              ∑ j : Fin r, (a j - (t j : ℝ)) • u j := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
          rw [hdiff, sum_inner]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [real_inner_smul_left]
          have h0 : ⟪u j, v_perp⟫_ℝ = 0 := by
            dsimp only [v_perp]; rw [inner_sum]
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [real_inner_smul_right, real_inner_comm, hw_orth i j, mul_zero]
          rw [h0, mul_zero]
        have horth' : ⟪v_perp, v_U - ∑ j : Fin r, (t j : ℝ) • u j⟫_ℝ = 0 := by
          rw [real_inner_comm]; exact horth
        rw [hrem_split, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
          inner_add_right, horth, horth',
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        ring
      have hround : ‖v_U - ∑ j : Fin r, (t j : ℝ) • u j‖ ^ 2 ≤ (r : ℝ) / 2 := by
        rw [← ha]; exact ht
      linarith
    have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr_cases with rfl | rfl | rfl
    · have hGu : (gramMatrix u).det = 2 := by
        rw [Matrix.det_fin_one]; change ⟪u 0, u 0⟫_ℝ = 2
        rw [real_inner_self_eq_norm_sq]; exact (hu_mem 0).2
      have hdet_w : (gramMatrix w_perp).det = 9 / 2 := by rw [hGu] at hdet_prod; linarith
      obtain ⟨c, hc, hbnd⟩ := hG.2.1 w_perp hw_perp_lin
      have hlb := hproj_lb c hc
      rw [hdet_w] at hbnd
      have hlb' : (7 / 2 : ℝ) ≤ ‖∑ i : Fin 3, (c i : ℝ) • w_perp i‖ ^ 2 := by norm_num at hlb; exact hlb
      have hpow : (7 / 2 : ℝ) ^ 3 ≤ (‖∑ i : Fin 3, (c i : ℝ) • w_perp i‖ ^ 2) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hlb' 3
      have h343 : (343 / 8 : ℝ) ≤ (‖∑ i : Fin 3, (c i : ℝ) • w_perp i‖ ^ 2) ^ 3 := by linarith
      linarith
    · have hGu_ge : 3 ≤ (gramMatrix u).det := by
        rw [Matrix.det_fin_two]
        have h00 : gramMatrix u 0 0 = 2 := by change ⟪u 0, u 0⟫_ℝ = 2; rw [real_inner_self_eq_norm_sq]; exact (hu_mem 0).2
        have h11 : gramMatrix u 1 1 = 2 := by change ⟪u 1, u 1⟫_ℝ = 2; rw [real_inner_self_eq_norm_sq]; exact (hu_mem 1).2
        have h10 : gramMatrix u 1 0 = gramMatrix u 0 1 := by change ⟪u 1, u 0⟫_ℝ = ⟪u 0, u 1⟫_ℝ; exact real_inner_comm _ _
        rw [h00, h11, h10]
        simp only [gramMatrix, Matrix.of_apply]
        rcases hu_ip 0 1 (by decide) with h01 | h01 <;> (rw [h01]; norm_num)
      have hdet_w_pos : 0 ≤ (gramMatrix w_perp).det := by nlinarith
      have hdet_w_le : (gramMatrix w_perp).det ≤ 3 := by nlinarith
      obtain ⟨c, hc, hbnd⟩ := hG.1 w_perp hw_perp_lin
      have hlb := hproj_lb c hc
      have hlb' : (3 : ℝ) ≤ ‖∑ i : Fin 2, (c i : ℝ) • w_perp i‖ ^ 2 := by norm_num at hlb; exact hlb
      have hpow : (3 : ℝ) ^ 2 ≤ (‖∑ i : Fin 2, (c i : ℝ) • w_perp i‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hlb' 2
      have h9 : (9 : ℝ) ≤ (‖∑ i : Fin 2, (c i : ℝ) • w_perp i‖ ^ 2) ^ 2 := by linarith
      linarith
    · have hGu_ge : 4 ≤ (gramMatrix u).det := by
        have h00 : gramMatrix u 0 0 = 2 := by change ⟪u 0, u 0⟫_ℝ = 2; rw [real_inner_self_eq_norm_sq]; exact (hu_mem 0).2
        have h11 : gramMatrix u 1 1 = 2 := by change ⟪u 1, u 1⟫_ℝ = 2; rw [real_inner_self_eq_norm_sq]; exact (hu_mem 1).2
        have h22 : gramMatrix u 2 2 = 2 := by change ⟪u 2, u 2⟫_ℝ = 2; rw [real_inner_self_eq_norm_sq]; exact (hu_mem 2).2
        have h10 : gramMatrix u 1 0 = gramMatrix u 0 1 := by change ⟪u 1, u 0⟫_ℝ = ⟪u 0, u 1⟫_ℝ; exact real_inner_comm _ _
        have h20 : gramMatrix u 2 0 = gramMatrix u 0 2 := by change ⟪u 2, u 0⟫_ℝ = ⟪u 0, u 2⟫_ℝ; exact real_inner_comm _ _
        have h21 : gramMatrix u 2 1 = gramMatrix u 1 2 := by change ⟪u 2, u 1⟫_ℝ = ⟪u 1, u 2⟫_ℝ; exact real_inner_comm _ _
        have hdet_pos : 0 < (gramMatrix u).det := by
          have hw0 : 0 ≤ (gramMatrix w_perp).det := by
            rw [Matrix.det_fin_one]; change 0 ≤ ⟪w_perp 0, w_perp 0⟫_ℝ; exact real_inner_self_nonneg
          nlinarith
        rw [Matrix.det_fin_three] at hdet_pos ⊢
        rw [h00, h11, h22, h10, h20, h21] at hdet_pos ⊢
        simp only [gramMatrix, Matrix.of_apply] at hdet_pos ⊢
        rcases hu_ip 0 1 (by decide) with h01 | h01 <;>
          rcases hu_ip 0 2 (by decide) with h02 | h02 <;>
          rcases hu_ip 1 2 (by decide) with h12 | h12 <;>
          (rw [h01, h02, h12] at hdet_pos ⊢; linarith)
      have hdet_w_eq : (gramMatrix w_perp).det = ‖w_perp 0‖ ^ 2 := by
        rw [Matrix.det_fin_one]; change ⟪w_perp 0, w_perp 0⟫_ℝ = _; exact real_inner_self_eq_norm_sq _
      have hlb := hproj_lb (fun _ => 1) (by intro h; exact one_ne_zero (congr_fun h 0))
      have hsum1 : ∑ i : Fin 1, (((1 : ℤ) : ℝ) • w_perp i) = w_perp 0 := by simp
      rw [hsum1] at hlb
      rw [hdet_w_eq] at hdet_prod
      nlinarith
  -- Step 4: r = 4, so u : Fin 4 → E4 is a ℤ-basis of M with det(gramMatrix u) = 9!
  subst hr_eq4
  have hu_span : latticeSpan u = latticeSpan b := by
    ext v; constructor
    · rintro ⟨c, rfl⟩
      apply mem_latticeSpan_of_mem_zspan
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [← zsmul_eq_real_smul]; exact Submodule.smul_mem _ _ (mem_zspan_of_mem_latticeSpan (hu_mem j).1)
    · intro hv
      have hu_top : Submodule.span ℝ (Set.range u) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hu_lin, Fintype.card_fin, finrank_euclideanSpace_fin]
      exact hu_prim v hv (hu_top ▸ Submodule.mem_top)
  have hu_det : (gramMatrix u).det = 9 := by
    rw [gramMatrix_det_eq_of_latticeSpan_eq hb.1 hu_lin hu_span, hdet]
  have hbool : ∀ i j : Fin 4, i ≠ j → ∃ e : Bool, ⟪u i, u j⟫_ℝ = if e then -1 else 0 := fun i j hij => by
    rcases hu_ip i j hij with h0 | h1
    · exact ⟨false, by simpa using h0⟩
    · exact ⟨true, by simpa using h1⟩
  obtain ⟨e01, h01⟩ := hbool 0 1 (by decide)
  obtain ⟨e02, h02⟩ := hbool 0 2 (by decide)
  obtain ⟨e03, h03⟩ := hbool 0 3 (by decide)
  obtain ⟨e12, h12⟩ := hbool 1 2 (by decide)
  obtain ⟨e13, h13⟩ := hbool 1 3 (by decide)
  obtain ⟨e23, h23⟩ := hbool 2 3 (by decide)
  have hG_mat : gramMatrix u =
      !![(2 : ℝ), (if e01 then -1 else 0), (if e02 then -1 else 0), (if e03 then -1 else 0);
         (if e01 then -1 else 0), 2, (if e12 then -1 else 0), (if e13 then -1 else 0);
         (if e02 then -1 else 0), (if e12 then -1 else 0), 2, (if e23 then -1 else 0);
         (if e03 then -1 else 0), (if e13 then -1 else 0), (if e23 then -1 else 0), 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp [gramMatrix]
    all_goals first
      | (rw [real_inner_self_eq_norm_sq]; exact (hu_mem _).2)
      | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
      | (rw [real_inner_comm]; exact h01) | (rw [real_inner_comm]; exact h02)
      | (rw [real_inner_comm]; exact h03) | (rw [real_inner_comm]; exact h12)
      | (rw [real_inner_comm]; exact h13) | (rw [real_inner_comm]; exact h23)
  have hsym_eq : (sym4Det e01 e02 e03 e12 e13 e23 : ℝ) = (gramMatrix u).det := by
    rw [hG_mat, gram4_det_formula]
    unfold sym4Det
    cases e01 <;> cases e02 <;> cases e03 <;> cases e12 <;> cases e13 <;> cases e23 <;> norm_num
  have hsym9 : sym4Det e01 e02 e03 e12 e13 e23 = 9 := by
    exact_mod_cast hsym_eq.trans hu_det
  rcases sym4Det_eq_9_iff e01 e02 e03 e12 e13 e23 hsym9 with
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact perm_neg_A2_A2 hu_span (fun j => (hu_mem j).2) 0 1 2 3 (by decide)
      (by simpa using h01) (by simpa using h23)
      (by simpa using h02) (by simpa using h03) (by simpa using h12) (by simpa using h13)
  · exact perm_neg_A2_A2 hu_span (fun j => (hu_mem j).2) 0 2 1 3 (by decide)
      (by simpa using h02) (by simpa using h13)
      (by simpa using h01) (by simpa using h03) (by rw [real_inner_comm]; simpa using h12) (by simpa using h23)
  · exact perm_neg_A2_A2 hu_span (fun j => (hu_mem j).2) 0 3 1 2 (by decide)
      (by simpa using h03) (by simpa using h12)
      (by simpa using h01) (by simpa using h02) (by rw [real_inner_comm]; simpa using h13)
      (by rw [real_inner_comm]; simpa using h23)

/-- If `a` has isolated origin mass `ρ ≠ 0`, then `0 ∈ ArraySupp a`. -/
lemma origin_mem_arraySupp_of_isolated_ne_zero {d : ℕ} {a : (Fin d → ℤ) → ℤ} {ρ : ℝ}
    (hIso : HasIsolatedOriginMass a ρ) (hρ : ρ ≠ 0) : (0 : Fin d → ℝ) ∈ ArraySupp a := by
  intro hnot
  obtain ⟨r₁, hr₁, hpair⟩ := hIso
  obtain ⟨r₂, hr₂, hzero⟩ := hnot
  let δ : ℝ := min (min r₁ r₂) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (lt_min hr₁ hr₂) (by norm_num)
  have hδ_le4 : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_le1 : δ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le2 : δ ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hsin_pos : 0 < Real.sin (Real.pi * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  let s0 : ℝ := Real.sin (Real.pi * δ) ^ 2
  have hs0_pos : 0 < s0 := sq_pos_of_pos hsin_pos
  let bump : ContDiffBump (0 : ℝ) :=
    { rIn := s0 / 2
      rOut := s0
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let φ : (Fin d → ℝ) → ℂ := fun x =>
    ∏ i : Fin d, ((bump (Real.sin (Real.pi * x i) ^ 2) : ℝ) : ℂ)
  have hneg1_sq : ∀ n : ℤ, ((-1 : ℝ) ^ n) ^ 2 = 1 := fun n => by
    have h1 : ((-1 : ℝ) ^ n) ^ 2 = ((-1 : ℝ) ^ (2 : ℕ)) ^ n := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    rw [h1]; norm_num
  have hφ_smooth : SmoothPeriodic φ := by
    refine ⟨?_, fun x m => ?_⟩
    · have hprod : ∀ s : Finset (Fin d),
          ContDiff ℝ ∞ (fun x : Fin d → ℝ =>
            ∏ i ∈ s, ((bump (Real.sin (Real.pi * x i) ^ 2) : ℝ) : ℂ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp only [Finset.prod_empty]; exact contDiff_const
        | insert a s ha ih =>
          simp only [Finset.prod_insert ha]
          have ha_cd : ContDiff ℝ ∞ (fun x : Fin d → ℝ =>
              ((bump (Real.sin (Real.pi * x a) ^ 2) : ℝ) : ℂ)) := by
            have h1 : ContDiff ℝ ∞ (fun x : Fin d → ℝ => Real.sin (Real.pi * x a) ^ 2) :=
              ((Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin d => ℝ) a))).pow 2)
            exact Complex.ofRealCLM.contDiff.comp (bump.contDiff.comp h1)
          exact ha_cd.mul ih
      exact hprod Finset.univ
    · refine Finset.prod_congr rfl fun i _ => ?_
      congr 2
      have harg : Real.pi * (x i + (m i : ℝ)) = Real.pi * x i + (m i : ℝ) * Real.pi := by ring
      rw [harg, Real.sin_add_int_mul_pi, mul_pow, hneg1_sq, one_mul]
  have hφ_supp : ∀ y : Fin d → ℝ, φ y ≠ 0 → ∃ m : Fin d → ℤ, ∀ i, |y i - (m i : ℝ)| < δ := by
    intro y hy
    refine ⟨fun i => round (y i), fun i => ?_⟩
    have hi_ne : bump (Real.sin (Real.pi * y i) ^ 2) ≠ 0 := by
      intro h0
      apply hy
      dsimp only [φ]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
    have hlt_s0 : Real.sin (Real.pi * y i) ^ 2 < s0 := by
      by_contra hge; push Not at hge
      have hdist : bump.rOut ≤ dist (Real.sin (Real.pi * y i) ^ 2) 0 := by
        simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg (Real.sin (Real.pi * y i))), bump] using hge
      exact hi_ne (bump.zero_of_le_dist hdist)
    let t : ℝ := |y i - (round (y i) : ℝ)|
    have ht0 : 0 ≤ t := abs_nonneg _
    have ht_half : t ≤ 1 / 2 := by simpa [t, abs_sub_comm] using abs_sub_round (y i)
    have hsin_eq : Real.sin (Real.pi * y i) ^ 2 = Real.sin (Real.pi * t) ^ 2 := by
      have h1 : Real.pi * y i = Real.pi * (y i - (round (y i) : ℝ)) + (round (y i) : ℝ) * Real.pi := by ring
      rw [h1, Real.sin_add_int_mul_pi, mul_pow, hneg1_sq, one_mul]
      rcases abs_cases (y i - (round (y i) : ℝ)) with ⟨ht_eq, _⟩ | ⟨ht_eq, _⟩
      · dsimp only [t]; rw [ht_eq]
      · dsimp only [t]; rw [ht_eq, mul_neg, Real.sin_neg]; ring
    rw [hsin_eq] at hlt_s0
    have hsin_t_nn : 0 ≤ Real.sin (Real.pi * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hsin_lt : Real.sin (Real.pi * t) < Real.sin (Real.pi * δ) := by
      by_contra hge; push Not at hge
      have : s0 ≤ Real.sin (Real.pi * t) ^ 2 := by
        dsimp only [s0]; nlinarith
      linarith
    by_contra hge; push Not at hge
    have hle : Real.sin (Real.pi * δ) ≤ Real.sin (Real.pi * t) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos]) (mul_le_mul_of_nonneg_left hge Real.pi_pos.le)
    linarith
  have h1 : arrayPairing a φ = (ρ : ℂ) * φ 0 :=
    hpair φ hφ_smooth fun y hy => by
      obtain ⟨m, hm⟩ := hφ_supp y hy
      exact ⟨m, fun i => lt_of_lt_of_le (hm i) hδ_le1⟩
  have h2 : arrayPairing a φ = 0 :=
    hzero φ hφ_smooth fun y hy => by
      obtain ⟨m, hm⟩ := hφ_supp y hy
      exact ⟨m, fun i => by simpa only [Pi.zero_apply, zero_add] using lt_of_lt_of_le (hm i) hδ_le2⟩
  have hφ0 : φ 0 = 1 := by
    dsimp only [φ]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity : (0 : ℝ) ≤ bump.rIn))]
  rw [hφ0, mul_one, h2] at h1
  exact hρ (Complex.ofReal_eq_zero.mp h1.symm)

/-- **§4 Exclusion of covolume 3 at the unit gap:** No bounded integer array on `M / 2`
with covolume `3` can have isolated origin mass `3 / 32` and the unit Fourier gap on `2M*`. -/
theorem sec4_covol3_excluded
    (hG : G_LatticeMinBounds) (hAK : AK_RootLatticeStructure)
    (hAQ : AQ_FiniteAlphabetSpectrum) (hPD : PrimeDenomLemmaStmt)
    (b : Fin 4 → E4) (hb : EvenIntegralBasis b) (hdet : (gramMatrix b).det = 9)
    (a : (Fin 4 → ℤ) → ℤ) (hB : ∃ B : ℕ, ∀ v, |a v| ≤ (B : ℤ))
    (hIso : HasIsolatedOriginMass a (3 / 32))
    (hGap : ArrayHasUnitGapForBasis b hb.1 a) : False := by
  obtain ⟨b', hb'_lin, hspan, hG'⟩ := sec4_covol3_lattice hG hAK b hb hdet
  -- Express b' in terms of b and b in terms of b': unimodular integer matrices U, V
  have hU_ex : ∀ j : Fin 4, ∃ n : Fin 4 → ℤ, b' j = latticeShift b n := fun j => by
    have hj : b' j ∈ latticeSpan b := by
      rw [← hspan]; exact ⟨Pi.single j 1, by unfold latticeShift; simp [Pi.single_apply]⟩
    exact hj
  have hV_ex : ∀ j : Fin 4, ∃ n : Fin 4 → ℤ, b j = latticeShift b' n := fun j => by
    have hj : b j ∈ latticeSpan b' := by
      rw [hspan]; exact ⟨Pi.single j 1, by unfold latticeShift; simp [Pi.single_apply]⟩
    exact hj
  choose U hU using hU_ex
  choose V hV using hV_ex
  -- Dual basis relation: b*_i = ∑ j, U j i • b'*_j!
  have hdual_rel : ∀ i : Fin 4,
      dualBasis b hb.1 i = ∑ j : Fin 4, (U j i : ℝ) • dualBasis b' hb'_lin j := by
    intro i
    let diff : E4 := dualBasis b hb.1 i - ∑ j : Fin 4, (U j i : ℝ) • dualBasis b' hb'_lin j
    have horth : ∀ k : Fin 4, ⟪diff, b' k⟫_ℝ = 0 := fun k => by
      dsimp only [diff]
      rw [inner_sub_left, sum_inner]
      have h1 : ⟪dualBasis b hb.1 i, b' k⟫_ℝ = (U k i : ℝ) := by
        rw [hU k]; unfold latticeShift; rw [inner_sum]
        simp only [real_inner_smul_right, dualBasis_inner, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have h2 : ∑ j : Fin 4, ⟪(U j i : ℝ) • dualBasis b' hb'_lin j, b' k⟫_ℝ = (U k i : ℝ) := by
        simp only [real_inner_smul_left, dualBasis_inner, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [h1, h2, sub_self]
    have htop : Submodule.span ℝ (Set.range b') = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hb'_lin, Fintype.card_fin, finrank_euclideanSpace_fin]
    have h0 : ⟪diff, diff⟫_ℝ = 0 := by
      refine Submodule.span_induction (p := fun y _ => ⟪diff, y⟫_ℝ = 0) ?_ ?_ ?_ ?_ (htop ▸ Submodule.mem_top)
      · rintro _ ⟨k, rfl⟩; exact horth k
      · exact inner_zero_right _
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro s x _ hx; rw [real_inner_smul_right, hx, mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  -- Inverse integer change-of-basis identity: ∑ i, U k i * V i j = δ_{k, j}
  have hUV_id : ∀ k j : Fin 4, ∑ i : Fin 4, U k i * V i j = if k = j then 1 else 0 := by
    intro k j
    have h1 : ⟪dualBasis b' hb'_lin j, b' k⟫_ℝ = if k = j then 1 else 0 := by
      rw [dualBasis_inner]; by_cases h : k = j <;> simp [h, eq_comm]
    have h2 : b' k = ∑ j' : Fin 4, (∑ i : Fin 4, (U k i : ℝ) * (V i j' : ℝ)) • b' j' := by
      calc b' k = ∑ i : Fin 4, (U k i : ℝ) • b i := hU k
        _ = ∑ i : Fin 4, (U k i : ℝ) • ∑ j' : Fin 4, (V i j' : ℝ) • b' j' :=
          Finset.sum_congr rfl fun i _ => by rw [hV i]; rfl
        _ = ∑ i : Fin 4, ∑ j' : Fin 4, ((U k i : ℝ) * (V i j' : ℝ)) • b' j' :=
          Finset.sum_congr rfl fun i _ => by rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j' _ => by rw [smul_smul]
        _ = ∑ j' : Fin 4, (∑ i : Fin 4, (U k i : ℝ) * (V i j' : ℝ)) • b' j' := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ => (Finset.sum_smul).symm
    have h3 := congr_arg (fun v => ⟪dualBasis b' hb'_lin j, v⟫_ℝ) h2
    rw [h1, inner_sum] at h3
    simp only [real_inner_smul_right, dualBasis_inner, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h3
    have hR : (∑ i : Fin 4, (U k i : ℝ) * (V i j : ℝ)) = if k = j then 1 else 0 := h3.symm
    by_cases hkj : k = j
    · subst hkj; simp only [↓reduceIte] at hR ⊢; exact_mod_cast hR
    · simp only [hkj, ↓reduceIte] at hR ⊢; exact_mod_cast hR
  -- Gram matrix of dualBasis b' = (A₂ ⊕ A₂)⁻¹ = (1/3) * !![2, -1, 0, 0; -1, 2, 0, 0; 0, 0, 2, -1; 0, 0, -1, 2]
  have hG'_inv : gramMatrix (dualBasis b' hb'_lin) =
      !![(2 / 3 : ℝ), -1 / 3, 0, 0;
         -1 / 3, 2 / 3, 0, 0;
         0, 0, 2 / 3, -1 / 3;
         0, 0, -1 / 3, 2 / 3] := by
    rw [gramMatrix_dualBasis b' hb'_lin]
    apply Matrix.inv_eq_right_inv
    rw [hG']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  -- Norm-squared formula in dualBasis b': ‖∑ j, 2 * z_j • b'*_j‖² = (8/3) * (qTri z0 z1 + qTri z2 z3)
  have hnorm_dual' : ∀ z : Fin 4 → ℝ,
      ‖∑ j : Fin 4, (2 * z j) • dualBasis b' hb'_lin j‖ ^ 2 =
        (8 / 3 : ℝ) * (qTri (z 0) (z 1) + qTri (z 2) (z 3)) := by
    intro z
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
    have hg : ∀ i j : Fin 4, ⟪dualBasis b' hb'_lin i, dualBasis b' hb'_lin j⟫_ℝ =
        gramMatrix (dualBasis b' hb'_lin) i j := fun _ _ => rfl
    simp only [hg, hG'_inv, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    unfold qTri; ring
  -- Define the 3 order-2 integer characters χ₀, χ₁, χ₂ on ℝ⁴/ℤ⁴ from the first A₂ block!
  let χ : Fin 3 → Fin 4 → ℤ := ![fun i => U 0 i, fun i => U 1 i, fun i => U 0 i - U 1 i]
  -- Every 2-primary point x ∈ ArraySupp a is covered by one of (χ r, 1)!
  have hcov : ∀ (x : Fin 4 → ℝ) (m : ℕ), 1 ≤ m → x ∈ ArraySupp a → HasTorusOrder x (2 ^ m) →
      ∃ r : Fin 3, PrimeTestCovers 2 (χ r) 1 x := by
    intro x m hm hx_supp hx_ord
    let y : Fin 4 → ℝ := fun j => ∑ i : Fin 4, (U j i : ℝ) * x i
    -- 2^m * y j ∈ ℤ for every j
    have hy_dyad : ∀ j : Fin 4, ∃ q : ℤ, ((2 ^ m : ℕ) : ℝ) * y j = (q : ℝ) := fun j => by
      choose z hz using hx_ord.2.1
      refine ⟨∑ i : Fin 4, U j i * z i, ?_⟩
      dsimp only [y]; rw [Finset.mul_sum]; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := hz i
      push_cast at hi ⊢
      rw [mul_left_comm, hi]
    -- For every odd k and every integer tuple m', 3/8 ≤ qTri(k*y0 - m'0, k*y1 - m'1) + qTri(k*y2 - m'2, k*y3 - m'3)
    have hgap_y : ∀ (k : ℕ), Odd k → ∀ m' : Fin 4 → ℤ,
        (3 / 8 : ℝ) ≤ qTri ((k : ℝ) * y 0 - (m' 0 : ℝ)) ((k : ℝ) * y 1 - (m' 1 : ℝ)) +
          qTri ((k : ℝ) * y 2 - (m' 2 : ℝ)) ((k : ℝ) * y 3 - (m' 3 : ℝ)) := by
      intro k hk m'
      have hcop : Nat.Coprime k (2 ^ m) :=
        Nat.Coprime.pow_right m (Nat.coprime_two_right.mpr hk)
      have hkx_supp : (fun i => (k : ℝ) * x i) ∈ ArraySupp a :=
        (hAQ 4 a hB).2 x (2 ^ m) k hx_supp hx_ord hcop
      have hkx_notint : ∃ i : Fin 4, ∀ z : ℤ, (k : ℝ) * x i ≠ (z : ℝ) := by
        by_contra hall; push Not at hall
        choose zk hzk using hall
        choose zm hzm using hx_ord.2.1
        have hbez := Nat.gcd_eq_gcd_ab k (2 ^ m)
        rw [hcop.gcd_eq_one] at hbez
        have hx_int : ∀ i : Fin 4, ∃ z : ℤ, ((1 : ℕ) : ℝ) * x i = (z : ℝ) := fun i => by
          refine ⟨Nat.gcdA k (2 ^ m) * zk i + Nat.gcdB k (2 ^ m) * zm i, ?_⟩
          have h1 : (1 : ℝ) = (k : ℝ) * (Nat.gcdA k (2 ^ m) : ℝ) + ((2 ^ m : ℕ) : ℝ) * (Nat.gcdB k (2 ^ m) : ℝ) := by
            exact_mod_cast hbez
          have h2 : (1 : ℝ) * x i = (Nat.gcdA k (2 ^ m) : ℝ) * ((k : ℝ) * x i) +
              (Nat.gcdB k (2 ^ m) : ℝ) * (((2 ^ m : ℕ) : ℝ) * x i) := by
            have := congrArg (· * x i) h1; linarith
          rw [Nat.cast_one, h2, hzk i, hzm i]; push_cast; ring
        have hlt : 1 < 2 ^ m := calc 1 < 2 := by norm_num
          _ = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
        exact hx_ord.2.2 1 one_pos hlt hx_int
      -- Pull m' back to b-coordinates: mm i := ∑ j, V i j * m' j
      let mm : Fin 4 → ℤ := fun i => ∑ j : Fin 4, V i j * m' j
      have hgap1 := hGap (fun i => (k : ℝ) * x i) hkx_supp hkx_notint mm
      have hvec_eq : (∑ i : Fin 4, (2 * ((k : ℝ) * x i - (mm i : ℝ))) • dualBasis b hb.1 i) =
          ∑ j : Fin 4, (2 * ((k : ℝ) * y j - (m' j : ℝ))) • dualBasis b' hb'_lin j := by
        calc ∑ i : Fin 4, (2 * ((k : ℝ) * x i - (mm i : ℝ))) • dualBasis b hb.1 i
            = ∑ i : Fin 4, (2 * ((k : ℝ) * x i - (mm i : ℝ))) •
                ∑ j : Fin 4, (U j i : ℝ) • dualBasis b' hb'_lin j :=
              Finset.sum_congr rfl fun i _ => by rw [hdual_rel i]
          _ = ∑ j : Fin 4, (∑ i : Fin 4, (2 * ((k : ℝ) * x i - (mm i : ℝ))) * (U j i : ℝ)) •
                dualBasis b' hb'_lin j := by
              conv_lhs => arg 2; ext i; rw [Finset.smul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]
          _ = ∑ j : Fin 4, (2 * ((k : ℝ) * y j - (m' j : ℝ))) • dualBasis b' hb'_lin j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              congr 1
              have hmm_sum : ∑ i : Fin 4, (mm i : ℝ) * (U j i : ℝ) = (m' j : ℝ) := by
                dsimp only [mm]
                have h1 : ∑ i : Fin 4, ((∑ l : Fin 4, V i l * m' l : ℤ) : ℝ) * (U j i : ℝ) =
                    ∑ l : Fin 4, (m' l : ℝ) * (∑ i : Fin 4, (U j i : ℝ) * (V i l : ℝ)) := by
                  simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun l _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
                rw [h1]
                have h2 : ∀ l : Fin 4, (∑ i : Fin 4, (U j i : ℝ) * (V i l : ℝ)) = if j = l then 1 else 0 := fun l => by
                  have := hUV_id j l
                  by_cases hjl : j = l
                  · subst hjl; simp only [↓reduceIte] at this ⊢; exact_mod_cast this
                  · simp only [hjl, ↓reduceIte] at this ⊢; exact_mod_cast this
                simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              dsimp only [y]
              have h3 : ∑ i : Fin 4, (2 * ((k : ℝ) * x i - (mm i : ℝ))) * (U j i : ℝ) =
                  2 * ((k : ℝ) * (∑ i : Fin 4, (U j i : ℝ) * x i) - ∑ i : Fin 4, (mm i : ℝ) * (U j i : ℝ)) := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
              rw [h3, hmm_sum]
      rw [hvec_eq, hnorm_dual'] at hgap1
      linarith
    -- Now prove TriHasHalf (y 0) (y 1) by contradiction!
    have hhalf01 : TriHasHalf (y 0) (y 1) := by
      by_contra hno01
      by_cases hhalf23 : TriHasHalf (y 2) (y 3)
      · -- Factor 1 has no half -> some odd k has Q < 1/8; factor 2 has a half -> Q ≤ 1/4!
        obtain ⟨k, hk, i0, i1, hlt⟩ :=
          tri_torus_no_half_min (y 0) (y 1) ⟨m, hy_dyad 0, hy_dyad 1⟩ hno01
        obtain ⟨i2, i3, hle⟩ := tri_torus_half_le (y 2) (y 3) hhalf23 k hk
        have hlb := hgap_y k hk ![i0, i1, i2, i3]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hlb
        linarith
      · -- Neither factor has a half -> average over odd k < 2^m is < 3/16 + 3/16 = 3/8!
        obtain ⟨f1, hf1, hsum1⟩ := tri_torus_no_half_avg m hm (y 0) (y 1) (hy_dyad 0) (hy_dyad 1) hno01
        obtain ⟨f2, hf2, hsum2⟩ := tri_torus_no_half_avg m hm (y 2) (y 3) (hy_dyad 2) (hy_dyad 3) hhalf23
        have hterm : ∀ r ∈ Finset.range (2 ^ (m - 1)), (3 / 8 : ℝ) ≤ f1 (2 * r + 1) + f2 (2 * r + 1) := by
          intro r _
          have hk : Odd (2 * r + 1) := ⟨r, rfl⟩
          obtain ⟨i0, i1, hle1⟩ := hf1 (2 * r + 1) hk
          obtain ⟨i2, i3, hle2⟩ := hf2 (2 * r + 1) hk
          have hlb := hgap_y (2 * r + 1) hk ![i0, i1, i2, i3]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hlb
          linarith
        have hsum_lb : (3 / 8 : ℝ) * ((2 ^ (m - 1) : ℕ) : ℝ) ≤
            (∑ r ∈ Finset.range (2 ^ (m - 1)), f1 (2 * r + 1)) +
            (∑ r ∈ Finset.range (2 ^ (m - 1)), f2 (2 * r + 1)) := by
          rw [← Finset.sum_add_distrib]
          calc (3 / 8 : ℝ) * ((2 ^ (m - 1) : ℕ) : ℝ)
              = ∑ _r ∈ Finset.range (2 ^ (m - 1)), (3 / 8 : ℝ) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            _ ≤ ∑ r ∈ Finset.range (2 ^ (m - 1)), (f1 (2 * r + 1) + f2 (2 * r + 1)) :=
                Finset.sum_le_sum hterm
        linarith
    rcases hhalf01 with h0 | h1 | h01
    · refine ⟨0, le_rfl, ?_⟩
      simpa only [χ, Fin.isValue, Matrix.cons_val_zero, pow_one, y] using h0
    · refine ⟨1, le_rfl, ?_⟩
      simpa only [χ, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, pow_one, y] using h1
    · refine ⟨2, le_rfl, ?_⟩
      have heq : (∑ i : Fin 4, (χ 2 i : ℝ) * x i) = y 0 - y 1 := by
        dsimp only [χ, y]
        simp only [Fin.isValue, Matrix.cons_val, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
      simpa only [heq, pow_one] using h01
  -- Apply the Prime Denominator Lemma with p = 2, k = 3!
  have h0_mem : (0 : Fin 4 → ℝ) ∈ ArraySupp a :=
    origin_mem_arraySupp_of_isolated_ne_zero hIso (by norm_num)
  obtain ⟨q, hq_eq, hq_val⟩ :=
    hPD 4 a (3 / 32) 2 3 χ (fun _ => 1) Nat.prime_two (fun _ => le_rfl) hB
      (hAQ 4 a hB).1 h0_mem hIso hcov
  have hq32 : q = 3 / 32 := by
    have : (q : ℝ) = ((3 / 32 : ℚ) : ℝ) := by push_cast; exact hq_eq
    exact_mod_cast this
  rw [hq32] at hq_val
  have hden : (3 / 32 : ℚ).den = 32 := by norm_num
  rw [hden] at hq_val
  have hval32 : padicValNat 2 32 = 5 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [Nat.padicValNat_def, show (32 : ℕ) = 2 ^ 5 by norm_num]
    exact Nat.multiplicity_prime_pow 5
  omega

end HalfIntegralGap.Sec4Covol3
