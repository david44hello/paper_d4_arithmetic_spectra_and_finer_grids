-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Sec3Step
public import AllOrdersGap.Sec3Start
public import AllOrdersGap.Sec2Planar
public import AllOrdersGap.Symmetry

/-!
# Rank-one and rank-two sections in the projection argument

The slicing point y determines the steps. The estimates concern x, which
can have a different restricted order on the same section.
-/

@[expose] public section
noncomputable section
namespace AllOrdersGap.Sec3Projections

open scoped InnerProductSpace
open Module

variable {y x : E4} {n : ℕ} {T : Slice y}

private lemma step_v_ne (Z : T.Step) : Z.v ≠ 0 := by
  intro h
  exact Z.pair_ne (by rw [h, inner_zero_left])

/-- At the last step the complementary section is zero, so the split is exact. -/
private lemma step_spans (Z : T.Step) (hdim : finrank ℝ T.W = 1) :
    ∀ w ∈ T.S, ∃ a : ℤ, w = (a : ℝ) • Z.v := by
  intro w hw
  obtain ⟨a, ha⟩ := Z.split w hw
  have hm := Z.next.mem _ ha
  rw [Submodule.finrank_eq_zero.mp (Z.dim (m := 0) hdim)] at hm
  exact ⟨a, sub_eq_zero.mp hm⟩

/-- The second vector is orthogonal to the first shortest direction,
whereas the first vector pairs nontrivially with it. -/
private lemma plane_basis (hdim : finrank ℝ T.W = 2) :
    ∃ u₁ u₂ : E4, u₁ ∈ D4 ∧ u₂ ∈ D4 ∧ LinearIndependent ℝ ![u₁, u₂] ∧
      T.S = {v | ∃ a b : ℤ, v = (a : ℝ) • u₁ + (b : ℝ) • u₂} := by
  obtain ⟨Z⟩ := T.step (by omega)
  have h₁ := Z.dim (m := 1) hdim
  obtain ⟨Y⟩ := Z.next.step (by omega)
  refine ⟨Z.v, Y.v, T.sub Z.hv, Z.next.sub Y.hv, ?_, ?_⟩
  · refine linearIndependent_fin2.mpr ⟨step_v_ne Y, ?_⟩
    intro a ha
    change a • Y.v = Z.v at ha
    apply Z.pair_ne
    rw [← ha, real_inner_smul_left, Y.hv.2, mul_zero]
  · ext w
    constructor
    · intro hw
      obtain ⟨a, ha⟩ := Z.split w hw
      obtain ⟨b, hb⟩ := step_spans Y h₁ _ ha
      exact ⟨a, b, sub_eq_iff_eq_add'.mp hb⟩
    · rintro ⟨a, b, rfl⟩
      simpa only [Int.cast_neg, neg_smul, sub_neg_eq_add, zero_add] using
        T.submul _ (T.submul _ T.zero _ Z.hv (-a)) _ Y.hv.1 (-b)

theorem rankTwo (hobs : Obstruction x n) (hAV : AV_Rank12AndScalarMean)
    (hAVr : AV_RootPhaseExclusions) (hdim : Module.finrank ℝ T.W = 2) :
    ProjDistSqLe T.S x n (17/144) := by
  exact hAV.2.1 x n T.S hobs.1.1 hobs.1.2.1 (hAVr x n hobs) (plane_basis hdim)

theorem rankTwoPrime (hobs : Obstruction x n) (hAV : AV_Rank12AndScalarMean)
    (hAVr : AV_RootPhaseExclusions) (hdim : Module.finrank ℝ T.W = 2)
    (hex : ∃ d : ℕ, RestrictedOrder T.S x d ∧ ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ p ∣ d) :
    ProjDistSqLe T.S x n (19/180) := by
  obtain ⟨d, hd, hp⟩ := hex
  exact Sec2Planar.general_order_rank2_19_180 hAV hobs.1.1 hobs.1.2.1
    (hAVr x n hobs) (plane_basis hdim) hd hp

/-- Nonzero checkerboard vectors have positive even squared length. -/
private lemma line_lengths {v : E4} (hv : v ∈ D4) (hne : v ≠ 0) :
    ‖v‖ ^ 2 = 2 ∨ 4 ≤ ‖v‖ ^ 2 := by
  obtain ⟨z, hz, heven⟩ := hv
  have heq : ‖v‖ ^ 2 = ((∑ i, z i ^ 2 : ℤ) : ℝ) := by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, hz]
  have hpos := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [heq] at hpos ⊢
  have hpos' : (0 : ℤ) < ∑ i, z i ^ 2 := by exact_mod_cast hpos
  have he : Even (∑ i, (z i ^ 2 - z i)) := by
    rw [even_iff_two_dvd]
    refine Finset.dvd_sum fun i _ => ?_
    simpa only [mul_sub, mul_one, sq] using
      even_iff_two_dvd.mp (Int.even_mul_pred_self (z i))
  rw [Finset.sum_sub_distrib] at he
  have hpar := Int.even_iff.mp (he.add heven)
  exact_mod_cast (show (∑ i, z i ^ 2) = 2 ∨ 4 ≤ ∑ i, z i ^ 2 by omega)

private lemma line_estimate (Z : T.Step) (hdim : finrank ℝ T.W = 1)
    {c C : ℝ} (h : ProjDistSqLe {Z.v} x n c) (hle : c ≤ C) :
    ProjDistSqLe T.S x n C := by
  obtain ⟨k, hk, z, hz, hzle⟩ := h
  refine ⟨k, hk, z, ?_, hzle.trans hle⟩
  obtain ⟨m, hm⟩ := hz Z.v rfl
  intro w hw
  obtain ⟨a, rfl⟩ := step_spans Z hdim w hw
  refine ⟨a * m, ?_⟩
  rw [real_inner_smul_left, real_inner_smul_left, hm, Int.cast_mul]
  ring

theorem rankOne (hobs : Obstruction x n) (hAV : AV_Rank12AndScalarMean)
    (hAVr : AV_RootPhaseExclusions) (hdim : Module.finrank ℝ T.W = 1) :
    ProjDistSqLe T.S x n (1/16) := by
  obtain ⟨Z⟩ := T.step (by omega)
  have hv := T.sub Z.hv
  have hne := step_v_ne Z
  obtain ⟨hgen, hroot⟩ := hAV.1 x n Z.v hobs.1.1 hobs.1.2.1 (hAVr x n hobs) hv hne
  rcases line_lengths hv hne with he | hle
  · exact line_estimate Z hdim (hroot ⟨hv, he⟩) (by norm_num)
  · exact line_estimate Z hdim hgen (one_div_le_one_div_of_le (by norm_num) (by linarith))

/-- A common factor of the numerator and denominator would shorten
the period on the generator and hence on the entire line. -/
private lemma line_coprime (Z : T.Step) (hdim : finrank ℝ T.W = 1)
    {d : ℕ} (hd : RestrictedOrder T.S x d)
    {m : ℤ} (hm : (d : ℝ) * ⟪Z.v, x⟫_ℝ = m) : IsCoprime m (d : ℤ) := by
  apply IsRelPrime.isCoprime
  rintro g ⟨a, ha⟩ ⟨r, hr⟩
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.1.ne'
  have hgr : g * r ≠ 0 := hr ▸ hd0
  have hg : (g : ℝ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hgr
  have hrx : (r : ℝ) * ⟪Z.v, x⟫_ℝ = a := by
    apply mul_left_cancel₀ hg
    rw [← mul_assoc, ← Int.cast_mul, ← hr, Int.cast_natCast, hm, ha, Int.cast_mul]
  have hper : Per T.S x r := by
    intro w hw
    obtain ⟨b, rfl⟩ := step_spans Z hdim w hw
    refine ⟨b * a, ?_⟩
    rw [real_inner_smul_left, Int.cast_mul, ← hrx]
    ring
  obtain ⟨q, hq⟩ := (restricted_iff hd r).mp hper
  apply isUnit_iff_dvd_one.mpr
  refine ⟨q, mul_right_cancel₀ (right_ne_zero_of_mul hgr) ?_⟩
  rw [one_mul, mul_right_comm, ← hr, ← hq]

/-- Lift a modular inverse, retaining the exact integer correction. -/
private lemma lift_inverse {m : ℤ} {d : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hdn : d ∣ n) (hc : IsCoprime m (d : ℤ)) :
    ∃ k : ℕ, Nat.Coprime k n ∧ ∃ c : ℤ, (k : ℤ) * m + c * d = 1 := by
  obtain ⟨a, b, hab⟩ := hc
  let u := (a % (d : ℤ)).toNat
  have hu : (u : ℤ) + d * (a / d) = a := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg a (by positivity : (d : ℤ) ≠ 0))]
    exact Int.emod_add_mul_ediv _ _
  rw [← hu] at hab
  have hu' : Nat.Coprime u d := by
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨m, b + (a / d) * m, ?_⟩
    linear_combination hab
  obtain ⟨k, hk, he⟩ := Symmetry.exists_coprime_lift hd hn hdn hu'
  obtain ⟨q, hq⟩ := Nat.modEq_iff_dvd.mp he
  refine ⟨k, hk, b + (a / d + q) * m, ?_⟩
  linear_combination hab - m * hq

/-- A phase of order d on the generator can be reduced to 1/d by a unit
modulo n. This estimate only needs the torus order and the minimum length. -/
theorem rankOnePrime (hobs : Obstruction x n) (_hAV : AV_Rank12AndScalarMean)
    (_hAVr : AV_RootPhaseExclusions) (hdim : Module.finrank ℝ T.W = 1)
    (hex : ∃ d : ℕ, RestrictedOrder T.S x d ∧ ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ p ∣ d) :
    ProjDistSqLe T.S x n (1/50) := by
  obtain ⟨Z⟩ := T.step (by omega)
  obtain ⟨d, hd, p, _, hp5, hpd⟩ := hex
  have hn := hobs.1.2.1
  have hper : Per T.S x n := by
    intro v hv
    rw [Int.cast_natCast]
    exact (torus_restricted hn).2.1 v (T.sub hv)
  have hdn : d ∣ n := by exact_mod_cast (restricted_iff hd n).mp hper
  obtain ⟨m, hm⟩ := hd.2.1 Z.v Z.hv
  obtain ⟨k, hk, c, hc⟩ := lift_inverse hd.1 hn.1 hdn (line_coprime Z hdim hd hm)
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hp5.trans (Nat.le_of_dvd hd.1 hpd)
  have hd0 : (0 : ℝ) < d := by linarith
  have hv : 2 ≤ ‖Z.v‖ ^ 2 := by
    rcases line_lengths (T.sub Z.hv) (step_v_ne Z) with he | he <;> linarith
  have hv0 : 0 < ‖Z.v‖ := norm_pos_iff.mpr (step_v_ne Z)
  have hphase : 1 / (d : ℝ) = (k : ℝ) * ⟪Z.v, x⟫_ℝ + c := by
    rw [div_eq_iff hd0.ne', add_mul, mul_assoc, mul_comm ⟪Z.v, x⟫_ℝ, hm]
    exact_mod_cast hc.symm
  refine line_estimate Z hdim (c := 1 / ((d : ℝ) ^ 2 * ‖Z.v‖ ^ 2)) ?_ ?_
  · refine ⟨k, hk, (1 / ((d : ℝ) * ‖Z.v‖ ^ 2)) • Z.v, ?_, ?_⟩
    · rintro v (rfl : v = Z.v)
      refine ⟨c, ?_⟩
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ← hphase]
      field_simp
    · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      apply le_of_eq
      field_simp
  · apply one_div_le_one_div_of_le (by norm_num)
    calc
      (50 : ℝ) = 5 ^ 2 * 2 := by norm_num
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num) hd5 2) hv (by norm_num) (sq_nonneg _)

end AllOrdersGap.Sec3Projections
