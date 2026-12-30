-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Statements
public import AllOrdersGap.Sec2Planar
public import AllOrdersGap.Sec2Ramanujan
public import AllOrdersGap.Sec2Transverse
public import AllOrdersGap.Symmetry
public import AllOrdersGap.Sec2LinePhases
public import AllOrdersGap.SectionUnits
public import AllOrdersGap.Sec2Normalize

/-!
# Section 2c: Soundness of `Section2LineCheck` → `d_S^2(x) < 31/250`

Proves:
1. **`totient_le_74_imp_le_six_mul`:** For every `e ≥ 1` with `φ(e) ≤ 74`, `e ≤ 6 * φ(e)`
   (in fact `e` has at most 4 distinct prime factors since `1·2·4·6·10 = 480 > 74`, so
   `e / φ(e) ≤ (2·3·5·7)/(1·2·4·6) = 35/8 < 6`).
2. **`primAvg_grouped_formula`:** For an obstruction `(x, n)` with section basis `(b, b4)`
   and order decomposition `n = h * c * e` (`c.primeFactors ⊆ h.primeFactors`, `(e, h) = 1`),
   relates `PrimAvg x n` to the exact integer grouped coefficients `sec2GroupedCoeff`.
3. **`transverse_bound_31_250`:** Combines `Sec2Transverse.adjoined_bounds_at_0124`,
   `Symmetry`, and `Section2LineCheck` to prove `d_{D ∩ w^⊥}^2(x) < 31/250` for every
   obstruction `(x, n)` and every primitive `w ∈ P₄`.
-/

@[expose] public section
noncomputable section

namespace AllOrdersGap.Sec2LineSoundness

open Real AllOrdersGap.Sec2Planar AllOrdersGap.Sec2Transverse AllOrdersGap.Symmetry
open AllOrdersGap.SectionUnits
open scoped InnerProductSpace BigOperators

/-- If `1 ≤ e` and `φ(e) ≤ 74`, then `e ≤ 6 * φ(e)`.
Proof: `e` can have at most 4 distinct prime factors (since `∏_{i=1}^5 (p_i - 1) ≥ 1·2·4·6·10 = 480 > 74`),
and for any `≤ 4` primes `e / φ(e) = ∏ p/(p-1) ≤ (2/1)(3/2)(5/4)(7/6) = 35/8 < 6`. -/
theorem totient_le_74_imp_le_six_mul {e : ℕ} (he : 1 ≤ e) (hphi : Nat.totient e ≤ 74) :
    e ≤ 6 * Nat.totient e := by
  -- Use e / φ(e) = ∏_{p ∈ e.primeFactors} p / (p - 1)
  have he_pos : 0 < e := by omega
  have hphi_pos : 0 < Nat.totient e := Nat.totient_pos.mpr he_pos
  have hid := prod_prime_sub_one_mul_eq e he_pos
  -- So (e : ℝ) * ∏ (p - 1) = (rad e) * φ(e) → e / φ(e) = ∏ p / (p - 1)
  have hratio : (e : ℝ) / (Nat.totient e : ℝ) =
      ∏ p ∈ e.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    have h1 : (∏ p ∈ e.primeFactors, ((p : ℝ) - 1)) * (e : ℝ) =
        (∏ p ∈ e.primeFactors, (p : ℝ)) * (Nat.totient e : ℝ) := by
      simpa [rad] using hid
    have hprod_pos : 0 < ∏ p ∈ e.primeFactors, ((p : ℝ) - 1) :=
      Finset.prod_pos fun p hp => by
        have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        linarith
    rw [Finset.prod_div_distrib, div_eq_div_iff (Nat.cast_pos.mpr hphi_pos).ne' hprod_pos.ne']
    linarith
  -- Moreover ∏ (p - 1) ≤ φ(e) ≤ 74 (since rad e ≤ e)
  have hprod_le74 : ∏ p ∈ e.primeFactors, (p - 1) ≤ 74 := by
    have hrad : rad e ≤ e := rad_le e he_pos
    have hle : (∏ p ∈ e.primeFactors, (p - 1)) * e ≤ e * Nat.totient e := by
      have hR : ((∏ p ∈ e.primeFactors, (p - 1) : ℕ) : ℝ) * (e : ℝ) ≤ (e : ℝ) * (Nat.totient e : ℝ) := by
        have hcast : ((∏ p ∈ e.primeFactors, (p - 1) : ℕ) : ℝ) =
            ∏ p ∈ e.primeFactors, ((p : ℝ) - 1) := by
          push_cast; refine Finset.prod_congr rfl fun p hp => ?_
          have h1 := (Nat.prime_of_mem_primeFactors hp).one_lt.le
          rw [Nat.cast_sub h1, Nat.cast_one]
        rw [hcast, hid]
        have hradR : (rad e : ℝ) ≤ (e : ℝ) := by exact_mod_cast hrad
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.totient e)]
      exact_mod_cast hR
    have h2 : ∏ p ∈ e.primeFactors, (p - 1) ≤ Nat.totient e :=
      Nat.le_of_mul_le_mul_right (by linarith) he_pos
    omega
  -- Split e.primeFactors into S1 = e.primeFactors ∩ {2, 3, 5, 7} and S2 = e.primeFactors \ {2, 3, 5, 7}
  -- Every p ∈ S2 has p ≥ 11, so p - 1 ≥ 10!
  -- Hence |S2| ≤ 1 (since 10^2 = 100 > 74)!
  let small : Finset ℕ := {2, 3, 5, 7}
  let S1 := e.primeFactors ∩ small
  let S2 := e.primeFactors \ small
  have hdisj : Disjoint S1 S2 := by
    exact Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion : S1 ∪ S2 = e.primeFactors := by
    ext p; simp [S1, S2]
  have hS2_ge11 : ∀ p ∈ S2, 11 ≤ p := by
    intro p hp
    have hm := Finset.mem_sdiff.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hm.1
    have hns : p ∉ small := hm.2
    have h2 := hpp.two_le
    by_contra hlt11
    have hlt : p < 11 := by omega
    interval_cases p <;> simp_all [small] <;> exact absurd hpp (by decide)
  have hS2_card : S2.card ≤ 1 := by
    by_contra hge2
    have h2 : 2 ≤ S2.card := by omega
    have hprod_S2 : 10 ^ S2.card ≤ ∏ p ∈ S2, (p - 1) := by
      calc 10 ^ S2.card = ∏ _p ∈ S2, 10 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ S2, (p - 1) := Finset.prod_le_prod fun p hp => by have := hS2_ge11 p hp; omega
    have hprod_le : ∏ p ∈ S2, (p - 1) ≤ ∏ p ∈ e.primeFactors, (p - 1) := by
      rw [← hunion, Finset.prod_union hdisj]
      have h1 : 1 ≤ ∏ p ∈ S1, (p - 1) := Finset.one_le_prod fun p hp => by
        have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1
        have := hpp.two_le; omega
      exact Nat.le_mul_of_pos_left _ h1
    have h100 : 100 ≤ 10 ^ S2.card := by
      calc 100 = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ S2.card := Nat.pow_le_pow_right (by norm_num) h2
    omega
  -- Bound ∏_{p ∈ S1} p/(p-1) ≤ (2/1)(3/2)(5/4)(7/6) = 35/8, and ∏_{p ∈ S2} p/(p-1) ≤ 11/10!
  -- Product ≤ (35/8) * (11/10) = 77/16 < 5 < 6!
  have hS1_bound : (∏ p ∈ S1, ((p : ℝ) / ((p : ℝ) - 1))) ≤ 35 / 8 := by
    have hsub : S1 ⊆ small := Finset.inter_subset_right
    have hle : (∏ p ∈ S1, ((p : ℝ) / ((p : ℝ) - 1))) ≤ ∏ p ∈ small, ((p : ℝ) / ((p : ℝ) - 1)) := by
      let f := fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1)
      have hf : ∀ p ∈ small, 1 ≤ f p := by
        intro p hp
        simp only [small, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> norm_num [f]
      exact Finset.prod_le_prod_of_subset_of_one_le₀ hsub
        (fun p hp => le_trans zero_le_one (hf p (hsub hp))) (fun p hp _ => hf p hp)
    refine hle.trans ?_
    norm_num [small]
  have hS2_bound : (∏ p ∈ S2, ((p : ℝ) / ((p : ℝ) - 1))) ≤ 11 / 10 := by
    have hcases : S2.card = 0 ∨ S2.card = 1 := by omega
    rcases hcases with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty]; norm_num
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
      rw [hp, Finset.prod_singleton]
      have hp11 : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS2_ge11 p (by rw [hp]; simp)
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
  have htotal : (e : ℝ) / (Nat.totient e : ℝ) ≤ 6 := by
    rw [hratio, ← hunion, Finset.prod_union hdisj]
    have h1nn : 0 ≤ ∏ p ∈ S1, ((p : ℝ) / ((p : ℝ) - 1)) :=
      Finset.prod_nonneg fun p hp => by
        have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).two_le
        exact div_nonneg (by positivity) (by linarith)
    have h2nn : 0 ≤ ∏ p ∈ S2, ((p : ℝ) / ((p : ℝ) - 1)) :=
      Finset.prod_nonneg fun p hp => by
        have h11 : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS2_ge11 p hp
        exact div_nonneg (by positivity) (by linarith)
    have hmul : (∏ p ∈ S1, ((p : ℝ) / ((p : ℝ) - 1))) * (∏ p ∈ S2, ((p : ℝ) / ((p : ℝ) - 1))) ≤
        (35 / 8) * (11 / 10) := mul_le_mul hS1_bound hS2_bound h2nn (by norm_num)
    linarith
  have hR : (e : ℝ) ≤ 6 * (Nat.totient e : ℝ) := by
    rwa [div_le_iff₀ (Nat.cast_pos.mpr hphi_pos)] at htotal
  exact_mod_cast hR

private lemma ram_zero {e : ℕ} (he : 0 < e) :
    ramanujanSum e 0 = (Nat.totient e : ℤ) := by
  rw [(ram_formula he 0).1]
  simp [Nat.div_self he]

private lemma ram_bound {e m : ℕ} (he : 0 < e) (hm : 0 < m) :
    |ramanujanSum e (m : ℤ)| ≤ (m : ℤ) := by
  obtain ⟨hform, hle⟩ := ram_formula he m
  simp only [Int.natAbs_natCast] at hform hle
  rw [hform, abs_mul, Int.abs_natCast]
  refine le_trans (mul_le_of_le_one_right (by positivity)
    ArithmeticFunction.abs_moebius_le_one) ?_
  exact_mod_cast hle.trans (Nat.le_of_dvd hm (Nat.gcd_dvd_right _ _))

/-- When the totient exceeds H the whole nonconstant part is too small
to cancel the negative constant. -/
private lemma tail_negative {P : ℕ → ℤ} {e : ℕ} (he : 0 < e) (hP0 : P 0 < 0)
    (hlarge : ((∑ m ∈ Finset.Icc (1 : ℕ) 50, (m : ℤ) * |P m|) / (-P 0)).toNat <
      Nat.totient e) :
    P 0 * (Nat.totient e : ℤ) +
      ∑ m ∈ Finset.Icc (1 : ℕ) 50, P m * ramanujanSum e m < 0 := by
  have hbound : ∑ m ∈ Finset.Icc (1 : ℕ) 50, P m * ramanujanSum e m ≤
      ∑ m ∈ Finset.Icc (1 : ℕ) 50, (m : ℤ) * |P m| := by
    refine Finset.sum_le_sum fun m hm => le_trans (le_abs_self _) ?_
    rw [abs_mul, mul_comm (m : ℤ)]
    exact mul_le_mul_of_nonneg_left (ram_bound he (Finset.mem_Icc.mp hm).1) (abs_nonneg _)
  have hlt : (∑ m ∈ Finset.Icc (1 : ℕ) 50, (m : ℤ) * |P m|) / (-P 0) <
      (Nat.totient e : ℤ) := by omega
  have hstrict := (Int.ediv_lt_iff_lt_mul (neg_pos.mpr hP0)).mp hlt
  linarith

private lemma grouped_constant (W : Fin 4 → ℤ) (b : Fin 3 → Fin 4 → ℤ)
    (b4 : Fin 4 → ℤ) (h : ℕ) (u : Fin 3 → ℤ) (c : ℕ) (l : ℤ) :
    sec2GroupedCoeff W b b4 h u c l 0 = sec2GroupedCoeff W b b4 h u 1 0 0 := by
  rw [grouped_expand, grouped_expand]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_zero, Int.natAbs_eq_zero]
  split
  next hk => simp [hk]
  next => rfl

private lemma grouped_large_c {W : Fin 4 → ℤ} (hW : CanonicalDirW W 336)
    (b : Fin 3 → Fin 4 → ℤ) (b4 : Fin 4 → ℤ) (h : ℕ) (u : Fin 3 → ℤ)
    {c : ℕ} (hc : 50 < c) (l : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    sec2GroupedCoeff W b b4 h u c l m = 0 := by
  rw [grouped_expand]
  refine Finset.sum_eq_zero fun v hv => ite_eq_right ?_
  exact ne_of_lt ((lineIndex_bound hW hv).trans_lt (hc.trans_le (Nat.le_mul_of_pos_right _ hm)))

private lemma group_frequency {c k : ℕ} (hc : 0 < c) (hk : k ≤ 50) (a : ℤ) (e : ℕ) :
    (∑ m ∈ insert 0 (Finset.Icc (1 : ℕ) 50),
      (if k = c * m then a else 0) * ramanujanSum e m) =
    if c ∣ k then a * ramanujanSum e (k / c : ℕ) else 0 := by
  by_cases hd : c ∣ k
  · rw [ite_eq_left hd, Finset.sum_eq_single_of_mem (k / c)]
    · rw [ite_eq_left (Nat.mul_div_cancel' hd).symm]
    · have hle : k / c ≤ 50 := le_trans (Nat.div_le_self _ _) hk
      by_cases hz : k / c = 0
      · exact Finset.mem_insert.mpr (.inl hz)
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hz, hle⟩))
    · intro m _ hm
      rw [ite_eq_right (show k ≠ c * m from fun h => hm (Nat.div_eq_of_eq_mul_right hc h).symm),
        zero_mul]
  · rw [ite_eq_right hd]
    exact Finset.sum_eq_zero fun m _ => by rw [ite_eq_right (fun h => hd ⟨m, h⟩), zero_mul]

/-- Interchange the frequency and table sums. Each vector contributes to
at most one group, and the frequency bound ensures that group is in range. -/
private lemma sum_groups {W : Fin 4 → ℤ} (hW : CanonicalDirW W 336)
    (b : Fin 3 → Fin 4 → ℤ) (b4 : Fin 4 → ℤ) (h : ℕ) (u : Fin 3 → ℤ)
    {c e : ℕ} (hc : 0 < c) (he : 0 < e) (l : ℤ) :
    let P := fun m => sec2GroupedCoeff W b b4 h u c l m
    P 0 * (Nat.totient e : ℤ) + (∑ m ∈ Finset.Icc (1 : ℕ) 50, P m * ramanujanSum e m) =
      ∑ v ∈ d4Box5, if c ∣ (lineIndex W v).natAbs then
        cTable v * ramanujanSum h (sectionPhase W b b4 u v + lineIndex W v / c * l) *
          ramanujanSum e ((lineIndex W v).natAbs / c : ℕ) else 0 := by
  intro P
  have hi : 0 ∉ Finset.Icc (1 : ℕ) 50 := by simp
  rw [← ram_zero he]
  have hsum := Finset.sum_insert hi (f := fun m => P m * ramanujanSum e m)
  rw [Nat.cast_zero] at hsum
  rw [← hsum]
  simp only [P, grouped_expand, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v hv => group_frequency hc (lineIndex_bound hW hv) _ e

private lemma primitive_cos {x : E4} {n : ℕ} (hn : 0 < n) (v : Fin 4 → ℤ) (t : ℤ)
    (ht : (n : ℝ) * ⟪intVec v, x⟫_ℝ = (t : ℝ)) :
    ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n),
      Real.cos (2 * Real.pi * ⟪intVec v, (k : ℝ) • x⟫_ℝ) =
      (ramanujanSum n t : ℝ) := by
  rw [← LatticeBasic.sum_cos_coprime_eq_ramanujanSum n hn t]
  refine Finset.sum_congr rfl fun k _ => congrArg Real.cos ?_
  rw [inner_smul_right, ← ht, Int.cast_natCast]
  field_simp

private lemma primitive_table {x : E4} {n : ℕ} (hn : 0 < n)
    (f : (Fin 4 → ℤ) → ℤ)
    (hf : ∀ v ∈ d4Box5, ∃ t : ℤ, (n : ℝ) * ⟪intVec v, x⟫_ℝ = (t : ℝ) ∧
      cTable v * ramanujanSum n t = f v) :
    1024000000 * (Nat.totient n : ℝ) * PrimAvg x n = ((∑ v ∈ d4Box5, f v : ℤ) : ℝ) := by
  have hn' : (Nat.totient n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)).ne'
  unfold PrimAvg FPoly
  rw [← mul_assoc, mul_assoc (1024000000 : ℝ), mul_inv_cancel₀ hn', mul_one, Finset.sum_comm,
    Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨t, ht, heq⟩ := hf v hv
  rw [← Finset.mul_sum, primitive_cos hn v t ht, ← heq, Int.cast_mul]
  ring

/-- Exact grouped numerator. The multiplication by c accounts for the
lift from modulus h to h*c before the coprime e-part is evaluated. -/
lemma primAvg_grouped_formula
    {W : Fin 4 → ℤ} {b : Fin 3 → Fin 4 → ℤ} {b4 : Fin 4 → ℤ}
    {x : E4} {n h c e l : ℕ} {u : Fin 3 → ℤ} {A r : ℤ}
    (hW : CanonicalDirW W 336) (hb : IsSectionBasis W b)
    (hb4_even : (∑ i : Fin 4, b4 i) % 2 = 0) (hb4_W : dot4 b4 W = 2)
    (hu : ∀ i : Fin 3, ∃ m : ℤ, (h : ℝ) * ⟪intVec (b i), x⟫_ℝ = (u i : ℝ) + (h : ℝ) * (m : ℝ))
    (hh : 0 < h) (hc : 0 < c) (he : 0 < e) (hn : n = h * c * e)
    (hs : c.primeFactors ⊆ h.primeFactors) (co : Nat.Coprime e (h * c))
    (ht : (h * c).totient = c * h.totient)
    (hA : (n : ℝ) * ⟪intVec b4, x⟫_ℝ = (A : ℝ)) (ha : Nat.Coprime A.natAbs (c * e))
    (hr : A = (e : ℤ) * l + (h * c : ℕ) * r) :
    let P := fun m => sec2GroupedCoeff W b b4 h u c l m
    1024000000 * (Nat.totient n : ℝ) * PrimAvg x n =
      (c : ℝ) * ((P 0 * (Nat.totient e : ℤ) +
        ∑ m ∈ Finset.Icc (1 : ℕ) 50, P m * ramanujanSum e m : ℤ) : ℝ) := by
  dsimp only
  rw [sum_groups hW b b4 h u hc he, ← Int.cast_natCast (R := ℝ) c, ← Int.cast_mul,
    Finset.mul_sum]
  apply primitive_table (by rw [hn]; positivity)
  intro v hv
  obtain ⟨z, hz⟩ := line_phase hW hb hb4_even hb4_W hu (Finset.mem_filter.mp hv).2.1
  refine ⟨_, line_numerator (hn.trans (Nat.mul_assoc _ _ _)) hA hz, ?_⟩
  rw [hn, ram_line hh hc he hs co ht ha hr]
  split <;> ring

/-- **Grouped-sum soundness for §2 (§2 / `AV` §8):**
Given a section basis `(b, b4)` of `D₄` for `W` (`|W|² ≤ 336`, `dot4 b4 W = 2`),
a hypothetical obstruction `(x, n)` with `128 < n`, restricted order `h` on `D₄ ∩ W^⊥`,
and integer phases `h * ⟪b r, x⟫_ℝ ≡ u r (mod h)`, if the §2 integer sign checks of
`Section2LineCheck` hold, the computed `PrimAvg x n < 0` contradicts the obstruction. -/
theorem sec2_grouped_sign_sound
    {W : Fin 4 → ℤ} {b : Fin 3 → Fin 4 → ℤ} {b4 : Fin 4 → ℤ}
    {x : E4} {n h : ℕ} {u : Fin 3 → ℤ}
    (hW : CanonicalDirW W 336) (hb : IsSectionBasis W b)
    (hb4_even : (∑ i : Fin 4, b4 i) % 2 = 0) (hb4_W : dot4 b4 W = 2)
    (hobs : Obstruction x n) (hn128 : 128 < n)
    (hh_res : RestrictedOrder {v ∈ D4 | ⟪v, ((1 / 2 : ℝ) • intVec W)⟫_ℝ = 0} x h)
    (hu : ∀ r : Fin 3, ∃ m : ℤ, (h : ℝ) * ⟪intVec (b r), x⟫_ℝ = (u r : ℝ) + (h : ℝ) * (m : ℝ))
    (hP0 : sec2GroupedCoeff W b b4 h u 1 0 0 < 0)
    (hsign : ∀ c : ℕ, 1 ≤ c → c ≤ 50 → c.primeFactors ⊆ h.primeFactors →
      ∀ l : ℕ, l < h * c → Nat.Coprime l c →
        let P := fun m : ℕ => sec2GroupedCoeff W b b4 h u c (l : ℤ) m
        let H : ℕ := ((∑ m ∈ Finset.Icc (1 : ℕ) 50, (m : ℤ) * |P m|) / (-P 0)).toNat
        H ≤ 74 ∧
        ∀ e : ℕ, 1 ≤ e → e ≤ 6 * H → Nat.totient e ≤ H → Nat.Coprime e h → 128 < h * c * e →
          P 0 * (Nat.totient e : ℤ) +
            ∑ m ∈ Finset.Icc (1 : ℕ) 50,
              P m * ((Nat.totient e / Nat.totient (e / Nat.gcd e m) : ℕ) : ℤ) *
                (ArithmeticFunction.moebius (e / Nat.gcd e m) : ℤ) < 0) :
    PrimAvg x n < 0 := by
  have hord := hobs.1.2.1
  have hh := hh_res.1
  have hd : h ∣ n := restricted_dvd hh_res (fun _ hv => dual_pairing hord.2.1 hv.1)
  obtain ⟨A, hA⟩ := dual_pairing hord.2.1
    (show intVec b4 ∈ D4 from ⟨b4, fun _ => rfl, Int.even_iff.mpr hb4_even⟩)
  have hM : 0 < n / h := Nat.div_pos (Nat.le_of_dvd hord.1 hd) hh
  obtain ⟨c, e, hce, hc, he, hs, co, ht⟩ := split_support hh hM
  have hn : n = h * c * e := by rw [mul_assoc, ← hce, Nat.mul_div_cancel' hd]
  have ha : Nat.Coprime A.natAbs (c * e) := by
    apply exact_line_order hord (hn.trans (Nat.mul_assoc _ _ _)) hA
    intro v hv
    obtain ⟨z, hz⟩ := line_phase hW hb hb4_even hb4_W hu hv
    exact ⟨_, z, _, hz⟩
  obtain ⟨l, hl, hlc, r, hr⟩ := choose_residue hh hc co ha
  let P := fun m => sec2GroupedCoeff W b b4 h u c l m
  have hp : P 0 < 0 := by
    unfold P
    rw [grouped_constant]
    exact hP0
  have hneg : P 0 * (Nat.totient e : ℤ) +
      ∑ m ∈ Finset.Icc (1 : ℕ) 50, P m * ramanujanSum e m < 0 := by
    by_cases hsmall : c ≤ 50
    · let H := ((∑ m ∈ Finset.Icc (1 : ℕ) 50, (m : ℤ) * |P m|) / (-P 0)).toNat
      obtain ⟨h74, hfinite⟩ := hsign c hc hsmall hs l hl hlc
      rcases lt_or_ge H (Nat.totient e) with hlarge | hle
      · exact tail_negative he hp hlarge
      have he6 : e ≤ 6 * H :=
        (totient_le_74_imp_le_six_mul he (hle.trans h74)).trans (Nat.mul_le_mul_left _ hle)
      have heh := co.of_dvd_right (dvd_mul_right h c)
      have heval := hfinite e he he6 hle heh (hn ▸ hn128)
      have hterm : ∀ m : ℕ, P m * ramanujanSum e m =
          P m * ((Nat.totient e / Nat.totient (e / Nat.gcd e m) : ℕ) : ℤ) *
            ArithmeticFunction.moebius (e / Nat.gcd e m) := by
        intro m
        rw [(ram_formula he m).1, Int.natAbs_natCast, mul_assoc]
      simp_rw [hterm]
      exact heval
    · have hz : ∀ m ∈ Finset.Icc (1 : ℕ) 50, P m * ramanujanSum e m = 0 := by
        intro m hm
        exact mul_eq_zero_of_left (grouped_large_c hW b b4 h u (lt_of_not_ge hsmall) l
          (Finset.mem_Icc.mp hm).1) _
      rw [Finset.sum_eq_zero hz, add_zero]
      exact mul_neg_of_neg_of_pos hp (Int.natCast_pos.mpr (Nat.totient_pos.mpr he))
  have hscaled := primAvg_grouped_formula hW hb hb4_even hb4_W hu hh hc he hn hs co ht hA ha hr
  have hpos : 0 < 1024000000 * (Nat.totient n : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.totient_pos.mpr hord.1))
  apply neg_of_mul_neg_right _ hpos.le
  rw [hscaled]
  exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hc) (Int.cast_lt_zero.mpr hneg)

/-- **Main §2 theorem (`d_S^2(x) < 31/250`):** Every obstruction `(x, n)` and every primitive
`w ∈ P₄` satisfies `ProjDistSqLt {v ∈ D4 | ⟪v, w⟫_ℝ = 0} x n (31 / 250)`. -/
theorem transverse_bound_31_250
    (hAR : AR_OrderGt128) (hAVr : AV_RootPhaseExclusions)
    (hAVc : AV_TransverseCompression) (hSec2 : Section2LineCheck)
    (hCanon : ∀ w : E4, PrimitiveInP w → ∀ k : ℕ, ‖w‖ ^ 2 = (k : ℝ) →
      ∃ (g : E4 ≃ₗᵢ[ℝ] E4) (W : Fin 4 → ℤ), IsD4Sym g ∧
        g w = (1 / 2 : ℝ) • intVec W ∧ CanonicalDirW W (4 * k))
    {x : E4} {n : ℕ} (hobs : Obstruction x n) {w : E4} (hw : PrimitiveInP w) :
    ProjDistSqLt {v ∈ D4 | ⟪v, w⟫_ℝ = 0} x n (31 / 250) := by
  classical
  by_contra hnot
  have hge : ProjDistSqGe {v ∈ D4 | ⟪v, w⟫_ℝ = 0} x n (31 / 250) := by
    intro k hk z hz
    by_contra hlt; push Not at hlt
    exact hnot ⟨k, hk, z, hz, hlt⟩
  have hn128 : 128 < n := hAR x n hobs
  have hn_pos : 0 < n := by omega
  -- Restricted order h of x on S = D ∩ w^⊥ (divides n, ≥ 2)
  have hex_h : ∃ h : ℕ, RestrictedOrder {v ∈ D4 | ⟪v, w⟫_ℝ = 0} x h ∧ h ∣ n := by
    have hn_ann : ∀ v ∈ {v ∈ D4 | ⟪v, w⟫_ℝ = 0}, ∃ m : ℤ, (n : ℝ) * ⟪v, x⟫_ℝ = (m : ℝ) := by
      intro v ⟨hvD, _⟩
      exact dual_pairing hobs.1.2.1.2.1 hvD
    let P_ann (k : ℕ) : Prop := 0 < k ∧ ∀ v ∈ {v ∈ D4 | ⟪v, w⟫_ℝ = 0}, ∃ m : ℤ, (k : ℝ) * ⟪v, x⟫_ℝ = (m : ℝ)
    have hex : ∃ k, P_ann k := ⟨n, hn_pos, hn_ann⟩
    let h := Nat.find hex
    have hh_spec : P_ann h := Nat.find_spec hex
    have hres : RestrictedOrder {v ∈ D4 | ⟪v, w⟫_ℝ = 0} x h :=
      ⟨hh_spec.1, hh_spec.2, fun k hk1 hkh hk2 => Nat.find_min hex hkh ⟨hk1, hk2⟩⟩
    exact ⟨h, hres, restricted_dvd hres hn_ann⟩
  obtain ⟨h, hh_res, hh_dvd⟩ := hex_h
  have hh_ge2 : 2 ≤ h := by
    by_contra hlt2
    have hh1 : h = 1 := by have := hh_res.1; omega
    subst hh1
    have hzero : HasPhaseLift {v ∈ D4 | ⟪v, w⟫_ℝ = 0} x 1 0 := fun v hv => by
      obtain ⟨m, hm⟩ := hh_res.2.1 v hv
      exact ⟨-m, by simp at hm ⊢; linarith⟩
    have hle := hge 1 (Nat.coprime_one_left n) 0 hzero
    norm_num at hle
  -- Apply §2b adjoined bounds
  obtain ⟨hR2, hcard2, h1p, h2p, hhw⟩ :=
    adjoined_bounds_at_0124 hAVc hobs.1.1 hobs.1.2.1 (hAVr x n hobs) hw hh_res hge
  have hw1 : 1 ≤ ‖w‖ := norm_ge_one_of_primitive hw
  have hh_lt1800 : h < 1800 := by
    have : (h : ℝ) < 1800 := by nlinarith
    exact_mod_cast this
  obtain ⟨kw, hkw, _⟩ := norm_sq_mem_P4_int hw.1
  have hkw_le84 : kw ≤ 84 := by
    have hdiv_ge1 : 1 ≤ h / rad h := Nat.div_pos (rad_le h hh_res.1)
      (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    have hdivR : (1 : ℝ) ≤ ((h / rad h : ℕ) : ℝ) := by exact_mod_cast hdiv_ge1
    have hkwR : (kw : ℝ) ≤ 84 := by
      have : ((h / rad h : ℕ) : ℝ) ^ 2 * (kw : ℝ) ≤ 84 := by
        rw [← hkw, ← mul_pow]; exact hR2
      exact le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hdivR)) this
    exact_mod_cast hkwR
  obtain ⟨gSym, W, hgSym, hgw, hWcanon⟩ := hCanon w hw kw hkw
  have hW336 : CanonicalDirW W 336 :=
    ⟨hWcanon.1, hWcanon.2.1, hWcanon.2.2.1, hWcanon.2.2.2.1, hWcanon.2.2.2.2.1,
     hWcanon.2.2.2.2.2.1, le_trans hWcanon.2.2.2.2.2.2.1 (by omega),
     hWcanon.2.2.2.2.2.2.2.1, hWcanon.2.2.2.2.2.2.2.2⟩
  have hW_dot_eq : (dot4 W W : ℝ) = 4 * ‖w‖ ^ 2 := by
    have h1 : ‖gSym w‖ = ‖w‖ := gSym.norm_map w
    rw [hgw, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
    have h2 : ‖intVec W‖ ^ 2 = (dot4 W W : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [intVec, dot4, Real.norm_eq_abs, sq_abs]
      push_cast; refine Finset.sum_congr rfl fun i _ => by ring
    nlinarith [sq_nonneg ‖intVec W‖]
  -- Translate all 5 §2 bounds into integer form for hSec2
  have hSec2_hyps :
      let s := rad h
      let rInt := h / s
      (rInt : ℤ) ^ 2 * dot4 W W ≤ 336 ∧
      (largePrimes h).card ≤ 2 ∧
      (∀ p ∈ h.primeFactors, ((rInt * p : ℕ) : ℤ) ^ 2 * dot4 W W < 4 * 50 ^ 2) ∧
      (∀ p ∈ largePrimes h, ∀ q ∈ largePrimes h, p ≠ q →
        ((rInt * p * q : ℕ) : ℤ) ^ 2 * dot4 W W < 4 * 300 ^ 2) ∧
      (h : ℤ) ^ 2 * dot4 W W < 4 * 1800 ^ 2 := by
    refine ⟨?_, hcard2, ?_, ?_, ?_⟩
    · have hR : ((((h / rad h : ℕ) : ℤ) : ℝ) ^ 2 * dot4 W W : ℝ) ≤ 336 := by
        push_cast only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul]; rw [hW_dot_eq]; have : (((h / rad h : ℕ) : ℝ) * ‖w‖) ^ 2 ≤ 84 := hR2
        nlinarith
      exact_mod_cast hR
    · intro p hp
      have h1 := h1p p hp
      have hR : ((((h / rad h * p : ℕ) : ℤ) ^ 2 * dot4 W W : ℤ) : ℝ) < 4 * 50 ^ 2 := by
        push_cast only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul]; rw [hW_dot_eq]
        have hnn : 0 ≤ ((h / rad h : ℕ) : ℝ) * ‖w‖ * (p : ℝ) := by positivity
        nlinarith
      exact_mod_cast hR
    · intro p hp q hq hpq
      have h2 := h2p p hp q hq hpq
      have hR : ((((h / rad h * p * q : ℕ) : ℤ) ^ 2 * dot4 W W : ℤ) : ℝ) < 4 * 300 ^ 2 := by
        push_cast only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul]; rw [hW_dot_eq]
        have hnn : 0 ≤ ((h / rad h : ℕ) : ℝ) * ‖w‖ * (p : ℝ) * (q : ℝ) := by positivity
        nlinarith
      exact_mod_cast hR
    · have hR : (((h : ℤ) ^ 2 * dot4 W W : ℤ) : ℝ) < 4 * 1800 ^ 2 := by
        push_cast only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul]; rw [hW_dot_eq]
        have hnn : 0 ≤ (h : ℝ) * ‖w‖ := by positivity
        nlinarith
      exact_mod_cast hR
  obtain ⟨b, hb_basis, _, hcheck⟩ := hSec2 W h hW336 hh_ge2 hh_lt1800 hSec2_hyps
  have hres_g : RestrictedOrder {v ∈ D4 | ⟪v, gSym w⟫_ℝ = 0} (gSym x) h :=
    (hgSym.preserves_RestrictedOrder_perp w x h).mpr hh_res
  have hu_ex : ∀ r : Fin 3, ∃ u : ℤ, (h : ℝ) * ⟪intVec (b r), gSym x⟫_ℝ = (u : ℝ) := by
    intro r
    have hmem : intVec (b r) ∈ {v ∈ D4 | ⟪v, gSym w⟫_ℝ = 0} := by
      refine ⟨⟨b r, fun _ => rfl, Int.even_iff.mpr (hb_basis.1 r).1⟩, ?_⟩
      rw [hgw, inner_smul_right]
      have hdot : ⟪intVec (b r), intVec W⟫_ℝ = (dot4 (b r) W : ℝ) := by
        simp only [dot4, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, intVec]
        push_cast; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hdot, (hb_basis.1 r).2]; simp
    exact hres_g.2.1 _ hmem
  choose u hu_eq using hu_ex
  have hW_prim : CanonicalDirW W (dot4 W W) :=
    ⟨hW336.1, hW336.2.1, hW336.2.2.1, hW336.2.2.2.1, hW336.2.2.2.2.1,
     hW336.2.2.2.2.2.1, le_rfl, hW336.2.2.2.2.2.2.2.1, hW336.2.2.2.2.2.2.2.2⟩
  have hu_ord : TripleHasOrder h u := by
    unfold TripleHasOrder
    set d := Nat.gcd h (Nat.gcd (u 0).natAbs (Nat.gcd (u 1).natAbs (u 2).natAbs))
    have hd_dvd_h : d ∣ h := Nat.gcd_dvd_left _ _
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ hh_res.1
    by_contra hd_ne1
    have hlt_h : h / d < h := Nat.div_lt_self hh_res.1 (by omega)
    have hpos_hd : 0 < h / d := Nat.div_pos (Nat.le_of_dvd hh_res.1 hd_dvd_h) hd_pos
    refine hres_g.2.2 (h / d) hpos_hd hlt_h fun v ⟨hvD, hvw⟩ => ?_
    obtain ⟨vz, hvz, hvev⟩ := hvD
    have hv_dot : dot4 vz W = 0 := by
      have hv_eq : v = intVec vz := by ext i; exact hvz i
      rw [hv_eq, hgw, inner_smul_right, mul_eq_zero] at hvw
      have h0 := hvw.resolve_left (by norm_num)
      have hdot : (dot4 vz W : ℝ) = ⟪intVec vz, intVec W⟫_ℝ := by
        simp only [dot4, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, intVec]
        push_cast; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      exact_mod_cast (hdot.trans h0)
    obtain ⟨c, hc⟩ := section_basis_span_D4_perp hb_basis hW_prim vz (Int.even_iff.mp hvev) hv_dot
    have hv_comb : v = ∑ r : Fin 3, (c r : ℝ) • intVec (b r) := by
      ext i; rw [hvz i, congrFun hc i]
      simp [WithLp.ofLp_sum, Finset.sum_apply, intVec]
    have hd_dvd_u : ∀ r : Fin 3, (d : ℤ) ∣ u r := fun r => by
      have hnat : d ∣ (u r).natAbs := by
        fin_cases r
        · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
        · exact ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_left _ _)
        · exact ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_right _ _)
      exact Int.natCast_dvd.mpr hnat
    choose q hq using hd_dvd_u
    refine ⟨∑ r : Fin 3, c r * q r, ?_⟩
    rw [hv_comb, sum_inner]
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hhd : (d : ℝ) * ((h / d : ℕ) : ℝ) = (h : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hd_dvd_h
    apply mul_left_cancel₀ hdR
    rw [← mul_assoc, hhd, Finset.mul_sum]
    have hterm : ∀ r : Fin 3, (h : ℝ) * ⟪(c r : ℝ) • intVec (b r), gSym x⟫_ℝ =
        (d : ℝ) * ((c r : ℝ) * (q r : ℝ)) := fun r => by
      rw [inner_smul_left, RCLike.conj_to_real]
      have h1 := hu_eq r
      have h2 : (u r : ℝ) = (d : ℝ) * (q r : ℝ) := by exact_mod_cast hq r
      rw [mul_left_comm, h1, h2]; ring
    simp_rw [hterm, ← Finset.mul_sum]; push_cast; rfl
  obtain ⟨a,v,ha,hv,he⟩ := normalize_triple hh_ge2 hn_pos hh_dvd hu_ord
  have hu_mod := unit_phases hu_eq he
  have hobs_g := unit_obstruction ((hgSym.preserves_Obstruction x n).mpr hobs)
    (by omega) ha
  rcases hcheck v hv with hlift | hroot | ⟨b4, _, hb4_ev, hb4_W, hP0, hsign⟩
  · have hlt := transverseLiftRejected_sound (by norm_num : (0 : ℤ) < 250) hh_res.1 hn_pos hh_dvd
      hb_basis hW_prim hu_mod hlift
    have hlt := recover_lift ha hlt
    rw [← hgw] at hlt
    have hlt' : ProjDistSqLt {v ∈ D4 | ⟪v, w⟫_ℝ = 0} x n (31 / 250) :=
      (hgSym.preserves_ProjDistSqLt_perp w x n (31 / 250)).mp (by norm_num at hlt ⊢; exact hlt)
    exact hnot hlt'
  · exact transverseRootRejected_sound hh_res.1 hb_basis hu_mod hroot
      (hAVr _ n hobs_g)
  · have hres_g' : RestrictedOrder {v ∈ D4 | ⟪v, ((1 / 2 : ℝ) • intVec W)⟫_ℝ = 0}
        ((a : ℝ) • gSym x) h := by
      rw [← hgw]
      exact unit_order hres_g (ha.of_dvd_right hh_dvd)
    have hneg := sec2_grouped_sign_sound hW336 hb_basis hb4_ev hb4_W hobs_g hn128 hres_g' hu_mod hP0 hsign
    linarith [hobs_g.2.2]

end AllOrdersGap.Sec2LineSoundness
