-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Statements
public import AllOrdersGap.Sec2Transverse
public import AllOrdersGap.Sec3Projections
public import AllOrdersGap.Sec4Convexity
public import AllOrdersGap.Symmetry
public import AllOrdersGap.SectionUnits
public import AllOrdersGap.Sec2Normalize

/-!
# Section 4b. Completing the order lemma

Mark all prime divisors above three in the projection data from §3. The vertex
bounds leave two cases to exclude, each with two primes still unassigned.
The two passes of §4 give `N * √a₁ < 75`, so the first direction and its
restricted order qualify for `Section4SmallDirCheck`. The section phases have
exact order, and both forms of rejection contradict the obstruction.

This gives `mpq < 880`, `mpqr < 1500` and `n < 9000`. The remaining bounds
come from §3 and `AR_OrderGt128`.
-/

@[expose] public section
noncomputable section

namespace AllOrdersGap.Sec4OrderLemma

open Real AllOrdersGap.Sec2Planar AllOrdersGap.Sec2Transverse AllOrdersGap.Sec3VertexLP
  AllOrdersGap.Sec3Projections AllOrdersGap.Sec4Convexity AllOrdersGap.Symmetry
open scoped InnerProductSpace BigOperators
open AllOrdersGap.SectionUnits

/-- Product of two distinct primes `≥ 5` strictly less than `75` must be `35`, `55`, or `65`. -/
lemma prime_pair_lt_75 {q r : ℕ} (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r) (hlt : q * r < 75) :
    q * r = 35 ∨ q * r = 55 ∨ q * r = 65 := by
  have haux : ∀ a b : ℕ, Nat.Prime a → Nat.Prime b → 5 ≤ a → a < b → a * b < 75 →
      a * b = 35 ∨ a * b = 55 ∨ a * b = 65 := by
    intro a b ha hb ha5 hab hmul
    have ha_lt9 : a < 9 := by nlinarith
    have hb_lt16 : b < 16 := by nlinarith
    interval_cases a <;> try exact absurd ha (by decide)
    all_goals
      interval_cases b <;> first | decide | exact absurd hb (by decide) | omega
  rcases lt_or_gt_of_ne hqr with hlt' | hgt'
  · exact haux q r hq hr hq5 hlt' hlt
  · rw [mul_comm]; exact haux r q hr hq hr5 hgt' (by linarith)

private lemma small_prime_product_le_six {x : E4} {n : ℕ}
    (D : FourProjData x n (largePrimes n)) : D.g ≤ 6 := by
  rw [D.hg_eq]
  have hsub : n.primeFactors \ largePrimes n ⊆ {2, 3} := by
    intro p hp
    have hm := Finset.mem_sdiff.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hm.1
    have hlt5 : p < 5 := by
      by_contra hge5; exact hm.2 (Finset.mem_filter.mpr ⟨hm.1, by omega⟩)
    have h2 := hpp.two_le
    interval_cases p
    · simp
    · simp
    · norm_num at hpp
  calc ∏ p ∈ n.primeFactors \ largePrimes n, p
      ≤ ∏ p ∈ ({2, 3} : Finset ℕ), p := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun p hp _ => by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega)
    _ = 6 := by decide

/-- The two large-order cases leave two unassigned primes. The cost bounds then
give the short projection and the sharper lower bound after the first rounding. -/
private lemma short_projection {x : E4} {n : ℕ}
    (D : FourProjData x n (largePrimes n))
    (hcase : ((largePrimes n).card = 3 ∧ 1500 ≤ D.N ∧ D.j 0 = 1) ∨
             ((largePrimes n).card = 2 ∧ 880 ≤ D.N ∧ D.j 0 = 0)) :
    (D.N : ℝ) * Real.sqrt (D.a 0) < 75 ∧
    ProjDistSqGe {v ∈ D4 | ⟪v, D.w⟫_ℝ = 0} x n (49 / 400) := by
  let A : ℝ := ((1 + D.j 0 : ℕ) : ℝ)
  let B : ℕ := 1 + D.j 1
  let C : ℕ := 1 + D.j 2
  let E : ℕ := 1 + D.j 3
  have hA : A = 1 ∨ A = 2 := by
    rcases hcase with ⟨_, _, hj0⟩ | ⟨_, _, hj0⟩ <;> norm_num [A, hj0]
  have hN_cond : (A = 2 ∧ 1500 ≤ (D.N : ℝ)) ∨ (A = 1 ∧ 880 ≤ (D.N : ℝ)) := by
    rcases hcase with ⟨_, hN, hj0⟩ | ⟨_, hN, hj0⟩
    · left; exact ⟨by norm_num [A, hj0], by exact_mod_cast hN⟩
    · right; exact ⟨by norm_num [A, hj0], by exact_mod_cast hN⟩
  have hBCE : B + C + E = 5 := by
    have hs := D.hj_sum; simp only [Fin.sum_univ_four] at hs
    rcases hcase with ⟨hc, _, hj0⟩ | ⟨hc, _, hj0⟩ <;> dsimp [B, C, E] <;> omega
  -- Extract the successive length and cost inequalities from D.hfeas
  have h4 := D.hfeas ⟨4, by decide⟩
  have h5 := D.hfeas ⟨5, by decide⟩
  have h6 := D.hfeas ⟨6, by decide⟩
  have h1 := D.hfeas ⟨1, by decide⟩
  have h2 := D.hfeas ⟨2, by decide⟩
  have h3 := D.hfeas ⟨3, by decide⟩
  simp only [lpRhs, lpMat, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast,
    Int.cast_neg, Int.cast_zero, zero_mul, add_zero, zero_add] at h4 h5 h6 h1 h2 h3
  have hb_lo : 3 * D.a 0 / 4 ≤ D.a 1 := by linarith only [h4]
  have hc_lo : 3 * D.a 1 / 4 ≤ D.a 2 := by linarith only [h5]
  have hd_lo : 3 * D.a 2 / 4 ≤ D.a 3 := by linarith only [h6]
  have hcost2 : A ^ 2 * D.a 0 + (B : ℝ) ^ 2 * D.a 1 ≥ if B = 3 then 1 / 36 else 7 / 90 := by
    dsimp only [A, B]
    by_cases hB3 : 1 + D.j 1 = 3
    · have hj23 : ¬ (0 < D.j 2 + D.j 3) := by dsimp [B, C, E] at hBCE; omega
      simp only [hB3, ↓reduceIte, hj23] at h1 ⊢
      push_cast at h1 ⊢; linarith only [h1]
    · have hj23 : 0 < D.j 2 + D.j 3 := by dsimp [B, C, E] at hBCE; omega
      simp only [hB3, ↓reduceIte, hj23] at h1 ⊢
      push_cast at h1 ⊢; linarith only [h1]
  have hcost3 : A ^ 2 * D.a 0 + (B : ℝ) ^ 2 * D.a 1 + (C : ℝ) ^ 2 * D.a 2 ≥
      if E = 1 then 1 / 4 else 21 / 50 := by
    dsimp only [A, B, C, E]
    by_cases hE1 : 1 + D.j 3 = 1
    · have hj3 : ¬ (0 < D.j 3) := by omega
      simp only [hE1, ↓reduceIte, hj3] at h2 ⊢
      push_cast at h2 ⊢; linarith only [h2]
    · have hj3 : 0 < D.j 3 := by omega
      simp only [hE1, ↓reduceIte, hj3] at h2 ⊢
      push_cast at h2 ⊢; linarith only [h2]
  have hcost4 : A ^ 2 * D.a 0 + (B : ℝ) ^ 2 * D.a 1 + (C : ℝ) ^ 2 * D.a 2 +
      (E : ℝ) ^ 2 * D.a 3 ≥ 1 / 2 := by
    dsimp only [A, B, C, E]; push_cast at h3 ⊢; linarith only [h3]
  have hB1_area : B = 1 → (D.N : ℝ) ^ 2 * D.a 0 * D.a 1 ≥ 3 * 35 ^ 2 / 4 := by
    intro hB1
    have hj1 : D.j 1 = 0 := by dsimp [B] at hB1; omega
    have hdiff2 : (largePrimes n).card - D.j 0 = 2 := by
      rcases hcase with ⟨hc, _, hj0⟩ | ⟨hc, _, hj0⟩ <;> omega
    exact D.hB1_area hj1 hdiff2
  -- Apply the two passes of §4.
  have ht75 : (D.N : ℝ) * Real.sqrt (D.a 0) < 75 :=
    two_pass_t_lt_75 (D.ha_pos 0) (D.ha_pos 1) (D.ha_pos 2) (D.ha_pos 3)
      hA hN_cond D.ha0_min D.hdet D.ha1_min hb_lo hc_lo D.ha2_hi hd_lo
      (by dsimp [B]; omega) (by dsimp [C]; omega) (by dsimp [E]; omega) hBCE
      hcost2 hcost3 hcost4 hB1_area
  refine ⟨ht75, ?_⟩
  have hN750 : 750 * A ≤ (D.N : ℝ) := by
    rcases hN_cond with ⟨ha, h⟩ | ⟨ha, h⟩ <;> linarith only [ha, h]
  have hsmall : A * Real.sqrt (D.a 0) < 1 / 10 := by
    linarith only [ht75, mul_le_mul_of_nonneg_right hN750 (Real.sqrt_nonneg (D.a 0))]
  have hX : A ^ 2 * D.a 0 < 1 / 100 := by
    have ha : 0 ≤ A := Nat.cast_nonneg _
    have ht := pow_lt_pow_left₀ hsmall (mul_nonneg ha (Real.sqrt_nonneg _)) (by decide : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt (D.ha_pos 0).le] at ht
    linarith only [ht]
  intro k hk z hz
  dsimp only [A] at hX
  linarith only [hX, D.hfirst_round k hk z hz]

/-- The least positive annihilator of the section phases divides the torus order. -/
private lemma exists_restricted_order {x : E4} {n : ℕ} (hord : TorusOrder x n) (w : E4) :
    ∃ h : ℕ, RestrictedOrder {v ∈ D4 | ⟪v, w⟫_ℝ = 0} x h ∧ h ∣ n := by
  classical
  -- The set {k > 0 | ∀ v ∈ S, k (v·x) ∈ ℤ} contains n (since n x ∈ P4 = D4*)
  have hn_ann : ∀ v ∈ {v ∈ D4 | ⟪v, w⟫_ℝ = 0}, ∃ m : ℤ, (n : ℝ) * ⟪v, x⟫_ℝ = (m : ℝ) := by
    intro v ⟨hvD, _⟩
    have hnxP : (n : ℝ) • x ∈ P4 := hord.2.1
    obtain ⟨vz, hvz, hvev⟩ := hvD
    have hip : (n : ℝ) * ⟪v, x⟫_ℝ = ⟪v, (n : ℝ) • x⟫_ℝ := by rw [inner_smul_right]
    rw [hip]
    rcases hnxP with ⟨wz, hwz⟩ | ⟨wz, hwz⟩
    · refine ⟨∑ i : Fin 4, vz i * wz i, ?_⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [hvz i, hwz i]; ring
    · obtain ⟨k, hk⟩ := hvev
      refine ⟨∑ i : Fin 4, vz i * wz i + k, ?_⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Int.cast_add, Int.cast_sum, Int.cast_mul]
      have hkR : (∑ i : Fin 4, (vz i : ℝ)) = 2 * (k : ℝ) := by
        have := congr_arg ((↑) : ℤ → ℝ) hk; push_cast at this; linarith
      have hsum : ∑ i : Fin 4, (v i) * (((n : ℝ) • x) i) =
          ∑ i : Fin 4, (vz i : ℝ) * (wz i : ℝ) + (1 / 2 : ℝ) * ∑ i : Fin 4, (vz i : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [hvz i, hwz i]; ring
      have : ∑ i : Fin 4, ((n : ℝ) • x) i * v i = ∑ i : Fin 4, v i * ((n : ℝ) • x) i :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [this, hsum, hkR]; ring
  let P_ann (k : ℕ) : Prop := 0 < k ∧
    ∀ v ∈ {v ∈ D4 | ⟪v, w⟫_ℝ = 0}, ∃ m : ℤ, (k : ℝ) * ⟪v, x⟫_ℝ = (m : ℝ)
  have hex : ∃ k, P_ann k := ⟨n, hord.1, hn_ann⟩
  let h := Nat.find hex
  have hh_spec : P_ann h := Nat.find_spec hex
  refine ⟨h, ⟨hh_spec.1, hh_spec.2, fun k hk1 hkh hk2 =>
    Nat.find_min hex hkh ⟨hk1, hk2⟩⟩, ?_⟩
  -- Standard Euclidean remainder proves h ∣ n
  by_contra hndvd
  have hrem_pos : 0 < n % h := Nat.pos_of_ne_zero fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hrem_lt : n % h < h := Nat.mod_lt n hh_spec.1
  refine Nat.find_min hex hrem_lt ⟨hrem_pos, fun v hv => ?_⟩
  obtain ⟨m1, hm1⟩ := hn_ann v hv
  obtain ⟨m2, hm2⟩ := hh_spec.2 v hv
  refine ⟨m1 - (n / h : ℕ) * m2, ?_⟩
  have hdiv : (n : ℝ) = (h : ℝ) * ((n / h : ℕ) : ℝ) + ((n % h : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n h).symm
  rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  linear_combination hm1 - ((n / h : ℕ) : ℝ) * hm2 - ⟪v, x⟫_ℝ * hdiv

private lemma inner_intVec (v w : Fin 4 → ℤ) :
    ⟪intVec v, intVec w⟫_ℝ = (dot4 v w : ℝ) := by
  simp only [dot4, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Int.cast_sum, Int.cast_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm (w i : ℝ) (v i : ℝ)

/-- If the basis phases had a common factor with h, division by that factor
would give a smaller positive annihilator on the entire section. -/
private lemma section_triple {x : E4} {h : ℕ} {W : Fin 4 → ℤ} {b : Fin 3 → Fin 4 → ℤ}
    (hW : CanonicalDirW W (dot4 W W)) (hb : IsSectionBasis W b)
    (hres : RestrictedOrder {v ∈ D4 | ⟪v, (1 / 2 : ℝ) • intVec W⟫_ℝ = 0} x h) :
    ∃ u : Fin 3 → ℤ, TripleHasOrder h u ∧
      ∀ r : Fin 3, (h : ℝ) * ⟪intVec (b r), x⟫_ℝ = (u r : ℝ) := by
  have hu_ex : ∀ r : Fin 3, ∃ u : ℤ, (h : ℝ) * ⟪intVec (b r), x⟫_ℝ = (u : ℝ) := by
    intro r
    apply hres.2.1
    refine ⟨⟨b r, fun _ => rfl, Int.even_iff.mpr (hb.1 r).1⟩, ?_⟩
    rw [inner_smul_right, inner_intVec, (hb.1 r).2]
    simp
  choose u hu using hu_ex
  refine ⟨u, ?_, hu⟩
  unfold TripleHasOrder
  set d := Nat.gcd h (Nat.gcd (u 0).natAbs (Nat.gcd (u 1).natAbs (u 2).natAbs))
  have hd : d ∣ h := Nat.gcd_dvd_left _ _
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ hres.1
  by_contra hd_ne
  have hlt : h / d < h := Nat.div_lt_self hres.1 (by omega)
  have hpos := Nat.div_pos (Nat.le_of_dvd hres.1 hd) hd_pos
  have hdu : d ∣ Nat.gcd (u 0).natAbs (Nat.gcd (u 1).natAbs (u 2).natAbs) :=
    Nat.gcd_dvd_right _ _
  simp only [Nat.dvd_gcd_iff] at hdu
  have hdvd : ∀ r : Fin 3, (d : ℤ) ∣ u r := by
    intro r
    apply Int.natCast_dvd.mpr
    fin_cases r
    · exact hdu.1
    · exact hdu.2.1
    · exact hdu.2.2
  choose q hq using hdvd
  have hphase (r : Fin 3) : ((h / d : ℕ) : ℝ) * ⟪intVec (b r), x⟫_ℝ = (q r : ℝ) := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne' : (d : ℝ) ≠ 0)
    have hhd : (d : ℝ) * ((h / d : ℕ) : ℝ) = (h : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hd
    rw [← mul_assoc, hhd, hu]
    exact_mod_cast hq r
  refine hres.2.2 (h / d) hpos hlt fun v ⟨⟨vz, hvz, hvev⟩, hvw⟩ => ?_
  have hv_eq : v = intVec vz := by ext i; exact hvz i
  rw [hv_eq, inner_smul_right, inner_intVec, mul_eq_zero] at hvw
  have hv_dot : dot4 vz W = 0 := by exact_mod_cast hvw.resolve_left (by norm_num)
  obtain ⟨c, hc⟩ := section_basis_span_D4_perp hb hW vz (Int.even_iff.mp hvev) hv_dot
  have hv_comb : v = ∑ r : Fin 3, (c r : ℝ) • intVec (b r) := by
    ext i
    rw [hvz i, hc]
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_mul]
    rfl
  refine ⟨∑ r : Fin 3, c r * q r, ?_⟩
  rw [hv_comb, sum_inner, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [real_inner_smul_left, mul_left_comm, hphase, Int.cast_mul]

/-- Given `FourProjData` with `Pset = largePrimes n` (`card = 2, N ≥ 880` or `card = 3, N ≥ 1500`),
derive `False` using `two_pass_t_lt_75` and `Section4SmallDirCheck`. -/
theorem large_order_contradiction
    (hAVr : AV_RootPhaseExclusions)
    (hSec4 : Section4SmallDirCheck)
    (hCanon : ∀ w : E4, PrimitiveInP w → ∀ k : ℕ, ‖w‖ ^ 2 = (k : ℝ) →
      ∃ (g : E4 ≃ₗᵢ[ℝ] E4) (W : Fin 4 → ℤ), IsD4Sym g ∧
        g w = (1 / 2 : ℝ) • intVec W ∧ CanonicalDirW W (4 * k))
    {x : E4} {n : ℕ} (hobs : Obstruction x n)
    (D : FourProjData x n (largePrimes n))
    (hcase : ((largePrimes n).card = 3 ∧ 1500 ≤ D.N ∧ D.j 0 = 1) ∨
             ((largePrimes n).card = 2 ∧ 880 ≤ D.N ∧ D.j 0 = 0)) : False := by
  have hn_pos : 0 < n := hobs.1.2.1.1
  obtain ⟨ht75, h49⟩ := short_projection D hcase
  -- Extract the 2 unassigned primes q, r dividing N / l
  obtain ⟨Uset, hUsub, hUcard, hUdvd⟩ := D.hunassigned_dvd_Nl
  have hUcard2 : Uset.card = 2 := by
    rcases hcase with ⟨hc, _, hj0⟩ | ⟨hc, _, hj0⟩ <;> omega
  obtain ⟨q, r, hqr, hUeq⟩ := Finset.card_eq_two.mp hUcard2
  rw [hUeq, Finset.prod_pair hqr] at hUdvd
  have hqU : q ∈ Uset := by rw [hUeq]; simp
  have hrU : r ∈ Uset := by rw [hUeq]; simp
  have hq_info := Finset.mem_filter.mp (hUsub hqU)
  have hr_info := Finset.mem_filter.mp (hUsub hrU)
  have hq_prime := Nat.prime_of_mem_primeFactors hq_info.1
  have hr_prime := Nat.prime_of_mem_primeFactors hr_info.1
  -- t = (N / l) * ‖w‖ < 75
  have ht_eq : (D.N : ℝ) * Real.sqrt (D.a 0) = ((D.N / D.l : ℕ) : ℝ) * ‖D.w‖ := by
    rw [D.ha0_w, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg _)]
    have hdiv : (D.N : ℝ) = ((D.N / D.l : ℕ) : ℝ) * (D.l : ℝ) := by
      exact_mod_cast (Nat.div_mul_cancel D.hl_dvd).symm
    have hlne : (D.l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D.hl_pos.ne'
    rw [hdiv]; field_simp
  rw [ht_eq] at ht75
  have hw1 : 1 ≤ ‖D.w‖ := norm_ge_one_of_primitive D.hw_prim
  have hNl_pos : 0 < D.N / D.l := by
    have hNpos : 0 < D.N := by rcases hcase with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
    exact Nat.div_pos (Nat.le_of_dvd hNpos D.hl_dvd) D.hl_pos
  have hqr_le := Nat.le_of_dvd hNl_pos hUdvd
  have hqr_lt75 : q * r < 75 := by
    have hlt : ((D.N / D.l : ℕ) : ℝ) < 75 :=
      lt_of_le_of_lt (le_mul_of_one_le_right (Nat.cast_nonneg _) hw1) ht75
    exact hqr_le.trans_lt (by exact_mod_cast hlt)
  have hqr_cases : q * r = 35 ∨ q * r = 55 ∨ q * r = 65 :=
    prime_pair_lt_75 hq_prime hr_prime hq_info.2 hr_info.2 hqr hqr_lt75
  have h35 : (35 : ℝ) ≤ ((D.N / D.l : ℕ) : ℝ) := by
    exact_mod_cast (show 35 ≤ D.N / D.l by omega)
  obtain ⟨kw, hkw, _⟩ := norm_sq_mem_P4_int D.hw_prim.1
  have hkw_le4 : kw ≤ 4 := by
    have hlt := lt_of_le_of_lt (mul_le_mul_of_nonneg_right h35 (norm_nonneg D.w)) ht75
    have hsq := pow_lt_pow_left₀ hlt (by positivity) (by decide : 2 ≠ 0)
    rw [mul_pow, hkw] at hsq
    have hkw5 : (kw : ℝ) < 5 := by linarith only [hsq]
    have : kw < 5 := by exact_mod_cast hkw5
    omega
  obtain ⟨gSym, W, hgSym, hgw, hWcanon⟩ := hCanon D.w D.hw_prim kw hkw
  obtain ⟨h3, h32, h21, h10, hsum, hpos, hnorm, hpar, hprim⟩ := hWcanon
  have hW16 : CanonicalDirW W 16 :=
    ⟨h3, h32, h21, h10, hsum, hpos, by omega, hpar, hprim⟩
  obtain ⟨h, hh_res, hh_dvd⟩ := exists_restricted_order hobs.1.2.1 D.w
  have hg_le6 := small_prime_product_le_six D
  have hdiv_eq : h / Nat.gcd D.g h = D.N / D.l := D.hres_div h hh_res
  have hgcd_le6 : Nat.gcd D.g h ≤ 6 := (Nat.gcd_le_left h (by
    rw [D.hg_eq]
    exact Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos)).trans hg_le6
  have hh_eq : h = (D.N / D.l) * Nat.gcd D.g h := by
    rw [← hdiv_eq]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_right D.g h)).symm
  have hqr_dvd_h : q * r ∣ h := by
    rw [hh_eq]; exact dvd_mul_of_dvd_left hUdvd _
  have hdivisors : 35 ∣ h ∨ 55 ∣ h ∨ 65 ∣ h := by
    rcases hqr_cases with h1 | h1 | h1
    · left; rwa [← h1]
    · right; left; rwa [← h1]
    · right; right; rwa [← h1]
  have hh_ge2 : 2 ≤ h := by
    rcases hdivisors with hd | hd | hd <;> have := Nat.le_of_dvd hh_res.1 hd <;> omega
  have hhw_lt450 : (h : ℝ) * ‖D.w‖ < 450 := by
    have h1 : (h : ℝ) = ((D.N / D.l : ℕ) : ℝ) * (Nat.gcd D.g h : ℝ) := by exact_mod_cast hh_eq
    have h2 : (Nat.gcd D.g h : ℝ) ≤ 6 := by exact_mod_cast hgcd_le6
    calc
      (h : ℝ) * ‖D.w‖ = (Nat.gcd D.g h : ℝ) * (((D.N / D.l : ℕ) : ℝ) * ‖D.w‖) := by
        rw [h1]; ring
      _ ≤ 6 * (((D.N / D.l : ℕ) : ℝ) * ‖D.w‖) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      _ < 450 := by linarith only [ht75]
  have hh_lt450 : h < 450 := by
    have hlt : (h : ℝ) < 450 :=
      lt_of_le_of_lt (le_mul_of_one_le_right (Nat.cast_nonneg _) hw1) hhw_lt450
    exact_mod_cast hlt
  have hhW_lt : (h : ℤ) ^ 2 * dot4 W W < 4 * 450 ^ 2 := by
    have hsq := pow_lt_pow_left₀ hhw_lt450 (by positivity) (by decide : 2 ≠ 0)
    rw [mul_pow, hkw] at hsq
    have hbound : (h : ℤ) ^ 2 * (4 * (kw : ℤ)) < 4 * 450 ^ 2 := by
      have hR : (h : ℝ) ^ 2 * (4 * (kw : ℝ)) < 4 * 450 ^ 2 := by linarith only [hsq]
      exact_mod_cast hR
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)) hbound
  obtain ⟨b, hb_basis, _, hcheck⟩ := hSec4 W h hW16 hh_ge2 hh_lt450 hhW_lt hdivisors
  have hres_g : RestrictedOrder {v ∈ D4 | ⟪v, gSym D.w⟫_ℝ = 0} (gSym x) h :=
    (hgSym.preserves_RestrictedOrder_perp D.w x h).mpr hh_res
  rw [hgw] at hres_g
  have hW_prim : CanonicalDirW W (dot4 W W) :=
    ⟨h3, h32, h21, h10, hsum, hpos, le_rfl, hpar, hprim⟩
  obtain ⟨u, hu_ord, hu_eq⟩ := section_triple hW_prim hb_basis hres_g
  obtain ⟨a,v,ha,hv,he⟩ := normalize_triple hh_ge2 hn_pos hh_dvd hu_ord
  have hu_mod := unit_phases hu_eq he
  rcases hcheck v hv with hlift | hroot
  · -- Pull the rejected lift back to the original section.
    have hlt := transverseLiftRejected_sound (by norm_num : (0 : ℤ) < 400) hh_res.1 hn_pos hh_dvd
      hb_basis hW_prim hu_mod hlift
    have hlt := recover_lift ha hlt
    rw [← hgw] at hlt
    have hlt' : ProjDistSqLt {v ∈ D4 | ⟪v, D.w⟫_ℝ = 0} x n (49 / 400) :=
      (hgSym.preserves_ProjDistSqLt_perp D.w x n (49 / 400)).mp (by simpa using hlt)
    obtain ⟨k, hk, z, hz, hzn⟩ := hlt'
    exact (not_lt_of_ge (h49 k hk z hz)) hzn
  · have hn4 : 4 < n := by
      have := Nat.le_of_dvd hn_pos hh_dvd
      rcases hdivisors with hd | hd | hd <;> have := Nat.le_of_dvd hh_res.1 hd <;> omega
    have hobs_g := unit_obstruction ((hgSym.preserves_Obstruction x n).mpr hobs) hn4 ha
    exact transverseRootRejected_sound hh_res.1 hb_basis hu_mod hroot (hAVr _ n hobs_g)

/-- Among three distinct primes at least five, one is at least eleven,
and the other two have product at least thirty-five. -/
private lemma three_large_primes_ge {n : ℕ} {U : Finset ℕ}
    (hsub : U ⊆ largePrimes n) (hcard : U.card = 3) : 385 ≤ ∏ p ∈ U, p := by
  have hinfo (p : ℕ) (hp : p ∈ U) : Nat.Prime p ∧ 5 ≤ p := by
    obtain ⟨hmem, h5⟩ := Finset.mem_filter.mp (hsub hp)
    exact ⟨Nat.prime_of_mem_primeFactors hmem, h5⟩
  have hpair (p q : ℕ) (hp : p ∈ U) (hq : q ∈ U) (hpq : p ≠ q) : 35 ≤ p * q := by
    by_cases h : p * q < 75
    · have := prime_pair_lt_75 (hinfo p hp).1 (hinfo q hq).1 (hinfo p hp).2 (hinfo q hq).2 hpq h
      omega
    · omega
  have hsmall (p : ℕ) (hp : p ∈ U) : p = 5 ∨ p = 7 ∨ 11 ≤ p := by
    obtain ⟨hprime, h5⟩ := hinfo p hp
    by_cases h : 11 ≤ p
    · exact Or.inr (Or.inr h)
    · interval_cases p <;> first | decide | exact absurd hprime (by decide)
  obtain ⟨p, q, r, hpq, hpr, hqr, heq⟩ := Finset.card_eq_three.mp hcard
  have hp : p ∈ U := by rw [heq]; simp
  have hq : q ∈ U := by rw [heq]; simp
  have hr : r ∈ U := by rw [heq]; simp
  rw [heq, Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_pair hqr]
  have hbig : 11 ≤ p ∨ 11 ≤ q ∨ 11 ≤ r := by
    have := hsmall p hp
    have := hsmall q hq
    have := hsmall r hr
    omega
  rcases hbig with h | h | h
  · exact Nat.mul_le_mul h (hpair q r hq hr hqr)
  · rw [mul_left_comm]
    exact Nat.mul_le_mul h (hpair p r hp hr hpr)
  · rw [← mul_assoc, mul_comm]
    exact Nat.mul_le_mul h (hpair p q hp hq hpq)

/-- In the three-prime case, N ≥ 1500 forces l ≥ 7 by the shortest-vector bound.
With no prime assigned in the first step this would give N ≥ 385 * 7. -/
private lemma first_assignment_three {x : E4} {n : ℕ} (D : FourProjData x n (largePrimes n))
    (hc : (largePrimes n).card = 3) (hN : 1500 ≤ D.N) : D.j 0 = 1 := by
  have hs := D.hj_sum.trans hc
  have hjlt : D.j 0 < 2 := by
    by_contra! hj
    exact (not_lt_of_ge hN) (nat_lt_of_det_and_lp D.hdet (bound_k3_j1_ge2 hs hj D.hfeas)
      (by norm_num))
  have hl7 : 7 ≤ D.l := by
    by_contra! hlt
    have hl6 : (D.l : ℝ) ≤ 6 := by exact_mod_cast (show D.l ≤ 6 by omega)
    have hNR : (1500 : ℝ) ≤ D.N := by exact_mod_cast hN
    have hsqrt : (36 : ℝ) < Real.sqrt D.N :=
      (Real.lt_sqrt (by norm_num)).mpr (by linarith only [hNR])
    have hlpos : (0 : ℝ) < D.l := by exact_mod_cast D.hl_pos
    have hmin := D.ha0_min
    rw [D.ha0_w, div_le_div_iff₀ (by positivity) (by linarith only [hsqrt])] at hmin
    have hw : 1 ≤ ‖D.w‖ ^ 2 := one_le_pow₀ (norm_ge_one_of_primitive D.hw_prim)
    have hbound := mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg (D.N : ℝ))
    linarith only [hsqrt, hmin, hbound, pow_le_pow_left₀ hlpos.le hl6 2]
  by_contra hj
  have hzero : D.j 0 = 0 := by omega
  obtain ⟨U, hsub, hcard, hdvd⟩ := D.hunassigned_dvd_Nl
  rw [hc, hzero, Nat.sub_zero] at hcard
  have hpos := Nat.div_pos (Nat.le_of_dvd (show 0 < D.N by omega) D.hl_dvd) D.hl_pos
  have hquot := (three_large_primes_ge hsub hcard).trans (Nat.le_of_dvd hpos hdvd)
  have hlow := Nat.mul_le_mul hquot hl7
  rw [Nat.div_mul_cancel D.hl_dvd] at hlow
  have hupp : D.N < 2400 := nat_lt_of_det_and_lp D.hdet (bound_k3_all hs D.hfeas) (by norm_num)
  omega

/-- **Order Lemma (§1 & §§2–4):** Every obstruction `(x, n)` satisfies
`OrderLemmaBounds n` (`k ≤ 3`, `mp < 440`, `mpq < 880`, `mpqr < 1500`, `m < 440`, `128 < n < 9000`). -/
theorem order_lemma
    (hAR : AR_OrderGt128) (hAV : AV_Rank12AndScalarMean) (hAVr : AV_RootPhaseExclusions)
    (hG : G_LatticeMinBounds) (hSec4 : Section4SmallDirCheck)
    (hTrans : ∀ (x : E4) (n : ℕ), Obstruction x n → ∀ w : E4, PrimitiveInP w →
      ProjDistSqLt {v ∈ D4 | ⟪v, w⟫_ℝ = 0} x n (31 / 250))
    (hCanon : ∀ w : E4, PrimitiveInP w → ∀ k : ℕ, ‖w‖ ^ 2 = (k : ℝ) →
      ∃ (g : E4 ≃ₗᵢ[ℝ] E4) (W : Fin 4 → ℤ), IsD4Sym g ∧
        g w = (1 / 2 : ℝ) • intVec W ∧ CanonicalDirW W (4 * k)) :
    OrderLemmaStmt := by
  intro x n hobs
  have hn_gt128 : 128 < n := hAR x n hobs
  have hn_pos : 0 < n := by omega
  have hcard_le3 : (largePrimes n).card ≤ 3 := card_largePrimes_le_three hG hAV hAVr hTrans hobs
  obtain ⟨hm0, h1p, _⟩ := preliminary_order_bounds hG hAV hAVr hTrans hobs
  -- Mark all primes above three, so that n = N * g with g ≤ 6.
  obtain ⟨D⟩ := exists_fourProjData hG hAV hAVr hTrans hobs Finset.Subset.rfl (by omega)
  have hN : D.N = (n / rad n) * (∏ p ∈ largePrimes n, p) := by
    rw [D.hN_eq, D.hg_eq]
    exact N_eq_m_mul_prod hn_pos (Finset.filter_subset _ _)
  have htwo (hc : (largePrimes n).card = 2) : D.N < 880 := by
    by_contra! hge
    have hj : D.j 0 = 0 := by
      by_contra hne
      have hlp := bound_k2_j1_pos (D.hj_sum.trans hc) (by omega) D.hfeas
      exact (not_lt_of_ge hge) (nat_lt_of_det_and_lp D.hdet hlp (by norm_num))
    exact large_order_contradiction hAVr hSec4 hCanon hobs D (Or.inr ⟨hc, hge, hj⟩)
  have hN_lt : D.N < 1500 := by
    have hcases : (largePrimes n).card = 0 ∨ (largePrimes n).card = 1 ∨
        (largePrimes n).card = 2 ∨ (largePrimes n).card = 3 := by omega
    rcases hcases with hc | hc | hc | hc
    · have hem := Finset.card_eq_zero.mp hc
      rw [hN, hem, Finset.prod_empty, mul_one]
      exact (hm0 hem).trans (by decide)
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
      rw [hN, hp, Finset.prod_singleton]
      exact (h1p p (by rw [hp]; simp)).trans (by decide)
    · exact (htwo hc).trans (by decide)
    · by_contra! hge
      exact large_order_contradiction hAVr hSec4 hCanon hobs D
        (Or.inl ⟨hc, hge, first_assignment_three D hc hge⟩)
  have h3p_1500 : ∀ p ∈ largePrimes n, ∀ q ∈ largePrimes n, ∀ r ∈ largePrimes n,
      p ≠ q → p ≠ r → q ≠ r → (n / rad n) * p * q * r < 1500 := by
    intro p hp q hq r hr hpq hpr hqr
    have hsub : ({p, q, r} : Finset ℕ) ⊆ largePrimes n := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hp, hq, hr⟩
    have hPeq : largePrimes n = {p, q, r} := by
      refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr]
      exact hcard_le3
    rw [hN, hPeq, Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_pair hqr,
      ← mul_assoc, ← mul_assoc] at hN_lt
    exact hN_lt
  have h2p_880 : ∀ p ∈ largePrimes n, ∀ q ∈ largePrimes n, p ≠ q → (n / rad n) * p * q < 880 := by
    intro p hp q hq hpq
    by_cases hcard3 : (largePrimes n).card = 3
    · -- Use the third prime to bound the pair.
      have hne : ((largePrimes n).erase p |>.erase q).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩),
          Finset.card_erase_of_mem hp]; omega
      obtain ⟨r, hr⟩ := hne
      have hrq : r ≠ q := (Finset.mem_erase.mp hr).1
      have hrp : r ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have hrm : r ∈ largePrimes n := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
      have h1500 := h3p_1500 p hp q hq r hrm hpq hrp.symm hrq.symm
      have hr5 : 5 ≤ r := (Finset.mem_filter.mp hrm).2
      have hmul := (Nat.mul_le_mul_left (n / rad n * p * q) hr5).trans_lt h1500
      omega
    · have hsub : ({p, q} : Finset ℕ) ⊆ largePrimes n := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hp, hq⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hpq] at hc
      have hc2 : (largePrimes n).card = 2 := by omega
      have hPeq : largePrimes n = {p, q} := by
        refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
        rw [Finset.card_pair hpq, hc2]
      have hlt := htwo hc2
      rwa [hN, hPeq, Finset.prod_pair hpq, ← mul_assoc] at hlt
  have hn_lt9000 : n < 9000 := by
    have hn : n = D.N * D.g := by rw [D.hN_eq, Nat.div_mul_cancel D.hg_dvd]
    calc
      n = D.N * D.g := hn
      _ ≤ D.N * 6 := Nat.mul_le_mul_left _ (small_prime_product_le_six D)
      _ < 9000 := by omega
  exact ⟨hcard_le3, h1p, h2p_880, h3p_1500, hm0, hn_gt128, hn_lt9000⟩

end AllOrdersGap.Sec4OrderLemma
