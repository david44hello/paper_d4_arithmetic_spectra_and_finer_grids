-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Statements
public import AllOrdersGap.Sec4Convexity

/-!
# Section 2b: Volume, Adjoined-Lattice, and Transverse Bounds at `31/250 = 0.124`

Assume `AV_TransverseCompression` and a point of order `n > 1` with `NoExcludedRootPatterns x`.
If `w ∈ P` is primitive, `S = D₄ ∩ w^⊥` has restricted order `h` and `d_S^2(x) ≥ 31/250`,
with `s = rad(h)` and `R = (h / s) * ‖w‖`, then:
- `R² ≤ 84` (volume bound `4 R² < 340` + integrality of `‖w‖²`)
- `R * p < 50` for every prime `p ∣ h`
- `R * p * q < 300` for distinct primes `p, q ≥ 5` dividing `h`
- `(largePrimes h).card ≤ 2`
- `h * ‖w‖ < 1800`.
-/

@[expose] public section
noncomputable section

namespace AllOrdersGap.Sec2Transverse

open Real AllOrdersGap.Sec4Convexity
open scoped BigOperators InnerProductSpace

/-- For any `w ∈ P₄`, `‖w‖²` is a nonnegative integer (`|2w|² ≡ 0 (mod 4)`). -/
lemma norm_sq_mem_P4_int {w : E4} (hw : w ∈ P4) :
    ∃ k : ℕ, ‖w‖ ^ 2 = (k : ℝ) ∧ (w ≠ 0 → 1 ≤ k) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rcases hw with ⟨z, hz⟩ | ⟨z, hz⟩
  · refine ⟨(∑ i : Fin 4, (z i) ^ 2).toNat, ?_, ?_⟩
    · have hnn : 0 ≤ ∑ i : Fin 4, (z i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hcast : (((∑ i : Fin 4, (z i) ^ 2).toNat : ℕ) : ℝ) = ∑ i : Fin 4, (z i : ℝ) ^ 2 := by
        have h1 : (((∑ i : Fin 4, (z i) ^ 2).toNat : ℕ) : ℤ) = ∑ i : Fin 4, (z i) ^ 2 :=
          Int.toNat_of_nonneg hnn
        have h2 := congr_arg ((↑) : ℤ → ℝ) h1
        push_cast at h2; exact h2
      rw [hcast]
      refine Finset.sum_congr rfl fun i _ => by rw [hz i]
    · intro hne
      have hex : ∃ i : Fin 4, z i ≠ 0 := by
        by_contra hall; push Not at hall
        apply hne; ext i; simp [hz i, hall i]
      obtain ⟨i₀, hi₀⟩ := hex
      have hpos : 1 ≤ ∑ i : Fin 4, (z i) ^ 2 := by
        have h1 : 1 ≤ (z i₀) ^ 2 := by
          have : 0 < (z i₀) ^ 2 := sq_pos_of_ne_zero hi₀
          omega
        have h2 : (z i₀) ^ 2 ≤ ∑ i : Fin 4, (z i) ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ i₀)
        omega
      omega
  · -- Each coordinate is z_i + 1/2, so 4 * (z_i + 1/2)^2 = (2 z_i + 1)^2 ≡ 1 (mod 4)
    have hsum4 : 4 ∣ ∑ i : Fin 4, (2 * z i + 1) ^ 2 := by
      simp only [Fin.sum_univ_four]
      refine ⟨(z 0) ^ 2 + z 0 + (z 1) ^ 2 + z 1 + (z 2) ^ 2 + z 2 + (z 3) ^ 2 + z 3 + 1, ?_⟩
      ring
    obtain ⟨m, hm⟩ := hsum4
    have hm_pos : 1 ≤ m := by
      have hge4 : 4 ≤ ∑ i : Fin 4, (2 * z i + 1) ^ 2 := by
        have h1 : ∀ i : Fin 4, 1 ≤ (2 * z i + 1) ^ 2 := fun i => by
          have : 0 < (2 * z i + 1) ^ 2 := sq_pos_of_ne_zero (by omega)
          omega
        calc (4 : ℤ) = ∑ _i : Fin 4, (1 : ℤ) := by decide
          _ ≤ ∑ i : Fin 4, (2 * z i + 1) ^ 2 := Finset.sum_le_sum fun i _ => h1 i
      omega
    refine ⟨m.toNat, ?_, fun _ => by omega⟩
    have hmR : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
      have h1 : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h1
    rw [hmR]
    have hEq : 4 * (∑ i : Fin 4, (w i) ^ 2) = 4 * (m : ℝ) := by
      have h1 : 4 * (∑ i : Fin 4, (w i) ^ 2) = ∑ i : Fin 4, ((2 * z i + 1 : ℤ) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hz i]; push_cast; ring
      rw [h1]
      have h2 := congr_arg ((↑) : ℤ → ℝ) hm
      push_cast at h2
      rw [← h2]
      push_cast; rfl
    linarith

lemma norm_ge_one_of_primitive {w : E4} (hw : PrimitiveInP w) : 1 ≤ ‖w‖ := by
  obtain ⟨k, hk, hk1⟩ := norm_sq_mem_P4_int hw.1
  have h1 : (1 : ℝ) ≤ ‖w‖ ^ 2 := by
    rw [hk]; exact_mod_cast hk1 hw.2.1
  nlinarith [norm_nonneg w]

/-- For the primitive section, under AV compression and both root exclusions at order `n > 1`, `d_S^2(x) ≥ 31/250` gives `R² ≤ 84`. -/
theorem volume_bound_R_sq_le_84 (hAVc : AV_TransverseCompression)
    {x w : E4} {n h : ℕ}
    (hn : 1 < n) (hord : TorusOrder x n) (hroot : NoExcludedRootPatterns x)
    (hw : PrimitiveInP w)
    (hres : RestrictedOrder {v ∈ D4 | ⟪v, w⟫_ℝ = 0} x h)
    (hge : ProjDistSqGe {v ∈ D4 | ⟪v, w⟫_ℝ = 0} x n (31 / 250)) :
    (((h / rad h : ℕ) : ℝ) * ‖w‖) ^ 2 ≤ 84 := by
  set R : ℝ := ((h / rad h : ℕ) : ℝ) * ‖w‖
  obtain ⟨hvol, _⟩ := hAVc x n w h (31 / 250) hn hord hroot hw hres hge
  obtain ⟨a, b, δ, ε, d1, d2, ha_ev, ha2, hb_ev, hab, hδ_lo, hb_hi, hε_pos, hvol_eq,
    hd1, hstep1, hstep2, h22, h24, h26, h44, h46, h48, h6⟩ := hvol
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hδ_pos : 0 < δ := by linarith
  -- Prove 4 * R^2 < 340
  have h4R2_lt : 4 * R ^ 2 < 340 := by
    have ha_lt8 : a < 8 := by
      by_contra hge8
      push Not at hge8
      have hne2 : a ≠ 2 := by omega
      simp only [hne2, ↓reduceIte] at hd1
      have ha8R : (8 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hge8
      have hd1_le : d1 ≤ 1 / 32 := by
        refine hd1.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hδ_lt6 : δ < 6 := by
        have h1 : 31 / 250 - 1 / 32 ≤ 1 / (2 * δ) := by linarith
        rw [le_div_iff₀ (by positivity)] at h1
        linarith
      linarith
    -- Since a is even and 2 ≤ a < 8, a ∈ {2, 4, 6}
    have ha_cases : a = 2 ∨ a = 4 ∨ a = 6 := by
      obtain ⟨k, rfl⟩ := ha_ev; omega
    rcases ha_cases with rfl | rfl | rfl
    · -- a = 2: δ < 7.31, b ∈ {2, 4, 6}
      simp only [↓reduceIte] at hd1
      have hδ_lt : δ < 731 / 100 := by
        have h1 : 31 / 250 - 1 / 18 ≤ 1 / (2 * δ) := by linarith
        rw [le_div_iff₀ (by positivity)] at h1
        linarith
      have hb_lt8 : b < 8 := by
        have hbR : (b : ℝ) < 8 := by norm_num at hb_hi; linarith
        exact_mod_cast hbR
      have hb_cases : b = 2 ∨ b = 4 ∨ b = 6 := by
        obtain ⟨k, rfl⟩ := hb_ev; omega
      rcases hb_cases with rfl | rfl | rfl
      · obtain ⟨hd2, hΔ⟩ := h22 rfl rfl
        have hε_le : 4 * (31 / 250 - 1 / 9) * ε ≤ 1 := by
          have h1 : 31 / 250 - 1 / 9 ≤ 1 / (4 * ε) := by linarith
          rw [le_div_iff₀ (by positivity)] at h1; linarith
        norm_num at hvol_eq hΔ; nlinarith [hvol_eq]
      · obtain ⟨hd2, hΔ⟩ := h24 rfl rfl
        have hε_le : 4 * (31 / 250 - 17 / 144) * ε ≤ 1 := by
          have h1 : 31 / 250 - 17 / 144 ≤ 1 / (4 * ε) := by linarith
          rw [le_div_iff₀ (by positivity)] at h1; linarith
        norm_num at hvol_eq hΔ; nlinarith [hvol_eq]
      · obtain ⟨hd2, hΔ⟩ := h26 rfl rfl
        have hε_le : 4 * (31 / 250 - 10 / 99) * ε ≤ 1 := by
          have h1 : 31 / 250 - 10 / 99 ≤ 1 / (4 * ε) := by linarith
          rw [le_div_iff₀ (by positivity)] at h1; linarith
        norm_num at hvol_eq hΔ; nlinarith [hvol_eq]
    · -- a = 4: δ < 8.14, b ∈ {4, 6, 8}
      simp only [(by decide : ¬ (4 = 2)), ↓reduceIte] at hd1
      have hδ_lt : δ < 814 / 100 := by
        have h1 : 31 / 250 - 1 / 16 ≤ 1 / (2 * δ) := by norm_num at hd1; linarith
        rw [le_div_iff₀ (by positivity)] at h1
        linarith
      have hb_lt10 : b < 10 := by
        have hbR : (b : ℝ) < 10 := by norm_num at hb_hi; linarith
        exact_mod_cast hbR
      have hb_cases : b = 4 ∨ b = 6 ∨ b = 8 := by
        obtain ⟨k, rfl⟩ := hb_ev; omega
      rcases hb_cases with rfl | rfl | rfl
      · obtain ⟨hd2, hΔ⟩ := h44 rfl rfl
        have hε_le : 4 * (31 / 250 - 1 / 9) * ε ≤ 1 := by
          have h1 : 31 / 250 - 1 / 9 ≤ 1 / (4 * ε) := by linarith
          rw [le_div_iff₀ (by positivity)] at h1; linarith
        norm_num at hvol_eq hΔ; nlinarith [hvol_eq]
      · obtain ⟨hd2, hΔ⟩ := h46 rfl rfl
        have hε_le : 4 * (31 / 250 - 5 / 48) * ε ≤ 1 := by
          have h1 : 31 / 250 - 5 / 48 ≤ 1 / (4 * ε) := by linarith
          rw [le_div_iff₀ (by positivity)] at h1; linarith
        norm_num at hvol_eq hΔ; nlinarith [hvol_eq]
      · obtain ⟨hd2, hΔ⟩ := h48 rfl rfl
        have hε_le : 4 * (31 / 250 - 3 / 32) * ε ≤ 1 := by
          have h1 : 31 / 250 - 3 / 32 ≤ 1 / (4 * ε) := by linarith
          rw [le_div_iff₀ (by positivity)] at h1; linarith
        norm_num at hvol_eq hΔ; nlinarith [hvol_eq]
    · -- a = 6: δ < 6.08, Δ < 37, d2 ≤ 1/12
      simp only [(by decide : ¬ (6 = 2)), ↓reduceIte] at hd1
      have hδ_lt : δ < 608 / 100 := by
        have h1 : 31 / 250 - 1 / 24 ≤ 1 / (2 * δ) := by norm_num at hd1; linarith
        rw [le_div_iff₀ (by positivity)] at h1
        linarith
      have hd2 := h6 rfl
      have hε_le : 4 * (31 / 250 - 1 / 12) * ε ≤ 1 := by
        have h1 : 31 / 250 - 1 / 12 ≤ 1 / (4 * ε) := by linarith
        rw [le_div_iff₀ (by positivity)] at h1; linarith
      have hΔ_lt : (6 : ℝ) * δ < 37 := by linarith
      norm_num at hvol_eq; nlinarith [hvol_eq]
  -- Integrality of R² gives R² ≤ 84
  obtain ⟨k, hk, _⟩ := norm_sq_mem_P4_int hw.1
  have hR2_int : R ^ 2 = (((h / rad h) ^ 2 * k : ℕ) : ℝ) := by
    simp only [R, mul_pow, hk]
    push_cast; ring
  rw [hR2_int] at h4R2_lt ⊢
  have hnat : (h / rad h) ^ 2 * k < 85 := by
    have hlt : (((h / rad h) ^ 2 * k : ℕ) : ℝ) < ((85 : ℕ) : ℝ) := by norm_num at h4R2_lt ⊢; linarith
    exact_mod_cast hlt
  exact_mod_cast (by omega : (h / rad h) ^ 2 * k ≤ 84)

private lemma prime_dvd_finset_prod {p : ℕ} (hp : Nat.Prime p) (s : Finset ℕ)
    (hdvd : p ∣ ∏ q ∈ s, q) : ∃ q ∈ s, p ∣ q := by
  induction s using Finset.induction_on with
  | empty => exact (hp.ne_one (by simpa using hdvd)).elim
  | insert a t hat ih =>
    rw [Finset.prod_insert hat] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · obtain ⟨q, hqt, hq⟩ := ih h2
      exact ⟨q, Finset.mem_insert_of_mem hqt, hq⟩

/-- Under AV compression and the root exclusions at order `n > 1`, the same primitive section with `d_S^2(x) ≥ 31/250` satisfies
`R * p < 50`, `R * p * q < 300`, `(largePrimes h).card ≤ 2`, and `h * ‖w‖ < 1800`. -/
theorem adjoined_bounds_at_0124 (hAVc : AV_TransverseCompression)
    {x w : E4} {n h : ℕ}
    (hn : 1 < n) (hord : TorusOrder x n) (hroot : NoExcludedRootPatterns x)
    (hw : PrimitiveInP w)
    (hres : RestrictedOrder {v ∈ D4 | ⟪v, w⟫_ℝ = 0} x h)
    (hge : ProjDistSqGe {v ∈ D4 | ⟪v, w⟫_ℝ = 0} x n (31 / 250)) :
    let R : ℝ := ((h / rad h : ℕ) : ℝ) * ‖w‖
    R ^ 2 ≤ 84 ∧
    (largePrimes h).card ≤ 2 ∧
    (∀ p ∈ h.primeFactors, R * (p : ℝ) < 50) ∧
    (∀ p ∈ largePrimes h, ∀ q ∈ largePrimes h, p ≠ q → R * (p : ℝ) * (q : ℝ) < 300) ∧
    (h : ℝ) * ‖w‖ < 1800 := by
  intro R
  have hR2 : R ^ 2 ≤ 84 := volume_bound_R_sq_le_84 hAVc hn hord hroot hw hres hge
  have hw1 : 1 ≤ ‖w‖ := norm_ge_one_of_primitive hw
  have hrad_dvd : rad h ∣ h := by
    unfold rad
    exact Finset.prod_primes_dvd h (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
      (fun p hp => Nat.dvd_of_mem_primeFactors hp)
  have hdiv_pos : 1 ≤ h / rad h := by
    have hrad_pos : 0 < rad h := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have hrad_le : rad h ≤ h := Nat.le_of_dvd hres.1 hrad_dvd
    exact Nat.div_pos hrad_le hrad_pos
  have hR_ge1 : 1 ≤ R := by
    have h1 : (1 : ℝ) ≤ ((h / rad h : ℕ) : ℝ) := by exact_mod_cast hdiv_pos
    nlinarith
  have hR_lt10 : R < 10 := by nlinarith
  obtain ⟨_, hadj⟩ := hAVc x n w h (31 / 250) hn hord hroot hw hres hge
  -- 1. Single prime bound R * p < 50
  have h1p : ∀ p ∈ h.primeFactors, R * (p : ℝ) < 50 := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    by_cases hp5 : 5 ≤ p
    · by_contra hge50
      push Not at hge50
      have hsub : {p} ⊆ largePrimes h := by
        intro q hq; rw [Finset.mem_singleton.mp hq]
        exact Finset.mem_filter.mpr ⟨hp, hp5⟩
      obtain ⟨d, t, dJ, hdM, ht_pos, ht3, hstep, hd_eq, hd_lt, hΔ_bd⟩ :=
        hadj {p} hsub (by simp) (by simp)
      simp only [Finset.prod_singleton] at hdM ht3 hstep hd_eq hd_lt hΔ_bd
      have ht_lt : t < 59 / 1000 := by
        have h1 : t ^ 3 ≤ 1 / (2 * 50 ^ 2) := by
          refine ht3.trans ?_
          apply one_div_le_one_div_of_le (by norm_num)
          nlinarith
        have h2 : (1 / (2 * 50 ^ 2) : ℝ) < (59 / 1000) ^ 3 := by norm_num
        have hdiff : t ^ 3 < (59 / 1000 : ℝ) ^ 3 := lt_of_le_of_lt h1 h2
        by_contra hge; push Not at hge
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 59 / 1000) hge 3
        linarith
      have hd_cases : d = 1 ∨ d = p := (Nat.dvd_prime hp_prime).mp hdM
      rcases hd_cases with rfl | rfl
      · -- d = 1 < p: j = 0, dJ ≤ 19/180
        have hdlt : 1 < p := hp_prime.one_lt
        have hj0 : (1 : ℕ).primeFactors.card = 0 := by simp
        rw [hj0] at hstep
        have hdJ1 := hd_lt hdlt
        norm_num at hstep; linarith
      · -- d = p: j = 1, dJ ≤ 17/144
        have hj1 : (Nat.primeFactors d).card = 1 := by
          rw [Nat.Prime.primeFactors hp_prime, Finset.card_singleton]
        rw [hj1] at hstep
        have hdJ1 := hd_eq rfl
        have ht_lo : 59 / 10000 ≤ t := by norm_num at hstep; linarith
        have hΔ_ge : 36 ≤ 4 * R ^ 2 * (d : ℝ) ^ 2 * t := by nlinarith
        have hdJ2 := hΔ_bd hΔ_ge
        have hinv : 1 / (4 * R ^ 2 * (d : ℝ) ^ 2 * t) ≤ (1 / 10000 : ℝ) / t := by
          rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
          have hRd2 : (2500 : ℝ) ≤ R ^ 2 * (d : ℝ) ^ 2 := by
            have : (50 : ℝ) ^ 2 ≤ (R * (d : ℝ)) ^ 2 := by nlinarith
            linarith
          nlinarith
        have hmax := id_plus_inv_le_max (β := 1 / 10000) (by norm_num)
          (by norm_num : (0 : ℝ) < 59 / 10000) ht_lo ht_lt.le
        have hlt_max : max ((59 / 10000 : ℝ) + (1 / 10000) / (59 / 10000))
            ((59 / 1000 : ℝ) + (1 / 10000) / (59 / 1000)) < 31 / 250 - 1 / 16 := by
          rw [max_lt_iff]; constructor <;> norm_num
        norm_num at hstep; linarith
    · -- p ∈ {2, 3}: R * p ≤ 3 * R < 30 < 50
      have hp3 : (p : ℝ) ≤ 3 := by
        have hlt5 : p < 5 := by omega
        have h2 := hp_prime.two_le
        have : p = 2 ∨ p = 3 := by
          interval_cases p
          · left; rfl
          · right; rfl
          · exfalso; exact absurd hp_prime (by decide)
        exact_mod_cast (by omega : p ≤ 3)
      nlinarith
  -- 2. Two large primes bound R * p * q < 300
  have h2p : ∀ p ∈ largePrimes h, ∀ q ∈ largePrimes h, p ≠ q → R * (p : ℝ) * (q : ℝ) < 300 := by
    intro p hp q hq hpq
    by_contra hge300
    push Not at hge300
    have hsub : {p, q} ⊆ largePrimes h := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact hp
      · rw [Finset.mem_singleton.mp hr']; exact hq
    have hcard2 : ({p, q} : Finset ℕ).card = 2 := Finset.card_pair hpq
    obtain ⟨d, t, dJ, hdM, ht_pos, ht3, hstep, hd_eq, hd_lt, hΔ_bd⟩ :=
      hadj {p, q} hsub (by omega) (by omega)
    have hprod : ∏ r ∈ ({p, q} : Finset ℕ), r = p * q := Finset.prod_pair hpq
    rw [hprod] at hdM ht3 hd_eq hd_lt
    have hQ : 300 ≤ R * ((p * q : ℕ) : ℝ) := by push_cast; linarith
    have ht_lt : t < 18 / 1000 := by
      have h1 : t ^ 3 ≤ 1 / (2 * 300 ^ 2) := by
        refine ht3.trans ?_
        apply one_div_le_one_div_of_le (by norm_num)
        nlinarith
      have h2 : (1 / (2 * 300 ^ 2) : ℝ) < (18 / 1000) ^ 3 := by norm_num
      have hdiff : t ^ 3 < (18 / 1000 : ℝ) ^ 3 := lt_of_le_of_lt h1 h2
      by_contra hge; push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 18 / 1000) hge 3
      linarith
    have hpf_sub : d.primeFactors ⊆ {p, q} := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd := (Nat.dvd_of_mem_primeFactors hr).trans hdM
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      rcases hrp.dvd_mul.mp hrd with h1 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hrp hpp).mp h1]; exact Finset.mem_insert_self p {q}
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hrp hqp).mp h2))
    have hj_le2 : d.primeFactors.card ≤ 2 := (Finset.card_le_card hpf_sub).trans hcard2.le
    by_cases hdeq : d = p * q
    · -- d = p * q, j = 2
      subst hdeq
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have hpf_eq : (p * q).primeFactors = {p, q} := by
        rw [Nat.primeFactors_mul hpp.ne_zero hqp.ne_zero, hpp.primeFactors, hqp.primeFactors]
        ext r; simp
      rw [hpf_eq, hcard2] at hstep
      have hdJ1 := hd_eq rfl
      have ht_lo : 26 / 10000 < t := by norm_num at hstep; linarith
      have hΔ_ge : 900 < 4 * R ^ 2 * ((p * q : ℕ) : ℝ) ^ 2 * t := by
        have hQ2 : 300 ^ 2 ≤ R ^ 2 * ((p * q : ℕ) : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hdJ2 := hΔ_bd (by linarith)
      have hinv : 1 / (4 * R ^ 2 * ((p * q : ℕ) : ℝ) ^ 2 * t) < 1 / 900 :=
        one_div_lt_one_div_of_lt (by norm_num) hΔ_ge
      norm_num at hstep; linarith
    · -- d < p * q, so j ≤ 1
      have hdlt : d < p * q := lt_of_le_of_ne (Nat.le_of_dvd (by
        have h1 := (Finset.mem_filter.mp hp).2; have h2 := (Finset.mem_filter.mp hq).2; positivity) hdM) hdeq
      have hj_le1 : d.primeFactors.card ≤ 1 := by
        by_contra hgt1
        have hj2 : d.primeFactors.card = 2 := by omega
        have heq_pf : d.primeFactors = {p, q} := Finset.eq_of_subset_of_card_le hpf_sub (by omega)
        have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors (by rw [heq_pf]; simp)
        have hq_dvd : q ∣ d := Nat.dvd_of_mem_primeFactors (by rw [heq_pf]; simp)
        have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        have hpq_dvd : p * q ∣ d := ((Nat.coprime_primes hpp hqp).mpr hpq).mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
        have hd_pos : 0 < d := by
          by_contra h0; push Not at h0
          have : d = 0 := by omega
          subst this; simp at hj2
        have := Nat.le_of_dvd hd_pos hpq_dvd
        omega
      have hdJ1 := hd_lt hdlt
      have hj_sq : ((d.primeFactors.card + 1 : ℕ) : ℝ) ^ 2 ≤ 4 := by
        have : d.primeFactors.card + 1 ≤ 2 := by omega
        have hR : ((d.primeFactors.card + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast this
        nlinarith
      nlinarith
  -- 3. At most 2 distinct primes ≥ 5 divide h
  have hcard_le2 : (largePrimes h).card ≤ 2 := by
    by_contra hgt2
    push Not at hgt2
    obtain ⟨P3, hP3_sub, hP3_card⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ (largePrimes h).card)
    obtain ⟨d, t, dJ, hdM, ht_pos, ht3, hstep, hd_eq, hd_lt, hΔ_bd⟩ :=
      hadj P3 hP3_sub (by omega) (by omega)
    set M := ∏ p ∈ P3, p
    -- M ≥ 5 * 7 * 11 = 385
    have hM_ge : 385 ≤ M := by
      -- Pick 3 distinct primes p < q < r in P3 (all ≥ 5)
      obtain ⟨p, q, r, hpq, hpr, hqr, hP3_eq⟩ := Finset.card_eq_three.mp hP3_card
      have hp5 : 5 ≤ p ∧ Nat.Prime p := by
        have hpP3 : p ∈ P3 := by rw [hP3_eq]; simp
        have hm := Finset.mem_filter.mp (hP3_sub hpP3)
        exact ⟨hm.2, Nat.prime_of_mem_primeFactors hm.1⟩
      have hq5 : 5 ≤ q ∧ Nat.Prime q := by
        have hqP3 : q ∈ P3 := by rw [hP3_eq]; simp
        have hm := Finset.mem_filter.mp (hP3_sub hqP3)
        exact ⟨hm.2, Nat.prime_of_mem_primeFactors hm.1⟩
      have hr5 : 5 ≤ r ∧ Nat.Prime r := by
        have hrP3 : r ∈ P3 := by rw [hP3_eq]; simp
        have hm := Finset.mem_filter.mp (hP3_sub hrP3)
        exact ⟨hm.2, Nat.prime_of_mem_primeFactors hm.1⟩
      have hM_eq : M = p * q * r := by
        simp only [M, hP3_eq]
        rw [Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_pair hqr]; ring
      rw [hM_eq]
      -- Three distinct primes ≥ 5 have product ≥ 5 * 7 * 11 = 385
      have hnot6 : ∀ x : ℕ, Nat.Prime x → x ≠ 6 ∧ x ≠ 8 ∧ x ≠ 9 ∧ x ≠ 10 := by
        intro x hx; refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd hx (by decide)
      have h6p := hnot6 p hp5.2; have h6q := hnot6 q hq5.2; have h6r := hnot6 r hr5.2
      -- Sort the three distinct numbers; smallest ≥ 5, middle ≥ 7, largest ≥ 11
      have h385 : ∀ a b c : ℕ, 5 ≤ a → a < b → b < c →
          a ≠ 6 ∧ a ≠ 8 ∧ a ≠ 9 ∧ a ≠ 10 →
          b ≠ 6 ∧ b ≠ 8 ∧ b ≠ 9 ∧ b ≠ 10 →
          c ≠ 6 ∧ c ≠ 8 ∧ c ≠ 9 ∧ c ≠ 10 → 385 ≤ a * b * c := by
        intro a b c ha hab hbc _ hb hc
        have hb7 : 7 ≤ b := by omega
        have hc11 : 11 ≤ c := by omega
        exact Nat.mul_le_mul (Nat.mul_le_mul ha hb7) hc11
      rcases lt_trichotomy p q with hpq' | rfl | hqp'
      · rcases lt_trichotomy q r with hqr' | rfl | hrq'
        · exact h385 p q r hp5.1 hpq' hqr' h6p h6q h6r
        · exact absurd rfl hqr
        · rcases lt_trichotomy p r with hpr' | rfl | hrp'
          · calc 385 ≤ p * r * q := h385 p r q hp5.1 hpr' hrq' h6p h6r h6q
              _ = p * q * r := by ring
          · exact absurd rfl hpr
          · calc 385 ≤ r * p * q := h385 r p q hr5.1 hrp' hpq' h6r h6p h6q
              _ = p * q * r := by ring
      · exact absurd rfl hpq
      · rcases lt_trichotomy p r with hpr' | rfl | hrp'
        · calc 385 ≤ q * p * r := h385 q p r hq5.1 hqp' hpr' h6q h6p h6r
            _ = p * q * r := by ring
        · exact absurd rfl hpr
        · rcases lt_trichotomy q r with hqr' | rfl | hrq'
          · calc 385 ≤ q * r * p := h385 q r p hq5.1 hqr' hrp' h6q h6r h6p
              _ = p * q * r := by ring
          · exact absurd rfl hqr
          · calc 385 ≤ r * q * p := h385 r q p hr5.1 hrq' hqp' h6r h6q h6p
              _ = p * q * r := by ring
    have hQ_ge : (385 : ℝ) ≤ R * (M : ℝ) := by
      have hMR : (385 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
      nlinarith
    have ht_lt : t < 1504 / 100000 := by
      have h1 : t ^ 3 ≤ 1 / (2 * 385 ^ 2) := by
        refine ht3.trans ?_
        apply one_div_le_one_div_of_le (by norm_num)
        nlinarith
      have h2 : (1 / (2 * 385 ^ 2) : ℝ) < (1504 / 100000) ^ 3 := by norm_num
      have hdiff : t ^ 3 < (1504 / 100000 : ℝ) ^ 3 := lt_of_le_of_lt h1 h2
      by_contra hge; push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1504 / 100000) hge 3
      linarith
    have hpf_sub : d.primeFactors ⊆ P3 := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := (Nat.dvd_of_mem_primeFactors hp).trans hdM
      obtain ⟨q, hqP3, hpq⟩ := prime_dvd_finset_prod hpp P3 hpd
      have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hP3_sub hqP3)).1
      rw [(Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq]
      exact hqP3
    have hj_le3 : d.primeFactors.card ≤ 3 := (Finset.card_le_card hpf_sub).trans hP3_card.le
    have hj_cases : d.primeFactors.card ≤ 1 ∨ d.primeFactors.card = 2 ∨ d.primeFactors.card = 3 := by
      omega
    rcases hj_cases with hj1 | hj2 | hj3
    · -- j ≤ 1: d < M, 0.124 ≤ 19/180 + t < 0.1206
      have hdlt : d < M := by
        have hne : d ≠ M := by
          intro heq; subst heq
          have hM_pf : M.primeFactors = P3 := by
            ext p; simp only [Nat.mem_primeFactors, M]
            constructor
            · rintro ⟨hpp, hpd, _⟩
              obtain ⟨q, hqP3, hpq⟩ := prime_dvd_finset_prod hpp P3 hpd
              have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hP3_sub hqP3)).1
              rwa [(Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq]
            · intro hpP3
              have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hP3_sub hpP3)).1
              exact ⟨hpp, Finset.dvd_prod_of_mem _ hpP3, by omega⟩
          rw [hM_pf, hP3_card] at hj1; omega
        exact lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdM) hne
      have hdJ1 := hd_lt hdlt
      have hj_sq : ((d.primeFactors.card + 1 : ℕ) : ℝ) ^ 2 ≤ 4 := by
        have : ((d.primeFactors.card + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : d.primeFactors.card + 1 ≤ 2)
        nlinarith
      nlinarith
    · -- j = 2: d < M, d ≥ 35, Δ > 40
      have hdlt : d < M := by
        have hne : d ≠ M := by
          intro heq; subst heq
          have hM_pf : M.primeFactors = P3 := by
            ext p; simp only [Nat.mem_primeFactors, M]
            constructor
            · rintro ⟨hpp, hpd, _⟩
              obtain ⟨q, hqP3, hpq⟩ := prime_dvd_finset_prod hpp P3 hpd
              have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hP3_sub hqP3)).1
              rwa [(Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq]
            · intro hpP3
              have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hP3_sub hpP3)).1
              exact ⟨hpp, Finset.dvd_prod_of_mem _ hpP3, by omega⟩
          rw [hM_pf, hP3_card] at hj2; omega
        exact lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdM) hne
      have hd_ge35 : 35 ≤ d := by
        obtain ⟨p, q, hpq, hdpf⟩ := Finset.card_eq_two.mp hj2
        have hpp : Nat.Prime p ∧ 5 ≤ p ∧ p ∣ d := by
          have hm : p ∈ d.primeFactors := by rw [hdpf]; simp
          exact ⟨Nat.prime_of_mem_primeFactors hm, (Finset.mem_filter.mp (hP3_sub (hpf_sub hm))).2,
            Nat.dvd_of_mem_primeFactors hm⟩
        have hqp : Nat.Prime q ∧ 5 ≤ q ∧ q ∣ d := by
          have hm : q ∈ d.primeFactors := by rw [hdpf]; simp
          exact ⟨Nat.prime_of_mem_primeFactors hm, (Finset.mem_filter.mp (hP3_sub (hpf_sub hm))).2,
            Nat.dvd_of_mem_primeFactors hm⟩
        have hnot6 : p ≠ 6 ∧ q ≠ 6 := ⟨fun h => by subst h; exact absurd hpp.1 (by decide),
          fun h => by subst h; exact absurd hqp.1 (by decide)⟩
        have hpq35 : 35 ≤ p * q := by
          have hp5 := hpp.2.1; have hq5 := hqp.2.1
          rcases lt_or_gt_of_ne hpq with hlt | hgt
          · have : 7 ≤ q := by omega
            nlinarith
          · have : 7 ≤ p := by omega
            nlinarith
        have hd_pos : 0 < d := by
          by_contra h0; have : d = 0 := by omega
          subst this; simp at hj2
        have hdvd : p * q ∣ d :=
          ((Nat.coprime_primes hpp.1 hqp.1).mpr hpq).mul_dvd_of_dvd_of_dvd hpp.2.2 hqp.2.2
        exact le_trans hpq35 (Nat.le_of_dvd hd_pos hdvd)
      rw [hj2] at hstep
      have hdJ1 := hd_lt hdlt
      have ht_lo : 819 / 100000 < t := by norm_num at hstep; linarith
      have hdR : (35 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge35
      have hΔ_ge : 40 < 4 * R ^ 2 * (d : ℝ) ^ 2 * t := by
        have hR2_1 : 1 ≤ R ^ 2 := by nlinarith
        have hd2 : (35 : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith
        have hRd2 : (35 : ℝ) ^ 2 ≤ R ^ 2 * (d : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hdJ2 := hΔ_bd (by linarith)
      have hinv : 1 / (4 * R ^ 2 * (d : ℝ) ^ 2 * t) < 1 / 40 :=
        one_div_lt_one_div_of_lt (by norm_num) hΔ_ge
      norm_num at hstep; linarith
    · -- j = 3: d = M ≥ 385, Δ > 800
      have hdeq : d = M := by
        have hpf_eq : d.primeFactors = P3 := Finset.eq_of_subset_of_card_le hpf_sub (by omega)
        have hMdvd : M ∣ d := by
          unfold M
          refine Finset.prod_primes_dvd d (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hP3_sub hp)).1).prime) ?_
          intro p hp
          exact Nat.dvd_of_mem_primeFactors (by rw [hpf_eq]; exact hp)
        have hd_pos : 0 < d := by
          by_contra h0; have : d = 0 := by omega
          subst this; simp at hj3
        exact le_antisymm (Nat.le_of_dvd (by omega) hdM) (Nat.le_of_dvd hd_pos hMdvd)
      subst hdeq
      rw [hj3] at hstep
      have hdJ1 := hd_eq rfl
      have ht_lo : 148 / 100000 < t := by norm_num at hstep; linarith
      have hΔ_ge : 800 < 4 * R ^ 2 * (M : ℝ) ^ 2 * t := by
        have hQ2 : (385 : ℝ) ^ 2 ≤ R ^ 2 * (M : ℝ) ^ 2 := by
          have : (385 : ℝ) ^ 2 ≤ (R * (M : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hQ_ge 2
          linarith
        nlinarith
      have hdJ2 := hΔ_bd (by linarith)
      have hinv : 1 / (4 * R ^ 2 * (M : ℝ) ^ 2 * t) < 1 / 800 :=
        one_div_lt_one_div_of_lt (by norm_num) hΔ_ge
      norm_num at hstep; linarith
  -- 4. h * ‖w‖ < 1800
  have hhw : (h : ℝ) * ‖w‖ < 1800 := by
    have h_eq : h = (h / rad h) * rad h := (Nat.div_mul_cancel hrad_dvd).symm
    -- Split rad h = (∏ small primes) * (∏ large primes)
    have hsplit : rad h = (∏ p ∈ h.primeFactors.filter (fun p => ¬ (5 ≤ p)), p) *
        (∏ p ∈ largePrimes h, p) := by
      unfold rad largePrimes
      rw [mul_comm]
      exact (Finset.prod_filter_mul_prod_filter_not h.primeFactors (fun p => 5 ≤ p) id).symm
    have hsmall_le6 : (∏ p ∈ h.primeFactors.filter (fun p => ¬ (5 ≤ p)), p) ≤ 6 := by
      have hsub : h.primeFactors.filter (fun p => ¬ (5 ≤ p)) ⊆ {2, 3} := by
        intro p hp
        have hm := Finset.mem_filter.mp hp
        have hpp := Nat.prime_of_mem_primeFactors hm.1
        have h2 := hpp.two_le
        have hlt5 : p < 5 := by omega
        interval_cases p
        · simp
        · simp
        · norm_num at hpp
      calc ∏ p ∈ h.primeFactors.filter (fun p => ¬ (5 ≤ p)), p
          ≤ ∏ p ∈ ({2, 3} : Finset ℕ), p :=
            Finset.prod_le_prod_of_subset_of_one_le hsub (fun p _ _ => by
              rcases Finset.mem_insert.mp ‹_› with rfl | h3
              · norm_num
              · rw [Finset.mem_singleton.mp h3]; norm_num)
        _ = 6 := by decide
    have hRlarge : R * ((∏ p ∈ largePrimes h, p : ℕ) : ℝ) < 300 := by
      have hcard_cases : (largePrimes h).card = 0 ∨ (largePrimes h).card = 1 ∨ (largePrimes h).card = 2 := by
        omega
      rcases hcard_cases with hc0 | hc1 | hc2
      · rw [Finset.card_eq_zero.mp hc0]; simp; linarith
      · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
        have hp_mem : p ∈ largePrimes h := by rw [hp]; simp
        rw [hp, Finset.prod_singleton]
        have hp_pf : p ∈ h.primeFactors := (Finset.mem_filter.mp hp_mem).1
        linarith [h1p p hp_pf]
      · obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hc2
        have hprod2 : (∏ r ∈ largePrimes h, r) = p * q := by rw [hpq_eq, Finset.prod_pair hpq]
        rw [hprod2]
        have hp_mem : p ∈ largePrimes h := by rw [hpq_eq]; simp
        have hq_mem : q ∈ largePrimes h := by rw [hpq_eq]; simp
        push_cast; rw [← mul_assoc]
        exact h2p p hp_mem q hq_mem hpq
    have hhw_eq : (h : ℝ) * ‖w‖ =
        ((∏ p ∈ h.primeFactors.filter (fun p => ¬ (5 ≤ p)), p : ℕ) : ℝ) *
        (R * ((∏ p ∈ largePrimes h, p : ℕ) : ℝ)) := by
      have h_eqR : (h : ℝ) = ((h / rad h : ℕ) : ℝ) * ((rad h : ℕ) : ℝ) := by exact_mod_cast h_eq
      have hsplitR : ((rad h : ℕ) : ℝ) =
          ((∏ p ∈ h.primeFactors.filter (fun p => ¬ (5 ≤ p)), p : ℕ) : ℝ) *
          ((∏ p ∈ largePrimes h, p : ℕ) : ℝ) := by exact_mod_cast hsplit
      rw [h_eqR, hsplitR]; dsimp only [R]; ring
    rw [hhw_eq]
    have hsR : ((∏ p ∈ h.primeFactors.filter (fun p => ¬ (5 ≤ p)), p : ℕ) : ℝ) ≤ 6 := by
      exact_mod_cast hsmall_le6
    have hprod_pos : 0 < R * ((∏ p ∈ largePrimes h, p : ℕ) : ℝ) := by
      have h1 : 0 < ∏ p ∈ largePrimes h, p :=
        Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
      positivity
    nlinarith
  exact ⟨hR2, hcard_le2, h1p, h2p, hhw⟩

end AllOrdersGap.Sec2Transverse
