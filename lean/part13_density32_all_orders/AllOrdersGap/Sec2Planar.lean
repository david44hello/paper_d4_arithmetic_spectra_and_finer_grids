-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Statements

/-!
# Section 2a: General-Order Planar Bound `d_S^2(x) ≤ 19/180`

Extends the rank-2 bound `d_S^2(x) ≤ 19/180` of `AV` §8 from squarefree orders to
general orders divisible by a prime `p ≥ 5` (§2).

Specifically, from `AV_Rank12AndScalarMean`, we prove that for every positive integer `l`
divisible by a prime `p ≥ 5`, the centered phase mean square satisfies `scalarMeanSq l ≤ 1/10`:
- For odd `l`: positive correction to `1/12` is at most `1/(12p) ≤ 1/60`, giving `≤ 1/10`.
- For `4 ∣ l`: `rad(l) / l² ≤ 1/(8p)`, so positive correction is at most `1/(48p) ≤ 1/240`.
- For `l ≡ 2 (mod 4)`: a positive correction requires at least two odd prime factors of `l/2`,
  giving `l/2 ≥ 15` and positive correction at most `1/90`.
-/

@[expose] public section
noncomputable section

namespace AllOrdersGap.Sec2Planar

open Real
open scoped BigOperators

/-- For any positive integer `n`, `∏ p ∈ n.primeFactors, (p - 1)` times `n` equals
`rad(n) * φ(n)`. -/
lemma prod_prime_sub_one_mul_eq (n : ℕ) (_hn : 0 < n) :
    (∏ p ∈ n.primeFactors, (p - 1 : ℝ)) * (n : ℝ) = (rad n : ℝ) * (Nat.totient n : ℝ) := by
  have hphi : (Nat.totient n : ℝ) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq := Nat.totient_eq_mul_prod_factors n
    have hqR := congr_arg ((↑) : ℚ → ℝ) hq
    push_cast at hqR
    exact hqR
  have hrad : (rad n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
    unfold rad
    push_cast
    rfl
  rw [hphi, hrad]
  have hmul : (∏ p ∈ n.primeFactors, (p : ℝ)) * (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) =
      ∏ p ∈ n.primeFactors, (p - 1 : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors hp).ne'
    field_simp
  calc (∏ p ∈ n.primeFactors, (p - 1 : ℝ)) * (n : ℝ)
      = (∏ p ∈ n.primeFactors, (p : ℝ)) * (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) * (n : ℝ) := by
          rw [hmul]
    _ = (∏ p ∈ n.primeFactors, (p : ℝ)) * ((n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) := by
          ring

/-- Absolute value of `J(l) = (∏_{p|l} (1 - p)) / (l · φ(l))` equals `rad(l) / l²`. -/
lemma abs_J_eq_rad_div_sq (l : ℕ) (hl : 0 < l) :
    |(∏ p ∈ l.primeFactors, (1 - (p : ℝ))) / ((l : ℝ) * (Nat.totient l : ℝ))| =
    (rad l : ℝ) / ((l : ℝ) ^ 2) := by
  have hlR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hphiR : (0 : ℝ) < (Nat.totient l : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hl)
  rw [abs_div, abs_of_pos (mul_pos hlR hphiR), Finset.abs_prod]
  have habs_fac : (∏ p ∈ l.primeFactors, |1 - (p : ℝ)|) =
      ∏ p ∈ l.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [habs_fac]
  have hid := prod_prime_sub_one_mul_eq l hl
  rw [div_eq_div_iff (mul_pos hlR hphiR).ne' (sq_pos_of_pos hlR).ne']
  have h1 : (∏ p ∈ l.primeFactors, ((p : ℝ) - 1)) * (l : ℝ) ^ 2 =
      ((∏ p ∈ l.primeFactors, ((p : ℝ) - 1)) * (l : ℝ)) * (l : ℝ) := by ring
  rw [h1, hid]
  ring

/-- `rad(n) ∣ n` for every `n > 0`. -/
lemma rad_dvd (n : ℕ) (_hn : 0 < n) : rad n ∣ n := by
  unfold rad
  refine Finset.prod_primes_dvd n (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) ?_
  intro p hp
  exact Nat.dvd_of_mem_primeFactors hp

lemma rad_le (n : ℕ) (hn : 0 < n) : rad n ≤ n :=
  Nat.le_of_dvd hn (rad_dvd n hn)

/-- If `4 ∣ l` and `0 < l`, then `2 * rad l ≤ l`. -/
lemma two_mul_rad_le_of_four_dvd {l : ℕ} (hl : 0 < l) (h4 : 4 ∣ l) : 2 * rad l ≤ l := by
  obtain ⟨k, rfl⟩ := h4
  have hk : 0 < k := Nat.pos_of_mul_pos_left hl
  have h2mem : 2 ∈ (4 * k).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left (by decide : 2 ∣ 4) k, hl.ne'⟩
  have hrad_dvd : rad (4 * k) ∣ 2 * k := by
    unfold rad
    refine Finset.prod_primes_dvd (2 * k) (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) ?_
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    rcases hp_prime.dvd_mul.mp hp_dvd with hp4 | hpk
    · have hp2 : p = 2 := by
        have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hp4
        have hge : 2 ≤ p := hp_prime.two_le
        interval_cases p
        · rfl
        · norm_num at hp4
        · exfalso; exact absurd hp_prime (by decide)
      subst hp2
      exact dvd_mul_right 2 k
    · exact dvd_mul_of_dvd_right hpk 2
  have hle : rad (4 * k) ≤ 2 * k := Nat.le_of_dvd (by positivity) hrad_dvd
  omega

/-- Main §2a lemma: for any `l` divisible by a prime `p ≥ 5`, `scalarMeanSq l ≤ 1/10`. -/
theorem scalarMeanSq_le_one_tenth (hAV : AV_Rank12AndScalarMean)
    {l p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hpl : p ∣ l) (hl0 : 0 < l) :
    scalarMeanSq l ≤ 1 / 10 := by
  have hl1 : 1 < l := lt_of_lt_of_le (by omega : 1 < 5) (le_trans hp5 (Nat.le_of_dvd hl0 hpl))
  have hform := hAV.2.2.1 l hl1
  rw [hform]
  by_cases hodd : l % 2 = 1
  · -- Odd l: positive correction ≤ |J(l)|/12 = rad(l)/(12 l²) ≤ 1/(12 p) ≤ 1/60
    simp only [hodd, ↓reduceIte]
    set Jl := (∏ q ∈ l.primeFactors, (1 - (q : ℝ))) / ((l : ℝ) * (Nat.totient l : ℝ))
    have habs : |Jl| = (rad l : ℝ) / ((l : ℝ) ^ 2) := abs_J_eq_rad_div_sq l hl0
    have hrad : (rad l : ℝ) ≤ (l : ℝ) := by exact_mod_cast rad_le l hl0
    have hl5 : (5 : ℝ) ≤ (l : ℝ) := by
      exact_mod_cast le_trans hp5 (Nat.le_of_dvd hl0 hpl)
    have hJl_le : |Jl| ≤ 1 / 5 := by
      rw [habs, div_le_iff₀ (by positivity)]
      nlinarith
    have hneg : -Jl ≤ |Jl| := neg_le_abs Jl
    linarith
  · simp only [hodd, ↓reduceIte]
    by_cases h4 : 4 ∣ l
    · -- 4 ∣ l: rad(l)/l² ≤ 1/(8p) ≤ 1/40, so J(l)/6 ≤ 1/240
      simp only [h4, ↓reduceIte]
      set Jl := (∏ q ∈ l.primeFactors, (1 - (q : ℝ))) / ((l : ℝ) * (Nat.totient l : ℝ))
      have habs : |Jl| = (rad l : ℝ) / ((l : ℝ) ^ 2) := abs_J_eq_rad_div_sq l hl0
      have hrad2 : (2 * rad l : ℝ) ≤ (l : ℝ) := by
        exact_mod_cast two_mul_rad_le_of_four_dvd hl0 h4
      have hcop : Nat.Coprime 4 p := by
        have h2 : ¬ (2 ∣ p) := by
          intro h2p
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
          omega
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2 |>.pow_left 2
      have h4p_dvd : 4 * p ∣ l := hcop.mul_dvd_of_dvd_of_dvd h4 hpl
      have hl20 : (20 : ℝ) ≤ (l : ℝ) := by
        have : 20 ≤ 4 * p := by omega
        exact_mod_cast le_trans this (Nat.le_of_dvd hl0 h4p_dvd)
      have hJl_le : |Jl| ≤ 1 / 40 := by
        rw [habs, div_le_iff₀ (by positivity)]
        nlinarith
      have hle : Jl ≤ |Jl| := le_abs_self Jl
      linarith
    · -- l = 2 * l' with l' odd and p ∣ l'
      simp only [h4, ↓reduceIte]
      have h2l : 2 ∣ l := by omega
      set l' := l / 2
      have hl_eq : l = 2 * l' := by omega
      have hl'_pos : 0 < l' := by omega
      have hp_dvd' : p ∣ l' := by
        have hcop : Nat.Coprime p 2 :=
          (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h => by
            have := Nat.le_of_dvd (by decide) h; omega)
        exact hcop.dvd_of_dvd_mul_left (hl_eq ▸ hpl)
      have hl'_odd : l' % 2 = 1 := by omega
      have hp_mem : p ∈ l'.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hp_dvd', hl'_pos.ne'⟩
      by_cases hcard : l'.primeFactors.card = 1
      · -- Only one prime factor p: R(l') = 1 - p < 0, so correction < 0
        have heq_pf : l'.primeFactors = {p} :=
          (Finset.card_eq_one.mp hcard).elim fun q hq => by
            rw [hq] at hp_mem ⊢
            rw [Finset.mem_singleton.mp hp_mem]
        rw [heq_pf, Finset.prod_singleton]
        have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
        have hden : (0 : ℝ) < 6 * (l' : ℝ) * (Nat.totient l' : ℝ) := by
          have : 0 < Nat.totient l' := Nat.totient_pos.mpr hl'_pos
          positivity
        have hneg : (1 - (p : ℝ)) / (6 * (l' : ℝ) * (Nat.totient l' : ℝ)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
        linarith
      · -- At least two distinct odd prime factors: l' ≥ 3 * 5 = 15, so |J(l')|/6 ≤ 1/90
        have hcard_ge2 : 2 ≤ l'.primeFactors.card := by
          have hge1 : 1 ≤ l'.primeFactors.card := Finset.one_le_card.mpr ⟨p, hp_mem⟩
          omega
        obtain ⟨q, hq_mem, hq_ne⟩ : ∃ q ∈ l'.primeFactors, q ≠ p := by
          have hne : (l'.primeFactors.erase p).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hp_mem]
            omega
          obtain ⟨q, hq⟩ := hne
          exact ⟨q, Finset.mem_of_mem_erase hq, Finset.ne_of_mem_erase hq⟩
        have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
        have hq_dvd := Nat.dvd_of_mem_primeFactors hq_mem
        have hq3 : 3 ≤ q := by
          have hq2 : q ≠ 2 := by
            intro h2; subst h2
            have : 2 ∣ l' := hq_dvd
            omega
          have := hq_prime.two_le
          omega
        have hcop_qp : Nat.Coprime q p :=
          (Nat.coprime_primes hq_prime hp).mpr hq_ne
        have hqp_dvd : q * p ∣ l' := hcop_qp.mul_dvd_of_dvd_of_dvd hq_dvd hp_dvd'
        have hl'15 : (15 : ℝ) ≤ (l' : ℝ) := by
          have : 15 ≤ q * p := by nlinarith
          exact_mod_cast le_trans this (Nat.le_of_dvd hl'_pos hqp_dvd)
        have hJ' : |(∏ r ∈ l'.primeFactors, (1 - (r : ℝ))) /
            ((l' : ℝ) * (Nat.totient l' : ℝ))| = (rad l' : ℝ) / ((l' : ℝ) ^ 2) :=
          abs_J_eq_rad_div_sq l' hl'_pos
        have hrad' : (rad l' : ℝ) ≤ (l' : ℝ) := by exact_mod_cast rad_le l' hl'_pos
        have hJ'_le : |(∏ r ∈ l'.primeFactors, (1 - (r : ℝ))) /
            ((l' : ℝ) * (Nat.totient l' : ℝ))| ≤ 1 / 15 := by
          rw [hJ', div_le_iff₀ (by positivity)]
          nlinarith
        have hrewrite : (∏ r ∈ l'.primeFactors, (1 - (r : ℝ))) /
            (6 * (l' : ℝ) * (Nat.totient l' : ℝ)) =
            ((∏ r ∈ l'.primeFactors, (1 - (r : ℝ))) /
              ((l' : ℝ) * (Nat.totient l' : ℝ))) / 6 := by ring
        rw [hrewrite]
        have hle := le_abs_self ((∏ r ∈ l'.primeFactors, (1 - (r : ℝ))) /
            ((l' : ℝ) * (Nat.totient l' : ℝ)))
        linarith

/-- General-order rank-2 bound (§2): for any torsion point `(x, n)` without the
excluded root phase patterns and any rank-2 subgroup `S ⊂ D₄` on which `x` has order
divisible by a prime `p ≥ 5`, `d_S^2(x) ≤ 19/180`. -/
theorem general_order_rank2_19_180 (hAV : AV_Rank12AndScalarMean)
    {x : E4} {n hS : ℕ} {S : Set E4}
    (hn : 1 < n) (hord : TorusOrder x n) (hroot : NoExcludedRootPatterns x)
    (hrank2 : ∃ u₁ u₂ : E4, u₁ ∈ D4 ∧ u₂ ∈ D4 ∧ LinearIndependent ℝ ![u₁, u₂] ∧
      S = {v | ∃ c₁ c₂ : ℤ, v = (c₁ : ℝ) • u₁ + (c₂ : ℝ) • u₂})
    (hres : RestrictedOrder S x hS)
    (hp : ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ p ∣ hS) :
    ProjDistSqLe S x n (19 / 180) := by
  apply hAV.2.2.2 x n S hS hn hord hroot hrank2 hres hp
  rintro l _ ⟨p, hp_prime, hp5, hpl⟩
  by_cases hl0 : l = 0
  · subst hl0
    simp [scalarMeanSq]
  · exact scalarMeanSq_le_one_tenth hAV hp_prime hp5 hpl (Nat.pos_of_ne_zero hl0)

end AllOrdersGap.Sec2Planar
