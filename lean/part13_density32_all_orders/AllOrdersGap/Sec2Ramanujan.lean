-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Statements
public import Mathlib.NumberTheory.ArithmeticFunction.Totient

/-! Integer Ramanujan sums for the line test. The same splitting of prime
factors gives Hölder's formula and the factorization of the order in §2. -/

@[expose] public section
noncomputable section

namespace AllOrdersGap.Sec2LineSoundness

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Split off the part of g supported on primes of h. Each such prime
increases the totient by exactly its own factor when appended to h. -/
lemma split_support {h g : ℕ} (hh : 0 < h) (hg : 0 < g) :
    ∃ c e : ℕ, g = c * e ∧ 0 < c ∧ 0 < e ∧ c.primeFactors ⊆ h.primeFactors ∧
      Nat.Coprime e (h * c) ∧ (h * c).totient = c * h.totient := by
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    by_cases co : Nat.Coprime g h
    · exact ⟨1, g, by simp, by decide, hg, by simp, by simpa, by simp⟩
    obtain ⟨p, hp, hpg, hph⟩ := Nat.Prime.not_coprime_iff_dvd.mp co
    obtain ⟨c, e, heq, hc, he, hs, hco, ht⟩ :=
      ih (g / p) (Nat.div_lt_self hg hp.one_lt)
        (Nat.div_pos (Nat.le_of_dvd hg hpg) hp.pos)
    have hpc : Nat.Coprime e p :=
      (hco.of_dvd_right (dvd_mul_of_dvd_left hph c))
    refine ⟨p * c, e, ?_, mul_pos hp.pos hc, he, ?_, ?_, ?_⟩
    · rw [mul_assoc, ← heq, Nat.mul_div_cancel' hpg]
    · rw [Nat.primeFactors_mul hp.ne_zero hc.ne', hp.primeFactors]
      exact Finset.union_subset (Finset.singleton_subset_iff.mpr
        (Nat.mem_primeFactors.mpr ⟨hp, hph, hh.ne'⟩)) hs
    · rw [mul_left_comm]
      exact hpc.mul_right hco
    · rw [mul_left_comm h, Nat.totient_mul_of_dvd (dvd_mul_of_dvd_left hph c), ht, mul_assoc]

private lemma sum_mu_div (e : ℕ) :
    ∑ a ∈ e.divisors, μ a * ((e / a : ℕ) : ℤ) = (e.totient : ℤ) := by
  have h := DFunLike.congr_fun moebius_mul_coe_id e
  rw [ArithmeticFunction.mul_apply] at h
  change (∑ x ∈ e.divisorsAntidiagonal, μ x.1 * (x.2 : ℤ)) = (e.totient : ℤ) at h
  rw [Nat.sum_divisorsAntidiagonal (fun a b => μ a * (b : ℤ))] at h
  exact h

/-- Hölder's formula, in a form that keeps the totient quotient integral.
After reversing divisors of g, a term with nonzero μ(q*a) requires a
coprime to q, hence a divisor of the part of g coprime to q. -/
private lemma ram_divisors {q g : ℕ} (hq : 0 < q) (hg : 0 < g) :
    (∑ b ∈ g.divisors, (b : ℤ) * μ (q * g / b)) =
      (((q * g).totient / q.totient : ℕ) : ℤ) * μ q ∧
    (q * g).totient / q.totient ≤ g := by
  obtain ⟨c, e, rfl, hc, he, hs, co, ht⟩ := split_support hq hg
  have hg' := mul_pos hc he
  have hquot : (q * (c * e)).totient / q.totient = c * e.totient := by
    rw [← mul_assoc, Nat.totient_mul co.symm, ht, mul_right_comm,
      Nat.mul_div_cancel _ (Nat.totient_pos.mpr hq)]
  rw [hquot]
  refine ⟨?_, Nat.mul_le_mul_left _ e.totient_le⟩
  rw [← Nat.sum_div_divisors (c * e) (fun b => (b : ℤ) * μ (q * (c * e) / b))]
  have hsub := Nat.divisors_subset_of_dvd hg'.ne' (dvd_mul_left e c)
  rw [← Finset.sum_subset hsub (f := fun a => ((c * e / a : ℕ) : ℤ) *
      μ (q * (c * e) / (c * e / a))) (by
    intro a ha hna
    have hd := Nat.dvd_of_mem_divisors ha
    rw [Nat.mul_div_assoc _ (Nat.div_dvd_of_dvd hd), Nat.div_div_self hd hg'.ne']
    apply mul_eq_zero_of_right
    apply moebius_eq_zero_of_not_squarefree
    intro sq
    have haq := (Nat.coprime_of_squarefree_mul sq).symm
    have hac : Nat.Coprime a c := Nat.coprime_of_dvd fun p hp hpa hpc =>
      (hp.coprime_iff_not_dvd.mp (haq.of_dvd_left hpa))
        (Nat.dvd_of_mem_primeFactors (hs (Nat.mem_primeFactors.mpr ⟨hp, hpc, hc.ne'⟩)))
    exact hna (Nat.mem_divisors.mpr ⟨hac.dvd_of_dvd_mul_left hd, he.ne'⟩))]
  rw [Nat.cast_mul, ← sum_mu_div, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := Nat.dvd_of_mem_divisors ha
  have hd' := Nat.dvd_of_mem_divisors (hsub ha)
  rw [Nat.mul_div_assoc q (Nat.div_dvd_of_dvd hd'), Nat.div_div_self hd' hg'.ne',
    Nat.mul_div_assoc c hd, Nat.cast_mul,
    isMultiplicative_moebius.map_mul_of_coprime
      ((co.symm.of_dvd_left (dvd_mul_right q c)).of_dvd_right hd)]
  ring

lemma ram_formula {n : ℕ} (hn : 0 < n) (t : ℤ) :
    let g := n.gcd t.natAbs
    let q := n / g
    ramanujanSum n t = ((n.totient / q.totient : ℕ) : ℤ) * μ q ∧
      n.totient / q.totient ≤ g := by
  have hg := Nat.gcd_pos_of_pos_left t.natAbs hn
  have hd := Nat.gcd_dvd_left n t.natAbs
  have aux := ram_divisors (Nat.div_pos (Nat.le_of_dvd hn hd) hg) hg
  rw [Nat.div_mul_cancel hd] at aux
  exact aux

private lemma gcd_coprime_mul {d e : ℕ} (co : d.Coprime e) (t : ℕ) :
    (d * e).gcd t = d.gcd t * e.gcd t := by
  apply Nat.dvd_antisymm
  · refine dvd_trans (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_left (d * e) t))
      (Nat.mul_dvd_mul ?_ ?_)
    · exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
        ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
        ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
      (((co.of_dvd_left (Nat.gcd_dvd_left d t)).of_dvd_right (Nat.gcd_dvd_left e t)).mul_dvd_of_dvd_of_dvd
        (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))

private lemma ram_mul {d e : ℕ} (hd : 0 < d) (he : 0 < e) (co : d.Coprime e) (t : ℤ) :
    ramanujanSum (d * e) t = ramanujanSum d t * ramanujanSum e t := by
  have hd' := Nat.gcd_dvd_left d t.natAbs
  have he' := Nat.gcd_dvd_left e t.natAbs
  have dd := Nat.div_dvd_of_dvd hd'
  have de := Nat.div_dvd_of_dvd he'
  have co' := (co.of_dvd_left dd).of_dvd_right de
  rw [(ram_formula (mul_pos hd he) t).1, (ram_formula hd t).1, (ram_formula he t).1,
    gcd_coprime_mul co, Nat.mul_div_mul_comm hd' he', Nat.totient_mul co, Nat.totient_mul co',
    Nat.mul_div_mul_comm (Nat.totient_dvd_of_dvd dd) (Nat.totient_dvd_of_dvd de),
    isMultiplicative_moebius.map_mul_of_coprime co', Nat.cast_mul]
  ring

private lemma ram_shift (d : ℕ) (t z : ℤ) :
    ramanujanSum d (t + d * z) = ramanujanSum d t := by
  have h := Int.gcd_add_mul_left_right (d : ℤ) t z
  simp only [Int.gcd_eq_natAbs, Int.natAbs_natCast] at h
  unfold ramanujanSum
  rw [h]

private lemma ram_unit {d : ℕ} {z : ℤ} (co : z.natAbs.Coprime d) (t : ℤ) :
    ramanujanSum d (t * z) = ramanujanSum d t := by
  unfold ramanujanSum
  rw [Int.natAbs_mul, co.gcd_mul_right_cancel_right]

private lemma ram_scale {h c : ℕ} (hh : 0 < h) (hc : 0 < c)
    (ht : (h * c).totient = c * h.totient) (t : ℤ) :
    ramanujanSum (h * c) (c * t) = c * ramanujanSum h t := by
  rw [(ram_formula (mul_pos hh hc) _).1, (ram_formula hh t).1, ht, Int.natAbs_mul,
    Int.natAbs_natCast, mul_comm h c, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hc,
    Nat.mul_div_assoc _ (Nat.totient_dvd_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))),
    Nat.cast_mul, mul_assoc]

private lemma ram_vanish {h c : ℕ} (hh : 0 < h) (hc : 0 < c)
    (hs : c.primeFactors ⊆ h.primeFactors) {t : ℤ} (hn : ¬(c : ℤ) ∣ t) :
    ramanujanSum (h * c) t = 0 := by
  rw [(ram_formula (mul_pos hh hc) t).1]
  apply mul_eq_zero_of_right
  apply moebius_eq_zero_of_not_squarefree
  intro sq
  let g := (h * c).gcd t.natAbs
  let q := h * c / g
  have hd : g ∣ h * c := Nat.gcd_dvd_left _ _
  have hs' : q.primeFactors ⊆ h.primeFactors := by
    apply Finset.Subset.trans (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) (mul_pos hh hc).ne')
    rw [Nat.primeFactors_mul hh.ne' hc.ne']
    exact Finset.union_subset (Finset.Subset.refl _) hs
  have hq : q ∣ h := by
    have hq' := (Nat.prod_primeFactors_dvd_iff hh.ne').mpr hs'
    rwa [Nat.prod_primeFactors_of_squarefree sq] at hq'
  have hgc : c ∣ g := by
    apply Nat.dvd_of_mul_dvd_mul_left hh
    have hmul : h * c = q * g := (Nat.div_mul_cancel hd).symm
    exact hmul.symm ▸ (show q * g ∣ h * g from Nat.mul_dvd_mul hq dvd_rfl)
  exact hn (Int.natCast_dvd.mpr (hgc.trans (Nat.gcd_dvd_right _ _)))

/-- The residue of A/e modulo h*c. -/
lemma choose_residue {h c e : ℕ} {A : ℤ} (hh : 0 < h) (hc : 0 < c)
    (co : Nat.Coprime e (h * c)) (ha : Nat.Coprime A.natAbs (c * e)) :
    ∃ l : ℕ, l < h * c ∧ l.Coprime c ∧ ∃ r : ℤ, A = (e : ℤ) * l + (h * c : ℕ) * r := by
  let d := h * c
  have hd : 0 < (d : ℤ) := Int.natCast_pos.mpr (mul_pos hh hc)
  obtain ⟨s, t, hst⟩ := co.isCoprime
  let z := A * s
  let l := (z % (d : ℤ)).toNat
  have hl : (l : ℤ) = z % d := Int.toNat_of_nonneg (Int.emod_nonneg _ hd.ne')
  let r := A * t + e * (z / d)
  have hr : A = (e : ℤ) * l + d * r := by
    rw [hl]
    change s * e + t * d = (1 : ℤ) at hst
    dsimp [r, z]
    linear_combination -A * hst - (e : ℤ) * Int.emod_add_mul_ediv (A * s) d
  refine ⟨l, ?_, ?_, r, hr⟩
  · change l < d
    exact_mod_cast (show (l : ℤ) < d by rw [hl]; exact Int.emod_lt_of_pos _ hd)
  · apply Nat.coprime_of_dvd
    intro p hp hpl hpc
    have hpa : (p : ℤ) ∣ A := by
      rw [hr]
      exact dvd_add (dvd_mul_of_dvd_right (by exact_mod_cast hpl) _)
        (dvd_mul_of_dvd_left (by exact_mod_cast (show p ∣ d from dvd_mul_of_dvd_right hpc h)) _)
    exact hp.coprime_iff_not_dvd.mp (ha.of_dvd_left (Int.natCast_dvd.mp hpa))
      (dvd_mul_of_dvd_left hpc e)

/-- The two coprime parts of the primitive character sum. The factor c
annihilates all frequencies except multiples of c. -/
lemma ram_line {h c e l : ℕ} {A r : ℤ} (hh : 0 < h) (hc : 0 < c) (he : 0 < e)
    (hs : c.primeFactors ⊆ h.primeFactors) (co : Nat.Coprime e (h * c))
    (ht : (h * c).totient = c * h.totient) (ha : Nat.Coprime A.natAbs (c * e))
    (hr : A = (e : ℤ) * l + (h * c : ℕ) * r) (j z k : ℤ) :
    ramanujanSum (h * c * e) ((c * e : ℕ) * (j + h * z) + k * A) =
      if c ∣ k.natAbs then
        (c : ℤ) * ramanujanSum h (j + k / c * l) * ramanujanSum e (k.natAbs / c : ℕ)
      else 0 := by
  rw [ram_mul (mul_pos hh hc) he co.symm]
  have hr_e : ramanujanSum e ((c * e : ℕ) * (j + h * z) + k * A) = ramanujanSum e k := by
    rw [show ((c * e : ℕ) : ℤ) * (j + h * z) + k * A =
      k * A + e * (c * (j + h * z)) by push_cast; ring, ram_shift,
      ram_unit (ha.of_dvd_right (dvd_mul_left e c))]
  rw [hr_e]
  split
  next hd =>
    have hk : (c : ℤ) * (k / c) = k := Int.mul_ediv_cancel' (Int.natCast_dvd.mpr hd)
    have heq : ((c * e : ℕ) : ℤ) * (j + h * z) + k * A =
        (c * (j + k / c * l)) * (e : ℤ) + (h * c : ℕ) * (e * z + k * r) := by
      rw [hr]
      push_cast
      linear_combination -(e : ℤ) * l * hk
    have heq' : ramanujanSum e k = ramanujanSum e (k.natAbs / c : ℕ) := by
      have hce : Nat.Coprime c e := co.symm.of_dvd_left (dvd_mul_left c h)
      unfold ramanujanSum
      rw [Int.natAbs_natCast, ← hce.gcd_mul_right_cancel_right (k.natAbs / c),
        Nat.div_mul_cancel hd]
    rw [heq, ram_shift, ram_unit (by simpa using co : (e : ℤ).natAbs.Coprime (h * c)),
      ram_scale hh hc ht, heq']
  next hd =>
    have hn : ¬(c : ℤ) ∣ ((c * e : ℕ) : ℤ) * (j + h * z) + k * A := by
      intro hdiv
      have hk : (c : ℤ) ∣ k * A := (dvd_add_right
        (dvd_mul_of_dvd_left (show (c : ℤ) ∣ (↑(c * e : ℕ) : ℤ) by simp) _)).mp hdiv
      have hka := Int.natCast_dvd.mp hk
      rw [Int.natAbs_mul] at hka
      exact hd ((ha.symm.of_dvd_left (dvd_mul_right c e)).dvd_of_dvd_mul_right hka)
    rw [ram_vanish hh hc hs hn, zero_mul]

end AllOrdersGap.Sec2LineSoundness
