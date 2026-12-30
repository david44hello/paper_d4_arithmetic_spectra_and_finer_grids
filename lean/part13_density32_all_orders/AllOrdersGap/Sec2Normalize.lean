-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Symmetry
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Int.Basic

/-!
# Normalization of transverse characters (AV §8)

For each prime dividing the order, invert the first coordinate nonzero modulo
that prime, using the full prime power as modulus. The Chinese remainder theorem
combines the inverses into one multiplier, which lifts to a unit modulo `n`.
-/

public section

namespace AllOrdersGap

private theorem exists_triple_inverse {h p : ℕ} {u : Fin 3 → ℤ}
    (hu : TripleHasOrder h u) (hp : p ∈ h.primeFactors) :
    ∃ b : ℕ, ∃ r : Fin 3, (∀ s : Fin 3, s < r → (p : ℤ) ∣ u s) ∧
      (b : ℤ) * u r ≡ 1 [ZMOD ((p ^ h.factorization p : ℕ) : ℤ)] := by
  obtain ⟨hp', hph, _⟩ := Nat.mem_primeFactors.mp hp
  have hne : {r : Fin 3 | ¬ (p : ℤ) ∣ u r}.Nonempty := by
    by_contra hempty
    have hall (r : Fin 3) : p ∣ (u r).natAbs :=
      Int.natCast_dvd.mp (not_not.mp fun hr => hempty ⟨r, hr⟩)
    apply hp'.not_dvd_one
    unfold TripleHasOrder at hu
    rw [← hu]
    exact Nat.dvd_gcd hph (Nat.dvd_gcd (hall 0) (Nat.dvd_gcd (hall 1) (hall 2)))
  obtain ⟨r, hr, hmin⟩ := wellFounded_lt.has_min _ hne
  have hcop : IsCoprime (u r) ((p ^ h.factorization p : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    apply Nat.Coprime.pow_right
    exact (hp'.coprime_iff_not_dvd.mpr fun hd => hr (Int.natCast_dvd.mpr hd)).symm
  obtain ⟨x, y, hxy⟩ := hcop
  have hpos : 0 < ((p ^ h.factorization p : ℕ) : ℤ) := by
    exact_mod_cast Nat.ordProj_pos h p
  obtain ⟨b, -, hb⟩ := Int.existsUnique_equiv_nat x hpos
  refine ⟨b, r, fun s hs => not_not.mp fun hd => hmin s hd hs, (hb.mul_right _).trans ?_⟩
  exact Int.modEq_iff_add_fac.mpr ⟨y, by rw [mul_comm _ y, hxy]⟩

private theorem exists_normalizing_residue {h : ℕ} {u : Fin 3 → ℤ}
    (hu : TripleHasOrder h u) :
    ∃ b : ℕ, ∀ p ∈ h.primeFactors, ∃ r : Fin 3,
      (∀ s : Fin 3, s < r → (p : ℤ) ∣ u s) ∧
      (b : ℤ) * u r ≡ 1 [ZMOD ((p ^ h.factorization p : ℕ) : ℤ)] := by
  choose! f hf using fun p (hp : p ∈ h.primeFactors) => exists_triple_inverse hu hp
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset f (fun p => p ^ h.factorization p)
    h.primeFactors (fun p _ => (Nat.ordProj_pos h p).ne')
    (fun p hp q hq hpq => Nat.coprime_pow_primes _ _
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hpq)
  refine ⟨b, fun p hp => ?_⟩
  obtain ⟨r, hprev, hinv⟩ := hf p hp
  exact ⟨r, hprev, ((Int.natCast_modEq_iff.mpr (hb p hp)).mul_right _).trans hinv⟩

/-- Normalize the residues of an exact-order triple by a unit modulo the ambient order. -/
theorem normalize_triple {h n : ℕ} (hh : 2 ≤ h) (hn : 0 < n) (hd : h ∣ n)
    {u : Fin 3 → ℤ} (hu : TripleHasOrder h u) :
    ∃ (a : ℕ) (v : Fin 3 → ℤ), Nat.Coprime a n ∧ NormalizedTriple h v ∧
      (∀ r, ∃ m : ℤ, (a : ℤ) * u r = v r + (h : ℤ) * m) := by
  have hh0 : 0 < h := by omega
  obtain ⟨b, hb⟩ := exists_normalizing_residue hu
  -- At every prime divisor of h, some multiple of b is congruent to one.
  have hcop : Nat.Coprime b h := by
    apply Nat.coprime_of_dvd'
    intro p hp hpb hph
    obtain ⟨r, -, hinv⟩ := hb p (Nat.mem_primeFactors.mpr ⟨hp, hph, hh0.ne'⟩)
    have hpow := Nat.dvd_ordProj_of_dvd hh0.ne' hp hph
    have hmod := hinv.of_dvd (Int.natCast_dvd_natCast.mpr hpow)
    exact Int.natCast_dvd.mp (hmod.dvd_iff.mp
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpb) _))
  obtain ⟨a, ha, hab⟩ := Symmetry.exists_coprime_lift hh0 hn hd hcop
  let v : Fin 3 → ℤ := fun r => (a : ℤ) * u r % (h : ℤ)
  have hv (r : Fin 3) : v r ≡ (a : ℤ) * u r [ZMOD h] := Int.mod_modEq _ _
  refine ⟨a, v, ha, ⟨?_, ?_⟩, fun r => Int.modEq_iff_add_fac.mp (hv r)⟩
  · have hpos : 0 < (h : ℤ) := by exact_mod_cast hh0
    exact fun r => ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
  · intro p hp
    obtain ⟨r, hprev, hinv⟩ := hb p hp
    obtain ⟨hp', hph, _⟩ := Nat.mem_primeFactors.mp hp
    refine ⟨r, ?_, ?_⟩
    · intro s hs
      exact ((hv s).of_dvd (Int.natCast_dvd_natCast.mpr hph)).dvd_iff.mpr
        (dvd_mul_of_dvd_right (hprev s hs) _)
    · have hab' : (a : ℤ) ≡ (b : ℤ) [ZMOD h] := Int.natCast_modEq_iff.mpr hab
      have hvr := (hv r).trans (hab'.mul_right _)
      have hmod := hvr.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd h p))
      have hlt : 1 < p ^ h.factorization p := hp'.one_lt.trans_le
        (Nat.le_of_dvd (Nat.ordProj_pos h p) (Nat.dvd_ordProj_of_dvd hh0.ne' hp' hph))
      exact (hmod.trans hinv).eq.trans (Int.emod_eq_of_lt (by decide) (by exact_mod_cast hlt))

end AllOrdersGap
