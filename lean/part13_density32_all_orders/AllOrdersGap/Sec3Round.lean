-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Statements

@[expose] public section
noncomputable section
namespace AllOrdersGap.Sec3Projections

open scoped InnerProductSpace

/-- Units are required away from the primes already assigned. -/
def SafeGe (S : Set E4) (x : E4) (n : ℕ) (B : Finset ℕ) (c : ℝ) : Prop :=
  ∀ k : ℕ, (∀ p ∈ n.primeFactors, p ∉ B → ¬ p ∣ k) →
    ∀ y : E4, HasPhaseLift S x k y → c ≤ ‖y‖ ^ 2

/-- One reverse rounding step. The new exceptions are the primes in A. -/
def RoundStep : Prop :=
  ∀ {x : E4} {n g : ℕ} {B A : Finset ℕ} {S : Set E4} {z v : E4} {u : ℤ} {c : ℝ},
    TorusOrder x n → S ⊆ D4 → ⟪v,z⟫_ℝ ≠ 0 →
    (∀ w ∈ S, ∃ m : ℤ, w - (m : ℝ) • v ∈ {t ∈ S | ⟪t,z⟫_ℝ = 0}) →
    (∀ w ∈ S, ∃ m : ℤ, ⟪w,z⟫_ℝ = (u : ℝ) * ⟪w,(g : ℝ) • x⟫_ℝ + (m : ℝ)) →
    A ⊆ largePrimes n → A.card ≤ 4 →
    (∀ p ∈ A, ¬ (p : ℤ) ∣ (g : ℤ) * u) →
    (∀ p ∈ n.primeFactors, p ∉ B ∪ A → (p : ℤ) ∣ (g : ℤ) * u) →
    SafeGe S x n B c →
    SafeGe {t ∈ S | ⟪t,z⟫_ℝ = 0} x n (B ∪ A)
      (c - ((1 + A.card : ℕ) : ℝ) ^ 2 * ‖z‖ ^ 2 / 4)

/-- In a consecutive block of length one more than the number of marked
primes, at least one translate preserves the unit condition for all of them. -/
theorem avoid_marked_primes {A : Finset ℕ} {n : ℕ} (ha : A ⊆ largePrimes n)
    (hs : A.card ≤ 4) (k t : ℤ) (ht : ∀ p ∈ A, ¬ (p : ℤ) ∣ t) (r : ℝ) :
    ∃ j : ℤ, |(j : ℝ) - r| ≤ ((1 + A.card : ℕ) : ℝ) / 2 ∧
      ∀ p ∈ A, ¬ (p : ℤ) ∣ k + j * t := by
  let R : ℝ := ((1 + A.card : ℕ) : ℝ) / 2
  let b := ⌈r - R⌉
  have he : ∃ i : Fin (A.card + 1), ∀ p ∈ A, ¬ (p : ℤ) ∣ k + (b + (i.val : ℤ)) * t := by
    by_contra! hall
    have hbad : ∀ i : Fin (A.card + 1), ∃ p : A, (p.val : ℤ) ∣ k + (b + (i.val : ℤ)) * t := by
      intro i
      obtain ⟨p,hp,h⟩ := hall i
      exact ⟨⟨p,hp⟩,h⟩
    choose f hf using hbad
    have hinj : Function.Injective f := by
      intro i j heq
      obtain ⟨hpf, h5⟩ := Finset.mem_filter.mp (ha (f i).property)
      have hp := Nat.prime_iff_prime_int.mp (Nat.prime_of_mem_primeFactors hpf)
      have hd := hf j
      rw [← heq] at hd
      have hd' := dvd_sub (hf i) hd
      rw [show k + (b + (i.val : ℤ)) * t - (k + (b + (j.val : ℤ)) * t) =
            t * (i.val - (j.val : ℤ)) by ring] at hd'
      have hij := (hp.dvd_or_dvd hd').resolve_left (ht _ (f i).property)
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hij (by omega)
      exact Fin.ext (by omega)
    have hcard := Fintype.card_le_of_injective f hinj
    simp at hcard
  obtain ⟨i,hi⟩ := he
  refine ⟨b + i.val, ?_, hi⟩
  have hb : r - R ≤ (b : ℝ) := Int.le_ceil _
  have hb' : (b : ℝ) < r - R + 1 := Int.ceil_lt_add_one _
  have hi' : (i.val : ℝ) ≤ A.card := by exact_mod_cast (show i.val ≤ A.card by omega)
  change |((b + i.val : ℤ) : ℝ) - r| ≤ R
  rw [abs_le, Int.cast_add, Int.cast_natCast]
  have hr : 2 * R = 1 + (A.card : ℝ) := by unfold R; push_cast; ring
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]

/-- Negative multipliers can be handled by reflecting the entire lift. -/
lemma SafeGe.integer {S : Set E4} {x : E4} {n : ℕ} {B : Finset ℕ} {c : ℝ}
    (h : SafeGe S x n B c) (k : ℤ)
    (hk : ∀ p ∈ n.primeFactors, p ∉ B → ¬ (p : ℤ) ∣ k)
    (y : E4) (hy : ∀ w ∈ S, ∃ m : ℤ, ⟪w, y⟫_ℝ = (k : ℝ) * ⟪w, x⟫_ℝ + (m : ℝ)) :
    c ≤ ‖y‖ ^ 2 := by
  have hs := h k.natAbs fun p hp hpb hdiv => hk p hp hpb (Int.natCast_dvd.mpr hdiv)
  rcases le_total 0 k with hk0 | hk0
  · apply hs y
    intro w hw
    obtain ⟨m,hm⟩ := hy w hw
    refine ⟨m, ?_⟩
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hk0, hm]
  · rw [← norm_neg y]
    apply hs (-y)
    intro w hw
    obtain ⟨m,hm⟩ := hy w hw
    refine ⟨-m, ?_⟩
    have hneg : (k.natAbs : ℤ) = -k := by omega
    rw [inner_neg_right, hm, ← Int.cast_natCast, hneg, Int.cast_neg, Int.cast_neg]
    ring

/-- Real one-dimensional projection estimate, without requiring the starting
phase witness to be perpendicular to the direction being restored. -/
private lemma shift_cost {y z : E4} (hz : z ≠ 0) (b j R : ℝ)
    (h : |j - (-(b + ⟪y,z⟫_ℝ / ‖z‖ ^ 2))| ≤ R) :
    ‖y + (b + j) • z‖ ^ 2 ≤ ‖y‖ ^ 2 + R ^ 2 * ‖z‖ ^ 2 := by
  let d := ⟪y,z⟫_ℝ / ‖z‖ ^ 2
  have he : d * ‖z‖ ^ 2 = ⟪y,z⟫_ℝ :=
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hsq
  change (j - -(b + d)) ^ 2 ≤ R ^ 2 at hsq
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← he]
  nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖z‖), sq_nonneg (d * ‖z‖)]

/-- Reverse rounding for a single section, including all marked and unmarked
prime constraints. The cost is charged only for the newly assigned primes. -/
theorem roundStep : RoundStep := by
  intro x n g B A S z v u c _ _ hv hsplit hz ha hcard hmov hfixed hc k hk y hy
  have hzne : z ≠ 0 := by rintro rfl; simp at hv
  let b := ((k : ℝ) * ⟪v,x⟫_ℝ - ⟪v,y⟫_ℝ) / ⟪v,z⟫_ℝ
  have hb : b * ⟪v,z⟫_ℝ = (k : ℝ) * ⟪v,x⟫_ℝ - ⟪v,y⟫_ℝ := div_mul_cancel₀ _ hv
  obtain ⟨j,hj,hun⟩ := avoid_marked_primes ha hcard k ((g : ℤ) * u) hmov
    (-(b + ⟪y,z⟫_ℝ / ‖z‖ ^ 2))
  have hsafe : ∀ p ∈ n.primeFactors, p ∉ B → ¬ (p : ℤ) ∣ (k : ℤ) + j * ((g : ℤ) * u) := by
    intro p hp hpb
    by_cases hpa : p ∈ A
    · exact hun p hpa
    have hpba : p ∉ B ∪ A := by simp [hpb,hpa]
    intro hd
    have ht := dvd_mul_of_dvd_right (hfixed p hp hpba) j
    exact hk p hp hpba (Int.natCast_dvd_natCast.mp ((dvd_add_left ht).mp hd))
  have hlow : c ≤ ‖y + (b + (j : ℝ)) • z‖ ^ 2 := by
    apply hc.integer _ hsafe
    intro w hw
    obtain ⟨m,hw',horth⟩ := hsplit w hw
    obtain ⟨q,hq⟩ := hy _ ⟨hw',horth⟩
    obtain ⟨s,hs⟩ := hz _ hw
    refine ⟨q + j * s, ?_⟩
    rw [inner_sub_left,real_inner_smul_left] at horth
    simp only [inner_sub_left,real_inner_smul_left] at hq
    rw [real_inner_smul_right] at hs
    rw [inner_add_right,real_inner_smul_right]
    push_cast
    linear_combination hq + (m : ℝ) * hb + b * horth + (j : ℝ) * hs
  have hcost := shift_cost hzne b j _ hj
  linarith only [hlow,hcost]

end AllOrdersGap.Sec3Projections
