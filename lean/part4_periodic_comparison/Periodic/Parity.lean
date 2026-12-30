-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Mathlib

@[expose] public section

noncomputable section

namespace Periodic

theorem InP.sub {p q : E} (hp : InP p) (hq : InP q) : InP (p - q) := by
  rcases hp with hp | hp <;> rcases hq with hq | hq
  all_goals
    choose a ha using hp
    choose b hb using hq
  · exact Or.inl fun i => ⟨a i - b i, by
      rw [PiLp.sub_apply, ha, hb, Int.cast_sub]⟩
  · exact Or.inr fun i => ⟨a i - b i - 1, by
      rw [PiLp.sub_apply, ha, hb]
      push_cast
      ring⟩
  · exact Or.inr fun i => ⟨a i - b i, by
      rw [PiLp.sub_apply, ha, hb, Int.cast_sub]
      ring⟩
  · exact Or.inl fun i => ⟨a i - b i, by
      rw [PiLp.sub_apply, ha, hb, Int.cast_sub]
      ring⟩

private theorem norm_sq_int_coords {p : E} {n : Fin 4 → ℤ}
    (hn : ∀ i, p i = (n i : ℝ)) :
    ‖p‖ ^ 2 = ((∑ i, n i ^ 2 : ℤ) : ℝ) := by
  simp only [EuclideanSpace.real_norm_sq_eq, hn, Int.cast_sum, Int.cast_pow]

private theorem norm_sq_half_coords {p : E}
    (hp : ∀ i, ∃ n : ℤ, p i = n + (1 : ℝ) / 2) :
    ∃ k : ℤ, ‖p‖ ^ 2 = (k : ℝ) ∧ k % 2 = 1 := by
  choose n hn using hp
  refine ⟨(∑ i, n i * (n i + 1)) + 1, ?_, ?_⟩
  · simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, hn]
    push_cast
    ring
  · have hd : (2 : ℤ) ∣ ∑ i, n i * (n i + 1) :=
      Finset.dvd_sum fun i _ => Int.two_dvd_mul_add_one (n i)
    omega

theorem InP.norm_sq_int {p : E} (hp : InP p) :
    ∃ k : ℤ, ‖p‖ ^ 2 = (k : ℝ) := by
  rcases hp with hp | hp
  · choose n hn using hp
    exact ⟨∑ i, n i ^ 2, norm_sq_int_coords hn⟩
  · obtain ⟨k, hk, _⟩ := norm_sq_half_coords hp
    exact ⟨k, hk⟩

private theorem parity_of_four_squares (n : Fin 4 → ℤ) {k : ℤ}
    (h : ∑ i, n i ^ 2 = 4 * k) :
    (∀ i, n i % 2 = 0) ∨ (∀ i, n i % 2 = 1) := by
  have hm : (∑ i, n i % 2) ≡ (∑ i, n i ^ 2) [ZMOD 4] := by
    apply Int.ModEq.sum
    intro i _
    rw [← Int.sq_emod_four]
    exact Int.mod_modEq _ _
  rw [h, Int.ModEq, Fin.sum_univ_four] at hm
  have hm' : n 0 % 2 + n 1 % 2 + n 2 % 2 + n 3 % 2 = 0 ∨
      n 0 % 2 + n 1 % 2 + n 2 % 2 + n 3 % 2 = 4 := by
    have H (a b c d : ℤ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
        (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1)
        (he : (a+b+c+d) % 4 = 4*k % 4) : a+b+c+d = 0 ∨ a+b+c+d = 4 := by omega
    exact H _ _ _ _ (by omega) (by omega) (by omega) (by omega) hm
  clear hm
  rcases hm' with hm' | hm' <;> [left; right] <;> intro i <;> fin_cases i <;> norm_num <;> omega

theorem inP_of_two_smul_of_norm_sq_int {p : E}
    (h2p : InP ((2 : ℝ) • p))
    (hp : ∃ k : ℤ, ‖p‖ ^ 2 = (k : ℝ)) : InP p := by
  obtain ⟨k, hk⟩ := hp
  have h4 : ‖(2 : ℝ) • p‖ ^ 2 = ((4 * k : ℤ) : ℝ) := by
    rw [norm_smul, mul_pow, hk]
    norm_num [Real.norm_eq_abs]
  rcases h2p with h2p | h2p
  · choose n hn using h2p
    have hs : ∑ i, n i ^ 2 = 4 * k :=
      Int.cast_injective ((norm_sq_int_coords hn).symm.trans h4)
    have hdiv (i : Fin 4) :
        p i = ((n i / 2 : ℤ) : ℝ) + ((n i % 2 : ℤ) : ℝ) / 2 := by
      have hi : 2 * p i = (n i : ℝ) := hn i
      have he : (n i : ℝ) =
          2 * ((n i / 2 : ℤ) : ℝ) + ((n i % 2 : ℤ) : ℝ) := by
        exact_mod_cast (show n i = 2 * (n i / 2) + n i % 2 by omega)
      linarith only [hi, he]
    rcases parity_of_four_squares n hs with he | ho
    · exact Or.inl fun i => ⟨n i / 2, by simpa [he i] using hdiv i⟩
    · exact Or.inr fun i => ⟨n i / 2, by simpa [ho i] using hdiv i⟩
  · obtain ⟨m, hm, ho⟩ := norm_sq_half_coords h2p
    have hmk : m = 4 * k := Int.cast_injective (hm.symm.trans h4)
    exfalso
    omega

end Periodic

end
