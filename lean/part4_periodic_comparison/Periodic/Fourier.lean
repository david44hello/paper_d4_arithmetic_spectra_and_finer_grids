-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section

namespace Periodic

open scoped ComplexConjugate

/-!
## Finite Gaussian convolution, Section 5

We use counting measure and the positive-phase Fourier transform.
The kernel `k` represents the periodized Gaussian on the finite quotient.
Only lower bounds on the real parts of its Fourier eigenvalues are needed.

-/

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Unnormalized Fourier transform on a finite abelian group. -/
def finiteCharSum (u : G → ℝ) (χ : AddChar G ℂ) : ℂ :=
  ∑ x, (u x : ℂ) * χ x

@[simp]
theorem finiteCharSum_zero (u : G → ℝ) :
    finiteCharSum u 0 = ((∑ x, u x : ℝ) : ℂ) := by
  simp [finiteCharSum]

/-- Fourier transformation diagonalizes convolution. -/
theorem finiteCharSum_convolution (k u : G → ℝ) (χ : AddChar G ℂ) :
    finiteCharSum (fun x => ∑ y, k (x - y) * u y) χ =
      finiteCharSum k χ * finiteCharSum u χ := by
  rw [mul_comm (finiteCharSum k χ)]
  simp only [finiteCharSum, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => ?_
  have hχ : χ x = χ (x - y) * χ y := by
    rw [← χ.map_add_eq_mul, sub_add_cancel]
  rw [Equiv.subRight_apply, hχ]
  ring

/-- The real Plancherel pairing, with the group order on the spatial side. -/
theorem finiteCharSum_plancherel (u v : G → ℝ) :
    (∑ χ : AddChar G ℂ,
      (finiteCharSum u χ * conj (finiteCharSum v χ)).re) =
      (Fintype.card G : ℝ) * ∑ x, u x * v x := by
  classical
  have hxy (x y : G) (χ : AddChar G ℂ) :
      (u x : ℂ) * χ x * ((v y : ℂ) * conj (χ y)) =
        (u x : ℂ) * (v y : ℂ) * χ (x - y) := by
    rw [sub_eq_add_neg, χ.map_add_eq_mul, χ.map_neg_eq_conj]
    ring
  have hc :
      (∑ χ : AddChar G ℂ, finiteCharSum u χ * conj (finiteCharSum v χ)) =
        (Fintype.card G : ℂ) * ((∑ x, u x * v x : ℝ) : ℂ) := by
    simp only [finiteCharSum, map_sum, map_mul, Complex.conj_ofReal,
      Finset.sum_mul_sum, hxy, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero,
      mul_ite, mul_zero, Fintype.sum_ite_eq]
    exact mul_comm _ _
  simpa only [Complex.re_sum, Complex.re_mul_ofReal, Complex.natCast_re]
    using congrArg Complex.re hc

theorem finiteCharSum_parseval (u : G → ℝ) :
    (∑ χ : AddChar G ℂ, Complex.normSq (finiteCharSum u χ)) =
      (Fintype.card G : ℝ) * ∑ x, u x ^ 2 := by
  simpa only [Complex.mul_conj, Complex.ofReal_re, sq]
    using finiteCharSum_plancherel u u

/-- Exact spectral expansion of the ordered quadratic form including self. -/
theorem finiteConvolution_diagonal (k u : G → ℝ) :
    (∑ χ : AddChar G ℂ,
      (finiteCharSum k χ).re * Complex.normSq (finiteCharSum u χ)) =
      (Fintype.card G : ℝ) * ∑ x, ∑ y, u x * u y * k (x - y) := by
  have h := finiteCharSum_plancherel (fun x => ∑ y, k (x - y) * u y) u
  simp only [finiteCharSum_convolution, mul_assoc, Complex.mul_conj,
    Complex.re_mul_ofReal, Finset.sum_mul] at h
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h

/-- Subtract the spectral floor and retain the trivial character.
This estimate holds for arbitrary real occupations. -/
theorem finiteConvolution_spectral_bound (k u : G → ℝ) {Q m : ℝ}
    (hQ : (∑ x, k x) = Q)
    (hmin : ∀ χ : AddChar G ℂ, m ≤ (finiteCharSum k χ).re) :
    (Q - m) * (∑ x, u x) ^ 2 +
        m * ((Fintype.card G : ℝ) * ∑ x, u x ^ 2) ≤
      (Fintype.card G : ℝ) * ∑ x, ∑ y, u x * u y * k (x - y) := by
  have hs := Finset.single_le_sum
    (f := fun χ : AddChar G ℂ =>
      ((finiteCharSum k χ).re - m) * Complex.normSq (finiteCharSum u χ))
    (fun χ _ => mul_nonneg (sub_nonneg.mpr (hmin χ)) (Complex.normSq_nonneg _))
    (Finset.mem_univ (0 : AddChar G ℂ))
  simp only [finiteCharSum_zero, Complex.ofReal_re, hQ, Complex.normSq_ofReal,
    sub_mul, Finset.sum_sub_distrib] at hs
  rw [← Finset.mul_sum, finiteCharSum_parseval, finiteConvolution_diagonal] at hs
  rw [sub_mul, sq (∑ x, u x)]
  exact le_sub_iff_add_le.mp hs

/-- The sharper integral occupation estimate, normalized per original site.
The extra term records the gain from integrality at retained fraction `f`. -/
theorem finiteGaussian_convolution_sharp (k : G → ℝ) (n : G → ℤ)
    {M : ℕ} {f Q m : ℝ}
    (hcard : Fintype.card G = 4 * M)
    (htotal : (∑ x, (n x : ℝ)) = f * M)
    (hm : 0 ≤ m)
    (hQ : (∑ x, k x) = Q)
    (hmin : ∀ χ : AddChar G ℂ, m ≤ (finiteCharSum k χ).re) :
    f ^ 2 * (Q / 4 + 3 * m / 4) + m * f * (1 - f) ≤
      (∑ x, ∑ y, (n x : ℝ) * (n y : ℝ) * k (x - y)) / M := by
  have hN : (Fintype.card G : ℝ) = 4 * (M : ℝ) := by
    exact_mod_cast hcard
  have hpos : 0 < (Fintype.card G : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := G))
  have hM : 0 < (M : ℝ) := by
    linarith only [hN, hpos]
  have hsq : f * M ≤ ∑ x, (n x : ℝ) ^ 2 := by
    rw [← htotal]
    refine Finset.sum_le_sum fun x _ => ?_
    rcases le_or_gt (n x) 0 with hx | hx
    · have hx' : (n x : ℝ) ≤ 0 := by exact_mod_cast hx
      exact hx'.trans (sq_nonneg _)
    · have hx' : (1 : ℝ) ≤ (n x : ℝ) := by
        exact_mod_cast (show (1 : ℤ) ≤ n x by omega)
      exact le_self_pow₀ hx' two_ne_zero
  have hs := finiteConvolution_spectral_bound k (fun x => (n x : ℝ)) hQ hmin
  rw [htotal] at hs
  refine (le_div_iff₀ hM).mpr (le_of_mul_le_mul_left ?_ hpos)
  refine le_trans ?_ hs
  calc
    _ = (Q - m) * (f * M) ^ 2 + m * ((Fintype.card G : ℝ) * (f * M)) := by
      rw [hN]
      ring
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hpos.le) hm)

/-- The §5 comparison for integer occupations and a retained fraction in `[0,1]`. -/
theorem finiteGaussian_convolution_int (k : G → ℝ) (n : G → ℤ)
    {M : ℕ} {f Q m : ℝ}
    (hcard : Fintype.card G = 4 * M)
    (htotal : (∑ x, (n x : ℝ)) = f * M)
    (hf : f ∈ Set.Icc (0 : ℝ) 1)
    (hm : 0 ≤ m)
    (hQ : (∑ x, k x) = Q)
    (hmin : ∀ χ : AddChar G ℂ, m ≤ (finiteCharSum k χ).re) :
    f ^ 2 * (Q / 4 + 3 * m / 4) ≤
      (∑ x, ∑ y, (n x : ℝ) * (n y : ℝ) * k (x - y)) / M := by
  have hgain : 0 ≤ m * f * (1 - f) :=
    mul_nonneg (mul_nonneg hm hf.1) (sub_nonneg.mpr hf.2)
  exact (le_add_of_nonneg_right hgain).trans
    (finiteGaussian_convolution_sharp k n hcard htotal hm hQ hmin)

/-- The finite Gaussian comparison for occupation counts on `P/K`.
The double sum includes self and is divided by the original population `M`. -/
theorem finiteGaussian_convolution (k : G → ℝ) (n : G → ℕ)
    {M : ℕ} {f Q m : ℝ}
    (hcard : Fintype.card G = 4 * M)
    (htotal : (∑ x, (n x : ℝ)) = f * M)
    (hf : f ≤ 1)
    (hm : 0 ≤ m)
    (hQ : (∑ x, k x) = Q)
    (hmin : ∀ χ : AddChar G ℂ, m ≤ (finiteCharSum k χ).re) :
    f ^ 2 * (Q / 4 + 3 * m / 4) ≤
      (∑ x, ∑ y, (n x : ℝ) * (n y : ℝ) * k (x - y)) / M := by
  have hM : 0 < (M : ℝ) := by
    have hp := Fintype.card_pos (α := G)
    exact_mod_cast (show 0 < M by omega)
  have hfm : 0 ≤ f * M := by
    rw [← htotal]
    exact Finset.sum_nonneg fun x _ => Nat.cast_nonneg _
  have hf0 : 0 ≤ f := nonneg_of_mul_nonneg_left hfm hM
  simpa only [Int.cast_natCast] using
    finiteGaussian_convolution_int k (fun x => (n x : ℤ)) hcard
      (by simpa only [Int.cast_natCast] using htotal) ⟨hf0, hf⟩ hm hQ hmin

end Periodic
