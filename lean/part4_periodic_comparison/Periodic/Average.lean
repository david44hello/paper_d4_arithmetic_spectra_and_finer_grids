-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

public import Mathlib

@[expose] public section

noncomputable section

namespace Periodic

open scoped Real

variable {ι : Type*} [Fintype ι]

theorem phaseAverage_sub (t : ι → ℝ) (b : ℝ) :
    phaseAverage (fun i => t i - b) =
      phaseAverage t / Complex.exp (Complex.ofReal (2 * π * b) * Complex.I) := by
  simp only [phaseAverage, mul_sub, Complex.ofReal_sub, sub_mul,
    Complex.exp_sub, ← Finset.sum_div]
  rw [div_right_comm]

theorem norm_phaseAverage_sub (t : ι → ℝ) (b : ℝ) :
    ‖phaseAverage (fun i => t i - b)‖ = ‖phaseAverage t‖ := by
  rw [phaseAverage_sub, norm_div, Complex.norm_exp_ofReal_mul_I, div_one]

/-- A phase within 0.0006 cycles of an integer loses at most 0.000008
in the real part of its exponential. -/
theorem cos_two_pi_mul_ge_of_near_int {x : ℝ}
    (hx : ∃ n : ℤ, |x - n| ≤ 0.0006) :
    0.999992 ≤ Real.cos (2 * π * x) := by
  obtain ⟨n, hn⟩ := hx
  have hπ : π < 22 / 7 := Real.pi_lt_d4.trans (by norm_num)
  have hθ : |2 * π * (x - n)| ≤ 0.004 := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    refine (mul_le_mul_of_nonneg_left hn Real.two_pi_pos.le).trans ?_
    linarith only [hπ]
  have hsq := sq_le_sq' (abs_le.mp hθ).1 (abs_le.mp hθ).2
  rw [← Real.cos_sub_int_mul_two_pi (2 * π * x) n,
    mul_comm (n : ℝ) (2 * π), ← mul_sub]
  calc
    (0.999992 : ℝ) = 1 - (0.004 : ℝ) ^ 2 / 2 := by norm_num
    _ ≤ 1 - (2 * π * (x - n)) ^ 2 / 2 :=
      sub_le_sub_left (div_le_div_of_nonneg_right hsq (by norm_num)) _
    _ ≤ Real.cos (2 * π * (x - n)) := Real.one_sub_sq_div_two_le_cos

variable [Nonempty ι]

/-- Phase errors at most 0.0006 cycles outside a fraction at most 0.00006. -/
theorem phaseAverage_re_gt (t : ι → ℝ) (bad : Finset ι)
    (hbad : (bad.card : ℝ) ≤ 0.00006 * Fintype.card ι)
    (hgood : ∀ i ∉ bad, ∃ n : ℤ, |t i - n| ≤ 0.0006) :
    0.99987 < (phaseAverage t).re := by
  classical
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum :
      (∑ i : ι, ((0.999992 : ℝ) - (if i ∈ bad then 2 else 0))) ≤
        ∑ i, Real.cos (2 * π * t i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ bad
    · rw [ite_eq_left hi]
      exact le_trans (by norm_num : (0.999992 : ℝ) - 2 ≤ -1)
        (Real.neg_one_le_cos _)
    · rw [ite_eq_right hi, sub_zero]
      exact cos_two_pi_mul_ge_of_near_int (hgood i hi)
  simp only [Finset.sum_sub_distrib, Fintype.sum_ite_mem bad (fun _ => (2 : ℝ)),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  simp only [phaseAverage, Complex.div_ofReal_re, Complex.re_sum,
    Complex.exp_ofReal_mul_I_re]
  apply (lt_div_iff₀ hc).mpr
  linarith only [hsum, hbad, hc]

/-- The quantitative squared-amplitude bound of Section 3. -/
theorem phaseAverage_norm_sq_gt (t : ι → ℝ) (bad : Finset ι)
    (hbad : (bad.card : ℝ) ≤ 0.00006 * Fintype.card ι)
    (hgood : ∀ i ∉ bad, ∃ n : ℤ, |t i - n| ≤ 0.0006) :
    0.9997 < ‖phaseAverage t‖ ^ 2 := by
  have hre := phaseAverage_re_gt t bad hbad hgood
  calc
    (0.9997 : ℝ) < (0.99987 : ℝ) ^ 2 := by norm_num
    _ ≤ ‖phaseAverage t‖ ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (hre.le.trans (Complex.re_le_norm _)) 2

open scoped Classical in
/-- The same bound with the exceptional fraction stated directly and
with an arbitrary common phase offset. -/
theorem phaseAverage_norm_sq_gt_of_shift (t : ι → ℝ) (b : ℝ)
    (h : ((Finset.univ.filter
      (fun i => ¬ ∃ n : ℤ, |t i - b - n| ≤ 0.0006)).card : ℝ) /
        Fintype.card ι ≤ 0.00006) :
    0.9997 < ‖phaseAverage t‖ ^ 2 := by
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← norm_phaseAverage_sub t b]
  refine phaseAverage_norm_sq_gt _ _ ((div_le_iff₀ hc).mp h) ?_
  intro i hi
  by_contra hfail
  exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfail⟩)

end Periodic
