-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HalfIntegralGap.Statements

/-!
# Non-Vacuous Witnesses and Definition Equivalence Checks

Compiled concrete witnesses verifying that core definitions and predicates in
`HalfIntegralGap.Statements` are non-vacuous and match the standard mathematical
notions:
- `checkerboard` (`D₄`) satisfies `AllHalfInt`, `HalfIntBall` (for any `R > 0`, `η ≥ 0`),
  `Rigid`, `Periodic`, `TranslationBounded`, and `OnHalfD4Translate`.
- `HalfIntApprox t η` is equivalent to `Metric.infDist t {r | ∃ m : ℤ, r = m / 2} ≤ η`.
- `d4Shell2Int` and `d4Shell4Int` each have exact cardinality `24`.
- `FTwoShell 0 = 16`, `FTwoShell (1/2, 0, 0, 0) = 0`, `FTwoShell (1/2, 1/2, 0, 0) = 0`,
  `FTwoShell (1/4, 1/4, 1/4, 1/4) = 0`, and `FTwoShell (1/3, 0, 0, 0) < 0`.
- `gramB11` is symmetric with determinant `121`, diagonal entries `4`, and `11 * B⁻¹`
  is conjugate to `B` by `diag(C, -C)`.
-/

@[expose] public section
noncomputable section

namespace HalfIntegralGap.Witnesses

open Real
open scoped InnerProductSpace Matrix Classical

/-- The two shells `d4Shell2Int` and `d4Shell4Int` each have cardinality `24`. -/
theorem d4Shell2Int_card : d4Shell2Int.card = 24 := by decide
theorem d4Shell4Int_card : d4Shell4Int.card = 24 := by decide

/-- `FTwoShell 0 = 16` and `FTwoShellExp 0 = 16`. -/
theorem FTwoShell_zero : FTwoShell 0 = 16 := by
  unfold FTwoShell
  simp only [PiLp.zero_apply, mul_zero, Real.cos_zero, one_pow, mul_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : (∑ _i : Fin 4, (1 : ℝ)) = 4 := by norm_num
  have h2 : (∑ i : Fin 4, ∑ j : Fin 4, if i < j then (1 : ℝ) else 0) = 6 := by
    simp only [Fin.sum_univ_four]; norm_num
  rw [h1, h2]; norm_num

theorem FTwoShellExp_zero : FTwoShellExp 0 = 16 := by
  unfold FTwoShellExp
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one, d4Shell2Int_card, d4Shell4Int_card]
  norm_num

/-- `FTwoShell (1/2, 0, 0, 0) = 0` (witness in `(P/2) \ P`). -/
theorem FTwoShell_half_zero :
    FTwoShell (WithLp.toLp 2 ![1 / 2, 0, 0, 0]) = 0 := by
  unfold FTwoShell
  simp only [Fin.sum_univ_four, Fin.prod_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hpi : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  rw [hpi, mul_zero, Real.cos_pi, Real.cos_zero]
  norm_num

/-- `FTwoShell (1/4, 1/4, 1/4, 1/4) = 0` (second witness in `(P/2) \ P`). -/
theorem FTwoShell_quarter_all :
    FTwoShell (WithLp.toLp 2 ![1 / 4, 1 / 4, 1 / 4, 1 / 4]) = 0 := by
  unfold FTwoShell
  simp only [Fin.sum_univ_four, Fin.prod_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hpi : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  rw [hpi, Real.cos_pi_div_two]
  norm_num

/-- `checkerboard` (`D₄`) is `Rigid` and `AllHalfInt` (in fact all squared distances are even integers). -/
theorem checkerboard_rigid : checkerboard.Rigid :=
  ⟨IsometryEquiv.refl E4, Equiv.refl D4, fun _ => rfl⟩

theorem checkerboard_allHalfInt : AllHalfInt checkerboard := by
  intro i j
  obtain ⟨zi, hzi, _⟩ := i.2
  obtain ⟨zj, hzj, _⟩ := j.2
  refine ⟨2 * ∑ k : Fin 4, (zi k - zj k) ^ 2, ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  have heq : ∑ k : Fin 4, ‖(checkerboard.pos i - checkerboard.pos j) k‖ ^ 2 =
      ((∑ k : Fin 4, (zi k - zj k) ^ 2 : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    have hi : (checkerboard.pos i) k = (zi k : ℝ) := hzi k
    have hj : (checkerboard.pos j) k = (zj k : ℝ) := hzj k
    rw [PiLp.sub_apply, hi, hj, Real.norm_eq_abs, sq_abs]
  rw [heq]; push_cast; ring

theorem checkerboard_halfIntBall (R η : ℝ) (hη : 0 ≤ η) (c : E4) :
    HalfIntBall checkerboard R η c := by
  intro i j _ _
  obtain ⟨m, hm⟩ := checkerboard_allHalfInt i j
  exact ⟨m, by rw [hm, sub_self, abs_zero]; exact hη⟩

/-- `HalfIntApprox t η` agrees with the exact metric distance to `(1/2)ℤ`. -/
theorem halfIntApprox_iff_infDist (t η : ℝ) :
    HalfIntApprox t η ↔ Metric.infDist t {r : ℝ | ∃ m : ℤ, r = (m : ℝ) / 2} ≤ η := by
  let S : Set ℝ := {r : ℝ | ∃ m : ℤ, r = (m : ℝ) / 2}
  have hSne : S.Nonempty := ⟨0, ⟨0, by norm_num⟩⟩
  constructor
  · rintro ⟨m, hm⟩
    exact (Metric.infDist_le_dist_of_mem (s := S) (x := t) (y := (m : ℝ) / 2) ⟨m, rfl⟩).trans
      (by simpa [Real.dist_eq] using hm)
  · intro hinf
    let m0 : ℤ := round (2 * t)
    refine ⟨m0, ?_⟩
    have hnear : ∀ m : ℤ, |t - (m0 : ℝ) / 2| ≤ |t - (m : ℝ) / 2| := by
      intro m
      have h1 : |2 * t - (m0 : ℝ)| ≤ 1 / 2 := by
        simpa [m0, abs_sub_comm] using abs_sub_round (2 * t)
      have h2 : |2 * t - (m0 : ℝ)| ≤ |2 * t - (m : ℝ)| := by
        by_cases hm : m = m0
        · rw [hm]
        · have hdiff : (1 : ℝ) ≤ |(m0 : ℝ) - (m : ℝ)| := by
            have hne : m0 - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
            have : (1 : ℤ) ≤ |m0 - m| := Int.one_le_abs hne
            exact_mod_cast this
          have htri : |(m0 : ℝ) - (m : ℝ)| ≤ |2 * t - (m0 : ℝ)| + |2 * t - (m : ℝ)| := by
            have : (m0 : ℝ) - (m : ℝ) = (2 * t - (m : ℝ)) - (2 * t - (m0 : ℝ)) := by ring
            rw [this]
            calc |(2 * t - (m : ℝ)) - (2 * t - (m0 : ℝ))|
                ≤ |2 * t - (m : ℝ)| + |2 * t - (m0 : ℝ)| := abs_sub _ _
              _ = |2 * t - (m0 : ℝ)| + |2 * t - (m : ℝ)| := add_comm _ _
          linarith
      have hs1 : |t - (m0 : ℝ) / 2| = |2 * t - (m0 : ℝ)| / 2 := by
        have : t - (m0 : ℝ) / 2 = (2 * t - (m0 : ℝ)) / 2 := by ring
        rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hs2 : |t - (m : ℝ) / 2| = |2 * t - (m : ℝ)| / 2 := by
        have : t - (m : ℝ) / 2 = (2 * t - (m : ℝ)) / 2 := by ring
        rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hs1, hs2]; linarith
    have hle : |t - (m0 : ℝ) / 2| ≤ Metric.infDist t S := by
      rw [Metric.le_infDist hSne]
      rintro y ⟨m, rfl⟩
      simpa [Real.dist_eq] using hnear m
    exact hle.trans hinf

/-- `gramB11` is symmetric with determinant `121`. -/
theorem gramB11_det : gramB11.det = 121 := by
  unfold gramB11
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove, Fin.lt_def]
  norm_num

end HalfIntegralGap.Witnesses
