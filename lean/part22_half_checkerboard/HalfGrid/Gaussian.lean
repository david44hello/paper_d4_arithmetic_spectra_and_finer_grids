-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
public import HalfGrid.Geometry
@[expose] public section

namespace HalfGrid
noncomputable section

/-- Each simple root coordinate is a sum of at most two Cartesian coordinates
or half a signed sum of four. -/
private theorem abs_coord_le (v : G) (i : Fin 4) : |(v i : ℝ)| ≤ 2 * ‖embed v‖ := by
  have h (j : Fin 4) := abs_le.mp ((Real.norm_eq_abs _).symm.le.trans
    (PiLp.norm_apply_le (embed v) j))
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  simp [embed_apply, d4Coords] at h₀ h₁ h₂ h₃
  fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk] <;> apply abs_le.mpr <;>
    constructor <;> linarith

theorem coord_le_norm (v : G) : (∑ i, |(v i : ℝ)|) ≤ 20 * ‖embed v‖ := by
  calc
    _ ≤ ∑ _ : Fin 4, 2 * ‖embed v‖ := Finset.sum_le_sum fun i _ => abs_coord_le v i
    _ ≤ 20 * ‖embed v‖ := by
      simp
      linarith [norm_nonneg (embed v)]

theorem embed_ball_finite (R : ℝ) : {v : G | ‖embed v‖ ≤ R}.Finite := by
  refine (isCompact_iff_finite.mp (isCompact_closedBall (0 : G) (2 * R))).subset ?_
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonempty]
  intro i
  rw [← Int.norm_cast_real, Real.norm_eq_abs]
  exact (abs_coord_le v i).trans (mul_le_mul_of_nonneg_left hv (by norm_num))

theorem shell_finite (j : ℕ) : {v : G | ‖embed v‖ ^ 2 = (j : ℝ)}.Finite := by
  refine (embed_ball_finite (Real.sqrt j)).subset ?_
  intro v hv
  exact Real.le_sqrt_of_sq_le (le_of_eq hv)

theorem mem_shell {v : G} {j : ℕ} : v ∈ shell j ↔ ‖embed v‖ ^ 2 = (j : ℝ) := by
  rw [shell, Finset.mem_filter]
  refine ⟨And.right, fun hv => ⟨?_, hv⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  have h : ‖embed v‖ ≤ (j : ℝ) + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hi := abs_le.mp ((abs_coord_le v i).trans (mul_le_mul_of_nonneg_left h zero_le_two))
  apply Finset.mem_Icc.mpr
  exact_mod_cast hi

theorem double_not_mem_shell (v : G) {j : ℕ} (hj : 0 < j ∧ j < 8) :
    v + v ∉ shell j := by
  rw [mem_shell, embed_norm_sq_double]
  have hj' : 0 < (j : ℝ) ∧ (j : ℝ) < 8 := by exact_mod_cast hj
  by_cases hv : v = 0
  · simpa [hv] using hj'.1.ne
  · linarith [two_le_embed_norm_sq hv]

/-- Restrict the product of four integer Gaussian sums to the checkerboard. -/
theorem summable_gauss (a : ℝ) (ha : 0 < a) :
    Summable (fun v : G => Real.exp (-a * ‖embed v‖ ^ 2)) := by
  have h₁ : Summable (fun n : ℤ => Real.exp (-a * (n : ℝ) ^ 2)) := by
    simpa only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero, ← mul_assoc, neg_mul,
      mul_div_cancel₀ _ Real.pi_ne_zero] using
      summable_pow_mul_jacobiTheta₂_term_bound 0 (div_pos ha Real.pi_pos) 0
  have h₂ := h₁.mul_of_nonneg h₁ (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have h₄ := h₂.mul_of_nonneg h₂ (fun _ => by dsimp; positivity) (fun _ => by dsimp; positivity)
  let pair : G → (ℤ × ℤ) × (ℤ × ℤ) := fun x => ((x 0, x 1), (x 2, x 3))
  have hp : Function.Injective pair := by
    intro x y h
    simp [pair] at h
    funext i
    fin_cases i <;> simp [h]
  refine (h₄.comp_injective (hp.comp d4Coords_injective)).congr fun v => ?_
  simp only [Function.comp_apply, pair, EuclideanSpace.real_norm_sq_eq, embed_apply,
    Fin.sum_univ_four, ← Real.exp_add]
  congr 1
  ring

/-- A polynomial weight can be absorbed by halving the Gaussian rate. -/
theorem summable_gauss_poly (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Summable (fun v : G => (1 + ‖embed v‖) ^ k * Real.exp (-a * ‖embed v‖ ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun v => ?_)
    ((summable_gauss (a / 2) (half_pos ha)).mul_left (Real.exp ((k : ℝ) ^ 2 / (2 * a))))
  calc
    _ ≤ Real.exp ‖embed v‖ ^ k * Real.exp (-a * ‖embed v‖ ^ 2) := by
      gcongr
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
        ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (a * ‖embed v‖ - (k : ℝ))]

end
end HalfGrid
