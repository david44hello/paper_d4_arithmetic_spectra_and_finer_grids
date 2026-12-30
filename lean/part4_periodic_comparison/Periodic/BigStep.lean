-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Quantize
public import Periodic.Modes

@[expose] public section
noncomputable section
namespace Periodic

open scoped Classical Pointwise Real RealInnerProductSpace
attribute [local instance 1100] Finset.nsmul

namespace Cell
variable (X : Cell) {r : ℝ}

theorem best_polar (hr : X.Covers r) (hj : X.J r ≤ 0.005) :
    X.PolarSlice X.best := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact (X.best_of_steps hr hj).1 x (X.slice_site hx) y (X.slice_site hy)

private lemma best_sum_near (hr : X.Covers r) (hj : X.J r ≤ 0.005)
    {x y : E4} (hx : X.Site x) (hy : X.Site y)
    (n : ℕ) (u : E4) (hu : X.proj u ∈ n • X.A X.best) :
    Near ((n : ℝ) * 0.000004) (dot2 (x-y) u) := by
  induction n generalizing u with
  | zero =>
    rw [zero_smul] at hu
    have h0 : X.proj u = 0 := Finset.mem_singleton.mp hu
    rw [← map_zero X.proj, X.proj_eq, sub_zero] at h0
    obtain ⟨k, hk⟩ := (X.best_of_steps hr hj).1 x hx y hy u h0
    exact ⟨k, by simp [hk]⟩
  | succ n ih =>
    rw [succ_nsmul] at hu
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp hu
    obtain ⟨v, hv, rfl⟩ := (X.mem_A_iff X.best b).mp hb
    have hu' : X.proj (u-v) ∈ n • X.A X.best := by
      rw [map_sub, ← hab, add_sub_cancel_right]
      exact ha
    rw [Nat.cast_succ, add_mul, one_mul]
    simpa only [dot2, inner_sub_right, mul_sub, sub_add_cancel] using
      (ih (u-v) hu').add (X.best_dot hr hj x hx y hy v hv)

private lemma cos_best {x : ℝ} (hx : Near 0.0012 x) :
    0.9999 ≤ Real.cos (2 * π * x) := by
  obtain ⟨k, hk⟩ := hx
  have ht : |2 * π * (x - k)| ≤ 0.008 := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    refine (mul_le_mul_of_nonneg_left hk Real.two_pi_pos.le).trans ?_
    linarith only [Real.pi_lt_d4]
  have hs := sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
  rw [← Real.cos_sub_int_mul_two_pi (2 * π * x) k,
    mul_comm (k : ℝ) (2 * π), ← mul_sub]
  refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
  linarith only [hs]

theorem power_best (hr : X.Covers r) (hj : X.J r ≤ 0.005) :
    ∀ g ∈ X.ball300 X.best, 0.98 * (X.m : ℝ)^2 ≤ X.power X.best g := by
  suffices bound : ∀ n : ℕ, (n : ℝ)*0.000004 = 0.0012 → ∀ g ∈ n • X.A X.best,
      0.98 * (X.m : ℝ)^2 ≤ X.power X.best g from bound 300 (by norm_num)
  intro n hn' g hg
  have hm : 0 < (X.m : ℝ) := Nat.cast_pos.mpr X.pos
  have hf := (X.best_of_steps hr hj).2.2.1
  rw [fraction, le_div_iff₀ hm] at hf
  calc
    0.98 * (X.m : ℝ)^2 ≤ 0.9999 * (0.995 * (X.m : ℝ))^2 := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    _ ≤ 0.9999 * (X.best.card : ℝ)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hf 2) (by norm_num)
    _ = ∑ _i ∈ X.best, ∑ _j ∈ X.best, (0.9999 : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ X.power X.best g := by
      unfold power
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj' => ?_
      have hz := X.best_polar hr hj _ (diff_mem (X.member hi) (X.member hj'))
      have hn := X.best_sum_near hr hj (X.rep_site i) (X.rep_site j) n g.out
        (by rw [X.proj_out]; exact hg)
      rw [hn'] at hn
      rw [← X.proj_out g, X.wave_lift hz, Complex.exp_ofReal_mul_I_re,
        dot2, real_inner_comm]
      exact cos_best hn

end Cell
end Periodic
