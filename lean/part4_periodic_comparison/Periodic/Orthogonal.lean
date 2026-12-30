-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.Modes

@[expose] public section
noncomputable section
namespace Periodic
open scoped Classical RealInnerProductSpace

namespace Cell
variable (X : Cell) (H : AddSubgroup X.Torus) [Fintype H]

theorem sum_wave {z : E4} (hz : X.Polar z) :
    (∑ h : H, (X.wave h.val z).re) =
      if (∀ v : E4, X.proj v ∈ H → Whole (dot2 v z))
      then (Fintype.card H : ℝ) else 0 := by
  have hone (v : E4) : X.wave (X.proj v) z = 1 ↔ Whole (dot2 v z) := by
    rw [X.wave_lift hz, Complex.exp_eq_one_iff, Whole]
    refine exists_congr fun n => ?_
    constructor
    · intro hn
      apply mul_left_cancel₀ Real.two_pi_pos.ne'
      apply Complex.ofReal_inj.mp
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hn]
      push_cast
      ring
    · intro hn
      rw [hn]
      push_cast
      ring
  by_cases h : ∀ v : E4, X.proj v ∈ H → Whole (dot2 v z)
  · rw [ite_eq_left h]
    have h1 (a : H) : X.wave a.val z = 1 := by
      rw [← X.proj_out a.val, hone]
      exact h _ (by rw [X.proj_out]; exact a.property)
    simp [h1]
  · rw [ite_eq_right h, ← Complex.re_sum]
    suffices hs : (∑ a : H, X.wave a.val z) = 0 by
      rw [hs, Complex.zero_re]
    by_contra hs
    apply h
    intro v hv
    apply (hone v).mp
    apply mul_left_cancel₀ hs
    rw [mul_one, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.addRight (⟨X.proj v, hv⟩ : H)) _ _
      fun a => ?_
    change X.wave a.val z * X.wave (X.proj v) z =
      X.wave (a.val + X.proj v) z
    rw [← X.proj_out a.val, ← map_add]
    simp only [X.wave_lift hz, dot2, inner_add_left, mul_add,
      Complex.ofReal_add, add_mul, Complex.exp_add]

theorem sum_power {T : Finset (Fin X.m)} (hp : X.PolarSlice T) :
    (∑ h : H, X.power T h.val) =
      (Fintype.card H : ℝ) * ∑ i ∈ T, ∑ j ∈ T,
        if (∀ v : E4, X.proj v ∈ H → Whole (dot2 v (X.rep i - X.rep j)))
        then (1 : ℝ) else 0 := by
  unfold power
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [X.sum_wave H (hp _ (diff_mem (X.member hi) (X.member hj))),
    mul_ite, mul_one, mul_zero]

end Cell
end Periodic
