-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Quantize
public import Periodic.Budget

@[expose] public section
noncomputable section
namespace Periodic
open scoped Classical RealInnerProductSpace

namespace Cell

private theorem selected_large (X : Cell) (W : X.Budget) (hd : X.d ≤ 1 / 10^10) :
    0.995 ≤ X.fraction (X.selected W) :=
  le_trans (by norm_num) (X.selected_fraction W hd)

private theorem selected_four (X : Cell) (W : X.Budget) (hd : X.d ≤ 1 / 10^10)
    {p q a : E4} (hp : p ∈ X.slice (X.selected W))
    (hq : q ∈ X.slice (X.selected W)) (ha : a ∈ X.K) :
    ∃ z, Absolute eta p z ∧ Absolute eta q z ∧
      Absolute eta (p+a) z ∧ Absolute eta (q+a) z := by
  rcases eq_or_ne a 0 with rfl | _
  · obtain ⟨z, _, h₁, h₂⟩ := X.together W (X.selected_large W hd) hp hq
    simp only [add_zero]
    exact ⟨z, h₁, h₂, h₁, h₂⟩
  obtain ⟨i, hi, u, rfl⟩ := X.pt_of_slice hp
  obtain ⟨j, hj, v, rfl⟩ := X.pt_of_slice hq
  obtain ⟨s, rfl⟩ := (mem_span_iff_per X.b a).mp ha
  by_contra hn
  have hc := W.cover (ι := Fin 4) ![i,j,i,j] ![u,v,u+s,v+s] Finset.univ (by
    intro k _ l
    by_contra! hall
    refine hn ⟨X.pt k l, hall 0, hall 1, ?_, ?_⟩
    · rw [pt, add_assoc, ← per_add]
      exact hall 2
    · rw [pt, add_assoc, ← per_add]
      exact hall 3)
  have hm : (X.m : ℝ) ≠ 0 := by exact_mod_cast X.pos.ne'
  rw [fraction, Finset.card_univ, Fintype.card_fin, div_self hm,
    Fin.sum_univ_four] at hc
  change (1 : ℝ) ≤ W.cost i + W.cost j + W.cost i + W.cost j at hc
  linarith only [hc, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]

private theorem shifted_test {p z a : E4} (h : Absolute eta p z)
    (ha : Absolute eta (p+a) z) :
    Near (2*eta) (dot2 (p-z) a + ‖a‖^2) := by
  have ht := Near.sub ha h
  rw [add_sub_right_comm, norm_add_sq_real, add_assoc, add_sub_cancel_left] at ht
  rw [two_mul]
  exact ht

theorem selected_dual (X : Cell) (W : X.Budget) (hd : X.d ≤ 1 / 10^10) :
    ∀ v ∈ diffSet (X.slice (X.selected W)), ∀ w ∈ X.K, Whole (dot2 v w) := by
  rintro _ ⟨p, hp, q, hq, rfl⟩ w hw
  refine exists_int_of_near_nat_mul (t := 2*eta + 2*eta) ?_ (by norm_num [eta])
  intro n
  obtain ⟨z, h₁, h₂, h₃, h₄⟩ :=
    X.selected_four W hd hp hq (X.K.nsmul_mem hw n)
  convert (shifted_test h₁ h₃).sub (shifted_test h₂ h₄) using 1
  simp only [dot2, ← Nat.cast_smul_eq_nsmul ℝ, inner_smul_right, inner_sub_left]
  ring

theorem selected_integral (X : Cell) (W : X.Budget) (hd : X.d ≤ 1 / 10^10) :
    X.Integral := by
  have hf := X.selected_large W hd
  obtain ⟨p, hp⟩ := X.slice_nonempty hf
  have dual := X.selected_dual W hd
  intro w hw
  have hpw := X.slice_add hp hw
  obtain ⟨z, hz, h₁, h₂⟩ := X.together W hf hp hpw
  have hn : Near (2*eta) (‖w‖^2) := by
    apply (shifted_test h₁ h₂).congr
    rw [add_sub_cancel_right]
    exact dual _ (diff_mem hp hz) w hw
  have htwice := dual _ (diff_mem hpw hp) w hw
  rw [add_sub_cancel_left, dot2, real_inner_self_eq_norm_sq] at htwice
  obtain ⟨m, hm⟩ := htwice
  obtain ⟨k, hk⟩ := hn
  have ha : |(m : ℝ) - ((2*k : ℤ) : ℝ)| < 1 := by
    push_cast
    rw [← hm, ← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left hk (abs_nonneg (2 : ℝ))).trans_lt
      (by norm_num [eta])
  have hi : |m - 2*k| < (1 : ℤ) := by exact_mod_cast ha
  rw [abs_lt] at hi
  rw [show m = 2*k by omega] at hm
  push_cast at hm
  exact ⟨k, by linarith only [hm]⟩

end Cell
end Periodic

end
