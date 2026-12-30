-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Quantize
public import Periodic.Geometry
public import Periodic.Markov

@[expose] public section
noncomputable section
namespace Periodic
open scoped Classical RealInnerProductSpace

namespace Cell
variable (X : Cell) {r : ℝ}

def best (X : Cell) := Finset.univ.filter (fun i => X.Good eta (X.rep i))

lemma fraction_best : X.fraction X.best = 1 - X.badMass eta := by
  have hm : (X.m : ℝ) ≠ 0 := by exact_mod_cast X.pos.ne'
  have h : X.badMass eta = (∑ _i : Fin X.m, (1 : ℝ) / X.m) -
      ∑ _i ∈ X.best, (1 : ℝ) / X.m := by
    rw [badMass, best, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : X.Good eta (X.rep i) <;> simp [hi]
  simp only [fraction, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_div_assoc, mul_one, div_self hm, sub_sub_cancel]

lemma good_best (hi : X.Integral) (hm : X.Mixed) :
    ∀ x ∈ X.slice X.best, X.Good eta x := by
  rintro x ⟨i, hi', hx⟩ y hy
  rw [best, Finset.mem_filter] at hi'
  have he := X.sq_change hi hm hy (X.rep_site i) X.K.zero_mem hx
  rw [add_zero, show X.rep i + (x - X.rep i) = x by abel] at he
  exact (near_iff (t := eta) he).mpr (hi'.2 y hy)

theorem best_of_steps (hr : X.Covers r) (hj : X.J r ≤ 0.005) :
    X.Mixed ∧ X.Integral ∧ 0.995 ≤ X.fraction X.best ∧
    ∀ x ∈ X.slice X.best, X.Good eta x := by
  obtain ⟨hi, hm, _, _, _, hf⟩ := X.proposition hr (t := eta / 2)
    (by norm_num [eta]) (lt_of_le_of_lt hj (by norm_num))
  rw [show 2 * (eta / 2) = eta by ring] at hf
  refine ⟨hm, hi, ?_, X.good_best hi hm⟩
  rw [X.fraction_best]
  exact (show 0.995 ≤ 1 - X.J r by linarith only [hj]).trans hf

theorem best_dot (hr : X.Covers r) (hj : X.J r ≤ 0.005) :
    ∀ x, X.Site x → ∀ y, X.Site y → ∀ v ∈ diffSet (X.slice X.best),
      Near 0.000004 (dot2 (x-y) v) := by
  obtain ⟨_, _, _, hg⟩ := X.best_of_steps hr hj
  rintro x hx y hy _ ⟨p, hp, q, hq, rfl⟩
  have h := Near.sub (Near.sub (hg q hq x hx) (hg p hp x hx))
    (Near.sub (hg q hq y hy) (hg p hp y hy))
  convert h using 1
  · norm_num [eta]
  · simp only [dot2, inner_sub_left, inner_sub_right, norm_sub_sq_real]
    ring

end Cell
end Periodic
