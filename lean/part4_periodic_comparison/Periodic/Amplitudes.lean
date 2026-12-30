-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Quantize
public import Periodic.Budget
public import Periodic.Average

@[expose] public section
noncomputable section
namespace Periodic

open scoped Classical RealInnerProductSpace

private theorem near_phase_sum {ι : Type} (p q : ι → E4) (y : E4)
    (hp : ∀ i, Absolute eta (p i) y) (hq : ∀ i, Absolute eta (q i) y)
    (s : Finset ι) :
    Near ((s.card : ℝ) * (eta + eta))
      (dot2 (∑ i ∈ s, (p i - q i)) y -
        ∑ i ∈ s, (‖p i‖ ^ 2 - ‖q i‖ ^ 2)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [dot2]⟩
  | @insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi, Nat.cast_succ,
      Finset.sum_insert hi]
    convert (Near.sub (hq i) (hp i)).add ih using 1
    · ring
    · simp only [dot2, inner_add_left, inner_sub_left, norm_sub_sq_real]
      ring

namespace Cell

/-- The amplitude at frequency `2h`, using the cycle convention of `Cell.amplitude`. -/
def doubleAmplitude (X : Cell) (h : E4) : ℂ :=
  phaseAverage (fun i => dot2 h (X.rep i))

theorem doubleAmplitude_norm_sq_gt (X : Cell) (W : X.Budget) {h : E4}
    (p q : Fin 300 → E4)
    (hp : ∀ t, p t ∈ X.slice (X.selected W))
    (hq : ∀ t, q t ∈ X.slice (X.selected W))
    (hh : h = ∑ t : Fin 300, (p t - q t))
    (hK : ∀ w ∈ X.K, Whole (dot2 h w)) :
    0.9997 < ‖X.doubleAmplitude h‖ ^ 2 := by
  letI : Nonempty (Fin X.m) := ⟨⟨0, X.pos⟩⟩
  let r : (Fin 300 ⊕ Fin 300) → E4 := Sum.elim p q
  have hr (s : Fin 300 ⊕ Fin 300) :
      ∃ (i : Fin X.m) (u : Index),
        r s = X.pt i u ∧ W.cost i ≤ 1 / 10 ^ 7 := by
    have hs : r s ∈ X.slice (X.selected W) := by
      cases s with
      | inl t => exact hp t
      | inr t => exact hq t
    obtain ⟨i, hi, u, hu⟩ := X.pt_of_slice hs
    exact ⟨i, u, hu, (Finset.mem_filter.mp hi).2⟩
  choose I u hrow using hr
  let b := ∑ t, (‖p t‖ ^ 2 - ‖q t‖ ^ 2)
  let B := Finset.univ.filter fun j : Fin X.m =>
    ¬ Near 0.0006 (dot2 h (X.rep j) - b)
  refine phaseAverage_norm_sq_gt_of_shift (fun j => dot2 h (X.rep j)) b ?_
  rw [Fintype.card_fin]
  change X.fraction B ≤ 0.00006
  refine (W.cover I u B ?_).trans ?_
  · intro j hj v
    apply not_forall.mp
    intro hall
    have hpass (s : Fin 300 ⊕ Fin 300) : Absolute eta (r s) (X.pt j v) := by
      rw [(hrow s).1]
      exact hall s
    have hs := near_phase_sum p q (X.pt j v)
      (fun t => hpass (.inl t)) (fun t => hpass (.inr t)) Finset.univ
    rw [Finset.card_univ, Fintype.card_fin, ← hh,
      show ((300 : ℕ) : ℝ) * (eta + eta) = 0.0006 by norm_num [eta]] at hs
    apply (Finset.mem_filter.mp hj).2
    apply hs.congr
    simp only [b, pt, dot2, inner_add_right, mul_add,
      sub_sub_sub_cancel_right, add_sub_cancel_left]
    exact hK _ (X.per_mem v)
  · calc
      _ ≤ ∑ _s : Fin 300 ⊕ Fin 300, (1 : ℝ) / 10 ^ 7 :=
        Finset.sum_le_sum fun s _ => (hrow s).2
      _ = 0.00006 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum,
          Fintype.card_fin, nsmul_eq_mul]
        norm_num

end Cell
end Periodic
end
