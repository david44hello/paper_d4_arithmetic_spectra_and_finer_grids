-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.Matching
public import Periodic.Bin

@[expose] public section
noncomputable section
namespace Periodic

open scoped Classical RealInnerProductSpace

namespace Cloud

variable (X : Cloud)

def displacement (p : X.ι × X.ι) : E4 :=
  X.pos p.2 - X.pos p.1

def slope (p q : X.ι × X.ι) : E4 :=
  (2 : ℝ) • (X.displacement q - X.displacement p)

def linearTest (p : X.ι × X.ι) (t : E4) : ℝ :=
  ‖X.pos p.2 - t‖ ^ 2 - ‖X.pos p.1 - t‖ ^ 2

theorem light_many {L₀ R : ℝ} {x : E4} {p q : X.ι × X.ι}
    (_hp : p ∈ X.witnessPairs L₀ R x) (_hq : q ∈ X.witnessPairs L₀ R x)
    (hp : X.lightPair R x p) (hq : X.lightPair R x q) :
    ∃ S ⊆ X.window R x, 0.96 * (X.count R x : ℝ) ≤ (S.card : ℝ) ∧
      ∀ i ∈ S, Near 0.000004
        (X.linearTest p (X.pos i) - X.linearTest q (X.pos i)) := by
  let bad (a : X.ι) := (X.window R x).filter fun i =>
    ¬ Absolute eta (X.pos a) (X.pos i)
  let B (r : X.ι × X.ι) := bad r.1 ∪ bad r.2
  let S := X.window R x \ (B p ∪ B q)
  refine ⟨S, fun _ hi => (Finset.mem_sdiff.mp hi).1, ?_, ?_⟩
  · have hB (r : X.ι × X.ι) (hr : X.lightPair R x r) :
        ((B r).card : ℝ) ≤ (X.count R x : ℝ) / 100 + (X.count R x : ℝ) / 100 := by
      refine le_trans (Nat.cast_le.mpr (Finset.card_union_le (bad r.1) (bad r.2))) ?_
      rw [Nat.cast_add]
      exact add_le_add (hr r.1 (by simp [binEnds])) (hr r.2 (by simp [binEnds]))
    have hcover : X.window R x ⊆ S ∪ (B p ∪ B q) := by
      intro i hi
      apply Finset.mem_union.mpr
      by_cases h : i ∈ B p ∪ B q
      · exact Or.inr h
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hi, h⟩)
    have hN : X.count R x ≤ S.card + ((B p).card + (B q).card) :=
      (Finset.card_le_card hcover).trans
        ((Finset.card_union_le _ _).trans
          (add_le_add le_rfl (Finset.card_union_le _ _)))
    rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_add] at hN
    rw [show (0.96 : ℝ) = 96 / 100 by norm_num]
    linarith only [hN, hB p hp, hB q hq]
  · intro i hi
    obtain ⟨hw, hn⟩ := Finset.mem_sdiff.mp hi
    simp only [B, bad, Finset.mem_union, Finset.mem_filter, hw, true_and,
      not_or, not_not] at hn
    rw [show (0.000004 : ℝ) = (eta + eta) + (eta + eta) by norm_num [eta]]
    exact Near.sub (Near.sub hn.1.2 hn.1.1) (Near.sub hn.2.2 hn.2.1)

theorem linearTest_sub (p q : X.ι × X.ι) (s t : E4) :
    X.linearTest p s - X.linearTest q s -
      (X.linearTest p t - X.linearTest q t) = ⟪X.slope p q, s - t⟫ := by
  simp only [linearTest, slope, displacement, norm_sub_sq_real,
    real_inner_smul_left, inner_sub_left, inner_sub_right]
  ring

theorem cross_near {p q : X.ι × X.ι} (h : ¬ X.CrossFailure p q) :
    Near 0.000002 (X.linearTest q (X.pos p.1)) := by
  have pass (b : X.ι) (hb : b ∈ binEnds q) :
      Absolute eta (X.pos b) (X.pos p.1) := by
    by_contra hf
    exact h ⟨p.1, by simp [binEnds], b, hb, Or.inr hf⟩
  rw [show (0.000002 : ℝ) = eta + eta by norm_num [eta]]
  exact Near.sub (pass q.2 (by simp [binEnds])) (pass q.1 (by simp [binEnds]))

end Cloud
end Periodic
end
