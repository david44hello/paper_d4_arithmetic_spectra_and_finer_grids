-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Modes

@[expose] public section
noncomputable section
namespace Periodic

open scoped Classical ComplexConjugate RealInnerProductSpace

namespace Cell
variable (X : Cell) (T : Finset (Fin X.m))

private lemma norm_sq_sum_exp (x : E4) :
    ‖∑ i ∈ T, Complex.exp
      (Complex.ofReal (2 * Real.pi * dot2 x (X.rep i)) * Complex.I)‖ ^ 2 =
      ∑ i ∈ T, ∑ j ∈ T, (Complex.exp
        (Complex.ofReal (2 * Real.pi * dot2 x (X.rep i - X.rep j)) *
          Complex.I)).re := by
  let z := ∑ i ∈ T, Complex.exp
    (Complex.ofReal (2 * Real.pi * dot2 x (X.rep i)) * Complex.I)
  calc
    _ = (z * conj z).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    _ = _ := by
      simp only [z, map_sum, Finset.sum_mul_sum, Complex.re_sum,
        Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        dot2, inner_sub_right, mul_sub, Real.cos_sub, mul_neg, sub_neg_eq_add]

theorem power_nonneg (g : X.Torus) : 0 ≤ X.power T g := by
  unfold power wave
  rw [← X.norm_sq_sum_exp T g.out]
  exact sq_nonneg _

theorem power_eq_norm_sq (g : X.Torus) (x : E4)
    (hx : X.proj x = g) (hp : X.PolarSlice T) :
    X.power T g = ‖∑ i ∈ T, Complex.exp
      (Complex.ofReal (2 * Real.pi * dot2 x (X.rep i)) * Complex.I)‖ ^ 2 := by
  subst g
  rw [power, X.norm_sq_sum_exp T x]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  exact congrArg Complex.re
    (X.wave_lift (x := x) (hp _ (diff_mem (X.member hi) (X.member hj))))

theorem card_ball300_lt (B : Finset X.Torus) (hB : (B : Set X.Torus) ⊆ X.ambient) (hc : X.Charged)
    [Fintype X.ambient]
    (hs : (Fintype.card X.ambient : ℝ) ≤ 64 * (X.m : ℝ) ^ 2)
    (havg : (∑ g : X.ambient, X.power T g.val) ≤
      (Fintype.card X.ambient : ℝ) * (X.m + (X.collisions.card : ℝ)))
    (hl : ∀ g ∈ B, 0.98 * (X.m : ℝ) ^ 2 ≤ X.power T g) :
    ((B).card : ℝ) < 79 * X.m := by
  have hm : 0 < (X.m : ℝ) := Nat.cast_pos.mpr X.pos
  have hC : X.contacts 0 ≤ 0.2 := by
    unfold Charged at hc
    norm_num at hc ⊢
    linarith only [hc, X.contacts_nonneg 1]
  rw [X.contacts_zero_eq_collisions, div_le_iff₀ hm] at hC
  have hsub : B ⊆
      (Finset.univ : Finset X.ambient).image Subtype.val := by
    intro g hg
    have hg' : g ∈ X.ambient := hB hg
    exact Finset.mem_image.mpr ⟨⟨g, hg'⟩, Finset.mem_univ _, rfl⟩
  have hsum := calc
    (∑ _g ∈ B, 0.98 * (X.m : ℝ) ^ 2)
        ≤ ∑ g ∈ B, X.power T g := Finset.sum_le_sum hl
    _ ≤ ∑ g ∈ (Finset.univ : Finset X.ambient).image Subtype.val,
          X.power T g :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ =>
        X.power_nonneg T g
    _ = ∑ g : X.ambient, X.power T g.val := by
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    _ ≤ (Fintype.card X.ambient : ℝ) * (X.m + (X.collisions.card : ℝ)) :=
      havg
    _ ≤ 64 * (X.m : ℝ) ^ 2 * ((X.m : ℝ) + 0.2 * X.m) :=
      mul_le_mul hs (add_le_add le_rfl hC) (by positivity) (by positivity)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  by_contra! h
  have hlow := mul_le_mul_of_nonneg_right h (sq_nonneg (X.m : ℝ))
  norm_num at hsum
  linarith only [hsum, hlow, pow_pos hm 3]

end Cell
end Periodic

end
