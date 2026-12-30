-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Band
public import Periodic.Local

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

open MeasureTheory
open scoped FourierTransform Real

namespace Cloud

private theorem translated_test (G : SchwartzMap E4 ℂ) (y : E4)
    (hs : ∀ ξ : E4, 1/2 ≤ ‖ξ‖ → 𝓕 G ξ = 0) :
    GapTest (G.compSubConstCLM ℂ y) := by
  apply gapTest_of_vanish (r := 1/2) (by norm_num)
  intro ξ hξ
  have h : 𝓕 (G.compSubConstCLM ℂ y) ξ =
      Complex.exp (Complex.ofReal (-2 * π * ⟪y,ξ⟫) * Complex.I) • 𝓕 G ξ := by
    simp only [SchwartzMap.fourier_coe, Real.fourier_eq']
    rw [← integral_smul, ← integral_add_right_eq_self _ y]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right, inner_add_left,
      add_comm ⟪x,ξ⟫, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add, smul_smul]
  rw [h,hs ξ hξ,smul_zero]

theorem low_pass : LowPass := by
  obtain ⟨g,hn,hp,hs⟩ := exists_spectral_kernel (1/2) (by norm_num)
  refine ⟨fun z => g (-z),by fun_prop,?_,fun z => hn _,?_,?_⟩
  · exact (g.integrable (μ := volume)).comp_neg
  · exact (integral_neg_eq_self (fun z => g z) volume).trans hp
  intro X _ hg y
  let G := g.postcompCLM Complex.ofRealCLM
  have hsum := X.gap_hasSum hg _ (translated_test G y hs)
  simp only [SchwartzMap.compSubConstCLM_apply, G, SchwartzMap.postcompCLM_apply,
    Complex.ofRealCLM_apply, integral_complex_ofReal, integral_sub_right_eq_self, hp,
    Complex.ofReal_one, mul_one] at hsum
  simp only [neg_sub]
  exact Complex.hasSum_ofReal.mp hsum

theorem one_ball (ha : Separation) (hc : GapCompact) (hk : TinyBall) :
    ∃ L : ℝ, 0 < L ∧ Obstruction L := by
  refine obstruction_of_global ha hc hk fun X ht hg =>
    integral_of_gap ha (density_of_filter low_pass) X ht hg
      (X.spectral_exclusion hg spectral_test_input)

/-- Theorem 3, first part, including arbitrary varying ball centers. -/
theorem uniform_obstruction (ha : Separation) (hc : GapCompact) (hk : TinyBall) :
    ∃ c : ℝ, 0 < c ∧
      ∀ X : Cloud, X.TranslationBounded → X.UnitGap → ¬ X.Rigid →
        ∀ center : ℝ → E4, c ≤ X.d center := by
  obtain ⟨L,hL,h⟩ := one_ball ha hc hk
  exact gap_defect (density_of_filter low_pass) hL h

end Cloud
end Periodic
