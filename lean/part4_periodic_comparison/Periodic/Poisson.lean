-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Quantize
public import Periodic.Geometry
public import Periodic.Summable

@[expose] public section
noncomputable section
namespace Periodic
open scoped RealInnerProductSpace

namespace Cell

variable (X : Cell) {G : Type*}

/-- Gaussian kernel summed over all period shifts. -/
def periodizedGaussian (a : ℝ) (t : G → E4) (g : G) : ℝ :=
  ∑' n : Index, Real.exp (-a * ‖t g - per X.b n‖ ^ 2)

variable [AddCommGroup G] [Fintype G] {a : ℝ} {L : Rotation} {t : G → E4}
  (e : (G × Index) ≃ {v : E4 // InP v})
  (he : ∀ g n, (e (g, n)).val = L (t g - per X.b n))

include he

theorem periodizedGaussian_lift (ha : 0 < a) (χ : AddChar G ℂ) (ξ : E4)
    (hχ : ∀ g n, (χ g).re = Real.cos (2 * Real.pi * ⟪(e (g, n)).val, ξ⟫)) :
    (finiteCharSum (X.periodizedGaussian a t) χ).re = Q a ξ := by
  let f : G × Index → ℝ := fun p =>
    Real.exp (-a * ‖t p.1 - per X.b p.2‖ ^ 2) * (χ p.1).re
  have hf (g : G) : Summable (fun n : Index => f (g, n)) :=
    (gaussian_summable X.b (t g) ha).mul_right (χ g).re
  have hs : Summable f := by
    rw [← summable_abs_iff, summable_prod_of_nonneg fun _ => abs_nonneg _]
    exact ⟨fun g => (hf g).abs, .of_finite⟩
  calc
    _ = ∑' p, f p := by
      rw [hs.tsum_prod, tsum_fintype]
      simp only [finiteCharSum, Complex.re_sum, Complex.re_ofReal_mul,
        periodizedGaussian, f, tsum_mul_right]
    _ = Q a ξ := by
      unfold Q
      rw [← e.tsum_eq]
      refine tsum_congr ?_
      rintro ⟨g, n⟩
      simp only [f, hχ g n, he, LinearIsometryEquiv.norm_map]

theorem periodizedGaussian_row (ha : 0 < a) :
    ∑ g, X.periodizedGaussian a t g = Q a 0 := by
  simpa only [finiteCharSum_zero, Complex.ofReal_re] using
    X.periodizedGaussian_lift e he ha 0 0 (by intro g n; simp)

end Cell
end Periodic

end
