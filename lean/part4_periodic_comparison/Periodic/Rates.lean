-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

public import Periodic.Comparison

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

namespace Cell
variable (X : Cell)

/-- A concrete finite group realization of the retained kernel. This is data
to be constructed from the grid, before applying the Fourier inequality. -/
structure FiniteModel (a : ℝ) (T : Finset (Fin X.m)) where
  G : Type
  [group : AddCommGroup G]
  [finite : Fintype G]
  card : Fintype.card G = 4 * X.m
  k : G → ℝ
  n : G → ℕ
  total : ∑ x, (n x : ℝ) = T.card
  row : ∑ x, k x = Q a 0
  lift : ∀ χ : AddChar G ℂ, ∃ ξ, (finiteCharSum k χ).re = Q a ξ
  energy_le : (∑ x, ∑ y, (n x : ℝ) * (n y : ℝ) * k (x-y)) / X.m ≤ 1 + X.energy a

def Periodization : Prop :=
  ∀ a, 0 < a → ∀ (L : Rotation) (c : E4) (T : Finset (Fin X.m)),
    (∀ v ∈ X.K, InP (L v)) → (∀ i ∈ T, InP (L (X.rep i-c))) →
    Nonempty (X.FiniteModel a T)

def Recovery : Prop := X.Charged → X.d ≤ 1 / 10^10 → X.Retained (1 - 250*X.d)
def StepRecovery (r : ℝ) : Prop := X.Charged → X.J r ≤ 0.005 → X.InGrid

theorem retained_energy (hθ : TranslatedTheta) (hperiod : X.Periodization)
    {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hr : X.Retained s) :
    s^2 * thetaD a ≤ 1 + X.energy a := by
  obtain ⟨L,c,T,hK,hT,hsT⟩ := hr
  obtain ⟨F⟩ := hperiod a ha L c T hK hT
  obtain ⟨u,hu,hm,he⟩ := hθ a ha
  let := F.group
  let := F.finite
  let f := (T.card : ℝ) / X.m
  have hM : 0 < (X.m : ℝ) := by exact_mod_cast X.pos
  have hs' : s ≤ f := (le_div_iff₀ hM).mpr hsT
  have hf : f ≤ 1 := by
    rw [show f = _ from rfl, div_le_one hM]
    have hh := Finset.card_le_univ T
    rw [Fintype.card_fin] at hh
    exact_mod_cast hh
  have ht : ∑ x, (F.n x : ℝ) = f * X.m := by
    rw [F.total, show f = (T.card : ℝ) / X.m from rfl, div_mul_cancel₀ _ hM.ne']
  have hQ (χ : AddChar F.G ℂ) : u ≤ (finiteCharSum F.k χ).re := by
    obtain ⟨ξ,hξ⟩ := F.lift χ
    rw [hξ]
    exact hm ξ
  have hq : 0 ≤ thetaD a :=
    add_nonneg zero_le_one (tsum_nonneg fun _ => (Real.exp_pos _).le)
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hs' 2) hq)
  rw [he]
  exact (finiteGaussian_convolution F.k F.n F.card ht hf hu.le F.row hQ).trans F.energy_le

theorem step_comparison {r : ℝ} (hd : X.Half) (hc : CompetitiveCharge)
    (hg : ExactGridComparison) (hs : X.StepRecovery r) (hj : X.J r ≤ 0.005) :
    X.Comparison ∧ X.MixtureComparison := by
  have h : X.Comparison := by
    intro a ha
    by_cases hle : X.energy a ≤ checkerEnergy a
    · exact hg X hd (hs (hc X hd a ha hle) hj) a ha
    · exact ⟨(lt_of_not_ge hle).le, fun he => (hle he.le).elim⟩
  exact ⟨h, X.mixtures h⟩

theorem linear_loss (hd : X.Half) (hc : CompetitiveCharge) (hθ : TranslatedTheta)
    (hperiod : X.Periodization) (hr : X.Recovery) (a : ℝ) (ha : 0 < a) :
    checkerEnergy a - 10^10 * X.d * thetaD a ≤ X.energy a ∧
    (X.d ≤ 1 / 10^10 → checkerEnergy a - 500 * X.d * thetaD a ≤ X.energy a) := by
  have hnn : 0 ≤ X.d := X.defect_nn _
  have hq : 0 ≤ thetaD a :=
    add_nonneg zero_le_one (tsum_nonneg fun _ => (Real.exp_pos _).le)
  have he : thetaD a = 1 + checkerEnergy a := rfl
  have hsmall (h : X.d ≤ 1 / 10^10) :
      checkerEnergy a - 500 * X.d * thetaD a ≤ X.energy a := by
    by_cases hle : X.energy a ≤ checkerEnergy a
    · have hb := X.retained_energy hθ hperiod ha (s := 1 - 250*X.d)
        (by linarith) (hr (hc X hd a ha hle) h)
      linarith only [hb, he, mul_nonneg (sq_nonneg X.d) hq]
    · exact (sub_le_self _ (by positivity)).trans (lt_of_not_ge hle).le
  refine ⟨?_, hsmall⟩
  by_cases h : X.d ≤ 1 / 10^10
  · exact (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (500:ℝ) ≤ 10^10) hnn) hq) _).trans (hsmall h)
  · have hb : 1 ≤ 10^10 * X.d := by linarith
    linarith only [he, mul_le_mul_of_nonneg_right hb hq, X.energy_nn a]

end Cell
end Periodic
