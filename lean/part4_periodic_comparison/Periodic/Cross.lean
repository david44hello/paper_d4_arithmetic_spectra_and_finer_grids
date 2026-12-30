-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.FixedCover
public import Periodic.Light
public import Periodic.Displacement
public import Periodic.LargeBall

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

namespace Cloud

theorem cross_for_close (X : Cloud) (hd : X.UniformDensity) (L₀ : ℝ)
    {r : ℝ} (hr : 0 < r)
    (hc : ∀ y z, X.count r y ≤ 2 * X.count r z) (hn : ∀ y, 0 < X.count r y) :
    ∀ᶠ R : ℝ in atTop, ∀ x : E4, ∀ p ∈ X.witnessPairs L₀ R x,
      ∀ q ∈ X.witnessPairs L₀ R x, X.lightPair R x p → X.lightPair R x q →
      ‖X.displacement p - X.displacement q‖ ≤ eta / (2*r) → X.CrossFailure p q := by
  filter_upwards [X.inner_count_two_thirds hd, X.growth_of_density hd 1,
    eventually_ge_atTop (12*r)] with R hinner hN hR
  intro x p hp q hq hp' hq' hdiam
  by_contra hcross
  have hR0 : 0 < R := by linarith
  have hs : ‖X.slope p q‖ * r ≤ eta := by
    rw [slope, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2),
      norm_sub_rev (X.displacement q)]
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*r)).mp hdiam]
  obtain ⟨S,hS,hnS,ht⟩ := X.light_many hp hq hp' hq'
  let f (s : E4) := X.linearTest p s - X.linearTest q s
  have hm (w : E4) (hw : ‖w‖ ≤ R/4) :
      ∃ s t, ‖s-(t+w)‖ < r ∧ Near 0.000004 (f s) ∧ Near 0.000004 (f t) := by
    obtain ⟨i,hi,j,hj,he⟩ := X.nearby_good x R r hR0 hr (by linarith) (hinner x) (hN x)
      hc hn S hS hnS w hw
    exact ⟨_,_,he,ht j hj,ht i hi⟩
  have hb := bound_slope hR0 hr hs f (X.linearTest_sub p q) hm
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by
    have h : 0 < (S.card:ℝ) := lt_of_lt_of_le
      (mul_pos (by norm_num) (Nat.cast_pos.mpr (show 0 < X.count R x from hN x))) hnS
    exact_mod_cast h)
  obtain ⟨hwin,_,_,hfail⟩ := Finset.mem_filter.mp hp
  have hp₁ := (X.mem_window R x p.1).mp (Finset.mem_product.mp hwin).1
  have hi' := (X.mem_window R x i).mp (hS hi)
  have hdist : ‖X.pos p.1 - X.pos i‖ ≤ 2 * R := by
    rw [← dist_eq_norm]
    rw [Metric.mem_ball] at hp₁ hi'
    linarith only [hp₁,hi',dist_triangle_right (X.pos p.1) (X.pos i) x]
  have he := endpoint_near hb hdist f (X.linearTest_sub p q) (ht i hi) (X.cross_near hcross)
  apply hfail
  simpa only [Absolute, f, sub_add_cancel, linearTest, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, norm_sub_rev (X.pos p.2)] using he

end Cloud
end Periodic
