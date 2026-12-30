-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

public import Periodic.Residues
public import Periodic.Dual
public import Periodic.Mixture
public import Periodic.Fourier

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

open MeasureTheory
open scoped ENNReal

namespace Cell
variable (X : Cell)

theorem energy_nn (a : ℝ) : 0 ≤ X.energy a := by
  unfold energy
  refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    tsum_nonneg fun k => ?_) (by positivity)
  split <;> positivity

theorem energy_measurable : Measurable (fun a : {a : ℝ // 0 < a} => X.energy a.val) := by
  unfold energy
  refine Measurable.div_const (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ => Measurable.tsum fun k => ?_) _
  by_cases h : i = j ∧ k = 0 <;> simp only [h, ite_true, ite_false] <;> fun_prop

theorem defect_nn (P : E4 → E4 → Prop) : 0 ≤ X.defect P := by
  refine le_liminf_of_le (isCoboundedUnder_ge_of_le (x := 1) atTop
    (X.rate_le_one P)) (Eventually.of_forall fun R => ?_)
  unfold rate failures
  refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_) (sq_nonneg _)
  split <;> norm_num

theorem J_zero (r : ℝ) (hg : X.InGrid) : X.J r = 0 := by
  obtain ⟨L,c,hL⟩ := hg
  have hh : ∀ x, X.Site x → ∀ y, X.Site y → Whole (‖x-y‖^2) := by
    intro x hx y hy
    have hn := ((hL x hx).sub (hL y hy)).norm_sq_int
    rwa [← map_sub, sub_sub_sub_cancel_right, LinearIsometryEquiv.norm_map] at hn
  have hp (i j : Fin X.m) (k l : Index) :
      X.Step r (eta/2) (X.pt i k) (X.pt j l) := by
    intro z hz _
    obtain ⟨n,hn⟩ := (hh z hz _ (X.pt_site j l)).sub (hh _ (X.pt_site i k) _ (X.pt_site j l))
    exact ⟨n, by rw [hn, sub_self, abs_zero]; unfold eta; positivity⟩
  have he : X.rate (X.Step r (eta/2)) = fun _ => 0 := by
    funext R
    simp [rate, failures, hp]
  unfold J defect
  rw [he, liminf_const]

theorem mixtures (h : X.Comparison) : X.MixtureComparison := by
  intro μ hμ hfin
  apply positive_mixture_transfer (f := fun a => ENNReal.ofReal (X.energy a.val))
    (g := fun a => ENNReal.ofReal (checkerEnergy a.val)) hμ
    X.energy_measurable.ennreal_ofReal.aemeasurable hfin
  · intro a
    exact ENNReal.ofReal_le_ofReal (h a.val a.property).1
  · intro a he
    apply (h a.val a.property).2
    have hg : 0 ≤ checkerEnergy a.val := tsum_nonneg fun _ => (Real.exp_pos _).le
    simpa [ENNReal.toReal_ofReal (X.energy_nn _), ENNReal.toReal_ofReal hg] using
      congrArg ENNReal.toReal he

end Cell
end Periodic
