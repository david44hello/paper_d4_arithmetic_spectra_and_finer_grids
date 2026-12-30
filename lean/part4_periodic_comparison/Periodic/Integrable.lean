-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.ProbeInt
public import Periodic.CubeData

@[expose] public section
noncomputable section
namespace Periodic

open MeasureTheory
open scoped Classical

namespace Cell

variable (X : Cell)

private theorem cubeOcc_cover :
    ∃ s : Finset X.Occ, ∀ u ∈ ZSpan.fundamentalDomain X.b, X.cubeOcc u ⊆ s := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp
    (ZSpan.fundamentalDomain_isBounded X.b)
  have h := Set.finite_iUnion fun i : Fin X.m =>
    (finite_near X.b (-X.rep i) (2 + R)).image (fun k => (i,k))
  refine ⟨h.toFinset, ?_⟩
  intro u hu o ho
  have hc := cube_norm_le ((X.mem_cubeOcc u o).mp ho)
  refine h.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨o.1, o.2, ?_, rfl⟩)
  change ‖per X.b o.2 - -X.rep o.1‖ ≤ 2 + R
  rw [sub_neg_eq_add, add_comm (per X.b o.2)]
  exact (norm_le_add_norm_add (X.posAt o) u).trans (add_le_add hc (hR u hu))

private theorem integrable_cube_sum {A : E4 → Prop}
    (hA : MeasurableSet {u | A u}) (w : X.Occ → ℝ)
    (g : ℝ → ℝ) (hg : Continuous g) :
    IntegrableOn (fun u => if A u then g (∑ o ∈ X.cubeOcc u, w o) else 0)
      (ZSpan.fundamentalDomain X.b) := by
  obtain ⟨s, hs⟩ := X.cubeOcc_cover
  have hQ : MeasurableSet unitCube := by
    rw [unitCube, Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    exact (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).measurable
      (show MeasurableSet (Set.Ico (0 : ℝ) 1) from measurableSet_Ico)
  let f (u : E4) := ∑ o ∈ s with o ∈ X.cubeOcc u, w o
  have hf : Measurable f := by
    simp only [f, Finset.sum_filter]
    refine Finset.measurable_fun_sum s fun o _ => ?_
    have hm : MeasurableSet {u | o ∈ X.cubeOcc u} := by
      simp only [mem_cubeOcc]
      exact (measurable_const_add (X.posAt o)) hQ
    exact Measurable.ite hm measurable_const measurable_const
  have hb (u : E4) : ‖f u‖ ≤ ∑ o ∈ s, ‖w o‖ := by
    unfold f
    refine (norm_sum_le _ w).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => norm_nonneg _
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ) (∑ o ∈ s, ‖w o‖)).exists_bound_of_continuousOn
    hg.continuousOn
  have hi : IntegrableOn (fun u => g (f u)) (ZSpan.fundamentalDomain X.b) :=
    IntegrableOn.of_bound (ZSpan.fundamentalDomain_isBounded X.b).measure_lt_top
      (hg.measurable.comp hf).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun u => hC (f u) (mem_closedBall_zero_iff.mpr (hb u)))
  refine (hi.indicator hA).congr_fun ?_ (ZSpan.fundamentalDomain_measurableSet X.b)
  intro u hu
  have he : f u = ∑ o ∈ X.cubeOcc u, w o := by
    unfold f
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hs u hu)]
  by_cases ha : A u <;> simp [Set.indicator, ha, he]

theorem integrable_bad (ε : ℝ) :
    IntegrableOn (fun u =>
      if X.badCube ε u then 1 + ((X.cubeOcc u).card : ℝ) ^ 2 else 0)
      (ZSpan.fundamentalDomain X.b) := by
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
    X.integrable_cube_sum (X.measurableSet_badCube ε) (fun _ => 1)
      (fun x => 1 + x ^ 2) (by fun_prop)

theorem integrable_strain (ε : ℝ) :
    IntegrableOn (fun u =>
      if X.goodCube ε u then ∑ o ∈ X.cubeOcc u, X.strainAt o else 0)
      (ZSpan.fundamentalDomain X.b) :=
  X.integrable_cube_sum (X.measurableSet_goodCube ε) X.strainAt id continuous_id

end Cell
end Periodic
end
