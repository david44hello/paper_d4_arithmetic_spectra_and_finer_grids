-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.Probes

@[expose] public section
noncomputable section
namespace Periodic

open scoped Classical RealInnerProductSpace

namespace Cell

variable (X : Cell)

theorem finite_dualPeriod (r : ℝ) :
    {v : E4 | X.dualPeriod v ∧ ‖v‖ ≤ r}.Finite := by
  let B : LinearMap.BilinForm ℝ E4 := innerₗ E4
  have hB : B.Nondegenerate :=
    ⟨fun x h => (inner_self_eq_zero (𝕜 := ℝ)).mp (h x),
     fun x h => (inner_self_eq_zero (𝕜 := ℝ)).mp (h x)⟩
  let d := B.dualBasis hB X.b
  refine ((finite_near d 0 r).image (per d)).subset ?_
  rintro v ⟨hv, hr⟩
  have hz (i : Fin 4) : ∃ n : ℤ, d.repr v i = n := by
    have hi : X.b i ∈ Submodule.span ℤ (Set.range X.b) :=
      Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨n, hn⟩ := hv (X.b i) hi
    exact ⟨n, (LinearMap.BilinForm.dualBasis_repr_apply hB X.b v i).trans hn⟩
  choose n hn using hz
  have he : per d n = v := by
    apply d.repr.injective
    exact Finsupp.ext fun i => (per_repr d n i).trans (hn i).symm
  refine ⟨n, ?_, he⟩
  change ‖per d n - 0‖ ≤ r
  rwa [he, sub_zero]

theorem Bstar_finset (r : ℝ) :
    ∃ s : Finset {v : E4 // X.dualPeriod v ∧ v ≠ 0},
      (∀ v, v ∈ s ↔ ‖v.val‖ ≤ r) ∧
      X.Bstar r = ∑ v ∈ s, ‖X.amplitude v.val‖ ^ 2 := by
  let V := {v : E4 | X.dualPeriod v ∧ 0 < ‖v‖ ∧ ‖v‖ ≤ r}
  have hV : V.Finite :=
    (X.finite_dualPeriod r).subset fun _ h => ⟨h.1, h.2.2⟩
  letI : Fintype V := hV.fintype
  let e := Set.embeddingOfSubset V {v : E4 | X.dualPeriod v ∧ v ≠ 0}
    (fun _ h => ⟨h.1, norm_pos_iff.mp h.2.1⟩)
  refine ⟨Finset.univ.map e, ?_, ?_⟩
  · intro v
    rw [Finset.mem_map]
    constructor
    · rintro ⟨w, _, rfl⟩
      exact w.property.2.2
    · intro hv
      exact ⟨⟨v.val, v.property.1, norm_pos_iff.mpr v.property.2, hv⟩,
        Finset.mem_univ _, rfl⟩
  · rw [Finset.sum_map]
    exact tsum_fintype (fun v : V => ‖X.amplitude v.val‖ ^ 2)

theorem Bstar_mono : Monotone X.Bstar := by
  intro r R hr
  obtain ⟨s, hs, h₁⟩ := X.Bstar_finset r
  obtain ⟨t, ht, h₂⟩ := X.Bstar_finset R
  rw [h₁, h₂]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun v hv => (ht v).mpr (((hs v).mp hv).trans hr))
    (fun _ _ _ => sq_nonneg _)

theorem parseval_upper (ĝ : E4 → ℂ) {r M : ℝ}
    (hout : ∀ v, r < ‖v‖ → ĝ v = 0)
    (hM : ∀ v, ‖ĝ v‖ ≤ M) :
    (1 / 4 : ℝ) * (∑' v : {v : E4 // X.dualPeriod v ∧ v ≠ 0},
      ‖ĝ v.val * X.amplitude v.val‖ ^ 2) ≤ M ^ 2 / 4 * X.Bstar r := by
  obtain ⟨s, hs, hB⟩ := X.Bstar_finset r
  rw [show M ^ 2 / 4 = (1 / 4 : ℝ) * M ^ 2 by ring, mul_assoc, hB]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    _ = ∑ v ∈ s, ‖ĝ v.val * X.amplitude v.val‖ ^ 2 := by
      refine tsum_eq_sum fun v hv => ?_
      simp [hout v.val (lt_of_not_ge (mt (hs v).mpr hv))]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hM v.val) 2) (sq_nonneg _)

theorem residual_lower (weight : E4 → ℝ) {r C : ℝ}
    (hw : ∀ v, 0 ≤ weight v)
    (hC : ∀ v, ‖v‖ ≤ r → C ≤ weight v)
    (hsum : Summable (fun v : {v : E4 // X.dualPeriod v ∧ v ≠ 0} =>
      weight v.val * ‖X.amplitude v.val‖ ^ 2)) :
    C * X.Bstar r ≤ ∑' v : {v : E4 // X.dualPeriod v ∧ v ≠ 0},
      weight v.val * ‖X.amplitude v.val‖ ^ 2 := by
  obtain ⟨s, hs, hB⟩ := X.Bstar_finset r
  rw [hB, Finset.mul_sum]
  refine le_trans ?_ (hsum.sum_le_tsum s fun v _ =>
    mul_nonneg (hw v.val) (sq_nonneg _))
  exact Finset.sum_le_sum fun v hv =>
    mul_le_mul_of_nonneg_right (hC v.val ((hs v).mp hv)) (sq_nonneg _)

end Cell
end Periodic
end
