-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.CubeData

@[expose] public section
noncomputable section
namespace Periodic

open MeasureTheory
open scoped Classical ENNReal

namespace Cell

/-- Unfold the integral of a translated indicator over a fundamental domain. -/
private theorem sum_vadd_preimages {G : AddSubgroup E4} [Countable G]
    {D B : Set E4} (hD : IsAddFundamentalDomain G D volume)
    (hB : MeasurableSet B) :
    (∑' v : G, (volume.restrict D) ((fun s : E4 => v +ᵥ s) ⁻¹' B)) =
      volume B := by
  rw [← lintegral_indicator_one hB, hD.lintegral_eq_tsum'']
  refine tsum_congr fun v => ?_
  have hv : MeasurableSet ((fun s : E4 => v +ᵥ s) ⁻¹' B) :=
    hB.preimage (measurable_const_vadd v)
  simpa only [← Set.indicator_comp_right (fun s : E4 => v +ᵥ s), Pi.one_comp]
    using (lintegral_indicator_one (μ := volume.restrict D) hv).symm

/-- The probability of seeing a marked occurrence is at most the expected
number of occurrences from the supporting representative indices. -/
theorem shiftProb_occ_le (X : Cell) (L₀ : ℝ) (S : Finset (Fin X.m))
    (P : X.Occ → Prop) (hP : ∀ o, P o → o.1 ∈ S) :
    X.shiftProb (fun s => ∃ o : X.Occ,
      X.shifted s o ∈ eventBall L₀ ∧ P o) ≤
      (S.card : ℝ) * volume.real (eventBall L₀) / cellVol X.b := by
  let A := {s : E4 | ∃ o : X.Occ, X.shifted s o ∈ eventBall L₀ ∧ P o}
  have hB : MeasurableSet (eventBall L₀) := measurableSet_closedBall
  have hA : MeasurableSet A := by
    simp only [A, Set.ofPred_exists, Set.ofPred_and]
    refine MeasurableSet.iUnion fun o => ?_
    exact ((measurable_const_add (X.posAt o)) hB).inter
      (MeasurableSet.const (P o))
  letI : Countable X.K :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range X.b)))
  let D := ZSpan.fundamentalDomain X.b
  let μ := volume.restrict D
  have hD : IsAddFundamentalDomain X.K D volume :=
    ZSpan.isAddFundamentalDomain' X.b volume
  let B (i : Fin X.m) := (fun s => X.rep i + s) ⁻¹' eventBall L₀
  let U (i : Fin X.m) (v : X.K) := (fun s : E4 => v +ᵥ s) ⁻¹' B i
  have hsum (i : Fin X.m) :
      (∑' v : X.K, μ (U i v)) = volume (eventBall L₀) := by
    have hi : MeasurableSet (B i) := (measurable_const_add (X.rep i)) hB
    exact (sum_vadd_preimages hD hi).trans
      (measure_preimage_add volume (X.rep i) (eventBall L₀))
  have hcover : A ⊆ ⋃ i ∈ S, ⋃ v : X.K, U i v := by
    rintro s ⟨⟨i,k⟩, hs, hp⟩
    refine Set.mem_iUnion₂.mpr ⟨i, hP (i,k) hp,
      Set.mem_iUnion.mpr ⟨⟨per X.b k, X.per_mem k⟩, ?_⟩⟩
    change X.rep i + (per X.b k + s) ∈ eventBall L₀
    rw [← add_assoc]
    exact hs
  have hvol : μ A ≤ (S.card : ℝ≥0∞) * volume (eventBall L₀) := by
    calc
      μ A ≤ μ (⋃ i ∈ S, ⋃ v : X.K, U i v) := measure_mono hcover
      _ ≤ ∑ i ∈ S, μ (⋃ v : X.K, U i v) :=
        measure_biUnion_finset_le S _
      _ ≤ ∑ _i ∈ S, volume (eventBall L₀) :=
        Finset.sum_le_sum fun i _ =>
          (measure_iUnion_le (μ := μ) (U i)).trans_eq (hsum i)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hfin : volume (eventBall L₀) ≠ ∞ := measure_closedBall_lt_top.ne
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top S.card) hfin) hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hr
  change (∫ s, if s ∈ A then (1 : ℝ) else 0 ∂μ) / cellVol X.b ≤ _
  have he : (fun s => if s ∈ A then (1 : ℝ) else 0) =
      A.indicator (1 : E4 → ℝ) := by
    funext s
    by_cases hs : s ∈ A <;> simp [hs]
  rw [he, integral_indicator_one hA]
  exact div_le_div_of_nonneg_right hr (cellVol_pos X.b).le

/-- The excluded list is counted with its original multiplicities. -/
theorem excluded_bound (X : Cell) (L₀ : ℝ) (T : Finset (Fin X.m)) :
    X.shiftProb (fun s => ∃ o : X.Occ,
      X.shifted s o ∈ eventBall L₀ ∧ o.1 ∉ T) ≤
      ((Tᶜ).card : ℝ) * volume.real (eventBall L₀) / cellVol X.b :=
  X.shiftProb_occ_le L₀ Tᶜ (fun o => o.1 ∉ T)
    (fun _ ho => Finset.mem_compl.mpr ho)

/-- All period translates of retained representatives lie on the recovered grid. -/
theorem prOffGrid_le_excluded (X : Cell) (L₀ : ℝ)
    (L : Rotation) (c : E4) (T : Finset (Fin X.m))
    (hK : ∀ v ∈ X.K, InP (L v))
    (hT : ∀ i ∈ T, InP (L (X.rep i - c))) :
    X.prOffGrid L₀ L c ≤
      ((Tᶜ).card : ℝ) * volume.real (eventBall L₀) / cellVol X.b := by
  refine X.shiftProb_occ_le L₀ Tᶜ
    (fun o => ¬ InP (L (X.posAt o - c))) ?_
  rintro ⟨i,k⟩ ho
  refine Finset.mem_compl.mpr fun hi => ho ?_
  change InP (L (X.rep i + per X.b k - c))
  rw [add_sub_right_comm, map_add]
  simpa only [map_neg, sub_neg_eq_add] using
    (hT i hi).sub (hK _ (X.K.neg_mem (X.per_mem k)))

theorem offgrid_bound (X : Cell) (L₀ : ℝ) (hh : X.Half)
    (h : X.Retained (1 - 250 * X.d)) :
    ∃ (L : Rotation) (c : E4), X.prOffGrid L₀ L c ≤
      (125 * volume.real (eventBall L₀)) * X.d := by
  obtain ⟨L, c, T, hK, hT, hsize⟩ := h
  refine ⟨L, c, (X.prOffGrid_le_excluded L₀ L c T hK hT).trans ?_⟩
  have hsum : ((Tᶜ).card : ℝ) + (T.card : ℝ) = (X.m : ℝ) := by
    rw [← Nat.cast_add, Finset.card_compl_add_card, Fintype.card_fin]
  have hcard : ((Tᶜ).card : ℝ) ≤ 125 * X.d * cellVol X.b := by
    unfold Half at hh
    rw [hh]
    linarith only [hsize, hsum]
  rw [div_le_iff₀ (cellVol_pos X.b)]
  calc
    _ ≤ (125 * X.d * cellVol X.b) * volume.real (eventBall L₀) :=
      mul_le_mul_of_nonneg_right hcard measureReal_nonneg
    _ = _ := by ring

end Cell
end Periodic
end
