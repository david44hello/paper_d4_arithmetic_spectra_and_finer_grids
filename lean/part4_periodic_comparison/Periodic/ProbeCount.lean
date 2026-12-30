-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.Probes

@[expose] public section
noncomputable section
namespace Periodic

open MeasureTheory
open scoped Classical

namespace Cell

variable (X : Cell) (g : SchwartzMap E4 ℂ)

theorem cubeCost_le {C : ℝ} (hC : 0 < C)
    (hcount : ∀ u, ((X.cubeOcc u).card : ℝ) ^ 2 ≤
      C * (1 + ∫ y in unitCube, X.discrepancyAt g u y))
    (hint : ∀ u, Integrable (fun y : E4 =>
      (1 + ‖y‖)⁻¹ ^ 8 * X.discrepancyAt g u y))
    (ε : ℝ) (u : E4) :
    X.cubeCost ε u ≤ (1 + 3 ^ 8 * C) * (1 + X.probe g u) := by
  let f (y : E4) := (1 + ‖y‖)⁻¹ ^ 8 * X.discrepancyAt g u y
  have hi : Integrable f := hint u
  have hf (y : E4) : 0 ≤ f y := by
    unfold f discrepancyAt
    positivity
  have hd : (∫ y in unitCube, X.discrepancyAt g u y) ≤
      3 ^ 8 * X.probe g u := by
    calc
      _ ≤ ∫ y in unitCube, (3 : ℝ) ^ 8 * f y := by
        refine setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) ?_
          (hi.const_mul _).integrableOn
        intro y hy
        have hw : (1 : ℝ) ≤ 3 * (1 + ‖y‖)⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div (by positivity)]
          linarith only [cube_norm_le hy]
        unfold f
        rw [← mul_assoc, ← mul_pow]
        exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hw)
      _ = 3 ^ 8 * ∫ y in unitCube, f y := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hi (Filter.Eventually.of_forall hf)) (by norm_num)
  have hp := X.probe_nn g u
  unfold cubeCost
  split
  · linarith only [hcount u, mul_le_mul_of_nonneg_left hd hC.le, hC, hp]
  · positivity

private theorem unitCube_measure :
    MeasurableSet unitCube ∧ volume unitCube = 1 := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have he : unitCube = ZSpan.fundamentalDomain e.toBasis := by
    ext x
    simp only [unitCube, Set.mem_ofPred_eq, ZSpan.mem_fundamentalDomain,
      OrthonormalBasis.coe_toBasis_repr_apply, e, EuclideanSpace.basisFun_repr,
      Set.mem_Ico]
  rw [he]
  refine ⟨ZSpan.fundamentalDomain_measurableSet _, ?_⟩
  rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume)]
  exact e.volume_parallelepiped

private theorem cube_sub_norm_le {x y : E4}
    (hx : x ∈ unitCube) (hy : y ∈ unitCube) : ‖x - y‖ ≤ 2 := by
  rw [← norm_abs_eq_norm (x - y)]
  apply cube_norm_le
  intro i
  change 0 ≤ |x i - y i| ∧ |x i - y i| < 1
  refine ⟨abs_nonneg _, abs_lt.mpr ?_⟩
  constructor <;> linarith only [(hx i).1, (hx i).2, (hy i).1, (hy i).2]

/-- The positive probe controls the cube population with multiplicities. -/
theorem cubeOcc_card_sq_le {c : ℝ} (hc : 0 < c)
    (hnn : ∀ z, 0 ≤ (g z).re)
    (hpos : ∀ z : E4, ‖z‖ ≤ 3 → c ≤ (g z).re)
    (hprob : (∫ z, g z) = 1)
    (hrow : ∀ u y : E4, Summable (fun i => g (y - X.shifted u i)))
    (hint : ∀ u, IntegrableOn (X.discrepancyAt g u) unitCube)
    (u : E4) :
    ((X.cubeOcc u).card : ℝ) ^ 2 ≤
      (2 / c ^ 2) * (1 + ∫ y in unitCube, X.discrepancyAt g u y) := by
  have hlow (y : E4) (hy : y ∈ unitCube) :
      (((X.cubeOcc u).card : ℝ) * c) ^ 2 / 2 - 1 ≤
        X.discrepancyAt g u y := by
    let z : ℂ := ∑' i, g (y - X.shifted u i)
    have hs : ((X.cubeOcc u).card : ℝ) * c ≤ z.re := by
      calc
        _ = ∑ _i ∈ X.cubeOcc u, c := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ X.cubeOcc u, (g (y - X.shifted u i)).re := by
          refine Finset.sum_le_sum fun i hi => hpos _ ?_
          exact (cube_sub_norm_le hy ((X.mem_cubeOcc u i).mp hi)).trans
            (by norm_num)
        _ ≤ z.re := sum_le_hasSum _ (fun i _ => hnn _)
          (Complex.hasSum_re (hrow u y).hasSum)
    have hz : ((X.cubeOcc u).card : ℝ) * c ≤ ‖z - 1 / 2‖ + 1 / 2 := by
      have h := Complex.re_le_norm (z - 1 / 2)
      rw [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re] at h
      exact hs.trans (sub_le_iff_le_add.mp h)
    rw [discrepancyAt, hprob, mul_one]
    change _ ≤ ‖z - 1 / 2‖ ^ 2
    linarith only [pow_le_pow_left₀ (by positivity) hz 2,
      sq_nonneg (‖z - 1 / 2‖ - 1 / 2)]
  obtain ⟨hm, hv⟩ := unitCube_measure
  have hi := setIntegral_ge_of_const_le_real (μ := volume) hm
    (by simp [hv]) hlow (hint u)
  rw [measureReal_def, hv, ENNReal.toReal_one, mul_one] at hi
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hc)]
  linarith only [hi]

end Cell
end Periodic
end
