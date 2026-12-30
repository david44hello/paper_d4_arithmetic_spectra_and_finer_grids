-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Quantize

@[expose] public section
noncomputable section
namespace Periodic

open MeasureTheory
open scoped Classical

namespace Rectangular

def side : Fin 4 → ℝ := ![2, 1, 1, 1]

theorem side_pos (i : Fin 4) : 0 < side i := by
  fin_cases i <;> norm_num [side]

/-- The lattice 2ℤ × ℤ³ with one representative at the origin. -/
def cell : Cell where
  b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.isUnitSMul
    (w := side) (fun i => (side_pos i).ne'.isUnit)
  m := 1
  pos := by decide
  rep := fun _ => 0

theorem cellVol_eq : cellVol cell.b = 2 := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have he : volume (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume)]
    exact e.volume_parallelepiped
  have hd : e.toBasis.det cell.b = 2 := by
    simp only [e, cell, Module.Basis.det_isUnitSMul, Fin.prod_univ_four]
    norm_num [side]
  rw [cellVol, ZSpan.measure_fundamentalDomain cell.b volume e.toBasis,
    he, mul_one, ENNReal.toReal_ofReal (abs_nonneg _), hd]
  norm_num

theorem half : cell.Half := by
  rw [Cell.Half, cellVol_eq]
  norm_num [cell]

theorem per_apply (n : Index) (i : Fin 4) :
    per cell.b n i = side i * (n i : ℝ) := by
  apply (inv_mul_eq_iff_eq_mul₀ (side_pos i).ne').mp
  simpa only [cell, Module.Basis.repr_isUnitSMul, Units.smul_def,
    Units.val_inv_eq_inv_val, IsUnit.unit_spec, smul_eq_mul,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    using per_repr cell.b n i

theorem mem_K_iff (x : E4) :
    x ∈ cell.K ↔ ∃ n : Index, ∀ i, x i = side i * (n i : ℝ) := by
  change x ∈ Submodule.span ℤ (Set.range cell.b) ↔ _
  rw [mem_span_iff_per]
  refine exists_congr fun n => ⟨?_, ?_⟩
  · rintro rfl
    exact per_apply n
  · intro h
    exact PiLp.ext fun i => (h i).trans (per_apply n i).symm

theorem site_iff {x : E4} : cell.Site x ↔ x ∈ cell.K := by
  simp [Cell.Site, cell]

/-- The center of the fundamental box. -/
def center : E4 := WithLp.toLp 2 (fun i => side i * (1 / 2))

theorem norm_center : ‖center‖ = Real.sqrt (7 / 4) := by
  have h : ‖center‖ ^ 2 = 7 / 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    norm_num [center, side]
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- Rounding each coordinate in units of its side length gives the covering bound. -/
theorem covers : cell.Covers (Real.sqrt (7 / 4)) := by
  rw [← norm_center]
  intro x
  let n : Index := fun i => round (x i / side i)
  refine ⟨per cell.b n, cell.per_mem n, norm_le_norm_of_abs_le_abs ?_⟩
  intro i
  change |x i - per cell.b n i| ≤ |side i * (1 / 2)|
  have h : x i - side i * (n i : ℝ) =
      side i * (x i / side i - n i) := by
    rw [mul_sub, mul_div_cancel₀ _ (side_pos i).ne']
  rw [per_apply, h, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub_round (x i / side i)).trans (le_abs_self _)) (abs_nonneg _)

/-- Every lattice point is at least half a box diagonal from the center. -/
theorem center_le (v : E4) (hv : v ∈ cell.K) :
    ‖center‖ ≤ ‖center - v‖ := by
  obtain ⟨n, hn⟩ := (mem_K_iff v).mp hv
  apply norm_le_norm_of_abs_le_abs
  intro i
  change |side i * (1 / 2)| ≤ |side i * (1 / 2) - v i|
  rw [hn i, ← mul_sub, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine le_trans ?_ (round_le (1 / 2 : ℝ) (n i))
  rw [one_div, round_two_inv]
  norm_num

theorem isRadius : cell.IsRadius (Real.sqrt (7 / 4)) := by
  refine ⟨covers, ?_⟩
  intro r hr
  change cell.Covers r at hr
  obtain ⟨v, hv, h⟩ := hr center
  rw [← norm_center]
  exact (center_le v hv).trans h

theorem integral_K : cell.Integral := by
  intro v hv
  obtain ⟨n, hn⟩ := (mem_K_iff v).mp hv
  refine ⟨(2 * n 0) ^ 2 + n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2, ?_⟩
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, hn,
    Int.cast_add, Int.cast_pow, Int.cast_mul]
  norm_num [side]

theorem step (r : ℝ) {θ : ℝ} (hθ : 0 < θ)
    {p y : E4} (hp : cell.Site p) (hy : cell.Site y) :
    cell.Step r θ p y := by
  intro z hz _
  have whole (v : E4) (hv : cell.Site v) : Whole (‖v - y‖ ^ 2) :=
    integral_K _ (cell.K.sub_mem (site_iff.mp hv) (site_iff.mp hy))
  obtain ⟨n, hn⟩ := (whole z hz).sub (whole p hp)
  refine ⟨n, ?_⟩
  rw [hn, sub_self, abs_zero]
  exact hθ.le

theorem rate_eq_zero (r : ℝ) {θ : ℝ} (hθ : 0 < θ) (R : ℝ) :
    cell.rate (cell.Step r θ) R = 0 := by
  have pass (i j : Fin cell.m) (k l : Index) :
      cell.Step r θ (cell.pt i k) (cell.pt j l) :=
    step r hθ (cell.pt_site i k) (cell.pt_site j l)
  simp [Cell.rate, Cell.failures, pass]

theorem defect_eq_zero (r : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    cell.defect (cell.Step r θ) = 0 := by
  have h : cell.rate (cell.Step r θ) = fun _ => 0 :=
    funext (rate_eq_zero r hθ)
  rw [Cell.defect, h, Filter.liminf_const]

/-- A simultaneous witness for the hypotheses of Section 2. -/
theorem section_two_nonempty :
    ∃ (X : Cell) (r θ : ℝ), X.m = 1 ∧ X.Half ∧ X.IsRadius r ∧
      X.Covers r ∧ 0 < θ ∧ θ < 1 / 12 ∧
      X.defect (X.Step r θ) < 1 / 2 := by
  refine ⟨cell, Real.sqrt (7 / 4), 1 / 24, rfl, half, isRadius, covers,
    by norm_num, by norm_num, ?_⟩
  rw [defect_eq_zero _ (by norm_num : (0 : ℝ) < 1 / 24)]
  norm_num

end Rectangular
end Periodic
