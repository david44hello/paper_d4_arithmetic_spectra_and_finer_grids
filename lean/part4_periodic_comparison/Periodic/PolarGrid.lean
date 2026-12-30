-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.Modes

@[expose] public section
noncomputable section
namespace Periodic

open MeasureTheory
open scoped Matrix RealInnerProductSpace

namespace Cell

private def dotForm : LinearMap.BilinForm ℝ E4 := (2 : ℝ) • innerₗ E4

private lemma dotForm_nd : dotForm.Nondegenerate := by
  have hz (x : E4) (h : dotForm x x = 0) : x = 0 := by
    change 2 * ⟪x, x⟫ = 0 at h
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp
      ((mul_eq_zero.mp h).resolve_left two_ne_zero)
  exact ⟨fun x h => hz x (h x), fun x h => hz x (h x)⟩

private lemma whole_iff_mem_one (x : ℝ) :
    Whole x ↔ x ∈ (1 : Submodule ℤ ℝ) := by
  rw [Whole, Submodule.mem_one]
  exact exists_congr fun _ => eq_comm

variable (X : Cell)

private lemma polarGroup_eq_dual :
    X.polarGroup =
      (dotForm.dualSubmodule (Submodule.span ℤ (Set.range X.b))).toAddSubgroup := by
  ext v
  change (∀ w ∈ X.K, Whole (dot2 v w)) ↔
    ∀ w ∈ X.K, dot2 v w ∈ (1 : Submodule ℤ ℝ)
  simp only [whole_iff_mem_one]

lemma K_le_polarGroup (hi : X.Integral) : X.K ≤ X.polarGroup := by
  intro x hx
  change X.Polar x
  intro y hy
  have h := ((hi _ (X.K.add_mem hx hy)).sub (hi y hy)).sub (hi x hx)
  rw [norm_add_sq_real, add_sub_cancel_right, add_sub_cancel_left] at h
  exact h

/-- The annihilator of the projected polar lattice is precisely the period lattice. -/
theorem annihilator (hi : X.Integral) (z : E4) :
    (∀ v : E4, X.proj v ∈ X.ambient → Whole (dot2 v z)) ↔ z ∈ X.K := by
  have hk : X.proj.ker ≤ X.polarGroup := by
    rw [proj, QuotientAddGroup.ker_mk']
    exact X.K_le_polarGroup hi
  change (∀ v ∈ X.ambient.comap X.proj, Whole (dot2 v z)) ↔ z ∈ X.K
  rw [ambient, AddSubgroup.comap_map_eq_self hk, X.polarGroup_eq_dual]
  simp only [whole_iff_mem_one]
  change z ∈ dotForm.flip.dualSubmodule
    (dotForm.dualSubmodule (Submodule.span ℤ (Set.range X.b))) ↔
    z ∈ Submodule.span ℤ (Set.range X.b)
  rw [LinearMap.BilinForm.dualSubmodule_flip_dualSubmodule_of_basis
    dotForm dotForm_nd X.b]

/-- The coordinate matrix in the doubled dual basis is twice the transposed Gram matrix. -/
private lemma dual_det (b : Frame) :
    |(dotForm.dualBasis dotForm_nd b).det b| = 16 * cellVol b ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have he : volume (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume)]
    exact e.volume_parallelepiped
  have hb : cellVol b = |e.toBasis.det b| := by
    rw [cellVol, ZSpan.measure_fundamentalDomain b volume e.toBasis,
      he, mul_one, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hm : (dotForm.dualBasis dotForm_nd b).toMatrix b =
      (2 : ℝ) • (Matrix.gram ℝ b)ᵀ :=
    Matrix.ext fun i j =>
      LinearMap.BilinForm.dualBasis_repr_apply dotForm_nd b (b j) i
  have hc : Matrix.of (fun i j => e.repr (b j) i) = e.toBasis.toMatrix b :=
    Matrix.ext fun i j => (e.coe_toBasis_repr_apply (b j) i).symm
  rw [Module.Basis.det_apply, hm, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_transpose, Matrix.gram_eq_conjTranspose_mul e, hc,
    Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, ← sq,
    abs_mul, abs_sq, hb, sq_abs, Module.Basis.det_apply]
  norm_num

private lemma span_relIndex (b d : Frame)
    (h : Submodule.span ℤ (Set.range b) ≤ Submodule.span ℤ (Set.range d)) :
    ((Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex
      (Submodule.span ℤ (Set.range d)).toAddSubgroup : ℝ) = |d.det b| := by
  have hv (a : Frame) :
      ZLattice.covolume (Submodule.span ℤ (Set.range a)) = cellVol a :=
    ZLattice.covolume_eq_measure_fundamentalDomain
      (Submodule.span ℤ (Set.range a)) volume
      (ZSpan.isAddFundamentalDomain a volume)
  rw [← ZLattice.covolume_div_covolume_eq_relIndex' _ _ h,
    hv b, hv d, div_eq_iff (cellVol_pos d).ne']
  exact ZSpan.measureReal_fundamentalDomain b volume d

theorem card_ambient_real (hi : X.Integral) :
    (Nat.card X.ambient : ℝ) = 16 * cellVol X.b ^ 2 := by
  have h := X.K_le_polarGroup hi
  rw [ambient, ← AddSubgroup.relIndex_ker, proj, QuotientAddGroup.ker_mk']
  rw [K, X.polarGroup_eq_dual,
    LinearMap.BilinForm.dualSubmodule_span_of_basis dotForm dotForm_nd] at h ⊢
  rw [Submodule.toAddSubgroup_le] at h
  exact (span_relIndex _ _ h).trans (dual_det X.b)

theorem finite_ambient (hi : X.Integral) : Finite X.ambient := by
  apply Nat.finite_of_card_ne_zero
  have hp : 0 < (Nat.card X.ambient : ℝ) := by
    rw [X.card_ambient_real hi]
    exact mul_pos (by norm_num) (pow_pos (cellVol_pos X.b) 2)
  exact (Nat.cast_pos.mp hp).ne'

theorem card_ambient (hd : X.Half) (hi : X.Integral) :
    Nat.card X.ambient = 64 * X.m ^ 2 := by
  unfold Half at hd
  apply Nat.cast_injective (R := ℝ)
  rw [X.card_ambient_real hi, hd]
  push_cast
  ring

end Cell
end Periodic

end
