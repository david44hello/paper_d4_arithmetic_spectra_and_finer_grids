-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Quantize
public import Periodic.Comparison

@[expose] public section
noncomputable section
namespace Periodic

open MeasureTheory

/-- A discrete supergroup of a full-rank period lattice has covolume
equal to the period cell volume divided by the relative index. -/
theorem relIndex_mul_covolume (b : Frame) {H : AddSubgroup E4}
    [hd : DiscreteTopology H]
    (h : (Submodule.span ℤ (Set.range b)).toAddSubgroup ≤ H) :
    ((Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex H : ℝ) *
      ZLattice.covolume H.toIntSubmodule = cellVol b := by
  letI : DiscreteTopology H.toIntSubmodule := hd
  letI : IsZLattice ℝ H.toIntSubmodule := ⟨by
    apply top_unique
    rw [← ZSpan.span_top b]
    exact Submodule.span_mono (fun _ hx => h hx)⟩
  have hv : ZLattice.covolume (Submodule.span ℤ (Set.range b)) = cellVol b :=
    ZLattice.covolume_eq_measure_fundamentalDomain
      (Submodule.span ℤ (Set.range b)) volume
      (ZSpan.isAddFundamentalDomain b volume)
  have hi := ZLattice.covolume_div_covolume_eq_relIndex'
    (Submodule.span ℤ (Set.range b)) H.toIntSubmodule (fun _ hx => h hx)
  rw [hv, AddSubgroup.toIntSubmodule_toAddSubgroup] at hi
  exact ((div_eq_iff (ZLattice.covolume_ne_zero H.toIntSubmodule volume)).mp hi).symm

/-- The quotient is finite because an infinite quotient would have
natural cardinal zero, contradicting positivity of the cell volume. -/
theorem Cell.quotient_covolume (X : Cell) {H : AddSubgroup E4}
    [DiscreteTopology H] (hK : X.K ≤ H) :
    Finite (H ⧸ X.K.addSubgroupOf H) ∧
    (Nat.card (H ⧸ X.K.addSubgroupOf H) : ℝ) *
      ZLattice.covolume H.toIntSubmodule = cellVol X.b := by
  have hc := relIndex_mul_covolume X.b (H := H) hK
  change (Nat.card (H ⧸ X.K.addSubgroupOf H) : ℝ) *
    ZLattice.covolume H.toIntSubmodule = cellVol X.b at hc
  refine ⟨Nat.finite_of_card_ne_zero ?_, hc⟩
  intro he
  rw [he, Nat.cast_zero, zero_mul] at hc
  exact (cellVol_pos X.b).ne hc

/-- The dual checkerboard in the original coordinates. -/
def rotatedP (L : Rotation) : AddSubgroup E4 :=
  have hz : InP 0 := Or.inl fun i => ⟨0, by simp⟩
  { carrier := {x | InP (L x)}
    zero_mem' := by
      change InP (L 0)
      rwa [map_zero]
    add_mem' := by
      intro x y hx hy
      change InP (L x) at hx
      change InP (L y) at hy
      change InP (L (x + y))
      rw [map_add]
      simpa only [zero_sub, sub_neg_eq_add] using hx.sub (hz.sub hy)
    neg_mem' := by
      intro x hx
      change InP (L x) at hx
      change InP (L (-x))
      rw [map_neg, ← zero_sub]
      exact hz.sub hx }

@[simp] theorem mem_rotatedP (L : Rotation) (x : E4) :
    x ∈ rotatedP L ↔ InP (L x) := Iff.rfl

/-- The rotated integer lattice has index two in the rotated dual
checkerboard. Its orthonormal fundamental cell has volume one. -/
theorem rotatedP_lattice (L : Rotation) :
    DiscreteTopology (rotatedP L) ∧
    ZLattice.covolume (rotatedP L).toIntSubmodule = 1 / 2 := by
  let e : OrthonormalBasis (Fin 4) ℝ E4 := ⟨L⟩
  let A := (Submodule.span ℤ (Set.range e.toBasis)).toAddSubgroup
  have hA (x : E4) : x ∈ A ↔ ∀ i, ∃ n : ℤ, L x i = n := by
    change x ∈ Submodule.span ℤ (Set.range e.toBasis) ↔ _
    rw [Module.Basis.mem_span_iff_repr_mem]
    refine forall_congr' fun i => ?_
    rw [OrthonormalBasis.coe_toBasis_repr_apply]
    change (∃ n : ℤ, (n : ℝ) = L x i) ↔ _
    exact exists_congr fun _ => eq_comm
  have hle : A ≤ rotatedP L := by
    intro x hx
    exact Or.inl ((hA x).mp hx)
  have hi : A.relIndex (rotatedP L) = 2 := by
    let a : E4 := L.symm (WithLp.toLp 2 (fun _ : Fin 4 => (1 : ℝ) / 2))
    have ha (i : Fin 4) : L a i = 1 / 2 := by
      simp only [a, LinearIsometryEquiv.apply_symm_apply, PiLp.toLp_apply]
    refine AddSubgroup.relIndex_eq_two_iff_exists_notMem_and.mpr ⟨a, ?_, ?_, ?_⟩
    · change InP (L a)
      exact Or.inr fun i => ⟨0, by rw [ha, Int.cast_zero, zero_add]⟩
    · intro h
      obtain ⟨n, hn⟩ := (hA a).mp h 0
      rw [ha] at hn
      have he : 2 * n = 1 := by
        exact_mod_cast (show (2 : ℝ) * n = 1 by linarith only [hn])
      omega
    · intro x hx
      change InP (L x) at hx
      rcases hx with hx | hx
      · exact Or.inr ((hA x).mpr hx)
      · left
        apply (hA _).mpr
        intro i
        obtain ⟨n, hn⟩ := hx i
        refine ⟨n + 1, ?_⟩
        rw [map_add, PiLp.add_apply, hn, ha, Int.cast_add, Int.cast_one]
        ring
  haveI : A.IsFiniteRelIndex (rotatedP L) := ⟨by rw [hi]; norm_num⟩
  haveI hd : DiscreteTopology (rotatedP L) :=
    (AddSubgroup.discreteTopology_iff_of_isFiniteRelIndex hle).mp
      (by unfold A; infer_instance)
  have hv : volume (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume)]
    exact e.volume_parallelepiped
  have hc : (A.relIndex (rotatedP L) : ℝ) *
      ZLattice.covolume (rotatedP L).toIntSubmodule = cellVol e.toBasis :=
    relIndex_mul_covolume e.toBasis (H := rotatedP L) hle
  rw [hi, cellVol, hv, ENNReal.toReal_one] at hc
  norm_num at hc
  exact ⟨hd, by linarith only [hc]⟩

/-- At density one half, inclusion of the rotated periods in P gives 4m classes. -/
theorem Cell.rotatedP_quotient (X : Cell) (L : Rotation) (hX : X.Half)
    (hK : X.K ≤ rotatedP L) :
    Finite (rotatedP L ⧸ X.K.addSubgroupOf (rotatedP L)) ∧
    Nat.card (rotatedP L ⧸ X.K.addSubgroupOf (rotatedP L)) = 4 * X.m := by
  obtain ⟨hd, hv⟩ := rotatedP_lattice L
  letI : DiscreteTopology (rotatedP L) := hd
  obtain ⟨hf, hc⟩ := X.quotient_covolume hK
  refine ⟨hf, ?_⟩
  unfold Cell.Half at hX
  rw [hv, hX] at hc
  apply Nat.cast_injective (R := ℝ)
  push_cast
  linarith only [hc]

end Periodic

end
