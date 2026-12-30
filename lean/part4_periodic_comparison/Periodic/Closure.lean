-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Quantize
public import Periodic.Coordinates
public import Periodic.Geometry

@[expose] public section
noncomputable section
namespace Periodic

open scoped Classical

lemma IntegralNorms.discrete {H : AddSubgroup E4} (hi : IntegralNorms H) :
    DiscreteTopology H := by
  constructor
  apply bot_unique
  intro s _
  change IsOpen s
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨1, one_pos, ?_⟩
  intro y hy
  change dist y.val x.val < 1 at hy
  rw [dist_eq_norm] at hy
  suffices y = x by rwa [this]
  apply Subtype.ext
  by_contra hne
  obtain ⟨n, hn⟩ := hi _ (H.sub_mem y.property x.property)
  have hp : 0 < ‖y.val - x.val‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hpos : 0 < n := by
    exact_mod_cast (show (0 : ℝ) < n by rw [← hn]; exact pow_pos hp 2)
  have hlt : n < 1 := by
    exact_mod_cast (show (n : ℝ) < 1 by nlinarith [hp, hy, hn])
  omega

namespace Cell

lemma generated_lattice (X : Cell) {T : Finset (Fin X.m)}
    (h : 0.995 ≤ X.fraction T) (hi : IntegralNorms (generated (X.slice T))) :
    X.K ≤ generated (X.slice T) ∧
    DiscreteTopology (generated (X.slice T)) ∧
    Submodule.span ℝ (generated (X.slice T) : Set E4) = ⊤ := by
  obtain ⟨c, hc⟩ := X.slice_nonempty h
  have hk : X.K ≤ generated (X.slice T) := by
    intro v hv
    have hd : v ∈ diffSet (X.slice T) :=
      ⟨c + v, X.slice_add hc hv, c, hc, add_sub_cancel_left c v⟩
    exact AddSubgroup.subset_closure hd
  refine ⟨hk, hi.discrete, ?_⟩
  apply top_unique
  rw [← ZSpan.span_top X.b]
  exact Submodule.span_mono (fun _ hx => hk hx)

lemma generated_residues (X : Cell) {T : Finset (Fin X.m)}
    (h : 0.995 ≤ X.fraction T) :
    ∃ q : Fin X.m → X.Residue (generated (X.slice T)),
      ∀ i ∈ T, ∀ j ∈ T, ∀ z : generated (X.slice T),
        q j - q i = X.project (generated (X.slice T)) z ↔
          X.rep j - X.rep i - z.val ∈ X.K := by
  obtain ⟨c, hc⟩ := X.slice_nonempty h
  let H := generated (X.slice T)
  let p (i : Fin X.m) : H :=
    if hi : i ∈ T then
      ⟨X.rep i - c, AddSubgroup.subset_closure (diff_mem (X.member hi) hc)⟩
    else 0
  have hp (i : Fin X.m) (hi : i ∈ T) : (p i).val = X.rep i - c := by
    simp [p, hi]
  refine ⟨fun i => X.project H (p i), ?_⟩
  intro i hi j hj z
  rw [← map_sub, X.project_eq, AddSubgroup.coe_sub, hp j hj, hp i hi,
    sub_sub_sub_cancel_right]

end Cell
end Periodic
