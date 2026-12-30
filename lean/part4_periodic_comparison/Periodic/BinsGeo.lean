-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.Matching
public import Periodic.Bin

@[expose] public section
noncomputable section
namespace Periodic

open Filter
open scoped Classical

theorem exists_displacement_coloring (L₀ r : ℝ) (hL₀ : 0 < L₀) (hr : 0 < r) :
    ∃ (k : ℕ) (color : E4 → Fin k), ∀ u v : E4,
      ‖u‖ ≤ L₀ → ‖v‖ ≤ L₀ → color u = color v → ‖u - v‖ ≤ r := by
  obtain ⟨s, hs, hcover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : E4) L₀).totallyBounded (r / 2) (half_pos hr)
  letI := hs.fintype
  have hnet (u : E4) (hu : ‖u‖ ≤ L₀) :
      ∃ a : ↥s, dist u a.val < r / 2 := by
    obtain ⟨a, ha, hua⟩ := Set.mem_iUnion₂.mp
      (hcover (mem_closedBall_zero_iff.mpr hu))
    exact ⟨⟨a, ha⟩, Metric.mem_ball.mp hua⟩
  obtain ⟨a, _⟩ := hnet 0 (by simpa only [norm_zero] using hL₀.le)
  letI : Nonempty ↥s := ⟨a⟩
  choose! f hf using hnet
  let e := Fintype.equivFin ↥s
  refine ⟨Fintype.card ↥s, fun u => e (f u), ?_⟩
  intro u v hu hv huv
  have h := hf u hu
  rw [show f u = f v from e.injective huv] at h
  rw [← dist_eq_norm]
  exact (dist_triangle_right u v (f v).val).trans
    ((add_le_add h.le (hf v hv).le).trans_eq (add_halves r))

namespace Cloud

private theorem binEnds_disjoint_of_injective {α : Type*} {P : Finset (α × α)}
    (hinj : Function.Injective (fun z : ↥P × Bool => pairEnd z.1.val z.2)) :
    (P : Set (α × α)).PairwiseDisjoint binEnds := by
  have hend {p : α × α} {a : α} (ha : a ∈ binEnds p) :
      ∃ b : Bool, pairEnd p b = a := by
    change a = p.1 ∨ a = p.2 at ha
    exact ha.elim (fun h => ⟨false, h.symm⟩) (fun h => ⟨true, h.symm⟩)
  intro p hp q hq hpq
  refine Set.disjoint_left.mpr ?_
  intro a ha hb
  obtain ⟨i, hi⟩ := hend ha
  obtain ⟨j, hj⟩ := hend hb
  have he : ((⟨p, hp⟩ : ↥P), i) = ((⟨q, hq⟩ : ↥P), j) := by
    apply hinj
    exact hi.trans hj.symm
  exact hpq (congrArg (fun z : ↥P × Bool => z.1.val) he)

theorem bin_from_cross (M : ℕ) (L₀ δ : ℝ) (hL₀ : 0 < L₀) (hδ : 0 < δ) :
    ∃ (c₀ : ℝ) (k : ℕ), 0 < c₀ ∧ ∀ X : Cloud,
      X.UniformDensity →
      (∀ y : E4, X.count (L₀ / 2) y ≤ M) →
      (∀ y : E4, X.LocalFailure L₀ y) →
      (∀ᶠ R : ℝ in atTop, ∀ x : E4,
        ∀ p ∈ X.witnessPairs L₀ R x, ∀ q ∈ X.witnessPairs L₀ R x,
          X.lightPair R x p → X.lightPair R x q →
          ‖(X.pos p.2 - X.pos p.1) - (X.pos q.2 - X.pos q.1)‖ ≤ δ →
          X.CrossFailure p q) →
      X.BinBound c₀ k := by
  obtain ⟨c₀, hc₀, hm⟩ := many_disjoint_pairs M
  obtain ⟨k, color, hcolor⟩ := exists_displacement_coloring L₀ δ hL₀ hδ
  refine ⟨c₀, k, hc₀, ?_⟩
  intro X hd hM hf hcross
  apply X.binBound_of_colorings
  filter_upwards [hm X L₀ hd hM hf, hcross] with R hR hc
  intro x
  obtain ⟨P, hP, hinj, hcard⟩ := hR x
  have hw (p : X.ι × X.ι) (hp : p ∈ P) :
      binEnds p ⊆ (X.window R x : Set X.ι) ∧
        ‖X.pos p.2 - X.pos p.1‖ ≤ L₀ := by
    have h := hP hp
    rw [witnessPairs, Finset.mem_filter, Finset.product_eq_sprod,
      Finset.mem_product] at h
    constructor
    · rw [binEnds, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact h.1
    · rw [norm_sub_rev]
      exact h.2.2.1
  refine ⟨P, fun p hp => (hw p hp).1, binEnds_disjoint_of_injective hinj,
    hcard, fun p => color (X.pos p.val.2 - X.pos p.val.1), ?_⟩
  intro p q _ he
  obtain ⟨hp, hlp⟩ := Finset.mem_filter.mp p.property
  obtain ⟨hq, hlq⟩ := Finset.mem_filter.mp q.property
  exact hc x p.val (hP hp) q.val (hP hq) hlp hlq
    (hcolor _ _ (hw _ hp).2 (hw _ hq).2 he)

end Cloud
end Periodic
end
