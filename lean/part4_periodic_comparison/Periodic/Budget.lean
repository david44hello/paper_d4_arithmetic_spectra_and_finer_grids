-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Geometry
public import Periodic.Markov
public import Periodic.Conditional

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

namespace Cell
variable (X : Cell)

/-- The row cost controls *any* finite collection of fixed translates.
The exceptional columns are counted among all representatives. -/
structure Budget where
  cost : Fin X.m → ℝ
  nn : ∀ i, 0 ≤ cost i
  mean : rowMean cost = X.d
  cover : ∀ {ι : Type} [Fintype ι] (I : ι → Fin X.m) (u : ι → Index)
    (B : Finset (Fin X.m)),
    (∀ j ∈ B, ∀ v : Index, ∃ t, ¬ Absolute eta (X.pt (I t) (u t)) (X.pt j v)) →
    X.fraction B ≤ ∑ t, cost (I t)

def selected (W : X.Budget) : Finset (Fin X.m) :=
  Finset.univ.filter fun i => W.cost i ≤ 1 / 10^7

def recovered (W : X.Budget) : Finset (Fin X.m) :=
  Finset.univ.filter fun i => W.cost i ≤ 0.004

theorem selected_fraction (W : X.Budget) (hd : X.d ≤ 1 / 10^10) :
    0.999 ≤ X.fraction (X.selected W) := by
  letI : Nonempty (Fin X.m) := ⟨⟨0,X.pos⟩⟩
  simpa only [Fintype.card_fin, fraction, selected] using row_small_count W.nn W.mean hd

theorem recovered_fraction (W : X.Budget) :
    1 - 250 * X.d ≤ X.fraction (X.recovered W) := by
  letI : Nonempty (Fin X.m) := ⟨⟨0,X.pos⟩⟩
  simpa only [Fintype.card_fin, fraction, recovered] using (row_recovery_count W.nn W.mean).1

theorem pt_of_slice {T : Finset (Fin X.m)} {x : E4} (hx : x ∈ X.slice T) :
    ∃ i ∈ T, ∃ u : Index, x = X.pt i u := by
  obtain ⟨i,hi,hx⟩ := hx
  obtain ⟨u,he⟩ := (mem_span_iff_per X.b _).mp hx
  exact ⟨i,hi,u,by rw [pt, ← he]; abel⟩

theorem together (W : X.Budget) {Z : Finset (Fin X.m)} (hz : 0.995 ≤ X.fraction Z)
    {x y : E4} (hx : x ∈ X.slice (X.selected W)) (hy : y ∈ X.slice (X.selected W)) :
    ∃ z ∈ X.slice Z, Absolute eta x z ∧ Absolute eta y z := by
  obtain ⟨i,hi,u,rfl⟩ := X.pt_of_slice hx
  obtain ⟨j,hj,v,rfl⟩ := X.pt_of_slice hy
  by_contra hn
  have h := W.cover (ι := Fin 2) ![i,j] ![u,v] Z (by
    intro l hl k
    have hk : X.pt l k ∈ X.slice Z := X.slice_add (X.member hl) (X.per_mem k)
    by_cases h₁ : Absolute eta (X.pt i u) (X.pt l k)
    · exact ⟨1, fun h₂ => hn ⟨_, hk,h₁,h₂⟩⟩
    · exact ⟨0,h₁⟩)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  linarith [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]

end Cell
end Periodic
