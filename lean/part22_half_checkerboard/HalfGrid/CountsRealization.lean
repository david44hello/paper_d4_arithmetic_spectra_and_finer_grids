-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
public import HalfGrid.Occupations
@[expose] public section
namespace HalfGrid

/-- Index the occurrences at each site by the natural numbers below its count. -/
theorem realize_counts (D : Finset G) (n : G → ℕ) (hn : ∀ x ∉ window D labels, n x = 0) :
    ∃ Y : Finset (G × ℕ), (∀ i ∈ Y, cellOf i.1 ∈ D) ∧ occ Y Prod.fst = n := by
  let Y := (window D labels).biUnion fun x => ({x} : Finset G) ×ˢ Finset.range (n x)
  refine ⟨Y, ?_, ?_⟩
  · intro i hi
    obtain ⟨x, hx, hi⟩ := Finset.mem_biUnion.mp hi
    have he : i.1 = x := Finset.mem_singleton.mp (Finset.mem_product.mp hi).1
    rw [he]
    exact mem_window_labels.mp hx
  · funext x
    have h : (Y.filter fun i => i.1 = x) = ({x} : Finset G) ×ˢ Finset.range (n x) := by
      ext ⟨y, k⟩
      simp only [Y, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product,
        Finset.mem_singleton, Finset.mem_range]
      constructor
      · rintro ⟨⟨z, _, rfl, hk⟩, rfl⟩
        exact ⟨rfl, hk⟩
      · rintro ⟨hy, hk⟩
        subst y
        refine ⟨⟨x, ?_, rfl, hk⟩, rfl⟩
        by_contra hx
        rw [hn x hx] at hk
        exact Nat.not_lt_zero k hk
    rw [occ, h, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_range]

/-- A cell leaving the domain sends its zero-label site out of the window. -/
theorem exit_le_window (D : Finset G) (v : G) :
    ((D.filter fun d => d + v ∉ D).card : ℝ) ≤
      (((window D labels).filter fun x => x + (v + v) ∉ window D labels).card : ℝ) := by
  apply Nat.cast_le.mpr
  refine Finset.card_le_card_of_injOn (fun d => d + d + 0) ?_ ?_
  · intro d hd
    obtain ⟨hd, hv⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rwa [mem_window_labels, cellOf_site d zero_mem_labels]
    · rw [show d + d + 0 + (v + v) = (d + v) + (d + v) + 0 by abel,
        mem_window_labels, cellOf_site (d + v) zero_mem_labels]
      exact hv
  · intro d _ e _ he
    have h := congrArg cellOf he
    rwa [cellOf_site d zero_mem_labels, cellOf_site e zero_mem_labels] at h

end HalfGrid
