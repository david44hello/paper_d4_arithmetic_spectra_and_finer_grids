-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Defect
public import HalfGrid.Windows
public import HalfGrid.Occupations
public import HalfGrid.PairBound
@[expose] public section
namespace HalfGrid
noncomputable section
open Filter
open scoped Topology

theorem kept_in_grid (X : Config) (F : E ≃ₜ E) (b : X.Site → G) (r : ℝ) :
    ∀ i ∈ kept X F b r, b i ∈ W F r :=
  fun _ hi => (Finset.mem_filter.mp hi).2

theorem kept_in_cells (X : Config) (F : E ≃ₜ E) (b : X.Site → G) (r : ℝ) :
    ∀ i ∈ kept X F b r, cellOf (b i) ∈ Ω F r :=
  fun i hi => mem_window_labels.mp (kept_in_grid X F b r i hi)

theorem exit_count {I : Type} (Y : Finset I) (b : I → G) (D : Finset G)
    (hb : ∀ i ∈ Y, b i ∈ window D labels) (v : G) :
    missing D (occ Y b) v =
      ((Y.filter (fun i => b i+v ∉ window D labels)).card : ℝ) +
      ((window D labels).filter (fun x => x+v ∉ window D labels)).card := by
  unfold missing indicator
  simp only [add_mul, one_mul, Finset.sum_add_distrib]
  rw [sum_countR_occ_mul hb (fun x => 1 - ind (window D labels) (x+v))]
  have he (x : G) : 1 - ind (window D labels) (x+v) =
      if x+v ∉ window D labels then 1 else 0 := by
    by_cases hx : x+v ∈ window D labels <;> simp [ind, hx]
  simp_rw [he, ← Finset.sum_filter]
  simp

variable {X : Config} {F : E ≃ₜ E} {b : X.Site → G} {τ : ℝ}

theorem sample_admissible (hτ : τ ≤ 1/100) (hF : Distortion τ F)
    (hV : SetHasDensity (Set.range fun x : G => F ((1 / 2 : ℝ) • embed x)) 8)
    (ha : ∀ i, ‖X.pos i - F ((1 / 2 : ℝ) • embed (b i))‖ ≤ τ)
    (hX : X.HasDensity (1/2)) :
    Admissible (Ω F) (fun r => occ (kept X F b r) b) := by
  constructor
  · filter_upwards [(Ω_card_tendsto_atTop F).eventually (eventually_gt_atTop 0)] with r hr
    exact Nat.cast_pos.mpr hr
  · intro r
    change ((W F r).card : ℝ) = 16 * ((Ω F r).card : ℝ)
    rw [W_card, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
  · intro r x hx
    by_contra hn
    obtain ⟨i, hi, rfl⟩ := occ_ne_zero_iff.mp hn
    exact hx (kept_in_grid X F b r i hi)
  · simp_rw [totalCount_occ]
    exact kept_card_div_Ω hτ hF hV ha hX
  · intro v
    have ht := (kept_boundary_tendsto hτ hF hV ha hX v).add (W_boundary_tendsto hτ hF hV v)
    rw [add_zero] at ht
    refine ht.congr fun r => ?_
    rw [exit_count _ _ _ (kept_in_grid X F b r), add_div]
    rfl

theorem coord_boundary_small (hτ : τ ≤ 1/100) (hF : Distortion τ F)
    (hV : SetHasDensity (Set.range fun x : G => F ((1 / 2 : ℝ) • embed x)) 8) :
    Tendsto (fun r => coordBoundary (Ω F r) / size (Ω F r)) atTop (𝓝 0) := by
  have ht (v : G) : Tendsto (fun r => edgeBoundary (Ω F r) v / size (Ω F r)) atTop (𝓝 0) := by
    have h := (Ω_boundary_tendsto hτ hF hV v).add (Ω_boundary_tendsto hτ hF hV (-v))
    simpa only [edgeBoundary, size, add_div, add_zero] using h
  simp only [coordBoundary, Finset.sum_div]
  simpa using tendsto_finsetSum Finset.univ (fun i _ => ht (Pi.single i 1))

end
end HalfGrid
