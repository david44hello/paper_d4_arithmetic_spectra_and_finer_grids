-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic

@[expose] public section
namespace HalfGrid
noncomputable section
open MeasureTheory

theorem sq_nn (f : G → ℝ) : 0 ≤ sq f :=
  finsum_nonneg fun x => sq_nonneg (f x)

theorem collisions_nn (n : G → ℕ) : 0 ≤ collisions n := by
  apply finsum_nonneg
  intro x
  by_cases h : n x = 0
  · simp [h]
  have h1 : (1 : ℝ) ≤ n x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  exact mul_nonneg (by positivity) (sub_nonneg.mpr h1)

theorem spectral_nn (R : C(Tor, ℝ)) (h : Good R) (f : G → ℝ) : 0 ≤ spectral R f :=
  integral_nonneg fun t => mul_nonneg (h.1 t) (sq_nonneg _)

theorem centered_fs {n : G → ℕ} {u : G → ℝ} (hn : FS (countR n)) (hu : FS u) :
    FS (centered n u) := by
  apply (hn.union hu).subset
  intro x hx
  by_contra h
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
  exact hx (by simp [centered, h.1, h.2])

theorem box_fs {f : G → ℝ} (hf : FS f) (H : Finset G) : FS (boxSum H f) := by
  refine (H.finite_toSet.biUnion (fun h _ => hf.image (fun x => x - h))).subset ?_
  intro x hx
  obtain ⟨h, hh, hhx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact Set.mem_iUnion.mpr ⟨h, Set.mem_iUnion.mpr ⟨hh, x + h, hhx, add_sub_cancel_right x h⟩⟩

theorem ind_fs (W : Finset G) : FS (ind W) := by
  apply W.finite_toSet.subset
  intro x hx
  by_contra h
  exact hx (by simp [ind, show x ∉ W from h])

theorem variation_nn (S : Finset G) (f : G → ℝ) : 0 ≤ variation S f :=
  Finset.sum_nonneg fun _ _ => sq_nn _

theorem defect_nn (Ω S H : Finset G) (n : G → ℕ) : 0 ≤ defect Ω S H n :=
  add_nonneg (add_nonneg (collisions_nn n) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (variation_nn S (countR n))

private theorem double_inj : Function.Injective (fun d : G => d+d) := by
  intro a b hab
  funext i
  have hi : a i + a i = b i + b i := congrFun hab i
  omega

theorem cell_error_le (Ω H : Finset G) (n : G → ℕ) (hn : FS (countR n)) (hc : H.card = 16) :
    (∑ d ∈ Ω, (mass H n d - 1)^2) ≤ sq (boxSum H (centered n (ind (window Ω H)))) := by
  let f := centered n (ind (window Ω H))
  have hcell (d : G) (hd : d ∈ Ω) : boxSum H f (d+d) = mass H n d - 1 := by
    have hu (h : G) (hh : h ∈ H) : ind (window Ω H) (d + d + h) = 1 :=
      by simp [ind, show d + d + h ∈ window Ω H from Finset.mem_image.mpr ⟨(d,h), Finset.mem_product.mpr ⟨hd,hh⟩, rfl⟩]
    unfold boxSum mass
    simp only [f, centered, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ) / 16) (fun h hh => by rw [hu h hh])]
    simp [hc]
  have hf := box_fs (centered_fs hn (ind_fs (window Ω H))) H
  let A := Ω.image fun d => d + d
  change _ ≤ ∑ᶠ x, (boxSum H f x)^2
  rw [finsum_eq_sum_of_support_subset _ (s := A ∪ hf.toFinset) (by
    intro x hx
    exact Finset.mem_union_right _ (hf.mem_toFinset.mpr (fun h => hx (by simp [f, h]))) )]
  calc
    _ = ∑ x ∈ A, (boxSum H f x)^2 := by
      rw [show A = Ω.image (fun d => d+d) from rfl, Finset.sum_image double_inj.injOn]
      exact Finset.sum_congr rfl fun d hd => by rw [hcell d hd]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => sq_nonneg _)
end
end HalfGrid
