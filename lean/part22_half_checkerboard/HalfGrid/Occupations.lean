-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
public import HalfGrid.Expansion
@[expose] public section
namespace HalfGrid
noncomputable section

variable {I : Type}

/-- Number of occurrences assigned to the site x. -/
def occ (Y : Finset I) (b : I → G) (x : G) : ℕ :=
  (Y.filter fun i => b i = x).card

def labelOf (x : G) : ↥labels :=
  ⟨(reps_labels x).exists.choose, (reps_labels x).exists.choose_spec.1⟩

def cellOf (x : G) : G :=
  (reps_labels x).exists.choose_spec.2.choose

def fiber (Y : Finset I) (b : I → G) (d : G) : Finset I :=
  Y.filter fun i => cellOf (b i) = d

theorem cellOf_add_labelOf (x : G) : x = cellOf x + cellOf x + (labelOf x : G) :=
  (reps_labels x).exists.choose_spec.2.choose_spec.trans (add_comm _ _)

@[simp] theorem labelOf_site (d : G) {h : G} (hh : h ∈ labels) :
    labelOf (d + d + h) = ⟨h, hh⟩ := by
  apply Subtype.ext
  exact (reps_labels (d + d + h)).unique (reps_labels _).exists.choose_spec
    ⟨hh, d, add_comm _ _⟩

@[simp] theorem cellOf_site (d : G) {h : G} (hh : h ∈ labels) :
    cellOf (d + d + h) = d := by
  have he := cellOf_add_labelOf (d + d + h)
  rw [labelOf_site d hh] at he
  have hd := add_right_cancel he.symm
  funext j
  have hj : cellOf (d + d + h) j + cellOf (d + d + h) j = d j + d j := congrFun hd j
  omega

theorem eq_site_iff {x d h : G} (hh : h ∈ labels) :
    x = d + d + h ↔ cellOf x = d ∧ (labelOf x : G) = h := by
  constructor
  · rintro rfl
    rw [cellOf_site d hh, labelOf_site d hh]
    exact ⟨rfl, rfl⟩
  · rintro ⟨hd, hl⟩
    exact (cellOf_add_labelOf x).trans (by rw [hd, hl])

/-- Every site has one cell index and one label. -/
def siteEquiv : G × ↥labels ≃ G where
  toFun p := p.1 + p.1 + (p.2 : G)
  invFun x := (cellOf x, labelOf x)
  left_inv := by
    rintro ⟨d, h⟩
    exact Prod.ext (cellOf_site d h.property) (labelOf_site d h.property)
  right_inv x := (cellOf_add_labelOf x).symm

theorem site_bijective :
    Function.Bijective (fun p : G × ↥labels => p.1 + p.1 + (p.2 : G)) :=
  siteEquiv.bijective

theorem site_eq_site_iff {d e h k : G} (hh : h ∈ labels) (hk : k ∈ labels) :
    d + d + h = e + e + k ↔ d = e ∧ h = k := by
  rw [eq_site_iff hk, cellOf_site d hh, labelOf_site d hh]

theorem mem_window_labels {Ω : Finset G} {x : G} :
    x ∈ window Ω labels ↔ cellOf x ∈ Ω := by
  constructor
  · intro hx
    obtain ⟨⟨d, h⟩, hdh, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hd, hh⟩ := Finset.mem_product.mp hdh
    exact (cellOf_site d hh).symm ▸ hd
  · intro hx
    exact Finset.mem_image.mpr ⟨(cellOf x, labelOf x),
      Finset.mem_product.mpr ⟨hx, (labelOf x).property⟩, (cellOf_add_labelOf x).symm⟩

@[simp] theorem mem_fiber {Y : Finset I} {b : I → G} {d : G} {i : I} :
    i ∈ fiber Y b d ↔ i ∈ Y ∧ cellOf (b i) = d :=
  Finset.mem_filter

theorem fiber_card (Y : Finset I) (b : I → G) (d : G) :
    ((fiber Y b d).card : ℝ) = mass labels (occ Y b) d := by
  have hmap : Set.MapsTo (fun i => (labelOf (b i) : G)) (↑(fiber Y b d) : Set I) labels :=
    fun i _ => (labelOf (b i)).property
  rw [Finset.card_eq_sum_card_fiberwise hmap, Nat.cast_sum, mass]
  refine Finset.sum_congr rfl fun h hh => ?_
  simp only [fiber, Finset.filter_filter, ← eq_site_iff hh, countR, occ]

theorem occ_ne_zero_iff {Y : Finset I} {b : I → G} {x : G} :
    occ Y b x ≠ 0 ↔ ∃ i ∈ Y, b i = x := by
  rw [occ, ← Nat.pos_iff_ne_zero, Finset.card_pos, Finset.filter_nonempty_iff]

theorem support_occ (Y : Finset I) (b : I → G) :
    Function.support (occ Y b) = ↑(Y.image b) := by
  ext x
  rw [Function.mem_support, occ_ne_zero_iff, Finset.mem_coe, Finset.mem_image]

theorem support_countR_occ (Y : Finset I) (b : I → G) :
    Function.support (countR (occ Y b)) = ↑(Y.image b) := by
  rw [← support_occ]
  ext x
  simp [Function.mem_support, countR]

theorem occ_fs (Y : Finset I) (b : I → G) : FS (countR (occ Y b)) := by
  rw [FS, support_countR_occ]
  exact Finset.finite_toSet _

theorem support_occ_subset_iff {Y : Finset I} {b : I → G} {W : Finset G} :
    Function.support (countR (occ Y b)) ⊆ W ↔ ∀ i ∈ Y, b i ∈ W := by
  rw [support_countR_occ, Finset.coe_subset, Finset.image_subset_iff]

theorem support_occ_window_iff {Y : Finset I} {b : I → G} {Ω : Finset G} :
    Function.support (countR (occ Y b)) ⊆ window Ω labels ↔
      ∀ i ∈ Y, cellOf (b i) ∈ Ω := by
  simp only [support_occ_subset_iff, mem_window_labels]

theorem support_nat_occ_window_iff {Y : Finset I} {b : I → G} {Ω : Finset G} :
    Function.support (occ Y b) ⊆ window Ω labels ↔
      ∀ i ∈ Y, cellOf (b i) ∈ Ω := by
  rw [support_occ, ← support_countR_occ, support_occ_window_iff]

theorem occ_zero_off_window_iff {Y : Finset I} {b : I → G} {Ω : Finset G} :
    (∀ x ∉ window Ω labels, countR (occ Y b) x = 0) ↔
      ∀ i ∈ Y, cellOf (b i) ∈ Ω :=
  Function.support_subset_iff'.symm.trans support_occ_window_iff

/-- Group occurrences by their assigned sites in any containing window. -/
theorem sum_countR_occ_mul {Y : Finset I} {b : I → G} {W : Finset G}
    (hW : ∀ i ∈ Y, b i ∈ W) (g : G → ℝ) :
    (∑ x ∈ W, countR (occ Y b) x * g x) = ∑ i ∈ Y, g (b i) := by
  simpa only [Finset.sum_const, nsmul_eq_mul, countR, occ] using
    Finset.sum_fiberwise_of_maps_to' hW g

theorem totalCount_occ (Y : Finset I) (b : I → G) :
    totalCount (occ Y b) = Y.card := by
  have hW : ∀ i ∈ Y, b i ∈ Y.image b := fun _ => Finset.mem_image_of_mem b
  rw [totalCount, finsum_eq_sum_of_support_subset _ (support_occ_subset_iff.mpr hW)]
  simpa using sum_countR_occ_mul hW (fun _ => 1)

/-- The displacement identity for lists holds for any kernel, since only
differences of occupied sites can contribute. -/
theorem sum_pairs_occ (Y : Finset I) (b : I → G) (k : G → ℝ) :
    (∑ i ∈ Y, ∑ j ∈ Y, k (b j - b i)) =
      ∑' v : G, k v * (∑ᶠ x, countR (occ Y b) x * countR (occ Y b) (x + v)) := by
  have hW : ∀ i ∈ Y, b i ∈ Y.image b := fun _ => Finset.mem_image_of_mem b
  rw [← kernel_physical_sum _ _ (support_occ_subset_iff.mpr hW),
    ← sum_countR_occ_mul hW (fun x => ∑ j ∈ Y, k (b j - x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← sum_countR_occ_mul hW (fun y => k (y - x)), Finset.mul_sum]
  simp only [mul_assoc]

theorem listEnergy_ideal (a : ℝ) (Y : Finset I) (b : I → G) :
    listEnergy a Y (fun i => (1 / 2 : ℝ) • embed (b i)) =
      ∑' v : G, siteKernel a v *
        (∑ᶠ x, countR (occ Y b) x * countR (occ Y b) (x + v)) := by
  rw [← sum_pairs_occ, listEnergy]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [siteKernel, ← smul_sub, ← embed_sub, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  ring

theorem mem_shortShell {v : G} :
    v ∈ shortShell ↔ v ≠ 0 ∧ ‖embed v‖ ^ 2 ≤ 6 := by
  by_cases hv : v = 0
  · norm_num [hv, shortShell, lowShell, mem_shell]
  obtain ⟨n, hn⟩ := embed_norm_sq_even v
  have hmin := two_le_embed_norm_sq hv
  rw [hn] at hmin
  simp only [shortShell, lowShell, Finset.mem_union, mem_shell, hn, and_iff_right hv]
  norm_cast at hmin ⊢
  omega

@[simp] theorem zero_notMem_shortShell : (0 : G) ∉ shortShell := by
  simp [mem_shortShell]

theorem mem_insert_zero_shortShell {v : G} :
    v ∈ insert (0 : G) shortShell ↔ ‖embed v‖ ^ 2 ≤ 6 := by
  rw [Finset.mem_insert, mem_shortShell]
  by_cases hv : v = 0 <;> simp [hv]

theorem sum_pairs_occ_on (Y : Finset I) (b : I → G) (S : Finset G) :
    (∑ i ∈ Y, ∑ j ∈ Y, if b j - b i ∈ S then (1 : ℝ) else 0) =
      ∑ v ∈ S, ∑ᶠ x, countR (occ Y b) x * countR (occ Y b) (x + v) := by
  change (∑ i ∈ Y, ∑ j ∈ Y, ind S (b j - b i)) = _
  rw [sum_pairs_occ, tsum_eq_sum (s := S) (fun v hv => by simp [ind, hv])]
  exact Finset.sum_congr rfl fun v hv => by simp [ind, hv]

/-- Removing the index diagonal from the zero displacement leaves exactly
the ordered collisions. All nonzero displacements keep their full weight. -/
theorem distinct_pairs_occ [DecidableEq I] (Y : Finset I) (b : I → G)
    (S : Finset G) (hS : 0 ∉ S) :
    collisions (occ Y b) +
      (∑ v ∈ S, ∑ᶠ x, countR (occ Y b) x * countR (occ Y b) (x + v)) =
      ∑ i ∈ Y, ∑ j ∈ Y, if i ≠ j ∧ b j - b i ∈ insert (0 : G) S then (1 : ℝ) else 0 := by
  have h := sum_pairs_occ_on Y b (insert 0 S)
  rw [Finset.sum_insert hS, show (∑ᶠ x, countR (occ Y b) x * countR (occ Y b) (x + 0)) =
    sq (countR (occ Y b)) by simp only [sq, add_zero, pow_two],
    count_sq _ (occ_fs Y b), totalCount_occ] at h
  have hdiag : (Y.card : ℝ) = ∑ i ∈ Y, ∑ j ∈ Y, if i = j then (1 : ℝ) else 0 := by
    calc
      _ = ∑ _i ∈ Y, (1 : ℝ) := by simp
      _ = _ := Finset.sum_congr rfl fun i hi => by simp [hi]
  apply add_left_cancel (a := (Y.card : ℝ))
  rw [← add_assoc, ← h, hdiag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j <;> simp [hij]

theorem collisions_occ [DecidableEq I] (Y : Finset I) (b : I → G) :
    collisions (occ Y b) =
      ∑ i ∈ Y, ∑ j ∈ Y, if i ≠ j ∧ b j = b i then (1 : ℝ) else 0 := by
  simpa [sub_eq_zero] using distinct_pairs_occ Y b ∅ (by simp)

theorem shortPairs_occ [DecidableEq I] (Y : Finset I) (b : I → G) :
    shortPairs (occ Y b) =
      ∑ i ∈ Y, ∑ j ∈ Y, if i ≠ j ∧ ‖embed (b j - b i)‖ ^ 2 ≤ 6 then (1 : ℝ) else 0 := by
  simpa only [shortPairs, mem_insert_zero_shortShell] using
    distinct_pairs_occ Y b shortShell zero_notMem_shortShell

open scoped Classical in
theorem shortPairs_occ_product (Y : Finset I) (b : I → G) :
    shortPairs (occ Y b) = ∑ ij ∈ Y ×ˢ Y,
      if ij.1 ≠ ij.2 ∧ ‖embed (b ij.2 - b ij.1)‖ ^ 2 ≤ 6 then (1 : ℝ) else 0 := by
  rw [Finset.sum_product, shortPairs_occ]

end
end HalfGrid
