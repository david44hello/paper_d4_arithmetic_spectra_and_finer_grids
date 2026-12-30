-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
@[expose] public section

namespace HalfGrid
noncomputable section

theorem embed_apply (x : G) (i : Fin 4) : embed x i = (d4Coords x i : ℝ) := rfl

/-- The four columns of the embedding in order, with the central root second. -/
theorem embed_single (i : Fin 4) :
    embed (Pi.single i 1) =
      (![!₂[1, -1, 0, 0], !₂[0, 1, -1, 0], !₂[0, 0, 1, -1], !₂[0, 0, 1, 1]] : Fin 4 → E) i := by
  ext j
  fin_cases i <;> fin_cases j <;> norm_num [embed_apply, d4Coords, Pi.single_apply]

theorem d4Coords_add (x y : G) : d4Coords (x + y) = d4Coords x + d4Coords y := by
  funext i
  fin_cases i <;> simp [d4Coords] <;> ring

theorem embed_add (x y : G) : embed (x + y) = embed x + embed y := by
  ext i
  simp [embed_apply, d4Coords_add]

@[simp] theorem embed_zero : embed 0 = 0 := by
  exact add_left_cancel (a := embed 0) (by rw [← embed_add, add_zero, add_zero])

@[simp] theorem embed_neg (x : G) : embed (-x) = -embed x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← embed_add, neg_add_cancel, embed_zero]

theorem embed_sub (x y : G) : embed (x - y) = embed x - embed y := by
  rw [sub_eq_add_neg, embed_add, embed_neg, sub_eq_add_neg]

theorem d4Coords_injective : Function.Injective d4Coords := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [d4Coords] at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp <;> omega

theorem embed_injective : Function.Injective embed := by
  intro x y h
  apply d4Coords_injective
  funext i
  have hi := congrArg (fun v : E => v i) h
  simpa [embed_apply] using hi

@[simp] theorem embed_eq_zero {x : G} : embed x = 0 ↔ x = 0 := by
  rw [← embed_injective.eq_iff (a := x) (b := 0), embed_zero]

theorem mem_range_d4Coords {z : G} : z ∈ Set.range d4Coords ↔ Even (∑ i, z i) := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x 3, ?_⟩
    simp [Fin.sum_univ_succ, d4Coords]
    ring
  · rintro ⟨k, hk⟩
    simp [Fin.sum_univ_succ] at hk
    refine ⟨![z 0, z 0 + z 1, k - z 3, k], ?_⟩
    funext i
    fin_cases i <;> simp [d4Coords]
    omega

/-- The image is exactly the integer vectors with even coordinate sum. -/
theorem mem_range_embed {v : E} :
    v ∈ Set.range embed ↔ ∃ z : G, Even (∑ i, z i) ∧ ∀ i, v i = (z i : ℝ) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨d4Coords x, mem_range_d4Coords.mp ⟨x, rfl⟩, embed_apply x⟩
  · rintro ⟨z, he, hv⟩
    obtain ⟨x, rfl⟩ := mem_range_d4Coords.mpr he
    exact ⟨x, by ext i; exact (hv i).symm⟩

/-- Half the squared length, evaluated entirely in integer root coordinates. -/
def d4Form (x : G) : ℤ :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - x 1 * (x 0 + x 2 + x 3)

theorem embed_norm_sq (x : G) : ‖embed x‖ ^ 2 = 2 * (d4Form x : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_succ, embed_apply, d4Coords, d4Form]
  ring

theorem embed_norm_sq_even (x : G) : ∃ n : ℕ, ‖embed x‖ ^ 2 = 2 * (n : ℝ) := by
  have h : 0 ≤ (d4Form x : ℝ) := by
    nlinarith [embed_norm_sq x, sq_nonneg ‖embed x‖]
  have hi : 0 ≤ d4Form x := by exact_mod_cast h
  exact ⟨(d4Form x).toNat, by rw [embed_norm_sq, ← Int.cast_natCast, Int.toNat_of_nonneg hi]⟩

/-- Squared distances on the half grid are half-integral. -/
theorem half_embed_dist_sq (x y : G) :
    ∃ n : ℕ, dist ((1 / 2 : ℝ) • embed x) ((1 / 2 : ℝ) • embed y) ^ 2 = (n : ℝ) / 2 := by
  obtain ⟨n, hn⟩ := embed_norm_sq_even (x - y)
  refine ⟨n, ?_⟩
  rw [dist_eq_norm, ← smul_sub, ← embed_sub, norm_smul, mul_pow, hn,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

theorem two_le_embed_norm_sq {x : G} (hx : x ≠ 0) : 2 ≤ ‖embed x‖ ^ 2 := by
  obtain ⟨n, hn⟩ := embed_norm_sq_even x
  have hp := pow_pos (norm_pos_iff.mpr (mt embed_eq_zero.mp hx)) 2
  rw [hn] at hp ⊢
  have h : 0 < (n : ℝ) := by linarith
  have hn' : 0 < n := by exact_mod_cast h
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  linarith

theorem sqrt_two_le_embed_norm {x : G} (hx : x ≠ 0) : Real.sqrt 2 ≤ ‖embed x‖ :=
  Real.sqrt_le_iff.mpr ⟨norm_nonneg _, two_le_embed_norm_sq hx⟩

/-- Parities in the simple root basis parametrize D₄/2D₄. -/
abbrev D4Parity := Fin 2 × Fin 2 × Fin 2 × Fin 2

def parityBit (a : ℤ) : Fin 2 := ⟨(a % 2).toNat, by omega⟩

def d4Parity (x : G) : D4Parity :=
  (parityBit (x 0), parityBit (x 1), parityBit (x 2), parityBit (x 3))

theorem d4Parity_eq_iff (x y : G) :
    d4Parity x = d4Parity y ↔ ∃ d : G, x = y + (d + d) := by
  simp only [d4Parity, Prod.mk.injEq, Fin.ext_iff, parityBit]
  constructor
  · intro h
    refine ⟨fun i => (x i - y i) / 2, ?_⟩
    funext i
    fin_cases i <;> simp <;> omega
  · rintro ⟨d, rfl⟩
    simp only [Pi.add_apply]
    omega

/-- Use binary coordinates except for the sum of the three outer roots.
Adding twice the central root shortens that vector without changing its class. -/
def d4Label (p : D4Parity) : G :=
  if p = (1, 0, 1, 1) then ![1, 2, 1, 1]
  else ![p.1.val, p.2.1.val, p.2.2.1.val, p.2.2.2.val]

theorem d4Parity_label : Function.LeftInverse d4Parity d4Label := by
  change ∀ p : D4Parity, d4Parity (d4Label p) = p
  decide

theorem d4Form_label_le : ∀ p : D4Parity, d4Form (d4Label p) ≤ 2 := by
  decide

/-- Sixteen short representatives in root coordinates. -/
def labels : Finset G := Finset.univ.image d4Label

theorem labels_card : labels.card = 16 := by
  rw [labels, Finset.card_image_of_injective _ d4Parity_label.injective, Finset.card_univ]
  simp [D4Parity]

theorem zero_mem_labels : (0 : G) ∈ labels := by
  refine Finset.mem_image.mpr ⟨(0, 0, 0, 0), Finset.mem_univ _, ?_⟩
  funext i
  fin_cases i <;> rfl

theorem d4Parity_injOn_labels : Set.InjOn d4Parity (↑labels : Set G) := by
  intro x hx y hy h
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
  rw [d4Parity_label p, d4Parity_label q] at h
  exact congrArg d4Label h

theorem reps_labels : Reps labels := by
  intro x
  have hm : d4Label (d4Parity x) ∈ labels := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have he := d4Parity_label (d4Parity x)
  refine ⟨d4Label (d4Parity x), ⟨hm, (d4Parity_eq_iff _ _).mp he.symm⟩, ?_⟩
  rintro y ⟨hy, hd⟩
  apply d4Parity_injOn_labels hy hm
  exact ((d4Parity_eq_iff _ _).mpr hd).symm.trans he.symm

theorem label_norm_le {h : G} (hh : h ∈ labels) : ‖embed h‖ ≤ 2 := by
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hh
  have hp : (d4Form (d4Label p) : ℝ) ≤ 2 := by exact_mod_cast d4Form_label_le p
  nlinarith [embed_norm_sq (d4Label p)]

theorem embed_norm_sq_double (x : G) : ‖embed (x + x)‖ ^ 2 = 4 * ‖embed x‖ ^ 2 := by
  rw [embed_add, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- A root and a short vector of the same parity coincide up to sign.
Otherwise both their sum and their difference are nonzero doubles. -/
theorem root_eq_or_eq_neg {x h : G} (hx : ‖embed x‖ ^ 2 = 2) (hh : ‖embed h‖ ≤ 2)
    (he : d4Parity x = d4Parity h) : x = h ∨ x = -h := by
  obtain ⟨d, hd⟩ := (d4Parity_eq_iff x h).mp he
  have hm : x - h = d + d := by rw [hd]; abel
  have hp : x + h = (h + d) + (h + d) := by rw [hd]; abel
  by_cases hd0 : d = 0
  · left
    simpa [hd0] using hd
  by_cases hs : h + d = 0
  · right
    exact eq_neg_of_add_eq_zero_left (by rw [hp, hs, add_zero])
  have hpar := parallelogram_law_with_norm ℝ (embed x) (embed h)
  rw [← embed_add, ← embed_sub, hp, hm, embed_norm_sq_double, embed_norm_sq_double, hx] at hpar
  nlinarith [two_le_embed_norm_sq hd0, two_le_embed_norm_sq hs, norm_nonneg (embed h)]

/-- One root from each pair of opposite roots. -/
def positiveRoots : Finset G :=
  (Finset.univ.filter fun p : D4Parity => d4Form (d4Label p) = 1).image d4Label

/-- The roots of D₄ in simple root coordinates. -/
def roots : Finset G := positiveRoots ∪ positiveRoots.image Neg.neg

theorem positiveRoots_card : positiveRoots.card = 12 := by
  rw [positiveRoots, Finset.card_image_of_injective _ d4Parity_label.injective]
  decide

theorem embed_norm_sq_eq_two_iff {x : G} : ‖embed x‖ ^ 2 = 2 ↔ d4Form x = 1 := by
  rw [embed_norm_sq]
  have h : 2 * (d4Form x : ℝ) = 2 ↔ (d4Form x : ℝ) = 1 := by constructor <;> intro <;> linarith
  rw [h]
  norm_cast

theorem mem_positiveRoots {x : G} :
    x ∈ positiveRoots ↔ x ∈ labels ∧ ‖embed x‖ ^ 2 = 2 := by
  rw [embed_norm_sq_eq_two_iff]
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (Finset.mem_filter.mp hp).2⟩
  · rintro ⟨hx, he⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, he⟩, rfl⟩

theorem roots_card : roots.card = 24 := by
  have hd : Disjoint positiveRoots (positiveRoots.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro x hx hn
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hyl, hys⟩ := mem_positiveRoots.mp hy
    have he : -y = y := d4Parity_injOn_labels (mem_positiveRoots.mp hx).1 hyl
      ((d4Parity_eq_iff _ _).mpr ⟨-y, by abel⟩)
    have hy0 : y = 0 := neg_eq_self.mp he
    norm_num [hy0] at hys
  rw [roots, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ neg_injective,
    positiveRoots_card]

theorem mem_roots {x : G} : x ∈ roots ↔ ‖embed x‖ ^ 2 = 2 := by
  rw [roots, Finset.mem_union]
  constructor
  · rintro (hx | hx)
    · exact (mem_positiveRoots.mp hx).2
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      simpa using (mem_positiveRoots.mp hy).2
  · intro hx
    obtain ⟨h, ⟨hh, hd⟩, _⟩ := reps_labels x
    rcases root_eq_or_eq_neg hx (label_norm_le hh) ((d4Parity_eq_iff _ _).mpr hd) with h₁ | h₂
    · left
      exact mem_positiveRoots.mpr ⟨h₁.symm ▸ hh, hx⟩
    · right
      refine Finset.mem_image.mpr ⟨h, mem_positiveRoots.mpr ⟨hh, ?_⟩, h₂.symm⟩
      simpa [h₂] using hx

theorem root_norm_sq {r : G} (hr : r ∈ roots) : ‖embed r‖ ^ 2 = 2 := mem_roots.mp hr

theorem root_norm {r : G} (hr : r ∈ roots) : ‖embed r‖ = Real.sqrt 2 := by
  rw [← root_norm_sq hr, Real.sqrt_sq (norm_nonneg _)]

theorem basisRoots_roots : BasisRoots roots := by
  intro i
  rw [mem_roots, embed_norm_sq_eq_two_iff]
  fin_cases i <;> decide

theorem isLeast_embed_norm :
    IsLeast {d : ℝ | ∃ x : G, x ≠ 0 ∧ ‖embed x‖ = d} (Real.sqrt 2) := by
  constructor
  · refine ⟨Pi.single (0 : Fin 4) 1, ?_, root_norm (basisRoots_roots 0)⟩
    simp
  · rintro d ⟨x, hx, rfl⟩
    exact sqrt_two_le_embed_norm hx

end
end HalfGrid
