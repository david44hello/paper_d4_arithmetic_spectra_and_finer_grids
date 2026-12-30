-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Blocks
public import HalfGrid.Reference
public import HalfGrid.Config

@[expose] public section
namespace HalfGrid
noncomputable section

variable {I : Type} {Y : Finset I} {b : I → G} {D : Finset G} {p : I → E}
  {C τ : ℝ} {L : ℕ}

/-- The reference data come from the actual occupied list. -/
structure Linked (Y : Finset I) (b : I → G) (p : I → E)
    (P : RefData C τ L D (occ Y b)) : Prop where
  cells : ∀ i ∈ Y, cellOf (b i) ∈ D
  motion : ∀ i ∈ Y, ‖p i - P.F (originSite b i)‖ ≤ τ
  single : Agrees Y b p P.y

theorem raw_eq_single {d : G} (hd : d ∈ D) {i : I} (hi : fiber Y b d = {i}) :
    originSite b i = embed d + raw D (occ Y b) d := by
  have hm : mass labels (occ Y b) d = 1 := by rw [← fiber_card, hi]; simp
  obtain ⟨h, hh, _⟩ := single_cell hm
  obtain ⟨j, hj, he⟩ := single_occurrence hm hh
  have hji : j = i := Finset.singleton_inj.mp (hj.symm.trans hi)
  subst j
  rw [raw, rawLabel_eq labelVec hd hm hh, originSite_cell, he,
    cellOf_site d h.property, labelOf_site d h.property]
  rfl

theorem construct_reference (C τ : ℝ) (L : ℕ) (hτ : 0 < τ) (F : E → E)
    (hF : Distortion τ F) (O : E → E ≃ₗᵢ[ℝ] E)
    (hO : ∀ x u : E, ‖F (x+u) - F x - O x u‖ ≤ C * τ * (1+‖u‖)^2)
    (hd : ∀ x v u : E, ‖O (x+v) u - O x u‖ ≤ C * τ * (1+‖v‖)^2 * ‖u‖)
    (hc : ∀ i ∈ Y, cellOf (b i) ∈ D)
    (hm : ∀ i ∈ Y, ‖p i - F (originSite b i)‖ ≤ τ) :
    ∃ P : RefData C τ L D (occ Y b), P.F = F ∧ Linked Y b p P := by
  classical
  have pick (d : G) : ∃ y : E, ‖y - F (embed d + raw D (occ Y b) d)‖ ≤ τ ∧
      ∀ i, fiber Y b d = {i} → y = p i := by
    by_cases hs : ∃ i, fiber Y b d = {i}
    · obtain ⟨i, hi⟩ := hs
      have hh := mem_fiber.mp (show i ∈ fiber Y b d by rw [hi]; simp)
      have hd' : d ∈ D := hh.2 ▸ hc i hh.1
      refine ⟨p i, ?_, fun j hj => congrArg p (Finset.singleton_inj.mp (hi.symm.trans hj))⟩
      rw [← raw_eq_single hd' hi]
      exact hm i hh.1
    · exact ⟨F (embed d + raw D (occ Y b) d), by simpa using hτ.le, fun i hi => (hs ⟨i,hi⟩).elim⟩
  choose y hy hy' using pick
  let P : RefData C τ L D (occ Y b) :=
    { F := F
      O := fun d => O (embed d)
      y := y
      y_close := hy
      bi := hF
      frame := fun d => hO (embed d)
      drift := fun d v u => by rw [embed_add]; exact hd _ _ _ }
  exact ⟨P, rfl, hc, hm, hy'⟩

theorem ref_distance {n : G → ℕ} (P : RefData C τ L D n)
    (hC : 0 < C) (hτ : 0 < τ) (hL : 0 < L) (d v : G) :
    |‖P.zSite (d+v) - P.zSite d‖ - ‖embed v‖| ≤
      refBound C * (τ + 1 / (L : ℝ)) * (1 + ‖embed v‖)^2 := by
  simpa only [(P.O d).norm_map] using
    (abs_norm_sub_norm_le _ _).trans (P.zSite_error hC hτ hL d v)

theorem block_bound (f : I → I → ℝ) (d e : G) (t : ℝ)
    (h : ∀ i ∈ fiber Y b d, ∀ j ∈ fiber Y b e, |f i j| ≤ t) :
    |block Y b f d e| ≤ t * (mass labels (occ Y b) d * mass labels (occ Y b) e) := by
  rw [← fiber_card, ← fiber_card]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i hi => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (h i hi))).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

private theorem row_nonself (f : I → I → ℝ) (A : Finset I) (t : ℝ) (i : I) (hi : i ∈ A)
    (h0 : f i i = 0) (h : ∀ j ∈ A, |f i j| ≤ t) :
    |∑ j ∈ A, f i j| ≤ t * (A.card - (1:ℝ)) := by
  classical
  rw [← Finset.add_sum_erase _ _ hi, h0, zero_add]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun j hj => h j (Finset.mem_of_mem_erase hj))).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi,
    Nat.cast_sub (Finset.card_pos.mpr ⟨i,hi⟩), Nat.cast_one, mul_comm]

theorem block_diagonal (f : I → I → ℝ) (d : G) (t : ℝ)
    (h0 : ∀ i, f i i = 0)
    (h : ∀ i ∈ fiber Y b d, ∀ j ∈ fiber Y b d, |f i j| ≤ t) :
    |block Y b f d d| ≤ t * (mass labels (occ Y b) d * (mass labels (occ Y b) d - 1)) := by
  rw [← fiber_card]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i hi => row_nonself f _ t i hi (h0 i) (h i hi)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

end
end HalfGrid
