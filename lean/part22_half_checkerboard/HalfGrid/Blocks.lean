-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Occupations
public import HalfGrid.PairBound
public import HalfGrid.Taylor
@[expose] public section
namespace HalfGrid
noncomputable section
open scoped Classical

variable {I : Type} {Y : Finset I} {b : I → G} {D : Finset G} {d e : G}

def block (Y : Finset I) (b : I → G) (f : I → I → ℝ) (d e : G) : ℝ :=
  ∑ i ∈ fiber Y b d, ∑ j ∈ fiber Y b e, f i j

def doubleSum (D : Finset G) (f : G → G → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D, f d e

theorem sum_fibers (h : ∀ i ∈ Y, cellOf (b i) ∈ D) (f : I → ℝ) :
    (∑ d ∈ D, ∑ i ∈ fiber Y b d, f i) = ∑ i ∈ Y, f i :=
  Finset.sum_fiberwise_of_maps_to h f

theorem sum_block (h : ∀ i ∈ Y, cellOf (b i) ∈ D) (f : I → I → ℝ) :
    doubleSum D (block Y b f) = ∑ i ∈ Y, ∑ j ∈ Y, f i j := by
  unfold doubleSum block
  rw [← sum_fibers h (fun i => ∑ j ∈ Y, f i j)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => sum_fibers h (f i)

theorem fiber_singleton (hm : mass labels (occ Y b) d = 1) :
    ∃ i, fiber Y b d = {i} := by
  have hc := (fiber_card Y b d).trans hm
  exact Finset.card_eq_one.mp (by exact_mod_cast hc)

theorem single_occurrence (hm : mass labels (occ Y b) d = 1) {h : ↥labels}
    (hh : occ Y b (d+d+h) = 1) :
    ∃ i, fiber Y b d = {i} ∧ b i = d + d + h := by
  obtain ⟨i, hfi⟩ := fiber_singleton hm
  obtain ⟨j, hj, hjb⟩ := occ_ne_zero_iff.mp (by rw [hh]; norm_num)
  have hmj : j ∈ fiber Y b d :=
    mem_fiber.mpr ⟨hj, by rw [hjb, cellOf_site d h.property]⟩
  rw [hfi, Finset.mem_singleton] at hmj
  exact ⟨i, hfi, hmj ▸ hjb⟩

def originSite (b : I → G) (i : I) : E := (1/2 : ℝ) • embed (b i)

theorem originSite_cell (b : I → G) (i : I) :
    originSite b i = embed (cellOf (b i)) + (1/2 : ℝ) • embed (labelOf (b i)) := by
  unfold originSite
  conv_lhs => rw [cellOf_add_labelOf (b i)]
  rw [embed_add, embed_add, smul_add, smul_add, ← add_smul]
  norm_num

theorem matching_fibers (hm : Matching labels (occ Y b) d e) :
    ∃ i j, fiber Y b d = {i} ∧ fiber Y b e = {j} ∧
      originSite b j - originSite b i = embed (e-d) ∧
      ‖embed (b j - b i)‖ ^ 2 = 4 * ‖embed (e-d)‖^2 := by
  obtain ⟨hd, he, h, hh, hk⟩ := hm
  obtain ⟨i, hi, hbi⟩ := single_occurrence hd hh
  obtain ⟨j, hj, hbj⟩ := single_occurrence he hk
  refine ⟨i,j,hi,hj,?_,?_⟩
  · have heq : b j - b i = (e-d)+(e-d) := by rw [hbi,hbj]; abel
    rw [originSite, originSite, ← smul_sub, ← embed_sub, heq, embed_add, smul_add,
      ← add_smul]
    norm_num
  · have heq : b j - b i = (e-d)+(e-d) := by rw [hbi,hbj]; abel
    rw [heq, embed_norm_sq_double]

def shiftCost (Y : Finset I) (b : I → G) (p : I → E) (Z : G → E)
    (a : ℝ) (d e : G) : ℝ :=
  block Y b (fun i j => gauss a (p j - p i) - gauss a (originSite b j - originSite b i)) d e -
    (gauss a (Z e - Z d) - gauss a (embed (e-d)))

/-- Ordered-pair excess after reserving the diagonal and every short pair. -/
def reserve (a : ℝ) (b : I → G) (i j : I) : ℝ :=
  (if i = j then 1 else 0) +
    (if i ≠ j ∧ ‖embed (b j-b i)‖^2 ≤ 6 then Real.exp (-1.56*a) else 0)

def steepCost (Y : Finset I) (b : I → G) (p : I → E) (Z : G → E)
    (a : ℝ) (d e : G) : ℝ :=
  block Y b (fun i j => gauss a (p j - p i) - reserve a b i j) d e -
    (if d = e then 0 else gauss a (Z e - Z d))

theorem sum_shiftCost (h : ∀ i ∈ Y, cellOf (b i) ∈ D) (p : I → E) (Z : G → E) (a : ℝ) :
    doubleSum D (shiftCost Y b p Z a) =
    listEnergy a Y p - listEnergy a Y (originSite b) -
    (listEnergy a D Z - listEnergy a D embed) := by
  unfold doubleSum shiftCost
  simp only [Finset.sum_sub_distrib]
  rw [← doubleSum, sum_block h]
  simp only [Finset.sum_sub_distrib, listEnergy, gauss, embed_sub]

theorem sum_reserve (a : ℝ) (Y : Finset I) (b : I → G) :
    (∑ i ∈ Y, ∑ j ∈ Y, reserve a b i j) =
      Y.card + Real.exp (-1.56*a) * shortPairs (occ Y b) := by
  rw [shortPairs_occ]
  simp only [reserve, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  congr 1
  simp

theorem sum_steepCost (h : ∀ i ∈ Y, cellOf (b i) ∈ D) (p : I → E) (Z : G → E) (a : ℝ) :
    doubleSum D (steepCost Y b p Z a) =
    listEnergy a Y p - (Y.card + Real.exp (-1.56*a) * shortPairs (occ Y b)) -
    (listEnergy a D Z - D.card) := by
  have hz : (∑ d ∈ D, ∑ e ∈ D, if d = e then 0 else gauss a (Z e - Z d)) =
      listEnergy a D Z - (D.card : ℝ) := by
    have he (d e : G) : (if d = e then 0 else gauss a (Z e - Z d)) =
        gauss a (Z e - Z d) - if d=e then 1 else 0 := by
      by_cases hde : d=e <;> simp [hde, gauss]
    simp_rw [he, Finset.sum_sub_distrib]
    simp [listEnergy, gauss]
  unfold doubleSum steepCost
  simp only [Finset.sum_sub_distrib]
  rw [hz, ← doubleSum, sum_block h]
  simp only [Finset.sum_sub_distrib, sum_reserve, listEnergy, gauss]

def Agrees (Y : Finset I) (b : I → G) (p : I → E) (y : G → E) : Prop :=
  ∀ d i, fiber Y b d = {i} → y d = p i

theorem matching_shift {p : I → E} {y : G → E} (hy : Agrees Y b p y)
    (hm : Matching labels (occ Y b) d e) (Z : G → E) (a : ℝ) :
    shiftCost Y b p Z a d e = gauss a (y e - y d) - gauss a (Z e - Z d) := by
  obtain ⟨i,j,hi,hj,ho,_⟩ := matching_fibers hm
  simp only [shiftCost, block, hi, hj, Finset.sum_singleton, hy _ _ hi, hy _ _ hj, ho]
  ring

theorem matching_steep {p : I → E} {y : G → E} (hy : Agrees Y b p y)
    (hm : Matching labels (occ Y b) d e) (hne : d ≠ e) (Z : G → E) (a : ℝ) :
    steepCost Y b p Z a d e = gauss a (y e - y d) - gauss a (Z e - Z d) := by
  obtain ⟨i,j,hi,hj,_,ho⟩ := matching_fibers hm
  have hn : i ≠ j := by
    intro he
    subst j
    exact hne ((mem_fiber.mp (hi.symm ▸ Finset.mem_singleton_self i)).2.symm.trans
      (mem_fiber.mp (hj.symm ▸ Finset.mem_singleton_self i)).2)
  have hh : ¬ ‖embed (b j - b i)‖ ^ 2 ≤ 6 := by
    linarith only [ho, two_le_embed_norm_sq (sub_ne_zero.mpr (Ne.symm hne))]
  simp [steepCost, block, hi, hj, hy _ _ hi, hy _ _ hj, reserve, hn, hh, hne]

end
end HalfGrid
