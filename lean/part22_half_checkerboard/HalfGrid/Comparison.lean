-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Passage
public import HalfGrid.MatchingCost
public import HalfGrid.Steep
public import HalfGrid.OffCost
@[expose] public section
namespace HalfGrid
noncomputable section
open Filter
open scoped Topology

private theorem collect {f g e : G → ℝ} {q : ℝ} (A : Finset G)
    (hg : Summable g) (hg0 : ∀ v, 0 ≤ g v) (he : Summable (fun v => g v * e v))
    (he0 : ∀ v, 0 ≤ e v) (hq : 0 ≤ q) (hf : ∀ v ∈ A, |f v| ≤ g v * (q + e v)) :
    |∑ v ∈ A, f v| ≤ totalWeight g * q + ∑' v, g v * e v := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hf).trans ?_)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (finite_weight hg hg0 A) hq)
    (he.sum_le_tsum A (fun v _ => mul_nonneg (hg0 v) (he0 v)))

variable {C τ ε : ℝ} {L : ℕ} {D : Finset G} {I : Type} {Y : Finset I} {b : I → G}
  {p : I → E}

private theorem split_equal (P : RefData C τ L D (occ Y b)) (a : ℝ) (f : G → G → ℝ)
    (hm : ∀ d e, d ≠ e → Matching labels (occ Y b) d e →
      f d e = gauss a (P.y e - P.y d) - gauss a (P.zSite e - P.zSite d)) :
    doubleSum D f = ((∑ d ∈ D, f d d) +
      (∑ v ∈ offsets D, ∑ d ∈ badPairs D labels (occ Y b) v, f d (d+v))) +
      ∑ v ∈ offsets D, matchSum P a v := by
  rw [split_double D (occ Y b), add_right_comm]
  congr 1
  refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun d hd => ?_
  exact hm d (d+v) (by simpa using offset_ne hv) (mem_matchingStarts.mp hd).2.2

def starDefect (D : Finset G) (n : G → ℕ) := defect D roots labels n + coordBoundary D

theorem star_nonneg (D : Finset G) (n : G → ℕ) : 0 ≤ starDefect D n :=
  add_nonneg (defect_nn _ _ _ _) (coordBoundary_nonneg _)

def edgeError (D : Finset G) (n : G → ℕ) (L : ℕ) (g : G → ℝ) :=
  ∑' v, g v * outsideError D (raw D n) L v

theorem normalized_edge (D : Finset G) (n : G → ℕ) (hL : 0 < L) (g : G → ℝ) :
    edgeError D n L g / size D * size D = edgeError D n L g := by
  by_cases h : size D = 0
  · have he (v : G) : outsideError D (raw D n) L v = 0 := by
      have ht := outsideError_le_two_card D (s := raw D n)
        (fun _ hd => rawLabel_zero_of_notMem n labelVec hd) (norm_raw_le D n) hL v
      unfold size at h
      rw [h, mul_zero] at ht
      exact le_antisymm ht (outsideError_nonneg _ _ _ _)
    simp [edgeError, he]
  · exact div_mul_cancel₀ _ h

/-- Estimate (5) with a summable weight on the omitted boundary contributions. -/
theorem compact_comparison (C l u : ℝ) (hC : 0 < C) (hl : 0 < l) (hu : l ≤ u) :
    ∃ (B : ℝ) (g : G → ℝ), 0 < B ∧ (∀ v, 0 ≤ g v) ∧ Summable g ∧
      ∀ a ∈ Set.Icc l u, ∀ {τ ε : ℝ} {L : ℕ}, Scale C τ ε L →
      ∀ {I : Type} {Y : Finset I} {b : I → G} {p : I → E} {D : Finset G}
        (P : RefData C τ L D (occ Y b)), Linked Y b p P →
      |listEnergy a Y p - listEnergy a Y (originSite b) -
        (listEnergy a D P.zSite - listEnergy a D embed)| ≤
      B * (1/(L:ℝ) + τ*L) * starDefect D (occ Y b) + edgeError D (occ Y b) L g := by
  obtain ⟨g, hg, hsg, hm⟩ := matching_compact C l u hC hl hu
  obtain ⟨B, hB, hb⟩ := nonmatching_compact C l u hC hl hu
  refine ⟨B + totalWeight g, g, add_pos_of_pos_of_nonneg hB (tsum_nonneg hg), hg, hsg, ?_⟩
  intro a ha τ ε L s I Y b p D P hP
  let n := occ Y b
  let q := 1/(L:ℝ) + τ*L
  have hq : 0 ≤ q := add_nonneg (by positivity) (mul_nonneg s.tol.le (by positivity))
  have h1 := hb a ha P hP s.tol s.dist s.side s.sep
  have h2 := hm a ha P s.tol s.dist s.side s.product s.sep (occ_fs Y b)
  have hsum := summable_mul_outsideError D (s := raw D n)
    (fun _ hd => rawLabel_zero_of_notMem n labelVec hd) (norm_raw_le D n) s.side hsg hg
  have h3 := collect (f := matchSum P a) (offsets D) hsg hg hsum
    (outsideError_nonneg _ _ _) (mul_nonneg hq (star_nonneg D n))
    (fun v hv => h2 v (offset_ne hv))
  rw [← sum_shiftCost hP.cells, split_equal P a _ (fun _ _ _ ht => matching_shift hP.single ht _ _)]
  refine (abs_add_le _ _).trans ((add_le_add h1 h3).trans ?_)
  have h4 : defect D roots labels n ≤ starDefect D n := le_add_of_nonneg_right (coordBoundary_nonneg _)
  unfold edgeError
  dsimp [n, q] at *
  linarith only [mul_le_mul_of_nonneg_left h4 (mul_nonneg hB.le hq)]

/-- Large-rate comparison. The diagonal imbalance is retained exactly. -/
theorem steep_comparison (C : ℝ) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ a : ℝ, 1 ≤ a → ∀ {τ ε : ℝ} {L : ℕ}, Scale C τ ε L →
      ∀ {I : Type} {Y : Finset I} {b : I → G} {p : I → E} {D : Finset G}
        (P : RefData C τ L D (occ Y b)), Linked Y b p P →
      listEnergy a D P.zSite + Real.exp (-1.56*a) * shortPairs (occ Y b) +
        ((Y.card : ℝ) - D.card) ≤ listEnergy a Y p +
          B * Real.exp (-1.6*a) * starDefect D (occ Y b) := by
  obtain ⟨g, hg, hsg, hm⟩ := matching_large C hC
  obtain ⟨B, hB, hb⟩ := nonmatching_large C hC
  refine ⟨B + totalWeight g, add_pos_of_pos_of_nonneg hB (tsum_nonneg hg), ?_⟩
  intro a ha τ ε L s I Y b p D P hP
  have h1 := hb a ha P hP s.tol s.tiny s.side s.sep
  have h2 := hm a ha P s.tol s.dist s.side s.product s.sep (occ_fs Y b)
  have h3 : |∑ v ∈ offsets D, matchSum P a v| ≤
      totalWeight g * (Real.exp (-1.6*a) * starDefect D (occ Y b)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun v hv => h2 v (offset_ne hv))).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (finite_weight hsg hg _)
      (mul_nonneg (Real.exp_pos _).le (star_nonneg D (occ Y b)))
  have h4 := sum_steepCost hP.cells p P.zSite a
  rw [split_equal P a _ (fun _ _ hne ht => matching_steep hP.single ht hne _ _)] at h4
  have h5 : defect D roots labels (occ Y b) ≤ starDefect D (occ Y b) :=
    le_add_of_nonneg_right (coordBoundary_nonneg _)
  linarith only [h1, (abs_le.mp h3).1, h4,
    mul_le_mul_of_nonneg_left h5 (mul_nonneg hB.le (Real.exp_pos (-1.6*a)).le)]

end
end HalfGrid
