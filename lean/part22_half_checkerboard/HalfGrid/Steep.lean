-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
public import HalfGrid.Coupling
public import HalfGrid.Split
public import HalfGrid.Distortion
@[expose] public section
namespace HalfGrid

/-- Each particle pair pays its reserve, even when both particles lie in the same cell. -/
private theorem steep_block_nonneg {a C τ : ℝ} {L : ℕ} {D : Finset G}
    {I : Type} {Y : Finset I} {b : I → G} {p : I → E}
    (P : RefData C τ L D (occ Y b)) (linked : Linked Y b p P)
    (ha : 1 ≤ a) (hτ : 0 < τ) (ht : τ ≤ 1 / 1000) (d e : G) :
    0 ≤ block Y b (fun i j => gauss a (p j - p i) - reserve a b i j) d e := by
  classical
  refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => sub_nonneg.mpr ?_
  by_cases hij : i = j
  · subst j
    simp [reserve, gauss]
  rw [reserve, ite_eq_right hij, zero_add]
  split
  next h =>
    exact gauss_short_pair_lower ha hτ ht P.bi
      (linked.motion i (mem_fiber.mp hi).1) (linked.motion j (mem_fiber.mp hj).1) h.2
  next => exact (Real.exp_pos _).le

/-- After reserving the diagonal and the short pairs, the only possible loss
on these cells is the reference energy of the nonmatching pairs. -/
theorem nonmatching_large (C : ℝ) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ a : ℝ, 1 ≤ a →
      ∀ {I : Type} {Y : Finset I} {b : I → G} {p : I → E} {τ : ℝ} {L : ℕ} {D : Finset G}
      (P : RefData C τ L D (occ Y b)), Linked Y b p P → 0 < τ → τ ≤ 1 / 1000 → 0 < L →
      τ + 1 / (L : ℝ) ≤ refThreshold C →
      -(B * Real.exp (-1.6 * a) * defect D roots labels (occ Y b)) ≤
        (∑ d ∈ D, steepCost Y b p P.zSite a d d) +
        (∑ v ∈ offsets D, ∑ d ∈ badPairs D labels (occ Y b) v,
          steepCost Y b p P.zSite a d (d+v)) := by
  let g : G → ℝ := fun v => Real.exp (-(1 / 100 : ℝ) * ‖embed v‖ ^ 2)
  have hg (v : G) : 0 ≤ g v := (Real.exp_pos _).le
  have hs : Summable (fun v => (1 + ‖embed v‖) * g v) := by
    simpa only [g, pow_one] using summable_gauss_poly (1 / 100) (by norm_num) 1
  have hpos (v : G) : 0 < g v * (6 * (1 + coordLength v)) := by
    have := coordLength_nonneg v
    unfold g
    positivity
  refine ⟨totalWeight (fun v => g v * (6 * (1 + coordLength v))),
    (weighted_pairs g hg hs).tsum_pos (fun v => (hpos v).le) 0 (hpos 0), ?_⟩
  intro a ha I Y b p τ L D P linked hτ ht hL hsmall
  have hblock := steep_block_nonneg P linked ha hτ ht
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun d _ => ?_) ?_
  · simpa only [steepCost, ite_true, sub_zero] using hblock d d
  have hZ := sum_bad_bound D (occ Y b) (occ_fs Y b)
    (fun d e => gauss a (P.zSite e - P.zSite d)) g hg (Real.exp (-1.6 * a))
    (Real.exp_pos _).le (by
      intro v hv d _
      obtain ⟨hmin, hdist⟩ := P.zSite_separation hC hτ (ht.trans (by norm_num)) hL hsmall d hv
      rw [abs_of_pos (show 0 < gauss a (P.zSite (d+v) - P.zSite d) from Real.exp_pos _)]
      refine (gauss_pair_large_upper ha hmin hdist).trans ?_
      rw [mul_comm (Real.exp (-1.6 * a))]
      refine le_mul_of_one_le_right (mul_nonneg (hg v) (Real.exp_pos _).le)
        (le_add_of_nonneg_right ?_)
      rw [← fiber_card, ← fiber_card]
      positivity) hs
  refine (neg_le_neg ((le_abs_self _).trans hZ)).trans ?_
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun d _ => ?_
  have hne : d ≠ d + v := by simpa using offset_ne hv
  rw [steepCost, ite_eq_right hne, sub_eq_add_neg]
  exact le_add_of_nonneg_left (hblock d (d+v))

end HalfGrid
