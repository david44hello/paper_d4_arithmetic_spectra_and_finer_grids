-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
public import HalfGrid.Coupling
public import HalfGrid.Split
public import HalfGrid.RatePairs
@[expose] public section
namespace HalfGrid

/-- The ideal energy relative to the one-site-per-cell list varies with the
Gaussian rate by at most a constant times the rate change and the defect. -/
theorem ideal_variation (l : ℝ) (hl : 0 < l) :
    ∃ B : ℝ, 0 < B ∧ ∀ a u : ℝ, l ≤ a → l ≤ u →
      ∀ {I : Type} {Y : Finset I} {b : I → G} {D : Finset G},
      (∀ i ∈ Y, cellOf (b i) ∈ D) →
      |(listEnergy a Y (originSite b) - listEnergy a D embed) -
        (listEnergy u Y (originSite b) - listEnergy u D embed)| ≤
        B * |a-u| * defect D roots labels (occ Y b) := by
  obtain ⟨g, hg, hs, hr⟩ := rate_pair l hl
  let B := 2 * g 0 + totalWeight (fun v => g v * (6 * (1 + coordLength v)))
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro a u ha hu I Y b D hc
  let k (p : E) := gauss a p - gauss u p
  let pair (i j : I) := k (originSite b j - originSite b i)
  let f (d e : G) := block Y b pair d e - k (embed (e-d))
  have hsum : doubleSum D f =
      (listEnergy a Y (originSite b) - listEnergy a D embed) -
        (listEnergy u Y (originSite b) - listEnergy u D embed) := by
    unfold doubleSum f
    simp only [Finset.sum_sub_distrib]
    rw [← doubleSum, sum_block hc]
    simp only [pair, k, Finset.sum_sub_distrib, listEnergy, gauss, embed_sub]
    exact sub_sub_sub_comm _ _ _ _
  have hmatch : (∑ v ∈ offsets D, ∑ d ∈ matchingStarts D (occ Y b) v, f d (d+v)) = 0 := by
    refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun d hd => ?_
    obtain ⟨i, j, hi, hj, ho, _⟩ := matching_fibers (mem_matchingStarts.mp hd).2.2
    simp only [f, block, hi, hj, Finset.sum_singleton, pair, ho, sub_self]
  have hpair (d e : G) (i : I) (hi : i ∈ fiber Y b d) (j : I) (hj : j ∈ fiber Y b e) :
      |pair i j| ≤ g (e-d) * |a-u| := by
    apply hr a u ha hu
    simpa only [(mem_fiber.mp hi).2, (mem_fiber.mp hj).2] using origin_distance b i j
  have hk : k 0 = 0 := by simp [k, gauss]
  have hdiag (d : G) : |f d d| ≤
      g 0 * |a-u| * (mass labels (occ Y b) d * (mass labels (occ Y b) d - 1)) := by
    simp only [f, sub_self, embed_zero, hk, sub_zero]
    exact block_diagonal pair d _ (fun i => by simp only [pair, sub_self, hk])
      (by simpa only [sub_self] using hpair d d)
  have hbad (v : G) (_ : v ≠ 0) (d : G) (_ : d ∈ badPairs D labels (occ Y b) v) :
      |f d (d+v)| ≤ g v * |a-u| * (1 + mass labels (occ Y b) d * mass labels (occ Y b) (d+v)) := by
    simp only [f, add_sub_cancel_left]
    have hv : |k (embed v)| ≤ g v * |a-u| :=
      hr a u ha hu v _ (sub_le_self _ (by norm_num))
    refine (abs_sub _ _).trans ((add_le_add
      (block_bound pair d (d+v) (g v * |a-u|) ?_) hv).trans_eq ?_)
    · simpa only [add_sub_cancel_left] using hpair d (d+v)
    · ring
  rw [← hsum, split_double D (occ Y b), hmatch, add_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right 1 B) (abs_nonneg _)) (defect_nn _ _ _ _))
  unfold B
  rw [add_mul, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_
    (sum_bad_bound D _ (occ_fs Y b) f g hg _ (abs_nonneg _) hbad hs))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun d _ => hdiag d).trans ?_)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (same_cell_bound D roots labels (occ Y b))
    (mul_nonneg (hg 0) (abs_nonneg _))).trans_eq (by ring)

end HalfGrid
