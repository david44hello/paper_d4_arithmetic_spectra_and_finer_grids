-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Blocks
public import HalfGrid.Boundary
@[expose] public section
namespace HalfGrid
noncomputable section

/-- Nonzero displacements realized between two cells. -/
def offsets (D : Finset G) : Finset G :=
  ((D ×ˢ D).image fun p => p.2 - p.1).erase 0

theorem offset_ne {D : Finset G} {v : G} (hv : v ∈ offsets D) : v ≠ 0 :=
  (Finset.mem_erase.mp hv).1

private theorem split_at (D : Finset G) (n : G → ℕ) (f : G → G → ℝ) (v : G) :
    (∑ d ∈ D, if d+v ∈ D then f d (d+v) else 0) =
    (∑ d ∈ matchingStarts D n v, f d (d+v)) + ∑ d ∈ badPairs D labels n v, f d (d+v) := by
  classical
  simp only [matchingStarts, badPairs, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : d+v ∈ D <;> by_cases hm : Matching labels n d (d+v) <;> simp [h, hm]

theorem split_double (D : Finset G) (n : G → ℕ) (f : G → G → ℝ) :
    doubleSum D f = (∑ d ∈ D, f d d) +
      (∑ v ∈ offsets D, ∑ d ∈ matchingStarts D n v, f d (d+v)) +
      (∑ v ∈ offsets D, ∑ d ∈ badPairs D labels n v, f d (d+v)) := by
  have hrow (d : G) (hd : d ∈ D) :
      (∑ e ∈ D, f d e) = f d d +
        ∑ v ∈ offsets D, if d+v ∈ D then f d (d+v) else 0 := by
    rw [← Finset.add_sum_erase _ _ hd, ← Finset.sum_filter]
    congr 1
    refine Finset.sum_bij' (fun e _ => e-d) (fun v _ => d+v) ?_ ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨hne, hh⟩ := Finset.mem_erase.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hne,
        Finset.mem_image.mpr ⟨(d,e), Finset.mem_product.mpr ⟨hd, hh⟩, rfl⟩⟩, by simpa using hh⟩
    · intro v hv
      obtain ⟨hv, hh⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_erase.mpr ⟨by simpa using offset_ne hv, hh⟩
    · intro e _
      simp
    · intro v _
      simp
    · intro e _
      simp
  unfold doubleSum
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_comm (s := D)
    (t := offsets D)]
  simp_rw [split_at D n f, Finset.sum_add_distrib, add_assoc]

def totalWeight (g : G → ℝ) : ℝ := ∑' v, g v

theorem finite_weight {g : G → ℝ} (hg : Summable g) (hp : ∀ v, 0 ≤ g v)
    (A : Finset G) : ∑ v ∈ A, g v ≤ totalWeight g :=
  hg.sum_le_tsum A (fun v _ => hp v)

theorem weighted_pairs (g : G → ℝ) (hg : ∀ v, 0 ≤ g v)
    (hs : Summable (fun v => (1 + ‖embed v‖) * g v)) :
    Summable (fun v => g v * (6 * (1 + coordLength v))) := by
  refine Summable.of_nonneg_of_le (fun v =>
    mul_nonneg (hg v) (mul_nonneg (by norm_num) (add_nonneg zero_le_one (coordLength_nonneg v))))
    ?_ (hs.mul_left 120)
  intro v
  have h : 6 * (1 + coordLength v) ≤ 120 * (1 + ‖embed v‖) := by
    unfold coordLength
    linarith only [coord_le_norm v]
  linarith only [mul_le_mul_of_nonneg_left h (hg v)]

theorem sum_bad_bound (D : Finset G) (n : G → ℕ) (hn : FS (countR n)) (f : G → G → ℝ)
    (g : G → ℝ) (hg : ∀ v, 0 ≤ g v) (q : ℝ) (hq : 0 ≤ q)
    (hf : ∀ v ≠ 0, ∀ d ∈ badPairs D labels n v, |f d (d+v)| ≤
      g v * q * (1 + mass labels n d * mass labels n (d+v)))
    (hs : Summable (fun v => (1 + ‖embed v‖) * g v)) :
    |∑ v ∈ offsets D, ∑ d ∈ badPairs D labels n v, f d (d+v)| ≤
      totalWeight (fun v => g v * (6 * (1 + coordLength v))) * q * defect D roots labels n := by
  have hp (v : G) : 0 ≤ g v * (6 * (1 + coordLength v)) :=
    mul_nonneg (hg v) (mul_nonneg (by norm_num) (add_nonneg zero_le_one (coordLength_nonneg v)))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (finite_weight (weighted_pairs g hg hs) hp (offsets D)) hq) (defect_nn _ _ _ _)))
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun v hv => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (hf v (offset_ne hv))).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (pair_bound D basisRoots_roots reps_labels hn v)
    (mul_nonneg (hg v) hq)).trans_eq (by ring)

end
end HalfGrid
