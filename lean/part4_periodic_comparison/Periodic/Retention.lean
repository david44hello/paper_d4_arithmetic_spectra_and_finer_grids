-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Quantize
public import Periodic.Comparison
public import Periodic.Summable

@[expose] public section
noncomputable section
namespace Periodic
open scoped Classical

namespace Cell
variable (X : Cell)

def kernel (a : ℝ) (z : E4) : ℝ :=
  ∑' k : Index, Real.exp (-a * ‖z - per X.b k‖ ^ 2)

theorem kernel_nonneg (a : ℝ) (z : E4) : 0 ≤ X.kernel a z :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

theorem kernel_add_period (a : ℝ) (z : E4) {v : E4} (hv : v ∈ X.K) :
    X.kernel a (z + v) = X.kernel a z := by
  obtain ⟨w, rfl⟩ := (mem_span_iff_per X.b v).mp hv
  simpa only [kernel, show ∀ x : Index, (Equiv.addRight w) x = x + w from fun _ => rfl, per_add, add_sub_add_right_eq_sub] using
    ((Equiv.addRight w).tsum_eq (fun k : Index =>
      Real.exp (-a * ‖z + per X.b w - per X.b k‖ ^ 2))).symm

theorem kernel_eq_of_sub_mem (a : ℝ) {z w : E4} (h : z - w ∈ X.K) :
    X.kernel a z = X.kernel a w := by
  simpa only [add_comm w (z - w), sub_add_cancel] using X.kernel_add_period a w h

theorem kernel_pt_sub_pt (a : ℝ) (i j : Fin X.m) (k l : Index) :
    X.kernel a (X.pt i k - X.pt j l) = X.kernel a (X.rep i - X.rep j) := by
  rw [pt, pt, add_sub_add_comm]
  exact X.kernel_add_period a _ (X.K.sub_mem (X.per_mem k) (X.per_mem l))

/-- Restore precisely the omitted occurrence in each complete row. -/
theorem kernel_rep_sub_rep {a : ℝ} (ha : 0 < a) (i j : Fin X.m) :
    X.kernel a (X.rep i - X.rep j) =
      (if i = j then (1 : ℝ) else 0) +
        ∑' k : Index, if i = j ∧ k = 0 then (0 : ℝ)
          else Real.exp (-a * ‖X.rep i - X.pt j k‖ ^ 2) := by
  let f (k : Index) := Real.exp (-a * ‖X.rep i - X.rep j - per X.b k‖ ^ 2)
  let g (k : Index) := if i = j ∧ k = 0 then (0 : ℝ) else f k
  have hf : Summable f := gaussian_summable X.b (X.rep i - X.rep j) ha
  have hg : Summable g := by
    refine Summable.of_norm_bounded hf fun k => ?_
    have h : 0 ≤ f k := (Real.exp_pos _).le
    unfold g
    split <;> simp [Real.norm_eq_abs, abs_of_nonneg h, h]
  simp only [kernel, pt, ← sub_sub]
  apply sub_eq_iff_eq_add.mp
  change (∑' k, f k) - (∑' k, g k) = _
  rw [← hf.tsum_sub hg, tsum_eq_single (0 : Index)]
  · by_cases h : i = j <;> simp [g, f, h, per]
  · intro k hk
    simp [g, hk]

theorem kernel_sum_eq {a : ℝ} (ha : 0 < a) :
    (∑ i, ∑ j, X.kernel a (X.rep i - X.rep j)) / X.m =
      1 + X.energy a := by
  have hm : (X.m : ℝ) ≠ 0 := by exact_mod_cast X.pos.ne'
  have hd : (∑ i : Fin X.m, ∑ j : Fin X.m,
      if i = j then (1 : ℝ) else 0) = X.m := by simp
  simp only [X.kernel_rep_sub_rep ha, Finset.sum_add_distrib, hd,
    add_div, div_self hm, energy]

variable (T : Finset (Fin X.m))

/-- Restrict both endpoints while retaining the original population below. -/
theorem retained_kernel_le {a : ℝ} (ha : 0 < a) :
    (∑ i ∈ T, ∑ j ∈ T, X.kernel a (X.rep i - X.rep j)) / X.m ≤
      1 + X.energy a := by
  rw [← X.kernel_sum_eq ha]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ i ∈ T, ∑ j, X.kernel a (X.rep i - X.rep j) :=
      Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
          fun j _ _ => X.kernel_nonneg a _
    _ ≤ _ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        fun i _ _ => Finset.sum_nonneg fun j _ => X.kernel_nonneg a _

variable {G : Type*} (q : Fin X.m → G)

/-- Occupations count representative indices with multiplicity. -/
def retainedCount (x : G) : ℕ :=
  (T.filter fun i => q i = x).card

variable [Fintype G]

theorem sum_retainedCount_mul (u : G → ℝ) :
    (∑ x, (X.retainedCount T q x : ℝ) * u x) = ∑ i ∈ T, u (q i) := by
  simp only [retainedCount, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem sum_retainedCount :
    (∑ x, (X.retainedCount T q x : ℝ)) = T.card := by
  simpa using X.sum_retainedCount_mul T q (fun _ => 1)

variable [AddCommGroup G] (k : G → ℝ)

theorem sum_retainedCount_pairs :
    (∑ x, ∑ y, (X.retainedCount T q x : ℝ) *
      (X.retainedCount T q y : ℝ) * k (x - y)) =
      ∑ i ∈ T, ∑ j ∈ T, k (q i - q j) := by
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [X.sum_retainedCount_mul T q
    (fun x => ∑ y, (X.retainedCount T q y : ℝ) * k (x - y))]
  exact Finset.sum_congr rfl fun i _ =>
    X.sum_retainedCount_mul T q (fun y => k (q i - y))

/-- The finite convolution bound for any realization of the retained pairs. -/
theorem retainedCount_energy_le {a : ℝ} (ha : 0 < a)
    (hk : ∀ i ∈ T, ∀ j ∈ T,
      k (q i - q j) = X.kernel a (X.rep i - X.rep j)) :
    (∑ x, ∑ y, (X.retainedCount T q x : ℝ) *
      (X.retainedCount T q y : ℝ) * k (x - y)) / X.m ≤
      1 + X.energy a := by
  rw [X.sum_retainedCount_pairs T q k]
  refine le_trans ?_ (X.retained_kernel_le T ha)
  refine div_le_div_of_nonneg_right (le_of_eq ?_) (Nat.cast_nonneg _)
  exact Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun j hj => hk i hi j hj

end Cell
end Periodic
