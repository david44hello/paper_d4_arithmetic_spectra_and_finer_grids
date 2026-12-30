-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.Probes

@[expose] public section
noncomputable section
namespace Periodic

open Filter
open scoped Classical Topology

theorem finite_test_bound_of_linear_growth
    {Z : ℕ → Samples → ℝ} {f : Samples → ℝ} {F : Set Samples} {C : ℝ}
    (hZ : ∀ i x, 0 ≤ Z i x)
    (hf : ∀ x, 0 ≤ f x)
    (hcompact : ∀ u : ℕ → Samples, (∀ n, u n ∉ F) →
      (∀ i, Tendsto (fun n => Z i (u n)) atTop (𝓝 0)) →
      ∃ n, f (u n) = 0)
    (hbound : ∀ x, f x ≤ C * (1 + Z 0 x)) :
    ∃ k : ℕ, 0 < k ∧ ∃ K : ℝ, 0 < K ∧
      ∀ x, f x ≤ K * (F.indicator (1 : Samples → ℝ) x +
        ∑ i ∈ Finset.range k, Z i x) := by
  have hA : 0 < max C 1 := zero_lt_one.trans_le (le_max_right C 1)
  have hb (x : Samples) : f x ≤ max C 1 * (1 + Z 0 x) :=
    (hbound x).trans (mul_le_mul_of_nonneg_right (le_max_left C 1)
      (add_nonneg zero_le_one (hZ 0 x)))
  refine finite_test_bound (C := max C 1 * 2) hZ hcompact hf
    (mul_pos hA (by norm_num)) ?_ ?_
  · intro x hx
    refine (hb x).trans (mul_le_mul_of_nonneg_left ?_ hA.le)
    linarith only [hx]
  · intro x hx
    rw [mul_assoc, two_mul]
    exact (hb x).trans (mul_le_mul_of_nonneg_left (add_le_add hx le_rfl) hA.le)

theorem cubeCost_le_finite_probes
    (g : ℕ → SchwartzMap E4 ℂ) (ε L₀ : ℝ) {C : ℝ}
    (hcompact : ∀ u : ℕ → Samples,
      (∀ n, ¬ (u n).1.val.F L₀ (u n).2) →
      (∀ i, Tendsto (fun n => (u n).1.val.probe (g i) (u n).2)
        atTop (𝓝 0)) →
      ∃ n, (u n).1.val.cubeCost ε (u n).2 = 0)
    (hbound : ∀ x : Samples, x.1.val.cubeCost ε x.2 ≤
      C * (1 + x.1.val.probe (g 0) x.2)) :
    ∃ k : ℕ, 0 < k ∧ ∃ K : ℝ, 0 < K ∧
      ∀ x : Samples, x.1.val.cubeCost ε x.2 ≤ K *
        ({s : Samples | s.1.val.F L₀ s.2}.indicator (1 : Samples → ℝ) x +
          ∑ i ∈ Finset.range k, x.1.val.probe (g i) x.2) := by
  refine finite_test_bound_of_linear_growth
    (Z := fun i x => x.1.val.probe (g i) x.2)
    (f := fun x => x.1.val.cubeCost ε x.2)
    (F := {x : Samples | x.1.val.F L₀ x.2})
    (fun i x => x.1.val.probe_nn (g i) x.2) ?_ hcompact hbound
  intro x
  unfold Cell.cubeCost
  split <;> positivity

theorem closePair_le_finite_probes
    (g : ℕ → SchwartzMap E4 ℂ) (L₀ : ℝ)
    (hcompact : ∀ u : ℕ → Samples,
      (∀ i, Tendsto (fun n => (u n).1.val.probe (g i) (u n).2)
        atTop (𝓝 0)) →
      ∃ n, ¬ (u n).1.val.closePair L₀ (u n).2) :
    ∃ k : ℕ, 0 < k ∧ ∃ K : ℝ, 0 < K ∧
      ∀ x : Samples, (if x.1.val.closePair L₀ x.2 then (1 : ℝ) else 0) ≤
        K * ∑ i ∈ Finset.range k, x.1.val.probe (g i) x.2 := by
  obtain ⟨k, hk, K, hK, h⟩ := finite_test_bound_of_linear_growth
    (Z := fun i x => x.1.val.probe (g i) x.2)
    (f := fun x => if x.1.val.closePair L₀ x.2 then 1 else 0)
    (F := ∅) (C := 1)
    (fun i x => x.1.val.probe_nn (g i) x.2)
    (fun x => by split <;> norm_num)
    (fun u _ hu => by
      obtain ⟨n, hn⟩ := hcompact u hu
      exact ⟨n, ite_eq_right hn⟩)
    (fun x => by
      rw [one_mul]
      have hz := x.1.val.probe_nn (g 0) x.2
      split <;> linarith)
  exact ⟨k, hk, K, hK, fun x => by simpa [Set.indicator] using h x⟩

end Periodic
end
