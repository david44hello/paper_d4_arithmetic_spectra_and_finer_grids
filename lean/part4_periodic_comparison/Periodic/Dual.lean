-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

public import Periodic.Quantize
public import Periodic.Parity

@[expose] public section

noncomputable section

namespace Periodic

open scoped RealInnerProductSpace

private theorem dual_inner_coords (x z : E4) :
    ⟪x, z⟫ = ∑ i, x i * z i := by
  have h := norm_sub_sq_real x z
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, sub_sq,
    mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at h
  linarith only [h]

theorem inP_iff_dual (x : E4) :
    InP x ↔ ∀ z : E4, InD z → Whole ⟪x, z⟫ := by
  constructor
  · rintro hx z ⟨n, hn, k, hk⟩
    rw [dual_inner_coords]
    rcases hx with hx | hx
    · choose a ha using hx
      refine ⟨∑ i, a i * n i, ?_⟩
      simp only [ha, hn, Int.cast_sum, Int.cast_mul]
    · choose a ha using hx
      have hs : (∑ i, (n i : ℝ)) = (k : ℝ) + k := by
        exact_mod_cast hk
      refine ⟨(∑ i, a i * n i) + k, ?_⟩
      simp only [ha, hn, add_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Int.cast_add, Int.cast_sum, Int.cast_mul, hs]
      ring
  · intro hx
    have pair (i : Fin 4) : ∃ k : ℤ, x i + x 0 = k := by
      let n : Fin 4 → ℤ := fun j =>
        (if j = i then 1 else 0) + (if j = 0 then 1 else 0)
      let z : E4 := WithLp.toLp 2 (fun j => (n j : ℝ))
      have hz : InD z :=
        ⟨n, fun _ => rfl, 1, by simp [n, Finset.sum_add_distrib]⟩
      have h := hx z hz
      rw [dual_inner_coords] at h
      change Whole (∑ j, x j * (n j : ℝ)) at h
      simp only [n, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_add,
        mul_ite, mul_zero, mul_one, Finset.sum_add_distrib, Fintype.sum_ite_eq'] at h
      exact h
    choose k hk using pair
    obtain ⟨a, ha⟩ : ∃ a : ℤ, k 0 = 2 * a ∨ k 0 = 2 * a + 1 :=
      ⟨k 0 / 2, by omega⟩
    have h0 := hk 0
    rcases ha with ha | ha <;> rw [ha] at h0 <;> push_cast at h0
    · exact Or.inl fun i => ⟨k i - a, by
        push_cast
        linarith only [h0, hk i]⟩
    · exact Or.inr fun i => ⟨k i - a - 1, by
        push_cast
        linarith only [h0, hk i]⟩

theorem inD_of_two {z : E4} (hz : InP z) (htwo : ‖z‖ ^ 2 = 2) :
    InD z := by
  rcases hz with hz | hz
  all_goals
    choose n hn using hz
    have hd : (2 : ℤ) ∣ ∑ i, n i * (n i + 1) :=
      Finset.dvd_sum fun i _ => Int.two_dvd_mul_add_one (n i)
  · have hsq : ‖z‖ ^ 2 = ((∑ i, n i ^ 2 : ℤ) : ℝ) := by
      simp only [EuclideanSpace.real_norm_sq_eq, hn, Int.cast_sum, Int.cast_pow]
    have hs : ∑ i, n i ^ 2 = 2 := by
      exact_mod_cast hsq.symm.trans htwo
    simp only [mul_add, mul_one, ← sq, Finset.sum_add_distrib, hs] at hd
    exact ⟨n, hn, (∑ i, n i) / 2, by omega⟩
  · have hsq : ‖z‖ ^ 2 = (((∑ i, n i * (n i + 1)) + 1 : ℤ) : ℝ) := by
      simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, hn]
      push_cast
      ring
    have hs : (∑ i, n i * (n i + 1)) + 1 = 2 := by
      exact_mod_cast hsq.symm.trans htwo
    exfalso
    omega

end Periodic

end
