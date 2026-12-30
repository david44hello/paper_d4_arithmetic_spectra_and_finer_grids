-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Quantize

@[expose] public section
noncomputable section
namespace Periodic

open scoped RealInnerProductSpace

theorem dot2_polarization (x y : E4) :
    dot2 x y = ‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2 := by
  rw [dot2, norm_sub_sq_real]
  ring

theorem near_dot2_of_near_sq {X : Set E4} (h0 : 0 ∈ X)
    (hX : ∀ x ∈ X, ∀ y ∈ X, Near 0.0001 (‖x - y‖ ^ 2)) :
    ∀ x ∈ X, ∀ y ∈ X, Near 0.0003 (dot2 x y) := by
  have hn (x : E4) (hx : x ∈ X) : Near 0.0001 (‖x‖ ^ 2) := by
    simpa only [sub_zero] using hX x hx 0 h0
  intro x hx y hy
  rw [dot2_polarization,
    show (0.0003 : ℝ) = 0.0001 + 0.0001 + 0.0001 by norm_num]
  exact ((hn x hx).add (hn y hy)).sub (hX x hx y hy)

private theorem whole_zero_of_small {x : ℝ} (h : Whole x)
    (hx : |x| < 1) : x = 0 := by
  obtain ⟨n, rfl⟩ := h
  have hn : |n| < (1 : ℤ) := by exact_mod_cast hx
  rw [abs_lt] at hn
  rw [show n = 0 by omega, Int.cast_zero]

private theorem whole_of_twice {x : ℝ} (hx : Near 0.0001 x)
    (h₂ : Whole (2 * x)) : Whole x := by
  obtain ⟨n, hn⟩ := hx
  have hi : Whole (2 * (n : ℝ)) := ⟨2 * n, by simp⟩
  have he := whole_zero_of_small (h₂.sub hi) (by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left hn
      (by norm_num : (0 : ℝ) ≤ 2)).trans_lt (by norm_num))
  exact ⟨n, by linarith only [he]⟩

private theorem sub_error_bound {x y a b : ℝ}
    (hx : |x| ≤ a) (hy : |y| ≤ b) : |x - y| ≤ a + b := by
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hx, abs_le.mp hy]

private def shiftCoeff (i j : Fin 110) : ℤ :=
  5 * ((i.val : ℤ) - j.val)

private theorem shiftCoeff_le (i j : Fin 110) :
    |(shiftCoeff i j : ℝ)| ≤ 545 := by
  have h : |shiftCoeff i j| ≤ (545 : ℤ) := by
    rw [abs_le, shiftCoeff]
    omega
  exact_mod_cast h

private theorem shiftCoeff_ge {i j : Fin 110} (hij : i ≠ j) :
    5 ≤ |(shiftCoeff i j : ℝ)| := by
  have h : (5 : ℤ) ≤ |shiftCoeff i j| := by
    by_contra! hlt
    rw [abs_lt, shiftCoeff] at hlt
    have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
    omega
  exact_mod_cast h

/-- Section 6. Global integrality from the packing and spectral bounds. -/
theorem global_integrality (X : Set E4) (h0 : 0 ∈ X)
    (hX : ∀ x ∈ X, ∀ y ∈ X, Near 0.0001 (‖x - y‖ ^ 2))
    (hpack : ∀ a : Fin 110 → E4,
      (∀ i j, i ≠ j → ∀ x ∈ X, ∀ y ∈ X, x + a i ≠ y + a j) →
      (∀ i j, ∀ x ∈ X, ∀ y ∈ X, x + a i ≠ y + a j →
        1 / 2 ≤ ‖x + a i - (y + a j)‖) → False)
    (hspec : ∀ w : E4, 0 < ‖w‖ → ‖w‖ < 1 / 2 →
      ∃ t ∈ X, ¬ Near 0.24 (dot2 w t)) :
    ∀ x ∈ X, ∀ y ∈ X, Whole (‖x - y‖ ^ 2) := by
  let e (x y : E4) : ℝ := dot2 x y - round (dot2 x y)
  let S : Set ℝ := {r | ∃ x ∈ X, ∃ y ∈ X, r = |e x y|}
  let δ := sSup S
  have hne : S.Nonempty := ⟨|e 0 0|, 0, h0, 0, h0, rfl⟩
  have hub : ∀ r ∈ S, r ≤ 0.0003 := by
    rintro r ⟨x, hx, y, hy, rfl⟩
    obtain ⟨n, hn⟩ := near_dot2_of_near_sq h0 hX x hx y hy
    exact (round_le (dot2 x y) n).trans hn
  have hb : BddAbove S := ⟨0.0003, fun _ hr => hub _ hr⟩
  have hδ : δ ≤ 0.0003 := csSup_le hne hub
  have hle (x : E4) (hx : x ∈ X) (y : E4) (hy : y ∈ X) :
      |e x y| ≤ δ :=
    le_csSup hb ⟨x, hx, y, hy, rfl⟩
  have hzero : δ ≤ 0 := by
    by_contra! hp
    obtain ⟨r, hr, hlarge⟩ : ∃ r ∈ S, δ / 2 < r := by
      by_contra! h
      exact (half_lt_self hp).not_ge (csSup_le hne h)
    obtain ⟨u, hu, v, hv, rfl⟩ := hr
    let a (i : Fin 110) : E4 := ((5 : ℝ) * i.val) • u
    -- Signed error of a difference of translated sites.
    have transfer (i j : Fin 110) (x y t : E4) :
        Whole ((shiftCoeff i j : ℝ) * e u t - (e y t - e x t) -
          dot2 (x + a i - (y + a j)) t) := by
      refine ⟨round (dot2 y t) - round (dot2 x t) -
        shiftCoeff i j * round (dot2 u t), ?_⟩
      simp only [e, a, shiftCoeff, dot2, inner_sub_left, inner_add_left,
        real_inner_smul_left]
      push_cast
      ring
    have bound (i j : Fin 110) (x : E4) (hx : x ∈ X)
        (y : E4) (hy : y ∈ X) (t : E4) (ht : t ∈ X) :
        |(shiftCoeff i j : ℝ) * e u t - (e y t - e x t)| ≤ 0.24 := by
      have hm : |(shiftCoeff i j : ℝ) * e u t| ≤ 545 * 0.0003 := by
        rw [abs_mul]
        exact mul_le_mul (shiftCoeff_le i j) ((hle u hu t ht).trans hδ)
          (abs_nonneg _) (by norm_num)
      exact (sub_error_bound hm (sub_error_bound
        ((hle y hy t ht).trans hδ) ((hle x hx t ht).trans hδ))).trans
          (by norm_num)
    refine hpack a ?_ ?_
    · -- A coincidence forces an integer of absolute value below one.
      intro i j hij x hx y hy hxy
      have h := transfer i j x y v
      rw [hxy, sub_self, show dot2 0 v = 0 by simp [dot2], sub_zero] at h
      have he := sub_eq_zero.mp (whole_zero_of_small h
        ((bound i j x hx y hy v hv).trans_lt (by norm_num)))
      have hd := sub_error_bound (hle y hy v hv) (hle x hx v hv)
      rw [← he, abs_mul] at hd
      have hm := mul_le_mul_of_nonneg_right (shiftCoeff_ge hij)
        (abs_nonneg (e u v))
      linarith only [hm, hd, hp, hlarge]
    · -- The spectral hypothesis excludes every short nonzero difference.
      intro i j x hx y hy hxy
      by_contra! hshort
      obtain ⟨t, ht, hbad⟩ := hspec _
        (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) hshort
      apply hbad
      apply (near_iff (transfer i j x y t)).mp
      exact ⟨0, by simpa only [Int.cast_zero, sub_zero] using (bound i j x hx y hy t ht)⟩
  have hd (x : E4) (hx : x ∈ X) (y : E4) (hy : y ∈ X) :
      Whole (dot2 x y) := by
    have he : e x y = 0 :=
      abs_eq_zero.mp (le_antisymm ((hle x hx y hy).trans hzero) (abs_nonneg _))
    exact ⟨round (dot2 x y), sub_eq_zero.mp he⟩
  have hn (x : E4) (hx : x ∈ X) : Whole (‖x‖ ^ 2) := by
    have h := hd x hx x hx
    rw [dot2, real_inner_self_eq_norm_sq] at h
    apply whole_of_twice _ h
    simpa only [sub_zero] using hX x hx 0 h0
  intro x hx y hy
  have h := hd x hx y hy
  rw [dot2_polarization] at h
  simpa only [sub_sub_cancel] using ((hn x hx).add (hn y hy)).sub h

end Periodic
