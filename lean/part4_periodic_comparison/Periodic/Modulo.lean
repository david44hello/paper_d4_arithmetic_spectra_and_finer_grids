-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Mathlib

@[expose] public section

noncomputable section

namespace Periodic

variable {s t x y : ℝ}

theorem Near.add (hx : Near s x) (hy : Near t y) : Near (s + t) (x + y) := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  refine ⟨m + n, ?_⟩
  rw [Int.cast_add, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hm hn)

theorem Near.sub (hx : Near s x) (hy : Near t y) : Near (s + t) (x - y) := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  refine ⟨m - n, ?_⟩
  rw [Int.cast_sub, abs_le]
  constructor <;> linarith only [abs_le.mp hm, abs_le.mp hn]

theorem Near.congr (hx : Near t x) (hxy : ∃ z : ℤ, x - y = z) : Near t y := by
  obtain ⟨z, hz⟩ := hxy
  have hd : Near 0 (x - y) := ⟨z, by simp [hz]⟩
  simpa only [add_zero, sub_sub_cancel] using hx.sub hd

private theorem int_eq_of_abs_sub_lt_one {a b : ℤ}
    (h : |(a : ℝ) - b| < 1) : a = b := by
  have hl : (-1 : ℤ) < a - b := by exact_mod_cast (abs_lt.mp h).1
  have hu : a - b < 1 := by exact_mod_cast (abs_lt.mp h).2
  omega

theorem exists_int_of_near_nat_mul
    (h : ∀ n : ℕ, Near t (n * x)) (ht : t < 1 / 3) :
    ∃ z : ℤ, x = z := by
  obtain ⟨z, hz⟩ : Near t x := by simpa using h 1
  refine ⟨z, ?_⟩
  have hmul (n : ℕ) : |(n : ℝ) * x - (((n : ℤ) * z : ℤ) : ℝ)| ≤ t := by
    induction n with
    | zero => simpa using (abs_nonneg _).trans hz
    | succ n ih =>
      obtain ⟨m, hm⟩ := h n.succ
      have step : m - (n : ℤ) * z = z := by
        apply int_eq_of_abs_sub_lt_one
        rw [Int.cast_sub, abs_lt]
        rw [Nat.cast_succ, add_mul, one_mul] at hm
        constructor <;> linarith only [ht, abs_le.mp hm, abs_le.mp ih, abs_le.mp hz]
      have he : m = (n.succ : ℤ) * z := by
        rw [Nat.cast_succ, add_mul, one_mul, add_comm]
        exact sub_eq_iff_eq_add.mp step
      rwa [he] at hm
  by_contra hne
  have hp : 0 < |x - (z : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (t / |x - (z : ℝ)|)
  have hb := hmul n
  rw [Int.cast_mul, Int.cast_natCast, ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg n)] at hb
  exact (not_le_of_gt ((div_lt_iff₀ hp).mp hn)) hb

theorem Near.int_of_four_mul (hx : Near 0.000001 x)
    (h4 : ∃ m : ℤ, 4 * x = m) : ∃ z : ℤ, x = z := by
  obtain ⟨z, hz⟩ := hx
  obtain ⟨m, hm⟩ := h4
  have he : m = 4 * z := by
    apply int_eq_of_abs_sub_lt_one
    rw [abs_lt]
    push_cast
    have hb := abs_le.mp hz
    norm_num at hb
    constructor <;> linarith only [hm, hb]
  rw [he, Int.cast_mul] at hm
  norm_num at hm
  exact ⟨z, by linarith only [hm]⟩

end Periodic
