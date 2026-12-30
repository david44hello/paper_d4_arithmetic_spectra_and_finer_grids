-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Statements
public import AllOrdersGap.Sec3VertexLP

/-!
# Numerical consequences of the flag

These are the scalar calculations for the minimum bounds, the area bound,
and the eight rows in the integer normalization used by the vertex proof.
-/

@[expose] public section
noncomputable section
namespace AllOrdersGap.Sec3Projections

open scoped InnerProductSpace
open Module

open Sec3VertexLP

/-- The three minimum estimates and the last LP row. -/
lemma minimum_bounds {N a b c d : ℝ} (hn : 0 < N)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (det : 4 * N ^ 2 * (a*b*c*d) = 1)
    (g4 : a ^ 4 ≤ 4 * (a*b*c*d))
    (g3 : b ^ 3 ≤ 2 * (b*c*d))
    (g2 : 3 * c ^ 2 ≤ 4 * (c*d)) :
    a ≤ 1 / Real.sqrt N ∧ b ^ 3 ≤ 1 / (2 * (N ^ 2 * a)) ∧
    c ^ 2 ≤ 1 / (3 * (N ^ 2 * a) * b) ∧ 7 * b ≤ 5 * (c + d) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have h1 : (a * Real.sqrt N) ^ 4 ≤ 1 := by
      rw [mul_pow,show 4 = 2 * 2 by decide,pow_mul (Real.sqrt N),Real.sq_sqrt hn.le]
      change a ^ 4 * N ^ 2 ≤ 1
      linarith only [det,mul_le_mul_of_nonneg_left g4 (sq_nonneg N)]
    by_contra! h
    exact (one_lt_pow₀ h (by decide : (4 : ℕ) ≠ 0)).not_ge h1
  · rw [le_div_iff₀ (by positivity)]
    linarith only [det,mul_le_mul_of_nonneg_left g3 (show 0 ≤ 2 * (N ^ 2 * a) by positivity)]
  · rw [le_div_iff₀ (by positivity)]
    linarith only [det,mul_le_mul_of_nonneg_left g2 (show 0 ≤ N ^ 2 * a * b by positivity)]
  · have h : b ^ 2 ≤ 2 * (c*d) := by
      apply le_of_mul_le_mul_left _ hb
      linarith only [g3]
    by_contra! h'
    have hh := pow_lt_pow_left₀ h' (by positivity) (by decide : (2 : ℕ) ≠ 0)
    nlinarith only [hh,h,sq_nonneg (c-d),sq_nonneg b]

lemma section_area {N Q a b c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (det : 4 * N ^ 2 * (a*b*c*d) = 1)
    (area : 3 * Q ^ 2 * (c*d) ≤ 1) (hQ : 35 ≤ Q) :
    N ^ 2 * a * b ≥ 3 * 35 ^ 2 / 4 := by
  have hsq := pow_le_pow_left₀ (by norm_num) hQ 2
  apply le_of_mul_le_mul_right _ (mul_pos hc hd)
  linarith only [det,area,mul_le_mul_of_nonneg_right hsq (mul_pos hc hd).le]

/-- Written in reverse rounding order, each of the first four rows is the
lower bound for the remaining cost after subtracting the accumulated errors. -/
lemma rows_feasible {i j k l : ℕ} {a b c d : ℝ}
    (h1 : 1/8 - ((1+i : ℕ) : ℝ)^2 * a / 4 < 31/250)
    (h2 : 1/8 - ((1+i : ℕ) : ℝ)^2 * a / 4 - ((1+j : ℕ) : ℝ)^2 * b / 4 ≤
      if 0 < k+l then 19/180 else 17/144)
    (h3 : 1/8 - ((1+i : ℕ) : ℝ)^2 * a / 4 - ((1+j : ℕ) : ℝ)^2 * b / 4 -
      ((1+k : ℕ) : ℝ)^2 * c / 4 ≤ if 0 < l then 1/50 else 1/16)
    (h4 : 1/8 - ((1+i : ℕ) : ℝ)^2 * a / 4 - ((1+j : ℕ) : ℝ)^2 * b / 4 -
      ((1+k : ℕ) : ℝ)^2 * c / 4 - ((1+l : ℕ) : ℝ)^2 * d / 4 ≤ 0)
    (hab : 3*a ≤ 4*b) (hbc : 3*b ≤ 4*c) (hcd : 3*c ≤ 4*d) (hbd : 7*b ≤ 5*(c+d)) :
    Feasible ![i,j,k,l] ![a,b,c,d] := by
  intro r
  fin_cases r <;>
    simp only [lpMat,lpRhs,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val,Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_natCast,
      Int.cast_neg,Int.cast_zero,zero_mul,add_zero,zero_add]
  · linarith only [h1]
  · change ((if 0 < k+l then 350 else 125 : ℤ) : ℝ) ≤ _
    split_ifs at h2 ⊢ <;> simp only [Int.cast_ofNat] <;> linarith only [h2]
  · change ((if 0 < l then 1890 else 1125 : ℤ) : ℝ) ≤ _
    split_ifs at h3 ⊢ <;> simp only [Int.cast_ofNat] <;> linarith only [h3]
  · linarith only [h4]
  · linarith only [hab]
  · linarith only [hbc]
  · linarith only [hcd]
  · linarith only [hbd]

lemma dist_le_of_bounds {S : Set E4} {x : E4} {n : ℕ} {a b : ℝ}
    (hl : ProjDistSqGe S x n a) (hu : ProjDistSqLe S x n b) : a ≤ b := by
  obtain ⟨k,hk,z,hz,h⟩ := hu
  exact (hl k hk z hz).trans h

end AllOrdersGap.Sec3Projections
