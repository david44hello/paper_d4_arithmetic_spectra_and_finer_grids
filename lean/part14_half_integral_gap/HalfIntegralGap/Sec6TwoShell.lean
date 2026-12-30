-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HalfIntegralGap.Statements
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 6 (Part 1): Analytic Two-Shell Lemma (`TwoShellLemmaStmt`)

Proves `two_shell_lemma : TwoShellLemmaStmt` (§6) with zero external hypotheses:
- Equivalence of the exponential two-shell sum `FTwoShellExp` and the cosine polynomial
  `FTwoShell x = (1/2) ∑ c_i² + 2 ∑_{i<j} c_i c_j + 2 ∏ c_i`.
- `FTwoShell 0 = 16`.
- For every `x ∈ ℝ⁴` at distance `≥ 1/2` from `P = D*`, `FTwoShell x ≤ 0`, with equality
  if and only if `x ∈ (P/2) \ P`.
-/

@[expose] public section
noncomputable section

namespace HalfIntegralGap.Sec6TwoShell

open Real MeasureTheory
open scoped InnerProductSpace Classical

/-! ## Part 1: Equivalence of Exponential Two-Shell Sum and Cosine Form -/

private def shell2List : List (Fin 4 → ℤ) :=
  [ ![1, 1, 0, 0], ![1, -1, 0, 0], ![-1, 1, 0, 0], ![-1, -1, 0, 0],
    ![1, 0, 1, 0], ![1, 0, -1, 0], ![-1, 0, 1, 0], ![-1, 0, -1, 0],
    ![1, 0, 0, 1], ![1, 0, 0, -1], ![-1, 0, 0, 1], ![-1, 0, 0, -1],
    ![0, 1, 1, 0], ![0, 1, -1, 0], ![0, -1, 1, 0], ![0, -1, -1, 0],
    ![0, 1, 0, 1], ![0, 1, 0, -1], ![0, -1, 0, 1], ![0, -1, 0, -1],
    ![0, 0, 1, 1], ![0, 0, 1, -1], ![0, 0, -1, 1], ![0, 0, -1, -1] ]

private def shell4List : List (Fin 4 → ℤ) :=
  [ ![2, 0, 0, 0], ![-2, 0, 0, 0], ![0, 2, 0, 0], ![0, -2, 0, 0],
    ![0, 0, 2, 0], ![0, 0, -2, 0], ![0, 0, 0, 2], ![0, 0, 0, -2],
    ![1, 1, 1, 1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, 1, -1, -1],
    ![1, -1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1], ![1, -1, -1, -1],
    ![-1, 1, 1, 1], ![-1, 1, 1, -1], ![-1, 1, -1, 1], ![-1, 1, -1, -1],
    ![-1, -1, 1, 1], ![-1, -1, 1, -1], ![-1, -1, -1, 1], ![-1, -1, -1, -1] ]

private lemma shell2List_nodup : shell2List.Nodup := by decide
private lemma shell4List_nodup : shell4List.Nodup := by decide
private lemma d4Shell2Int_eq_list : d4Shell2Int = shell2List.toFinset := by decide
private lemma d4Shell4Int_eq_list : d4Shell4Int = shell4List.toFinset := by decide

private lemma cexp_add_cexp_neg (θ : ℝ) :
    Complex.exp (↑θ * Complex.I) + Complex.exp (↑(-θ) * Complex.I) = 2 * (Real.cos θ : ℂ) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_cos]
  ring

private lemma cexp_two_add_neg (θ : ℝ) :
    Complex.exp (↑(2 * θ) * Complex.I) + Complex.exp (↑(-(2 * θ)) * Complex.I) =
      4 * (Real.cos θ : ℂ) ^ 2 - 2 := by
  rw [cexp_add_cexp_neg, Real.cos_two_mul]
  push_cast; ring

private lemma FTwoShellExp_eq_FTwoShell (x : E4) :
    FTwoShellExp x = (FTwoShell x : ℂ) := by
  let e : Fin 4 → ℂ := fun i => Complex.exp (↑(2 * Real.pi * x i) * Complex.I)
  let em : Fin 4 → ℂ := fun i => Complex.exp (↑(-(2 * Real.pi * x i)) * Complex.I)
  let c : Fin 4 → ℂ := fun i => (Real.cos (2 * Real.pi * x i) : ℂ)
  have he : ∀ i : Fin 4, e i + em i = 2 * c i := fun i => cexp_add_cexp_neg (2 * Real.pi * x i)
  have he2 : ∀ i : Fin 4, e i * e i + em i * em i = 4 * c i ^ 2 - 2 := fun i => by
    have h1 : e i * e i = Complex.exp (↑(2 * (2 * Real.pi * x i)) * Complex.I) := by
      dsimp only [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : em i * em i = Complex.exp (↑(-(2 * (2 * Real.pi * x i))) * Complex.I) := by
      dsimp only [em]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, h2]; exact cexp_two_add_neg (2 * Real.pi * x i)
  have hterm : ∀ z : Fin 4 → ℤ,
      Complex.exp (2 * Real.pi * Complex.I * (⟪intVec z, x⟫_ℝ : ℂ)) =
        ∏ i : Fin 4, Complex.exp (↑((z i : ℝ) * (2 * Real.pi * x i)) * Complex.I) := by
    intro z
    rw [← Complex.exp_sum]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, intVec, Fin.sum_univ_four]
    push_cast; ring
  have h1p : ∀ i : Fin 4, Complex.exp (↑(((1 : ℤ) : ℝ) * (2 * Real.pi * x i)) * Complex.I) = e i := by
    intro i; simp [e]
  have h1m : ∀ i : Fin 4, Complex.exp (↑(((-1 : ℤ) : ℝ) * (2 * Real.pi * x i)) * Complex.I) = em i := by
    intro i; simp [em]
  have h0p : ∀ i : Fin 4, Complex.exp (↑(((0 : ℤ) : ℝ) * (2 * Real.pi * x i)) * Complex.I) = 1 := by
    intro i; simp
  have h2p : ∀ i : Fin 4, Complex.exp (↑(((2 : ℤ) : ℝ) * (2 * Real.pi * x i)) * Complex.I) = e i * e i := by
    intro i; dsimp only [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2m : ∀ i : Fin 4, Complex.exp (↑(((-2 : ℤ) : ℝ) * (2 * Real.pi * x i)) * Complex.I) = em i * em i := by
    intro i; dsimp only [em]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsum2 : ∑ z ∈ d4Shell2Int, Complex.exp (2 * Real.pi * Complex.I * (⟪intVec z, x⟫_ℝ : ℂ)) =
      4 * (c 0 * c 1 + c 0 * c 2 + c 0 * c 3 + c 1 * c 2 + c 1 * c 3 + c 2 * c 3) := by
    rw [d4Shell2Int_eq_list, List.sum_toFinset _ shell2List_nodup]
    simp only [shell2List, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hterm, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      h1p, h1m, h0p, mul_one, one_mul, add_zero]
    have h0 := he 0; have h1 := he 1; have h2 := he 2; have h3 := he 3
    have hfac :
      e 0 * e 1 + (e 0 * em 1 + (em 0 * e 1 + (em 0 * em 1 +
      (e 0 * e 2 + (e 0 * em 2 + (em 0 * e 2 + (em 0 * em 2 +
      (e 0 * e 3 + (e 0 * em 3 + (em 0 * e 3 + (em 0 * em 3 +
      (e 1 * e 2 + (e 1 * em 2 + (em 1 * e 2 + (em 1 * em 2 +
      (e 1 * e 3 + (e 1 * em 3 + (em 1 * e 3 + (em 1 * em 3 +
      (e 2 * e 3 + (e 2 * em 3 + (em 2 * e 3 + em 2 * em 3)))))))))))))))))))))) =
      (e 0 + em 0) * (e 1 + em 1) + (e 0 + em 0) * (e 2 + em 2) + (e 0 + em 0) * (e 3 + em 3) +
      (e 1 + em 1) * (e 2 + em 2) + (e 1 + em 1) * (e 3 + em 3) + (e 2 + em 2) * (e 3 + em 3) := by ring
    rw [hfac, h0, h1, h2, h3]; ring
  have hsum4 : ∑ z ∈ d4Shell4Int, Complex.exp (2 * Real.pi * Complex.I * (⟪intVec z, x⟫_ℝ : ℂ)) =
      4 * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2) - 8 + 16 * (c 0 * c 1 * c 2 * c 3) := by
    rw [d4Shell4Int_eq_list, List.sum_toFinset _ shell4List_nodup]
    simp only [shell4List, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hterm, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      h1p, h1m, h0p, h2p, h2m, mul_one, one_mul, add_zero]
    have h0 := he 0; have h1 := he 1; have h2 := he 2; have h3 := he 3
    have g0 := he2 0; have g1 := he2 1; have g2 := he2 2; have g3 := he2 3
    have hfac :
      e 0 * e 0 + (em 0 * em 0 + (e 1 * e 1 + (em 1 * em 1 +
      (e 2 * e 2 + (em 2 * em 2 + (e 3 * e 3 + (em 3 * em 3 +
      (e 0 * e 1 * e 2 * e 3 + (e 0 * e 1 * e 2 * em 3 +
      (e 0 * e 1 * em 2 * e 3 + (e 0 * e 1 * em 2 * em 3 +
      (e 0 * em 1 * e 2 * e 3 + (e 0 * em 1 * e 2 * em 3 +
      (e 0 * em 1 * em 2 * e 3 + (e 0 * em 1 * em 2 * em 3 +
      (em 0 * e 1 * e 2 * e 3 + (em 0 * e 1 * e 2 * em 3 +
      (em 0 * e 1 * em 2 * e 3 + (em 0 * e 1 * em 2 * em 3 +
      (em 0 * em 1 * e 2 * e 3 + (em 0 * em 1 * e 2 * em 3 +
      (em 0 * em 1 * em 2 * e 3 + em 0 * em 1 * em 2 * em 3)))))))))))))))))))))) =
      (e 0 * e 0 + em 0 * em 0) + (e 1 * e 1 + em 1 * em 1) +
      (e 2 * e 2 + em 2 * em 2) + (e 3 * e 3 + em 3 * em 3) +
      (e 0 + em 0) * (e 1 + em 1) * (e 2 + em 2) * (e 3 + em 3) := by ring
    rw [hfac, h0, h1, h2, h3, g0, g1, g2, g3]; ring
  unfold FTwoShellExp FTwoShell
  rw [hsum2, hsum4]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four]
  norm_num
  dsimp only [c]
  simp only [Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-! ## Part 2: `FTwoShell 0 = 16` and Symmetries -/

private def F4 (a b c d : ℝ) : ℝ :=
  let ca := Real.cos (2 * Real.pi * a)
  let cb := Real.cos (2 * Real.pi * b)
  let cc := Real.cos (2 * Real.pi * c)
  let cd := Real.cos (2 * Real.pi * d)
  (1 / 2) * (ca ^ 2 + cb ^ 2 + cc ^ 2 + cd ^ 2) +
  2 * (ca * cb + ca * cc + ca * cd + cb * cc + cb * cd + cc * cd) +
  2 * (ca * cb * cc * cd)

private lemma FTwoShell_eq_F4 (x : E4) :
    FTwoShell x = F4 (x 0) (x 1) (x 2) (x 3) := by
  unfold FTwoShell F4
  simp only [Fin.sum_univ_four, Fin.prod_univ_four]
  norm_num; ring

private lemma FTwoShell_zero : FTwoShell 0 = 16 := by
  rw [FTwoShell_eq_F4]; unfold F4; simp; norm_num

private def H4 (x : E4) : E4 :=
  WithLp.toLp 2
    ![(x 0 + x 1 + x 2 + x 3) / 2,
      (x 0 + x 1 - x 2 - x 3) / 2,
      (x 0 - x 1 + x 2 - x 3) / 2,
      (x 0 - x 1 - x 2 + x 3) / 2]

private lemma H4_norm_sq (x : E4) : ‖H4 x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, H4,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma H4_invol (x : E4) : H4 (H4 x) = x := by
  ext i
  fin_cases i <;> simp [H4, Fin.isValue] <;> ring

private lemma H4_smul (r : ℝ) (x : E4) : H4 (r • x) = r • H4 x := by
  ext i
  fin_cases i <;> simp [H4, Fin.isValue] <;> ring

private lemma H4_inner (x y : E4) : ⟪H4 x, y⟫_ℝ = ⟪x, H4 y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_four, H4,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma int_div_two_cast (n : ℤ) (h : n % 2 = 0) :
    ((n / 2 : ℤ) : ℝ) = (n : ℝ) / 2 := by
  have h1 : 2 * (n / 2) = n := by omega
  have h2 : (2 : ℝ) * ((n / 2 : ℤ) : ℝ) = (n : ℝ) := by exact_mod_cast h1
  linarith

private lemma H4_mem_P4_iff (x : E4) : H4 x ∈ P4 ↔ x ∈ P4 := by
  suffices h : ∀ y : E4, y ∈ P4 → H4 y ∈ P4 from
    ⟨fun hy => by rw [← H4_invol x]; exact h _ hy, h x⟩
  intro y hy
  rcases hy with ⟨z, hz⟩ | ⟨z, hz⟩
  · by_cases hev : Even (∑ i : Fin 4, z i)
    · left
      obtain ⟨k, hk⟩ := hev; simp only [Fin.sum_univ_four] at hk
      refine ⟨![(z 0 + z 1 + z 2 + z 3) / 2, (z 0 + z 1 - z 2 - z 3) / 2,
                (z 0 - z 1 + z 2 - z 3) / 2, (z 0 - z 1 - z 2 + z 3) / 2], fun i => ?_⟩
      fin_cases i <;> simp [H4, hz, Fin.isValue]
      · rw [int_div_two_cast _ (by omega)]; push_cast; ring
      · rw [int_div_two_cast _ (by omega)]; push_cast; ring
      · rw [int_div_two_cast _ (by omega)]; push_cast; ring
      · rw [int_div_two_cast _ (by omega)]; push_cast; ring
    · right
      have hodd : Odd (∑ i : Fin 4, z i) := Int.not_even_iff_odd.mp hev
      obtain ⟨k, hk⟩ := hodd; simp only [Fin.sum_univ_four] at hk
      refine ⟨![(z 0 + z 1 + z 2 + z 3 - 1) / 2, (z 0 + z 1 - z 2 - z 3 - 1) / 2,
                (z 0 - z 1 + z 2 - z 3 - 1) / 2, (z 0 - z 1 - z 2 + z 3 - 1) / 2], fun i => ?_⟩
      fin_cases i <;> simp [H4, hz, Fin.isValue]
      · rw [int_div_two_cast _ (by omega)]; push_cast; ring
      · rw [int_div_two_cast _ (by omega)]; push_cast; ring
      · rw [int_div_two_cast _ (by omega)]; push_cast; ring
      · rw [int_div_two_cast _ (by omega)]; push_cast; ring
  · by_cases hev : Even (∑ i : Fin 4, z i)
    · left
      obtain ⟨k, hk⟩ := hev; simp only [Fin.sum_univ_four] at hk
      refine ⟨![(z 0 + z 1 + z 2 + z 3 + 2) / 2, (z 0 + z 1 - z 2 - z 3) / 2,
                (z 0 - z 1 + z 2 - z 3) / 2, (z 0 - z 1 - z 2 + z 3) / 2], fun i => ?_⟩
      fin_cases i <;> simp [H4, hz, Fin.isValue]
      · rw [int_div_two_cast _ (by omega)]; push_cast; ring
      · rw [int_div_two_cast _ (by omega)]; push_cast; ring
      · rw [int_div_two_cast _ (by omega)]; push_cast; ring
      · rw [int_div_two_cast _ (by omega)]; push_cast; ring
    · right
      have hodd : Odd (∑ i : Fin 4, z i) := Int.not_even_iff_odd.mp hev
      obtain ⟨k, hk⟩ := hodd; simp only [Fin.sum_univ_four] at hk
      refine ⟨![(z 0 + z 1 + z 2 + z 3 + 1) / 2, (z 0 + z 1 - z 2 - z 3 - 1) / 2,
                (z 0 - z 1 + z 2 - z 3 - 1) / 2, (z 0 - z 1 - z 2 + z 3 - 1) / 2], fun i => ?_⟩
      fin_cases i <;> simp [H4, hz, Fin.isValue]
      · rw [int_div_two_cast _ (by omega)]; push_cast; ring
      · rw [int_div_two_cast _ (by omega)]; push_cast; ring
      · rw [int_div_two_cast _ (by omega)]; push_cast; ring
      · rw [int_div_two_cast _ (by omega)]; push_cast; ring

private def H4Int (z : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![(z 0 + z 1 + z 2 + z 3) / 2,
    (z 0 + z 1 - z 2 - z 3) / 2,
    (z 0 - z 1 + z 2 - z 3) / 2,
    (z 0 - z 1 - z 2 + z 3) / 2]

private lemma H4_intVec_even (z : Fin 4 → ℤ) (hz : (∑ i : Fin 4, z i) % 2 = 0) :
    H4 (intVec z) = intVec (H4Int z) := by
  simp only [Fin.sum_univ_four] at hz
  ext i
  fin_cases i <;> simp [H4, H4Int, intVec, Fin.isValue]
  · rw [int_div_two_cast _ (by omega)]; push_cast; ring
  · rw [int_div_two_cast _ (by omega)]; push_cast; ring
  · rw [int_div_two_cast _ (by omega)]; push_cast; ring
  · rw [int_div_two_cast _ (by omega)]; push_cast; ring

private lemma FTwoShell_H4 (x : E4) : FTwoShell (H4 x) = FTwoShell x := by
  suffices h : (FTwoShell (H4 x) : ℂ) = (FTwoShell x : ℂ) by exact_mod_cast h
  rw [← FTwoShellExp_eq_FTwoShell, ← FTwoShellExp_eq_FTwoShell]
  unfold FTwoShellExp
  have h2_map : d4Shell2Int.image H4Int = d4Shell2Int := by decide
  have h4_map : d4Shell4Int.image H4Int = d4Shell4Int := by decide
  have h2_inj : Set.InjOn H4Int d4Shell2Int := by
    intro a ha b hb hab; revert a ha b hb hab; decide
  have h4_inj : Set.InjOn H4Int d4Shell4Int := by
    intro a ha b hb hab; revert a ha b hb hab; decide
  have hs2 : ∑ z ∈ d4Shell2Int, Complex.exp (2 * Real.pi * Complex.I * (⟪intVec z, H4 x⟫_ℝ : ℂ)) =
      ∑ z ∈ d4Shell2Int, Complex.exp (2 * Real.pi * Complex.I * (⟪intVec z, x⟫_ℝ : ℂ)) := by
    conv_rhs => rw [← h2_map, Finset.sum_image h2_inj]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [← H4_inner, H4_intVec_even z (by revert z hz; decide)]
  have hs4 : ∑ z ∈ d4Shell4Int, Complex.exp (2 * Real.pi * Complex.I * (⟪intVec z, H4 x⟫_ℝ : ℂ)) =
      ∑ z ∈ d4Shell4Int, Complex.exp (2 * Real.pi * Complex.I * (⟪intVec z, x⟫_ℝ : ℂ)) := by
    conv_rhs => rw [← h4_map, Finset.sum_image h4_inj]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [← H4_inner, H4_intVec_even z (by revert z hz; decide)]
  rw [hs2, hs4]

private lemma FTwoShell_periodic_P4 (x w : E4) (hw : w ∈ P4) :
    FTwoShell (x + w) = FTwoShell x := by
  suffices h : (FTwoShell (x + w) : ℂ) = (FTwoShell x : ℂ) by exact_mod_cast h
  rw [← FTwoShellExp_eq_FTwoShell, ← FTwoShellExp_eq_FTwoShell]
  unfold FTwoShellExp
  have hinner_int : ∀ z : Fin 4 → ℤ, (∑ i : Fin 4, z i) % 2 = 0 →
      ∃ m : ℤ, ⟪intVec z, w⟫_ℝ = (m : ℝ) := by
    intro z hpar
    have hev : Even (∑ i : Fin 4, z i) := Int.even_iff.mpr hpar
    rcases hw with ⟨zw, hzw⟩ | ⟨zw, hzw⟩
    · refine ⟨∑ i : Fin 4, z i * zw i, ?_⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, intVec, hzw]
      push_cast; refine Finset.sum_congr rfl fun i _ => by ring
    · obtain ⟨k, hk⟩ := hev
      refine ⟨(∑ i : Fin 4, z i * zw i) + k, ?_⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, intVec, hzw]
      have hsum : (∑ i : Fin 4, (z i : ℝ)) = 2 * (k : ℝ) := by
        have : (∑ i : Fin 4, z i) = 2 * k := by omega
        exact_mod_cast this
      have hmul : ∑ i : Fin 4, ((zw i : ℝ) + 1 / 2) * (z i : ℝ) =
          (∑ i : Fin 4, (z i : ℝ) * (zw i : ℝ)) + (1 / 2) * (∑ i : Fin 4, (z i : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hmul, hsum]; push_cast; ring
  have hexp_eq : ∀ z : Fin 4 → ℤ, (∑ i : Fin 4, z i) % 2 = 0 →
      Complex.exp (2 * Real.pi * Complex.I * (⟪intVec z, x + w⟫_ℝ : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (⟪intVec z, x⟫_ℝ : ℂ)) := by
    intro z hpar
    obtain ⟨m, hm⟩ := hinner_int z hpar
    rw [inner_add_right, hm]
    have hsplit : 2 * Real.pi * Complex.I * ((⟪intVec z, x⟫_ℝ + (m : ℝ) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (⟪intVec z, x⟫_ℝ : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  congr 1
  · congr 1; congr 1
    exact Finset.sum_congr rfl fun z hz => hexp_eq z (by revert z hz; decide)
  · congr 1
    exact Finset.sum_congr rfl fun z hz => hexp_eq z (by revert z hz; decide)

/-! ## Part 3: Signed Permutations, Nearest Representative, and Chamber Reduction -/

private lemma P4_add {u v : E4} (hu : u ∈ P4) (hv : v ∈ P4) : u + v ∈ P4 := by
  rcases hu with ⟨zu, hzu⟩ | ⟨zu, hzu⟩ <;> rcases hv with ⟨zv, hzv⟩ | ⟨zv, hzv⟩
  · left; exact ⟨fun i => zu i + zv i, fun i => by simp [hzu i, hzv i]⟩
  · right; exact ⟨fun i => zu i + zv i, fun i => by simp [hzu i, hzv i]; ring⟩
  · right; exact ⟨fun i => zu i + zv i, fun i => by simp [hzu i, hzv i]; ring⟩
  · left; exact ⟨fun i => zu i + zv i + 1, fun i => by simp [hzu i, hzv i]; ring⟩

private lemma P4_neg {u : E4} (hu : u ∈ P4) : -u ∈ P4 := by
  rcases hu with ⟨zu, hzu⟩ | ⟨zu, hzu⟩
  · left; exact ⟨fun i => -zu i, fun i => by simp [hzu i]⟩
  · right; exact ⟨fun i => -zu i - 1, fun i => by simp [hzu i]; ring⟩

private lemma P4_sub {u v : E4} (hu : u ∈ P4) (hv : v ∈ P4) : u - v ∈ P4 := by
  rw [sub_eq_add_neg]; exact P4_add hu (P4_neg hv)

private lemma P4_signed_perm (x : E4) (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) :
    let y : E4 := WithLp.toLp 2 fun i => if ε i then x (σ i) else -x (σ i)
    (y ∈ P4 ↔ x ∈ P4) ∧ ((2 : ℝ) • y ∈ P4 ↔ (2 : ℝ) • x ∈ P4) ∧
    ‖y‖ ^ 2 = ‖x‖ ^ 2 ∧ FTwoShell y = FTwoShell x := by
  intro y
  have hP4 : ∀ v : E4,
      (WithLp.toLp 2 (fun i => if ε i then v (σ i) else -v (σ i)) : E4) ∈ P4 ↔ v ∈ P4 := by
    intro v
    have hfwd : ∀ (τ : Equiv.Perm (Fin 4)) (δ : Fin 4 → Bool) (u : E4), u ∈ P4 →
        (WithLp.toLp 2 (fun i => if δ i then u (τ i) else -u (τ i)) : E4) ∈ P4 := by
      intro τ δ u hu
      rcases hu with ⟨z, hz⟩ | ⟨z, hz⟩
      · left; refine ⟨fun i => if δ i then z (τ i) else -z (τ i), fun i => ?_⟩
        by_cases h : δ i <;> simp [h, hz]
      · right; refine ⟨fun i => if δ i then z (τ i) else -z (τ i) - 1, fun i => ?_⟩
        by_cases h : δ i <;> simp [h, hz]; ring
    constructor
    · intro hy
      have hback := hfwd σ.symm (fun i => ε (σ.symm i)) _ hy
      convert hback using 1
      ext i
      by_cases h : ε (σ.symm i) <;> simp [h]
    · exact hfwd σ ε v
  have h2y : (2 : ℝ) • y = WithLp.toLp 2 fun i => if ε i then ((2 : ℝ) • x) (σ i) else -((2 : ℝ) • x) (σ i) := by
    ext i; by_cases h : ε i <;> simp [y, h]
  have hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← Equiv.sum_comp σ (fun i => ‖x i‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : ε i <;> simp [y, h]
  have hF : FTwoShell y = FTwoShell x := by
    unfold FTwoShell
    have hcos : ∀ i : Fin 4, Real.cos (2 * Real.pi * y i) = Real.cos (2 * Real.pi * x (σ i)) := fun i => by
      by_cases h : ε i <;> simp [y, h, Real.cos_neg]
    simp_rw [hcos]
    have h1 : ∑ i : Fin 4, Real.cos (2 * Real.pi * x (σ i)) ^ 2 =
        ∑ i : Fin 4, Real.cos (2 * Real.pi * x i) ^ 2 :=
      Equiv.sum_comp σ (fun i => Real.cos (2 * Real.pi * x i) ^ 2)
    have h3 : ∏ i : Fin 4, Real.cos (2 * Real.pi * x (σ i)) =
        ∏ i : Fin 4, Real.cos (2 * Real.pi * x i) :=
      Equiv.prod_comp σ (fun i => Real.cos (2 * Real.pi * x i))
    have h2 : ∑ i : Fin 4, ∑ j : Fin 4,
          (if i < j then Real.cos (2 * Real.pi * x (σ i)) * Real.cos (2 * Real.pi * x (σ j)) else 0) =
        ∑ i : Fin 4, ∑ j : Fin 4,
          (if i < j then Real.cos (2 * Real.pi * x i) * Real.cos (2 * Real.pi * x j) else 0) := by
      have hsq : ∀ f : Fin 4 → ℝ,
          2 * (∑ i : Fin 4, ∑ j : Fin 4, if i < j then f i * f j else 0) =
            (∑ i : Fin 4, f i) ^ 2 - ∑ i : Fin 4, f i ^ 2 := fun f => by
        simp only [Fin.sum_univ_four]; norm_num; ring
      have hsum : ∑ i : Fin 4, Real.cos (2 * Real.pi * x (σ i)) =
          ∑ i : Fin 4, Real.cos (2 * Real.pi * x i) :=
        Equiv.sum_comp σ (fun i => Real.cos (2 * Real.pi * x i))
      have ha := hsq (fun i => Real.cos (2 * Real.pi * x (σ i)))
      have hb := hsq (fun i => Real.cos (2 * Real.pi * x i))
      rw [hsum, h1] at ha
      linarith
    rw [h1, h2, h3]
  exact ⟨hP4 x, by rw [h2y]; exact hP4 ((2 : ℝ) • x), hnorm, hF⟩

private lemma exists_nearest_P4 (x : E4) :
    ∃ w ∈ P4, ∀ u ∈ P4, ‖x - w‖ ^ 2 ≤ ‖x - u‖ ^ 2 := by
  let R : ℕ := ⌈2 * ‖x‖ + 2⌉₊
  let B : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(R : ℤ) - 1) ((R : ℤ) + 1)
  let S : Finset E4 :=
    B.image intVec ∪ B.image (fun z => WithLp.toLp 2 (fun i => (z i : ℝ) + 1 / 2))
  have hS_sub : ∀ w ∈ S, w ∈ P4 := by
    intro w hw
    rcases Finset.mem_union.mp hw with h1 | h2
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h1; left; exact ⟨z, fun _ => rfl⟩
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h2; right; exact ⟨z, fun _ => rfl⟩
  have h0S : (0 : E4) ∈ S := by
    apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨0, ?_, by ext i; simp [intVec]⟩
    simp only [B, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply]
    intro _; constructor <;> omega
  obtain ⟨w, hwS, hwmin⟩ := S.exists_min_image (fun u => ‖x - u‖ ^ 2) ⟨0, h0S⟩
  refine ⟨w, hS_sub w hwS, fun u hu => ?_⟩
  by_cases huS : u ∈ S
  · exact hwmin u huS
  · have hR : 2 * ‖x‖ + 2 ≤ (R : ℝ) := Nat.le_ceil _
    have hnorm_u : (R : ℝ) + 1 ≤ ‖u‖ := by
      have hex_big : ∃ i : Fin 4, (R : ℝ) + 1 ≤ |u i| := by
        rcases hu with ⟨z, hz⟩ | ⟨z, hz⟩
        · have hznot : z ∉ B := fun hzB => huS (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z, hzB, by ext i; exact (hz i).symm⟩))
          simp only [B, Fintype.mem_piFinset, Finset.mem_Icc, not_forall, not_and_or, not_le] at hznot
          obtain ⟨i, hi⟩ := hznot
          refine ⟨i, ?_⟩
          rw [hz i]
          rcases hi with hlt | hgt
          · have hz_le : z i ≤ -(R : ℤ) - 2 := by omega
            have h1 : (z i : ℝ) ≤ -((R : ℝ) + 2) := by
              have h2 : ((z i : ℤ) : ℝ) ≤ ((-(R : ℤ) - 2 : ℤ) : ℝ) := by exact_mod_cast hz_le
              push_cast at h2; linarith
            rw [abs_of_neg (by linarith [norm_nonneg x])]; linarith
          · have hz_ge : (R : ℤ) + 2 ≤ z i := by omega
            have h1 : (R : ℝ) + 2 ≤ (z i : ℝ) := by
              have h2 : (((R : ℤ) + 2 : ℤ) : ℝ) ≤ ((z i : ℤ) : ℝ) := by exact_mod_cast hz_ge
              push_cast at h2; linarith
            rw [abs_of_pos (by linarith [norm_nonneg x])]; linarith
        · have hznot : z ∉ B := fun hzB => huS (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hzB, by ext i; exact (hz i).symm⟩))
          simp only [B, Fintype.mem_piFinset, Finset.mem_Icc, not_forall, not_and_or, not_le] at hznot
          obtain ⟨i, hi⟩ := hznot
          refine ⟨i, ?_⟩
          rw [hz i]
          rcases hi with hlt | hgt
          · have hz_le : z i ≤ -(R : ℤ) - 2 := by omega
            have h1 : (z i : ℝ) ≤ -((R : ℝ) + 2) := by
              have h2 : ((z i : ℤ) : ℝ) ≤ ((-(R : ℤ) - 2 : ℤ) : ℝ) := by exact_mod_cast hz_le
              push_cast at h2; linarith
            rw [abs_of_neg (by linarith [norm_nonneg x])]; linarith
          · have hz_ge : (R : ℤ) + 2 ≤ z i := by omega
            have h1 : (R : ℝ) + 2 ≤ (z i : ℝ) := by
              have h2 : (((R : ℤ) + 2 : ℤ) : ℝ) ≤ ((z i : ℤ) : ℝ) := by exact_mod_cast hz_ge
              push_cast at h2; linarith
            rw [abs_of_pos (by linarith [norm_nonneg x])]; linarith
      obtain ⟨i, hi⟩ := hex_big
      exact hi.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i)
    have htri : ‖u‖ - ‖x‖ ≤ ‖x - u‖ := by
      have := norm_sub_norm_le u x; rw [norm_sub_rev] at this; linarith
    have hge : ‖x - 0‖ ≤ ‖x - u‖ := by rw [sub_zero]; linarith [norm_nonneg x, hR, hnorm_u, htri]
    exact (hwmin 0 h0S).trans (pow_le_pow_left₀ (norm_nonneg _) hge 2)

/-- Sorting 4 reals in descending order via an explicit permutation (6 comparisons). -/
private lemma exists_sort_desc4 (v : Fin 4 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 4),
      v (σ 0) ≥ v (σ 1) ∧ v (σ 1) ≥ v (σ 2) ∧ v (σ 2) ≥ v (σ 3) := by
  refine ⟨(Equiv.ofBijective (fun i : Fin 4 => Fin.rev i)
      ⟨Fin.rev_injective, Fin.rev_surjective⟩).trans (Tuple.sort v), ?_, ?_, ?_⟩
  · exact Tuple.monotone_sort v (by decide : Fin.rev (1 : Fin 4) ≤ Fin.rev 0)
  · exact Tuple.monotone_sort v (by decide : Fin.rev (2 : Fin 4) ≤ Fin.rev 1)
  · exact Tuple.monotone_sort v (by decide : Fin.rev (3 : Fin 4) ≤ Fin.rev 2)

/-- Reduce any `x` with `dist(x, P4) ≥ 1/2` to a chamber representative `(a, b, c, d)`
with `1/2 ≥ a ≥ b ≥ c ≥ d ≥ 0`, `a ≥ b + c + d`, `a² + b² + c² + d² ≥ 1/4`, preserving
`FTwoShell` and membership in `(P4/2) \ P4`. -/
private lemma chamber_reduction (x : E4) (hfar : ∀ w ∈ P4, (1 / 4 : ℝ) ≤ ‖x - w‖ ^ 2) :
    ∃ (a b c d : ℝ),
      0 ≤ d ∧ d ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ 1 / 2 ∧
      b + c + d ≤ a ∧
      1 / 4 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ∧
      FTwoShell x = F4 a b c d ∧
      (((2 : ℝ) • x ∈ P4 ∧ x ∉ P4) ↔
        ((2 : ℝ) • (WithLp.toLp 2 ![a, b, c, d] : E4) ∈ P4 ∧
          (WithLp.toLp 2 ![a, b, c, d] : E4) ∉ P4)) := by
  obtain ⟨w, hwP, hwmin⟩ := exists_nearest_P4 x
  let y : E4 := x - w
  have hy_F : FTwoShell y = FTwoShell x := by
    have h := FTwoShell_periodic_P4 x (-w) (P4_neg hwP)
    simpa [y, sub_eq_add_neg] using h
  have hy_P4 : (y ∈ P4 ↔ x ∈ P4) ∧ ((2 : ℝ) • y ∈ P4 ↔ (2 : ℝ) • x ∈ P4) := by
    constructor
    · exact ⟨fun hy => by have := P4_add hy hwP; simpa [y] using this,
             fun hx => P4_sub hx hwP⟩
    · have h2w : (2 : ℝ) • w ∈ P4 := by
        have := P4_add hwP hwP; rwa [two_smul]
      have h2y : (2 : ℝ) • y = (2 : ℝ) • x - (2 : ℝ) • w := by simp [y, smul_sub]
      exact ⟨fun h => by rw [h2y] at h; have := P4_add h h2w; simpa using this,
             fun h => by rw [h2y]; exact P4_sub h h2w⟩
  have hy_min : ∀ u ∈ P4, ‖y‖ ^ 2 ≤ ‖y - u‖ ^ 2 := fun u hu => by
    have h1 : y - u = x - (w + u) := by simp [y]; abel
    rw [h1]; exact hwmin (w + u) (P4_add hwP hu)
  have hy_far : 1 / 4 ≤ ‖y‖ ^ 2 := hfar w hwP
  -- Sort |y_i| descending using signed permutation
  obtain ⟨σ₁, hσ₁⟩ := exists_sort_desc4 (fun i => |y i|)
  let ε₁ : Fin 4 → Bool := fun i => decide (0 ≤ y (σ₁ i))
  let y₁ : E4 := WithLp.toLp 2 fun i => if ε₁ i then y (σ₁ i) else -y (σ₁ i)
  have hy₁_coord : ∀ i : Fin 4, y₁ i = |y (σ₁ i)| := fun i => by
    dsimp only [y₁, ε₁]
    by_cases h : 0 ≤ y (σ₁ i)
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (lt_of_not_ge h)]
  obtain ⟨hy₁_P, hy₁_2P, hy₁_norm, hy₁_F⟩ := P4_signed_perm y σ₁ ε₁
  have hy₁_min : ∀ u ∈ P4, ‖y₁‖ ^ 2 ≤ ‖y₁ - u‖ ^ 2 := by
    intro u hu
    let u' : E4 := WithLp.toLp 2 fun i =>
      if ε₁ (σ₁.symm i) then u (σ₁.symm i) else -u (σ₁.symm i)
    have hu'_P : u' ∈ P4 := (P4_signed_perm u σ₁.symm (fun i => ε₁ (σ₁.symm i))).1.mpr hu
    have hdiff_norm : ‖y₁ - u‖ ^ 2 = ‖y - u'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Equiv.sum_comp σ₁ (fun i => ‖(y - u') i‖ ^ 2)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, y₁, u']
      by_cases h : ε₁ i
      · simp [h]
      · simp [h]; ring
    rw [hy₁_norm, hdiff_norm]; exact hy_min u' hu'_P
  let a₁ := y₁ 0; let b₁ := y₁ 1; let c₁ := y₁ 2; let d₁ := y₁ 3
  have hd₁0 : 0 ≤ d₁ := by dsimp only [d₁]; rw [hy₁_coord]; exact abs_nonneg _
  have hord₁ : d₁ ≤ c₁ ∧ c₁ ≤ b₁ ∧ b₁ ≤ a₁ := by
    dsimp only [a₁, b₁, c₁, d₁]; simp only [hy₁_coord]; exact ⟨hσ₁.2.2, hσ₁.2.1, hσ₁.1⟩
  have ha₁_le : a₁ ≤ 1 / 2 := by
    have he0 : (WithLp.toLp 2 ![1, 0, 0, 0] : E4) ∈ P4 := by
      left; exact ⟨![1, 0, 0, 0], fun i => by fin_cases i <;> simp⟩
    have hle := hy₁_min _ he0
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hle
    simp only [Fin.sum_univ_four, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero] at hle
    dsimp only [a₁]; linarith
  have hsum₁_le : a₁ + b₁ + c₁ + d₁ ≤ 1 := by
    have hhalf : (WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2, 1 / 2] : E4) ∈ P4 := by
      right; exact ⟨![0, 0, 0, 0], fun i => by fin_cases i <;> simp⟩
    have hle := hy₁_min _ hhalf
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hle
    simp only [Fin.sum_univ_four, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hle
    dsimp only [a₁, b₁, c₁, d₁]; linarith
  have hsq₁ : 1 / 4 ≤ a₁ ^ 2 + b₁ ^ 2 + c₁ ^ 2 + d₁ ^ 2 := by
    have h := hy_far; rw [← hy₁_norm, EuclideanSpace.norm_sq_eq] at h
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at h
    exact h
  by_cases hch : b₁ + c₁ + d₁ ≤ a₁
  · have hy₁_eq : y₁ = WithLp.toLp 2 ![a₁, b₁, c₁, d₁] := by
      ext i; fin_cases i <;> rfl
    refine ⟨a₁, b₁, c₁, d₁, hd₁0, hord₁.1, hord₁.2.1, hord₁.2.2, ha₁_le, hch, hsq₁, ?_, ?_⟩
    · rw [← hy_F, ← hy₁_F, FTwoShell_eq_F4]
    · rw [← hy₁_eq, hy₁_P, hy₁_2P, hy_P4.1, hy_P4.2]
  · -- Apply H4 to y₁ and sort its absolute coordinates!
    push Not at hch
    let y₂ : E4 := H4 y₁
    obtain ⟨σ₂, hσ₂⟩ := exists_sort_desc4 (fun i => |y₂ i|)
    let ε₂ : Fin 4 → Bool := fun i => decide (0 ≤ y₂ (σ₂ i))
    let y₃ : E4 := WithLp.toLp 2 fun i => if ε₂ i then y₂ (σ₂ i) else -y₂ (σ₂ i)
    have hy₃_coord : ∀ i : Fin 4, y₃ i = |y₂ (σ₂ i)| := fun i => by
      dsimp only [y₃, ε₂]
      by_cases h : 0 ≤ y₂ (σ₂ i)
      · simp [h, abs_of_nonneg h]
      · simp [h, abs_of_neg (lt_of_not_ge h)]
    obtain ⟨hy₃_P, hy₃_2P, hy₃_norm, hy₃_F⟩ := P4_signed_perm y₂ σ₂ ε₂
    have hy₂_F : FTwoShell y₂ = FTwoShell y₁ := FTwoShell_H4 y₁
    have hy₂_norm : ‖y₂‖ ^ 2 = ‖y₁‖ ^ 2 := H4_norm_sq y₁
    have hy₂_P : y₂ ∈ P4 ↔ y₁ ∈ P4 := H4_mem_P4_iff y₁
    have hy₂_2P : (2 : ℝ) • y₂ ∈ P4 ↔ (2 : ℝ) • y₁ ∈ P4 := by
      rw [show (2 : ℝ) • y₂ = H4 ((2 : ℝ) • y₁) by exact (H4_smul 2 y₁).symm]
      exact H4_mem_P4_iff ((2 : ℝ) • y₁)
    -- Verify y₂ 0 = (a₁ + b₁ + c₁ + d₁)/2 is the largest |y₂ i|, ≤ 1/2, and ≥ sum of other three |y₂ j|!
    have hy₂_0 : y₂ 0 = (a₁ + b₁ + c₁ + d₁) / 2 := rfl
    have hy₂_1 : y₂ 1 = (a₁ + b₁ - c₁ - d₁) / 2 := rfl
    have hy₂_2 : y₂ 2 = (a₁ - b₁ + c₁ - d₁) / 2 := rfl
    have hy₂_3 : y₂ 3 = (a₁ - b₁ - c₁ + d₁) / 2 := rfl
    have h0_nn : 0 ≤ y₂ 0 := by rw [hy₂_0]; linarith
    have h0_le_half : y₂ 0 ≤ 1 / 2 := by rw [hy₂_0]; linarith
    have hsum_abs : |y₂ 1| + |y₂ 2| + |y₂ 3| ≤ y₂ 0 := by
      have h1_nn : 0 ≤ y₂ 1 := by rw [hy₂_1]; linarith
      rw [abs_of_nonneg h1_nn]
      rcases abs_cases (y₂ 2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rcases abs_cases (y₂ 3) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
        rw [h2, h3, hy₂_0, hy₂_1, hy₂_2, hy₂_3] <;> linarith
    have h0_max : ∀ i : Fin 4, |y₂ i| ≤ |y₂ 0| := fun i => by
      fin_cases i
      · exact le_rfl
      · change |y₂ 1| ≤ |y₂ 0|; rw [abs_of_nonneg h0_nn]; linarith [hsum_abs, abs_nonneg (y₂ 2), abs_nonneg (y₂ 3)]
      · change |y₂ 2| ≤ |y₂ 0|; rw [abs_of_nonneg h0_nn]; linarith [hsum_abs, abs_nonneg (y₂ 1), abs_nonneg (y₂ 3)]
      · change |y₂ 3| ≤ |y₂ 0|; rw [abs_of_nonneg h0_nn]; linarith [hsum_abs, abs_nonneg (y₂ 1), abs_nonneg (y₂ 2)]
    have hy₃_0_eq : y₃ 0 = y₂ 0 := by
      rw [hy₃_coord 0]
      have hle := h0_max (σ₂ 0)
      have hge : |y₂ 0| ≤ |y₂ (σ₂ 0)| := by
        obtain ⟨k, hk⟩ : ∃ k : Fin 4, σ₂ k = 0 := ⟨σ₂.symm 0, Equiv.apply_symm_apply _ _⟩
        have hge' : |y₂ (σ₂ k)| ≤ |y₂ (σ₂ 0)| := by
          fin_cases k
          · exact le_rfl
          · exact hσ₂.1
          · exact le_trans hσ₂.2.1 hσ₂.1
          · exact le_trans hσ₂.2.2 (le_trans hσ₂.2.1 hσ₂.1)
        rwa [hk] at hge'
      linarith [abs_of_nonneg h0_nn]
    have hsum_all_eq : y₃ 0 + y₃ 1 + y₃ 2 + y₃ 3 = |y₂ 0| + |y₂ 1| + |y₂ 2| + |y₂ 3| := by
      have := Equiv.sum_comp σ₂ (fun i => |y₂ i|)
      simp only [Fin.sum_univ_four] at this
      simp only [hy₃_coord]; exact this
    have hch₃ : y₃ 1 + y₃ 2 + y₃ 3 ≤ y₃ 0 := by
      rw [abs_of_nonneg h0_nn] at hsum_all_eq
      linarith
    have hsq₃ : 1 / 4 ≤ y₃ 0 ^ 2 + y₃ 1 ^ 2 + y₃ 2 ^ 2 + y₃ 3 ^ 2 := by
      have h := hy_far; rw [← hy₁_norm, ← hy₂_norm, ← hy₃_norm, EuclideanSpace.norm_sq_eq] at h
      simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at h; exact h
    have hy₃_eq : y₃ = WithLp.toLp 2 ![y₃ 0, y₃ 1, y₃ 2, y₃ 3] := by
      ext i; fin_cases i <;> rfl
    refine ⟨y₃ 0, y₃ 1, y₃ 2, y₃ 3, by rw [hy₃_coord]; exact abs_nonneg _,
      by simp only [hy₃_coord]; exact hσ₂.2.2,
      by simp only [hy₃_coord]; exact hσ₂.2.1,
      by simp only [hy₃_coord]; exact hσ₂.1,
      by rw [hy₃_0_eq]; exact h0_le_half, hch₃, hsq₃, ?_, ?_⟩
    · rw [← hy_F, ← hy₁_F, ← hy₂_F, ← hy₃_F, FTwoShell_eq_F4]
    · rw [← hy₃_eq, hy₃_P, hy₃_2P, hy₂_P, hy₂_2P, hy₁_P, hy₁_2P, hy_P4.1, hy_P4.2]

/-! ## Part 4: Elementary Trig Bounds, Concentration into Second Coordinate, and Endpoints -/

private lemma cos_taylor2_lower (t : ℝ) (ht : 0 ≤ t) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  have h1 : MonotoneOn (fun x => x - Real.sin x) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) (fun x _ => by
      have hd : HasDerivAt (fun x => x - Real.sin x) (1 - Real.cos x) x :=
        (hasDerivAt_id' x).sub (Real.hasDerivAt_sin x)
      rw [hd.deriv]; linarith [Real.cos_le_one x])
  have h2 : MonotoneOn (fun x => Real.cos x - (1 - x ^ 2 / 2)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) (fun x hx => by
      have hd : HasDerivAt (fun x => Real.cos x - (1 - x ^ 2 / 2)) (x - Real.sin x) x := by
        have := (Real.hasDerivAt_cos x).sub ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2))
        convert this using 1; ring
      rw [hd.deriv]
      have hx0 : 0 ≤ x := (interior_subset hx : 0 ≤ x)
      have := h1 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx0 hx0; simp at this; linarith)
  have := h2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht; simp at this; linarith

private lemma cos_taylor6_lower (t : ℝ) (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  have h3 : MonotoneOn (fun x => Real.sin x - (x - x ^ 3 / 6)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) (fun x hx => by
      have hd : HasDerivAt (fun x => Real.sin x - (x - x ^ 3 / 6)) (Real.cos x - (1 - x ^ 2 / 2)) x := by
        have := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6))
        convert this using 1; ring
      rw [hd.deriv]; linarith [cos_taylor2_lower x (interior_subset hx)])
  have h4 : MonotoneOn (fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) (fun x hx => by
      have hd : HasDerivAt (fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
          (Real.sin x - (x - x ^ 3 / 6)) x := by
        have := (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)
        convert this using 1; ring
      rw [hd.deriv]; have hx0 : 0 ≤ x := interior_subset hx
      have := h3 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx0 hx0; simp at this; linarith)
  have h5 : MonotoneOn (fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) (fun x hx => by
      have hd : HasDerivAt (fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
          ((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) x := by
        have := (((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)
        convert this using 1; ring
      rw [hd.deriv]; have hx0 : 0 ≤ x := interior_subset hx
      have := h4 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx0 hx0; simp at this; linarith)
  have h6 : MonotoneOn (fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) (fun x hx => by
      have hd : HasDerivAt (fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
          ((x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x) x := by
        have := (Real.hasDerivAt_cos x).sub
          ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
            ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720))
        convert this using 1; ring
      rw [hd.deriv]; have hx0 : 0 ≤ x := interior_subset hx
      have := h5 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx0 hx0; simp at this; linarith)
  have := h6 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht; simp at this; linarith

private lemma neg_cos_pi_div_sqrt2_gt : (3 / 5 : ℝ) < -Real.cos (Real.pi / Real.sqrt 2) := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let t : ℝ := Real.pi - Real.pi / Real.sqrt 2
  have ht_pos : 0 ≤ t := by
    dsimp only [t]
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have : Real.pi / Real.sqrt 2 ≤ Real.pi := div_le_self Real.pi_pos.le h1
    linarith
  have ht_lt : t < 0.922 := by
    have hsq2_hi : Real.sqrt 2 < 1.414214 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h1 : Real.pi / 1.414214 < Real.pi / Real.sqrt 2 :=
      div_lt_div_of_pos_left Real.pi_pos hsq2_pos hsq2_hi
    have h2 : Real.pi - Real.pi / 1.414214 < 0.922 := by
      have h3 : (1 : ℝ) - 1 / 1.414214 < 0.2929 := by norm_num
      have h4 : Real.pi - Real.pi / 1.414214 = Real.pi * (1 - 1 / 1.414214) := by ring
      nlinarith [Real.pi_lt_d4]
    dsimp only [t]; linarith
  have hcos_eq : -Real.cos (Real.pi / Real.sqrt 2) = Real.cos t := by
    have : Real.pi / Real.sqrt 2 = Real.pi - t := by dsimp only [t]; ring
    rw [this, Real.cos_pi_sub, neg_neg]
  rw [hcos_eq]
  have hmon : Real.cos 0.922 ≤ Real.cos t :=
    Real.cos_le_cos_of_nonneg_of_le_pi ht_pos (by linarith [Real.pi_gt_d4]) ht_lt.le
  have hlow := cos_taylor6_lower 0.922 (by norm_num)
  linarith

private lemma neg_cos_2pi_a_gt (a : ℝ) (ha_lo : 1 / Real.sqrt 8 ≤ a) (ha_hi : a ≤ 1 / 2) :
    (3 / 5 : ℝ) < -Real.cos (2 * Real.pi * a) := by
  have hsq : 2 * Real.pi * (1 / Real.sqrt 8) = Real.pi / Real.sqrt 2 := by
    have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      have : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
      rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h8]; field_simp
  have hle : Real.pi / Real.sqrt 2 ≤ 2 * Real.pi * a := by
    rw [← hsq]; exact mul_le_mul_of_nonneg_left ha_lo (by positivity)
  have hcos_le : Real.cos (2 * Real.pi * a) ≤ Real.cos (Real.pi / Real.sqrt 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]) hle
  linarith [neg_cos_pi_div_sqrt2_gt]

/-- Algebraic rewrite of `F4` in terms of `s = 1 + cos(2π a)` and `u, v, w = 1 - cos(2π t)`. -/
private def Fsuvw (s u v w : ℝ) : ℝ :=
  let ca := s - 1
  let cb := 1 - u
  let cc := 1 - v
  let cd := 1 - w
  (1 / 2) * (ca ^ 2 + cb ^ 2 + cc ^ 2 + cd ^ 2) +
  2 * (ca * cb + ca * cc + ca * cd + cb * cc + cb * cd + cc * cd) +
  2 * (ca * cb * cc * cd)

private lemma F4_eq_Fsuvw (a b c d : ℝ) :
    F4 a b c d = Fsuvw (1 + Real.cos (2 * Real.pi * a)) (1 - Real.cos (2 * Real.pi * b))
      (1 - Real.cos (2 * Real.pi * c)) (1 - Real.cos (2 * Real.pi * d)) := by
  unfold F4 Fsuvw; ring

/-- First partial inequality `F_u ≥ F_v` in the chamber. -/
private lemma chamber_Fu_ge_Fv {a b c d : ℝ}
    (hd0 : 0 ≤ d) (hdc : d ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (ha : a ≤ 1 / 2)
    (hsum : b + c + d ≤ a) (hsq : 1 / 4 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) :
    let s := 1 + Real.cos (2 * Real.pi * a)
    let u := 1 - Real.cos (2 * Real.pi * b)
    let v := 1 - Real.cos (2 * Real.pi * c)
    let w := 1 - Real.cos (2 * Real.pi * d)
    0 ≤ (-1 + u - 4 * s + 2 * s * (v + w) + 2 * (1 - s) * v * w) -
        (-1 + v - 4 * s + 2 * s * (u + w) + 2 * (1 - s) * u * w) := by
  intro s u v w
  have hfac : (-1 + u - 4 * s + 2 * s * (v + w) + 2 * (1 - s) * v * w) -
      (-1 + v - 4 * s + 2 * s * (u + w) + 2 * (1 - s) * u * w) =
      (u - v) * (2 * (-Real.cos (2 * Real.pi * a)) * Real.cos (2 * Real.pi * d) - 1) := by
    dsimp only [s, u, v, w]; ring
  rw [hfac]
  have huv : 0 ≤ u - v := by
    dsimp only [u, v]
    have hc0 : 0 ≤ 2 * Real.pi * c := by nlinarith [Real.pi_pos]
    have hcos : Real.cos (2 * Real.pi * b) ≤ Real.cos (2 * Real.pi * c) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hc0 (by nlinarith [Real.pi_pos])
        (mul_le_mul_of_nonneg_left hcb (by positivity))
    linarith
  have hprod : 1 ≤ 2 * (-Real.cos (2 * Real.pi * a)) * Real.cos (2 * Real.pi * d) := by
    by_cases ha38 : 3 / 8 ≤ a
    · have hd_le : d ≤ a / 3 := by linarith
      have h2 : 0 ≤ 2 * Real.pi * d := by nlinarith [Real.pi_pos]
      have hcos_d : Real.cos (2 * Real.pi * a / 3) ≤ Real.cos (2 * Real.pi * d) :=
        Real.cos_le_cos_of_nonneg_of_le_pi h2 (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos])
      have htriple : -Real.cos (2 * Real.pi * a) =
          3 * Real.cos (2 * Real.pi * a / 3) - 4 * Real.cos (2 * Real.pi * a / 3) ^ 3 := by
        have h3 : 2 * Real.pi * a = 3 * (2 * Real.pi * a / 3) := by ring
        conv_lhs => rw [h3, Real.cos_three_mul]
        ring
      let z : ℝ := Real.cos (2 * Real.pi * a / 3) ^ 2
      have hz_lo : 1 / 4 ≤ z := by
        have hle : 2 * Real.pi * a / 3 ≤ Real.pi / 3 := by nlinarith [Real.pi_pos]
        have hge : Real.cos (Real.pi / 3) ≤ Real.cos (2 * Real.pi * a / 3) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hle
        rw [Real.cos_pi_div_three] at hge
        dsimp only [z]; nlinarith
      have hz_hi : z ≤ 1 / 2 := by
        have hge : Real.pi / 4 ≤ 2 * Real.pi * a / 3 := by nlinarith [Real.pi_pos]
        have hle : Real.cos (2 * Real.pi * a / 3) ≤ Real.cos (Real.pi / 4) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]) hge
        have hnn : 0 ≤ Real.cos (2 * Real.pi * a / 3) := by
          have : 0 ≤ Real.cos (Real.pi / 3) := by rw [Real.cos_pi_div_three]; norm_num
          have hle' : 2 * Real.pi * a / 3 ≤ Real.pi / 3 := by nlinarith [Real.pi_pos]
          exact this.trans (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hle')
        rw [Real.cos_pi_div_four] at hle
        dsimp only [z]
        have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith
      have hneg_nn : 0 ≤ -Real.cos (2 * Real.pi * a) := by
        have hge : Real.pi / 2 ≤ 2 * Real.pi * a := by nlinarith [Real.pi_pos]
        have hle : Real.cos (2 * Real.pi * a) ≤ Real.cos (Real.pi / 2) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]) hge
        rw [Real.cos_pi_div_two] at hle; linarith
      calc (1 : ℝ) ≤ 6 * z - 8 * z ^ 2 := by nlinarith
        _ = 2 * (3 * Real.cos (2 * Real.pi * a / 3) - 4 * Real.cos (2 * Real.pi * a / 3) ^ 3) *
              Real.cos (2 * Real.pi * a / 3) := by dsimp only [z]; ring
        _ = 2 * (-Real.cos (2 * Real.pi * a)) * Real.cos (2 * Real.pi * a / 3) := by rw [htriple]
        _ ≤ 2 * (-Real.cos (2 * Real.pi * a)) * Real.cos (2 * Real.pi * d) :=
            mul_le_mul_of_nonneg_left hcos_d (by linarith)
    · push Not at ha38
      have ha_lb : 1 / Real.sqrt 8 ≤ a := by
        have h2a2 : 1 / 4 ≤ 2 * a ^ 2 := by
          have : b ^ 2 + c ^ 2 + d ^ 2 ≤ (b + c + d) ^ 2 := by nlinarith
          nlinarith
        have h8 : (1 / Real.sqrt 8) ^ 2 = 1 / 8 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        nlinarith [Real.sqrt_nonneg 8]
      have hcos_a : 3 / 5 < -Real.cos (2 * Real.pi * a) := neg_cos_2pi_a_gt a ha_lb ha
      have hab : 7 / 64 < a * b := by
        have : b ^ 2 + c ^ 2 + d ^ 2 ≤ b * (b + c + d) := by nlinarith
        have : b * (b + c + d) ≤ b * a := mul_le_mul_of_nonneg_left hsum (by linarith)
        nlinarith
      have hb_gt : 7 / 24 < b := by nlinarith
      have hd_lt : d < 1 / 24 := by linarith
      have h2pid_lt : 2 * Real.pi * d < 0.27 := by nlinarith [Real.pi_lt_d4]
      have hcos_d : 5 / 6 < Real.cos (2 * Real.pi * d) := by
        have hmon : Real.cos 0.27 ≤ Real.cos (2 * Real.pi * d) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_gt_d4]) h2pid_lt.le
        have hlow := cos_taylor2_lower 0.27 (by norm_num)
        linarith
      nlinarith
  exact mul_nonneg huv (by linarith)

/-- Second partial inequality `F_v ≤ 0` in the chamber. -/
private lemma chamber_Fv_le_zero {a b c d : ℝ}
    (hd0 : 0 ≤ d) (hdc : d ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (ha : a ≤ 1 / 2)
    (hsum : b + c + d ≤ a) :
    let s := 1 + Real.cos (2 * Real.pi * a)
    let u := 1 - Real.cos (2 * Real.pi * b)
    let v := 1 - Real.cos (2 * Real.pi * c)
    let w := 1 - Real.cos (2 * Real.pi * d)
    (-1) + v - 4 * s + 2 * s * (u + w) + 2 * (1 - s) * u * w ≤ 0 := by
  intro s u v w
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith [Real.neg_one_le_cos (2 * Real.pi * a)]
  have hu_le2 : u ≤ 2 := by dsimp only [u]; linarith [Real.neg_one_le_cos (2 * Real.pi * b)]
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith [Real.cos_le_one (2 * Real.pi * b)]
  have hw0 : 0 ≤ w := by dsimp only [w]; linarith [Real.cos_le_one (2 * Real.pi * d)]
  have hw_le1 : w ≤ 1 := by
    dsimp only [w]
    have hd4 : 2 * Real.pi * d ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hcos_nn : 0 ≤ Real.cos (2 * Real.pi * d) := by
      rw [← Real.cos_pi_div_two]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hd4
    linarith
  have hstep1 : -1 + v - 4 * s + 2 * s * (u + w) + 2 * (1 - s) * u * w ≤ -1 + v + 2 * u * w := by
    have h1 : u + w - u * w ≤ 2 := by nlinarith
    have h2 : -4 * s + 2 * s * (u + w) - 2 * s * u * w = 2 * s * (u + w - u * w - 2) := by ring
    nlinarith
  -- Bound 2 * u * w ≤ C = cos(2π c)
  have hc0 : 0 ≤ c := hd0.trans hdc
  have hb0 : 0 ≤ b := hc0.trans hcb
  let C : ℝ := Real.cos (2 * Real.pi * c)
  have hc4 : c ≤ 1 / 4 := by linarith
  have hC0 : 0 ≤ C := by
    dsimp only [C]; rw [← Real.cos_pi_div_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  have hsin_prod : Real.sin (Real.pi * b) * Real.sin (Real.pi * d) ≤
      Real.sin (Real.pi * c) * Real.cos (2 * Real.pi * c) := by
    let b' : ℝ := 1 / 2 - c - d
    have hb_le_b' : b ≤ b' := by dsimp only [b']; linarith
    have hb'_le : b' ≤ 1 / 2 := by dsimp only [b']; linarith
    have hsin_b : Real.sin (Real.pi * b) ≤ Real.sin (Real.pi * b') :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos]) (mul_le_mul_of_nonneg_left hb_le_b' Real.pi_pos.le)
    have hsin_d_nn : 0 ≤ Real.sin (Real.pi * d) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    have h1 : Real.sin (Real.pi * b) * Real.sin (Real.pi * d) ≤
        Real.sin (Real.pi * b') * Real.sin (Real.pi * d) :=
      mul_le_mul_of_nonneg_right hsin_b hsin_d_nn
    have h2 : 2 * (Real.sin (Real.pi * b') * Real.sin (Real.pi * d)) =
        Real.cos (Real.pi * (b' - d)) - Real.cos (Real.pi * (b' + d)) := by
      have hsub := Real.cos_sub (Real.pi * b') (Real.pi * d)
      have hadd := Real.cos_add (Real.pi * b') (Real.pi * d)
      have hm1 : Real.pi * b' - Real.pi * d = Real.pi * (b' - d) := by ring
      have hm2 : Real.pi * b' + Real.pi * d = Real.pi * (b' + d) := by ring
      rw [hm1] at hsub; rw [hm2] at hadd; linarith
    have h3 : 2 * (Real.sin (Real.pi * c) * Real.cos (2 * Real.pi * c)) =
        Real.cos (Real.pi * (1 / 2 - 3 * c)) - Real.cos (Real.pi * (1 / 2 - c)) := by
      have hcos_eq : Real.cos (2 * Real.pi * c) = Real.sin (Real.pi * (1 / 2 - 2 * c)) := by
        have : Real.pi * (1 / 2 - 2 * c) = Real.pi / 2 - 2 * Real.pi * c := by ring
        rw [this, Real.sin_pi_div_two_sub]
      rw [hcos_eq]
      have hsub := Real.cos_sub (Real.pi * (1 / 2 - 2 * c)) (Real.pi * c)
      have hadd := Real.cos_add (Real.pi * (1 / 2 - 2 * c)) (Real.pi * c)
      have hm1 : Real.pi * (1 / 2 - 2 * c) - Real.pi * c = Real.pi * (1 / 2 - 3 * c) := by ring
      have hm2 : Real.pi * (1 / 2 - 2 * c) + Real.pi * c = Real.pi * (1 / 2 - c) := by ring
      rw [hm1] at hsub; rw [hm2] at hadd; linarith
    have hsum_eq : b' + d = 1 / 2 - c := by dsimp only [b']; ring
    have hdiff_ge : |1 / 2 - 3 * c| ≤ b' - d := by
      rw [abs_le]; constructor <;> (dsimp only [b']; linarith)
    have hcos_cmp : Real.cos (Real.pi * (b' - d)) ≤ Real.cos (Real.pi * (1 / 2 - 3 * c)) := by
      rw [← Real.cos_abs (Real.pi * (1 / 2 - 3 * c))]
      have habs : |Real.pi * (1 / 2 - 3 * c)| = Real.pi * |1 / 2 - 3 * c| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
      rw [habs]
      have h0 : 0 ≤ Real.pi * |1 / 2 - 3 * c| := mul_nonneg Real.pi_pos.le (abs_nonneg _)
      exact Real.cos_le_cos_of_nonneg_of_le_pi h0
        (by dsimp only [b']; nlinarith [Real.pi_pos])
        (mul_le_mul_of_nonneg_left hdiff_ge Real.pi_pos.le)
    rw [hsum_eq] at h2
    linarith
  have hu_sin : u = 2 * Real.sin (Real.pi * b) ^ 2 := by
    dsimp only [u]; have h2 : 2 * Real.pi * b = 2 * (Real.pi * b) := by ring
    rw [h2, Real.cos_two_mul']; nlinarith [Real.sin_sq_add_cos_sq (Real.pi * b)]
  have hw_sin : w = 2 * Real.sin (Real.pi * d) ^ 2 := by
    dsimp only [w]; have h2 : 2 * Real.pi * d = 2 * (Real.pi * d) := by ring
    rw [h2, Real.cos_two_mul']; nlinarith [Real.sin_sq_add_cos_sq (Real.pi * d)]
  have h1mC : 2 * Real.sin (Real.pi * c) ^ 2 = 1 - C := by
    dsimp only [C]; have h2 : 2 * Real.pi * c = 2 * (Real.pi * c) := by ring
    rw [h2, Real.cos_two_mul']; nlinarith [Real.sin_sq_add_cos_sq (Real.pi * c)]
  have h2uw_le : 2 * u * w ≤ C := by
    have hnn : 0 ≤ Real.sin (Real.pi * b) * Real.sin (Real.pi * d) :=
      mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]))
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]))
    have hsq : (Real.sin (Real.pi * b) * Real.sin (Real.pi * d)) ^ 2 ≤
        (Real.sin (Real.pi * c) * C) ^ 2 :=
      pow_le_pow_left₀ hnn hsin_prod 2
    have hprod_eq : 2 * u * w = 8 * (Real.sin (Real.pi * b) * Real.sin (Real.pi * d)) ^ 2 := by
      rw [hu_sin, hw_sin]; ring
    have hrhs_eq : 8 * (Real.sin (Real.pi * c) * C) ^ 2 = 4 * (1 - C) * C ^ 2 := by
      nlinarith [h1mC]
    have hcub : 4 * (1 - C) * C ^ 2 ≤ C := by
      have hfac : C - 4 * (1 - C) * C ^ 2 = C * (2 * C - 1) ^ 2 := by ring
      nlinarith [sq_nonneg (2 * C - 1)]
    linarith
  have hv_eq : -1 + v = -C := by dsimp only [v, C]; ring
  linarith

/-- `u ↦ sin u / u` is antitone on `(0, π]`. -/
private lemma sin_div_self_antitone {u₁ u₂ : ℝ} (h1 : 0 < u₁) (h12 : u₁ ≤ u₂) (h2 : u₂ ≤ Real.pi) :
    Real.sin u₂ / u₂ ≤ Real.sin u₁ / u₁ := by
  have htan : ∀ u ∈ Set.Ioo (0 : ℝ) Real.pi, u * Real.cos u - Real.sin u ≤ 0 := by
    intro u ⟨hu0, hupi⟩
    have hmono : AntitoneOn (fun x => x * Real.cos x - Real.sin x) (Set.Icc 0 Real.pi) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi) (by fun_prop) (by fun_prop) (fun x hx => by
        have hd : HasDerivAt (fun x => x * Real.cos x - Real.sin x) (-x * Real.sin x) x := by
          have := ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)).sub (Real.hasDerivAt_sin x)
          convert this using 1; ring
        rw [hd.deriv]
        have hx0 : 0 ≤ x := (interior_subset hx).1
        have hxpi : x ≤ Real.pi := (interior_subset hx).2
        have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxpi
        nlinarith)
    have h0 := hmono (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hu0.le, hupi.le⟩ hu0.le
    simpa using h0
  have hant : AntitoneOn (fun x => Real.sin x / x) (Set.Icc u₁ u₂) :=
    antitoneOn_of_deriv_nonpos (convex_Icc u₁ u₂)
      (ContinuousOn.div Real.continuous_sin.continuousOn continuousOn_id fun x hx => ne_of_gt (lt_of_lt_of_le h1 hx.1))
      (fun x hx => ((Real.hasDerivAt_sin x).div (hasDerivAt_id' x)
        (ne_of_gt (lt_of_lt_of_le h1 (interior_subset hx).1))).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hxpos : 0 < x := lt_of_lt_of_le h1 (interior_subset hx).1
        have hxpi : x < Real.pi := by
          rw [interior_Icc] at hx; exact lt_of_lt_of_le hx.2 h2
        have hd : HasDerivAt (fun x => Real.sin x / x) ((x * Real.cos x - Real.sin x) / x ^ 2) x := by
          have := (Real.hasDerivAt_sin x).div (hasDerivAt_id' x) hxpos.ne'
          convert this using 1; ring
        rw [hd.deriv]
        exact div_nonpos_of_nonpos_of_nonneg (htan x ⟨hxpos, hxpi⟩) (sq_nonneg x))
  exact hant (Set.left_mem_Icc.mpr h12) (Set.right_mem_Icc.mpr h12) h12

private lemma hasDerivAt_sqrt' {t : ℝ} (ht : 0 < t) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
  have h := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (x := t) (Or.inl ht.ne')
  have heq : (fun x : ℝ => x ^ (1 / 2 : ℝ)) =ᶠ[nhds t] Real.sqrt :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun x _ => (Real.sqrt_eq_rpow x).symm
  have h' := h.congr_of_eventuallyEq heq.symm
  convert h' using 1
  rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg ht.le]
  ring

private noncomputable def fCosSqrt (t : ℝ) : ℝ := 1 - Real.cos (2 * Real.pi * Real.sqrt t)

private lemma hasDerivAt_fCosSqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt fCosSqrt (Real.pi * Real.sin (2 * Real.pi * Real.sqrt t) / Real.sqrt t) t := by
  have hsqt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := hasDerivAt_sqrt' ht
  have hmul : HasDerivAt (fun x => 2 * Real.pi * Real.sqrt x)
      (2 * Real.pi * (1 / (2 * Real.sqrt t))) t := hsqt.const_mul (2 * Real.pi)
  have hcos := (Real.hasDerivAt_cos (2 * Real.pi * Real.sqrt t)).comp t hmul
  have hsub := (hasDerivAt_const t (1 : ℝ)).sub hcos
  change HasDerivAt (fun x => 1 - Real.cos (2 * Real.pi * Real.sqrt x)) _ t
  convert hsub using 1
  · ext x; rfl
  · have hpos : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp [hpos]; ring

private lemma dfCosSqrt_nonneg {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) :
    0 ≤ Real.pi * Real.sin (2 * Real.pi * Real.sqrt t) / Real.sqrt t := by
  have hsq_le : Real.sqrt t ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num; linarith
  have hsin : 0 ≤ Real.sin (2 * Real.pi * Real.sqrt t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  positivity

private lemma dfCosSqrt_anti {t₁ t₂ : ℝ} (ht1 : 0 < t₁) (h12 : t₁ ≤ t₂) (ht2 : t₂ ≤ 1 / 4) :
    Real.pi * Real.sin (2 * Real.pi * Real.sqrt t₂) / Real.sqrt t₂ ≤
    Real.pi * Real.sin (2 * Real.pi * Real.sqrt t₁) / Real.sqrt t₁ := by
  have hu1 : 0 < 2 * Real.pi * Real.sqrt t₁ := by positivity
  have hu12 : 2 * Real.pi * Real.sqrt t₁ ≤ 2 * Real.pi * Real.sqrt t₂ :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h12) (by positivity)
  have hu2 : 2 * Real.pi * Real.sqrt t₂ ≤ Real.pi := by
    have : Real.sqrt t₂ ≤ 1 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num; linarith
    nlinarith [Real.pi_pos]
  have h := sin_div_self_antitone hu1 hu12 hu2
  have heq1 : Real.pi * Real.sin (2 * Real.pi * Real.sqrt t₁) / Real.sqrt t₁ =
      2 * Real.pi ^ 2 * (Real.sin (2 * Real.pi * Real.sqrt t₁) / (2 * Real.pi * Real.sqrt t₁)) := by
    have hpos : Real.sqrt t₁ ≠ 0 := (Real.sqrt_pos.mpr ht1).ne'
    field_simp [hpos, Real.pi_pos.ne']
  have heq2 : Real.pi * Real.sin (2 * Real.pi * Real.sqrt t₂) / Real.sqrt t₂ =
      2 * Real.pi ^ 2 * (Real.sin (2 * Real.pi * Real.sqrt t₂) / (2 * Real.pi * Real.sqrt t₂)) := by
    have hpos : Real.sqrt t₂ ≠ 0 := (Real.sqrt_pos.mpr (lt_of_lt_of_le ht1 h12)).ne'
    field_simp [hpos, Real.pi_pos.ne']
  rw [heq1, heq2]
  exact mul_le_mul_of_nonneg_left h (by positivity)

private lemma chamber_concentrate_step1 {a b c d : ℝ}
    (hd0 : 0 ≤ d) (hdc : d ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (ha : a ≤ 1 / 2)
    (hsum : b + c + d ≤ a) (hsq : 1 / 4 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) :
    F4 a b c d ≤ F4 a (Real.sqrt (b ^ 2 + c ^ 2 - d ^ 2)) d d := by
  by_cases hcd : c = d
  · subst hcd; simp [Real.sqrt_sq (by linarith : 0 ≤ b)]
  · have hd_lt_c : d < c := lt_of_le_of_ne hdc (Ne.symm hcd)
    have hT : 0 < c ^ 2 - d ^ 2 := by nlinarith
    have hb0 : 0 ≤ b := by linarith
    have hc0 : 0 ≤ c := by linarith
    let g : ℝ → ℝ := fun t => F4 a (Real.sqrt (b ^ 2 + t)) (Real.sqrt (c ^ 2 - t)) d
    have hg_cont : ContinuousOn g (Set.Icc 0 (c ^ 2 - d ^ 2)) := by
      dsimp only [g]; unfold F4; fun_prop
    have hg_mono : MonotoneOn g (Set.Icc 0 (c ^ 2 - d ^ 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (c ^ 2 - d ^ 2)) hg_cont
        (fun t ht => by
          rw [interior_Icc] at ht
          have hbt : 0 < b ^ 2 + t := by nlinarith [ht.1, sq_nonneg b]
          have hct : 0 < c ^ 2 - t := by nlinarith [ht.2, sq_nonneg d]
          have h1 := (hasDerivAt_fCosSqrt hbt).comp t ((hasDerivAt_id' t).const_add (b ^ 2))
          have h2 := (hasDerivAt_fCosSqrt hct).comp t ((hasDerivAt_const t (c ^ 2)).sub (hasDerivAt_id' t))
          have hF : g = fun x => Fsuvw (1 + Real.cos (2 * Real.pi * a))
              (fCosSqrt (b ^ 2 + x)) (fCosSqrt (c ^ 2 - x)) (1 - Real.cos (2 * Real.pi * d)) := by
            ext x; exact F4_eq_Fsuvw a _ _ d
          rw [hF]
          have hdiff1 : DifferentiableAt ℝ (fun x => fCosSqrt (b ^ 2 + x)) t := h1.differentiableAt
          have hdiff2 : DifferentiableAt ℝ (fun x => fCosSqrt (c ^ 2 - x)) t := h2.differentiableAt
          have hpoly : (fun x => Fsuvw (1 + Real.cos (2 * Real.pi * a))
              (fCosSqrt (b ^ 2 + x)) (fCosSqrt (c ^ 2 - x)) (1 - Real.cos (2 * Real.pi * d))) =
              fun x =>
                let s := 1 + Real.cos (2 * Real.pi * a)
                let w := 1 - Real.cos (2 * Real.pi * d)
                (1 / 2) * (fCosSqrt (b ^ 2 + x)) ^ 2 + (1 / 2) * (fCosSqrt (c ^ 2 - x)) ^ 2 +
                (2 * s + 2 * (1 - s) * w) * (fCosSqrt (b ^ 2 + x) * fCosSqrt (c ^ 2 - x)) +
                (-1 - 4 * s + 2 * s * w) * fCosSqrt (b ^ 2 + x) +
                (-1 - 4 * s + 2 * s * w) * fCosSqrt (c ^ 2 - x) +
                (1 / 2 * ((s - 1) ^ 2 + 2 + (1 - w) ^ 2) +
                 2 * (2 * (s - 1) + (s - 1) * (1 - w) + 1 + 2 * (1 - w)) +
                 2 * ((s - 1) * (1 - w))) := by ext x; unfold Fsuvw; ring
          rw [hpoly]
          exact (((((((hdiff1.pow 2).const_mul _).add ((hdiff2.pow 2).const_mul _)).add
            ((hdiff1.mul hdiff2).const_mul _)).add (hdiff1.const_mul _)).add
            (hdiff2.const_mul _)).add (differentiableAt_const _)).differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          have hbt : 0 < b ^ 2 + t := by nlinarith [ht.1, sq_nonneg b]
          have hct : 0 < c ^ 2 - t := by nlinarith [ht.2, sq_nonneg d]
          let bt := Real.sqrt (b ^ 2 + t)
          let ct := Real.sqrt (c ^ 2 - t)
          have hbt_sq : bt ^ 2 = b ^ 2 + t := Real.sq_sqrt hbt.le
          have hct_sq : ct ^ 2 = c ^ 2 - t := Real.sq_sqrt hct.le
          have hct_ge_d : d ≤ ct := by rw [Real.le_sqrt hd0 hct.le]; linarith [ht.2]
          have hcb_sq : c ^ 2 ≤ b ^ 2 := by nlinarith
          have hbt_ge_ct : ct ≤ bt := Real.sqrt_le_sqrt (by linarith [ht.1, hcb_sq])
          have hsum_t : bt + ct + d ≤ a := by
            have h1 : (bt * ct) ^ 2 ≤ (b * c) ^ 2 := by
              rw [mul_pow, mul_pow, hbt_sq, hct_sq]
              have hdiff : (b * c) ^ 2 - (b ^ 2 + t) * (c ^ 2 - t) = t * (b ^ 2 - c ^ 2 + t) := by ring
              have hnn : 0 ≤ t * (b ^ 2 - c ^ 2 + t) := mul_nonneg ht.1.le (by linarith [ht.1, hcb_sq])
              linarith
            have hprod : bt * ct ≤ b * c := by
              nlinarith [Real.sqrt_nonneg (b ^ 2 + t), Real.sqrt_nonneg (c ^ 2 - t), mul_nonneg hb0 hc0]
            have hsq_sum : (bt + ct) ^ 2 ≤ (b + c) ^ 2 := by nlinarith [hbt_sq, hct_sq]
            have : bt + ct ≤ b + c := by
              nlinarith [Real.sqrt_nonneg (b ^ 2 + t), Real.sqrt_nonneg (c ^ 2 - t)]
            linarith
          have hbt_le_a : bt ≤ a := by linarith [Real.sqrt_nonneg (c ^ 2 - t)]
          have hsq_t : 1 / 4 ≤ a ^ 2 + bt ^ 2 + ct ^ 2 + d ^ 2 := by linarith [hbt_sq, hct_sq]
          let s := 1 + Real.cos (2 * Real.pi * a)
          let ut := 1 - Real.cos (2 * Real.pi * bt)
          let vt := 1 - Real.cos (2 * Real.pi * ct)
          let w := 1 - Real.cos (2 * Real.pi * d)
          let Fu := -1 + ut - 4 * s + 2 * s * (vt + w) + 2 * (1 - s) * vt * w
          let Fv := -1 + vt - 4 * s + 2 * s * (ut + w) + 2 * (1 - s) * ut * w
          let dfb := Real.pi * Real.sin (2 * Real.pi * bt) / bt
          let dfc := Real.pi * Real.sin (2 * Real.pi * ct) / ct
          have hd_u : HasDerivAt (fun x => fCosSqrt (b ^ 2 + x)) dfb t := by
            have h := (hasDerivAt_fCosSqrt hbt).comp t ((hasDerivAt_id' t).const_add (b ^ 2))
            convert h using 1
            · ext x; rfl
            · dsimp only [dfb, bt]; ring
          have hd_v : HasDerivAt (fun x => fCosSqrt (c ^ 2 - x)) (-dfc) t := by
            have h := (hasDerivAt_fCosSqrt hct).comp t ((hasDerivAt_const t (c ^ 2)).sub (hasDerivAt_id' t))
            convert h using 1
            · ext x; rfl
            · dsimp only [dfc, ct]; ring
          have hd_g : HasDerivAt g (Fu * dfb + Fv * (-dfc)) t := by
            have hF : g = fun x => Fsuvw s (fCosSqrt (b ^ 2 + x)) (fCosSqrt (c ^ 2 - x)) w := by
              ext x; exact F4_eq_Fsuvw a _ _ d
            rw [hF]
            let c0 : ℝ :=
              1 / 2 * ((s - 1) ^ 2 + 2 + (1 - w) ^ 2) +
              2 * (2 * (s - 1) + (s - 1) * (1 - w) + 1 + 2 * (1 - w)) +
              2 * ((s - 1) * (1 - w))
            have hpoly : (fun x => Fsuvw s (fCosSqrt (b ^ 2 + x)) (fCosSqrt (c ^ 2 - x)) w) =
                fun x =>
                  (1 / 2) * (fCosSqrt (b ^ 2 + x)) ^ 2 + (1 / 2) * (fCosSqrt (c ^ 2 - x)) ^ 2 +
                  (2 * s + 2 * (1 - s) * w) * (fCosSqrt (b ^ 2 + x) * fCosSqrt (c ^ 2 - x)) +
                  (-1 - 4 * s + 2 * s * w) * fCosSqrt (b ^ 2 + x) +
                  (-1 - 4 * s + 2 * s * w) * fCosSqrt (c ^ 2 - x) + c0 := by
              ext x; unfold Fsuvw; dsimp only [c0]; ring
            rw [hpoly]
            have h1 := ((hd_u.pow 2).const_mul (1 / 2 : ℝ))
            have h2 := ((hd_v.pow 2).const_mul (1 / 2 : ℝ))
            have h3 := (hd_u.mul hd_v).const_mul (2 * s + 2 * (1 - s) * w)
            have h4 := hd_u.const_mul (-1 - 4 * s + 2 * s * w)
            have h5 := hd_v.const_mul (-1 - 4 * s + 2 * s * w)
            have hall := ((((h1.add h2).add h3).add h4).add h5).add (hasDerivAt_const t c0)
            convert hall using 1
            dsimp only [Fu, Fv, fCosSqrt, ut, vt, bt, ct]; ring
          rw [hd_g.deriv]
          have hFu_ge := chamber_Fu_ge_Fv hd0 hct_ge_d hbt_ge_ct hbt_le_a ha hsum_t hsq_t
          have hFv_le := chamber_Fv_le_zero hd0 hct_ge_d hbt_ge_ct hbt_le_a ha hsum_t
          have hbt_le4 : b ^ 2 + t ≤ 1 / 4 := by
            have : bt ≤ 1 / 2 := hbt_le_a.trans ha
            nlinarith [hbt_sq, Real.sqrt_nonneg (b ^ 2 + t)]
          have hdf_pos : 0 ≤ dfb := dfCosSqrt_nonneg hbt hbt_le4
          have hdf_cmp : dfb ≤ dfc := dfCosSqrt_anti hct (by linarith [ht.1, hcb_sq]) hbt_le4
          have hdecomp : Fu * dfb + Fv * (-dfc) = (Fu - Fv) * dfb + Fv * (dfb - dfc) := by ring
          rw [hdecomp]
          exact add_nonneg (mul_nonneg hFu_ge hdf_pos)
            (mul_nonneg_of_nonpos_of_nonpos hFv_le (sub_nonpos.mpr hdf_cmp)))
    have h0 := hg_mono (Set.left_mem_Icc.mpr hT.le) (Set.right_mem_Icc.mpr hT.le) hT.le
    dsimp only [g] at h0
    rw [add_zero, sub_zero, Real.sqrt_sq hb0, Real.sqrt_sq hc0, sub_sub_cancel, Real.sqrt_sq hd0] at h0
    rw [← add_sub_assoc] at h0
    exact h0

private lemma chamber_concentrate_step2 {a b' d : ℝ}
    (hd0 : 0 ≤ d) (hdb' : d ≤ b') (hb'a : b' ≤ a) (ha : a ≤ 1 / 2)
    (hsum : b' + d + d ≤ a) (hsq : 1 / 4 ≤ a ^ 2 + b' ^ 2 + d ^ 2 + d ^ 2) :
    F4 a b' d d ≤ F4 a (Real.sqrt (b' ^ 2 + 2 * d ^ 2)) 0 0 := by
  by_cases hd_eq : d = 0
  · subst hd_eq; simp [Real.sqrt_sq (by linarith : 0 ≤ b')]
  · have hd_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd_eq)
    have hT : 0 < d ^ 2 := sq_pos_of_pos hd_pos
    have hb'0 : 0 ≤ b' := hd0.trans hdb'
    have hdb'_sq : d ^ 2 ≤ b' ^ 2 := by nlinarith
    let g : ℝ → ℝ := fun t => F4 a (Real.sqrt (b' ^ 2 + 2 * t)) (Real.sqrt (d ^ 2 - t)) (Real.sqrt (d ^ 2 - t))
    have hg_cont : ContinuousOn g (Set.Icc 0 (d ^ 2)) := by
      dsimp only [g]; unfold F4; fun_prop
    have hphi_anti : AntitoneOn (fun x => Real.sqrt (b' ^ 2 + 2 * x) + 2 * Real.sqrt (d ^ 2 - x))
        (Set.Icc 0 (d ^ 2)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 (d ^ 2)) (by fun_prop)
        (fun x hx => by
          rw [interior_Icc] at hx
          have h1 := (hasDerivAt_sqrt' (by nlinarith [hx.1, sq_nonneg b'] : 0 < b' ^ 2 + 2 * x)).comp x
            (((hasDerivAt_id' x).const_mul 2).const_add (b' ^ 2))
          have h2 := ((hasDerivAt_sqrt' (by linarith [hx.2] : 0 < d ^ 2 - x)).comp x
            ((hasDerivAt_const x (d ^ 2)).sub (hasDerivAt_id' x))).const_mul 2
          exact (h1.add h2).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          have hx_bt : 0 < b' ^ 2 + 2 * x := by nlinarith [hx.1, sq_nonneg b']
          have hx_dt : 0 < d ^ 2 - x := by linarith [hx.2]
          have h1 := (hasDerivAt_sqrt' hx_bt).comp x (((hasDerivAt_id' x).const_mul 2).const_add (b' ^ 2))
          have h2 := ((hasDerivAt_sqrt' hx_dt).comp x ((hasDerivAt_const x (d ^ 2)).sub (hasDerivAt_id' x))).const_mul 2
          have h12 : HasDerivAt (fun y => Real.sqrt (b' ^ 2 + 2 * y) + 2 * Real.sqrt (d ^ 2 - y))
              (1 / (2 * Real.sqrt (b' ^ 2 + 2 * x)) * (2 * 1) +
               2 * (1 / (2 * Real.sqrt (d ^ 2 - x)) * (0 - 1))) x := by
            convert h1.add h2 using 1
            ext y; rfl
          rw [h12.deriv]
          have hsq_pos2 : 0 < Real.sqrt (d ^ 2 - x) := Real.sqrt_pos.mpr hx_dt
          have hcmp : Real.sqrt (d ^ 2 - x) ≤ Real.sqrt (b' ^ 2 + 2 * x) :=
            Real.sqrt_le_sqrt (by linarith [hdb'_sq, hx.1])
          have hinv : 1 / Real.sqrt (b' ^ 2 + 2 * x) ≤ 1 / Real.sqrt (d ^ 2 - x) :=
            one_div_le_one_div_of_le hsq_pos2 hcmp
          have hsimp : 1 / (2 * Real.sqrt (b' ^ 2 + 2 * x)) * (2 * 1) +
              2 * (1 / (2 * Real.sqrt (d ^ 2 - x)) * (0 - 1)) =
              1 / Real.sqrt (b' ^ 2 + 2 * x) - 1 / Real.sqrt (d ^ 2 - x) := by ring
          linarith)
    have hg_mono : MonotoneOn g (Set.Icc 0 (d ^ 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (d ^ 2)) hg_cont
        (fun t ht => by
          rw [interior_Icc] at ht
          have hbt : 0 < b' ^ 2 + 2 * t := by nlinarith [ht.1, sq_nonneg b']
          have hdt : 0 < d ^ 2 - t := by linarith [ht.2]
          have h1 := (hasDerivAt_fCosSqrt hbt).comp t (((hasDerivAt_id' t).const_mul 2).const_add (b' ^ 2))
          have h2 := (hasDerivAt_fCosSqrt hdt).comp t ((hasDerivAt_const t (d ^ 2)).sub (hasDerivAt_id' t))
          have hF : g = fun x => Fsuvw (1 + Real.cos (2 * Real.pi * a))
              (fCosSqrt (b' ^ 2 + 2 * x)) (fCosSqrt (d ^ 2 - x)) (fCosSqrt (d ^ 2 - x)) := by
            ext x; exact F4_eq_Fsuvw a _ _ _
          rw [hF]
          have hdiff1 : DifferentiableAt ℝ (fun x => fCosSqrt (b' ^ 2 + 2 * x)) t := h1.differentiableAt
          have hdiff2 : DifferentiableAt ℝ (fun x => fCosSqrt (d ^ 2 - x)) t := h2.differentiableAt
          have hpoly : (fun x => Fsuvw (1 + Real.cos (2 * Real.pi * a))
              (fCosSqrt (b' ^ 2 + 2 * x)) (fCosSqrt (d ^ 2 - x)) (fCosSqrt (d ^ 2 - x))) =
              fun x =>
                let s := 1 + Real.cos (2 * Real.pi * a)
                (1 / 2) * (fCosSqrt (b' ^ 2 + 2 * x)) ^ 2 + (1 + 2 * s) * (fCosSqrt (d ^ 2 - x)) ^ 2 +
                (2 * (1 - s)) * (fCosSqrt (b' ^ 2 + 2 * x) * (fCosSqrt (d ^ 2 - x)) ^ 2) +
                (4 * s) * (fCosSqrt (b' ^ 2 + 2 * x) * fCosSqrt (d ^ 2 - x)) +
                (-1 - 4 * s) * fCosSqrt (b' ^ 2 + 2 * x) +
                (-2 - 8 * s) * fCosSqrt (d ^ 2 - x) +
                (1 / 2 * ((s - 1) ^ 2 + 3) + 2 * (3 * (s - 1) + 3) + 2 * (s - 1)) := by
            ext x; unfold Fsuvw; ring
          rw [hpoly]
          exact ((((((((hdiff1.pow 2).const_mul _).add ((hdiff2.pow 2).const_mul _)).add
            ((hdiff1.mul (hdiff2.pow 2)).const_mul _)).add ((hdiff1.mul hdiff2).const_mul _)).add
            (hdiff1.const_mul _)).add (hdiff2.const_mul _)).add
            (differentiableAt_const _)).differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          have hbt : 0 < b' ^ 2 + 2 * t := by nlinarith [ht.1, sq_nonneg b']
          have hdt : 0 < d ^ 2 - t := by linarith [ht.2]
          let bt := Real.sqrt (b' ^ 2 + 2 * t)
          let dt := Real.sqrt (d ^ 2 - t)
          have hbt_sq : bt ^ 2 = b' ^ 2 + 2 * t := Real.sq_sqrt hbt.le
          have hdt_sq : dt ^ 2 = d ^ 2 - t := Real.sq_sqrt hdt.le
          have hdt0 : 0 ≤ dt := Real.sqrt_nonneg _
          have hbt_ge_dt : dt ≤ bt := Real.sqrt_le_sqrt (by linarith [hdb'_sq, ht.1])
          have hsum_t : bt + dt + dt ≤ a := by
            have h0 := hphi_anti (Set.left_mem_Icc.mpr hT.le) ⟨ht.1.le, ht.2.le⟩ ht.1.le
            simp only [mul_zero, add_zero, sub_zero, Real.sqrt_sq hb'0, Real.sqrt_sq hd0] at h0
            dsimp only [bt, dt]; linarith
          have hbt_le_a : bt ≤ a := by linarith
          have hsq_t : 1 / 4 ≤ a ^ 2 + bt ^ 2 + dt ^ 2 + dt ^ 2 := by linarith [hbt_sq, hdt_sq]
          let s := 1 + Real.cos (2 * Real.pi * a)
          let ut := 1 - Real.cos (2 * Real.pi * bt)
          let vt := 1 - Real.cos (2 * Real.pi * dt)
          let Fu := -1 + ut - 4 * s + 2 * s * (vt + vt) + 2 * (1 - s) * vt * vt
          let Fv := -1 + vt - 4 * s + 2 * s * (ut + vt) + 2 * (1 - s) * ut * vt
          let dfb := Real.pi * Real.sin (2 * Real.pi * bt) / bt
          let dfd := Real.pi * Real.sin (2 * Real.pi * dt) / dt
          have hd_u : HasDerivAt (fun x => fCosSqrt (b' ^ 2 + 2 * x)) (2 * dfb) t := by
            have h := (hasDerivAt_fCosSqrt hbt).comp t (((hasDerivAt_id' t).const_mul 2).const_add (b' ^ 2))
            convert h using 1
            · ext x; rfl
            · dsimp only [dfb, bt]; ring
          have hd_v : HasDerivAt (fun x => fCosSqrt (d ^ 2 - x)) (-dfd) t := by
            have h := (hasDerivAt_fCosSqrt hdt).comp t ((hasDerivAt_const t (d ^ 2)).sub (hasDerivAt_id' t))
            convert h using 1
            · ext x; rfl
            · dsimp only [dfd, dt]; ring
          have hd_g : HasDerivAt g (2 * (Fu * dfb - Fv * dfd)) t := by
            have hF : g = fun x => Fsuvw s (fCosSqrt (b' ^ 2 + 2 * x)) (fCosSqrt (d ^ 2 - x)) (fCosSqrt (d ^ 2 - x)) := by
              ext x; exact F4_eq_Fsuvw a _ _ _
            rw [hF]
            let c0 : ℝ := 1 / 2 * ((s - 1) ^ 2 + 3) + 2 * (3 * (s - 1) + 3) + 2 * (s - 1)
            have hpoly : (fun x => Fsuvw s (fCosSqrt (b' ^ 2 + 2 * x)) (fCosSqrt (d ^ 2 - x)) (fCosSqrt (d ^ 2 - x))) =
                fun x =>
                  (1 / 2) * (fCosSqrt (b' ^ 2 + 2 * x)) ^ 2 + (1 + 2 * s) * (fCosSqrt (d ^ 2 - x)) ^ 2 +
                  (2 * (1 - s)) * (fCosSqrt (b' ^ 2 + 2 * x) * (fCosSqrt (d ^ 2 - x)) ^ 2) +
                  (4 * s) * (fCosSqrt (b' ^ 2 + 2 * x) * fCosSqrt (d ^ 2 - x)) +
                  (-1 - 4 * s) * fCosSqrt (b' ^ 2 + 2 * x) +
                  (-2 - 8 * s) * fCosSqrt (d ^ 2 - x) + c0 := by
              ext x; unfold Fsuvw; dsimp only [c0]; ring
            rw [hpoly]
            have h1 := (hd_u.pow 2).const_mul (1 / 2 : ℝ)
            have h2 := (hd_v.pow 2).const_mul (1 + 2 * s)
            have h3 := (hd_u.mul (hd_v.pow 2)).const_mul (2 * (1 - s))
            have h4 := (hd_u.mul hd_v).const_mul (4 * s)
            have h5 := hd_u.const_mul (-1 - 4 * s)
            have h6 := hd_v.const_mul (-2 - 8 * s)
            have hall := (((((h1.add h2).add h3).add h4).add h5).add h6).add (hasDerivAt_const t c0)
            convert hall using 1
            dsimp only [Fu, Fv, fCosSqrt, ut, vt, bt, dt]
            simp only [Pi.pow_apply]; ring
          rw [hd_g.deriv]
          have hFu_ge := chamber_Fu_ge_Fv hdt0 le_rfl hbt_ge_dt hbt_le_a ha hsum_t hsq_t
          have hFv_le := chamber_Fv_le_zero hdt0 le_rfl hbt_ge_dt hbt_le_a ha hsum_t
          have hbt_le4 : b' ^ 2 + 2 * t ≤ 1 / 4 := by
            have : bt ≤ 1 / 2 := hbt_le_a.trans ha
            nlinarith [hbt_sq, Real.sqrt_nonneg (b' ^ 2 + 2 * t)]
          have hdf_pos : 0 ≤ dfb := dfCosSqrt_nonneg hbt hbt_le4
          have hdf_cmp : dfb ≤ dfd := dfCosSqrt_anti hdt (by linarith [hdb'_sq, ht.1]) hbt_le4
          have hdecomp : 2 * (Fu * dfb - Fv * dfd) = 2 * ((Fu - Fv) * dfb + Fv * (dfb - dfd)) := by ring
          rw [hdecomp]
          exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hFu_ge hdf_pos)
            (mul_nonneg_of_nonpos_of_nonpos hFv_le (sub_nonpos.mpr hdf_cmp))))
    have h0 := hg_mono (Set.left_mem_Icc.mpr hT.le) (Set.right_mem_Icc.mpr hT.le) hT.le
    dsimp only [g] at h0
    rw [mul_zero, add_zero, sub_zero, sub_self, Real.sqrt_zero, Real.sqrt_sq hb'0, Real.sqrt_sq hd0] at h0
    exact h0

/-- Concentrating `(a, b, c, d)` into `(a, √(b² + c² + d²), 0, 0)` does not decrease `F4`. -/
private lemma chamber_concentrate {a b c d : ℝ}
    (hd0 : 0 ≤ d) (hdc : d ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (ha : a ≤ 1 / 2)
    (hsum : b + c + d ≤ a) (hsq : 1 / 4 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) :
    F4 a b c d ≤ F4 a (Real.sqrt (b ^ 2 + c ^ 2 + d ^ 2)) 0 0 := by
  let b' : ℝ := Real.sqrt (b ^ 2 + c ^ 2 - d ^ 2)
  have hb'0 : 0 ≤ b' := Real.sqrt_nonneg _
  have hb'_sq : b' ^ 2 = b ^ 2 + c ^ 2 - d ^ 2 := Real.sq_sqrt (by nlinarith [hdc, hd0])
  have hdb' : d ≤ b' := by rw [Real.le_sqrt hd0 (by nlinarith [hdc, hd0])]; nlinarith [hdc, hcb, hd0]
  have hb'_sum : b' + d + d ≤ a := by
    have hbc : b' + d ≤ b + c := by
      have h1 : (b' * d) ^ 2 ≤ (b * c) ^ 2 := by
        rw [mul_pow, mul_pow, hb'_sq]
        have hdiff : (b * c) ^ 2 - (b ^ 2 + c ^ 2 - d ^ 2) * d ^ 2 = (b ^ 2 - d ^ 2) * (c ^ 2 - d ^ 2) := by ring
        have hnn : 0 ≤ (b ^ 2 - d ^ 2) * (c ^ 2 - d ^ 2) := mul_nonneg (by nlinarith) (by nlinarith)
        linarith
      have h2 : b' * d ≤ b * c := by nlinarith [mul_nonneg hb'0 hd0, mul_nonneg (by linarith : 0 ≤ b) (by linarith : 0 ≤ c)]
      nlinarith [hb'_sq]
    linarith
  have hb'a : b' ≤ a := by linarith
  have hsq' : 1 / 4 ≤ a ^ 2 + b' ^ 2 + d ^ 2 + d ^ 2 := by linarith [hb'_sq]
  have h1 := chamber_concentrate_step1 hd0 hdc hcb hba ha hsum hsq
  have h2 := chamber_concentrate_step2 hd0 hdb' hb'a ha hb'_sum hsq'
  have harg : b' ^ 2 + 2 * d ^ 2 = b ^ 2 + c ^ 2 + d ^ 2 := by linarith [hb'_sq]
  rw [harg] at h2
  exact h1.trans h2

/-! ## Part 5: Endpoint Bounds (`b = a` and `a² + b² = 1/4`) and Equality Characterization -/

private lemma F4_two_coords (a b : ℝ) :
    let A := Real.cos (2 * Real.pi * a)
    let B := Real.cos (2 * Real.pi * b)
    F4 a b 0 0 = 3 + 4 * (A + B) + (1 / 2) * (A + B) ^ 2 + 3 * A * B := by
  unfold F4; simp only [mul_zero, Real.cos_zero]; ring

private lemma endpoint2_algebra_neg {X Y zStar : ℝ}
    (hX_pos : 0 < X) (hY_pos : 0 < Y) (hzY_le_X : zStar * Y ≤ X) (hX_le_Y : X ≤ Y)
    (hXY_le : X * Y ≤ zStar) (hz_gt : 3 / 5 < zStar) (hz_lt1 : zStar < 1) :
    3 * (X ^ 2 + Y ^ 2) - 8 * X * Y + 2 * X ^ 2 * Y ^ 2 < 0 := by
  have hz_pos : 0 < zStar := by linarith
  have hquad : 3 * (X ^ 2 + Y ^ 2) * zStar ≤ 3 * (zStar ^ 2 + 1) * (X * Y) := by
    have hdiff : 3 * (zStar ^ 2 + 1) * (X * Y) - 3 * (X ^ 2 + Y ^ 2) * zStar =
        3 * (X - zStar * Y) * (Y - zStar * X) := by ring
    have h2 : zStar * X ≤ Y := (mul_le_mul_of_nonneg_right hz_lt1.le hX_pos.le).trans (by linarith)
    have hnn : 0 ≤ 3 * (X - zStar * Y) * (Y - zStar * X) :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hzY_le_X)) (sub_nonneg.mpr h2)
    linarith
  have h1 : 2 * X ^ 2 * Y ^ 2 * zStar ≤ 2 * zStar ^ 2 * (X * Y) := by
    have hdiff : 2 * zStar ^ 2 * (X * Y) - 2 * X ^ 2 * Y ^ 2 * zStar =
        2 * X * Y * zStar * (zStar - X * Y) := by ring
    have hnn : 0 ≤ 2 * X * Y * zStar * (zStar - X * Y) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hXY_le)
    linarith
  have h2 : (5 * zStar ^ 2 - 8 * zStar + 3) * (X * Y) < 0 := by
    have hfac : 5 * zStar ^ 2 - 8 * zStar + 3 = (5 * zStar - 3) * (zStar - 1) := by ring
    rw [hfac]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (mul_pos hX_pos hY_pos)
  have hfinal : (3 * (X ^ 2 + Y ^ 2) - 8 * X * Y + 2 * X ^ 2 * Y ^ 2) * zStar < 0 := by linarith
  exact neg_of_mul_neg_left hfinal hz_pos.le

private noncomputable def gSinSqrt (t : ℝ) : ℝ :=
  if t = 0 then 1 / 2 else Real.sin (Real.sqrt t) / (2 * Real.sqrt t)

private lemma gSinSqrt_anti {t₁ t₂ : ℝ} (ht1 : 0 < t₁) (h12 : t₁ ≤ t₂) (ht2 : t₂ ≤ Real.pi ^ 2 / 2) :
    gSinSqrt t₂ ≤ gSinSqrt t₁ := by
  have hne1 : t₁ ≠ 0 := ht1.ne'
  have hne2 : t₂ ≠ 0 := (lt_of_lt_of_le ht1 h12).ne'
  simp only [gSinSqrt, hne1, hne2, ↓reduceIte]
  have hs1 : 0 < Real.sqrt t₁ := Real.sqrt_pos.mpr ht1
  have hs12 : Real.sqrt t₁ ≤ Real.sqrt t₂ := Real.sqrt_le_sqrt h12
  have hs2 : Real.sqrt t₂ ≤ Real.pi := by
    rw [Real.sqrt_le_left Real.pi_pos.le]; nlinarith [Real.pi_pos]
  have hcmp := sin_div_self_antitone hs1 hs12 hs2
  have h1 : Real.sin (Real.sqrt t₂) / (2 * Real.sqrt t₂) = (1 / 2) * (Real.sin (Real.sqrt t₂) / Real.sqrt t₂) := by ring
  have h2 : Real.sin (Real.sqrt t₁) / (2 * Real.sqrt t₁) = (1 / 2) * (Real.sin (Real.sqrt t₁) / Real.sqrt t₁) := by ring
  linarith

private lemma gSinSqrt_pos {t : ℝ} (ht : 0 < t) (ht2 : t ≤ Real.pi ^ 2 / 2) : 0 < gSinSqrt t := by
  simp only [gSinSqrt, ht.ne', ↓reduceIte]
  have hsqt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq_lt : Real.sqrt t < Real.pi := by
    rw [Real.sqrt_lt' Real.pi_pos]; nlinarith [Real.pi_pos]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi hsqt hsq_lt) (by positivity)

private lemma gSinSqrt_cont : ContinuousOn gSinSqrt (Set.Icc 0 (Real.pi ^ 2 / 2)) := by
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    rw [ContinuousWithinAt, show gSinSqrt 0 = 1 / 2 by simp [gSinSqrt]]
    have hsin0 : Filter.Tendsto (fun u : ℝ => Real.sin u / u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hd := Real.hasDerivAt_sin 0
      rw [hasDerivAt_iff_tendsto_slope, Real.cos_zero] at hd
      have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x hx => ne_of_gt hx
      have h1 := hd.mono_left (nhdsWithin_mono 0 hsub)
      exact h1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun u _ => by
        simp [slope_def_field, Real.sin_zero])
    have hsq0 : Filter.Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have hc := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          rwa [Real.sqrt_zero] at hc)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => Real.sqrt_pos.mpr hx)
    have hcomp : Filter.Tendsto (fun x => Real.sin (Real.sqrt x) / Real.sqrt x / 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := (hsin0.comp hsq0).div_const 2
    rw [Metric.tendsto_nhdsWithin_nhds] at hcomp ⊢
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hcomp ε hε
    refine ⟨δ, hδ, fun x hx_in hx_ball => ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; simp [gSinSqrt, hε]
    · have hxpos : 0 < x := lt_of_le_of_ne hx_in.1 (Ne.symm hx0)
      have hval := hball hxpos hx_ball
      have heq : gSinSqrt x = Real.sin (Real.sqrt x) / Real.sqrt x / 2 := by
        simp only [gSinSqrt, hx0, ↓reduceIte]; ring
      rw [heq]; exact hval
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hcont : ContinuousAt (fun x => Real.sin (Real.sqrt x) / (2 * Real.sqrt x)) t := by
      have hne : 2 * Real.sqrt t ≠ 0 := (by positivity : 0 < 2 * Real.sqrt t).ne'
      exact (Real.continuous_sin.comp Real.continuous_sqrt).continuousAt.div
        (continuous_const.mul Real.continuous_sqrt).continuousAt hne
    refine (hcont.continuousWithinAt).congr_of_eventuallyEq ?_ (by simp [gSinSqrt, ht0])
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds htpos)] with x hx
    simp [gSinSqrt, hx.ne']

private lemma gSinSqrt_FTC_plus {s : ℝ} (hs0 : 0 ≤ s) (hsH : s ≤ Real.pi ^ 2 / 4) :
    (∫ t in (0 : ℝ)..s, gSinSqrt (Real.pi ^ 2 / 4 + t)) = -Real.cos (Real.sqrt (Real.pi ^ 2 / 4 + s)) := by
  have hH_pos : 0 < Real.pi ^ 2 / 4 := by positivity
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun x => -Real.cos (Real.sqrt (Real.pi ^ 2 / 4 + x))) (gSinSqrt (Real.pi ^ 2 / 4 + t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hs0] at ht
    have hpos : 0 < Real.pi ^ 2 / 4 + t := by linarith [ht.1]
    have h1 := (hasDerivAt_sqrt' hpos).comp t ((hasDerivAt_id' t).const_add (Real.pi ^ 2 / 4))
    have h2 := ((Real.hasDerivAt_cos (Real.sqrt (Real.pi ^ 2 / 4 + t))).comp t h1).neg
    convert h2 using 1
    · ext x; rfl
    · simp only [gSinSqrt, hpos.ne', ↓reduceIte]
      have hsqp : Real.sqrt (Real.pi ^ 2 / 4 + t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hsqp]
  have hint : IntervalIntegrable (fun t => gSinSqrt (Real.pi ^ 2 / 4 + t)) volume 0 s :=
    (gSinSqrt_cont.comp (continuousOn_const.add continuousOn_id) (fun t ht => by
      rw [Set.uIcc_of_le hs0] at ht
      change 0 ≤ Real.pi ^ 2 / 4 + t ∧ Real.pi ^ 2 / 4 + t ≤ Real.pi ^ 2 / 2
      constructor <;> linarith [ht.1, ht.2])).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hHsq : Real.sqrt (Real.pi ^ 2 / 4) = Real.pi / 2 := by
    rw [show Real.pi ^ 2 / 4 = (Real.pi / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [add_zero, hHsq, Real.cos_pi_div_two, neg_zero, sub_zero]

private lemma gSinSqrt_FTC_minus {s : ℝ} (hs0 : 0 ≤ s) (hsH : s ≤ Real.pi ^ 2 / 4) :
    (∫ t in (0 : ℝ)..s, gSinSqrt (Real.pi ^ 2 / 4 - t)) = Real.cos (Real.sqrt (Real.pi ^ 2 / 4 - s)) := by
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) s,
      HasDerivAt (fun x => Real.cos (Real.sqrt (Real.pi ^ 2 / 4 - x))) (gSinSqrt (Real.pi ^ 2 / 4 - t)) t := by
    intro t ht
    have hpos : 0 < Real.pi ^ 2 / 4 - t := by linarith [ht.2]
    have h1 := (hasDerivAt_sqrt' hpos).comp t ((hasDerivAt_const t (Real.pi ^ 2 / 4)).sub (hasDerivAt_id' t))
    have h2 := (Real.hasDerivAt_cos (Real.sqrt (Real.pi ^ 2 / 4 - t))).comp t h1
    convert h2 using 1
    · ext x; rfl
    · simp only [gSinSqrt, hpos.ne', ↓reduceIte]
      have hsqp : Real.sqrt (Real.pi ^ 2 / 4 - t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hsqp]; ring
  have hcont_F : ContinuousOn (fun x => Real.cos (Real.sqrt (Real.pi ^ 2 / 4 - x))) (Set.Icc 0 s) := by fun_prop
  have hint : IntervalIntegrable (fun t => gSinSqrt (Real.pi ^ 2 / 4 - t)) volume 0 s :=
    (gSinSqrt_cont.comp (continuousOn_const.sub continuousOn_id) (fun t ht => by
      rw [Set.uIcc_of_le hs0] at ht
      change 0 ≤ Real.pi ^ 2 / 4 - t ∧ Real.pi ^ 2 / 4 - t ≤ Real.pi ^ 2 / 2
      constructor <;> linarith [ht.1, ht.2])).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs0 hcont_F hderiv hint]
  have hHsq : Real.sqrt (Real.pi ^ 2 / 4) = Real.pi / 2 := by
    rw [show Real.pi ^ 2 / 4 = (Real.pi / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [sub_zero, hHsq, Real.cos_pi_div_two, sub_zero]

/-- Endpoint 2 (`a² + b² = 1/4`, `0 < b ≤ a ≤ 1/2`): strict negativity `F4 a b 0 0 < 0`. -/
private lemma endpoint2_strict_neg {a b : ℝ}
    (hb : 0 < b) (hba : b ≤ a) (ha : a ≤ 1 / 2) (hsq : a ^ 2 + b ^ 2 = 1 / 4) :
    F4 a b 0 0 < 0 := by
  let p : ℝ := Real.pi * (a + b)
  let q : ℝ := Real.pi * (a - b)
  let X : ℝ := -Real.cos p
  let Y : ℝ := Real.cos q
  have hF_XY : F4 a b 0 0 = 3 * (X ^ 2 + Y ^ 2) - 8 * X * Y + 2 * X ^ 2 * Y ^ 2 := by
    rw [F4_two_coords]
    have hAB_sum : Real.cos (2 * Real.pi * a) + Real.cos (2 * Real.pi * b) = -2 * X * Y := by
      dsimp only [X, Y, p, q]
      have h1 : 2 * Real.pi * a = Real.pi * (a + b) + Real.pi * (a - b) := by ring
      have h2 : 2 * Real.pi * b = Real.pi * (a + b) - Real.pi * (a - b) := by ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
    have hAB_prod : Real.cos (2 * Real.pi * a) * Real.cos (2 * Real.pi * b) = X ^ 2 + Y ^ 2 - 1 := by
      dsimp only [X, Y, p, q]
      have h1 : 2 * Real.pi * a = Real.pi * (a + b) + Real.pi * (a - b) := by ring
      have h2 : 2 * Real.pi * b = Real.pi * (a + b) - Real.pi * (a - b) := by ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      have hs1 := Real.sin_sq_add_cos_sq (Real.pi * (a + b))
      have hs2 := Real.sin_sq_add_cos_sq (Real.pi * (a - b))
      nlinarith
    rw [hAB_sum, mul_assoc 3, hAB_prod]; ring
  rw [hF_XY]
  let H : ℝ := Real.pi ^ 2 / 4
  let h : ℝ := 2 * Real.pi ^ 2 * a * b
  have hH_pos : 0 < H := by positivity
  have hp_sq : p ^ 2 = H + h := by dsimp only [p, H, h]; nlinarith [hsq]
  have hq_sq : q ^ 2 = H - h := by dsimp only [q, H, h]; nlinarith [hsq]
  have ha_pos : 0 < a := lt_of_lt_of_le hb hba
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hh_le_H : h ≤ H := by
    have : 0 ≤ q ^ 2 := sq_nonneg q; linarith [hq_sq]
  have h2H : 2 * H = Real.pi ^ 2 / 2 := by dsimp only [H]; ring
  let zStar : ℝ := -Real.cos (Real.pi / Real.sqrt 2)
  have hX_int : X = ∫ t in (0 : ℝ)..h, gSinSqrt (H + t) := by
    rw [gSinSqrt_FTC_plus hh_pos.le hh_le_H, ← hp_sq,
      Real.sqrt_sq (mul_nonneg Real.pi_pos.le (by linarith))]
  have hY_int : Y = ∫ t in (0 : ℝ)..h, gSinSqrt (H - t) := by
    rw [gSinSqrt_FTC_minus hh_pos.le hh_le_H, ← hq_sq,
      Real.sqrt_sq (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hba))]
  have hzStar_int : zStar = ∫ t in (0 : ℝ)..H, gSinSqrt (H + t) := by
    rw [gSinSqrt_FTC_plus hH_pos.le le_rfl]
    have : Real.sqrt (H + H) = Real.pi / Real.sqrt 2 := by
      have h1 : H + H = (Real.pi / Real.sqrt 2) ^ 2 := by
        dsimp only [H]; rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [h1, Real.sqrt_sq (by positivity)]
    rw [this]
  have hone_int : (1 : ℝ) = ∫ t in (0 : ℝ)..H, gSinSqrt (H - t) := by
    rw [gSinSqrt_FTC_minus hH_pos.le le_rfl, sub_self, Real.sqrt_zero, Real.cos_zero]
  have hint_p : ∀ a₁ b₁, 0 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ H → IntervalIntegrable (fun t => gSinSqrt (H + t)) volume a₁ b₁ :=
    fun a₁ b₁ ha₁ hab hb₁ => (gSinSqrt_cont.comp (continuousOn_const.add continuousOn_id) (fun t ht => by
      rw [Set.uIcc_of_le hab] at ht
      change 0 ≤ H + t ∧ H + t ≤ Real.pi ^ 2 / 2
      constructor <;> linarith [ht.1, ht.2, h2H])).intervalIntegrable
  have hint_m : ∀ a₁ b₁, 0 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ H → IntervalIntegrable (fun t => gSinSqrt (H - t)) volume a₁ b₁ :=
    fun a₁ b₁ ha₁ hab hb₁ => (gSinSqrt_cont.comp (continuousOn_const.sub continuousOn_id) (fun t ht => by
      rw [Set.uIcc_of_le hab] at ht
      change 0 ≤ H - t ∧ H - t ≤ Real.pi ^ 2 / 2
      constructor <;> linarith [ht.1, ht.2, h2H])).intervalIntegrable
  have hX_pos : 0 < X := by
    dsimp only [X, p]
    have hp_lo : Real.pi / 2 < Real.pi * (a + b) := by
      have : 1 / 4 < (a + b) ^ 2 := by nlinarith
      nlinarith [Real.pi_pos]
    have hp_hi : Real.pi * (a + b) < Real.pi := by nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos (Real.pi * (a + b)) < Real.cos (Real.pi / 2) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hp_hi.le hp_lo
    rw [Real.cos_pi_div_two] at hcos_lt; linarith
  have hY_pos : 0 < Y := by
    dsimp only [Y, q]
    have hq_lt : Real.pi * (a - b) < Real.pi / 2 := by
      have : (a - b) ^ 2 < 1 / 4 := by nlinarith
      nlinarith [Real.pi_pos]
    have hcos_gt : Real.cos (Real.pi / 2) < Real.cos (Real.pi * (a - b)) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hba))
        (by linarith [Real.pi_pos]) hq_lt
    rw [Real.cos_pi_div_two] at hcos_gt; linarith
  have hX_le_Y : X ≤ Y := by
    rw [hX_int, hY_int]
    refine intervalIntegral.integral_mono_on hh_pos.le (hint_p 0 h le_rfl hh_pos.le hh_le_H)
      (hint_m 0 h le_rfl hh_pos.le hh_le_H) fun t ht => ?_
    by_cases htH : t = H
    · subst htH
      have hne : H + H ≠ 0 := by linarith
      simp only [gSinSqrt, sub_self, ↓reduceIte, hne]
      have hsq_pos : 0 < Real.sqrt (H + H) := Real.sqrt_pos.mpr (by linarith)
      have hsin_le : Real.sin (Real.sqrt (H + H)) ≤ Real.sqrt (H + H) := Real.sin_le hsq_pos.le
      rw [div_le_iff₀ (by positivity)]; linarith
    · exact gSinSqrt_anti (by linarith [ht.2, lt_of_le_of_ne (ht.2.trans hh_le_H) htH])
        (by linarith [ht.1]) (by linarith [ht.2, hh_le_H, h2H])
  have hX_le_zStar : X ≤ zStar := by
    rw [hX_int, hzStar_int, ← intervalIntegral.integral_add_adjacent_intervals
      (hint_p 0 h le_rfl hh_pos.le hh_le_H) (hint_p h H hh_pos.le hh_le_H le_rfl)]
    have htail : 0 ≤ ∫ t in h..H, gSinSqrt (H + t) :=
      intervalIntegral.integral_nonneg hh_le_H fun t ht =>
        (gSinSqrt_pos (by linarith [ht.1]) (by linarith [ht.2, h2H])).le
    linarith
  have hY_le_one : Y ≤ 1 := by
    rw [hY_int, hone_int, ← intervalIntegral.integral_add_adjacent_intervals
      (hint_m 0 h le_rfl hh_pos.le hh_le_H) (hint_m h H hh_pos.le hh_le_H le_rfl)]
    have htail : 0 ≤ ∫ t in h..H, gSinSqrt (H - t) :=
      intervalIntegral.integral_nonneg hh_le_H fun t ht => by
        by_cases htH : t = H
        · simp [gSinSqrt, htH]
        · exact (gSinSqrt_pos (by linarith [lt_of_le_of_ne ht.2 htH]) (by linarith [ht.1, h2H])).le
    linarith
  have hX_avg : zStar * h ≤ X * H := by
    have hsplit : zStar = X + ∫ t in h..H, gSinSqrt (H + t) := by
      rw [hzStar_int, hX_int, ← intervalIntegral.integral_add_adjacent_intervals
        (hint_p 0 h le_rfl hh_pos.le hh_le_H) (hint_p h H hh_pos.le hh_le_H le_rfl)]
    have h1 : h * gSinSqrt (H + h) ≤ X := by
      rw [hX_int]
      have hconst : (∫ _t in (0 : ℝ)..h, gSinSqrt (H + h)) = h * gSinSqrt (H + h) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hh_pos.le intervalIntegrable_const
        (hint_p 0 h le_rfl hh_pos.le hh_le_H) fun t ht =>
        gSinSqrt_anti (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [h2H])
    have h2 : (∫ t in h..H, gSinSqrt (H + t)) ≤ (H - h) * gSinSqrt (H + h) := by
      have hconst : (∫ _t in h..H, gSinSqrt (H + h)) = (H - h) * gSinSqrt (H + h) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hh_le_H
        (hint_p h H hh_pos.le hh_le_H le_rfl) intervalIntegrable_const fun t ht =>
        gSinSqrt_anti (by linarith) (by linarith [ht.1]) (by linarith [ht.2, h2H])
    have h3 : (H - h) * (h * gSinSqrt (H + h)) ≤ (H - h) * X :=
      mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hh_le_H)
    have h4 : h * (∫ t in h..H, gSinSqrt (H + t)) ≤ h * ((H - h) * gSinSqrt (H + h)) :=
      mul_le_mul_of_nonneg_left h2 hh_pos.le
    nlinarith
  have hY_avg : Y * H ≤ h := by
    have hsplit : (1 : ℝ) = Y + ∫ t in h..H, gSinSqrt (H - t) := by
      rw [hone_int, hY_int, ← intervalIntegral.integral_add_adjacent_intervals
        (hint_m 0 h le_rfl hh_pos.le hh_le_H) (hint_m h H hh_pos.le hh_le_H le_rfl)]
    by_cases hhH : h = H
    · rw [hhH]; nlinarith [hY_le_one, hH_pos]
    · have hltH : h < H := lt_of_le_of_ne hh_le_H hhH
      have h1 : Y ≤ h * gSinSqrt (H - h) := by
        rw [hY_int]
        have hconst : (∫ _t in (0 : ℝ)..h, gSinSqrt (H - h)) = h * gSinSqrt (H - h) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        rw [← hconst]
        refine intervalIntegral.integral_mono_on hh_pos.le
          (hint_m 0 h le_rfl hh_pos.le hh_le_H) intervalIntegrable_const fun t ht =>
          gSinSqrt_anti (by linarith) (by linarith [ht.2]) (by linarith [ht.1, h2H])
      have h2 : (H - h) * gSinSqrt (H - h) ≤ ∫ t in h..H, gSinSqrt (H - t) := by
        have hconst : (∫ _t in h..H, gSinSqrt (H - h)) = (H - h) * gSinSqrt (H - h) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        rw [← hconst]
        refine intervalIntegral.integral_mono_on hh_le_H
          intervalIntegrable_const (hint_m h H hh_pos.le hh_le_H le_rfl) fun t ht => by
          by_cases htH : t = H
          · subst htH
            simp only [gSinSqrt, sub_self, ↓reduceIte, (by linarith : H - h ≠ 0)]
            have hsq_pos : 0 < Real.sqrt (H - h) := Real.sqrt_pos.mpr (by linarith)
            have hsin_le : Real.sin (Real.sqrt (H - h)) ≤ Real.sqrt (H - h) := Real.sin_le hsq_pos.le
            rw [div_le_iff₀ (by positivity)]; linarith
          · exact gSinSqrt_anti (by linarith [lt_of_le_of_ne ht.2 htH])
              (by linarith [ht.1]) (by linarith [h2H])
      have h3 : (H - h) * Y ≤ (H - h) * (h * gSinSqrt (H - h)) :=
        mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hh_le_H)
      have h4 : h * ((H - h) * gSinSqrt (H - h)) ≤ h * (∫ t in h..H, gSinSqrt (H - t)) :=
        mul_le_mul_of_nonneg_left h2 hh_pos.le
      nlinarith
  have hz_gt : 3 / 5 < zStar := neg_cos_pi_div_sqrt2_gt
  have hz_lt1 : zStar < 1 := by
    dsimp only [zStar]
    have hlt : Real.pi / Real.sqrt 2 < Real.pi := by
      have : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      exact div_lt_self Real.pi_pos this
    have hgt : Real.cos Real.pi < Real.cos (Real.pi / Real.sqrt 2) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl hlt
    rw [Real.cos_pi] at hgt; linarith
  have hzY_le_X : zStar * Y ≤ X := by
    have h1 : zStar * (Y * H) ≤ zStar * h :=
      mul_le_mul_of_nonneg_left hY_avg (by linarith)
    have h2 : zStar * Y * H ≤ X * H := by linarith [h1, hX_avg]
    exact le_of_mul_le_mul_right h2 hH_pos
  have hXY_le : X * Y ≤ zStar := by
    have := mul_le_mul hX_le_zStar hY_le_one hY_pos.le (by linarith)
    linarith
  exact endpoint2_algebra_neg hX_pos hY_pos hzY_le_X hX_le_Y hXY_le hz_gt hz_lt1

private lemma quad_convex_nonpos {B1 B2 B : ℝ} (hlo : B1 ≤ B) (hhi : B ≤ B2)
    (h1 : 3 + 4 * (B1 + B1) + (1 / 2) * (B1 + B1) ^ 2 + 3 * B1 * B1 ≤ 0)
    (h2 : 3 + 4 * (B1 + B2) + (1 / 2) * (B1 + B2) ^ 2 + 3 * B1 * B2 ≤ 0) :
    let q : ℝ → ℝ := fun x => 3 + 4 * (B1 + x) + (1 / 2) * (B1 + x) ^ 2 + 3 * B1 * x
    q B ≤ 0 ∧ (q B = 0 → (B = B1 ∧ q B1 = 0) ∨ (B = B2 ∧ q B2 = 0)) := by
  intro q
  by_cases hB12 : B1 = B2
  · have hBeq : B = B1 := le_antisymm (hB12 ▸ hhi) hlo
    rw [hBeq]
    exact ⟨h1, fun h0 => Or.inl ⟨rfl, h0⟩⟩
  · have hB1_lt_B2 : B1 < B2 := lt_of_le_of_ne (hlo.trans hhi) hB12
    let lam : ℝ := (B - B1) / (B2 - B1)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
    have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hB_comb : B = (1 - lam) * B1 + lam * B2 := by
      dsimp only [lam]; field_simp [(by linarith : B2 - B1 ≠ 0)]; ring
    have hq_ident : q B = (1 - lam) * q B1 + lam * q B2 - (1 / 2) * lam * (1 - lam) * (B2 - B1) ^ 2 := by
      rw [hB_comb]; dsimp only [q]; ring
    have ht1 : (1 - lam) * q B1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlam1) h1
    have ht2 : lam * q B2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam0 h2
    have hsq_pos : 0 < (B2 - B1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hB1_lt_B2)
    have ht3 : 0 ≤ (1 / 2 : ℝ) * lam * (1 - lam) * (B2 - B1) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlam0) (sub_nonneg.mpr hlam1)) hsq_pos.le
    refine ⟨by linarith, fun h0 => ?_⟩
    have hquad0 : lam * (1 - lam) = 0 := by
      have hge0 : 0 ≤ lam * (1 - lam) := mul_nonneg hlam0 (sub_nonneg.mpr hlam1)
      by_contra hne
      have hpos : 0 < lam * (1 - lam) := lt_of_le_of_ne hge0 (Ne.symm hne)
      have h3 : 0 < (1 / 2 : ℝ) * lam * (1 - lam) * (B2 - B1) ^ 2 := by
        have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hpos) hsq_pos
        linarith
      linarith
    rcases mul_eq_zero.mp hquad0 with hlam_eq0 | h1mlam
    · have hBeq : B = B1 := by rw [hB_comb, hlam_eq0]; ring
      exact Or.inl ⟨hBeq, by rw [← hBeq]; exact h0⟩
    · have hlam_eq1 : lam = 1 := by linarith
      have hBeq : B = B2 := by rw [hB_comb, hlam_eq1]; ring
      exact Or.inr ⟨hBeq, by rw [← hBeq]; exact h0⟩

private lemma chamber_half_P4_eq {a b c d : ℝ}
    (hd0 : 0 ≤ d) (hdc : d ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (ha : a ≤ 1 / 2)
    (hsum : b + c + d ≤ a) (hsq : 1 / 4 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
    (h2P : (2 : ℝ) • (WithLp.toLp 2 ![a, b, c, d] : E4) ∈ P4) :
    (a = 1 / 2 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 1 / 2 ∧ b = 1 / 2 ∧ c = 0 ∧ d = 0) := by
  rcases h2P with ⟨z, hz⟩ | ⟨z, hz⟩
  · have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have h3 := hz 3
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    have hz_bound : ∀ (x : ℝ) (n : ℤ), 0 ≤ x → x ≤ 1 / 2 → 2 * x = (n : ℝ) → n = 0 ∨ n = 1 := by
      intro x n hx0 hx1 hxn
      have hlo : 0 ≤ n := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (n : ℝ))
      have hhi : n ≤ 1 := by exact_mod_cast (by linarith : (n : ℝ) ≤ 1)
      omega
    have ha0 : 0 ≤ a := by linarith
    have hb0 : 0 ≤ b := by linarith
    have hc0 : 0 ≤ c := by linarith
    have h0' := hz_bound a (z 0) ha0 ha h0
    have h1' := hz_bound b (z 1) hb0 (hba.trans ha) h1
    have h2' := hz_bound c (z 2) hc0 (hcb.trans (hba.trans ha)) h2
    have h3' := hz_bound d (z 3) hd0 (hdc.trans (hcb.trans (hba.trans ha))) h3
    rcases h0' with e0 | e0 <;> rcases h1' with e1 | e1 <;>
      rcases h2' with e2 | e2 <;> rcases h3' with e3 | e3 <;>
      simp only [e0, e1, e2, e3, Int.cast_zero, Int.cast_one] at h0 h1 h2 h3
    all_goals try (exfalso; nlinarith)
    · left; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exfalso
    have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have h3 := hz 3
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    have hz0 : ∀ (x : ℝ) (n : ℤ), 0 ≤ x → x ≤ 1 / 2 → 2 * x = (n : ℝ) + 1 / 2 → n = 0 := by
      intro x n hx0 hx1 hxn
      have hlo : -1 < n := by exact_mod_cast (by linarith : (-1 : ℝ) < (n : ℝ))
      have hhi : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
      omega
    have ha0 : 0 ≤ a := by linarith
    have hb0 : 0 ≤ b := by linarith
    have hc0 : 0 ≤ c := by linarith
    have e0 := hz0 a (z 0) ha0 ha h0
    have e1 := hz0 b (z 1) hb0 (hba.trans ha) h1
    have e2 := hz0 c (z 2) hc0 (hcb.trans (hba.trans ha)) h2
    have e3 := hz0 d (z 3) hd0 (hdc.trans (hcb.trans (hba.trans ha))) h3
    simp only [e0, e1, e2, e3, Int.cast_zero, zero_add] at h0 h1 h2 h3
    linarith

private lemma chamber_sq_zero_aux {b c d : ℝ} (h : b ^ 2 + c ^ 2 + d ^ 2 = 0) :
    b = 0 ∧ c = 0 ∧ d = 0 := by
  exact ⟨by nlinarith [sq_nonneg c, sq_nonneg d],
    by nlinarith [sq_nonneg b, sq_nonneg d],
    by nlinarith [sq_nonneg b, sq_nonneg c]⟩

private lemma chamber_sq_quarter_aux {b c d : ℝ}
    (hd0 : 0 ≤ d) (hdc : d ≤ c) (hcb : c ≤ b)
    (hsum : b + c + d ≤ 1 / 2) (hsq : b ^ 2 + c ^ 2 + d ^ 2 = 1 / 4) :
    b = 1 / 2 ∧ c = 0 ∧ d = 0 := by
  have hc0 : 0 ≤ c := hd0.trans hdc
  have hb0 : 0 ≤ b := hc0.trans hcb
  have hsq_le : (b + c + d) ^ 2 ≤ 1 / 4 := by nlinarith
  have hcross : 2 * (b * c + b * d + c * d) ≤ 0 := by nlinarith
  have hbc0 : b * c = 0 := by
    nlinarith [mul_nonneg hb0 hd0, mul_nonneg hc0 hd0, mul_nonneg hb0 hc0]
  have hbpos : 0 < b := by nlinarith
  have hc_eq : c = 0 := (mul_eq_zero.mp hbc0).resolve_left hbpos.ne'
  have hd_eq : d = 0 := by linarith
  have hb_eq : b = 1 / 2 := by nlinarith [hc_eq, hd_eq]
  exact ⟨hb_eq, hc_eq, hd_eq⟩

private lemma half_zero_mem_2P4 :
    (2 : ℝ) • (WithLp.toLp 2 ![1 / 2, 0, 0, 0] : E4) ∈ P4 ∧
    (WithLp.toLp 2 ![1 / 2, 0, 0, 0] : E4) ∉ P4 := by
  refine ⟨Or.inl ⟨![1, 0, 0, 0], fun i => by fin_cases i <;> simp⟩, ?_⟩
  rintro (⟨z, hz⟩ | ⟨z, hz⟩)
  · have h0 := hz 0; simp at h0
    have : 2 * z 0 = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (z 0 : ℝ) = 1)
    omega
  · have h1 := hz 1; simp at h1
    have : 2 * z 1 + 1 = 0 := by exact_mod_cast (by linarith : (2 : ℝ) * (z 1 : ℝ) + 1 = 0)
    omega

private lemma half_half_mem_2P4 :
    (2 : ℝ) • (WithLp.toLp 2 ![1 / 2, 1 / 2, 0, 0] : E4) ∈ P4 ∧
    (WithLp.toLp 2 ![1 / 2, 1 / 2, 0, 0] : E4) ∉ P4 := by
  refine ⟨Or.inl ⟨![1, 1, 0, 0], fun i => by fin_cases i <;> simp⟩, ?_⟩
  rintro (⟨z, hz⟩ | ⟨z, hz⟩)
  · have h0 := hz 0; simp at h0
    have : 2 * z 0 = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (z 0 : ℝ) = 1)
    omega
  · have h2 := hz 2; simp at h2
    have : 2 * z 2 + 1 = 0 := by exact_mod_cast (by linarith : (2 : ℝ) * (z 2 : ℝ) + 1 = 0)
    omega

/-- Chamber inequality and equality characterization. -/
private lemma chamber_main {a b c d : ℝ}
    (hd0 : 0 ≤ d) (hdc : d ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (ha : a ≤ 1 / 2)
    (hsum : b + c + d ≤ a) (hsq : 1 / 4 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) :
    F4 a b c d ≤ 0 ∧
      (F4 a b c d = 0 ↔
        ((2 : ℝ) • (WithLp.toLp 2 ![a, b, c, d] : E4) ∈ P4 ∧
          (WithLp.toLp 2 ![a, b, c, d] : E4) ∉ P4)) := by
  let bnew : ℝ := Real.sqrt (b ^ 2 + c ^ 2 + d ^ 2)
  have hbnew_sq : bnew ^ 2 = b ^ 2 + c ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  have hbnew_le_a : bnew ≤ a := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hbnew_ge_lo : Real.sqrt (1 / 4 - a ^ 2) ≤ bnew := Real.sqrt_le_sqrt (by linarith)
  have hconc : F4 a b c d ≤ F4 a bnew 0 0 :=
    chamber_concentrate hd0 hdc hcb hba ha hsum hsq
  let blo : ℝ := Real.sqrt (1 / 4 - a ^ 2)
  have hblo_nn : 0 ≤ blo := Real.sqrt_nonneg _
  have hblo_sq : blo ^ 2 = 1 / 4 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have ha_lb : 1 / Real.sqrt 8 ≤ a := by
    have : 1 / 4 ≤ 2 * a ^ 2 := by nlinarith
    have h8 : (1 / Real.sqrt 8) ^ 2 = 1 / 8 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [Real.sqrt_nonneg 8]
  have hcos_a : 3 / 5 < -Real.cos (2 * Real.pi * a) := neg_cos_2pi_a_gt a ha_lb ha
  have hend1 : F4 a a 0 0 ≤ 0 ∧ (F4 a a 0 0 = 0 ↔ a = 1 / 2) := by
    rw [F4_two_coords]
    let z : ℝ := -Real.cos (2 * Real.pi * a)
    have hfac : 3 + 4 * (Real.cos (2 * Real.pi * a) + Real.cos (2 * Real.pi * a)) +
        1 / 2 * (Real.cos (2 * Real.pi * a) + Real.cos (2 * Real.pi * a)) ^ 2 +
        3 * Real.cos (2 * Real.pi * a) * Real.cos (2 * Real.pi * a) = (5 * z - 3) * (z - 1) := by
      dsimp only [z]; ring
    rw [hfac]
    have hz1 : z ≤ 1 := by dsimp only [z]; linarith [Real.neg_one_le_cos (2 * Real.pi * a)]
    refine ⟨by nlinarith, ?_⟩
    constructor
    · intro h0
      have hz_eq1 : z = 1 := by nlinarith
      have hcos_neg1 : Real.cos (2 * Real.pi * a) = -1 := by dsimp only [z] at hz_eq1; linarith
      by_contra hne
      have hlt : 2 * Real.pi * a < Real.pi := by nlinarith [Real.pi_pos, lt_of_le_of_ne ha hne]
      have ha0 : 0 ≤ a := by linarith
      have hgt : Real.cos Real.pi < Real.cos (2 * Real.pi * a) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg (by positivity) ha0) le_rfl hlt
      rw [Real.cos_pi] at hgt; linarith
    · intro ha2; dsimp only [z]; rw [ha2]
      rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]; norm_num
  have hend2 : F4 a blo 0 0 ≤ 0 ∧ (F4 a blo 0 0 = 0 ↔ a = 1 / 2) := by
    by_cases ha2 : a = 1 / 2
    · subst ha2
      have hblo0 : blo = 0 := by dsimp only [blo]; norm_num
      rw [hblo0, F4_two_coords, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
        mul_zero, Real.cos_pi, Real.cos_zero]
      constructor <;> norm_num
    · have hblo_pos : 0 < blo := Real.sqrt_pos.mpr (by nlinarith [lt_of_le_of_ne ha ha2])
      have hblo_le_a : blo ≤ a := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      have hlt := endpoint2_strict_neg hblo_pos hblo_le_a ha (by linarith [hblo_sq])
      exact ⟨hlt.le, ⟨fun h => (hlt.ne h).elim, fun h => (ha2 h).elim⟩⟩
  have hB_lo : Real.cos (2 * Real.pi * a) ≤ Real.cos (2 * Real.pi * bnew) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      (mul_le_mul_of_nonneg_left hbnew_le_a (by positivity))
  have hB_hi : Real.cos (2 * Real.pi * bnew) ≤ Real.cos (2 * Real.pi * blo) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      (mul_le_mul_of_nonneg_left hbnew_ge_lo (by positivity))
  have hconv : F4 a bnew 0 0 ≤ 0 ∧
      (F4 a bnew 0 0 = 0 → a = 1 / 2 ∧ (bnew = 0 ∨ bnew = 1 / 2)) := by
    have hq_bnew := F4_two_coords a bnew
    have hq_1 := F4_two_coords a a
    have hq_2 := F4_two_coords a blo
    obtain ⟨hle, heq⟩ := quad_convex_nonpos hB_lo hB_hi (hq_1 ▸ hend1.1) (hq_2 ▸ hend2.1)
    rw [hq_bnew]
    refine ⟨hle, fun h0 => ?_⟩
    rcases heq h0 with ⟨hBeq, hq1_0⟩ | ⟨hBeq, hq2_0⟩
    · have ha2 : a = 1 / 2 := hend1.2.mp (hq_1.trans hq1_0)
      have hbnew_eq : bnew = 1 / 2 := by
        by_contra hne
        have hlt : 2 * Real.pi * bnew < 2 * Real.pi * a := by
          have := lt_of_le_of_ne hbnew_le_a (by rw [ha2]; exact hne)
          exact mul_lt_mul_of_pos_left this (by positivity)
        have hgt : Real.cos (2 * Real.pi * a) < Real.cos (2 * Real.pi * bnew) :=
          Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by rw [ha2]; linarith [Real.pi_pos]) hlt
        exact hgt.ne' hBeq
      exact ⟨ha2, Or.inr hbnew_eq⟩
    · have ha2 : a = 1 / 2 := hend2.2.mp (hq_2.trans hq2_0)
      have hblo0 : blo = 0 := by dsimp only [blo]; rw [ha2]; norm_num
      have hbnew_eq : bnew = 0 := by
        by_contra hne
        have hpos : 0 < bnew := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)
        have hlt : Real.cos (2 * Real.pi * bnew) < Real.cos 0 :=
          Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith [Real.pi_pos]) (by positivity)
        rw [hblo0, mul_zero] at hBeq; exact hlt.ne hBeq
      exact ⟨ha2, Or.inl hbnew_eq⟩
  refine ⟨hconc.trans hconv.1, ?_⟩
  constructor
  · intro h0
    have hbnew0 : F4 a bnew 0 0 = 0 := le_antisymm hconv.1 (h0 ▸ hconc)
    obtain ⟨ha2, hbnew_cases⟩ := hconv.2 hbnew0
    rcases hbnew_cases with hb0 | hbhalf
    · obtain ⟨hb_eq, hc_eq, hd_eq⟩ := chamber_sq_zero_aux (by rw [← hbnew_sq, hb0]; norm_num)
      rw [ha2, hb_eq, hc_eq, hd_eq]
      exact half_zero_mem_2P4
    · obtain ⟨hb_eq, hc_eq, hd_eq⟩ :=
        chamber_sq_quarter_aux hd0 hdc hcb (ha2 ▸ hsum) (by rw [← hbnew_sq, hbhalf]; norm_num)
      rw [ha2, hb_eq, hc_eq, hd_eq]
      exact half_half_mem_2P4
  · rintro ⟨h2P, _⟩
    rcases chamber_half_P4_eq hd0 hdc hcb hba ha hsum hsq h2P with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · unfold F4
      rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, mul_zero, Real.cos_pi, Real.cos_zero]
      norm_num
    · unfold F4
      rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, mul_zero, Real.cos_pi, Real.cos_zero]
      norm_num

/-- **Key Lemma 3 (§6 Two-Shell Lemma):** `F(0) = 16`, and at distance `≥ 1/2`
from `P = D*`, `F(x) ≤ 0`, with equality precisely on `(P/2) \ P`. -/
theorem two_shell_lemma : TwoShellLemmaStmt := by
  refine ⟨FTwoShellExp_eq_FTwoShell, FTwoShell_zero, fun x hfar => ?_⟩
  obtain ⟨a, b, c, d, hd0, hdc, hcb, hba, ha, hsum, hsq, hFeq, hPiff⟩ := chamber_reduction x hfar
  obtain ⟨hle, heq⟩ := chamber_main hd0 hdc hcb hba ha hsum hsq
  rw [hFeq, hPiff]
  exact ⟨hle, heq⟩

end HalfIntegralGap.Sec6TwoShell
