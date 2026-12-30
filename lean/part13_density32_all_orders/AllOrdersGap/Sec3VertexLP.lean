-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic

/-!
# Section 3: Elementary 4D Product-Concavity Vertex Theorem & Kernel-Checked Vertex Tables

The vertex calculation verifies the following rational product bounds in Lean.
- `k = 4` (35 choices of `j`): `4 * 5005² * ∏ a_i > 1` (excludes 4 distinct primes ≥ 5)
- `k = 1` (4 choices of `j`): `4 * 440² * ∏ a_i > 1` (gives `mp < 440`)
- `k = 2` (10 choices of `j`): `4 * 1100² * ∏ a_i > 1` (gives `mpq < 1100`), and for
  `j₁ ≥ 1`: `4 * 880² * ∏ a_i > 1` (forces `j₁ = 0` when `N ≥ 880`)
- `k = 3` (20 choices of `j`): `4 * 2400² * ∏ a_i > 1` (gives `N < 2400`), for
  `j₁ ≥ 1`: `4 * 2200² * ∏ a_i > 1` (gives `mpqr < 2200`), and for `j₁ ≥ 2`:
  `4 * 1500² * ∏ a_i > 1` (forces `j₁ = 1` when `N ≥ 1500`).

For `t > 0`, `(a_i + t v_i)(a_i - t v_i) = a_i² - t² v_i² ≤ a_i²` with strict inequality
at a nonzero coordinate of `v`. The `decide` tests certify strict product bounds over
69 × 70 = 4,830 candidate systems. The printed counts and exact minima are separate.
-/

@[expose] public section
noncomputable section

namespace AllOrdersGap.Sec3VertexLP

open Matrix
open scoped BigOperators InnerProductSpace

/-! ## 1. The 8 Integer-Scaled Linear Inequalities (common denominator 4500) -/

/-- Exact integer-scaled `8 × 4` constraint matrix for assignment counts `j : Fin 4 → ℕ`.
Row `r` encodes `∑ c, mat j r c * a c ≥ rhs j r`, obtained by multiplying the 8 inequalities
of §3 by `4500` (rows 0..3) and `1` (rows 4..7). -/
def lpMat (j : Fin 4 → ℕ) (r : Fin 8) (c : Fin 4) : ℤ :=
  let w0 : ℤ := ((1 + j 0 : ℕ) : ℤ) ^ 2
  let w1 : ℤ := ((1 + j 1 : ℕ) : ℤ) ^ 2
  let w2 : ℤ := ((1 + j 2 : ℕ) : ℤ) ^ 2
  let w3 : ℤ := ((1 + j 3 : ℕ) : ℤ) ^ 2
  match r with
  | ⟨0, _⟩ => ![4500 * w0, 0, 0, 0] c
  | ⟨1, _⟩ => ![4500 * w0, 4500 * w1, 0, 0] c
  | ⟨2, _⟩ => ![4500 * w0, 4500 * w1, 4500 * w2, 0] c
  | ⟨3, _⟩ => ![4500 * w0, 4500 * w1, 4500 * w2, 4500 * w3] c
  | ⟨4, _⟩ => ![-3, 4, 0, 0] c
  | ⟨5, _⟩ => ![0, -3, 4, 0] c
  | ⟨6, _⟩ => ![0, 0, -3, 4] c
  | ⟨7, _⟩ => ![0, -7, 5, 5] c

/-- Exact integer RHS for the 8 inequalities of §3 (rows 0..3 scaled by 4500). -/
def lpRhs (j : Fin 4 → ℕ) (r : Fin 8) : ℤ :=
  match r with
  | ⟨0, _⟩ => 18                                         -- 4500 / 250
  | ⟨1, _⟩ => if 0 < j 2 + j 3 then 350 else 125         -- 4500 * 7/90 or 4500 / 36
  | ⟨2, _⟩ => if 0 < j 3 then 1890 else 1125             -- 4500 * 21/50 or 4500 / 4
  | ⟨3, _⟩ => 2250                                       -- 4500 / 2
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 0
  | ⟨6, _⟩ => 0
  | ⟨7, _⟩ => 0

/-- Real feasibility of `a : Fin 4 → ℝ` for the 8 inequalities of §3. -/
def Feasible (j : Fin 4 → ℕ) (a : Fin 4 → ℝ) : Prop :=
  ∀ r : Fin 8, (lpRhs j r : ℝ) ≤ ∑ c : Fin 4, (lpMat j r c : ℝ) * a c

/-- Every feasible `a` has strictly positive coordinates with explicit uniform lower bound. -/
lemma feasible_pos {j : Fin 4 → ℕ} {a : Fin 4 → ℝ} (hf : Feasible j a) :
    let c0 : ℝ := (18 : ℝ) / (4500 * (((1 + j 0 : ℕ) : ℝ) ^ 2))
    0 < c0 ∧ c0 ≤ a 0 ∧ (3 / 4 : ℝ) * c0 ≤ a 1 ∧
      (9 / 16 : ℝ) * c0 ≤ a 2 ∧ (27 / 64 : ℝ) * c0 ≤ a 3 := by
  intro c0
  have hw0 : (0 : ℝ) < ((1 + j 0 : ℕ) : ℝ) ^ 2 := by positivity
  have hc0 : 0 < c0 := by positivity
  have h0 := hf ⟨0, by decide⟩
  have h4 := hf ⟨4, by decide⟩
  have h5 := hf ⟨5, by decide⟩
  have h6 := hf ⟨6, by decide⟩
  simp only [lpRhs, lpMat, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast,
    Int.cast_neg, Int.cast_zero, zero_mul, add_zero, zero_add] at h0 h4 h5 h6
  have ha0 : c0 ≤ a 0 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨hc0, ha0, by linarith, by linarith, by linarith⟩

lemma feasible_coord_pos {j : Fin 4 → ℕ} {a : Fin 4 → ℝ} (hf : Feasible j a) (i : Fin 4) :
    0 < a i := by
  obtain ⟨hc0, h0, h1, h2, h3⟩ := feasible_pos hf
  fin_cases i
  · change 0 < a 0; linarith
  · change 0 < a 1; linarith
  · change 0 < a 2; linarith
  · change 0 < a 3; linarith

/-! ## 2. Elementary 4D Product-Concavity Vertex Theorem -/

/-- If `t > 0`, `v ≠ 0` and `|t v_i| < a_i` for all coordinates, then either `∏ (a_i + t v_i) < ∏ a_i`
or `∏ (a_i - t v_i) < ∏ a_i`. -/
lemma prod_strict_decrease {a v : Fin 4 → ℝ} {t : ℝ}
    (ha : ∀ i, 0 < a i) (hv : v ≠ 0) (ht : 0 < t)
    (hsmall : ∀ i, |t * v i| < a i) :
    (∏ i : Fin 4, (a i + t * v i)) < (∏ i : Fin 4, a i) ∨
    (∏ i : Fin 4, (a i - t * v i)) < (∏ i : Fin 4, a i) := by
  have hne : ∃ i₀ : Fin 4, v i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne
  have hfac_pos : ∀ i : Fin 4, 0 < a i ^ 2 - (t * v i) ^ 2 := by
    intro i
    have h1 := hsmall i
    have h2 : (t * v i) ^ 2 < a i ^ 2 := by
      have habs : |t * v i| < |a i| := by rwa [abs_of_pos (ha i)]
      exact sq_lt_sq.mpr habs
    linarith
  have hfac_le : ∀ i : Fin 4, a i ^ 2 - (t * v i) ^ 2 ≤ a i ^ 2 := by
    intro i; nlinarith [sq_nonneg (t * v i)]
  have hfac_lt : a i₀ ^ 2 - (t * v i₀) ^ 2 < a i₀ ^ 2 := by
    have htv : t * v i₀ ≠ 0 := mul_ne_zero ht.ne' hi₀
    have hsq : 0 < (t * v i₀) ^ 2 := sq_pos_of_ne_zero htv
    linarith
  have hprod_lt : (∏ i : Fin 4, (a i ^ 2 - (t * v i) ^ 2)) < ∏ i : Fin 4, a i ^ 2 := by
    simp only [Fin.prod_univ_four]
    have p0 := hfac_pos 0; have p1 := hfac_pos 1; have p2 := hfac_pos 2; have p3 := hfac_pos 3
    have l0 := hfac_le 0; have l1 := hfac_le 1; have l2 := hfac_le 2; have l3 := hfac_le 3
    have a0 := sq_pos_of_pos (ha 0); have a1 := sq_pos_of_pos (ha 1)
    have a2 := sq_pos_of_pos (ha 2); have a3 := sq_pos_of_pos (ha 3)
    fin_cases i₀
    · have hlt : a 0 ^ 2 - (t * v 0) ^ 2 < a 0 ^ 2 := hfac_lt
      calc (a 0 ^ 2 - (t * v 0) ^ 2) * (a 1 ^ 2 - (t * v 1) ^ 2) * (a 2 ^ 2 - (t * v 2) ^ 2) * (a 3 ^ 2 - (t * v 3) ^ 2)
          < a 0 ^ 2 * (a 1 ^ 2 - (t * v 1) ^ 2) * (a 2 ^ 2 - (t * v 2) ^ 2) * (a 3 ^ 2 - (t * v 3) ^ 2) := by
            have h123 : 0 < (a 1 ^ 2 - (t * v 1) ^ 2) * (a 2 ^ 2 - (t * v 2) ^ 2) * (a 3 ^ 2 - (t * v 3) ^ 2) := by positivity
            nlinarith
        _ ≤ a 0 ^ 2 * a 1 ^ 2 * a 2 ^ 2 * a 3 ^ 2 := by gcongr
    · have hlt : a 1 ^ 2 - (t * v 1) ^ 2 < a 1 ^ 2 := hfac_lt
      calc (a 0 ^ 2 - (t * v 0) ^ 2) * (a 1 ^ 2 - (t * v 1) ^ 2) * (a 2 ^ 2 - (t * v 2) ^ 2) * (a 3 ^ 2 - (t * v 3) ^ 2)
          ≤ a 0 ^ 2 * (a 1 ^ 2 - (t * v 1) ^ 2) * (a 2 ^ 2 - (t * v 2) ^ 2) * (a 3 ^ 2 - (t * v 3) ^ 2) := by gcongr
        _ < a 0 ^ 2 * a 1 ^ 2 * (a 2 ^ 2 - (t * v 2) ^ 2) * (a 3 ^ 2 - (t * v 3) ^ 2) := by
            have h023 : 0 < a 0 ^ 2 * (a 2 ^ 2 - (t * v 2) ^ 2) * (a 3 ^ 2 - (t * v 3) ^ 2) := by positivity
            nlinarith
        _ ≤ a 0 ^ 2 * a 1 ^ 2 * a 2 ^ 2 * a 3 ^ 2 := by gcongr
    · have hlt : a 2 ^ 2 - (t * v 2) ^ 2 < a 2 ^ 2 := hfac_lt
      calc (a 0 ^ 2 - (t * v 0) ^ 2) * (a 1 ^ 2 - (t * v 1) ^ 2) * (a 2 ^ 2 - (t * v 2) ^ 2) * (a 3 ^ 2 - (t * v 3) ^ 2)
          ≤ a 0 ^ 2 * a 1 ^ 2 * (a 2 ^ 2 - (t * v 2) ^ 2) * (a 3 ^ 2 - (t * v 3) ^ 2) := by gcongr
        _ < a 0 ^ 2 * a 1 ^ 2 * a 2 ^ 2 * (a 3 ^ 2 - (t * v 3) ^ 2) := by
            have h013 : 0 < a 0 ^ 2 * a 1 ^ 2 * (a 3 ^ 2 - (t * v 3) ^ 2) := by positivity
            nlinarith
        _ ≤ a 0 ^ 2 * a 1 ^ 2 * a 2 ^ 2 * a 3 ^ 2 := by gcongr
    · have hlt : a 3 ^ 2 - (t * v 3) ^ 2 < a 3 ^ 2 := hfac_lt
      calc (a 0 ^ 2 - (t * v 0) ^ 2) * (a 1 ^ 2 - (t * v 1) ^ 2) * (a 2 ^ 2 - (t * v 2) ^ 2) * (a 3 ^ 2 - (t * v 3) ^ 2)
          ≤ a 0 ^ 2 * a 1 ^ 2 * a 2 ^ 2 * (a 3 ^ 2 - (t * v 3) ^ 2) := by gcongr
        _ < a 0 ^ 2 * a 1 ^ 2 * a 2 ^ 2 * a 3 ^ 2 := by
            have h012 : 0 < a 0 ^ 2 * a 1 ^ 2 * a 2 ^ 2 := by positivity
            nlinarith
  have hmul : (∏ i : Fin 4, (a i + t * v i)) * (∏ i : Fin 4, (a i - t * v i)) <
      (∏ i : Fin 4, a i) ^ 2 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    convert hprod_lt using 2 with i
    ring
  have hp1 : 0 < ∏ i : Fin 4, (a i + t * v i) := by
    refine Finset.prod_pos fun i _ => ?_
    have := (abs_lt.mp (hsmall i)).1
    linarith
  have hp2 : 0 < ∏ i : Fin 4, (a i - t * v i) := by
    refine Finset.prod_pos fun i _ => ?_
    have := (abs_lt.mp (hsmall i)).2
    linarith
  by_contra hnot
  push Not at hnot
  have hge : (∏ i : Fin 4, a i) ^ 2 ≤
      (∏ i : Fin 4, (a i + t * v i)) * (∏ i : Fin 4, (a i - t * v i)) := by
    rw [sq]
    exact mul_le_mul hnot.1 hnot.2 (Finset.prod_nonneg fun i _ => (ha i).le) hp1.le
  linarith

/-- Any feasible point `a₀` dominates the product at some feasible nonsingular 4-constraint vertex. -/
theorem exists_vertex_le {j : Fin 4 → ℕ} {a₀ : Fin 4 → ℝ} (hf₀ : Feasible j a₀) :
    ∃ (idx : Fin 4 → Fin 8) (a : Fin 4 → ℝ),
      StrictMono idx ∧
      Feasible j a ∧
      (Matrix.of fun k c : Fin 4 => (lpMat j (idx k) c : ℝ)).det ≠ 0 ∧
      (∀ k : Fin 4, ∑ c : Fin 4, (lpMat j (idx k) c : ℝ) * a c = (lpRhs j (idx k) : ℝ)) ∧
      (∏ i : Fin 4, a i) ≤ ∏ i : Fin 4, a₀ i := by
  let P0 : ℝ := ∏ i : Fin 4, a₀ i
  have hP0 : 0 < P0 := Finset.prod_pos fun i _ => feasible_coord_pos hf₀ i
  obtain ⟨hc0, _, _, _, _⟩ := feasible_pos hf₀
  set c0 : ℝ := (18 : ℝ) / (4500 * (((1 + j 0 : ℕ) : ℝ) ^ 2))
  set cmin : ℝ := (27 / 64 : ℝ) * c0
  have hcmin : 0 < cmin := by positivity
  let K : Set (Fin 4 → ℝ) := {a | Feasible j a ∧ (∏ i : Fin 4, a i) ≤ P0}
  have ha0K : a₀ ∈ K := ⟨hf₀, le_rfl⟩
  have hK_closed : IsClosed K := by
    have hF : IsClosed {a : Fin 4 → ℝ | Feasible j a} := by
      simp only [Feasible, Set.ofPred_forall]
      refine isClosed_iInter fun r => isClosed_le continuous_const (by fun_prop)
    have hP : IsClosed {a : Fin 4 → ℝ | (∏ i : Fin 4, a i) ≤ P0} :=
      isClosed_le (by fun_prop) continuous_const
    exact hF.inter hP
  have hK_bdd : Bornology.IsBounded K := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨P0 / cmin ^ 3, ?_⟩
    intro a ⟨hfa, hpa⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    obtain ⟨_, h0, h1, h2, h3⟩ := feasible_pos hfa
    have hlow : ∀ k : Fin 4, cmin ≤ a k := by
      intro k; dsimp only [cmin]
      fin_cases k
      · change (27 / 64 : ℝ) * c0 ≤ a 0; linarith
      · change (27 / 64 : ℝ) * c0 ≤ a 1; linarith
      · change (27 / 64 : ℝ) * c0 ≤ a 2; linarith
      · change (27 / 64 : ℝ) * c0 ≤ a 3; linarith
    have hpos : ∀ k : Fin 4, 0 < a k := fun k => lt_of_lt_of_le hcmin (hlow k)
    rw [Real.norm_eq_abs, abs_of_pos (hpos i)]
    rw [le_div_iff₀ (by positivity)]
    have h4 : a i * cmin ^ 3 ≤ ∏ k : Fin 4, a k := by
      rw [Fin.prod_univ_four]
      have h0 := hlow 0; have h1 := hlow 1; have h2 := hlow 2; have h3 := hlow 3
      have hp0 := (hpos 0).le; have hp1 := (hpos 1).le; have hp2 := (hpos 2).le; have hp3 := (hpos 3).le
      have hc0 := hcmin.le
      have h01 : cmin * cmin ≤ a 0 * a 1 := mul_le_mul h0 h1 hc0 hp0
      have h02 : cmin * cmin ≤ a 0 * a 2 := mul_le_mul h0 h2 hc0 hp0
      have h12 : cmin * cmin ≤ a 1 * a 2 := mul_le_mul h1 h2 hc0 hp1
      have h23 : cmin * cmin ≤ a 2 * a 3 := mul_le_mul h2 h3 hc0 hp2
      have h123 : cmin ^ 3 ≤ a 1 * a 2 * a 3 := by
        calc cmin ^ 3 = (cmin * cmin) * cmin := by ring
          _ ≤ (a 1 * a 2) * a 3 := mul_le_mul h12 h3 hc0 (by positivity)
      have h023 : cmin ^ 3 ≤ a 0 * a 2 * a 3 := by
        calc cmin ^ 3 = (cmin * cmin) * cmin := by ring
          _ ≤ (a 0 * a 2) * a 3 := mul_le_mul h02 h3 hc0 (by positivity)
      have h013 : cmin ^ 3 ≤ a 0 * a 1 * a 3 := by
        calc cmin ^ 3 = (cmin * cmin) * cmin := by ring
          _ ≤ (a 0 * a 1) * a 3 := mul_le_mul h01 h3 hc0 (by positivity)
      have h012 : cmin ^ 3 ≤ a 0 * a 1 * a 2 := by
        calc cmin ^ 3 = (cmin * cmin) * cmin := by ring
          _ ≤ (a 0 * a 1) * a 2 := mul_le_mul h01 h2 hc0 (by positivity)
      fin_cases i
      · calc a 0 * cmin ^ 3 ≤ a 0 * (a 1 * a 2 * a 3) := mul_le_mul_of_nonneg_left h123 hp0
          _ = a 0 * a 1 * a 2 * a 3 := by ring
      · calc a 1 * cmin ^ 3 ≤ a 1 * (a 0 * a 2 * a 3) := mul_le_mul_of_nonneg_left h023 hp1
          _ = a 0 * a 1 * a 2 * a 3 := by ring
      · calc a 2 * cmin ^ 3 ≤ a 2 * (a 0 * a 1 * a 3) := mul_le_mul_of_nonneg_left h013 hp2
          _ = a 0 * a 1 * a 2 * a 3 := by ring
      · calc a 3 * cmin ^ 3 ≤ a 3 * (a 0 * a 1 * a 2) := mul_le_mul_of_nonneg_left h012 hp3
          _ = a 0 * a 1 * a 2 * a 3 := by ring
    exact h4.trans hpa
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hcont : ContinuousOn (fun a : Fin 4 → ℝ => ∏ i : Fin 4, a i) K :=
    (by fun_prop : Continuous fun a : Fin 4 → ℝ => ∏ i : Fin 4, a i).continuousOn
  obtain ⟨a, haK, hamin⟩ := hK_compact.exists_isMinOn ⟨a₀, ha0K⟩ hcont
  -- Active constraints at minimizer a
  let T : Finset (Fin 8) := Finset.univ.filter fun r =>
    ∑ c : Fin 4, (lpMat j r c : ℝ) * a c = (lpRhs j r : ℝ)
  let rowVec : Fin 8 → (Fin 4 → ℝ) := fun r c => (lpMat j r c : ℝ)
  -- Claim: the rows in T span all of (Fin 4 → ℝ)
  have hspan : Submodule.span ℝ (rowVec '' (T : Set (Fin 8))) = ⊤ := by
    by_contra hne
    have hlt : Module.finrank ℝ (Submodule.span ℝ (rowVec '' (T : Set (Fin 8)))) <
        Module.finrank ℝ (Fin 4 → ℝ) := Submodule.finrank_lt hne
    -- There is a nonzero vector v orthogonal to all rows in T
    let S := Submodule.span ℝ (rowVec '' (T : Set (Fin 8)))
    let φ : (Fin 4 → ℝ) →ₗ[ℝ] (T → ℝ) :=
      { toFun := fun v r => ∑ c : Fin 4, rowVec r.1 c * v c
        map_add' := fun v w => by ext r; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun s v => by ext r; simp [mul_left_comm, Finset.mul_sum] }
    have hker_nontriv : ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ ∀ r ∈ T, ∑ c : Fin 4, rowVec r c * v c = 0 := by
      -- Standard inner product orthogonal complement in EuclideanSpace ℝ (Fin 4)
      let S' : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
        Submodule.span ℝ ((fun r : Fin 8 => WithLp.toLp 2 (rowVec r)) '' (T : Set (Fin 8)))
      have hne' : S' ≠ ⊤ := by
        intro htop
        apply hne
        rw [eq_top_iff]
        intro x _
        have hx : WithLp.toLp 2 x ∈ S' := by rw [htop]; trivial
        -- Map S' back via WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)
        let e := (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ))
        have hmap : S'.map e.toLinearMap = Submodule.span ℝ (rowVec '' (T : Set (Fin 8))) := by
          rw [Submodule.map_span]
          congr 1
          ext y
          simp [e, Set.mem_image]
        have : e (WithLp.toLp 2 x) ∈ S'.map e.toLinearMap := ⟨WithLp.toLp 2 x, hx, rfl⟩
        rw [hmap] at this
        exact this
      have horth : S'ᗮ ≠ ⊥ := by
        intro hbot
        exact hne' (Submodule.orthogonal_eq_bot_iff.mp hbot)
      obtain ⟨w, hwS, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
      refine ⟨fun c => w c, fun h => hw0 (by ext c; exact congr_fun h c), fun r hr => ?_⟩
      have hmem : WithLp.toLp 2 (rowVec r) ∈ S' :=
        Submodule.subset_span ⟨r, hr, rfl⟩
      have hip := Submodule.inner_right_of_mem_orthogonal hmem hwS
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hip
      simpa [dotProduct, mul_comm] using hip
    obtain ⟨v, hv0, hvT⟩ := hker_nontriv
    -- Pick t > 0 small enough so a ± t•v stays feasible and positive
    have hslack : ∀ r : Fin 8, r ∉ T →
        0 < (∑ c : Fin 4, rowVec r c * a c) - (lpRhs j r : ℝ) := by
      intro r hr
      have hge := haK.1 r
      have hne_r : ∑ c : Fin 4, rowVec r c * a c ≠ (lpRhs j r : ℝ) := by
        intro heq; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq⟩)
      exact sub_pos.mpr (lt_of_le_of_ne hge hne_r.symm)
    -- Bound t using all 8 constraints and all 4 coordinates
    let B1 : Finset ℝ := Finset.univ.image fun i : Fin 4 =>
      a i / (2 * (|v i| + 1))
    let B2 : Finset ℝ := (Finset.univ.filter (· ∉ T)).image fun r : Fin 8 =>
      ((∑ c : Fin 4, rowVec r c * a c) - (lpRhs j r : ℝ)) /
        (2 * (|∑ c : Fin 4, rowVec r c * v c| + 1))
    let B : Finset ℝ := B1 ∪ B2
    have hBne : B.Nonempty := by
      exact Finset.Nonempty.inl ⟨a 0 / (2 * (|v 0| + 1)), Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
    let t : ℝ := B.min' hBne
    have ht_pos : 0 < t := by
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy1
        have := feasible_coord_pos haK.1 i
        positivity
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy2
        have := hslack r (Finset.mem_filter.mp hr).2
        positivity
    have hsmall : ∀ i : Fin 4, |t * v i| < a i := by
      intro i
      have htle : t ≤ a i / (2 * (|v i| + 1)) :=
        Finset.min'_le B _ (Finset.mem_union_left B2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
      rw [abs_mul, abs_of_pos ht_pos]
      have hai := feasible_coord_pos haK.1 i
      have hden : (0 : ℝ) < 2 * (|v i| + 1) := by positivity
      calc t * |v i| ≤ (a i / (2 * (|v i| + 1))) * |v i| :=
            mul_le_mul_of_nonneg_right htle (abs_nonneg _)
        _ < (a i / (2 * (|v i| + 1))) * (2 * (|v i| + 1)) := by
            apply mul_lt_mul_of_pos_left _ (div_pos hai hden)
            linarith [abs_nonneg (v i)]
        _ = a i := div_mul_cancel₀ _ hden.ne'
    have hfeas_pm : ∀ s : ℝ, |s| = t → Feasible j (fun c => a c + s * v c) := by
      intro s hs r
      have hlin : (∑ c : Fin 4, rowVec r c * (a c + s * v c)) =
          (∑ c : Fin 4, rowVec r c * a c) + s * (∑ c : Fin 4, rowVec r c * v c) := by
        simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun c _ => by ring
      change (lpRhs j r : ℝ) ≤ ∑ c : Fin 4, rowVec r c * (a c + s * v c)
      rw [hlin]
      by_cases hr : r ∈ T
      · rw [hvT r hr, mul_zero, add_zero]
        exact haK.1 r
      · have htle : t ≤ ((∑ c : Fin 4, rowVec r c * a c) - (lpRhs j r : ℝ)) /
            (2 * (|∑ c : Fin 4, rowVec r c * v c| + 1)) :=
          Finset.min'_le B _ (Finset.mem_union_right B1
            (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩, rfl⟩))
        have hsl := hslack r hr
        have hden : (0 : ℝ) < 2 * (|∑ c : Fin 4, rowVec r c * v c| + 1) := by positivity
        have hbound : |s * ∑ c : Fin 4, rowVec r c * v c| ≤
            (∑ c : Fin 4, rowVec r c * a c) - (lpRhs j r : ℝ) := by
          rw [abs_mul, hs]
          calc t * |∑ c : Fin 4, rowVec r c * v c|
              ≤ (((∑ c : Fin 4, rowVec r c * a c) - (lpRhs j r : ℝ)) /
                  (2 * (|∑ c : Fin 4, rowVec r c * v c| + 1))) *
                |∑ c : Fin 4, rowVec r c * v c| :=
                mul_le_mul_of_nonneg_right htle (abs_nonneg _)
            _ ≤ (((∑ c : Fin 4, rowVec r c * a c) - (lpRhs j r : ℝ)) /
                  (2 * (|∑ c : Fin 4, rowVec r c * v c| + 1))) *
                (2 * (|∑ c : Fin 4, rowVec r c * v c| + 1)) := by
                apply mul_le_mul_of_nonneg_left _ (div_nonneg hsl.le hden.le)
                linarith [abs_nonneg (∑ c : Fin 4, rowVec r c * v c)]
            _ = (∑ c : Fin 4, rowVec r c * a c) - (lpRhs j r : ℝ) :=
                div_mul_cancel₀ _ hden.ne'
        linarith [(abs_le.mp hbound).1]
    rcases prod_strict_decrease (feasible_coord_pos haK.1) hv0 ht_pos hsmall with hlt1 | hlt2
    · have hmem1 : (fun c => a c + t * v c) ∈ K :=
        ⟨hfeas_pm t (abs_of_pos ht_pos), le_trans hlt1.le haK.2⟩
      exact absurd (hamin hmem1) (not_le_of_gt hlt1)
    · have hmem2 : (fun c => a c + (-t) * v c) ∈ K :=
        ⟨hfeas_pm (-t) (by rw [abs_neg, abs_of_pos ht_pos]), by
          have : (fun c => a c + (-t) * v c) = (fun c => a c - t * v c) := by ext c; ring
          rw [this]; exact le_trans hlt2.le haK.2⟩
      have hmin2 := hamin hmem2
      have : (fun c => a c + (-t) * v c) = (fun c => a c - t * v c) := by ext c; ring
      rw [this] at hmin2
      exact absurd hmin2 (not_le_of_gt hlt2)
  -- Extract a 4-element linearly independent subset of T
  have hgen : ∃ s : Finset (Fin 8), s ⊆ T ∧ s.card = 4 ∧
      LinearIndependent ℝ (fun r : s => rowVec r.1) := by
    let f : T → (Fin 4 → ℝ) := fun r => rowVec r.1
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
      rw [← hspan]
      apply Submodule.span_mono
      rintro y ⟨r, hr, rfl⟩
      exact ⟨⟨r, hr⟩, rfl⟩
    obtain ⟨I, hI_sub, hIspan, hli⟩ := exists_linearIndependent ℝ (Set.range f)
    have : Finite I := ((Set.finite_range f).subset hI_sub).to_subtype
    have : Fintype I := Fintype.ofFinite I
    have hbasis : Module.Basis I ℝ (Fin 4 → ℝ) :=
      Module.Basis.mk (v := (Subtype.val : I → Fin 4 → ℝ)) hli (by
        rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hIspan]; exact hsp)
    have hcard_I : Fintype.card I = 4 := by
      have hfr := Module.finrank_eq_card_basis hbasis
      simp only [Module.finrank_fin_fun] at hfr
      exact hfr.symm
    -- Pick a preimage in T for each element of I
    have hpre : ∀ x : I, ∃ r : T, f r = x.1 := fun x => Set.mem_range.mp (hI_sub x.2)
    choose pre hpre_eq using hpre
    have hpre_inj : Function.Injective pre := fun x₁ x₂ h => by
      apply Subtype.ext; rw [← hpre_eq x₁, ← hpre_eq x₂, h]
    let s : Finset (Fin 8) := Finset.univ.image (fun x : I => (pre x).1)
    have hs_sub : s ⊆ T := by
      intro r hr
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr
      exact (pre x).2
    have hmap_inj : Function.Injective (fun x : I => (pre x).1) :=
      Subtype.val_injective.comp hpre_inj
    have hs_card : s.card = 4 := by
      rw [Finset.card_image_of_injective _ hmap_inj, Finset.card_univ, hcard_I]
    have hs_li : LinearIndependent ℝ (fun r : s => rowVec r.1) := by
      let e : I ≃ s :=
        Equiv.ofBijective (fun x => ⟨(pre x).1, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
          ⟨fun x₁ x₂ h => hmap_inj (congr_arg (Subtype.val : s → Fin 8) h),
           fun r => by
             obtain ⟨x, _, hx⟩ := Finset.mem_image.mp r.2
             exact ⟨x, Subtype.ext hx⟩⟩
      have hcomp : (fun r : s => rowVec r.1) ∘ e = fun x : I => x.1 := by
        ext x c; exact congr_fun (hpre_eq x) c
      exact (linearIndependent_equiv e).mp (by rw [hcomp]; exact hli)
    exact ⟨s, hs_sub, hs_card, hs_li⟩
  obtain ⟨s, hsT, hscard, hsli⟩ := hgen
  let emb : Fin 4 ↪o Fin 8 := s.orderEmbOfFin hscard
  let idx : Fin 4 → Fin 8 := fun k => emb k
  have hmono : StrictMono idx := emb.strictMono
  have hidx_mem : ∀ k : Fin 4, idx k ∈ s := fun k => s.orderEmbOfFin_mem hscard k
  have hli_idx : LinearIndependent ℝ (fun k : Fin 4 => rowVec (idx k)) := by
    let e : Fin 4 → s := fun k => ⟨idx k, hidx_mem k⟩
    have he_inj : Function.Injective e := fun k₁ k₂ h =>
      hmono.injective (congr_arg Subtype.val h)
    exact hsli.comp e he_inj
  have hdet : (Matrix.of fun k c : Fin 4 => (lpMat j (idx k) c : ℝ)).det ≠ 0 := by
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun k c => rowVec (idx k) c
    change M.det ≠ 0
    have hU : IsUnit M := Matrix.linearIndependent_row_iff_isUnit.mp hli_idx
    exact ((Matrix.isUnit_iff_isUnit_det M).mp hU).ne_zero
  refine ⟨idx, a, hmono, haK.1, hdet, ?_, hamin ha0K⟩
  intro k
  have hkT : idx k ∈ T := hsT (hidx_mem k)
  exact (Finset.mem_filter.mp hkT).2

/-! ## 3. Ultra-Fast Pure-`Int` Flat Cramer Checker & Soundness (`decide`) -/

/-- Pure-integer `3 × 3` determinant (zero `Fin`/`Matrix` overhead in kernel reduction). -/
def d3Flat (a b c d e f g h i : ℤ) : ℤ :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- Pure-integer `4 × 4` determinant on four flat rows `(a0, a1, a2, a3)`. -/
def d4Flat (r0 r1 r2 r3 : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  r0.1 * d3Flat r1.2.1 r1.2.2.1 r1.2.2.2 r2.2.1 r2.2.2.1 r2.2.2.2 r3.2.1 r3.2.2.1 r3.2.2.2
  - r0.2.1 * d3Flat r1.1 r1.2.2.1 r1.2.2.2 r2.1 r2.2.2.1 r2.2.2.2 r3.1 r3.2.2.1 r3.2.2.2
  + r0.2.2.1 * d3Flat r1.1 r1.2.1 r1.2.2.2 r2.1 r2.2.1 r2.2.2.2 r3.1 r3.2.1 r3.2.2.2
  - r0.2.2.2 * d3Flat r1.1 r1.2.1 r1.2.2.1 r2.1 r2.2.1 r2.2.2.1 r3.1 r3.2.1 r3.2.2.1

/-- Flat 8-row constraint lookup `(a0, a1, a2, a3, rhs)` in scaled variables `u = 4500 * a`
(for at most four marks each coefficient has absolute value at most 25). -/
def lpRowFlat (j0 j1 j2 j3 : ℕ) (r : ℕ) : (ℤ × ℤ × ℤ × ℤ) × ℤ :=
  let w0 : ℤ := ((1 + j0 : ℕ) : ℤ) * ((1 + j0 : ℕ) : ℤ)
  let w1 : ℤ := ((1 + j1 : ℕ) : ℤ) * ((1 + j1 : ℕ) : ℤ)
  let w2 : ℤ := ((1 + j2 : ℕ) : ℤ) * ((1 + j2 : ℕ) : ℤ)
  let w3 : ℤ := ((1 + j3 : ℕ) : ℤ) * ((1 + j3 : ℕ) : ℤ)
  match r with
  | 0 => ((w0, 0, 0, 0), 18)
  | 1 => ((w0, w1, 0, 0), if 0 < j2 + j3 then 350 else 125)
  | 2 => ((w0, w1, w2, 0), if 0 < j3 then 1890 else 1125)
  | 3 => ((w0, w1, w2, w3), 2250)
  | 4 => ((-3, 4, 0, 0), 0)
  | 5 => ((0, -3, 4, 0), 0)
  | 6 => ((0, 0, -3, 4), 0)
  | _ => ((0, -7, 5, 5), 0)

/-- Flat feasibility check of scaled integer vector `(x0, x1, x2, x3)` with positive denominator `D`. -/
def feasFlat (j0 j1 j2 j3 : ℕ) (D x0 x1 x2 x3 : ℤ) : Bool :=
  let ok (r : ℕ) : Bool :=
    let ((a0, a1, a2, a3), rhs) := lpRowFlat j0 j1 j2 j3 r
    decide (rhs * D ≤ a0 * x0 + a1 * x1 + a2 * x2 + a3 * x3)
  ok 0 && ok 1 && ok 2 && ok 3 && ok 4 && ok 5 && ok 6 && ok 7

/-- Check a single 4-row combination `(i0, i1, i2, i3)` in pure flat `Int` arithmetic. -/
def checkOneComboFlat (j0 j1 j2 j3 : ℕ) (boundNum boundDen : ℤ) (i0 i1 i2 i3 : ℕ) : Bool :=
  let (r0, b0) := lpRowFlat j0 j1 j2 j3 i0
  let (r1, b1) := lpRowFlat j0 j1 j2 j3 i1
  let (r2, b2) := lpRowFlat j0 j1 j2 j3 i2
  let (r3, b3) := lpRowFlat j0 j1 j2 j3 i3
  let D0 := d4Flat r0 r1 r2 r3
  if D0 == 0 then true
  else
    let x0 := d4Flat (b0, r0.2.1, r0.2.2.1, r0.2.2.2) (b1, r1.2.1, r1.2.2.1, r1.2.2.2)
                     (b2, r2.2.1, r2.2.2.1, r2.2.2.2) (b3, r3.2.1, r3.2.2.1, r3.2.2.2)
    let x1 := d4Flat (r0.1, b0, r0.2.2.1, r0.2.2.2) (r1.1, b1, r1.2.2.1, r1.2.2.2)
                     (r2.1, b2, r2.2.2.1, r2.2.2.2) (r3.1, b3, r3.2.2.1, r3.2.2.2)
    let x2 := d4Flat (r0.1, r0.2.1, b0, r0.2.2.2) (r1.1, r1.2.1, b1, r1.2.2.2)
                     (r2.1, r2.2.1, b2, r2.2.2.2) (r3.1, r3.2.1, b3, r3.2.2.2)
    let x3 := d4Flat (r0.1, r0.2.1, r0.2.2.1, b0) (r1.1, r1.2.1, r1.2.2.1, b1)
                     (r2.1, r2.2.1, r2.2.2.1, b2) (r3.1, r3.2.1, r3.2.2.1, b3)
    let D := if 0 < D0 then D0 else -D0
    let y0 := if 0 < D0 then x0 else -x0
    let y1 := if 0 < D0 then x1 else -x1
    let y2 := if 0 < D0 then x2 else -x2
    let y3 := if 0 < D0 then x3 else -x3
    if !feasFlat j0 j1 j2 j3 D y0 y1 y2 y3 then true
    else decide (boundNum * (4500 * 4500 * 4500 * 4500) * (D * D * D * D) <
      4 * boundDen * (y0 * y1 * y2 * y3))

/-- Explicit list of all 70 strictly increasing 4-subsets of `{0, ..., 7}`. -/
def combos84Flat : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,2,7),
   (0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,3,7),(0,1,4,5),
   (0,1,4,6),(0,1,4,7),(0,1,5,6),(0,1,5,7),(0,1,6,7),
   (0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,3,7),(0,2,4,5),
   (0,2,4,6),(0,2,4,7),(0,2,5,6),(0,2,5,7),(0,2,6,7),
   (0,3,4,5),(0,3,4,6),(0,3,4,7),(0,3,5,6),(0,3,5,7),
   (0,3,6,7),(0,4,5,6),(0,4,5,7),(0,4,6,7),(0,5,6,7),
   (1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,3,7),(1,2,4,5),
   (1,2,4,6),(1,2,4,7),(1,2,5,6),(1,2,5,7),(1,2,6,7),
   (1,3,4,5),(1,3,4,6),(1,3,4,7),(1,3,5,6),(1,3,5,7),
   (1,3,6,7),(1,4,5,6),(1,4,5,7),(1,4,6,7),(1,5,6,7),
   (2,3,4,5),(2,3,4,6),(2,3,4,7),(2,3,5,6),(2,3,5,7),
   (2,3,6,7),(2,4,5,6),(2,4,5,7),(2,4,6,7),(2,5,6,7),
   (3,4,5,6),(3,4,5,7),(3,4,6,7),(3,5,6,7),(4,5,6,7)]

def checkAllVerticesFlat (j0 j1 j2 j3 : ℕ) (boundNum boundDen : ℤ) : Bool :=
  combos84Flat.all fun (i0, i1, i2, i3) => checkOneComboFlat j0 j1 j2 j3 boundNum boundDen i0 i1 i2 i3

private lemma mem_combos84Flat_aux :
    (List.finRange 8).all (fun a =>
      (List.finRange 8).all (fun b =>
        (List.finRange 8).all (fun c =>
          (List.finRange 8).all (fun d =>
            !(decide (a < b) && decide (b < c) && decide (c < d)) ||
              decide ((a.val, b.val, c.val, d.val) ∈ combos84Flat))))) = true := by
  decide

private lemma mem_combos84Flat {idx : Fin 4 → Fin 8} (hmono : StrictMono idx) :
    ((idx 0).val, (idx 1).val, (idx 2).val, (idx 3).val) ∈ combos84Flat := by
  have h1 := List.all_eq_true.mp mem_combos84Flat_aux (idx 0) (List.mem_finRange _)
  have h2 := List.all_eq_true.mp h1 (idx 1) (List.mem_finRange _)
  have h3 := List.all_eq_true.mp h2 (idx 2) (List.mem_finRange _)
  have h4 := List.all_eq_true.mp h3 (idx 3) (List.mem_finRange _)
  have h01 : idx 0 < idx 1 := hmono (by decide)
  have h12 : idx 1 < idx 2 := hmono (by decide)
  have h23 : idx 2 < idx 3 := hmono (by decide)
  simp only [h01, h12, h23, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] at h4
  exact h4

/-- Scaled `8 × 4` matrix in `u = 4500 * a` (entries `≤ 25`). -/
def lpMatU (j : Fin 4 → ℕ) (r : Fin 8) (c : Fin 4) : ℤ :=
  let w0 : ℤ := ((1 + j 0 : ℕ) : ℤ) ^ 2
  let w1 : ℤ := ((1 + j 1 : ℕ) : ℤ) ^ 2
  let w2 : ℤ := ((1 + j 2 : ℕ) : ℤ) ^ 2
  let w3 : ℤ := ((1 + j 3 : ℕ) : ℤ) ^ 2
  match r with
  | ⟨0, _⟩ => ![w0, 0, 0, 0] c
  | ⟨1, _⟩ => ![w0, w1, 0, 0] c
  | ⟨2, _⟩ => ![w0, w1, w2, 0] c
  | ⟨3, _⟩ => ![w0, w1, w2, w3] c
  | ⟨4, _⟩ => ![-3, 4, 0, 0] c
  | ⟨5, _⟩ => ![0, -3, 4, 0] c
  | ⟨6, _⟩ => ![0, 0, -3, 4] c
  | ⟨7, _⟩ => ![0, -7, 5, 5] c

private lemma lpRowFlat_spec (j : Fin 4 → ℕ) (r : Fin 8) :
    lpRowFlat (j 0) (j 1) (j 2) (j 3) r.val =
      ((lpMatU j r 0, lpMatU j r 1, lpMatU j r 2, lpMatU j r 3), lpRhs j r) := by
  fin_cases r <;> simp [lpRowFlat, lpMatU, lpRhs, sq]

private lemma lpMatU_mul_4500 (j : Fin 4 → ℕ) (r : Fin 8) (a : Fin 4 → ℝ) :
    (∑ c : Fin 4, (lpMatU j r c : ℝ) * (4500 * a c)) =
      (if r.val < 4 then 1 else 4500) * (∑ c : Fin 4, (lpMat j r c : ℝ) * a c) := by
  fin_cases r <;>
    simp only [lpMatU, lpMat, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast,
      Int.cast_neg, Int.cast_zero, zero_mul, add_zero, zero_add,
      (by decide : (0 : ℕ) < 4), (by decide : (1 : ℕ) < 4),
      (by decide : (2 : ℕ) < 4), (by decide : (3 : ℕ) < 4),
      (by decide : ¬ (4 : ℕ) < 4), (by decide : ¬ (5 : ℕ) < 4),
      (by decide : ¬ (6 : ℕ) < 4), (by decide : ¬ (7 : ℕ) < 4), ↓reduceIte] <;>
    ring

private lemma d4Flat_eq_det (M : Matrix (Fin 4) (Fin 4) ℤ) :
    d4Flat (M 0 0, M 0 1, M 0 2, M 0 3)
           (M 1 0, M 1 1, M 1 2, M 1 3)
           (M 2 0, M 2 1, M 2 2, M 2 3)
           (M 3 0, M 3 1, M 3 2, M 3 3) = M.det := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.det_fin_three,
    Fin.succAbove, Fin.castSucc_zero, Fin.castSucc_one, Fin.val_zero, Fin.val_one, Fin.val_two,
    d4Flat, d3Flat]
  simp only [show (0 : Fin 4) < 1 by decide, show (0 : Fin 4) < 2 by decide,
    show (0 : Fin 4) < 3 by decide, show (1 : Fin 4) < 2 by decide,
    show (1 : Fin 4) < 3 by decide, show (2 : Fin 4) < 3 by decide,
    show ¬ (1 : Fin 4) < 1 by decide, show ¬ (2 : Fin 4) < 1 by decide,
    show ¬ (2 : Fin 4) < 2 by decide,
    show ¬ (0 : Fin 4) < 0 by decide, show ¬ (1 : Fin 4) < 0 by decide,
    show ¬ (2 : Fin 4) < 0 by decide,
    ↓reduceIte, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc,
    Fin.reduceCastSucc, Fin.isValue, show ((3 : Fin 4) : ℕ) = 3 by rfl]
  norm_num
  ring

private lemma cramerFlat_spec (M : Matrix (Fin 4) (Fin 4) ℤ) (b : Fin 4 → ℤ) :
    let x : Fin 4 → ℤ :=
      ![d4Flat (b 0, M 0 1, M 0 2, M 0 3) (b 1, M 1 1, M 1 2, M 1 3)
               (b 2, M 2 1, M 2 2, M 2 3) (b 3, M 3 1, M 3 2, M 3 3),
        d4Flat (M 0 0, b 0, M 0 2, M 0 3) (M 1 0, b 1, M 1 2, M 1 3)
               (M 2 0, b 2, M 2 2, M 2 3) (M 3 0, b 3, M 3 2, M 3 3),
        d4Flat (M 0 0, M 0 1, b 0, M 0 3) (M 1 0, M 1 1, b 1, M 1 3)
               (M 2 0, M 2 1, b 2, M 2 3) (M 3 0, M 3 1, b 3, M 3 3),
        d4Flat (M 0 0, M 0 1, M 0 2, b 0) (M 1 0, M 1 1, M 1 2, b 1)
               (M 2 0, M 2 1, M 2 2, b 2) (M 3 0, M 3 1, M 3 2, b 3)]
    M *ᵥ x = M.det • b := by
  intro x
  have hEq : x = M.adjugate *ᵥ b := by
    ext c
    rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, ← Matrix.det_transpose, ← d4Flat_eq_det]
    fin_cases c <;> (simp [x, Matrix.transpose_apply]; unfold d4Flat d3Flat; ring)
  rw [hEq, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Soundness of `checkAllVerticesFlat`: if `decide` returns `true`, then every feasible
`a₀ : Fin 4 → ℝ` satisfies `boundNum / boundDen < 4 * (a₀ 0 * a₀ 1 * a₀ 2 * a₀ 3)`. -/
theorem checkAllVerticesFlat_sound {j : Fin 4 → ℕ} {boundNum boundDen : ℤ}
    (hden : 0 < boundDen)
    (hchk : checkAllVerticesFlat (j 0) (j 1) (j 2) (j 3) boundNum boundDen = true)
    {a₀ : Fin 4 → ℝ} (hf₀ : Feasible j a₀) :
    (boundNum : ℝ) / (boundDen : ℝ) < 4 * (a₀ 0 * a₀ 1 * a₀ 2 * a₀ 3) := by
  obtain ⟨idx, a, hmono, hfa, hdet, heq, hprod_le⟩ := exists_vertex_le hf₀
  have hspec := List.all_eq_true.mp hchk _ (mem_combos84Flat hmono)
  let M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun k c => lpMatU j (idx k) c
  let b : Fin 4 → ℤ := fun k => lpRhs j (idx k)
  let MR : Matrix (Fin 4) (Fin 4) ℝ := M.map Int.cast
  have hMR_det : MR.det = (M.det : ℝ) := by
    simpa [MR] using (RingHom.map_det (Int.castRingHom ℝ) M).symm
  -- Row scaling relating MR to the unscaled matrix of lpMat
  let Morig : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k c => (lpMat j (idx k) c : ℝ)
  let scale : Fin 4 → ℝ := fun k => if (idx k).val < 4 then 1 / 4500 else 1
  have hMrow : ∀ k c : Fin 4, MR k c = scale k * Morig k c := by
    intro k c
    simp only [MR, M, Morig, scale, Matrix.map_apply, Matrix.of_apply]
    generalize idx k = r
    fin_cases r <;> fin_cases c <;>
      simp [lpMatU, lpMat]
  have hMR_ne : MR.det ≠ 0 := by
    have hdiag : MR = Matrix.diagonal scale * Morig := by
      ext k c; simp [Matrix.diagonal_mul, hMrow]
    rw [hdiag, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => ?_) hdet
    dsimp [scale]; split_ifs <;> norm_num
  have hMdet_ne : M.det ≠ 0 := by
    intro h0; apply hMR_ne; rw [hMR_det, h0, Int.cast_zero]
  -- Identify flat rows with M and b
  have hr0 := lpRowFlat_spec j (idx 0)
  have hr1 := lpRowFlat_spec j (idx 1)
  have hr2 := lpRowFlat_spec j (idx 2)
  have hr3 := lpRowFlat_spec j (idx 3)
  simp only [checkOneComboFlat, hr0, hr1, hr2, hr3] at hspec
  set D0 := d4Flat (lpMatU j (idx 0) 0, lpMatU j (idx 0) 1, lpMatU j (idx 0) 2, lpMatU j (idx 0) 3)
                   (lpMatU j (idx 1) 0, lpMatU j (idx 1) 1, lpMatU j (idx 1) 2, lpMatU j (idx 1) 3)
                   (lpMatU j (idx 2) 0, lpMatU j (idx 2) 1, lpMatU j (idx 2) 2, lpMatU j (idx 2) 3)
                   (lpMatU j (idx 3) 0, lpMatU j (idx 3) 1, lpMatU j (idx 3) 2, lpMatU j (idx 3) 3)
  have hD0_eq : D0 = M.det := d4Flat_eq_det M
  have hD0_ne : (D0 == 0) = false := by
    rw [beq_eq_false_iff_ne, hD0_eq]; exact hMdet_ne
  simp only [hD0_ne, Bool.false_eq_true, ↓reduceIte] at hspec
  let xVec : Fin 4 → ℤ :=
    ![d4Flat (b 0, M 0 1, M 0 2, M 0 3) (b 1, M 1 1, M 1 2, M 1 3)
             (b 2, M 2 1, M 2 2, M 2 3) (b 3, M 3 1, M 3 2, M 3 3),
      d4Flat (M 0 0, b 0, M 0 2, M 0 3) (M 1 0, b 1, M 1 2, M 1 3)
             (M 2 0, b 2, M 2 2, M 2 3) (M 3 0, b 3, M 3 2, M 3 3),
      d4Flat (M 0 0, M 0 1, b 0, M 0 3) (M 1 0, M 1 1, b 1, M 1 3)
             (M 2 0, M 2 1, b 2, M 2 3) (M 3 0, M 3 1, b 3, M 3 3),
      d4Flat (M 0 0, M 0 1, M 0 2, b 0) (M 1 0, M 1 1, M 1 2, b 1)
             (M 2 0, M 2 1, M 2 2, b 2) (M 3 0, M 3 1, M 3 2, b 3)]
  let u : Fin 4 → ℝ := fun c => 4500 * a c
  have hu_eq : ∀ c : Fin 4, (M.det : ℝ) * u c = (xVec c : ℝ) := by
    have hMu : MR *ᵥ u = fun k => (b k : ℝ) := by
      ext k
      simp only [MR, M, b, u, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply]
      have h1 := lpMatU_mul_4500 j (idx k) a
      rw [h1, heq k]
      generalize idx k = r
      fin_cases r <;> simp [lpRhs]
    have hMc : MR *ᵥ (fun c => (xVec c : ℝ)) = (M.det : ℝ) • (fun k => (b k : ℝ)) := by
      have h1 := congr_arg (fun v : Fin 4 → ℤ => fun k => (v k : ℝ)) (cramerFlat_spec M b)
      ext k
      have hk := congr_fun h1 k
      simpa [MR, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul] using hk
    have hdiff : MR *ᵥ ((M.det : ℝ) • u - fun c => (xVec c : ℝ)) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hMu, hMc, sub_self]
    have hzero : (M.det : ℝ) • u - (fun c => (xVec c : ℝ)) = 0 := by
      have hmul := congr_arg (MR.adjugate *ᵥ ·) hdiff
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
      exact (smul_eq_zero.mp hmul).resolve_left hMR_ne
    intro c
    exact sub_eq_zero.mp (congr_fun hzero c)
  set D := if 0 < D0 then D0 else -D0
  set y0 := if 0 < D0 then xVec 0 else -xVec 0
  set y1 := if 0 < D0 then xVec 1 else -xVec 1
  set y2 := if 0 < D0 then xVec 2 else -xVec 2
  set y3 := if 0 < D0 then xVec 3 else -xVec 3
  have hD_pos : 0 < D := by dsimp [D]; rw [hD0_eq] at *; split_ifs <;> omega
  have hy_eq : (D : ℝ) * u 0 = (y0 : ℝ) ∧ (D : ℝ) * u 1 = (y1 : ℝ) ∧
               (D : ℝ) * u 2 = (y2 : ℝ) ∧ (D : ℝ) * u 3 = (y3 : ℝ) := by
    have h0 := hu_eq 0; have h1 := hu_eq 1; have h2 := hu_eq 2; have h3 := hu_eq 3
    rw [← hD0_eq] at h0 h1 h2 h3
    dsimp [D, y0, y1, y2, y3]
    split_ifs <;> refine ⟨by push_cast; linarith, by push_cast; linarith,
      by push_cast; linarith, by push_cast; linarith⟩
  have hfeas_true : feasFlat (j 0) (j 1) (j 2) (j 3) D y0 y1 y2 y3 = true := by
    unfold feasFlat
    have hrow : ∀ r : Fin 8,
        decide ((lpRowFlat (j 0) (j 1) (j 2) (j 3) r.val).2 * D ≤
          (lpRowFlat (j 0) (j 1) (j 2) (j 3) r.val).1.1 * y0 +
          (lpRowFlat (j 0) (j 1) (j 2) (j 3) r.val).1.2.1 * y1 +
          (lpRowFlat (j 0) (j 1) (j 2) (j 3) r.val).1.2.2.1 * y2 +
          (lpRowFlat (j 0) (j 1) (j 2) (j 3) r.val).1.2.2.2 * y3) = true := by
      intro r
      rw [lpRowFlat_spec j r, decide_eq_true_iff]
      have hr := hfa r
      have hsc := lpMatU_mul_4500 j r a
      have hr_u : (lpRhs j r : ℝ) ≤ ∑ c : Fin 4, (lpMatU j r c : ℝ) * u c := by
        dsimp only [u]
        rw [hsc]
        fin_cases r <;> simp [lpRhs] at hr ⊢ <;> linarith
      simp only [Fin.sum_univ_four] at hr_u
      have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
      have hmul : (lpRhs j r : ℝ) * (D : ℝ) ≤
          ((lpMatU j r 0 : ℝ) * u 0 + (lpMatU j r 1 : ℝ) * u 1 +
           (lpMatU j r 2 : ℝ) * u 2 + (lpMatU j r 3 : ℝ) * u 3) * (D : ℝ) :=
        mul_le_mul_of_nonneg_right hr_u hDR.le
      have hrhs : ((lpMatU j r 0 : ℝ) * u 0 + (lpMatU j r 1 : ℝ) * u 1 +
           (lpMatU j r 2 : ℝ) * u 2 + (lpMatU j r 3 : ℝ) * u 3) * (D : ℝ) =
          (lpMatU j r 0 : ℝ) * (y0 : ℝ) + (lpMatU j r 1 : ℝ) * (y1 : ℝ) +
          (lpMatU j r 2 : ℝ) * (y2 : ℝ) + (lpMatU j r 3 : ℝ) * (y3 : ℝ) := by
        linear_combination (lpMatU j r 0 : ℝ) * hy_eq.1 + (lpMatU j r 1 : ℝ) * hy_eq.2.1 +
          (lpMatU j r 2 : ℝ) * hy_eq.2.2.1 + (lpMatU j r 3 : ℝ) * hy_eq.2.2.2
      rw [hrhs] at hmul
      exact_mod_cast hmul
    have r0 := hrow ⟨0, by decide⟩; have r1 := hrow ⟨1, by decide⟩
    have r2 := hrow ⟨2, by decide⟩; have r3 := hrow ⟨3, by decide⟩
    have r4 := hrow ⟨4, by decide⟩; have r5 := hrow ⟨5, by decide⟩
    have r6 := hrow ⟨6, by decide⟩; have r7 := hrow ⟨7, by decide⟩
    simp only [r0, r1, r2, r3, r4, r5, r6, r7, Bool.and_self]
  change (if !feasFlat (j 0) (j 1) (j 2) (j 3) D y0 y1 y2 y3 then true
    else decide (boundNum * (4500 * 4500 * 4500 * 4500) * (D * D * D * D) <
      4 * boundDen * (y0 * y1 * y2 * y3))) = true at hspec
  simp only [hfeas_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_iff] at hspec
  have hspecR : (boundNum : ℝ) * (4500 * 4500 * 4500 * 4500 : ℝ) *
      ((D : ℝ) * (D : ℝ) * (D : ℝ) * (D : ℝ)) <
      4 * (boundDen : ℝ) * ((y0 : ℝ) * (y1 : ℝ) * (y2 : ℝ) * (y3 : ℝ)) := by
    exact_mod_cast hspec
  have hprod_y : (y0 : ℝ) * (y1 : ℝ) * (y2 : ℝ) * (y3 : ℝ) =
      (4500 * 4500 * 4500 * 4500 : ℝ) * ((D : ℝ) * (D : ℝ) * (D : ℝ) * (D : ℝ)) *
        (a 0 * a 1 * a 2 * a 3) := by
    rw [← hy_eq.1, ← hy_eq.2.1, ← hy_eq.2.2.1, ← hy_eq.2.2.2]
    dsimp only [u]; ring
  rw [hprod_y] at hspecR
  have hD4_pos : (0 : ℝ) < (4500 * 4500 * 4500 * 4500 : ℝ) *
      ((D : ℝ) * (D : ℝ) * (D : ℝ) * (D : ℝ)) := by
    have : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    positivity
  have hdenR : (0 : ℝ) < (boundDen : ℝ) := by exact_mod_cast hden
  have hlt_a : (boundNum : ℝ) / (boundDen : ℝ) < 4 * (a 0 * a 1 * a 2 * a 3) := by
    rw [div_lt_iff₀ hdenR]; nlinarith
  have hprod_eq : a 0 * a 1 * a 2 * a 3 ≤ a₀ 0 * a₀ 1 * a₀ 2 * a₀ 3 := by
    simpa [Fin.prod_univ_four, mul_assoc] using hprod_le
  linarith

/-! ## 4. Kernel-Checked Rational LP Bounds for All 69 `j`-Vectors (`k = 4, 3, 2, 1`) -/

/-- Enumerate all 4-tuples `(j0, j1, j2, j3)` summing to `k`. -/
def tuplesSumFlat (k : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range (k + 1)).flatMap fun j0 =>
  (List.range (k + 1 - j0)).flatMap fun j1 =>
  (List.range (k + 1 - j0 - j1)).map fun j2 =>
    (j0, j1, j2, k - j0 - j1 - j2)

lemma mem_tuplesSumFlat {k : ℕ} {j : Fin 4 → ℕ} (hsum : ∑ i : Fin 4, j i = k) :
    (j 0, j 1, j 2, j 3) ∈ tuplesSumFlat k := by
  simp only [Fin.sum_univ_four] at hsum
  have h3 : j 3 = k - j 0 - j 1 - j 2 := by omega
  rw [h3]
  simp only [tuplesSumFlat, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨j 0, by omega, j 1, by omega, j 2, by omega, rfl⟩

private lemma check_k4_0 :
    ((tuplesSumFlat 4).filter (fun t => t.1 == 0)).all
      (fun (a, b, c, d) => checkAllVerticesFlat a b c d 1 (5005 * 5005)) = true := by decide
private lemma check_k4_1 :
    ((tuplesSumFlat 4).filter (fun t => t.1 == 1)).all
      (fun (a, b, c, d) => checkAllVerticesFlat a b c d 1 (5005 * 5005)) = true := by decide
private lemma check_k4_2 :
    ((tuplesSumFlat 4).filter (fun t => t.1 == 2)).all
      (fun (a, b, c, d) => checkAllVerticesFlat a b c d 1 (5005 * 5005)) = true := by decide
private lemma check_k4_3 :
    ((tuplesSumFlat 4).filter (fun t => t.1 == 3)).all
      (fun (a, b, c, d) => checkAllVerticesFlat a b c d 1 (5005 * 5005)) = true := by decide
private lemma check_k4_4 :
    ((tuplesSumFlat 4).filter (fun t => t.1 == 4)).all
      (fun (a, b, c, d) => checkAllVerticesFlat a b c d 1 (5005 * 5005)) = true := by decide

lemma check_k1 :
    (tuplesSumFlat 1).all
      (fun (a, b, c, d) => checkAllVerticesFlat a b c d 1 (440 * 440)) = true := by decide

lemma check_k2 :
    (tuplesSumFlat 2).all
      (fun (a, b, c, d) => checkAllVerticesFlat a b c d 1 (1100 * 1100)) = true := by decide

lemma check_k2_j1_pos :
    ((tuplesSumFlat 2).filter (fun t => decide (1 ≤ t.1))).all
      (fun (a, b, c, d) => checkAllVerticesFlat a b c d 1 (880 * 880)) = true := by decide

private lemma check_k3_0 :
    ((tuplesSumFlat 3).filter (fun t => t.1 == 0)).all
      (fun (a, b, c, d) => checkAllVerticesFlat a b c d 1 (2400 * 2400)) = true := by decide
private lemma check_k3_pos :
    ((tuplesSumFlat 3).filter (fun t => decide (1 ≤ t.1))).all
      (fun (a, b, c, d) => checkAllVerticesFlat a b c d 1 (2400 * 2400)) = true := by decide

lemma check_k3_j1_pos :
    ((tuplesSumFlat 3).filter (fun t => decide (1 ≤ t.1))).all
      (fun (a, b, c, d) => checkAllVerticesFlat a b c d 1 (2200 * 2200)) = true := by decide

lemma check_k3_j1_ge2 :
    ((tuplesSumFlat 3).filter (fun t => decide (2 ≤ t.1))).all
      (fun (a, b, c, d) => checkAllVerticesFlat a b c d 1 (1500 * 1500)) = true := by decide

/-! ## 5. Exported Real Theorems for §§3–4 -/

theorem bound_k4 {j : Fin 4 → ℕ} (hs : ∑ i : Fin 4, j i = 4)
    {a : Fin 4 → ℝ} (hf : Feasible j a) :
    (1 : ℝ) / (5005 ^ 2 : ℝ) < 4 * (a 0 * a 1 * a 2 * a 3) := by
  have hm := mem_tuplesSumFlat hs
  have hj0 : j 0 ≤ 4 := by simp only [Fin.sum_univ_four] at hs; omega
  have hchk : checkAllVerticesFlat (j 0) (j 1) (j 2) (j 3) 1 (5005 * 5005) = true := by
    interval_cases h : j 0
    · exact List.all_eq_true.mp check_k4_0 (0, j 1, j 2, j 3) (List.mem_filter.mpr ⟨hm, by simp⟩)
    · exact List.all_eq_true.mp check_k4_1 (1, j 1, j 2, j 3) (List.mem_filter.mpr ⟨hm, by simp⟩)
    · exact List.all_eq_true.mp check_k4_2 (2, j 1, j 2, j 3) (List.mem_filter.mpr ⟨hm, by simp⟩)
    · exact List.all_eq_true.mp check_k4_3 (3, j 1, j 2, j 3) (List.mem_filter.mpr ⟨hm, by simp⟩)
    · exact List.all_eq_true.mp check_k4_4 (4, j 1, j 2, j 3) (List.mem_filter.mpr ⟨hm, by simp⟩)
  have h' := checkAllVerticesFlat_sound (by norm_num) hchk hf
  norm_num at h' ⊢; exact h'

theorem bound_k1 {j : Fin 4 → ℕ} (hs : ∑ i : Fin 4, j i = 1)
    {a : Fin 4 → ℝ} (hf : Feasible j a) :
    (1 : ℝ) / (440 ^ 2 : ℝ) < 4 * (a 0 * a 1 * a 2 * a 3) := by
  have hchk := List.all_eq_true.mp check_k1 (j 0, j 1, j 2, j 3) (mem_tuplesSumFlat hs)
  have h' := checkAllVerticesFlat_sound (by norm_num) hchk hf
  norm_num at h' ⊢; exact h'

theorem bound_k2 {j : Fin 4 → ℕ} (hs : ∑ i : Fin 4, j i = 2)
    {a : Fin 4 → ℝ} (hf : Feasible j a) :
    (1 : ℝ) / (1100 ^ 2 : ℝ) < 4 * (a 0 * a 1 * a 2 * a 3) := by
  have hchk := List.all_eq_true.mp check_k2 (j 0, j 1, j 2, j 3) (mem_tuplesSumFlat hs)
  have h' := checkAllVerticesFlat_sound (by norm_num) hchk hf
  norm_num at h' ⊢; exact h'

theorem bound_k2_j1_pos {j : Fin 4 → ℕ} (hs : ∑ i : Fin 4, j i = 2) (hj : 1 ≤ j 0)
    {a : Fin 4 → ℝ} (hf : Feasible j a) :
    (1 : ℝ) / (880 ^ 2 : ℝ) < 4 * (a 0 * a 1 * a 2 * a 3) := by
  let t : ℕ × ℕ × ℕ × ℕ := (j 0, j 1, j 2, j 3)
  have hmem : t ∈ (tuplesSumFlat 2).filter (fun x => decide (1 ≤ x.1)) :=
    List.mem_filter.mpr ⟨mem_tuplesSumFlat hs, decide_eq_true hj⟩
  have hchk := List.all_eq_true.mp check_k2_j1_pos t hmem
  have h' := checkAllVerticesFlat_sound (by norm_num) hchk hf
  norm_num at h' ⊢; exact h'

theorem bound_k3_all {j : Fin 4 → ℕ} (hs : ∑ i : Fin 4, j i = 3)
    {a : Fin 4 → ℝ} (hf : Feasible j a) :
    (1 : ℝ) / (2400 ^ 2 : ℝ) < 4 * (a 0 * a 1 * a 2 * a 3) := by
  let t : ℕ × ℕ × ℕ × ℕ := (j 0, j 1, j 2, j 3)
  have hm : t ∈ tuplesSumFlat 3 := mem_tuplesSumFlat hs
  have hchk : checkAllVerticesFlat (j 0) (j 1) (j 2) (j 3) 1 (2400 * 2400) = true := by
    by_cases h0 : j 0 = 0
    · exact List.all_eq_true.mp check_k3_0 t (List.mem_filter.mpr ⟨hm, by simp [t, h0]⟩)
    · exact List.all_eq_true.mp check_k3_pos t (List.mem_filter.mpr ⟨hm, decide_eq_true (by dsimp [t]; omega)⟩)
  have h' := checkAllVerticesFlat_sound (by norm_num) hchk hf
  norm_num at h' ⊢; exact h'

theorem bound_k3_j1_pos {j : Fin 4 → ℕ} (hs : ∑ i : Fin 4, j i = 3) (hj : 1 ≤ j 0)
    {a : Fin 4 → ℝ} (hf : Feasible j a) :
    (1 : ℝ) / (2200 ^ 2 : ℝ) < 4 * (a 0 * a 1 * a 2 * a 3) := by
  let t : ℕ × ℕ × ℕ × ℕ := (j 0, j 1, j 2, j 3)
  have hmem : t ∈ (tuplesSumFlat 3).filter (fun x => decide (1 ≤ x.1)) :=
    List.mem_filter.mpr ⟨mem_tuplesSumFlat hs, decide_eq_true hj⟩
  have hchk := List.all_eq_true.mp check_k3_j1_pos t hmem
  have h' := checkAllVerticesFlat_sound (by norm_num) hchk hf
  norm_num at h' ⊢; exact h'

theorem bound_k3_j1_ge2 {j : Fin 4 → ℕ} (hs : ∑ i : Fin 4, j i = 3) (hj : 2 ≤ j 0)
    {a : Fin 4 → ℝ} (hf : Feasible j a) :
    (1 : ℝ) / (1500 ^ 2 : ℝ) < 4 * (a 0 * a 1 * a 2 * a 3) := by
  let t : ℕ × ℕ × ℕ × ℕ := (j 0, j 1, j 2, j 3)
  have hmem : t ∈ (tuplesSumFlat 3).filter (fun x => decide (2 ≤ x.1)) :=
    List.mem_filter.mpr ⟨mem_tuplesSumFlat hs, decide_eq_true hj⟩
  have hchk := List.all_eq_true.mp check_k3_j1_ge2 t hmem
  have h' := checkAllVerticesFlat_sound (by norm_num) hchk hf
  norm_num at h' ⊢; exact h'

end AllOrdersGap.Sec3VertexLP
