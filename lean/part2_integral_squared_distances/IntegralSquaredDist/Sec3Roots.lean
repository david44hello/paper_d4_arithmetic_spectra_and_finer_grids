-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IntegralSquaredDist.BasicGeom
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# Section 3 (Part A): Root Sublattice Classification, Primitivity, and Covolume Bounds

Given a full discrete lattice `Λ ⊆ ℝ⁴` of covolume `V ≤ 2` whose vectors have integral squared
norms and integral doubled inner products, together with `InputG` (`G §6.3`), proves that
either:
1. `Λ` is contained in an orthogonal image `U '' P4` of the dual checkerboard `P4 = D4*`, or
2. There exist `k ≥ 2`, `m ≥ 1`, `Vstar > 0`, and `m` regular unit simplices `Q : Fin m → Fin k → E4`
   with vertices in `Λ` such that:
   - `Vstar ≤ ZLattice.covolume Λ`
   - `5 / 4 < 2 * (m : ℝ) * ((k : ℝ) - 2 / Vstar)`
   - every pair of distinct vertices in `Q c` has distance `1`
   - all ordered nonzero differences `(c, a, b) ↦ Q c a - Q c b` (`a ≠ b`) are distinct across all
     components `c : Fin m` and distinct pairs `a ≠ b : Fin k`.
-/

namespace IntegralSquaredDist

open MeasureTheory
open scoped RealInnerProductSpace

/-- A family of `m` regular unit `k`-simplices inside a lattice `Λ ⊆ ℝ⁴` with pairwise disjoint
sets of distinct ordered nonzero difference vectors and covolume lower bound `Vstar` giving
`2 m (k - 2 / Vstar) > 1.25`. -/
structure UnitSimplexFamily (Λ : Submodule ℤ E4) where
  /-- Number of vertices per regular unit simplex (`k = j + 1 ≥ 2`). -/
  k : ℕ
  /-- Number of disjoint `A_j` components of size `k` (`m ≥ 1`). -/
  m : ℕ
  /-- Lower bound `V_*` on `ZLattice.covolume Λ`. -/
  Vstar : ℝ
  hk : 2 ≤ k
  hm : 1 ≤ m
  hVstar_pos : 0 < Vstar
  hVstar_le : Vstar ≤ ZLattice.covolume Λ
  hbound : (5 / 4 : ℝ) < 2 * (m : ℝ) * ((k : ℝ) - 2 / Vstar)
  /-- Vertices of the `m` regular unit simplices, all lying in `Λ`. -/
  Q : Fin m → Fin k → E4
  hQ_mem : ∀ c a, Q c a ∈ Λ
  hQ_unit : ∀ c a b, a ≠ b → ‖Q c a - Q c b‖ = 1
  /-- Ordered nonzero differences uniquely determine `(c, a, b)`. -/
  hQ_diff_inj : ∀ c₁ c₂ a₁ b₁ a₂ b₂, a₁ ≠ b₁ → a₂ ≠ b₂ →
    Q c₁ a₁ - Q c₁ b₁ = Q c₂ a₂ - Q c₂ b₂ → c₁ = c₂ ∧ a₁ = a₂ ∧ b₁ = b₂

/-! ## Basic Algebraic and Norm Helpers -/

private lemma eq_zero_of_sq_eq_zero {x : ℝ} (hsq : x ^ 2 = 0) : x = 0 := by
  have hprod : x * x = 0 := by
    calc x * x = x ^ 2 := by ring
    _ = 0 := hsq
  rcases mul_eq_zero.mp hprod with h | h <;> exact h

private lemma eq_one_of_sq_eq_one_nonneg {x : ℝ} (hx : 0 ≤ x) (hsq : x ^ 2 = 1) : x = 1 := by
  have hprod : (x - 1) * (x + 1) = 0 := by
    calc (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
    _ = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h | h <;> linarith

private lemma norm_sq_ge_two_of_ne_zero_ne_one
    {Λ : Submodule ℤ E4}
    (hnorm_int : ∀ v ∈ Λ, ∃ n : ℕ, ‖v‖ ^ 2 = (n : ℝ))
    {v : E4} (hv : v ∈ Λ) (hv0 : v ≠ 0) (hv1 : ‖v‖ ≠ 1) :
    2 ≤ ‖v‖ ^ 2 := by
  obtain ⟨n, hn⟩ := hnorm_int v hv
  have hn0 : n ≠ 0 := by
    rintro rfl
    have h0 : ‖v‖ = 0 := eq_zero_of_sq_eq_zero (by simpa using hn)
    exact hv0 (norm_eq_zero.mp h0)
  have hn1 : n ≠ 1 := by
    rintro rfl
    have h1 : ‖v‖ = 1 := eq_one_of_sq_eq_one_nonneg (norm_nonneg v) (by simpa using hn)
    exact hv1 h1
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  linarith

/-! ## Hyperplane Avoidance and Simple Unit Vector System -/

private lemma exists_inner_ne_zero_of_finset :
    ∀ (A : Finset E4), (∀ v ∈ A, v ≠ 0) → ∃ w : E4, ∀ v ∈ A, ⟪w, v⟫ ≠ 0 := by
  classical
  intro A
  refine Finset.induction_on A ?_ ?_
  · intro _
    exact ⟨0, fun v hv => by simp at hv⟩
  · intro u B _huB ih hAB
    have hu : u ≠ 0 := hAB u (Finset.mem_insert_self u B)
    have hB : ∀ v ∈ B, v ≠ 0 := fun v hv => hAB v (Finset.mem_insert_of_mem hv)
    obtain ⟨w, hw⟩ := ih hB
    by_cases hwu : ⟪w, u⟫ = 0
    · let t : ℝ := 1 + ∑ x ∈ B, |-⟪w, x⟫ / ⟪u, x⟫|
      have ht_ge : 1 ≤ t := by
        have hsum_nonneg : 0 ≤ ∑ x ∈ B, |-⟪w, x⟫ / ⟪u, x⟫| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        change 1 ≤ 1 + ∑ x ∈ B, |-⟪w, x⟫ / ⟪u, x⟫|
        linarith
      have ht_ne : t ≠ 0 := by linarith
      refine ⟨w + t • u, fun v hv => ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hvB
      · rw [inner_add_left, real_inner_smul_left, hwu, zero_add]
        exact mul_ne_zero ht_ne (inner_self_ne_zero.mpr hu)
      · rw [inner_add_left, real_inner_smul_left]
        intro hzero
        by_cases huv : ⟪u, v⟫ = 0
        · rw [huv, mul_zero, add_zero] at hzero
          exact hw v hvB hzero
        · have ht_eq : t = -⟪w, v⟫ / ⟪u, v⟫ := (eq_div_iff huv).mpr (by linarith)
          have hv_le : |-⟪w, v⟫ / ⟪u, v⟫| ≤ ∑ x ∈ B, |-⟪w, x⟫ / ⟪u, x⟫| :=
            Finset.single_le_sum (f := fun x => |-⟪w, x⟫ / ⟪u, x⟫|) (fun _ _ => abs_nonneg _) hvB
          have hv_abs : -⟪w, v⟫ / ⟪u, v⟫ ≤ |-⟪w, v⟫ / ⟪u, v⟫| := le_abs_self _
          change 1 + ∑ x ∈ B, |-⟪w, x⟫ / ⟪u, x⟫| = -⟪w, v⟫ / ⟪u, v⟫ at ht_eq
          linarith
    · refine ⟨w, fun v hv => ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hvB
      · exact hwu
      · exact hw v hvB

private lemma linearIndependent_of_pos_inner_nonpos_offdiag
    {r : ℕ} {w : E4} {s : Fin r → E4}
    (hw : ∀ i, 0 < ⟪w, s i⟫)
    (hoff : ∀ i j, i ≠ j → ⟪s i, s j⟫ ≤ 0) :
    LinearIndependent ℝ s := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let pos : Fin r → ℝ := fun i => max (g i) 0
  let neg : Fin r → ℝ := fun i => max (-g i) 0
  have hpos_nonneg : ∀ i, 0 ≤ pos i := fun i => le_max_right (g i) 0
  have hneg_nonneg : ∀ i, 0 ≤ neg i := fun i => le_max_right (-g i) 0
  have hsub : ∀ i, pos i - neg i = g i := by
    intro i
    change max (g i) 0 - max (-g i) 0 = g i
    by_cases h : 0 ≤ g i
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  have hmul_zero : ∀ i, pos i * neg i = 0 := by
    intro i
    change max (g i) 0 * max (-g i) 0 = 0
    by_cases h : 0 ≤ g i
    · rw [max_eq_right (by linarith : -g i ≤ 0), mul_zero]
    · rw [max_eq_right (by linarith : g i ≤ 0), zero_mul]
  let P : E4 := ∑ i, pos i • s i
  let N : E4 := ∑ i, neg i • s i
  have hPN : P = N := by
    have hdiff : P - N = ∑ i, g i • s i := by
      change (∑ i, pos i • s i) - (∑ i, neg i • s i) = ∑ i, g i • s i
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_smul, hsub i]
    exact sub_eq_zero.mp (hdiff.trans hg)
  have hPP_le : ⟪P, P⟫ ≤ 0 := by
    calc ⟪P, P⟫ = ⟪P, N⟫ := by rw [hPN]
    _ = ∑ i, ∑ j, pos i * (neg j * ⟪s i, s j⟫) := by
      change ⟪∑ i, pos i • s i, ∑ j, neg j • s j⟫ = _
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right]
    _ ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
      have hassoc : pos i * (neg j * ⟪s i, s j⟫) = (pos i * neg j) * ⟪s i, s j⟫ := by ring
      rw [hassoc]
      by_cases hij : i = j
      · subst hij
        rw [hmul_zero i, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (hpos_nonneg i) (hneg_nonneg j)) (hoff i j hij)
  have hP0 : P = 0 := inner_self_eq_zero.mp (le_antisymm hPP_le real_inner_self_nonneg)
  have hN0 : N = 0 := hPN.symm.trans hP0
  have hpos_eq : ∀ i, pos i = 0 := by
    have hwP : ∑ i, pos i * ⟪w, s i⟫ = 0 := by
      calc ∑ i, pos i * ⟪w, s i⟫ = ⟪w, P⟫ := by
            change _ = ⟪w, ∑ i, pos i • s i⟫
            rw [inner_sum]
            refine Finset.sum_congr rfl fun i _ => (real_inner_smul_right w (s i) (pos i)).symm
      _ = 0 := by rw [hP0, inner_zero_right]
    intro i
    have hterm0 : pos i * ⟪w, s i⟫ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hpos_nonneg j) (hw j).le).mp hwP i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hterm0 with h0 | h0
    · exact h0
    · exfalso; linarith [hw i]
  have hneg_eq : ∀ i, neg i = 0 := by
    have hwN : ∑ i, neg i * ⟪w, s i⟫ = 0 := by
      calc ∑ i, neg i * ⟪w, s i⟫ = ⟪w, N⟫ := by
            change _ = ⟪w, ∑ i, neg i • s i⟫
            rw [inner_sum]
            refine Finset.sum_congr rfl fun i _ => (real_inner_smul_right w (s i) (neg i)).symm
      _ = 0 := by rw [hN0, inner_zero_right]
    intro i
    have hterm0 : neg i * ⟪w, s i⟫ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hneg_nonneg j) (hw j).le).mp hwN i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hterm0 with h0 | h0
    · exact h0
    · exfalso; linarith [hw i]
  intro i
  rw [← hsub i, hpos_eq i, hneg_eq i, sub_zero]

private lemma exists_simple_unit_system
    (Λ : Submodule ℤ E4) [DiscreteTopology Λ]
    (hinner_int : ∀ u ∈ Λ, ∀ v ∈ Λ, ∃ z : ℤ, 2 * ⟪u, v⟫ = (z : ℝ))
    (h_unit : ∃ v ∈ Λ, ‖v‖ = 1) :
    ∃ (r : ℕ) (w : E4) (s : Fin r → E4),
      1 ≤ r ∧ r ≤ 4 ∧
      (∀ i, s i ∈ Λ) ∧
      (∀ i, ‖s i‖ = 1) ∧
      (∀ i, 0 < ⟪w, s i⟫) ∧
      (∀ i j, i ≠ j → (⟪s i, s j⟫ = 0 ∨ ⟪s i, s j⟫ = -1 / 2)) ∧
      LinearIndependent ℝ s ∧
      (∀ u ∈ Λ, ‖u‖ = 1 → u ∈ Submodule.span ℤ (Set.range s)) := by
  classical
  have h_ball : (Metric.closedBall (0 : E4) 1 ∩ (Λ : Set E4)).Finite := by
    change (Metric.closedBall (0 : E4) 1 ∩ (Λ.toAddSubgroup : Set E4)).Finite
    have : DiscreteTopology Λ.toAddSubgroup := (inferInstance : DiscreteTopology Λ)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  have hU1_fin : ({v : E4 | v ∈ Λ ∧ ‖v‖ = 1}).Finite :=
    h_ball.subset fun v hv => ⟨by simp [Metric.mem_closedBall, dist_zero_right, hv.2], hv.1⟩
  let U1 : Finset E4 := hU1_fin.toFinset
  have hmem_U1 : ∀ v, v ∈ U1 ↔ v ∈ Λ ∧ ‖v‖ = 1 := fun v => Set.Finite.mem_toFinset hU1_fin
  have hU1_ne0 : ∀ v ∈ U1, v ≠ 0 := by
    intro v hv h0
    have h1 : ‖v‖ = 1 := ((hmem_U1 v).mp hv).2
    rw [h0, norm_zero] at h1
    norm_num at h1
  obtain ⟨w, hw⟩ := exists_inner_ne_zero_of_finset U1 hU1_ne0
  let Upos : Finset E4 := U1.filter (fun v => 0 < ⟪w, v⟫)
  let S : Finset E4 := Upos.filter (fun v => ∀ a ∈ Upos, ∀ b ∈ Upos, v ≠ a + b)
  have h_upos_span :
      ∀ n : ℕ, ∀ v ∈ Upos, (Upos.filter (fun u => ⟪w, u⟫ < ⟪w, v⟫)).card = n →
        v ∈ Submodule.span ℤ (S : Set E4) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv hn
      by_cases hsimple : ∀ a ∈ Upos, ∀ b ∈ Upos, v ≠ a + b
      · have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hv, hsimple⟩
        exact Submodule.subset_span hvS
      · push_neg at hsimple
        obtain ⟨a, ha, b, hb, rfl⟩ := hsimple
        have hwa : 0 < ⟪w, a⟫ := (Finset.mem_filter.mp ha).2
        have hwb : 0 < ⟪w, b⟫ := (Finset.mem_filter.mp hb).2
        have hcard_a : (Upos.filter (fun u => ⟪w, u⟫ < ⟪w, a⟫)).card < n := by
          rw [← hn]
          refine Finset.card_lt_card (Finset.ssubset_def.mpr ⟨?_, ?_⟩)
          · intro u hu
            rw [Finset.mem_filter] at hu ⊢
            exact ⟨hu.1, by rw [inner_add_right]; linarith⟩
          · intro hsub
            have ha_in : a ∈ Upos.filter (fun u => ⟪w, u⟫ < ⟪w, a + b⟫) :=
              Finset.mem_filter.mpr ⟨ha, by rw [inner_add_right]; linarith⟩
            have ha_lt : ⟪w, a⟫ < ⟪w, a⟫ := (Finset.mem_filter.mp (hsub ha_in)).2
            linarith
        have hcard_b : (Upos.filter (fun u => ⟪w, u⟫ < ⟪w, b⟫)).card < n := by
          rw [← hn]
          refine Finset.card_lt_card (Finset.ssubset_def.mpr ⟨?_, ?_⟩)
          · intro u hu
            rw [Finset.mem_filter] at hu ⊢
            exact ⟨hu.1, by rw [inner_add_right]; linarith⟩
          · intro hsub
            have hb_in : b ∈ Upos.filter (fun u => ⟪w, u⟫ < ⟪w, a + b⟫) :=
              Finset.mem_filter.mpr ⟨hb, by rw [inner_add_right]; linarith⟩
            have hb_lt : ⟪w, b⟫ < ⟪w, b⟫ := (Finset.mem_filter.mp (hsub hb_in)).2
            linarith
        exact Submodule.add_mem _ (ih _ hcard_a a ha rfl) (ih _ hcard_b b hb rfl)
  have hunit_span_S : ∀ u ∈ Λ, ‖u‖ = 1 → u ∈ Submodule.span ℤ (S : Set E4) := by
    intro u huΛ hu1
    have huU1 : u ∈ U1 := (hmem_U1 u).mpr ⟨huΛ, hu1⟩
    have hwu_ne : ⟪w, u⟫ ≠ 0 := hw u huU1
    rcases lt_or_gt_of_ne hwu_ne with hneg | hpos
    · have hnuU1 : -u ∈ U1 := (hmem_U1 (-u)).mpr ⟨Submodule.neg_mem Λ huΛ, by rw [norm_neg, hu1]⟩
      have hnu_pos : 0 < ⟪w, -u⟫ := by rw [inner_neg_right]; linarith
      have hnu_Upos : -u ∈ Upos := Finset.mem_filter.mpr ⟨hnuU1, hnu_pos⟩
      have hnu_mem := h_upos_span _ (-u) hnu_Upos rfl
      simpa using Submodule.neg_mem _ hnu_mem
    · have hu_Upos : u ∈ Upos := Finset.mem_filter.mpr ⟨huU1, hpos⟩
      exact h_upos_span _ u hu_Upos rfl
  have hS_pos : 1 ≤ S.card := by
    obtain ⟨v₀, hv₀Λ, hv₀1⟩ := h_unit
    have hv₀_mem : v₀ ∈ Submodule.span ℤ (S : Set E4) := hunit_span_S v₀ hv₀Λ hv₀1
    by_contra h0
    have hcard0 : S.card = 0 := by omega
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp hcard0
    rw [hS_empty] at hv₀_mem
    simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at hv₀_mem
    rw [hv₀_mem, norm_zero] at hv₀1
    norm_num at hv₀1
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let s : Fin S.card → E4 := fun i => (e i).1
  have hrange_s : Set.range s = (S : Set E4) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).2
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, by simp [s]⟩
  have hs_mem : ∀ i, s i ∈ Λ := fun i =>
    ((hmem_U1 (s i)).mp (Finset.mem_filter.mp (Finset.mem_filter.mp (e i).2).1).1).1
  have hs_unit : ∀ i, ‖s i‖ = 1 := fun i =>
    ((hmem_U1 (s i)).mp (Finset.mem_filter.mp (Finset.mem_filter.mp (e i).2).1).1).2
  have hw_pos : ∀ i, 0 < ⟪w, s i⟫ := fun i =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (e i).2).1).2
  have hs_inner : ∀ i j, i ≠ j → (⟪s i, s j⟫ = 0 ∨ ⟪s i, s j⟫ = -1 / 2) := by
    intro i j hij
    have hne : s i ≠ s j := fun h => hij (e.injective (Subtype.ext h))
    obtain ⟨z, hz⟩ := hinner_int (s i) (hs_mem i) (s j) (hs_mem j)
    have hsub_ne : s i - s j ≠ 0 := sub_ne_zero.mpr hne
    have hsub_pos : 0 < ‖s i - s j‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      exact real_inner_self_pos.mpr hsub_ne
    rw [norm_sub_sq_real, hs_unit i, hs_unit j] at hsub_pos
    have hz_lt2 : z < 2 := by
      have : (z : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hadd_ne : s i + s j ≠ 0 := by
      intro h0
      have hw0 : ⟪w, s i + s j⟫ = 0 := by rw [h0, inner_zero_right]
      rw [inner_add_right] at hw0
      linarith [hw_pos i, hw_pos j]
    have hadd_pos : 0 < ‖s i + s j‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      exact real_inner_self_pos.mpr hadd_ne
    rw [norm_add_sq_real, hs_unit i, hs_unit j] at hadd_pos
    have hz_gt : -2 < z := by
      have : ((-2 : ℤ) : ℝ) < (z : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hz_cases : z = 0 ∨ z = -1 ∨ z = 1 := by omega
    rcases hz_cases with rfl | rfl | rfl
    · exact Or.inl (by push_cast at hz; linarith)
    · exact Or.inr (by push_cast at hz; linarith)
    · exfalso
      have hdiff_sq : ‖s i - s j‖ ^ 2 = 1 := by
        rw [norm_sub_sq_real, hs_unit i, hs_unit j]
        push_cast at hz
        linarith
      have hdiff_norm : ‖s i - s j‖ = 1 := eq_one_of_sq_eq_one_nonneg (norm_nonneg _) hdiff_sq
      have hdiff_Λ : s i - s j ∈ Λ := Submodule.sub_mem Λ (hs_mem i) (hs_mem j)
      have hdiff_U1 : s i - s j ∈ U1 := (hmem_U1 _).mpr ⟨hdiff_Λ, hdiff_norm⟩
      have hdiff_w_ne : ⟪w, s i - s j⟫ ≠ 0 := hw _ hdiff_U1
      rcases lt_or_gt_of_ne hdiff_w_ne with hneg | hpos
      · have hd'_Λ : s j - s i ∈ Λ := Submodule.sub_mem Λ (hs_mem j) (hs_mem i)
        have hd'_norm : ‖s j - s i‖ = 1 := by rw [norm_sub_rev]; exact hdiff_norm
        have hd'_U1 : s j - s i ∈ U1 := (hmem_U1 _).mpr ⟨hd'_Λ, hd'_norm⟩
        have hd'_pos : 0 < ⟪w, s j - s i⟫ := by
          rw [inner_sub_right] at hneg ⊢
          linarith
        have hd'_Upos : s j - s i ∈ Upos := Finset.mem_filter.mpr ⟨hd'_U1, hd'_pos⟩
        have hi_Upos : s i ∈ Upos := (Finset.mem_filter.mp (e i).2).1
        have hj_simple := (Finset.mem_filter.mp (e j).2).2 (s j - s i) hd'_Upos (s i) hi_Upos
        exact hj_simple (sub_add_cancel (s j) (s i)).symm
      · have hd_Upos : s i - s j ∈ Upos := Finset.mem_filter.mpr ⟨hdiff_U1, hpos⟩
        have hj_Upos : s j ∈ Upos := (Finset.mem_filter.mp (e j).2).1
        have hi_simple := (Finset.mem_filter.mp (e i).2).2 (s i - s j) hd_Upos (s j) hj_Upos
        exact hi_simple (sub_add_cancel (s i) (s j)).symm
  have hs_li : LinearIndependent ℝ s :=
    linearIndependent_of_pos_inner_nonpos_offdiag hw_pos fun i j hij => by
      rcases hs_inner i j hij with h0 | hhalf <;> linarith
  have hr_le4 : S.card ≤ 4 := by
    have hcard := hs_li.fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
    exact hcard
  refine ⟨S.card, w, s, hS_pos, hr_le4, hs_mem, hs_unit, hw_pos, hs_inner, hs_li, ?_⟩
  rw [hrange_s]
  exact hunit_span_S

/-! ## Randomized Rounding and Primitivity (`Λ ∩ span_ℝ T = T`) -/

private lemma unit_rounding_exists :
    ∀ (m : ℕ) (s : Fin m → E4) (_ : ∀ i, ‖s i‖ = 1) (α : Fin m → ℝ),
      ∃ z : Fin m → ℤ,
        ‖∑ i : Fin m, (α i - (z i : ℝ)) • s i‖ ^ 2 ≤ (m : ℝ) / 4
  | 0, _, _, _ => ⟨fun _ => 0, by simp⟩
  | m + 1, s, hs, α => by
    obtain ⟨z', hz'⟩ :=
      unit_rounding_exists m (fun i => s i.castSucc) (fun i => hs i.castSucc)
        (fun i => α i.castSucc)
    let y : E4 := ∑ i : Fin m, (α i.castSucc - (z' i : ℝ)) • s i.castSucc
    change ‖y‖ ^ 2 ≤ (m : ℝ) / 4 at hz'
    let a : ℝ := α (Fin.last m)
    let u : E4 := s (Fin.last m)
    have hu : ‖u‖ = 1 := hs (Fin.last m)
    let n : ℤ := ⌊a⌋
    let p : ℝ := a - (n : ℝ)
    have hp0 : 0 ≤ p := by
      change 0 ≤ a - (⌊a⌋ : ℝ)
      linarith [Int.floor_le a]
    have hp1 : p ≤ 1 := by
      change a - (⌊a⌋ : ℝ) ≤ 1
      have hlt : a < (⌊a⌋ : ℝ) + 1 := Int.lt_floor_add_one a
      linarith
    have hnorm0 : ‖y + p • u‖ ^ 2 = ‖y‖ ^ 2 + 2 * p * ⟪y, u⟫ + p ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hu, mul_one,
        sq_abs]
      ring
    have hnorm1 : ‖y + (p - 1) • u‖ ^ 2 = ‖y‖ ^ 2 + 2 * (p - 1) * ⟪y, u⟫ + (p - 1) ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hu, mul_one,
        sq_abs]
      ring
    have havg :
        (1 - p) * ‖y + p • u‖ ^ 2 + p * ‖y + (p - 1) • u‖ ^ 2 ≤ ((m + 1 : ℕ) : ℝ) / 4 := by
      have hid :
          (1 - p) * ‖y + p • u‖ ^ 2 + p * ‖y + (p - 1) • u‖ ^ 2 =
            ‖y‖ ^ 2 + (1 / 4 - (p - 1 / 2) ^ 2) := by
        rw [hnorm0, hnorm1]
        ring
      have hsq_nonneg : 0 ≤ (p - 1 / 2) ^ 2 := sq_nonneg (p - 1 / 2)
      have hcast : ((m + 1 : ℕ) : ℝ) / 4 = (m : ℝ) / 4 + 1 / 4 := by
        push_cast
        ring
      linarith
    have hchoice :
        ‖y + p • u‖ ^ 2 ≤ ((m + 1 : ℕ) : ℝ) / 4 ∨
          ‖y + (p - 1) • u‖ ^ 2 ≤ ((m + 1 : ℕ) : ℝ) / 4 := by
      by_contra hnot
      push_neg at hnot
      obtain ⟨hA, hB⟩ := hnot
      generalize ‖y + p • u‖ ^ 2 = A at havg hA
      generalize ‖y + (p - 1) • u‖ ^ 2 = B at havg hB
      by_cases hp_eq : p = 1
      · rw [hp_eq] at havg
        linarith
      · have h1mp_pos : 0 < 1 - p := by
          rcases lt_or_eq_of_le hp1 with hlt | heq
          · linarith
          · exact False.elim (hp_eq heq)
        have hA' : (1 - p) * (((m + 1 : ℕ) : ℝ) / 4) < (1 - p) * A :=
          mul_lt_mul_of_pos_left hA h1mp_pos
        have hB' : p * (((m + 1 : ℕ) : ℝ) / 4) ≤ p * B :=
          mul_le_mul_of_nonneg_left hB.le hp0
        have hcomb :
            (1 - p) * (((m + 1 : ℕ) : ℝ) / 4) + p * (((m + 1 : ℕ) : ℝ) / 4) =
              ((m + 1 : ℕ) : ℝ) / 4 := by ring
        linarith
    rcases hchoice with h0 | h1
    · refine ⟨Fin.snoc (α := fun _ => ℤ) z' n, ?_⟩
      have hsum : ∑ i : Fin (m + 1),
          (α i - ((Fin.snoc (α := fun _ => ℤ) z' n i : ℤ) : ℝ)) • s i = y + p • u := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rfl
      rw [hsum]
      exact h0
    · refine ⟨Fin.snoc (α := fun _ => ℤ) z' (n + 1), ?_⟩
      have hsum :
          ∑ i : Fin (m + 1),
            (α i - ((Fin.snoc (α := fun _ => ℤ) z' (n + 1) i : ℤ) : ℝ)) • s i =
            y + (p - 1) • u := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hp_sub : a - ((n + 1 : ℤ) : ℝ) = p - 1 := by
          change a - ((n + 1 : ℤ) : ℝ) = a - (n : ℝ) - 1
          push_cast
          ring
        rw [hp_sub]
      rw [hsum]
      exact h1

private lemma primitivity_of_unit_span
    (Λ : Submodule ℤ E4)
    (hnorm_int : ∀ v ∈ Λ, ∃ n : ℕ, ‖v‖ ^ 2 = (n : ℝ))
    {r : ℕ} (hr : r ≤ 4) (s : Fin r → E4)
    (hs_mem : ∀ i, s i ∈ Λ)
    (hs_unit : ∀ i, ‖s i‖ = 1)
    (hunit_in_T : ∀ u ∈ Λ, ‖u‖ = 1 → u ∈ Submodule.span ℤ (Set.range s))
    {x : E4} (hxΛ : x ∈ Λ) (hxK : x ∈ Submodule.span ℝ (Set.range s)) :
    x ∈ Submodule.span ℤ (Set.range s) := by
  obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hxK
  obtain ⟨z, hz⟩ := unit_rounding_exists r s hs_unit α
  let t : E4 := ∑ i : Fin r, z i • s i
  have ht_T : t ∈ Submodule.span ℤ (Set.range s) :=
    (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨z, rfl⟩
  have hT_le : Submodule.span ℤ (Set.range s) ≤ Λ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hs_mem i
  have ht_Λ : t ∈ Λ := hT_le ht_T
  have hdiff_eq : (∑ i : Fin r, α i • s i) - t = ∑ i : Fin r, (α i - (z i : ℝ)) • s i := by
    change (∑ i : Fin r, α i • s i) - (∑ i : Fin r, z i • s i) = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_smul, Int.cast_smul_eq_zsmul ℝ (z i) (s i)]
  have hdiff_Λ : (∑ i : Fin r, α i • s i) - t ∈ Λ := Submodule.sub_mem Λ hxΛ ht_Λ
  have hr_le : (r : ℝ) / 4 ≤ 1 := by
    have hr4 : (r : ℝ) ≤ 4 := by exact_mod_cast hr
    linarith
  have hnorm_le : ‖(∑ i : Fin r, α i • s i) - t‖ ^ 2 ≤ 1 := by
    rw [hdiff_eq]
    exact hz.trans hr_le
  obtain ⟨n, hn⟩ := hnorm_int _ hdiff_Λ
  have hn_le : n ≤ 1 := by
    have : (n : ℝ) ≤ ((1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hn_cases : n = 0 ∨ n = 1 := by omega
  rcases hn_cases with rfl | rfl
  · have h0 : ‖(∑ i : Fin r, α i • s i) - t‖ = 0 :=
      eq_zero_of_sq_eq_zero (by simpa using hn)
    have heq : (∑ i : Fin r, α i • s i) = t := sub_eq_zero.mp (norm_eq_zero.mp h0)
    rw [heq]
    exact ht_T
  · have h1 : ‖(∑ i : Fin r, α i • s i) - t‖ = 1 :=
      eq_one_of_sq_eq_one_nonneg (norm_nonneg _) (by simpa using hn)
    have hdiff_T : (∑ i : Fin r, α i • s i) - t ∈ Submodule.span ℤ (Set.range s) :=
      hunit_in_T _ hdiff_Λ h1
    have hadd := Submodule.add_mem (Submodule.span ℤ (Set.range s)) hdiff_T ht_T
    simpa [sub_add_cancel] using hadd

/-! ## Orthogonal Copies of `P4` for `A₁⁴` and `D₄ / √2` -/

private lemma exists_isometry_of_gram_eq
    (p s : Fin 4 → E4)
    (hp : LinearIndependent ℝ p) (hs : LinearIndependent ℝ s)
    (hgram : ∀ i j : Fin 4, ⟪s i, s j⟫ = ⟪p i, p j⟫) :
    ∃ U : E4 ≃ₗᵢ[ℝ] E4, ∀ i : Fin 4, U (p i) = s i := by
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ E4 := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  let bp : Module.Basis (Fin 4) ℝ E4 :=
    basisOfLinearIndependentOfCardEqFinrank hp hcard
  let bs : Module.Basis (Fin 4) ℝ E4 :=
    basisOfLinearIndependentOfCardEqFinrank hs hcard
  have hbp : ∀ i, bp i = p i := fun i => by simp [bp]
  have hbs : ∀ i, bs i = s i := fun i => by simp [bs]
  let e : E4 ≃ₗ[ℝ] E4 := bp.equiv bs (Equiv.refl (Fin 4))
  have he : ∀ i : Fin 4, e (p i) = s i := by
    intro i
    rw [← hbp i, ← hbs i]
    simp only [e, Module.Basis.equiv_apply, Equiv.refl_apply]
  have hinner : ∀ x y : E4, ⟪e x, e y⟫ = ⟪x, y⟫ := by
    intro x y
    conv_lhs => rw [← bp.sum_repr x, ← bp.sum_repr y]
    conv_rhs => rw [← bp.sum_repr x, ← bp.sum_repr y]
    rw [map_sum, map_sum, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, hbp i, hbp j, he i, he j,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, hgram i j]
  refine ⟨e.isometryOfInner hinner, fun i => he i⟩

private lemma case_A1_4_in_P4
    (Λ : Submodule ℤ E4) (s : Fin 4 → E4)
    (hs_li : LinearIndependent ℝ s)
    (hs_unit : ∀ i, ‖s i‖ = 1)
    (horth : ∀ i j : Fin 4, i ≠ j → ⟪s i, s j⟫ = 0)
    (hspan : (Λ : Set E4) ⊆ (Submodule.span ℤ (Set.range s) : Set E4)) :
    ∃ U : E4 ≃ₗᵢ[ℝ] E4, (Λ : Set E4) ⊆ U '' P4 := by
  let p : Fin 4 → E4 := ![mkE4 1 0 0 0, mkE4 0 1 0 0, mkE4 0 0 1 0, mkE4 0 0 0 1]
  have hp_li : LinearIndependent ℝ p := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : (∑ i : Fin 4, g i • p i) 0 = 0 := by rw [hg]; rfl
    have h1 : (∑ i : Fin 4, g i • p i) 1 = 0 := by rw [hg]; rfl
    have h2 : (∑ i : Fin 4, g i • p i) 2 = 0 := by rw [hg]; rfl
    have h3 : (∑ i : Fin 4, g i • p i) 3 = 0 := by rw [hg]; rfl
    rw [Fin.sum_univ_four] at h0 h1 h2 h3
    simp [p] at h0 h1 h2 h3
    intro i
    fin_cases i <;> assumption
  have hgram : ∀ i j : Fin 4, ⟪s i, s j⟫ = ⟪p i, p j⟫ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [real_inner_self_eq_norm_sq, hs_unit i, one_pow, real_inner_self_eq_norm_sq]
      fin_cases i <;> simp [p, norm_sq_E4]
    · rw [horth i j hij]
      fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | simp [p, inner_E4]
  obtain ⟨U, hU⟩ := exists_isometry_of_gram_eq p s hp_li hs_li hgram
  refine ⟨U, fun x hx => ?_⟩
  obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hspan hx)
  let y : E4 := ∑ i : Fin 4, z i • p i
  refine ⟨y, ?_, ?_⟩
  · refine Or.inl fun j => ?_
    have hy : y = ∑ i : Fin 4, (z i : ℝ) • p i := by
      refine Finset.sum_congr rfl fun i _ => (Int.cast_smul_eq_zsmul ℝ (z i) (p i)).symm
    rw [hy, Fin.sum_univ_four]
    fin_cases j
    · exact ⟨z 0, by simp [p]⟩
    · exact ⟨z 1, by simp [p]⟩
    · exact ⟨z 2, by simp [p]⟩
    · exact ⟨z 3, by simp [p]⟩
  · change U (∑ i : Fin 4, z i • p i) = ∑ i : Fin 4, z i • s i
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, hU i]

private lemma case_D4_star_in_P4
    (Λ : Submodule ℤ E4) (s : Fin 4 → E4)
    (hs_li : LinearIndependent ℝ s)
    (hs_unit : ∀ i, ‖s i‖ = 1)
    (h01 : ⟪s 0, s 1⟫ = -1 / 2) (h02 : ⟪s 0, s 2⟫ = -1 / 2) (h03 : ⟪s 0, s 3⟫ = -1 / 2)
    (h12 : ⟪s 1, s 2⟫ = 0) (h13 : ⟪s 1, s 3⟫ = 0) (h23 : ⟪s 2, s 3⟫ = 0)
    (hspan : (Λ : Set E4) ⊆ (Submodule.span ℤ (Set.range s) : Set E4)) :
    ∃ U : E4 ≃ₗᵢ[ℝ] E4, (Λ : Set E4) ⊆ U '' P4 := by
  let p : Fin 4 → E4 :=
    ![mkE4 (-1 / 2) (-1 / 2) (-1 / 2) (-1 / 2), mkE4 1 0 0 0, mkE4 0 1 0 0, mkE4 0 0 1 0]
  have hp_li : LinearIndependent ℝ p := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : (∑ i : Fin 4, g i • p i) 0 = 0 := by rw [hg]; rfl
    have h1 : (∑ i : Fin 4, g i • p i) 1 = 0 := by rw [hg]; rfl
    have h2 : (∑ i : Fin 4, g i • p i) 2 = 0 := by rw [hg]; rfl
    have h3 : (∑ i : Fin 4, g i • p i) 3 = 0 := by rw [hg]; rfl
    rw [Fin.sum_univ_four] at h0 h1 h2 h3
    simp [p] at h0 h1 h2 h3
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have h10 : ⟪s 1, s 0⟫ = -1 / 2 := by rw [real_inner_comm, h01]
  have h20 : ⟪s 2, s 0⟫ = -1 / 2 := by rw [real_inner_comm, h02]
  have h30 : ⟪s 3, s 0⟫ = -1 / 2 := by rw [real_inner_comm, h03]
  have h21 : ⟪s 2, s 1⟫ = 0 := by rw [real_inner_comm, h12]
  have h31 : ⟪s 3, s 1⟫ = 0 := by rw [real_inner_comm, h13]
  have h32 : ⟪s 3, s 2⟫ = 0 := by rw [real_inner_comm, h23]
  have hdiag : ∀ i : Fin 4, ⟪s i, s i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hs_unit i, one_pow]
  have hgram : ∀ i j : Fin 4, ⟪s i, s j⟫ = ⟪p i, p j⟫ := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        hdiag, h01, h02, h03, h12, h13, h23, h10, h20, h30, h21, h31, h32,
        p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, inner_E4, mkE4_0, mkE4_1, mkE4_2, mkE4_3] <;>
      norm_num
  obtain ⟨U, hU⟩ := exists_isometry_of_gram_eq p s hp_li hs_li hgram
  refine ⟨U, fun x hx => ?_⟩
  obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hspan hx)
  let y : E4 := ∑ i : Fin 4, z i • p i
  refine ⟨y, ?_, ?_⟩
  · have hy : y = ∑ i : Fin 4, (z i : ℝ) • p i := by
      refine Finset.sum_congr rfl fun i _ => (Int.cast_smul_eq_zsmul ℝ (z i) (p i)).symm
    obtain ⟨k, hk⟩ : ∃ k : ℤ, z 0 = 2 * k ∨ z 0 = 2 * k + 1 := ⟨z 0 / 2, by omega⟩
    rcases hk with hk0 | hk1
    · refine Or.inl fun j => ?_
      rw [hy, Fin.sum_univ_four]
      fin_cases j
      · exact ⟨z 1 - k, by simp [p, hk0]; push_cast; ring⟩
      · exact ⟨z 2 - k, by simp [p, hk0]; push_cast; ring⟩
      · exact ⟨z 3 - k, by simp [p, hk0]; push_cast; ring⟩
      · exact ⟨-k, by simp [p, hk0]; push_cast; ring⟩
    · refine Or.inr fun j => ?_
      rw [hy, Fin.sum_univ_four]
      fin_cases j
      · exact ⟨z 1 - k - 1, by simp [p, hk1]; push_cast; ring⟩
      · exact ⟨z 2 - k - 1, by simp [p, hk1]; push_cast; ring⟩
      · exact ⟨z 3 - k - 1, by simp [p, hk1]; push_cast; ring⟩
      · exact ⟨-k - 1, by simp [p, hk1]; push_cast; ring⟩
  · change U (∑ i : Fin 4, z i • p i) = ∑ i : Fin 4, z i • s i
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, hU i]

/-! ## Covolume Formulas (Full-Rank Gram Determinant and Orthogonal Projection Split) -/

private lemma covolume_eq_abs_det_repr
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ F) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (onb : OrthonormalBasis ι ℝ F) :
    ZLattice.covolume L = |(Matrix.of (fun i j : ι => ⟪onb j, (b i : F)⟫)).det| := by
  let f : (ι → ℝ) ≃L[ℝ] F :=
    (EuclideanSpace.equiv ι ℝ).symm.trans onb.repr.toContinuousLinearEquiv.symm
  have hf : MeasurePreserving f volume volume :=
    onb.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp ι)
  rw [← ZLattice.covolume_comap L volume volume hf,
    ZLattice.covolume_eq_det (ZLattice.comap ℝ L f.toLinearMap)
      (b.ofZLatticeComap ℝ L f.toLinearEquiv)]
  congr 2
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, Function.comp_apply,
    Module.Basis.ofZLatticeComap_apply]
  change (onb.repr (b i : F)) j = ⟪onb j, (b i : F)⟫
  exact onb.repr_apply_apply (b i : F) j

private lemma covolume_eq_sqrt_gram_det_fin4
    (Λ : Submodule ℤ E4) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (s : Fin 4 → E4) (hs_mem : ∀ i, s i ∈ Λ) (hs_li : LinearIndependent ℝ s)
    (hspan : Submodule.span ℤ (Set.range s) = Λ) :
    ZLattice.covolume Λ = Real.sqrt ((Matrix.of (fun i k : Fin 4 => ⟪s i, s k⟫)).det) := by
  let s_Λ : Fin 4 → Λ := fun i => ⟨s i, hs_mem i⟩
  have hs_Λ_li : LinearIndependent ℤ s_Λ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ i : Fin 4, (g i : ℝ) • s i = 0 := by
      have hval : ((∑ i : Fin 4, g i • s_Λ i : Λ) : E4) = 0 := by rw [hg]; rfl
      rw [Submodule.coe_sum] at hval
      simpa [s_Λ, Int.cast_smul_eq_zsmul ℝ] using hval
    have h0 := Fintype.linearIndependent_iff.mp hs_li (fun i => (g i : ℝ)) hg'
    intro i
    exact_mod_cast h0 i
  have hs_Λ_span : ⊤ ≤ Submodule.span ℤ (Set.range s_Λ) := by
    rintro ⟨x, hx⟩ _
    rw [← hspan] at hx
    obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
    refine (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨z, ?_⟩
    ext1
    rw [Submodule.coe_sum]
    rfl
  let b_Λ : Module.Basis (Fin 4) ℤ Λ := Module.Basis.mk hs_Λ_li hs_Λ_span
  have hb_Λ : ∀ i : Fin 4, (b_Λ i : E4) = s i := fun i => by simp [b_Λ, s_Λ]
  let onb : OrthonormalBasis (Fin 4) ℝ E4 :=
    (stdOrthonormalBasis ℝ E4).reindex (finCongr finrank_euclideanSpace_fin)
  rw [covolume_eq_abs_det_repr Λ b_Λ onb]
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun i j : Fin 4 => ⟪onb j, s i⟫)
  have hM_eq : Matrix.of (fun i j : Fin 4 => ⟪onb j, (b_Λ i : E4)⟫) = M := by
    ext i j
    simp [M, hb_Λ]
  rw [hM_eq]
  have hMMt : M * M.transpose = Matrix.of (fun i k : Fin 4 => ⟪s i, s k⟫) := by
    ext i k
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    have hcomm : ∀ j : Fin 4, ⟪onb j, s i⟫ * ⟪onb j, s k⟫ = ⟪s i, onb j⟫ * ⟪onb j, s k⟫ :=
      fun j => by rw [real_inner_comm (onb j) (s i)]
    simp_rw [hcomm]
    exact onb.sum_inner_mul_inner (s i) (s k)
  rw [← hMMt, Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]

private noncomputable def orthProjCoord {d : ℕ} (w : Fin d → E4) :
    E4 →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (fun j : Fin d => ⟪w j, x⟫)
  map_add' x y := by ext j; exact inner_add_right (w j) x y
  map_smul' r x := by ext j; exact real_inner_smul_right (w j) x r

private lemma discreteTopology_of_min_norm
    {E : Type*} [SeminormedAddCommGroup E] (L : Submodule ℤ E)
    (hmin : ∀ u ∈ L, u ≠ 0 → 1 ≤ ‖u‖) :
    DiscreteTopology L := by
  rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_singleton_iff]
  refine ⟨1, zero_lt_one, fun x hx => ?_⟩
  rw [Subtype.dist_eq, ZeroMemClass.coe_zero, dist_zero_right] at hx
  by_contra hne
  have hne' : (x : E) ≠ 0 := fun h => hne (Subtype.ext h)
  linarith [hmin x.1 x.2 hne']

private lemma covolume_dim1_ge
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 1))) [DiscreteTopology L] [IsZLattice ℝ L]
    {m : ℝ} (hmin : ∀ u ∈ L, u ≠ 0 → m ≤ ‖u‖) :
    m ≤ ZLattice.covolume L := by
  let b : Module.Basis (Fin 1) ℤ L :=
    Module.finBasisOfFinrankEq ℤ L ((ZLattice.rank ℝ L).trans finrank_euclideanSpace_fin)
  rw [covolume_eq_abs_det_repr L b (EuclideanSpace.basisFun (Fin 1) ℝ)]
  rw [Matrix.det_fin_one, Matrix.of_apply, EuclideanSpace.basisFun_inner]
  have hnorm_eq : |((b 0 : EuclideanSpace ℝ (Fin 1)) 0)| = ‖(b 0 : EuclideanSpace ℝ (Fin 1))‖ := by
    have hsq : ‖(b 0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
        ((b 0 : EuclideanSpace ℝ (Fin 1)) 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    calc |((b 0 : EuclideanSpace ℝ (Fin 1)) 0)|
        = Real.sqrt (((b 0 : EuclideanSpace ℝ (Fin 1)) 0) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ = Real.sqrt (‖(b 0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2) := by rw [hsq]
      _ = ‖(b 0 : EuclideanSpace ℝ (Fin 1))‖ := Real.sqrt_sq (norm_nonneg _)
  rw [hnorm_eq]
  have hne : (b 0 : EuclideanSpace ℝ (Fin 1)) ≠ 0 := fun h => b.ne_zero 0 (Subtype.ext h)
  exact hmin (b 0 : _) (b 0).2 hne

private lemma covolume_split_orth
    (Λ : Submodule ℤ E4) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hnorm_int : ∀ v ∈ Λ, ∃ n : ℕ, ‖v‖ ^ 2 = (n : ℝ))
    (r d : ℕ) (hrd : r + d = 4) (hr_lt : r ≤ 3)
    (s : Fin r → E4) (hs_mem : ∀ i, s i ∈ Λ) (hs_unit : ∀ i, ‖s i‖ = 1)
    (hs_li : LinearIndependent ℝ s)
    (hunit_in_T : ∀ u ∈ Λ, ‖u‖ = 1 → u ∈ Submodule.span ℤ (Set.range s)) :
    ∃ (L_perp : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
      (_ : DiscreteTopology L_perp) (_ : IsZLattice ℝ L_perp),
      (∀ u ∈ L_perp, u ≠ 0 → Real.sqrt (2 - (r : ℝ) / 4) ≤ ‖u‖) ∧
      ZLattice.covolume Λ =
        Real.sqrt ((Matrix.of (fun i k : Fin r => ⟪s i, s k⟫)).det) *
          ZLattice.covolume L_perp := by
  let K : Submodule ℝ E4 := Submodule.span ℝ (Set.range s)
  have hK_dim : Module.finrank ℝ K = r := by
    rw [finrank_span_eq_card hs_li, Fintype.card_fin]
  have hW_dim : Module.finrank ℝ (Kᗮ : Submodule ℝ E4) = d := by
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    rw [hK_dim, finrank_euclideanSpace_fin] at hsum
    omega
  let e_K : OrthonormalBasis (Fin r) ℝ K := (stdOrthonormalBasis ℝ K).reindex (finCongr hK_dim)
  let e_W : OrthonormalBasis (Fin d) ℝ Kᗮ := (stdOrthonormalBasis ℝ Kᗮ).reindex (finCongr hW_dim)
  let v : Fin r ⊕ Fin d → E4 := Sum.elim (fun i => (e_K i : E4)) (fun j => (e_W j : E4))
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro (i₁ | j₁) (i₂ | j₂)
    · have h1 : ⟪(e_K i₁ : E4), (e_K i₂ : E4)⟫ = if i₁ = i₂ then (1 : ℝ) else 0 := by
        rw [← K.coe_inner]
        exact orthonormal_iff_ite.mp e_K.orthonormal i₁ i₂
      simpa [v] using h1
    · have h0 : ⟪(e_K i₁ : E4), (e_W j₂ : E4)⟫ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (e_K i₁).2 (e_W j₂).2
      simpa [v] using h0
    · have h0 : ⟪(e_W j₁ : E4), (e_K i₂ : E4)⟫ = 0 :=
        Submodule.inner_left_of_mem_orthogonal (e_K i₂).2 (e_W j₁).2
      simpa [v] using h0
    · have h1 : ⟪(e_W j₁ : E4), (e_W j₂ : E4)⟫ = if j₁ = j₂ then (1 : ℝ) else 0 := by
        rw [← Kᗮ.coe_inner]
        exact orthonormal_iff_ite.mp e_W.orthonormal j₁ j₂
      simpa [v] using h1
  have hcard_sum : Fintype.card (Fin r ⊕ Fin d) = Module.finrank ℝ E4 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, finrank_euclideanSpace_fin, hrd]
  let bv : Module.Basis (Fin r ⊕ Fin d) ℝ E4 :=
    basisOfLinearIndependentOfCardEqFinrank' v hv_orth.linearIndependent hcard_sum
  have hbv : ⇑bv = v :=
    coe_basisOfLinearIndependentOfCardEqFinrank' v hv_orth.linearIndependent hcard_sum
  let onb : OrthonormalBasis (Fin r ⊕ Fin d) ℝ E4 :=
    bv.toOrthonormalBasis (hbv.symm ▸ hv_orth)
  have honb_inl : ∀ i : Fin r, onb (Sum.inl i) = (e_K i : E4) := fun i => by
    rw [Module.Basis.coe_toOrthonormalBasis, hbv]
    rfl
  have honb_inr : ∀ j : Fin d, onb (Sum.inr j) = (e_W j : E4) := fun j => by
    rw [Module.Basis.coe_toOrthonormalBasis, hbv]
    rfl
  let π : E4 →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := orthProjCoord (fun j => (e_W j : E4))
  have hπ_apply : ∀ (x : E4) (j : Fin d), (π x) j = ⟪(e_W j : E4), x⟫ := fun _ _ => rfl
  have hπ_ker_sub_K : ∀ x : E4, π x = 0 → x ∈ K := by
    intro x hx0
    have hrepr := onb.sum_repr' x
    rw [Fintype.sum_sum_type] at hrepr
    have hw0 : ∑ j : Fin d, ⟪onb (Sum.inr j), x⟫ • onb (Sum.inr j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj0 : ⟪(e_W j : E4), x⟫ = 0 := by
        rw [← hπ_apply x j, hx0]
        rfl
      rw [honb_inr j, hj0, zero_smul]
    rw [hw0, add_zero] at hrepr
    rw [← hrepr]
    refine Submodule.sum_mem K fun i _ => ?_
    rw [honb_inl i]
    exact Submodule.smul_mem K _ (e_K i).2
  have hπ_of_mem_K : ∀ x ∈ K, π x = 0 := by
    intro x hx
    ext j
    exact Submodule.inner_left_of_mem_orthogonal hx (e_W j).2
  have hπ_surj : Function.Surjective π := by
    intro u
    refine ⟨∑ j : Fin d, u j • (e_W j : E4), ?_⟩
    ext j₀
    rw [hπ_apply, inner_sum]
    have hterm :
        ∀ j : Fin d, ⟪(e_W j₀ : E4), u j • (e_W j : E4)⟫ = if j₀ = j then u j else 0 := by
      intro j
      rw [real_inner_smul_right, ← Kᗮ.coe_inner, orthonormal_iff_ite.mp e_W.orthonormal j₀ j]
      split_ifs <;> ring
    simp_rw [hterm]
    simp
  let projK : E4 → E4 := fun x => ∑ i : Fin r, ⟪(e_K i : E4), x⟫ • (e_K i : E4)
  have hprojK_mem : ∀ x : E4, projK x ∈ K := fun x =>
    Submodule.sum_mem K fun i _ => Submodule.smul_mem K _ (e_K i).2
  have hsub_projK_eq : ∀ x : E4, x - projK x = ∑ j : Fin d, ⟪(e_W j : E4), x⟫ • (e_W j : E4) := by
    intro x
    have hrepr := onb.sum_repr' x
    rw [Fintype.sum_sum_type] at hrepr
    simp_rw [honb_inl, honb_inr] at hrepr
    change x - (∑ i : Fin r, ⟪(e_K i : E4), x⟫ • (e_K i : E4)) = _
    nth_rw 1 [← hrepr]
    abel
  have hsub_projK_orth : ∀ x : E4, x - projK x ∈ Kᗮ := fun x => by
    rw [hsub_projK_eq x]
    exact Submodule.sum_mem Kᗮ fun j _ => Submodule.smul_mem Kᗮ _ (e_W j).2
  have hpyth : ∀ (x : E4) {t : E4}, t ∈ K → ‖x - t‖ ^ 2 = ‖π x‖ ^ 2 + ‖projK x - t‖ ^ 2 := by
    intro x t htK
    have hdecomp : x - t = (x - projK x) + (projK x - t) := by abel
    have horth_term : ⟪x - projK x, projK x - t⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (Submodule.sub_mem K (hprojK_mem x) htK)
        (hsub_projK_orth x)
    rw [hdecomp, norm_add_sq_real, horth_term, mul_zero, add_zero]
    congr 1
    rw [← onb.sum_sq_inner_right (x - projK x), Fintype.sum_sum_type]
    have hinl0 : ∑ i : Fin r, ⟪onb (Sum.inl i), x - projK x⟫ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [honb_inl i, Submodule.inner_right_of_mem_orthogonal (e_K i).2 (hsub_projK_orth x)]
      norm_num
    rw [hinl0, zero_add, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [honb_inr j, inner_sub_right,
      Submodule.inner_left_of_mem_orthogonal (hprojK_mem x) (e_W j).2, sub_zero, hπ_apply]
  let L_perp : Submodule ℤ (EuclideanSpace ℝ (Fin d)) := Submodule.map (π.restrictScalars ℤ) Λ
  have hT_le_K : Submodule.span ℤ (Set.range s) ≤ K.restrictScalars ℤ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  have hT_le_Λ : Submodule.span ℤ (Set.range s) ≤ Λ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hs_mem i
  have hmin_perp : ∀ u ∈ L_perp, u ≠ 0 → Real.sqrt (2 - (r : ℝ) / 4) ≤ ‖u‖ := by
    intro u hu hune
    obtain ⟨x, hxΛ, rfl⟩ := Submodule.mem_map.mp hu
    change π x ≠ 0 at hune
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hprojK_mem x)
    obtain ⟨z, hz⟩ := unit_rounding_exists r s hs_unit α
    let t : E4 := ∑ i : Fin r, z i • s i
    have ht_T : t ∈ Submodule.span ℤ (Set.range s) :=
      (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨z, rfl⟩
    have ht_Λ : t ∈ Λ := hT_le_Λ ht_T
    have ht_K : t ∈ K := hT_le_K ht_T
    have hproj_diff : projK x - t = ∑ i : Fin r, (α i - (z i : ℝ)) • s i := by
      rw [← hα]
      change (∑ i : Fin r, α i • s i) - (∑ i : Fin r, z i • s i) = _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_smul, Int.cast_smul_eq_zsmul ℝ (z i) (s i)]
    have hproj_le : ‖projK x - t‖ ^ 2 ≤ (r : ℝ) / 4 := by
      rw [hproj_diff]
      exact hz
    have hxt_Λ : x - t ∈ Λ := Submodule.sub_mem Λ hxΛ ht_Λ
    have hxt_ne0 : x - t ≠ 0 := by
      intro h0
      have hxeq : x = t := sub_eq_zero.mp h0
      rw [hxeq] at hune
      exact hune (hπ_of_mem_K t ht_K)
    have hxt_ne1 : ‖x - t‖ ≠ 1 := by
      intro h1
      have hxt_T : x - t ∈ Submodule.span ℤ (Set.range s) := hunit_in_T (x - t) hxt_Λ h1
      have hx_K : x ∈ K := by
        have hadd := Submodule.add_mem K (hT_le_K hxt_T) ht_K
        simpa [sub_add_cancel] using hadd
      exact hune (hπ_of_mem_K x hx_K)
    have hxt_ge2 : 2 ≤ ‖x - t‖ ^ 2 :=
      norm_sq_ge_two_of_ne_zero_ne_one hnorm_int hxt_Λ hxt_ne0 hxt_ne1
    have hπx_sq : 2 - (r : ℝ) / 4 ≤ ‖π x‖ ^ 2 := by
      have hp := hpyth x ht_K
      linarith
    calc Real.sqrt (2 - (r : ℝ) / 4)
        ≤ Real.sqrt (‖π x‖ ^ 2) := Real.sqrt_le_sqrt hπx_sq
      _ = ‖π x‖ := Real.sqrt_sq (norm_nonneg _)
  have hdisc_perp : DiscreteTopology L_perp := by
    refine discreteTopology_of_min_norm L_perp fun u hu hune => ?_
    have hr3 : (r : ℝ) ≤ 3 := by exact_mod_cast hr_lt
    have h1_le : (1 : ℝ) ≤ Real.sqrt (2 - (r : ℝ) / 4) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    exact h1_le.trans (hmin_perp u hu hune)
  have hlatt_perp : @IsZLattice ℝ _ _ _ _ L_perp hdisc_perp := by
    letI : DiscreteTopology L_perp := hdisc_perp
    refine ⟨?_⟩
    rw [Submodule.map_coe, LinearMap.coe_restrictScalars, ← Submodule.map_span π (Λ : Set E4),
      IsZLattice.span_top (K := ℝ) (L := Λ), Submodule.map_top,
      LinearMap.range_eq_top.mpr hπ_surj]
  letI : DiscreteTopology L_perp := hdisc_perp
  letI : IsZLattice ℝ L_perp := hlatt_perp
  let b_perp : Module.Basis (Fin d) ℤ L_perp :=
    Module.finBasisOfFinrankEq ℤ L_perp ((ZLattice.rank ℝ L_perp).trans finrank_euclideanSpace_fin)
  have hw_ex : ∀ j : Fin d, ∃ w : Λ, π (w : E4) = (b_perp j : EuclideanSpace ℝ (Fin d)) := by
    intro j
    obtain ⟨x, hxΛ, hx_eq⟩ := Submodule.mem_map.mp (b_perp j).2
    exact ⟨⟨x, hxΛ⟩, hx_eq⟩
  choose w hw using hw_ex
  let v_Λ : Fin r ⊕ Fin d → Λ := Sum.elim (fun i => ⟨s i, hs_mem i⟩) w
  have hv_Λ_li : LinearIndependent ℤ v_Λ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hval : ((∑ k : Fin r ⊕ Fin d, g k • v_Λ k : Λ) : E4) = 0 := by rw [hg]; rfl
    rw [Submodule.coe_sum, Fintype.sum_sum_type] at hval
    have hπ_sum : (π.restrictScalars ℤ)
        ((∑ i : Fin r, g (Sum.inl i) • s i) + (∑ j : Fin d, g (Sum.inr j) • (w j : E4))) = 0 := by
      simpa [v_Λ] using congrArg (π.restrictScalars ℤ) hval
    rw [map_add, map_sum, map_sum] at hπ_sum
    have hs0 : ∑ i : Fin r, (π.restrictScalars ℤ) (g (Sum.inl i) • s i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_zsmul]
      change g (Sum.inl i) • π (s i) = 0
      rw [hπ_of_mem_K (s i) (Submodule.subset_span ⟨i, rfl⟩), smul_zero]
    rw [hs0, zero_add] at hπ_sum
    have hw_sum : ∑ j : Fin d, g (Sum.inr j) • b_perp j = 0 := by
      ext1
      rw [Submodule.coe_sum]
      simpa [hw] using hπ_sum
    have hginr : ∀ j : Fin d, g (Sum.inr j) = 0 :=
      Fintype.linearIndependent_iff.mp b_perp.linearIndependent (fun j => g (Sum.inr j)) hw_sum
    have hw_zero : ∑ j : Fin d, g (Sum.inr j) • ((w j : Λ) : E4) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hginr j, zero_smul]
    simp only [v_Λ, Sum.elim_inl, Sum.elim_inr, SetLike.val_smul] at hval
    rw [hw_zero, add_zero] at hval
    have hs_real : ∑ i : Fin r, (g (Sum.inl i) : ℝ) • s i = 0 := by
      simpa [Int.cast_smul_eq_zsmul ℝ] using hval
    have hginl_real := Fintype.linearIndependent_iff.mp hs_li (fun i => (g (Sum.inl i) : ℝ)) hs_real
    rintro (i | j)
    · exact_mod_cast hginl_real i
    · exact hginr j
  have hv_Λ_span : ⊤ ≤ Submodule.span ℤ (Set.range v_Λ) := by
    intro x _
    have hx_proj : π (x : E4) ∈ L_perp := Submodule.mem_map_of_mem x.2
    let u : L_perp := ⟨π (x : E4), hx_proj⟩
    let c : Fin d → ℤ := fun j => b_perp.repr u j
    have hu_eq : ∑ j : Fin d, c j • (b_perp j : EuclideanSpace ℝ (Fin d)) = π (x : E4) := by
      have hrepr := b_perp.sum_repr u
      have hval := congrArg (Subtype.val : L_perp → EuclideanSpace ℝ (Fin d)) hrepr
      rw [Submodule.coe_sum] at hval
      exact hval
    let y : Λ := x - ∑ j : Fin d, c j • w j
    have hπy : π (y : E4) = 0 := by
      have hy_val : (y : E4) = (x : E4) - ∑ j : Fin d, c j • (w j : E4) := by
        simp [y, Submodule.coe_sum]
      change (π.restrictScalars ℤ) (y : E4) = 0
      rw [hy_val, map_sub, map_sum]
      simp_rw [map_zsmul]
      change π (x : E4) - ∑ j : Fin d, c j • π (w j : E4) = 0
      simp_rw [hw]
      rw [hu_eq, sub_self]
    have hy_K : (y : E4) ∈ K := hπ_ker_sub_K (y : E4) hπy
    have hy_T : (y : E4) ∈ Submodule.span ℤ (Set.range s) :=
      primitivity_of_unit_span Λ hnorm_int (by omega) s hs_mem hs_unit hunit_in_T y.2 hy_K
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy_T
    refine (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨Sum.elim a c, ?_⟩
    ext1
    rw [Submodule.coe_sum, Fintype.sum_sum_type]
    simp only [v_Λ, Sum.elim_inl, Sum.elim_inr, SetLike.val_smul]
    rw [ha]
    simp [y, Submodule.coe_sum]
  let b_Λ : Module.Basis (Fin r ⊕ Fin d) ℤ Λ := Module.Basis.mk hv_Λ_li hv_Λ_span
  have hb_Λ_inl : ∀ i : Fin r, (b_Λ (Sum.inl i) : E4) = s i := fun i => by simp [b_Λ, v_Λ]
  have hb_Λ_inr : ∀ j : Fin d, (b_Λ (Sum.inr j) : E4) = (w j : E4) := fun j => by simp [b_Λ, v_Λ]
  refine ⟨L_perp, hdisc_perp, hlatt_perp, hmin_perp, ?_⟩
  rw [covolume_eq_abs_det_repr Λ b_Λ onb]
  let A : Matrix (Fin r) (Fin r) ℝ := Matrix.of (fun i i' : Fin r => ⟪(e_K i' : E4), s i⟫)
  let C : Matrix (Fin d) (Fin r) ℝ :=
    Matrix.of (fun (j : Fin d) (i' : Fin r) => ⟪(e_K i' : E4), (w j : E4)⟫)
  let B : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun j j' : Fin d => ⟪(e_W j' : E4), (w j : E4)⟫)
  have hblocks :
      Matrix.of (fun k l : Fin r ⊕ Fin d => ⟪onb l, (b_Λ k : E4)⟫) =
        Matrix.fromBlocks A 0 C B := by
    ext (i | j) (i' | j')
    · simp [A, honb_inl, hb_Λ_inl]
    · simp only [Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        honb_inr, hb_Λ_inl]
      exact Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i)) (e_W j').2
    · simp [C, honb_inl, hb_Λ_inr]
    · simp [B, honb_inr, hb_Λ_inr]
  rw [hblocks, Matrix.det_fromBlocks_zero₁₂, abs_mul]
  congr 1
  · have hs_K : ∀ i : Fin r, s i ∈ K := fun i => Submodule.subset_span ⟨i, rfl⟩
    have hAAt : A * A.transpose = Matrix.of (fun i k : Fin r => ⟪s i, s k⟫) := by
      ext i k
      simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      have hterm :
          ∀ j : Fin r,
            ⟪(e_K j : E4), s i⟫ * ⟪(e_K j : E4), s k⟫ =
              ⟪(⟨s i, hs_K i⟩ : K), e_K j⟫ * ⟪e_K j, (⟨s k, hs_K k⟩ : K)⟫ := by
        intro j
        rw [real_inner_comm (s i) (e_K j : E4)]
        rfl
      simp_rw [hterm]
      rw [e_K.sum_inner_mul_inner, K.coe_inner]
    rw [← hAAt, Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]
  · rw [covolume_eq_abs_det_repr L_perp b_perp (EuclideanSpace.basisFun (Fin d) ℝ)]
    congr 2
    ext j j'
    simp only [B, Matrix.of_apply, EuclideanSpace.basisFun_inner, ← hw j, hπ_apply]

/-! ## Generic `UnitSimplexFamily` Constructor and Numerical Helper -/

private lemma simplex_bound_of_sqrt
    (m k : ℕ) (q : ℝ) (hq : 0 < q) (hmk : (5 / 4 : ℝ) < 2 * (m : ℝ) * (k : ℝ))
    (hsq : (4 * (m : ℝ)) ^ 2 < (2 * (m : ℝ) * (k : ℝ) - 5 / 4) ^ 2 * q) :
    (5 / 4 : ℝ) < 2 * (m : ℝ) * ((k : ℝ) - 2 / Real.sqrt q) := by
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hdiff_pos : 0 < 2 * (m : ℝ) * (k : ℝ) - 5 / 4 := by linarith
  have hprod_pos : 0 < (2 * (m : ℝ) * (k : ℝ) - 5 / 4) * Real.sqrt q :=
    mul_pos hdiff_pos hsqrt_pos
  have hsq' : (4 * (m : ℝ)) ^ 2 < ((2 * (m : ℝ) * (k : ℝ) - 5 / 4) * Real.sqrt q) ^ 2 := by
    have hrhs : ((2 * (m : ℝ) * (k : ℝ) - 5 / 4) * Real.sqrt q) ^ 2 =
        (2 * (m : ℝ) * (k : ℝ) - 5 / 4) ^ 2 * q := by
      rw [mul_pow, Real.sq_sqrt hq.le]
    linarith
  have hlt : 4 * (m : ℝ) < (2 * (m : ℝ) * (k : ℝ) - 5 / 4) * Real.sqrt q := by
    by_contra hge
    push_neg at hge
    have hpow : ((2 * (m : ℝ) * (k : ℝ) - 5 / 4) * Real.sqrt q) ^ 2 ≤ (4 * (m : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hprod_pos.le hge 2
    linarith
  have hdiv : 4 * (m : ℝ) / Real.sqrt q < 2 * (m : ℝ) * (k : ℝ) - 5 / 4 :=
    (div_lt_iff₀ hsqrt_pos).mpr hlt
  have hmul :
      2 * (m : ℝ) * ((k : ℝ) - 2 / Real.sqrt q) =
        2 * (m : ℝ) * (k : ℝ) - 4 * (m : ℝ) / Real.sqrt q := by
    ring
  linarith

private noncomputable def mkUnitSimplexFamily
    (Λ : Submodule ℤ E4)
    {r : ℕ} (s : Fin r → E4)
    (hs_mem : ∀ i, s i ∈ Λ)
    (hs_unit : ∀ i, ‖s i‖ = 1)
    (hs_li : LinearIndependent ℝ s)
    (j m : ℕ) (hj : 1 ≤ j) (hm : 1 ≤ m)
    (idx : Fin m → Fin j → Fin r)
    (hidx_inj : ∀ c₁ c₂ t₁ t₂, idx c₁ t₁ = idx c₂ t₂ → c₁ = c₂ ∧ t₁ = t₂)
    (hadj : ∀ (c : Fin m) (t₁ t₂ : Fin j),
      t₁.1 + 1 = t₂.1 → ⟪s (idx c t₁), s (idx c t₂)⟫ = -1 / 2)
    (horth : ∀ (c : Fin m) (t₁ t₂ : Fin j),
      t₁.1 + 2 ≤ t₂.1 → ⟪s (idx c t₁), s (idx c t₂)⟫ = 0)
    (q : ℝ) (hq : 0 < q)
    (hcov_le : Real.sqrt q ≤ ZLattice.covolume Λ)
    (hmk : (5 / 4 : ℝ) < 2 * (m : ℝ) * ((j + 1 : ℕ) : ℝ))
    (hsq : (4 * (m : ℝ)) ^ 2 < (2 * (m : ℝ) * ((j + 1 : ℕ) : ℝ) - 5 / 4) ^ 2 * q) :
    UnitSimplexFamily Λ := by
  let Q : Fin m → Fin (j + 1) → E4 :=
    fun c a => ∑ t : Fin j, if t.1 < a.1 then s (idx c t) else 0
  have hpath_norm :
      ∀ (c : Fin m) (a₀ d : ℕ), a₀ + d + 1 ≤ j →
        ‖∑ t : Fin j, if a₀ ≤ t.1 ∧ t.1 < a₀ + d + 1 then s (idx c t) else 0‖ ^ 2 = 1 := by
    intro c a₀ d
    induction d with
    | zero =>
      intro hle
      let t₀ : Fin j := ⟨a₀, by omega⟩
      have hsingle :
          (∑ t : Fin j, if a₀ ≤ t.1 ∧ t.1 < a₀ + 0 + 1 then s (idx c t) else 0) =
            s (idx c t₀) := by
        rw [Finset.sum_eq_single t₀]
        · have ht₀ : a₀ ≤ t₀.1 ∧ t₀.1 < a₀ + 0 + 1 := by change a₀ ≤ a₀ ∧ a₀ < a₀ + 0 + 1; omega
          simp only [ht₀, and_self, ite_true]
        · intro t _ hne
          have hval_ne : t.1 ≠ a₀ := fun h => hne (Fin.ext h)
          have hnot : ¬ (a₀ ≤ t.1 ∧ t.1 < a₀ + 0 + 1) := by omega
          simp only [hnot, ite_false]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ t₀))
      rw [hsingle, hs_unit (idx c t₀), one_pow]
    | succ d ih =>
      intro hle
      let t_last : Fin j := ⟨a₀ + d + 1, by omega⟩
      let t_prev : Fin j := ⟨a₀ + d, by omega⟩
      have hsplit :
          (∑ t : Fin j, if a₀ ≤ t.1 ∧ t.1 < a₀ + (d + 1) + 1 then s (idx c t) else 0) =
            (∑ t : Fin j, if a₀ ≤ t.1 ∧ t.1 < a₀ + d + 1 then s (idx c t) else 0) +
              s (idx c t_last) := by
        have hpt :
            ∀ t : Fin j,
              (if a₀ ≤ t.1 ∧ t.1 < a₀ + (d + 1) + 1 then s (idx c t) else 0) =
                (if a₀ ≤ t.1 ∧ t.1 < a₀ + d + 1 then s (idx c t) else 0) +
                  (if t = t_last then s (idx c t) else 0) := by
          intro t
          by_cases hteq : t = t_last
          · subst hteq
            have h1 : a₀ ≤ t_last.1 ∧ t_last.1 < a₀ + (d + 1) + 1 := by
              change a₀ ≤ a₀ + d + 1 ∧ a₀ + d + 1 < a₀ + (d + 1) + 1
              omega
            have h2 : ¬ (a₀ ≤ t_last.1 ∧ t_last.1 < a₀ + d + 1) := by
              change ¬ (a₀ ≤ a₀ + d + 1 ∧ a₀ + d + 1 < a₀ + d + 1)
              omega
            rw [if_pos h1, if_neg h2, if_pos rfl, zero_add]
          · have hval_ne : t.1 ≠ a₀ + d + 1 := fun h => hteq (Fin.ext h)
            have hiff : (a₀ ≤ t.1 ∧ t.1 < a₀ + (d + 1) + 1) ↔ (a₀ ≤ t.1 ∧ t.1 < a₀ + d + 1) := by
              omega
            simp only [hteq, ite_false, add_zero, hiff]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsplit, norm_add_sq_real, ih (by omega), hs_unit (idx c t_last), one_pow]
      have hinner_last :
          ⟪∑ t : Fin j, if a₀ ≤ t.1 ∧ t.1 < a₀ + d + 1 then s (idx c t) else 0,
            s (idx c t_last)⟫ = -1 / 2 := by
        rw [sum_inner, Finset.sum_eq_single t_prev]
        · have hprev_in : a₀ ≤ t_prev.1 ∧ t_prev.1 < a₀ + d + 1 := by
            change a₀ ≤ a₀ + d ∧ a₀ + d < a₀ + d + 1
            omega
          simp only [hprev_in, and_self, ite_true]
          exact hadj c t_prev t_last (by change (a₀ + d) + 1 = a₀ + d + 1; omega)
        · intro t _ hne
          by_cases hin : a₀ ≤ t.1 ∧ t.1 < a₀ + d + 1
          · simp only [hin, and_self, ite_true]
            have hval_ne : t.1 ≠ a₀ + d := fun h => hne (Fin.ext h)
            exact horth c t t_last (by change t.1 + 2 ≤ a₀ + d + 1; omega)
          · simp only [hin, ite_false, inner_zero_left]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ t_prev))
      rw [hinner_last]
      norm_num
  have hQ_lt_unit :
      ∀ (c : Fin m) (a b : Fin (j + 1)), a.1 < b.1 → ‖Q c b - Q c a‖ = 1 := by
    intro c a b hab
    have hdiff :
        Q c b - Q c a =
          ∑ t : Fin j, if a.1 ≤ t.1 ∧ t.1 < b.1 then s (idx c t) else 0 := by
      change (∑ t : Fin j, if t.1 < b.1 then s (idx c t) else 0) -
        (∑ t : Fin j, if t.1 < a.1 then s (idx c t) else 0) = _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hta : t.1 < a.1
      · have htb : t.1 < b.1 := by omega
        have hnot : ¬ (a.1 ≤ t.1 ∧ t.1 < b.1) := by omega
        simp [hta, htb, hnot]
      · by_cases htb : t.1 < b.1
        · have hin : a.1 ≤ t.1 ∧ t.1 < b.1 := by omega
          simp [hta, htb, hin]
        · have hnot : ¬ (a.1 ≤ t.1 ∧ t.1 < b.1) := by omega
          simp [hta, htb, hnot]
    let d : ℕ := b.1 - a.1 - 1
    have hb_eq : b.1 = a.1 + d + 1 := by omega
    have hsq : ‖Q c b - Q c a‖ ^ 2 = 1 := by
      rw [hdiff]
      simp_rw [hb_eq]
      exact hpath_norm c a.1 d (by omega)
    exact eq_one_of_sq_eq_one_nonneg (norm_nonneg _) hsq
  refine
    { k := j + 1
      m := m
      Vstar := Real.sqrt q
      hk := by omega
      hm := hm
      hVstar_pos := Real.sqrt_pos.mpr hq
      hVstar_le := hcov_le
      hbound := simplex_bound_of_sqrt m (j + 1) q hq hmk hsq
      Q := Q
      hQ_mem := fun c a => by
        refine Submodule.sum_mem Λ fun t _ => ?_
        split_ifs
        · exact hs_mem (idx c t)
        · exact Submodule.zero_mem Λ
      hQ_unit := fun c a b hab => by
        have hval_ne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · rw [norm_sub_rev]
          exact hQ_lt_unit c a b hlt
        · exact hQ_lt_unit c b a hgt
      hQ_diff_inj := ?_ }
  intro c₁ c₂ a₁ b₁ a₂ b₂ ha₁b₁ ha₂b₂ heq
  have hQ_expand :
      ∀ (c : Fin m) (a : Fin (j + 1)),
        Q c a = ∑ p : Fin m × Fin j,
          (if p.1 = c ∧ p.2.1 < a.1 then (1 : ℝ) else 0) • s (idx p.1 p.2) := by
    intro c a
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single c]
    · refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hlt : t.1 < a.1 <;> simp [hlt]
    · intro c' _ hc'
      refine Finset.sum_eq_zero fun t _ => ?_
      simp [hc']
    · intro hc
      exact False.elim (hc (Finset.mem_univ c))
  let idx' : Fin m × Fin j → Fin r := fun p => idx p.1 p.2
  have hidx'_inj : Function.Injective idx' := by
    rintro ⟨c', t'⟩ ⟨c'', t''⟩ h
    obtain ⟨rfl, rfl⟩ := hidx_inj c' c'' t' t'' h
    rfl
  have hli' : LinearIndependent ℝ (s ∘ idx') := hs_li.comp idx' hidx'_inj
  let f₁ : Fin m × Fin j → ℝ := fun p =>
    (if p.1 = c₁ ∧ p.2.1 < a₁.1 then (1 : ℝ) else 0) -
      (if p.1 = c₁ ∧ p.2.1 < b₁.1 then (1 : ℝ) else 0)
  let f₂ : Fin m × Fin j → ℝ := fun p =>
    (if p.1 = c₂ ∧ p.2.1 < a₂.1 then (1 : ℝ) else 0) -
      (if p.1 = c₂ ∧ p.2.1 < b₂.1 then (1 : ℝ) else 0)
  have hlin_zero : ∑ p : Fin m × Fin j, (f₁ p - f₂ p) • (s ∘ idx') p = 0 := by
    have h1 : Q c₁ a₁ - Q c₁ b₁ = ∑ p : Fin m × Fin j, f₁ p • (s ∘ idx') p := by
      rw [hQ_expand c₁ a₁, hQ_expand c₁ b₁, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [sub_smul]
      rfl
    have h2 : Q c₂ a₂ - Q c₂ b₂ = ∑ p : Fin m × Fin j, f₂ p • (s ∘ idx') p := by
      rw [hQ_expand c₂ a₂, hQ_expand c₂ b₂, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [sub_smul]
      rfl
    have hsub0 : (Q c₁ a₁ - Q c₁ b₁) - (Q c₂ a₂ - Q c₂ b₂) = 0 := sub_eq_zero.mpr heq
    rw [h1, h2, ← Finset.sum_sub_distrib] at hsub0
    rw [← hsub0]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sub_smul]
  have hf_eq : ∀ (c : Fin m) (t : Fin j), f₁ (c, t) = f₂ (c, t) := by
    intro c t
    have h0 := Fintype.linearIndependent_iff.mp hli' (fun p => f₁ p - f₂ p) hlin_zero (c, t)
    exact sub_eq_zero.mp h0
  have hab₁_val : a₁.1 ≠ b₁.1 := fun h => ha₁b₁ (Fin.ext h)
  have hab₂_val : a₂.1 ≠ b₂.1 := fun h => ha₂b₂ (Fin.ext h)
  let m₁ : ℕ := min a₁.1 b₁.1
  have hm₁_lt : m₁ < j := by omega
  have hf₁_ne0 : f₁ (c₁, ⟨m₁, hm₁_lt⟩) ≠ 0 := by
    change ((if c₁ = c₁ ∧ m₁ < a₁.1 then (1 : ℝ) else 0) -
      (if c₁ = c₁ ∧ m₁ < b₁.1 then (1 : ℝ) else 0)) ≠ 0
    rcases lt_or_gt_of_ne hab₁_val with hlt | hgt
    · have hm_eq : m₁ = a₁.1 := Nat.min_eq_left hlt.le
      rw [hm_eq]
      simp [hlt]
    · have hm_eq : m₁ = b₁.1 := Nat.min_eq_right hgt.le
      rw [hm_eq]
      simp [hgt]
  have hc_eq : c₁ = c₂ := by
    by_contra hne
    have hf₂_0 : f₂ (c₁, ⟨m₁, hm₁_lt⟩) = 0 := by simp [f₂, hne]
    exact hf₁_ne0 ((hf_eq c₁ ⟨m₁, hm₁_lt⟩).trans hf₂_0)
  subst hc_eq
  have ht_eq :
      ∀ (x : ℕ) (hx : x < j),
        (if x < a₁.1 then (1 : ℝ) else 0) - (if x < b₁.1 then (1 : ℝ) else 0) =
          (if x < a₂.1 then (1 : ℝ) else 0) - (if x < b₂.1 then (1 : ℝ) else 0) := by
    intro x hx
    simpa [f₁, f₂] using hf_eq c₁ ⟨x, hx⟩
  refine ⟨rfl, ?_⟩
  rcases lt_or_gt_of_ne hab₁_val with h1 | h1 <;> rcases lt_or_gt_of_ne hab₂_val with h2 | h2
  · have hiff : ∀ (x : ℕ), x < j → (a₁.1 ≤ x ∧ x < b₁.1 ↔ a₂.1 ≤ x ∧ x < b₂.1) := by
      intro x hx
      have h := ht_eq x hx
      split_ifs at h with hxa1 hxb1 hxa2 hxb2 <;>
        (constructor <;> intro ⟨_, _⟩ <;> first | omega | norm_num at h)
    have ha_le1 : a₂.1 ≤ a₁.1 := ((hiff a₁.1 (by omega)).mp ⟨le_rfl, h1⟩).1
    have ha_le2 : a₁.1 ≤ a₂.1 := ((hiff a₂.1 (by omega)).mpr ⟨le_rfl, h2⟩).1
    have hb_le1 : b₁.1 - 1 < b₂.1 := ((hiff (b₁.1 - 1) (by omega)).mp ⟨by omega, by omega⟩).2
    have hb_le2 : b₂.1 - 1 < b₁.1 := ((hiff (b₂.1 - 1) (by omega)).mpr ⟨by omega, by omega⟩).2
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · exfalso
    have h := ht_eq a₁.1 (by omega)
    have hlhs :
        (if a₁.1 < a₁.1 then (1 : ℝ) else 0) - (if a₁.1 < b₁.1 then (1 : ℝ) else 0) = -1 := by
      simp [h1]
    have hrhs :
        0 ≤ (if a₁.1 < a₂.1 then (1 : ℝ) else 0) - (if a₁.1 < b₂.1 then (1 : ℝ) else 0) := by
      split_ifs <;> first | omega | norm_num
    linarith
  · exfalso
    have h := ht_eq b₁.1 (by omega)
    have hlhs :
        (if b₁.1 < a₁.1 then (1 : ℝ) else 0) - (if b₁.1 < b₁.1 then (1 : ℝ) else 0) = 1 := by
      simp [h1]
    have hrhs :
        (if b₁.1 < a₂.1 then (1 : ℝ) else 0) - (if b₁.1 < b₂.1 then (1 : ℝ) else 0) ≤ 0 := by
      split_ifs <;> first | omega | norm_num
    linarith
  · have hiff : ∀ (x : ℕ), x < j → (b₁.1 ≤ x ∧ x < a₁.1 ↔ b₂.1 ≤ x ∧ x < a₂.1) := by
      intro x hx
      have h := ht_eq x hx
      split_ifs at h with hxa1 hxb1 hxa2 hxb2 <;>
        (constructor <;> intro ⟨_, _⟩ <;> first | omega | norm_num at h)
    have hb_le1 : b₂.1 ≤ b₁.1 := ((hiff b₁.1 (by omega)).mp ⟨le_rfl, h1⟩).1
    have hb_le2 : b₁.1 ≤ b₂.1 := ((hiff b₂.1 (by omega)).mpr ⟨le_rfl, h2⟩).1
    have ha_le1 : a₁.1 - 1 < a₂.1 := ((hiff (a₁.1 - 1) (by omega)).mp ⟨by omega, by omega⟩).2
    have ha_le2 : a₂.1 - 1 < a₁.1 := ((hiff (a₂.1 - 1) (by omega)).mpr ⟨by omega, by omega⟩).2
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-! ## Acyclicity, Finite Graph Classification (`r = 3, 4`), and Small Gram Determinants -/

private lemma no_triangle_of_pos_inner
    {w u₁ u₂ u₃ : E4}
    (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (h3 : ‖u₃‖ = 1)
    (hw1 : 0 < ⟪w, u₁⟫) (hw2 : 0 < ⟪w, u₂⟫) (hw3 : 0 < ⟪w, u₃⟫)
    (h12 : ⟪u₁, u₂⟫ = -1 / 2) (h23 : ⟪u₂, u₃⟫ = -1 / 2) (h13 : ⟪u₁, u₃⟫ = -1 / 2) :
    False := by
  have hself : ∀ u : E4, ‖u‖ = 1 → ⟪u, u⟫ = 1 := fun u hu => by
    rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h21 : ⟪u₂, u₁⟫ = -1 / 2 := by rw [real_inner_comm, h12]
  have h32 : ⟪u₃, u₂⟫ = -1 / 2 := by rw [real_inner_comm, h23]
  have h31 : ⟪u₃, u₁⟫ = -1 / 2 := by rw [real_inner_comm, h13]
  have hsq : ⟪u₁ + u₂ + u₃, u₁ + u₂ + u₃⟫ = 0 := by
    simp only [inner_add_left, inner_add_right,
      hself u₁ h1, hself u₂ h2, hself u₃ h3,
      h12, h23, h13, h21, h32, h31]
    norm_num
  have hzero : u₁ + u₂ + u₃ = 0 := inner_self_eq_zero.mp hsq
  have hw_sum : ⟪w, u₁ + u₂ + u₃⟫ = 0 := by rw [hzero, inner_zero_right]
  rw [inner_add_right, inner_add_right] at hw_sum
  linarith

private lemma no_four_cycle_of_pos_inner
    {w u₁ u₂ u₃ u₄ : E4}
    (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (h3 : ‖u₃‖ = 1) (h4 : ‖u₄‖ = 1)
    (hw1 : 0 < ⟪w, u₁⟫) (hw2 : 0 < ⟪w, u₂⟫) (hw3 : 0 < ⟪w, u₃⟫) (hw4 : 0 < ⟪w, u₄⟫)
    (h12 : ⟪u₁, u₂⟫ = -1 / 2) (h23 : ⟪u₂, u₃⟫ = -1 / 2)
    (h34 : ⟪u₃, u₄⟫ = -1 / 2) (h41 : ⟪u₄, u₁⟫ = -1 / 2)
    (h13 : ⟪u₁, u₃⟫ ≤ 0) (h24 : ⟪u₂, u₄⟫ ≤ 0) :
    False := by
  have hself : ∀ u : E4, ‖u‖ = 1 → ⟪u, u⟫ = 1 := fun u hu => by
    rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h21 : ⟪u₂, u₁⟫ = -1 / 2 := by rw [real_inner_comm, h12]
  have h32 : ⟪u₃, u₂⟫ = -1 / 2 := by rw [real_inner_comm, h23]
  have h43 : ⟪u₄, u₃⟫ = -1 / 2 := by rw [real_inner_comm, h34]
  have h14 : ⟪u₁, u₄⟫ = -1 / 2 := by rw [real_inner_comm, h41]
  have h31 : ⟪u₃, u₁⟫ = ⟪u₁, u₃⟫ := real_inner_comm u₁ u₃
  have h42 : ⟪u₄, u₂⟫ = ⟪u₂, u₄⟫ := real_inner_comm u₂ u₄
  have hsq : ⟪u₁ + u₂ + u₃ + u₄, u₁ + u₂ + u₃ + u₄⟫ ≤ 0 := by
    have hexp :
        ⟪u₁ + u₂ + u₃ + u₄, u₁ + u₂ + u₃ + u₄⟫ = 2 * ⟪u₁, u₃⟫ + 2 * ⟪u₂, u₄⟫ := by
      simp only [inner_add_left, inner_add_right,
        hself u₁ h1, hself u₂ h2, hself u₃ h3, hself u₄ h4,
        h12, h23, h34, h41, h21, h32, h43, h14, h31, h42]
      ring
    linarith
  have hzero : u₁ + u₂ + u₃ + u₄ = 0 :=
    inner_self_eq_zero.mp (le_antisymm hsq real_inner_self_nonneg)
  have hw_sum : ⟪w, u₁ + u₂ + u₃ + u₄⟫ = 0 := by rw [hzero, inner_zero_right]
  rw [inner_add_right, inner_add_right, inner_add_right] at hw_sum
  linarith

private lemma exists_of_list_any {α : Type*} {f : α → Bool} :
    ∀ {l : List α}, l.any f = true → ∃ x : α, f x = true
  | [], h => by cases h
  | a :: as, h => by
    cases hfa : f a
    · exact exists_of_list_any (l := as) (by simpa [List.any, hfa] using h)
    · exact ⟨a, hfa⟩

private lemma bool_and {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> cases h
  exact ⟨rfl, rfl⟩

private lemma bool_or {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> cases h
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

private lemma bool_not {a : Bool} (h : (!a) = true) : a = false := by
  cases a <;> cases h
  rfl

private def i3_0 : Fin 3 := ⟨0, by decide⟩
private def i3_1 : Fin 3 := ⟨1, by decide⟩
private def i3_2 : Fin 3 := ⟨2, by decide⟩

private def perms3 : List (Fin 3 × Fin 3 × Fin 3) :=
  [(i3_0, i3_1, i3_2), (i3_0, i3_2, i3_1),
   (i3_1, i3_0, i3_2), (i3_1, i3_2, i3_0),
   (i3_2, i3_0, i3_1), (i3_2, i3_1, i3_0)]

private def neFin3 (a b : Fin 3) : Bool := !(Nat.beq a.1 b.1)

private def distinct3 (a b c : Fin 3) : Bool :=
  neFin3 a b && neFin3 a c && neFin3 b c

private lemma ne_of_neFin3 {a b : Fin 3} (h : neFin3 a b = true) : a ≠ b := by
  rintro rfl
  fin_cases a <;> cases h

private def mkGraph3 (e01 e02 e12 : Bool) (i j : Fin 3) : Bool :=
  match i.1, j.1 with
  | 0, 1 => e01 | 1, 0 => e01
  | 0, 2 => e02 | 2, 0 => e02
  | 1, 2 => e12 | 2, 1 => e12
  | _, _ => false

private lemma classify_graph3_bool (e01 e02 e12 : Bool) :
    let G := mkGraph3 e01 e02 e12
    (perms3.any fun (a, b, c) =>
      distinct3 a b c &&
      ((G a b && G b c && G a c) ||
       ((!G a b) && (!G a c) && (!G b c)) ||
       (G a b && (!G a c) && (!G b c)) ||
       (G a b && G b c && (!G a c)))) = true := by
  cases e01 <;> cases e02 <;> cases e12 <;> rfl

private noncomputable def permOfDistinct3 (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ≃ Fin 3 :=
  have hinj : Function.Injective ![a, b, c] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      exfalso <;>
      first
      | exact hab hij | exact hab hij.symm
      | exact hac hij | exact hac hij.symm
      | exact hbc hij | exact hbc hij.symm
  Equiv.ofBijective ![a, b, c] (Finite.injective_iff_bijective.mp hinj)

private lemma permOfDistinct3_0 (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    permOfDistinct3 a b c hab hac hbc 0 = a := rfl
private lemma permOfDistinct3_1 (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    permOfDistinct3 a b c hab hac hbc 1 = b := rfl
private lemma permOfDistinct3_2 (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    permOfDistinct3 a b c hab hac hbc 2 = c := rfl

private lemma mkGraph3_true_iff
    {e01 e02 e12 : Bool} {P : Fin 3 → Fin 3 → Prop}
    (hsym : ∀ i j, P i j ↔ P j i)
    (h01 : e01 = true ↔ P 0 1)
    (h02 : e02 = true ↔ P 0 2)
    (h12 : e12 = true ↔ P 1 2)
    {i j : Fin 3} (hij : i ≠ j) :
    mkGraph3 e01 e02 e12 i j = true ↔ P i j := by
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact h01
  · exact h02
  · exact h01.trans (hsym 0 1)
  · exact False.elim (hij rfl)
  · exact h12
  · exact h02.trans (hsym 0 2)
  · exact h12.trans (hsym 1 2)
  · exact False.elim (hij rfl)

private lemma classify_unit_graph3
    {w : E4} (s : Fin 3 → E4)
    (hs_unit : ∀ i, ‖s i‖ = 1)
    (hw_pos : ∀ i, 0 < ⟪w, s i⟫)
    (hs_inner : ∀ i j, i ≠ j → (⟪s i, s j⟫ = 0 ∨ ⟪s i, s j⟫ = -1 / 2)) :
    ∃ σ : Fin 3 ≃ Fin 3,
      let s' := s ∘ σ
      (⟪s' 0, s' 1⟫ = 0 ∧ ⟪s' 0, s' 2⟫ = 0 ∧ ⟪s' 1, s' 2⟫ = 0) ∨
      (⟪s' 0, s' 1⟫ = -1 / 2 ∧ ⟪s' 0, s' 2⟫ = 0 ∧ ⟪s' 1, s' 2⟫ = 0) ∨
      (⟪s' 0, s' 1⟫ = -1 / 2 ∧ ⟪s' 1, s' 2⟫ = -1 / 2 ∧ ⟪s' 0, s' 2⟫ = 0) := by
  classical
  let P : Fin 3 → Fin 3 → Prop := fun i j => ⟪s i, s j⟫ = -1 / 2
  have hsym : ∀ i j, P i j ↔ P j i := fun i j => by
    dsimp [P]
    rw [real_inner_comm]
  let e01 : Bool := if P 0 1 then true else false
  let e02 : Bool := if P 0 2 then true else false
  let e12 : Bool := if P 1 2 then true else false
  have he01 : e01 = true ↔ P 0 1 := by dsimp [e01]; split_ifs with h <;> simp [h]
  have he02 : e02 = true ↔ P 0 2 := by dsimp [e02]; split_ifs with h <;> simp [h]
  have he12 : e12 = true ↔ P 1 2 := by dsimp [e12]; split_ifs with h <;> simp [h]
  let G := mkGraph3 e01 e02 e12
  have hG_true : ∀ {i j : Fin 3}, i ≠ j → G i j = true → ⟪s i, s j⟫ = -1 / 2 :=
    fun hij h => (mkGraph3_true_iff hsym he01 he02 he12 hij).mp h
  have hG_false : ∀ {i j : Fin 3}, i ≠ j → G i j = false → ⟪s i, s j⟫ = 0 := by
    intro i j hij h
    have hnot : ¬ (G i j = true) := by rw [h]; decide
    have hnotP : ¬ (⟪s i, s j⟫ = -1 / 2) :=
      fun hp => hnot ((mkGraph3_true_iff hsym he01 he02 he12 hij).mpr hp)
    rcases hs_inner i j hij with h0 | hhalf
    · exact h0
    · exact False.elim (hnotP hhalf)
  obtain ⟨⟨a, b, c⟩, h_ok⟩ := exists_of_list_any (classify_graph3_bool e01 e02 e12)
  obtain ⟨hdist, hcases⟩ := bool_and h_ok
  obtain ⟨hdist1, hbc_b⟩ := bool_and hdist
  obtain ⟨hab_b, hac_b⟩ := bool_and hdist1
  have hab : a ≠ b := ne_of_neFin3 hab_b
  have hac : a ≠ c := ne_of_neFin3 hac_b
  have hbc : b ≠ c := ne_of_neFin3 hbc_b
  let σ : Fin 3 ≃ Fin 3 := permOfDistinct3 a b c hab hac hbc
  have hσ0 : (s ∘ σ) 0 = s a := rfl
  have hσ1 : (s ∘ σ) 1 = s b := rfl
  have hσ2 : (s ∘ σ) 2 = s c := rfl
  rcases bool_or hcases with hc123 | hc4
  · rcases bool_or hc123 with hc12 | hc3
    · rcases bool_or hc12 with hc1 | hc2
      · obtain ⟨h12_b, h13_b⟩ := bool_and hc1
        obtain ⟨hab_t, hbc_t⟩ := bool_and h12_b
        exfalso
        exact no_triangle_of_pos_inner (hs_unit a) (hs_unit b) (hs_unit c)
          (hw_pos a) (hw_pos b) (hw_pos c)
          (hG_true hab hab_t) (hG_true hbc hbc_t) (hG_true hac h13_b)
      · obtain ⟨h12_b, hbc_f⟩ := bool_and hc2
        obtain ⟨hab_f, hac_f⟩ := bool_and h12_b
        refine ⟨σ, Or.inl ⟨?_, ?_, ?_⟩⟩
        · rw [hσ0, hσ1]; exact hG_false hab (bool_not hab_f)
        · rw [hσ0, hσ2]; exact hG_false hac (bool_not hac_f)
        · rw [hσ1, hσ2]; exact hG_false hbc (bool_not hbc_f)
    · obtain ⟨h12_b, hbc_f⟩ := bool_and hc3
      obtain ⟨hab_t, hac_f⟩ := bool_and h12_b
      refine ⟨σ, Or.inr (Or.inl ⟨?_, ?_, ?_⟩)⟩
      · rw [hσ0, hσ1]; exact hG_true hab hab_t
      · rw [hσ0, hσ2]; exact hG_false hac (bool_not hac_f)
      · rw [hσ1, hσ2]; exact hG_false hbc (bool_not hbc_f)
  · obtain ⟨h12_b, hac_f⟩ := bool_and hc4
    obtain ⟨hab_t, hbc_t⟩ := bool_and h12_b
    refine ⟨σ, Or.inr (Or.inr ⟨?_, ?_, ?_⟩)⟩
    · rw [hσ0, hσ1]; exact hG_true hab hab_t
    · rw [hσ1, hσ2]; exact hG_true hbc hbc_t
    · rw [hσ0, hσ2]; exact hG_false hac (bool_not hac_f)

private def i4_0 : Fin 4 := ⟨0, by decide⟩
private def i4_1 : Fin 4 := ⟨1, by decide⟩
private def i4_2 : Fin 4 := ⟨2, by decide⟩
private def i4_3 : Fin 4 := ⟨3, by decide⟩

private def perms4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(i4_0, i4_1, i4_2, i4_3), (i4_0, i4_1, i4_3, i4_2),
   (i4_0, i4_2, i4_1, i4_3), (i4_0, i4_2, i4_3, i4_1),
   (i4_0, i4_3, i4_1, i4_2), (i4_0, i4_3, i4_2, i4_1),
   (i4_1, i4_0, i4_2, i4_3), (i4_1, i4_0, i4_3, i4_2),
   (i4_1, i4_2, i4_0, i4_3), (i4_1, i4_2, i4_3, i4_0),
   (i4_1, i4_3, i4_0, i4_2), (i4_1, i4_3, i4_2, i4_0),
   (i4_2, i4_0, i4_1, i4_3), (i4_2, i4_0, i4_3, i4_1),
   (i4_2, i4_1, i4_0, i4_3), (i4_2, i4_1, i4_3, i4_0),
   (i4_2, i4_3, i4_0, i4_1), (i4_2, i4_3, i4_1, i4_0),
   (i4_3, i4_0, i4_1, i4_2), (i4_3, i4_0, i4_2, i4_1),
   (i4_3, i4_1, i4_0, i4_2), (i4_3, i4_1, i4_2, i4_0),
   (i4_3, i4_2, i4_0, i4_1), (i4_3, i4_2, i4_1, i4_0)]

private def neFin4 (a b : Fin 4) : Bool := !(Nat.beq a.1 b.1)

private def distinct4 (a b c d : Fin 4) : Bool :=
  neFin4 a b && neFin4 a c && neFin4 a d && neFin4 b c && neFin4 b d && neFin4 c d

private lemma ne_of_neFin4 {a b : Fin 4} (h : neFin4 a b = true) : a ≠ b := by
  rintro rfl
  fin_cases a <;> cases h

private def mkGraph4 (e01 e02 e03 e12 e13 e23 : Bool) (i j : Fin 4) : Bool :=
  match i.1, j.1 with
  | 0, 1 => e01 | 1, 0 => e01
  | 0, 2 => e02 | 2, 0 => e02
  | 0, 3 => e03 | 3, 0 => e03
  | 1, 2 => e12 | 2, 1 => e12
  | 1, 3 => e13 | 3, 1 => e13
  | 2, 3 => e23 | 3, 2 => e23
  | _, _ => false

private lemma classify_graph4_bool (e01 e02 e03 e12 e13 e23 : Bool) :
    let G := mkGraph4 e01 e02 e03 e12 e13 e23
    (perms4.any fun (a, b, c, d) =>
      distinct4 a b c d &&
      ((G a b && G b c && G a c) ||
       (G a b && G b c && G c d && G d a) ||
       ((!G a b) && (!G a c) && (!G a d) && (!G b c) && (!G b d) && (!G c d)) ||
       (G a b && G a c && G a d && (!G b c) && (!G b d) && (!G c d)) ||
       (G a b && (!G a c) && (!G a d) && (!G b c) && (!G b d) && (!G c d)) ||
       (G a b && G c d && (!G a c) && (!G a d) && (!G b c) && (!G b d)) ||
       (G a b && G b c && (!G a c) && (!G a d) && (!G b d) && (!G c d)) ||
       (G a b && G b c && G c d && (!G a c) && (!G a d) && (!G b d)))) = true := by
  cases e01 <;> cases e02 <;> cases e03 <;> cases e12 <;> cases e13 <;> cases e23 <;> rfl

private noncomputable def permOfDistinct4 (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Fin 4 ≃ Fin 4 :=
  have hinj : Function.Injective ![a, b, c, d] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      exfalso <;>
      first
      | exact hab hij | exact hab hij.symm
      | exact hac hij | exact hac hij.symm
      | exact had hij | exact had hij.symm
      | exact hbc hij | exact hbc hij.symm
      | exact hbd hij | exact hbd hij.symm
      | exact hcd hij | exact hcd hij.symm
  Equiv.ofBijective ![a, b, c, d] (Finite.injective_iff_bijective.mp hinj)

private lemma mkGraph4_true_iff
    {e01 e02 e03 e12 e13 e23 : Bool} {P : Fin 4 → Fin 4 → Prop}
    (hsym : ∀ i j, P i j ↔ P j i)
    (h01 : e01 = true ↔ P 0 1) (h02 : e02 = true ↔ P 0 2) (h03 : e03 = true ↔ P 0 3)
    (h12 : e12 = true ↔ P 1 2) (h13 : e13 = true ↔ P 1 3) (h23 : e23 = true ↔ P 2 3)
    {i j : Fin 4} (hij : i ≠ j) :
    mkGraph4 e01 e02 e03 e12 e13 e23 i j = true ↔ P i j := by
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact h01
  · exact h02
  · exact h03
  · exact h01.trans (hsym 0 1)
  · exact False.elim (hij rfl)
  · exact h12
  · exact h13
  · exact h02.trans (hsym 0 2)
  · exact h12.trans (hsym 1 2)
  · exact False.elim (hij rfl)
  · exact h23
  · exact h03.trans (hsym 0 3)
  · exact h13.trans (hsym 1 3)
  · exact h23.trans (hsym 2 3)
  · exact False.elim (hij rfl)

private lemma bool_and6 {b1 b2 b3 b4 b5 b6 : Bool}
    (h : (b1 && b2 && b3 && b4 && b5 && b6) = true) :
    b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true := by
  obtain ⟨h15, h6⟩ := bool_and h
  obtain ⟨h14, h5⟩ := bool_and h15
  obtain ⟨h13, h4⟩ := bool_and h14
  obtain ⟨h12, h3⟩ := bool_and h13
  obtain ⟨h1, h2⟩ := bool_and h12
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma classify_unit_graph4
    {w : E4} (s : Fin 4 → E4)
    (hs_unit : ∀ i, ‖s i‖ = 1)
    (hw_pos : ∀ i, 0 < ⟪w, s i⟫)
    (hs_inner : ∀ i j, i ≠ j → (⟪s i, s j⟫ = 0 ∨ ⟪s i, s j⟫ = -1 / 2)) :
    ∃ σ : Fin 4 ≃ Fin 4,
      let s' := s ∘ σ
      (∀ i j : Fin 4, i ≠ j → ⟪s' i, s' j⟫ = 0) ∨
      (⟪s' 0, s' 1⟫ = -1 / 2 ∧ ⟪s' 0, s' 2⟫ = -1 / 2 ∧ ⟪s' 0, s' 3⟫ = -1 / 2 ∧
        ⟪s' 1, s' 2⟫ = 0 ∧ ⟪s' 1, s' 3⟫ = 0 ∧ ⟪s' 2, s' 3⟫ = 0) ∨
      (⟪s' 0, s' 1⟫ = -1 / 2 ∧ ⟪s' 0, s' 2⟫ = 0 ∧ ⟪s' 0, s' 3⟫ = 0 ∧
        ⟪s' 1, s' 2⟫ = 0 ∧ ⟪s' 1, s' 3⟫ = 0 ∧ ⟪s' 2, s' 3⟫ = 0) ∨
      (⟪s' 0, s' 1⟫ = -1 / 2 ∧ ⟪s' 2, s' 3⟫ = -1 / 2 ∧ ⟪s' 0, s' 2⟫ = 0 ∧
        ⟪s' 0, s' 3⟫ = 0 ∧ ⟪s' 1, s' 2⟫ = 0 ∧ ⟪s' 1, s' 3⟫ = 0) ∨
      (⟪s' 0, s' 1⟫ = -1 / 2 ∧ ⟪s' 1, s' 2⟫ = -1 / 2 ∧ ⟪s' 0, s' 2⟫ = 0 ∧
        ⟪s' 0, s' 3⟫ = 0 ∧ ⟪s' 1, s' 3⟫ = 0 ∧ ⟪s' 2, s' 3⟫ = 0) ∨
      (⟪s' 0, s' 1⟫ = -1 / 2 ∧ ⟪s' 1, s' 2⟫ = -1 / 2 ∧ ⟪s' 2, s' 3⟫ = -1 / 2 ∧
        ⟪s' 0, s' 2⟫ = 0 ∧ ⟪s' 0, s' 3⟫ = 0 ∧ ⟪s' 1, s' 3⟫ = 0) := by
  classical
  let P : Fin 4 → Fin 4 → Prop := fun i j => ⟪s i, s j⟫ = -1 / 2
  have hsym : ∀ i j, P i j ↔ P j i := fun i j => by
    dsimp [P]
    rw [real_inner_comm]
  let e01 : Bool := if P 0 1 then true else false
  let e02 : Bool := if P 0 2 then true else false
  let e03 : Bool := if P 0 3 then true else false
  let e12 : Bool := if P 1 2 then true else false
  let e13 : Bool := if P 1 3 then true else false
  let e23 : Bool := if P 2 3 then true else false
  have he01 : e01 = true ↔ P 0 1 := by dsimp [e01]; split_ifs with h <;> simp [h]
  have he02 : e02 = true ↔ P 0 2 := by dsimp [e02]; split_ifs with h <;> simp [h]
  have he03 : e03 = true ↔ P 0 3 := by dsimp [e03]; split_ifs with h <;> simp [h]
  have he12 : e12 = true ↔ P 1 2 := by dsimp [e12]; split_ifs with h <;> simp [h]
  have he13 : e13 = true ↔ P 1 3 := by dsimp [e13]; split_ifs with h <;> simp [h]
  have he23 : e23 = true ↔ P 2 3 := by dsimp [e23]; split_ifs with h <;> simp [h]
  let G := mkGraph4 e01 e02 e03 e12 e13 e23
  have hG_true : ∀ {i j : Fin 4}, i ≠ j → G i j = true → ⟪s i, s j⟫ = -1 / 2 :=
    fun hij h => (mkGraph4_true_iff hsym he01 he02 he03 he12 he13 he23 hij).mp h
  have hG_false : ∀ {i j : Fin 4}, i ≠ j → G i j = false → ⟪s i, s j⟫ = 0 := by
    intro i j hij h
    have hnot : ¬ (G i j = true) := by rw [h]; decide
    have hnotP : ¬ (⟪s i, s j⟫ = -1 / 2) :=
      fun hp => hnot ((mkGraph4_true_iff hsym he01 he02 he03 he12 he13 he23 hij).mpr hp)
    rcases hs_inner i j hij with h0 | hhalf
    · exact h0
    · exact False.elim (hnotP hhalf)
  obtain ⟨⟨a, b, c, d⟩, h_ok⟩ :=
    exists_of_list_any (classify_graph4_bool e01 e02 e03 e12 e13 e23)
  obtain ⟨hdist, hcases⟩ := bool_and h_ok
  obtain ⟨hab_b, hac_b, had_b, hbc_b, hbd_b, hcd_b⟩ := bool_and6 hdist
  have hab : a ≠ b := ne_of_neFin4 hab_b
  have hac : a ≠ c := ne_of_neFin4 hac_b
  have had : a ≠ d := ne_of_neFin4 had_b
  have hbc : b ≠ c := ne_of_neFin4 hbc_b
  have hbd : b ≠ d := ne_of_neFin4 hbd_b
  have hcd : c ≠ d := ne_of_neFin4 hcd_b
  let σ : Fin 4 ≃ Fin 4 := permOfDistinct4 a b c d hab hac had hbc hbd hcd
  have hσ0 : (s ∘ σ) 0 = s a := rfl
  have hσ1 : (s ∘ σ) 1 = s b := rfl
  have hσ2 : (s ∘ σ) 2 = s c := rfl
  have hσ3 : (s ∘ σ) 3 = s d := rfl
  rcases bool_or hcases with hc17 | hc8
  · rcases bool_or hc17 with hc16 | hc7
    · rcases bool_or hc16 with hc15 | hc6
      · rcases bool_or hc15 with hc14 | hc5
        · rcases bool_or hc14 with hc13 | hc4
          · rcases bool_or hc13 with hc12 | hc3
            · rcases bool_or hc12 with hc1 | hc2
              · obtain ⟨h12_b, hac_t⟩ := bool_and hc1
                obtain ⟨hab_t, hbc_t⟩ := bool_and h12_b
                exfalso
                exact no_triangle_of_pos_inner (hs_unit a) (hs_unit b) (hs_unit c)
                  (hw_pos a) (hw_pos b) (hw_pos c)
                  (hG_true hab hab_t) (hG_true hbc hbc_t) (hG_true hac hac_t)
              · obtain ⟨h13_b, hda_t⟩ := bool_and hc2
                obtain ⟨h12_b, hcd_t⟩ := bool_and h13_b
                obtain ⟨hab_t, hbc_t⟩ := bool_and h12_b
                have hac_le : ⟪s a, s c⟫ ≤ 0 := by
                  rcases hs_inner a c hac with h0 | hhalf <;> linarith
                have hbd_le : ⟪s b, s d⟫ ≤ 0 := by
                  rcases hs_inner b d hbd with h0 | hhalf <;> linarith
                exfalso
                exact no_four_cycle_of_pos_inner
                  (hs_unit a) (hs_unit b) (hs_unit c) (hs_unit d)
                  (hw_pos a) (hw_pos b) (hw_pos c) (hw_pos d)
                  (hG_true hab hab_t) (hG_true hbc hbc_t)
                  (hG_true hcd hcd_t) (hG_true had.symm hda_t)
                  hac_le hbd_le
            · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bool_and6 hc3
              have z01 : ⟪(s ∘ σ) 0, (s ∘ σ) 1⟫ = 0 := hG_false hab (bool_not b1)
              have z02 : ⟪(s ∘ σ) 0, (s ∘ σ) 2⟫ = 0 := hG_false hac (bool_not b2)
              have z03 : ⟪(s ∘ σ) 0, (s ∘ σ) 3⟫ = 0 := hG_false had (bool_not b3)
              have z12 : ⟪(s ∘ σ) 1, (s ∘ σ) 2⟫ = 0 := hG_false hbc (bool_not b4)
              have z13 : ⟪(s ∘ σ) 1, (s ∘ σ) 3⟫ = 0 := hG_false hbd (bool_not b5)
              have z23 : ⟪(s ∘ σ) 2, (s ∘ σ) 3⟫ = 0 := hG_false hcd (bool_not b6)
              refine ⟨σ, Or.inl fun i j hij => ?_⟩
              fin_cases i <;> fin_cases j <;> dsimp only <;>
                first
                | exact False.elim (hij rfl)
                | assumption
                | (rw [real_inner_comm]; assumption)
          · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bool_and6 hc4
            refine ⟨σ, Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩)⟩
            · rw [hσ0, hσ1]; exact hG_true hab b1
            · rw [hσ0, hσ2]; exact hG_true hac b2
            · rw [hσ0, hσ3]; exact hG_true had b3
            · rw [hσ1, hσ2]; exact hG_false hbc (bool_not b4)
            · rw [hσ1, hσ3]; exact hG_false hbd (bool_not b5)
            · rw [hσ2, hσ3]; exact hG_false hcd (bool_not b6)
        · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bool_and6 hc5
          refine ⟨σ, Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩))⟩
          · rw [hσ0, hσ1]; exact hG_true hab b1
          · rw [hσ0, hσ2]; exact hG_false hac (bool_not b2)
          · rw [hσ0, hσ3]; exact hG_false had (bool_not b3)
          · rw [hσ1, hσ2]; exact hG_false hbc (bool_not b4)
          · rw [hσ1, hσ3]; exact hG_false hbd (bool_not b5)
          · rw [hσ2, hσ3]; exact hG_false hcd (bool_not b6)
      · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bool_and6 hc6
        refine ⟨σ, Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩)))⟩
        · rw [hσ0, hσ1]; exact hG_true hab b1
        · rw [hσ2, hσ3]; exact hG_true hcd b2
        · rw [hσ0, hσ2]; exact hG_false hac (bool_not b3)
        · rw [hσ0, hσ3]; exact hG_false had (bool_not b4)
        · rw [hσ1, hσ2]; exact hG_false hbc (bool_not b5)
        · rw [hσ1, hσ3]; exact hG_false hbd (bool_not b6)
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bool_and6 hc7
      refine ⟨σ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩))))⟩
      · rw [hσ0, hσ1]; exact hG_true hab b1
      · rw [hσ1, hσ2]; exact hG_true hbc b2
      · rw [hσ0, hσ2]; exact hG_false hac (bool_not b3)
      · rw [hσ0, hσ3]; exact hG_false had (bool_not b4)
      · rw [hσ1, hσ3]; exact hG_false hbd (bool_not b5)
      · rw [hσ2, hσ3]; exact hG_false hcd (bool_not b6)
  · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bool_and6 hc8
    refine ⟨σ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩))))⟩
    · rw [hσ0, hσ1]; exact hG_true hab b1
    · rw [hσ1, hσ2]; exact hG_true hbc b2
    · rw [hσ2, hσ3]; exact hG_true hcd b3
    · rw [hσ0, hσ2]; exact hG_false hac (bool_not b4)
    · rw [hσ0, hσ3]; exact hG_false had (bool_not b5)
    · rw [hσ1, hσ3]; exact hG_false hbd (bool_not b6)

private lemma det_gram2 (s : Fin 2 → E4) (hunit : ∀ i, ‖s i‖ = 1) :
    (Matrix.of (fun i k : Fin 2 => ⟪s i, s k⟫)).det = 1 - ⟪s 0, s 1⟫ ^ 2 := by
  have hdiag : ∀ i : Fin 2, ⟪s i, s i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hunit i, one_pow]
  have h10 : ⟪s 1, s 0⟫ = ⟪s 0, s 1⟫ := real_inner_comm (s 0) (s 1)
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, hdiag, h10]
  ring

private lemma det_gram3 (s : Fin 3 → E4) (hunit : ∀ i, ‖s i‖ = 1) :
    (Matrix.of (fun i k : Fin 3 => ⟪s i, s k⟫)).det =
      1 - ⟪s 0, s 1⟫ ^ 2 - ⟪s 0, s 2⟫ ^ 2 - ⟪s 1, s 2⟫ ^ 2 +
        2 * ⟪s 0, s 1⟫ * ⟪s 0, s 2⟫ * ⟪s 1, s 2⟫ := by
  have hdiag : ∀ i : Fin 3, ⟪s i, s i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hunit i, one_pow]
  have h10 : ⟪s 1, s 0⟫ = ⟪s 0, s 1⟫ := real_inner_comm (s 0) (s 1)
  have h20 : ⟪s 2, s 0⟫ = ⟪s 0, s 2⟫ := real_inner_comm (s 0) (s 2)
  have h21 : ⟪s 2, s 1⟫ = ⟪s 1, s 2⟫ := real_inner_comm (s 1) (s 2)
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, hdiag, h10, h20, h21]
  ring

private lemma det_gram4_of_first_edge
    (s : Fin 4 → E4) (hunit : ∀ i, ‖s i‖ = 1)
    (h01 : ⟪s 0, s 1⟫ = -1 / 2) (h02 : ⟪s 0, s 2⟫ = 0) (h03 : ⟪s 0, s 3⟫ = 0) :
    (Matrix.of (fun i k : Fin 4 => ⟪s i, s k⟫)).det =
      3 / 4 - ⟪s 1, s 2⟫ ^ 2 - ⟪s 1, s 3⟫ ^ 2 - (3 / 4) * ⟪s 2, s 3⟫ ^ 2 +
        2 * ⟪s 1, s 2⟫ * ⟪s 1, s 3⟫ * ⟪s 2, s 3⟫ := by
  have hdiag : ∀ i : Fin 4, ⟪s i, s i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hunit i, one_pow]
  have h10 : ⟪s 1, s 0⟫ = -1 / 2 := by rw [real_inner_comm, h01]
  have h20 : ⟪s 2, s 0⟫ = 0 := by rw [real_inner_comm, h02]
  have h30 : ⟪s 3, s 0⟫ = 0 := by rw [real_inner_comm, h03]
  have h21 : ⟪s 2, s 1⟫ = ⟪s 1, s 2⟫ := real_inner_comm (s 1) (s 2)
  have h31 : ⟪s 3, s 1⟫ = ⟪s 1, s 3⟫ := real_inner_comm (s 1) (s 3)
  have h32 : ⟪s 3, s 2⟫ = ⟪s 2, s 3⟫ := real_inner_comm (s 2) (s 3)
  have hv0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have hs00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have hs01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have hs02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have hs10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have hs11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have hs12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have hf0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
  have hf1 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := rfl
  have hf2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.det_fin_three,
    hv0, hv1, hs00, hs01, hs02, hs10, hs11, hs12, hf0, hf1, hf2,
    hdiag, h01, h02, h03, h10, h20, h30, h21, h31, h32]
  ring

/-! ## Main Section 3 Classification Theorem -/

/-- **Section 3 (Lattice root classification + covolume bound `(2)` + 10-row table `(3)`).**
Every full discrete lattice `Λ ⊆ ℝ⁴` with integral squared norms, integral doubled inner products,
and `covolume Λ ≤ 2` either lies in an orthogonal copy of `P4` or admits a `UnitSimplexFamily Λ`. -/
theorem lattice_P4_or_unit_simplices
    (hG : InputG)
    (Λ : Submodule ℤ E4) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hcov : ZLattice.covolume Λ ≤ 2)
    (hnorm_int : ∀ v ∈ Λ, ∃ n : ℕ, ‖v‖ ^ 2 = (n : ℝ))
    (hinner_int : ∀ u ∈ Λ, ∀ v ∈ Λ, ∃ z : ℤ, 2 * ⟪u, v⟫ = (z : ℝ)) :
    (∃ U : E4 ≃ₗᵢ[ℝ] E4, (Λ : Set E4) ⊆ U '' P4) ∨ Nonempty (UnitSimplexFamily Λ) := by
  by_cases h_unit : ∃ v ∈ Λ, ‖v‖ = 1
  · obtain ⟨r, w, s, hr1, hr4, hs_mem, hs_unit, hw_pos, hs_inner, hs_li, hunit_in_T⟩ :=
      exists_simple_unit_system Λ hinner_int h_unit
    have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hr_cases with rfl | rfl | rfl | rfl
    · -- Case r = 1: A₁
      obtain ⟨L_perp, hdisc, hlatt, hmin, hcov_eq⟩ :=
        covolume_split_orth Λ hnorm_int 1 3 rfl (by omega) s hs_mem hs_unit hs_li hunit_in_T
      letI : DiscreteTopology L_perp := hdisc
      letI : IsZLattice ℝ L_perp := hlatt
      have hdet1 : (Matrix.of (fun i k : Fin 1 => ⟪s i, s k⟫)).det = 1 := by
        rw [Matrix.det_fin_one, Matrix.of_apply, real_inner_self_eq_norm_sq, hs_unit 0, one_pow]
      have hmin' : ∀ v ∈ L_perp, v ≠ 0 → Real.sqrt (7 / 4) ≤ ‖v‖ := by
        intro v hv hv0
        have h74 : (2 : ℝ) - (1 : ℕ) / 4 = 7 / 4 := by norm_num
        have h := hmin v hv hv0
        rwa [h74] at h
      have hherm3 : (1 / Real.sqrt 2) * Real.sqrt (7 / 4) ^ 3 ≤ ZLattice.covolume L_perp :=
        hG.hermite_dim3 L_perp (Real.sqrt (7 / 4)) (by positivity) hmin'
      have hsqrt_eq : Real.sqrt (343 / 128) = (1 / Real.sqrt 2) * Real.sqrt (7 / 4) ^ 3 := by
        have hrhs_nonneg : 0 ≤ (1 / Real.sqrt 2) * Real.sqrt (7 / 4) ^ 3 := by positivity
        have hrhs_sq : ((1 / Real.sqrt 2) * Real.sqrt (7 / 4) ^ 3) ^ 2 = 343 / 128 := by
          have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have h74 : Real.sqrt (7 / 4) ^ 2 = 7 / 4 := Real.sq_sqrt (by norm_num)
          calc ((1 / Real.sqrt 2) * Real.sqrt (7 / 4) ^ 3) ^ 2
              = (1 / Real.sqrt 2 ^ 2) * (Real.sqrt (7 / 4) ^ 2) ^ 3 := by ring
            _ = (1 / 2) * (7 / 4) ^ 3 := by rw [h2, h74]
            _ = 343 / 128 := by norm_num
        rw [← hrhs_sq, Real.sqrt_sq hrhs_nonneg]
      have hcov_le : Real.sqrt (343 / 128) ≤ ZLattice.covolume Λ := by
        rw [hcov_eq, hdet1, Real.sqrt_one, one_mul, hsqrt_eq]
        exact hherm3
      refine Or.inr ⟨mkUnitSimplexFamily Λ s hs_mem hs_unit hs_li 1 1 (by omega) (by omega)
        (fun _ _ => 0)
        (fun c₁ c₂ t₁ t₂ _ => ⟨Subsingleton.elim c₁ c₂, Subsingleton.elim t₁ t₂⟩)
        (fun _ t₁ t₂ h => by exfalso; omega)
        (fun _ t₁ t₂ h => by exfalso; omega)
        (343 / 128) (by norm_num) hcov_le (by norm_num) (by norm_num)⟩
    · -- Case r = 2: A₁² or A₂
      obtain ⟨L_perp, hdisc, hlatt, hmin, hcov_eq⟩ :=
        covolume_split_orth Λ hnorm_int 2 2 rfl (by omega) s hs_mem hs_unit hs_li hunit_in_T
      letI : DiscreteTopology L_perp := hdisc
      letI : IsZLattice ℝ L_perp := hlatt
      have hmin' : ∀ v ∈ L_perp, v ≠ 0 → Real.sqrt (3 / 2) ≤ ‖v‖ := by
        intro v hv hv0
        have h32 : (2 : ℝ) - (2 : ℕ) / 4 = 3 / 2 := by norm_num
        have h := hmin v hv hv0
        rwa [h32] at h
      have hherm2 : 3 * Real.sqrt 3 / 4 ≤ ZLattice.covolume L_perp := by
        have hh := hG.hermite_dim2 L_perp (Real.sqrt (3 / 2)) (by positivity) hmin'
        have hsq : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
        rw [hsq] at hh
        linarith
      rcases hs_inner 0 1 (by decide) with h0 | hhalf
      · -- A₁²
        have hdet : (Matrix.of (fun i k : Fin 2 => ⟪s i, s k⟫)).det = 1 := by
          rw [det_gram2 s hs_unit, h0]
          norm_num
        have hsqrt_eq : Real.sqrt (27 / 16) = 3 * Real.sqrt 3 / 4 := by
          have hrhs_nonneg : 0 ≤ 3 * Real.sqrt 3 / 4 := by positivity
          have hrhs_sq : (3 * Real.sqrt 3 / 4) ^ 2 = 27 / 16 := by
            have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
            calc (3 * Real.sqrt 3 / 4) ^ 2 = (9 / 16) * Real.sqrt 3 ^ 2 := by ring
              _ = 27 / 16 := by rw [h3]; norm_num
          rw [← hrhs_sq, Real.sqrt_sq hrhs_nonneg]
        have hcov_le : Real.sqrt (27 / 16) ≤ ZLattice.covolume Λ := by
          rw [hcov_eq, hdet, Real.sqrt_one, one_mul, hsqrt_eq]
          exact hherm2
        refine Or.inr ⟨mkUnitSimplexFamily Λ s hs_mem hs_unit hs_li 1 2 (by omega) (by omega)
          (fun c _ => c)
          (fun c₁ c₂ t₁ t₂ h => ⟨h, Subsingleton.elim t₁ t₂⟩)
          (fun _ t₁ t₂ h => by exfalso; omega)
          (fun _ t₁ t₂ h => by exfalso; omega)
          (27 / 16) (by norm_num) hcov_le (by norm_num) (by norm_num)⟩
      · -- A₂
        have hdet : (Matrix.of (fun i k : Fin 2 => ⟪s i, s k⟫)).det = 3 / 4 := by
          rw [det_gram2 s hs_unit, hhalf]
          norm_num
        have hsqrt_eq : Real.sqrt (81 / 64) = Real.sqrt (3 / 4) * (3 * Real.sqrt 3 / 4) := by
          have hrhs_nonneg : 0 ≤ Real.sqrt (3 / 4) * (3 * Real.sqrt 3 / 4) := by positivity
          have hrhs_sq : (Real.sqrt (3 / 4) * (3 * Real.sqrt 3 / 4)) ^ 2 = 81 / 64 := by
            have h34 : Real.sqrt (3 / 4) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
            have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
            calc (Real.sqrt (3 / 4) * (3 * Real.sqrt 3 / 4)) ^ 2
                = Real.sqrt (3 / 4) ^ 2 * ((9 / 16) * Real.sqrt 3 ^ 2) := by ring
              _ = 81 / 64 := by rw [h34, h3]; norm_num
          rw [← hrhs_sq, Real.sqrt_sq hrhs_nonneg]
        have hcov_le : Real.sqrt (81 / 64) ≤ ZLattice.covolume Λ := by
          rw [hcov_eq, hdet, hsqrt_eq]
          exact mul_le_mul_of_nonneg_left hherm2 (Real.sqrt_nonneg _)
        refine Or.inr ⟨mkUnitSimplexFamily Λ s hs_mem hs_unit hs_li 2 1 (by omega) (by omega)
          (fun _ t => t)
          (fun c₁ c₂ t₁ t₂ h => ⟨Subsingleton.elim c₁ c₂, h⟩)
          (fun _ t₁ t₂ h => by
            have ht₁ : t₁ = 0 := Fin.ext (by omega)
            have ht₂ : t₂ = 1 := Fin.ext (by omega)
            rw [ht₁, ht₂]; exact hhalf)
          (fun _ t₁ t₂ h => by exfalso; omega)
          (81 / 64) (by norm_num) hcov_le (by norm_num) (by norm_num)⟩
    · -- Case r = 3: A₁³, A₂ A₁, or A₃
      obtain ⟨σ, hgraph3⟩ := classify_unit_graph3 s hs_unit hw_pos hs_inner
      let s' : Fin 3 → E4 := s ∘ σ
      have hs'_mem : ∀ i, s' i ∈ Λ := fun i => hs_mem (σ i)
      have hs'_unit : ∀ i, ‖s' i‖ = 1 := fun i => hs_unit (σ i)
      have hs'_li : LinearIndependent ℝ s' := hs_li.comp σ σ.injective
      have hrange' : Set.range s' = Set.range s := by
        ext x
        simp only [s', Function.comp_apply, Set.mem_range]
        exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
      have hunit_in_T' : ∀ u ∈ Λ, ‖u‖ = 1 → u ∈ Submodule.span ℤ (Set.range s') := by
        rw [hrange']
        exact hunit_in_T
      obtain ⟨L_perp, hdisc, hlatt, hmin, hcov_eq⟩ :=
        covolume_split_orth Λ hnorm_int 3 1 rfl (by omega) s' hs'_mem hs'_unit hs'_li hunit_in_T'
      letI : DiscreteTopology L_perp := hdisc
      letI : IsZLattice ℝ L_perp := hlatt
      have hcov_perp : Real.sqrt (5 / 4) ≤ ZLattice.covolume L_perp := by
        refine covolume_dim1_ge L_perp fun u hu hu0 => ?_
        have h54 : (2 : ℝ) - (3 : ℕ) / 4 = 5 / 4 := by norm_num
        have h := hmin u hu hu0
        rwa [h54] at h
      rcases hgraph3 with ⟨h01, h02, h12⟩ | ⟨h01, h02, h12⟩ | ⟨h01, h12, h02⟩
      · -- A₁³
        have hdet : (Matrix.of (fun i k : Fin 3 => ⟪s' i, s' k⟫)).det = 1 := by
          rw [det_gram3 s' hs'_unit, h01, h02, h12]
          norm_num
        have hcov_le : Real.sqrt (5 / 4) ≤ ZLattice.covolume Λ := by
          rw [hcov_eq, hdet, Real.sqrt_one, one_mul]
          exact hcov_perp
        refine Or.inr ⟨mkUnitSimplexFamily Λ s' hs'_mem hs'_unit hs'_li 1 3 (by omega) (by omega)
          (fun c _ => c)
          (fun c₁ c₂ t₁ t₂ h => ⟨h, Subsingleton.elim t₁ t₂⟩)
          (fun _ t₁ t₂ h => by exfalso; omega)
          (fun _ t₁ t₂ h => by exfalso; omega)
          (5 / 4) (by norm_num) hcov_le (by norm_num) (by norm_num)⟩
      · -- A₂ A₁
        have hdet : (Matrix.of (fun i k : Fin 3 => ⟪s' i, s' k⟫)).det = 3 / 4 := by
          rw [det_gram3 s' hs'_unit, h01, h02, h12]
          norm_num
        have hcov_le : Real.sqrt (15 / 16) ≤ ZLattice.covolume Λ := by
          have h15 : (15 / 16 : ℝ) = (3 / 4) * (5 / 4) := by norm_num
          rw [h15, Real.sqrt_mul (by norm_num), hcov_eq, hdet]
          exact mul_le_mul_of_nonneg_left hcov_perp (Real.sqrt_nonneg _)
        refine Or.inr ⟨mkUnitSimplexFamily Λ s' hs'_mem hs'_unit hs'_li 2 1 (by omega) (by omega)
          (fun _ t => ⟨t.1, by omega⟩)
          (fun c₁ c₂ t₁ t₂ h =>
            ⟨Subsingleton.elim c₁ c₂, Fin.ext (Fin.mk.inj h)⟩)
          (fun _ t₁ t₂ h => by
            have ht₁ : (⟨t₁.1, by omega⟩ : Fin 3) = 0 := Fin.ext (by change t₁.1 = 0; omega)
            have ht₂ : (⟨t₂.1, by omega⟩ : Fin 3) = 1 := Fin.ext (by change t₂.1 = 1; omega)
            rw [ht₁, ht₂]; exact h01)
          (fun _ t₁ t₂ h => by exfalso; omega)
          (15 / 16) (by norm_num) hcov_le (by norm_num) (by norm_num)⟩
      · -- A₃
        have hdet : (Matrix.of (fun i k : Fin 3 => ⟪s' i, s' k⟫)).det = 1 / 2 := by
          rw [det_gram3 s' hs'_unit, h01, h02, h12]
          norm_num
        have hcov_le : Real.sqrt (5 / 8) ≤ ZLattice.covolume Λ := by
          have h58 : (5 / 8 : ℝ) = (1 / 2) * (5 / 4) := by norm_num
          rw [h58, Real.sqrt_mul (by norm_num), hcov_eq, hdet]
          exact mul_le_mul_of_nonneg_left hcov_perp (Real.sqrt_nonneg _)
        refine Or.inr ⟨mkUnitSimplexFamily Λ s' hs'_mem hs'_unit hs'_li 3 1 (by omega) (by omega)
          (fun _ t => t)
          (fun c₁ c₂ t₁ t₂ h => ⟨Subsingleton.elim c₁ c₂, h⟩)
          (fun _ t₁ t₂ h => by
            fin_cases t₁ <;> fin_cases t₂ <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                Fin.val_zero, Fin.val_one, Fin.val_two] at h ⊢ <;>
              first | exact h01 | exact h12 | (exfalso; omega))
          (fun _ t₁ t₂ h => by
            fin_cases t₁ <;> fin_cases t₂ <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                Fin.val_zero, Fin.val_one, Fin.val_two] at h ⊢ <;>
              first | exact h02 | (exfalso; omega))
          (5 / 8) (by norm_num) hcov_le (by norm_num) (by norm_num)⟩
    · -- Case r = 4: A₁⁴, D₄/√2, A₂ A₁², A₂², A₃ A₁, or A₄
      obtain ⟨σ, hgraph4⟩ := classify_unit_graph4 s hs_unit hw_pos hs_inner
      let s' : Fin 4 → E4 := s ∘ σ
      have hs'_mem : ∀ i, s' i ∈ Λ := fun i => hs_mem (σ i)
      have hs'_unit : ∀ i, ‖s' i‖ = 1 := fun i => hs_unit (σ i)
      have hs'_li : LinearIndependent ℝ s' := hs_li.comp σ σ.injective
      have hrange' : Set.range s' = Set.range s := by
        ext x
        simp only [s', Function.comp_apply, Set.mem_range]
        exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
      have hunit_in_T' : ∀ u ∈ Λ, ‖u‖ = 1 → u ∈ Submodule.span ℤ (Set.range s') := by
        rw [hrange']
        exact hunit_in_T
      have hspan_top : Submodule.span ℝ (Set.range s') = ⊤ :=
        hs'_li.span_eq_top_of_card_eq_finrank
          (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
      have hspan_eq : Submodule.span ℤ (Set.range s') = Λ := by
        refine le_antisymm ?_ ?_
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact hs'_mem i
        · intro x hx
          exact primitivity_of_unit_span Λ hnorm_int (by omega) s' hs'_mem hs'_unit hunit_in_T'
            hx (by rw [hspan_top]; trivial)
      have hspan_sub : (Λ : Set E4) ⊆ (Submodule.span ℤ (Set.range s') : Set E4) := by
        rw [hspan_eq]
      have hcov4 :
          ZLattice.covolume Λ = Real.sqrt ((Matrix.of (fun i k : Fin 4 => ⟪s' i, s' k⟫)).det) :=
        covolume_eq_sqrt_gram_det_fin4 Λ s' hs'_mem hs'_li hspan_eq
      rcases hgraph4 with
          horth_all |
          ⟨h01, h02, h03, h12, h13, h23⟩ |
          ⟨h01, h02, h03, h12, h13, h23⟩ |
          ⟨h01, h23, h02, h03, h12, h13⟩ |
          ⟨h01, h12, h02, h03, h13, h23⟩ |
          ⟨h01, h12, h23, h02, h03, h13⟩
      · -- A₁⁴ -> P4
        exact Or.inl (case_A1_4_in_P4 Λ s' hs'_li hs'_unit horth_all hspan_sub)
      · -- D₄ / √2 star -> P4
        exact Or.inl
          (case_D4_star_in_P4 Λ s' hs'_li hs'_unit h01 h02 h03 h12 h13 h23 hspan_sub)
      · -- A₂ A₁²
        have hdet : (Matrix.of (fun i k : Fin 4 => ⟪s' i, s' k⟫)).det = 3 / 4 := by
          rw [det_gram4_of_first_edge s' hs'_unit h01 h02 h03, h12, h13, h23]
          norm_num
        have hcov_le : Real.sqrt (3 / 4) ≤ ZLattice.covolume Λ := by
          rw [hcov4, hdet]
        refine Or.inr ⟨mkUnitSimplexFamily Λ s' hs'_mem hs'_unit hs'_li 2 1 (by omega) (by omega)
          (fun _ t => ⟨t.1, by omega⟩)
          (fun c₁ c₂ t₁ t₂ h =>
            ⟨Subsingleton.elim c₁ c₂, Fin.ext (Fin.mk.inj h)⟩)
          (fun _ t₁ t₂ h => by
            have ht₁ : (⟨t₁.1, by omega⟩ : Fin 4) = 0 := Fin.ext (by change t₁.1 = 0; omega)
            have ht₂ : (⟨t₂.1, by omega⟩ : Fin 4) = 1 := Fin.ext (by change t₂.1 = 1; omega)
            rw [ht₁, ht₂]; exact h01)
          (fun _ t₁ t₂ h => by exfalso; omega)
          (3 / 4) (by norm_num) hcov_le (by norm_num) (by norm_num)⟩
      · -- A₂²
        have hdet : (Matrix.of (fun i k : Fin 4 => ⟪s' i, s' k⟫)).det = 9 / 16 := by
          rw [det_gram4_of_first_edge s' hs'_unit h01 h02 h03, h12, h13, h23]
          norm_num
        have hcov_le : Real.sqrt (9 / 16) ≤ ZLattice.covolume Λ := by
          rw [hcov4, hdet]
        refine Or.inr ⟨mkUnitSimplexFamily Λ s' hs'_mem hs'_unit hs'_li 2 2 (by omega) (by omega)
          (fun c t => ⟨2 * c.1 + t.1, by omega⟩)
          (fun c₁ c₂ t₁ t₂ h => by
            have hv : 2 * c₁.1 + t₁.1 = 2 * c₂.1 + t₂.1 := congrArg Fin.val h
            exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩)
          (fun c t₁ t₂ h => by
            fin_cases c <;> fin_cases t₁ <;> fin_cases t₂ <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h ⊢ <;>
              first | (exfalso; simp at h) | exact h01 | exact h23)
          (fun _ t₁ t₂ h => by exfalso; omega)
          (9 / 16) (by norm_num) hcov_le (by norm_num) (by norm_num)⟩
      · -- A₃ A₁
        have hdet : (Matrix.of (fun i k : Fin 4 => ⟪s' i, s' k⟫)).det = 1 / 2 := by
          rw [det_gram4_of_first_edge s' hs'_unit h01 h02 h03, h12, h13, h23]
          norm_num
        have hcov_le : Real.sqrt (1 / 2) ≤ ZLattice.covolume Λ := by
          rw [hcov4, hdet]
        refine Or.inr ⟨mkUnitSimplexFamily Λ s' hs'_mem hs'_unit hs'_li 3 1 (by omega) (by omega)
          (fun _ t => ⟨t.1, by omega⟩)
          (fun c₁ c₂ t₁ t₂ h =>
            ⟨Subsingleton.elim c₁ c₂, Fin.ext (Fin.mk.inj h)⟩)
          (fun _ t₁ t₂ h => by
            fin_cases t₁ <;> fin_cases t₂ <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                Fin.val_zero, Fin.val_one, Fin.val_two] at h ⊢ <;>
              first | exact h01 | exact h12 | (exfalso; omega))
          (fun _ t₁ t₂ h => by
            fin_cases t₁ <;> fin_cases t₂ <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                Fin.val_zero, Fin.val_one, Fin.val_two] at h ⊢ <;>
              first | exact h02 | (exfalso; omega))
          (1 / 2) (by norm_num) hcov_le (by norm_num) (by norm_num)⟩
      · -- A₄
        have hdet : (Matrix.of (fun i k : Fin 4 => ⟪s' i, s' k⟫)).det = 5 / 16 := by
          rw [det_gram4_of_first_edge s' hs'_unit h01 h02 h03, h12, h13, h23]
          norm_num
        have hcov_le : Real.sqrt (5 / 16) ≤ ZLattice.covolume Λ := by
          rw [hcov4, hdet]
        refine Or.inr ⟨mkUnitSimplexFamily Λ s' hs'_mem hs'_unit hs'_li 4 1 (by omega) (by omega)
          (fun _ t => t)
          (fun c₁ c₂ t₁ t₂ h => ⟨Subsingleton.elim c₁ c₂, h⟩)
          (fun _ t₁ t₂ h => by
            fin_cases t₁ <;> fin_cases t₂ <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                Fin.val_zero, Fin.val_one, Fin.val_two] at h ⊢ <;>
              first | exact h01 | exact h12 | exact h23 | (exfalso; omega))
          (fun _ t₁ t₂ h => by
            fin_cases t₁ <;> fin_cases t₂ <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                Fin.val_zero, Fin.val_one, Fin.val_two] at h ⊢ <;>
              first | exact h02 | exact h03 | exact h13 | (exfalso; omega))
          (5 / 16) (by norm_num) hcov_le (by norm_num) (by norm_num)⟩
  · -- Case 0: No unit vectors in Λ -> Hermite 4D D₄ uniqueness -> D4 ⊆ P4
    have hmin_sqrt2 : ∀ v ∈ Λ, v ≠ 0 → Real.sqrt 2 ≤ ‖v‖ := by
      intro v hv hv0
      have hv1 : ‖v‖ ≠ 1 := fun h1 => h_unit ⟨v, hv, h1⟩
      have hge2 : 2 ≤ ‖v‖ ^ 2 := norm_sq_ge_two_of_ne_zero_ne_one hnorm_int hv hv0 hv1
      calc Real.sqrt 2 ≤ Real.sqrt (‖v‖ ^ 2) := Real.sqrt_le_sqrt hge2
        _ = ‖v‖ := Real.sqrt_sq (norm_nonneg v)
    obtain ⟨U, hU⟩ := hG.hermite_dim4_eq Λ hmin_sqrt2 hcov
    refine Or.inl ⟨U, ?_⟩
    rw [hU]
    exact Set.image_mono D4_subset_P4

end IntegralSquaredDist
