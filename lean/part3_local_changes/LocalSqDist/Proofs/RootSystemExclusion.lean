-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalSqDist.Defs
public import LocalSqDist.Witnesses
public import LocalSqDist.Proofs.Interfaces
public import LocalSqDist.Proofs.SecondCovolume

@[expose] public section

/-!
# §4 Root-System Exclusion and Reduction to `U '' P₄`

Proves that any full discrete lattice `L ⊂ ℝ⁴` with integral squared norms supporting a
stationary lattice array satisfying `(2)` (`9C + 2U ≤ 1.8`) and `(5)` must be contained in
an orthogonal copy of the dual checkerboard lattice `P₄ = D₄*`:
1. If `L` contains a unit vector, `InputAK` either places `L ⊆ U '' P₄` or gives one of the
   10 rows `(k, m, V_*)` of `akTable` with `m` unit simplices of size `k` whose directed
   nonzero differences are pairwise distinct unit vectors of `L`. Summing `b(b-1) ≥ 2(b-1)`
   over the `m` simplices gives `mk C + U ≥ 2m(k - 2/V_*)`, which multiplied by
   `min(2, 9/(mk))` strictly exceeds `1.8` on every row, contradicting `9C + 2U ≤ 1.8`.
2. If `L` has no unit vector, integral squared norms force minimum length `≥ √2`, and
   `n₀(n₀-1) ≥ 2(n₀-1)` gives `p C ≥ 2(p - 1)`. Since `C ≤ 1/5`, `p ≤ 10/9` and
   `V = p/q ≤ 20/9 < √5`, so `sec4_second_covolume_lemma_proof` yields an orthogonal copy
   of `D₄ ⊆ P₄`.
-/

namespace LocalSqDist

open Filter MeasureTheory Topology

/-- For any natural number `b`, `b(b - 1) ≥ 2(b - 1)` in `ℝ`. -/
private theorem nat_mul_sub_one_ge_two_mul_sub_one (b : ℕ) :
    2 * ((b : ℝ) - 1) ≤ (b : ℝ) * ((b : ℝ) - 1) := by
  rcases b with _ | _ | k
  · norm_num
  · norm_num
  · push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Numeric check for all 10 rows of `akTable`: `min(2, 9/(mk)) * 2m(k - 2/V_*) > 1.8`. -/
theorem akTable_row_exceeds_boost (row : AKTableRow) (hrow : row ∈ akTable) :
    (18 / 10 : ℝ) <
      min (2 : ℝ) (9 / ((row.m : ℝ) * (row.k : ℝ))) *
        (2 * (row.m : ℝ) * ((row.k : ℝ) - 2 / row.Vstar)) ∧
    0 < row.Vstar ∧ 0 < row.m ∧ 0 < row.k := by
  simp only [akTable, List.mem_cons, List.not_mem_nil, or_false] at hrow
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq10_pos : (0 : ℝ) < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hsq15_pos : (0 : ℝ) < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq10_sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hsq15_sq : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- Row 1: A₁ (k=2, m=1, V_* = (7/4)^(3/2) / √2 ≈ 1.637)
    have hVpos : 0 < (7 / 4 : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt 2 := by positivity
    refine ⟨?_, hVpos, by decide, by decide⟩
    have hmin : min (2 : ℝ) (9 / ((1 : ℝ) * (2 : ℝ))) = 2 := by norm_num
    simp only [Nat.cast_one, Nat.cast_ofNat, hmin]
    -- Need 1.8 < 4 * (2 - 2 / V_*), i.e., 2 / V_* < 1.55, i.e., V_* > 40/31 ≈ 1.2903.
    -- Actually V_*^2 = (7/4)^3 / 2 = 343 / 128 > 2 > (40/31)^2 = 1600/961.
    have hVsq : ((7 / 4 : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt 2) ^ 2 = 343 / 128 := by
      rw [div_pow, hsq2_sq, ← Real.rpow_natCast ((7 / 4 : ℝ) ^ (3 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7 / 4)]
      norm_num
    have hVgt : (13 / 10 : ℝ) < (7 / 4 : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt 2 := by
      nlinarith
    have hdiv : 2 / ((7 / 4 : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt 2) < 2 / (13 / 10) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hVgt
    linarith
  · -- Row 2: A₁² (k=2, m=2, V_* = 3√3/4)
    have hVpos : 0 < 3 * Real.sqrt 3 / 4 := by positivity
    refine ⟨?_, hVpos, by decide, by decide⟩
    have hmin : min (2 : ℝ) (9 / ((2 : ℝ) * (2 : ℝ))) = 2 := by norm_num
    simp only [Nat.cast_ofNat, hmin]
    have hVgt : (12 / 10 : ℝ) < 3 * Real.sqrt 3 / 4 := by nlinarith
    have hdiv : 2 / (3 * Real.sqrt 3 / 4) < 2 / (12 / 10) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hVgt
    linarith
  · -- Row 3: A₂ (k=3, m=1, V_* = 9/8)
    refine ⟨?_, by norm_num, by decide, by decide⟩
    norm_num
  · -- Row 4: A₁³ (k=2, m=3, V_* = √5/2)
    have hVpos : 0 < Real.sqrt 5 / 2 := by positivity
    refine ⟨?_, hVpos, by decide, by decide⟩
    have hmin : min (2 : ℝ) (9 / ((3 : ℝ) * (2 : ℝ))) = 3 / 2 := by norm_num
    simp only [Nat.cast_ofNat, hmin]
    have hsq5_gt : (223 / 100 : ℝ) < Real.sqrt 5 := by nlinarith
    have hdiv : 2 / (Real.sqrt 5 / 2) < 2 / (223 / 200) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    linarith
  · -- Row 5: A₂ A₁ (k=3, m=1, V_* = √15/4)
    have hVpos : 0 < Real.sqrt 15 / 4 := by positivity
    refine ⟨?_, hVpos, by decide, by decide⟩
    have hmin : min (2 : ℝ) (9 / ((1 : ℝ) * (3 : ℝ))) = 2 := by norm_num
    simp only [Nat.cast_one, Nat.cast_ofNat, hmin]
    have hsq15_gt : (38 / 10 : ℝ) < Real.sqrt 15 := by nlinarith
    have hdiv : 2 / (Real.sqrt 15 / 4) < 2 / (38 / 40) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    linarith
  · -- Row 6: A₃ (k=4, m=1, V_* = √10/4)
    have hVpos : 0 < Real.sqrt 10 / 4 := by positivity
    refine ⟨?_, hVpos, by decide, by decide⟩
    have hmin : min (2 : ℝ) (9 / ((1 : ℝ) * (4 : ℝ))) = 2 := by norm_num
    simp only [Nat.cast_one, Nat.cast_ofNat, hmin]
    have hsq10_gt : (31 / 10 : ℝ) < Real.sqrt 10 := by nlinarith
    have hdiv : 2 / (Real.sqrt 10 / 4) < 2 / (31 / 40) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    linarith
  · -- Row 7: A₂ A₁² (k=3, m=1, V_* = √3/2)
    have hVpos : 0 < Real.sqrt 3 / 2 := by positivity
    refine ⟨?_, hVpos, by decide, by decide⟩
    have hmin : min (2 : ℝ) (9 / ((1 : ℝ) * (3 : ℝ))) = 2 := by norm_num
    simp only [Nat.cast_one, Nat.cast_ofNat, hmin]
    have hsq3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by nlinarith
    have hdiv : 2 / (Real.sqrt 3 / 2) < 2 / (17 / 20) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    linarith
  · -- Row 8: A₂² (k=3, m=2, V_* = 3/4)
    refine ⟨?_, by norm_num, by decide, by decide⟩
    norm_num
  · -- Row 9: A₃ A₁ (k=4, m=1, V_* = 1/√2)
    have hVpos : 0 < 1 / Real.sqrt 2 := by positivity
    refine ⟨?_, hVpos, by decide, by decide⟩
    have hmin : min (2 : ℝ) (9 / ((1 : ℝ) * (4 : ℝ))) = 2 := by norm_num
    simp only [Nat.cast_one, Nat.cast_ofNat, hmin]
    have hsq2_lt : Real.sqrt 2 < (142 / 100 : ℝ) := by nlinarith
    have hdiv : 2 / (1 / Real.sqrt 2) = 2 * Real.sqrt 2 := by field_simp
    rw [hdiv]
    linarith
  · -- Row 10: A₄ (k=5, m=1, V_* = √5/4)
    have hVpos : 0 < Real.sqrt 5 / 4 := by positivity
    refine ⟨?_, hVpos, by decide, by decide⟩
    have hmin : min (2 : ℝ) (9 / ((1 : ℝ) * (5 : ℝ))) = 9 / 5 := by norm_num
    simp only [Nat.cast_one, Nat.cast_ofNat, hmin]
    have hsq5_gt : (223 / 100 : ℝ) < Real.sqrt 5 := by nlinarith
    have hdiv : 2 / (Real.sqrt 5 / 4) < 2 / (223 / 400) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    linarith

/-- Helper: finite sums of integrable functions are integrable, and integral distributes over sum. -/
private theorem integrable_and_integral_finset_sum {ι : Type*} (s : Finset ι)
    {μ : Measure CountingConfig} {f : ι → CountingConfig → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun X => ∑ i ∈ s, f i X) μ ∧
    ∫ X, (∑ i ∈ s, f i X) ∂μ = ∑ i ∈ s, ∫ X, f i X ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun X => ∑ i ∈ insert a s, f i X) = fun X => f a X + ∑ i ∈ s, f i X := by
      funext X; exact Finset.sum_insert ha
    rw [heq]
    refine ⟨hfa.add hfs.1, ?_⟩
    rw [integral_add hfa hfs.1, hfs.2, Finset.sum_insert ha]

/-- Helper: integrability of `n(x)` and `n(x) * n(y)` from `StationaryLatticeData`. -/
private theorem integrable_n_and_mul
    {L : Submodule ℤ E4} [DiscreteTopology L] [IsZLattice ℝ L]
    {μ : Measure CountingConfig} {a q C U A_ka : ℝ}
    (d : StationaryLatticeData L μ a q C U A_ka)
    {x y : E4} (hx : x ∈ L) (hy : y ∈ L) :
    Integrable (fun X : CountingConfig => (X.mult (d.shift X + x) : ℝ)) μ ∧
    Integrable (fun X : CountingConfig =>
      (X.mult (d.shift X + x) : ℝ) * (X.mult (d.shift X + y) : ℝ)) μ := by
  have h1 : Integrable (fun X : CountingConfig => (X.mult (d.shift X + x) : ℝ)) μ := by
    refine (d.integrable_sq_n x hx).mono' (d.measurable_n x).aestronglyMeasurable ?_
    filter_upwards with X
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hn : (X.mult (d.shift X + x) : ℝ) ≤ ((X.mult (d.shift X + x) : ℝ)) ^ 2 := by
      rcases X.mult (d.shift X + x) with _ | m
      · norm_num
      · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    exact hn
  have h2 : Integrable (fun X : CountingConfig =>
      (X.mult (d.shift X + x) : ℝ) * (X.mult (d.shift X + y) : ℝ)) μ := by
    have hdom := ((d.integrable_sq_n x hx).add (d.integrable_sq_n y hy)).const_mul (1 / 2 : ℝ)
    refine hdom.mono' ((d.measurable_n x).mul (d.measurable_n y)).aestronglyMeasurable ?_
    filter_upwards with X
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    change (X.mult (d.shift X + x) : ℝ) * (X.mult (d.shift X + y) : ℝ) ≤
      1 / 2 * (((X.mult (d.shift X + x) : ℝ)) ^ 2 + ((X.mult (d.shift X + y) : ℝ)) ^ 2)
    have hsq : 0 ≤ ((X.mult (d.shift X + x) : ℝ) - (X.mult (d.shift X + y) : ℝ)) ^ 2 :=
      sq_nonneg _
    nlinarith
  exact ⟨h1, h2⟩

/-- Discreteness of `L` implies `{v : E4 // v ∈ L ∧ ‖v‖ = 1}` is finite. -/
private theorem finite_unit_vectors (L : Submodule ℤ E4) [DiscreteTopology L] :
    ({v : E4 | v ∈ L ∧ ‖v‖ = 1}).Finite := by
  have hcl : IsClosed (L : Set E4) := L.toAddSubgroup.isClosed_of_discreteTopology
  have hemb : Topology.IsClosedEmbedding (Subtype.val : L → E4) :=
    hcl.isClosedEmbedding_subtypeVal
  have hcomp_pre : IsCompact ((Subtype.val : L → E4) ⁻¹' Metric.closedBall (0 : E4) 1) :=
    hemb.isCompact_preimage (isCompact_closedBall 0 1)
  have hfin_pre : ((Subtype.val : L → E4) ⁻¹' Metric.closedBall (0 : E4) 1).Finite :=
    hcomp_pre.finite_of_discrete
  refine (hfin_pre.image Subtype.val).subset fun v hv => ?_
  refine ⟨⟨v, hv.1⟩, ?_, rfl⟩
  change v ∈ Metric.closedBall (0 : E4) 1
  rw [Metric.mem_closedBall, dist_zero_right, hv.2]

/-- §4 Root-system exclusion: every full discrete lattice `L ⊂ ℝ⁴` with integral squared norms
supporting a stationary lattice array satisfying `(2)` and `(5)` is contained in an orthogonal
copy of `P₄ = D₄*`. -/
theorem root_system_exclusion_proof
    (hG : InputG) (hAK : InputAK)
    (L : Submodule ℤ E4) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : HasIntegralSqNorms L)
    {μ : Measure CountingConfig} {a q C U A_ka : ℝ}
    (d : StationaryLatticeData L μ a q C U A_ka) :
    ∃ U_orth : E4 ≃ₗᵢ[ℝ] E4, (L : Set E4) ⊆ U_orth '' P4 := by
  have : IsProbabilityMeasure μ := d.hprob
  have hcov_pos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  set p : ℝ := q * ZLattice.covolume L
  have hp_pos : 0 < p := mul_pos (by linarith [d.hq]) hcov_pos
  by_cases hunit : ∃ u ∈ L, ‖u‖ = 1
  · -- Case 1: L contains a unit vector. Apply InputAK.
    rcases hAK.unit_vector_classification L hint hunit with hP4 | hrow_ex
    · exact hP4
    · exfalso
      obtain ⟨row, hrow, hVle, s, hsL, hsdist, hsuniq⟩ := hrow_ex
      obtain ⟨hnum, hVpos, hmpos, hkpos⟩ := akTable_row_exceeds_boost row hrow
      -- Integrability of n(0) and n(0)*(n(0)-1)
      have h0int := integrable_n_and_mul d L.zero_mem L.zero_mem
      -- For each r : Fin row.m, sum b_r(b_r - 1) ≥ 2(b_r - 1)
      have hsimplex : ∀ r : Fin row.m,
          2 * ((row.k : ℝ) * p - 1) ≤
            (row.k : ℝ) * (p * C) +
            ∑ i : Fin row.k, ∑ j : Fin row.k,
              if i ≠ j then
                ∫ X, (X.mult (d.shift X) : ℝ) * (X.mult (d.shift X + (s r j - s r i)) : ℝ) ∂μ
              else 0 := by
        intro r
        let B : CountingConfig → ℕ := fun X => ∑ i : Fin row.k, X.mult (d.shift X + s r i)
        have hB_pt : ∀ X : CountingConfig,
            2 * ((B X : ℝ) - 1) ≤ (B X : ℝ) * ((B X : ℝ) - 1) :=
          fun X => nat_mul_sub_one_ge_two_mul_sub_one (B X)
        have hB_exp : ∀ X : CountingConfig,
            (B X : ℝ) * ((B X : ℝ) - 1) =
              (∑ i : Fin row.k,
                (X.mult (d.shift X + s r i) : ℝ) * ((X.mult (d.shift X + s r i) : ℝ) - 1)) +
              ∑ i : Fin row.k, ∑ j : Fin row.k,
                if i ≠ j then
                  (X.mult (d.shift X + s r i) : ℝ) * (X.mult (d.shift X + s r j) : ℝ)
                else 0 := by
          intro X
          have hBcast : (B X : ℝ) = ∑ i : Fin row.k, (X.mult (d.shift X + s r i) : ℝ) := by
            simp [B]
          rw [hBcast, mul_sub_one, Finset.sum_mul]
          have hsplit : ∀ i : Fin row.k,
              (X.mult (d.shift X + s r i) : ℝ) * (∑ j : Fin row.k, (X.mult (d.shift X + s r j) : ℝ)) =
                (X.mult (d.shift X + s r i) : ℝ) * (X.mult (d.shift X + s r i) : ℝ) +
                ∑ j : Fin row.k,
                  if i ≠ j then
                    (X.mult (d.shift X + s r i) : ℝ) * (X.mult (d.shift X + s r j) : ℝ)
                  else 0 := by
            intro i
            rw [Finset.mul_sum]
            have := Finset.add_sum_erase Finset.univ
              (fun j : Fin row.k => (X.mult (d.shift X + s r i) : ℝ) * (X.mult (d.shift X + s r j) : ℝ))
              (Finset.mem_univ i)
            rw [← this]
            congr 1
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun j _ => rfl
            ext j
            simp [eq_comm]
          simp_rw [hsplit]
          rw [Finset.sum_add_distrib, add_sub_right_comm, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by ring
        have hBint_sum := integrable_and_integral_finset_sum Finset.univ
          (f := fun i : Fin row.k => fun X : CountingConfig => (X.mult (d.shift X + s r i) : ℝ))
          (fun i _ => (integrable_n_and_mul d (hsL r i) (hsL r i)).1)
        have hBint : Integrable (fun X : CountingConfig => (B X : ℝ)) μ := by
          have : (fun X : CountingConfig => (B X : ℝ)) =
              fun X => ∑ i : Fin row.k, (X.mult (d.shift X + s r i) : ℝ) := by
            funext X; simp [B]
          rw [this]
          exact hBint_sum.1
        have hint_lhs : Integrable (fun X : CountingConfig => 2 * ((B X : ℝ) - 1)) μ :=
          (hBint.sub (integrable_const 1)).const_mul 2
        have hint_diag : ∀ i : Fin row.k,
            Integrable (fun X : CountingConfig =>
              (X.mult (d.shift X + s r i) : ℝ) * ((X.mult (d.shift X + s r i) : ℝ) - 1)) μ := by
          intro i
          have hi := integrable_n_and_mul d (hsL r i) (hsL r i)
          have : (fun X : CountingConfig =>
              (X.mult (d.shift X + s r i) : ℝ) * ((X.mult (d.shift X + s r i) : ℝ) - 1)) =
              fun X : CountingConfig =>
                (X.mult (d.shift X + s r i) : ℝ) * (X.mult (d.shift X + s r i) : ℝ) -
                (X.mult (d.shift X + s r i) : ℝ) := by
            funext X; ring
          rw [this]
          exact hi.2.sub hi.1
        have hint_off : ∀ i j : Fin row.k,
            Integrable (fun X : CountingConfig =>
              if i ≠ j then (X.mult (d.shift X + s r i) : ℝ) * (X.mult (d.shift X + s r j) : ℝ)
              else 0) μ := by
          intro i j
          by_cases hij : i = j
          · subst hij
            simp
          · simp only [ne_eq, hij, not_false_eq_true, ite_true]
            exact (integrable_n_and_mul d (hsL r i) (hsL r j)).2
        have hdiag_sum := integrable_and_integral_finset_sum Finset.univ
          (f := fun i : Fin row.k => fun X : CountingConfig =>
            (X.mult (d.shift X + s r i) : ℝ) * ((X.mult (d.shift X + s r i) : ℝ) - 1))
          (fun i _ => hint_diag i)
        have hoff_inner : ∀ i : Fin row.k,
            Integrable (fun X : CountingConfig => ∑ j : Fin row.k,
              if i ≠ j then (X.mult (d.shift X + s r i) : ℝ) * (X.mult (d.shift X + s r j) : ℝ)
              else 0) μ ∧
            ∫ X, (∑ j : Fin row.k,
              if i ≠ j then (X.mult (d.shift X + s r i) : ℝ) * (X.mult (d.shift X + s r j) : ℝ)
              else 0) ∂μ =
            ∑ j : Fin row.k, ∫ X,
              (if i ≠ j then (X.mult (d.shift X + s r i) : ℝ) * (X.mult (d.shift X + s r j) : ℝ)
              else 0) ∂μ :=
          fun i => integrable_and_integral_finset_sum Finset.univ (fun j _ => hint_off i j)
        have hoff_sum := integrable_and_integral_finset_sum Finset.univ
          (f := fun i : Fin row.k => fun X : CountingConfig => ∑ j : Fin row.k,
            if i ≠ j then (X.mult (d.shift X + s r i) : ℝ) * (X.mult (d.shift X + s r j) : ℝ)
            else 0)
          (fun i _ => (hoff_inner i).1)
        have hint_rhs : Integrable (fun X : CountingConfig => (B X : ℝ) * ((B X : ℝ) - 1)) μ := by
          simp_rw [hB_exp]
          exact hdiag_sum.1.add hoff_sum.1
        have hle := integral_mono hint_lhs hint_rhs hB_pt
        -- Evaluate LHS integral
        have hlhs : ∫ X, 2 * ((B X : ℝ) - 1) ∂μ = 2 * ((row.k : ℝ) * p - 1) := by
          rw [integral_const_mul]
          rw [integral_sub hBint (integrable_const 1), integral_const, probReal_univ, one_smul]
          have hBmean : ∫ X, (B X : ℝ) ∂μ = (row.k : ℝ) * p := by
            have : (fun X : CountingConfig => (B X : ℝ)) =
                fun X => ∑ i : Fin row.k, (X.mult (d.shift X + s r i) : ℝ) := by
              funext X; simp [B]
            rw [this, hBint_sum.2]
            calc ∑ i : Fin row.k, ∫ X, (X.mult (d.shift X + s r i) : ℝ) ∂μ
                = ∑ _i : Fin row.k, p := Finset.sum_congr rfl fun i _ => d.mean_eq _ (hsL r i)
              _ = (row.k : ℝ) * p := by simp [nsmul_eq_mul]
          rw [hBmean]
        -- Evaluate RHS integral
        have hrhs : ∫ X, (B X : ℝ) * ((B X : ℝ) - 1) ∂μ =
            (row.k : ℝ) * (p * C) +
            ∑ i : Fin row.k, ∑ j : Fin row.k,
              if i ≠ j then
                ∫ X, (X.mult (d.shift X) : ℝ) * (X.mult (d.shift X + (s r j - s r i)) : ℝ) ∂μ
              else 0 := by
          simp_rw [hB_exp]
          rw [integral_add hdiag_sum.1 hoff_sum.1]
          congr 1
          · rw [hdiag_sum.2]
            calc ∑ i : Fin row.k,
                  ∫ X, (X.mult (d.shift X + s r i) : ℝ) * ((X.mult (d.shift X + s r i) : ℝ) - 1) ∂μ
                = ∑ _i : Fin row.k, (p * C) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have hi := integrable_n_and_mul d (hsL r i) (hsL r i)
                  have hsub : ∫ X, (X.mult (d.shift X + s r i) : ℝ) * ((X.mult (d.shift X + s r i) : ℝ) - 1) ∂μ =
                      (∫ X, (X.mult (d.shift X + s r i) : ℝ) * (X.mult (d.shift X + s r i) : ℝ) ∂μ) -
                      (∫ X, (X.mult (d.shift X + s r i) : ℝ) ∂μ) := by
                    have : (fun X : CountingConfig => (X.mult (d.shift X + s r i) : ℝ) * ((X.mult (d.shift X + s r i) : ℝ) - 1)) =
                        fun X : CountingConfig => (X.mult (d.shift X + s r i) : ℝ) * (X.mult (d.shift X + s r i) : ℝ) -
                          (X.mult (d.shift X + s r i) : ℝ) := by funext X; ring
                    rw [this, integral_sub hi.2 hi.1]
                  have hsq_eq := d.pair_stationary (s r i) (hsL r i) 0 L.zero_mem
                  simp only [add_zero] at hsq_eq
                  have h0sub : ∫ X, (X.mult (d.shift X) : ℝ) * ((X.mult (d.shift X) : ℝ) - 1) ∂μ =
                      (∫ X, (X.mult (d.shift X) : ℝ) * (X.mult (d.shift X) : ℝ) ∂μ) -
                      (∫ X, (X.mult (d.shift X) : ℝ) ∂μ) := by
                    have : (fun X : CountingConfig => (X.mult (d.shift X) : ℝ) * ((X.mult (d.shift X) : ℝ) - 1)) =
                        fun X : CountingConfig => (X.mult (d.shift X) : ℝ) * (X.mult (d.shift X) : ℝ) -
                          (X.mult (d.shift X) : ℝ) := by funext X; ring
                    rw [this]
                    have h00 : Integrable (fun X : CountingConfig => (X.mult (d.shift X) : ℝ)) μ := by
                      simpa [add_zero] using h0int.1
                    have h002 : Integrable (fun X : CountingConfig => (X.mult (d.shift X) : ℝ) * (X.mult (d.shift X) : ℝ)) μ := by
                      simpa [add_zero] using h0int.2
                    exact integral_sub h002 h00
                  have hm_eq : ∫ X, (X.mult (d.shift X + s r i) : ℝ) ∂μ =
                      ∫ X, (X.mult (d.shift X) : ℝ) ∂μ := by
                    rw [d.mean_eq _ (hsL r i)]
                    simpa [add_zero] using (d.mean_eq 0 L.zero_mem).symm
                  rw [hsub, hsq_eq, hm_eq, ← h0sub, d.eq_C]
              _ = (row.k : ℝ) * (p * C) := by simp [nsmul_eq_mul]
          · rw [hoff_sum.2]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [(hoff_inner i).2]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hij : i = j
            · subst hij
              simp
            · simp only [ne_eq, hij, not_false_eq_true, ite_true]
              have hst := d.pair_stationary (s r i) (hsL r i) (s r j - s r i)
                (L.sub_mem (hsL r j) (hsL r i))
              have hadd : s r i + (s r j - s r i) = s r j := add_sub_cancel _ _
              rw [hadd] at hst
              have hcomm1 : (fun X : CountingConfig => (X.mult (d.shift X + s r i) : ℝ) * (X.mult (d.shift X + s r j) : ℝ)) =
                  fun X : CountingConfig => (X.mult (d.shift X + s r j) : ℝ) * (X.mult (d.shift X + s r i) : ℝ) := by
                funext X; ring
              have hcomm2 : (fun X : CountingConfig => (X.mult (d.shift X) : ℝ) * (X.mult (d.shift X + (s r j - s r i)) : ℝ)) =
                  fun X : CountingConfig => (X.mult (d.shift X + (s r j - s r i)) : ℝ) * (X.mult (d.shift X) : ℝ) := by
                funext X; ring
              rw [hcomm1, hcomm2, hst]
        linarith
      -- Sum hsimplex over r : Fin row.m and bound off-diagonal sum by p * U
      have hsum_all := Finset.sum_le_sum (s := Finset.univ) fun r (_ : r ∈ Finset.univ) => hsimplex r
      rw [Finset.sum_add_distrib] at hsum_all
      have hfinU : ({v : E4 | v ∈ L ∧ ‖v‖ = 1}).Finite := finite_unit_vectors L
      have : Finite {v : E4 // v ∈ L ∧ ‖v‖ = 1} := hfinU.to_subtype
      let _ : Fintype {v : E4 // v ∈ L ∧ ‖v‖ = 1} := Fintype.ofFinite _
      let idxSet : Finset (Fin row.m × Fin row.k × Fin row.k) :=
        Finset.univ.filter fun t => t.2.1 ≠ t.2.2
      let diffMap : Fin row.m × Fin row.k × Fin row.k → {v : E4 // v ∈ L ∧ ‖v‖ = 1} :=
        fun t =>
          if h : t.2.1 ≠ t.2.2 then
            ⟨s t.1 t.2.2 - s t.1 t.2.1, L.sub_mem (hsL t.1 t.2.2) (hsL t.1 t.2.1),
              hsdist t.1 t.2.2 t.2.1 h.symm⟩
          else
            ⟨hunit.choose, hunit.choose_spec.1, hunit.choose_spec.2⟩
      have hinj : Set.InjOn diffMap (idxSet : Set _) := by
        intro t₁ ht₁ t₂ ht₂ heq
        have h1 : t₁.2.1 ≠ t₁.2.2 := (Finset.mem_filter.mp ht₁).2
        have h2 : t₂.2.1 ≠ t₂.2.2 := (Finset.mem_filter.mp ht₂).2
        have hval : s t₁.1 t₁.2.2 - s t₁.1 t₁.2.1 = s t₂.1 t₂.2.2 - s t₂.1 t₂.2.1 := by
          have := congrArg Subtype.val heq
          simpa [diffMap, h1, h2] using this
        obtain ⟨hr, hj, hi⟩ := hsuniq t₁.1 t₁.2.2 t₁.2.1 t₂.1 t₂.2.2 t₂.2.1 h1.symm h2.symm hval
        rcases t₁ with ⟨r₁, i₁, j₁⟩
        rcases t₂ with ⟨r₂, i₂, j₂⟩
        simp only at hr hj hi
        subst hr hj hi
        rfl
      have hoff_le_U :
          ∑ r : Fin row.m, ∑ i : Fin row.k, ∑ j : Fin row.k,
            (if i ≠ j then
              ∫ X, (X.mult (d.shift X) : ℝ) * (X.mult (d.shift X + (s r j - s r i)) : ℝ) ∂μ
            else 0) ≤ p * U := by
        have heq_idx :
            (∑ r : Fin row.m, ∑ i : Fin row.k, ∑ j : Fin row.k,
              if i ≠ j then
                ∫ X, (X.mult (d.shift X) : ℝ) * (X.mult (d.shift X + (s r j - s r i)) : ℝ) ∂μ
              else 0) =
            ∑ t ∈ idxSet,
              ∫ X, (X.mult (d.shift X) : ℝ) * (X.mult (d.shift X + (diffMap t).1) : ℝ) ∂μ := by
          rw [Finset.sum_filter]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : i ≠ j
          · simp [diffMap, h]
          · simp [h]
        rw [heq_idx]
        rw [← Finset.sum_image (f := fun v : {v : E4 // v ∈ L ∧ ‖v‖ = 1} =>
          ∫ X, (X.mult (d.shift X) : ℝ) * (X.mult (d.shift X + v.1) : ℝ) ∂μ) hinj]
        have htsum_eq : ∑' v : {v : E4 // v ∈ L ∧ ‖v‖ = 1},
            (∫ X, (X.mult (d.shift X) : ℝ) * (X.mult (d.shift X + v.1) : ℝ) ∂μ) =
            ∑ v ∈ (Finset.univ : Finset {v : E4 // v ∈ L ∧ ‖v‖ = 1}),
              ∫ X, (X.mult (d.shift X) : ℝ) * (X.mult (d.shift X + v.1) : ℝ) ∂μ :=
          tsum_eq_sum fun v hv => absurd (Finset.mem_univ v) hv
        have hle_univ : ∑ v ∈ idxSet.image diffMap,
              ∫ X, (X.mult (d.shift X) : ℝ) * (X.mult (d.shift X + v.1) : ℝ) ∂μ ≤
            ∑ v ∈ (Finset.univ : Finset {v : E4 // v ∈ L ∧ ‖v‖ = 1}),
              ∫ X, (X.mult (d.shift X) : ℝ) * (X.mult (d.shift X + v.1) : ℝ) ∂μ :=
          Finset.sum_le_univ_sum_of_nonneg fun v =>
            integral_nonneg fun X => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        rw [← htsum_eq, d.eq_U] at hle_univ
        exact hle_univ
      have hLHS_sum : ∑ _r : Fin row.m, 2 * ((row.k : ℝ) * p - 1) =
          (row.m : ℝ) * (2 * ((row.k : ℝ) * p - 1)) := by simp [nsmul_eq_mul]
      have hdiag_sum : ∑ _r : Fin row.m, (row.k : ℝ) * (p * C) =
          (row.m : ℝ) * ((row.k : ℝ) * (p * C)) := by simp [nsmul_eq_mul]
      rw [hLHS_sum, hdiag_sum] at hsum_all
      have hcomb_p : 2 * (row.m : ℝ) * ((row.k : ℝ) * p - 1) ≤
          p * ((row.m : ℝ) * (row.k : ℝ) * C + U) := by linarith
      have hcomb : 2 * (row.m : ℝ) * ((row.k : ℝ) - 1 / p) ≤
          (row.m : ℝ) * (row.k : ℝ) * C + U := by
        have h1 : 2 * (row.m : ℝ) * ((row.k : ℝ) - 1 / p) * p =
            2 * (row.m : ℝ) * ((row.k : ℝ) * p - 1) := by field_simp
        nlinarith
      have hp_ge : row.Vstar / 2 ≤ p := by
        have : (1 / 2 : ℝ) * row.Vstar ≤ q * ZLattice.covolume L := by
          nlinarith [d.hq, hVle]
        linarith
      have hinv_le : 1 / p ≤ 2 / row.Vstar := by
        have h1 : 1 / p ≤ 1 / (row.Vstar / 2) :=
          one_div_le_one_div_of_le (by positivity) hp_ge
        have h2 : 1 / (row.Vstar / 2) = 2 / row.Vstar := by field_simp
        linarith
      have hmk_pos : 0 < (row.m : ℝ) * (row.k : ℝ) := by positivity
      have hlower : 2 * (row.m : ℝ) * ((row.k : ℝ) - 2 / row.Vstar) ≤
          (row.m : ℝ) * (row.k : ℝ) * C + U := by
        nlinarith
      set α : ℝ := min (2 : ℝ) (9 / ((row.m : ℝ) * (row.k : ℝ)))
      have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
      have hα_le2 : α ≤ 2 := min_le_left _ _
      have hα_le9 : α * ((row.m : ℝ) * (row.k : ℝ)) ≤ 9 := by
        have h1 : α ≤ 9 / ((row.m : ℝ) * (row.k : ℝ)) := min_le_right _ _
        have h2 : (9 / ((row.m : ℝ) * (row.k : ℝ))) * ((row.m : ℝ) * (row.k : ℝ)) = 9 := by
          field_simp
        nlinarith
      have hα_bound : α * ((row.m : ℝ) * (row.k : ℝ) * C + U) ≤ 9 * C + 2 * U := by
        nlinarith [d.hC, d.hU]
      have hα_lower : α * (2 * (row.m : ℝ) * ((row.k : ℝ) - 2 / row.Vstar)) ≤
          α * ((row.m : ℝ) * (row.k : ℝ) * C + U) :=
        mul_le_mul_of_nonneg_left hlower hα_pos.le
      linarith [d.hboost, hnum]
  · -- Case 2: L has no unit vector. Minimum length is ≥ √2 and covolume ≤ 20/9 < √5.
    have hmin : ∀ v ∈ L, v ≠ 0 → Real.sqrt 2 ≤ ‖v‖ := by
      intro v hv hne
      obtain ⟨n, hn⟩ := hint v hv
      have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      have hn_pos : (0 : ℤ) < n := by
        have : (0 : ℝ) < (n : ℝ) := by linarith
        exact_mod_cast this
      have hn_ne1 : n ≠ 1 := by
        intro h1
        apply hunit
        refine ⟨v, hv, ?_⟩
        rw [h1] at hn
        norm_num at hn
        rcases hn with h | h <;> linarith [norm_nonneg v]
      have hn_ge2 : (2 : ℤ) ≤ n := by omega
      have hsq_ge2 : (2 : ℝ) ≤ ‖v‖ ^ 2 := by
        rw [hn]
        exact_mod_cast hn_ge2
      have hsq_sqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [norm_nonneg v, Real.sqrt_nonneg 2]
    -- Use n₀(n₀ - 1) ≥ 2(n₀ - 1) to get p * C ≥ 2 * (p - 1).
    have h0int := integrable_n_and_mul d L.zero_mem L.zero_mem
    have h0_1 : Integrable (fun X : CountingConfig => (X.mult (d.shift X) : ℝ)) μ := by
      simpa [add_zero] using h0int.1
    have h0_2 : Integrable (fun X : CountingConfig =>
        (X.mult (d.shift X) : ℝ) * (X.mult (d.shift X) : ℝ)) μ := by
      simpa [add_zero] using h0int.2
    have h0_prod : Integrable (fun X : CountingConfig =>
        (X.mult (d.shift X) : ℝ) * ((X.mult (d.shift X) : ℝ) - 1)) μ := by
      have : (fun X : CountingConfig => (X.mult (d.shift X) : ℝ) * ((X.mult (d.shift X) : ℝ) - 1)) =
          fun X => (X.mult (d.shift X) : ℝ) * (X.mult (d.shift X) : ℝ) - (X.mult (d.shift X) : ℝ) := by
        funext X; ring
      rw [this]
      exact h0_2.sub h0_1
    have hmono := integral_mono
      (show Integrable (fun X : CountingConfig => 2 * ((X.mult (d.shift X) : ℝ) - 1)) μ from
        (h0_1.sub (integrable_const 1)).const_mul 2)
      h0_prod
      (fun X => nat_mul_sub_one_ge_two_mul_sub_one (X.mult (d.shift X)))
    rw [integral_const_mul, integral_sub h0_1 (integrable_const 1), integral_const,
      probReal_univ, one_smul, d.eq_C] at hmono
    have hmean0 : ∫ X, (X.mult (d.shift X) : ℝ) ∂μ = p := by
      simpa [add_zero] using d.mean_eq 0 L.zero_mem
    rw [hmean0] at hmono
    have hC_le : C ≤ 1 / 5 := by linarith [d.hboost, d.hU]
    have hp_le : p ≤ 10 / 9 := by nlinarith
    have hcov_lt : ZLattice.covolume L < Real.sqrt 5 := by
      have hcov_le_20_9 : ZLattice.covolume L ≤ 20 / 9 := by nlinarith [d.hq]
      have h20_lt : (20 / 9 : ℝ) < Real.sqrt 5 := by
        have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg 5]
      linarith
    rcases sec4_second_covolume_lemma_proof hG L hint hmin hcov_lt.le with
      ⟨⟨U_orth, hU_eq⟩, _⟩ | ⟨_, hV5⟩
    · refine ⟨U_orth, ?_⟩
      rw [hU_eq]
      exact Set.image_mono D4_subset_P4
    · linarith

end LocalSqDist
