-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalSqDist.Defs
public import LocalSqDist.Witnesses
public import LocalSqDist.Proofs.AJBoost
public import LocalSqDist.Proofs.Interfaces

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

/-!
# §2 Limiting Law, Local Count Bounds, and §4 Stationary Lattice Identities `(5)`

Proves:
1. Unit-cube second-moment bound `∑_c (#(Y_j ∩ Q_c))² = O_a(N_j)`, linear-volume bound
   `N_j = O_a(R_j⁴)`, and boundary-strip bound `o(N_j)`.
2. Tightness and extraction of a vague subsequential weak limit `CompetitiveVagueLimit`
   for any competitive sequence satisfying `(1)`.
3. For any vague subsequential weak limit `μ` of a competitive sequence (with `limsup E_a ≤ E ≤ E_a(D)`):
   - stationarity, intensity `q ≥ 1/2`, finite local second moments, `≥ 0.7 N_j` `0.85`-separated
     sites and stationary `0.85`-isolated site expectation `≥ 0.35 |B_{R'}|`;
   - open-set / lower-semicontinuous transfer giving `A_ka ≤ E` and `9C + 2U ≤ 1.8` via
     `sec2_uniform_boosted_weight_bound_proof`;
   - §4 measurable shift mod `L` and stationary lattice identities `(5)` (`StationaryLatticeData`)
     for any full discrete lattice `L` containing all pair differences `μ`-a.e.
-/

namespace LocalSqDist

open Filter MeasureTheory Topology
open scoped ENNReal

/-! ## Section 1: Unit-Cube Second-Moment Bound and Density Upper Bound -/

/-- Integer floor cube index `k ∈ ℤ⁴` of a point `x ∈ ℝ⁴`. -/
private noncomputable def cubeIdx (x : E4) : Fin 4 → ℤ :=
  fun i => Int.floor (x i)

/-- Number of entries of a finite list `Y` lying in the unit cube indexed by `k`. -/
private noncomputable def cubeCount (Y : List E4) (k : Fin 4 → ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin Y.length => cubeIdx Y[i] = k).card

/-- Two points in the same unit cube have squared Euclidean distance at most `4`. -/
private lemma norm_sub_sq_le_four_of_cubeIdx_eq {x y : E4} (h : cubeIdx x = cubeIdx y) :
    ‖x - y‖ ^ 2 ≤ 4 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hcoord : ∀ i : Fin 4, ‖(x - y) i‖ ^ 2 ≤ 1 := by
    intro i
    have hi : Int.floor (x i) = Int.floor (y i) := congrFun h i
    have hx1 : (Int.floor (x i) : ℝ) ≤ x i := Int.floor_le (x i)
    have hx2 : x i < (Int.floor (x i) : ℝ) + 1 := Int.lt_floor_add_one (x i)
    have hy1 : (Int.floor (x i) : ℝ) ≤ y i := hi ▸ Int.floor_le (y i)
    have hy2 : y i < (Int.floor (x i) : ℝ) + 1 := hi ▸ Int.lt_floor_add_one (y i)
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith
  calc ∑ i : Fin 4, ‖(x - y) i‖ ^ 2
      ≤ ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun i _ => hcoord i
    _ = 4 := by norm_num

/-- Nonnegativity of `finiteEnergy`. -/
private lemma finiteEnergy_nonneg (a : ℝ) (Y : List E4) : 0 ≤ finiteEnergy a Y := by
  unfold finiteEnergy
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- Unit-cube second-moment bound: for any finite set `S` of unit cubes,
`∑_{k ∈ S} c_k² ≤ N * (1 + exp(4a) * E_a(Y))`. -/
private lemma unitCube_sq_sum_le {a : ℝ} (ha : 0 < a) (Y : List E4) (hN : Y.length ≠ 0)
    (S : Finset (Fin 4 → ℤ)) :
    ∑ k ∈ S, (cubeCount Y k : ℝ) ^ 2 ≤
      (Y.length : ℝ) * (1 + Real.exp (4 * a) * finiteEnergy a Y) := by
  classical
  have hNpos : (0 : ℝ) < (Y.length : ℝ) := by positivity
  have hoff : ∑ k ∈ S, (cubeCount Y k : ℝ) * ((cubeCount Y k : ℝ) - 1) * Real.exp (-4 * a) ≤
      (Y.length : ℝ) * finiteEnergy a Y := by
    have hE_eq : (Y.length : ℝ) * finiteEnergy a Y =
        ∑ i : Fin Y.length, ∑ j : Fin Y.length,
          if i ≠ j then gaussianKernel a (Y[i] - Y[j]) else 0 := by
      unfold finiteEnergy
      field_simp [hNpos.ne']
    rw [hE_eq]
    have hlow : ∀ k ∈ S,
        (cubeCount Y k : ℝ) * ((cubeCount Y k : ℝ) - 1) * Real.exp (-4 * a) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin Y.length => cubeIdx Y[i] = k),
          ∑ j : Fin Y.length, if i ≠ j then gaussianKernel a (Y[i] - Y[j]) else 0 := by
      intro k _
      set A : Finset (Fin Y.length) := Finset.univ.filter (fun i => cubeIdx Y[i] = k)
      have hcard : (cubeCount Y k : ℝ) = (A.card : ℝ) := by
        unfold cubeCount; simp [A]
      rw [hcard]
      have hinner : ∀ i ∈ A,
          ((A.card : ℝ) - 1) * Real.exp (-4 * a) ≤
            ∑ j : Fin Y.length, if i ≠ j then gaussianKernel a (Y[i] - Y[j]) else 0 := by
        intro i hi
        have hsub : A.erase i ⊆ Finset.univ := Finset.subset_univ _
        have h1 : ∑ j ∈ A.erase i, (if i ≠ j then gaussianKernel a (Y[i] - Y[j]) else 0) ≤
            ∑ j : Fin Y.length, if i ≠ j then gaussianKernel a (Y[i] - Y[j]) else 0 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => ?_
          split_ifs
          · exact (Real.exp_pos _).le
          · exact le_rfl
        have h2 : ∑ j ∈ A.erase i, Real.exp (-4 * a) ≤
            ∑ j ∈ A.erase i, (if i ≠ j then gaussianKernel a (Y[i] - Y[j]) else 0) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
          unfold gaussianKernel
          apply Real.exp_le_exp.mpr
          have hk_i : cubeIdx Y[i] = k := (Finset.mem_filter.mp hi).2
          have hk_j : cubeIdx Y[j] = k := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
          have hsq := norm_sub_sq_le_four_of_cubeIdx_eq (hk_i.trans hk_j.symm)
          nlinarith
        have h3 : ∑ _j ∈ A.erase i, Real.exp (-4 * a) = ((A.card : ℝ) - 1) * Real.exp (-4 * a) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi]
          have h1le : 1 ≤ A.card := Finset.card_pos.mpr ⟨i, hi⟩
          rw [Nat.cast_sub h1le, Nat.cast_one]
        linarith
      calc (A.card : ℝ) * ((A.card : ℝ) - 1) * Real.exp (-4 * a)
          = ∑ _i ∈ A, ((A.card : ℝ) - 1) * Real.exp (-4 * a) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ i ∈ A, ∑ j : Fin Y.length,
            if i ≠ j then gaussianKernel a (Y[i] - Y[j]) else 0 :=
            Finset.sum_le_sum hinner
    have hsum1 : ∑ k ∈ S, (cubeCount Y k : ℝ) * ((cubeCount Y k : ℝ) - 1) * Real.exp (-4 * a) ≤
        ∑ k ∈ S, ∑ i ∈ Finset.univ.filter (fun i : Fin Y.length => cubeIdx Y[i] = k),
          ∑ j : Fin Y.length, if i ≠ j then gaussianKernel a (Y[i] - Y[j]) else 0 :=
      Finset.sum_le_sum hlow
    have hsum2 : ∑ k ∈ S, ∑ i ∈ Finset.univ.filter (fun i : Fin Y.length => cubeIdx Y[i] = k),
          (∑ j : Fin Y.length, if i ≠ j then gaussianKernel a (Y[i] - Y[j]) else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin Y.length => cubeIdx Y[i] ∈ S),
          ∑ j : Fin Y.length, if i ≠ j then gaussianKernel a (Y[i] - Y[j]) else 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun i : Fin Y.length => cubeIdx Y[i] ∈ S))
        (t := S) (g := fun i : Fin Y.length => cubeIdx Y[i]) (fun i hi => (Finset.mem_filter.mp hi).2)]
      refine Finset.sum_congr rfl fun k hk => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h ▸ hk, h⟩, fun h => h.2⟩
    have hsum3 : ∑ i ∈ Finset.univ.filter (fun i : Fin Y.length => cubeIdx Y[i] ∈ S),
          (∑ j : Fin Y.length, if i ≠ j then gaussianKernel a (Y[i] - Y[j]) else 0) ≤
        ∑ i : Fin Y.length, ∑ j : Fin Y.length,
          if i ≠ j then gaussianKernel a (Y[i] - Y[j]) else 0 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => ?_
      refine Finset.sum_nonneg fun j _ => ?_
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
    linarith
  have hlin : ∑ k ∈ S, (cubeCount Y k : ℝ) ≤ (Y.length : ℝ) := by
    have hnat : ∑ k ∈ S, cubeCount Y k ≤ Y.length := by
      have heq : ∑ k ∈ S, cubeCount Y k =
          (Finset.univ.filter (fun i : Fin Y.length => cubeIdx Y[i] ∈ S)).card := by
        unfold cubeCount
        rw [← Finset.card_biUnion]
        · congr 1
          ext i
          simp
        · intro k₁ _ k₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro i hi₁ hi₂
          exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
      rw [heq]
      calc (Finset.univ.filter (fun i : Fin Y.length => cubeIdx Y[i] ∈ S)).card
          ≤ (Finset.univ : Finset (Fin Y.length)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = Y.length := by simp
    exact_mod_cast hnat
  have hexp_pos : 0 < Real.exp (4 * a) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hoff hexp_pos.le
  have hcancel : Real.exp (4 * a) *
      ∑ k ∈ S, (cubeCount Y k : ℝ) * ((cubeCount Y k : ℝ) - 1) * Real.exp (-4 * a) =
      ∑ k ∈ S, ((cubeCount Y k : ℝ) ^ 2 - (cubeCount Y k : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : Real.exp (4 * a) * Real.exp (-4 * a) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (4 * a) * ((cubeCount Y k : ℝ) * ((cubeCount Y k : ℝ) - 1) * Real.exp (-4 * a))
        = (cubeCount Y k : ℝ) * ((cubeCount Y k : ℝ) - 1) * (Real.exp (4 * a) * Real.exp (-4 * a)) := by ring
      _ = (cubeCount Y k : ℝ) ^ 2 - (cubeCount Y k : ℝ) := by rw [h1]; ring
  rw [hcancel, Finset.sum_sub_distrib] at hmul
  linarith

/-- Integer box `[-m, m]⁴ ⊂ ℤ⁴`. -/
private def intBox4 (m : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(m : ℤ)) (m : ℤ)

private lemma card_intBox4 (m : ℕ) : (intBox4 m).card = (2 * m + 1) ^ 4 := by
  unfold intBox4
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

private lemma cubeIdx_mem_intBox4 {x : E4} {r : ℝ} (_hr : 0 ≤ r) (hx : x ∈ Metric.ball (0 : E4) r) :
    cubeIdx x ∈ intBox4 (Nat.ceil r) := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  unfold intBox4
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hxi : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  have hlt : |x i| < r := lt_of_le_of_lt hxi hx
  have hceil : r ≤ (Nat.ceil r : ℝ) := Nat.le_ceil r
  have hlo : ((-(Nat.ceil r : ℤ) : ℤ) : ℝ) ≤ x i := by
    push_cast
    linarith [(abs_lt.mp hlt).1]
  have hhi : x i < (Nat.ceil r : ℝ) := lt_of_lt_of_le (abs_lt.mp hlt).2 hceil
  constructor
  · exact Int.le_floor.mpr hlo
  · exact le_of_lt (Int.floor_lt.mpr (by exact_mod_cast hhi))

/-- Single-list density upper bound from `finiteEnergy`. -/
private lemma list_density_le_of_finiteEnergy {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    {Y : List E4} (hN : Y.length ≠ 0) (hball : ListInBall Y R) :
    (Y.length : ℝ) / volume.real (Metric.ball (0 : E4) R) ≤
      ((2 + 3 / R) ^ 4 / volume.real (Metric.ball (0 : E4) 1)) *
        (1 + Real.exp (4 * a) * finiteEnergy a Y) := by
  classical
  set m : ℕ := Nat.ceil R
  set S : Finset (Fin 4 → ℤ) := intBox4 m
  have hsum_eq : ∑ k ∈ S, (cubeCount Y k : ℝ) = (Y.length : ℝ) := by
    have hnat : ∑ k ∈ S, cubeCount Y k = Y.length := by
      unfold cubeCount
      rw [← Finset.card_biUnion]
      · have hall : S.biUnion (fun k => Finset.univ.filter (fun i : Fin Y.length => cubeIdx Y[i] = k)) =
            Finset.univ := by
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨cubeIdx Y[i], cubeIdx_mem_intBox4 hR.le (hball i), rfl⟩
        rw [hall]; simp
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
    exact_mod_cast hnat
  have hcs : ((Y.length : ℝ)) ^ 2 ≤ (S.card : ℝ) * ∑ k ∈ S, (cubeCount Y k : ℝ) ^ 2 := by
    rw [← hsum_eq]
    exact sq_sum_le_card_mul_sum_sq
  have hsq := unitCube_sq_sum_le ha Y hN S
  have hcard_le : (S.card : ℝ) ≤ (2 * R + 3) ^ 4 := by
    have hc : (S.card : ℝ) = ((2 * (m : ℝ) + 1)) ^ 4 := by
      have := card_intBox4 m
      exact_mod_cast this
    rw [hc]
    have hm_lt : (m : ℝ) < R + 1 := Nat.ceil_lt_add_one hR.le
    exact pow_le_pow_left₀ (by positivity) (by linarith) 4
  have hNpos : (0 : ℝ) < (Y.length : ℝ) := by positivity
  have hN_le : (Y.length : ℝ) ≤ (2 * R + 3) ^ 4 * (1 + Real.exp (4 * a) * finiteEnergy a Y) := by
    have h1 : (Y.length : ℝ) * (Y.length : ℝ) ≤
        (2 * R + 3) ^ 4 * ((Y.length : ℝ) * (1 + Real.exp (4 * a) * finiteEnergy a Y)) := by
      calc (Y.length : ℝ) * (Y.length : ℝ)
          = (Y.length : ℝ) ^ 2 := (sq _).symm
        _ ≤ (S.card : ℝ) * ∑ k ∈ S, (cubeCount Y k : ℝ) ^ 2 := hcs
        _ ≤ (2 * R + 3) ^ 4 * ((Y.length : ℝ) * (1 + Real.exp (4 * a) * finiteEnergy a Y)) := by
            gcongr
    nlinarith
  have hvol1 : 0 < volume.real (Metric.ball (0 : E4) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  rw [volume_real_ball_E4 hR.le]
  have hdenom : 0 < R ^ 4 * volume.real (Metric.ball (0 : E4) 1) := by positivity
  rw [div_le_iff₀ hdenom]
  have hpow : (2 + 3 / R) ^ 4 * R ^ 4 = (2 * R + 3) ^ 4 := by
    rw [← mul_pow]
    congr 1
    field_simp [hR.ne']
  calc (Y.length : ℝ)
      ≤ (2 * R + 3) ^ 4 * (1 + Real.exp (4 * a) * finiteEnergy a Y) := hN_le
    _ = ((2 + 3 / R) ^ 4 * R ^ 4) * (1 + Real.exp (4 * a) * finiteEnergy a Y) := by rw [hpow]
    _ = ((2 + 3 / R) ^ 4 / volume.real (Metric.ball (0 : E4) 1)) *
          (1 + Real.exp (4 * a) * finiteEnergy a Y) *
          (R ^ 4 * volume.real (Metric.ball (0 : E4) 1)) := by
        field_simp [hvol1.ne']

/-- Extracting an eventual real upper bound from an `ENNReal.ofReal` `limsup` bound. -/
private lemma eventually_le_of_limsup_ofReal_le {f : ℕ → ℝ} {E : ℝ}
    (h : Filter.limsup (fun j => ENNReal.ofReal (f j)) atTop ≤ ENNReal.ofReal E) :
    ∀ᶠ j in atTop, f j ≤ max E 0 + 1 := by
  have hlt : Filter.limsup (fun j => ENNReal.ofReal (f j)) atTop < ENNReal.ofReal (max E 0 + 1) := by
    refine lt_of_le_of_lt h ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith [le_max_left E 0]
  have hev := Filter.eventually_lt_of_limsup_lt hlt
  filter_upwards [hev] with j hj
  by_contra hnot
  push Not at hnot
  have hge : ENNReal.ofReal (max E 0 + 1) ≤ ENNReal.ofReal (f j) :=
    ENNReal.ofReal_le_ofReal hnot.le
  exact not_lt_of_ge hge hj

/-- §2 Density upper bound: on a bounded-energy sequence at rate `a > 0`, `N_j / |B_{R_j}|` is
bounded above. -/
theorem bounded_energy_density_bddAbove
    {Y : ℕ → List E4} {R : ℕ → ℝ} {a E : ℝ}
    (ha : 0 < a) (h1 : SatisfiesHyp1 Y R)
    (hE : Filter.limsup (fun j => ENNReal.ofReal (finiteEnergy a (Y j))) atTop ≤ ENNReal.ofReal E) :
    ∃ M : ℝ, ∀ j, ((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)) ≤ M := by
  have hE_ev := eventually_le_of_limsup_ofReal_le hE
  have hR_ev : ∀ᶠ j in atTop, (1 : ℝ) ≤ R j := h1.2.1.eventually_ge_atTop 1
  have hcomb : ∀ᶠ j in atTop,
      ((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)) ≤
        (5 ^ 4 / volume.real (Metric.ball (0 : E4) 1)) *
          (1 + Real.exp (4 * a) * (max E 0 + 1)) := by
    filter_upwards [hE_ev, hR_ev] with j hEj hRj
    have hvol1 : 0 < volume.real (Metric.ball (0 : E4) 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
    have hbd := list_density_le_of_finiteEnergy ha (h1.1 j) (h1.2.2.1 j) (h1.2.2.2.1 j)
    have h3 : (2 + 3 / R j) ^ 4 ≤ (5 : ℝ) ^ 4 := by
      have hdiv : 3 / R j ≤ 3 := by
        rw [div_le_iff₀ (h1.1 j)]
        linarith
      exact pow_le_pow_left₀ (by positivity) (by linarith) 4
    have hfac1 : (2 + 3 / R j) ^ 4 / volume.real (Metric.ball (0 : E4) 1) ≤
        5 ^ 4 / volume.real (Metric.ball (0 : E4) 1) := by
      gcongr
    have hfac2 : 1 + Real.exp (4 * a) * finiteEnergy a (Y j) ≤
        1 + Real.exp (4 * a) * (max E 0 + 1) := by
      have hexp : 0 ≤ Real.exp (4 * a) := (Real.exp_pos _).le
      nlinarith
    have hnn2 : 0 ≤ 1 + Real.exp (4 * a) * finiteEnergy a (Y j) := by
      have := finiteEnergy_nonneg a (Y j)
      have := (Real.exp_pos (4 * a)).le
      nlinarith
    exact le_trans hbd (mul_le_mul hfac1 hfac2 hnn2 (by positivity))
  rw [Filter.eventually_atTop] at hcomb
  obtain ⟨N₀, hN₀⟩ := hcomb
  let C : ℝ := (5 ^ 4 / volume.real (Metric.ball (0 : E4) 1)) *
    (1 + Real.exp (4 * a) * (max E 0 + 1))
  let M : ℝ := max C 0 + ∑ j ∈ Finset.range N₀,
    |((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j))|
  refine ⟨M, fun j => ?_⟩
  by_cases hj : N₀ ≤ j
  · have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N₀,
        |((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k))| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hCj : ((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)) ≤ C := hN₀ j hj
    have hC_le : C ≤ max C 0 := le_max_left _ _
    dsimp only [M]
    linarith
  · push Not at hj
    have hmem : j ∈ Finset.range N₀ := Finset.mem_range.mpr hj
    have hsingle := Finset.single_le_sum
      (f := fun k => |((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k))|)
      (fun _ _ => abs_nonneg _) hmem
    have habs : ((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)) ≤
        |((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j))| := le_abs_self _
    have hmax_nn : 0 ≤ max C 0 := le_max_right _ _
    dsimp only [M]
    linarith

/-! ## Section 2: Vague Topology Metrizability, Compact Subsets, and Tightness -/

/-- Radial linear cutoff: `1` on `closedBall 0 R`, `0` outside `ball 0 (R + 1)`. -/
private noncomputable def bumpCutoff (R : ℕ) (x : E4) : ℝ :=
  max 0 (min 1 ((R + 1 : ℝ) - ‖x‖))

private lemma continuous_bumpCutoff (R : ℕ) : Continuous (bumpCutoff R) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))

private lemma bumpCutoff_nonneg (R : ℕ) (x : E4) : 0 ≤ bumpCutoff R x :=
  le_max_left _ _

private lemma bumpCutoff_le_one (R : ℕ) (x : E4) : bumpCutoff R x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma bumpCutoff_eq_one {R : ℕ} {x : E4} (hx : ‖x‖ ≤ (R : ℝ)) : bumpCutoff R x = 1 := by
  unfold bumpCutoff
  have h1 : (1 : ℝ) ≤ (R + 1 : ℝ) - ‖x‖ := by linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma bumpCutoff_eq_zero {R : ℕ} {x : E4} (hx : (R + 1 : ℝ) ≤ ‖x‖) : bumpCutoff R x = 0 := by
  unfold bumpCutoff
  have h1 : (R + 1 : ℝ) - ‖x‖ ≤ 0 := by linarith
  rw [min_eq_right (by linarith), max_eq_left h1]

private lemma hasCompactSupport_bumpCutoff (R : ℕ) : HasCompactSupport (bumpCutoff R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (R + 1 : ℝ)) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  exact hx (bumpCutoff_eq_zero hlt.le)

/-- `bumpCutoff R` as an element of `CcE4`. -/
private noncomputable def bumpCutoffCc (R : ℕ) : CcE4 :=
  ⟨bumpCutoff R, continuous_bumpCutoff R, hasCompactSupport_bumpCutoff R⟩

/-- `pairTest` for a compactly supported function is a finite sum over any closed ball containing its
support. -/
private lemma pairTest_eq_sum_closedBall (X : CountingConfig) {f : E4 → ℝ} {R : ℝ}
    (hf : ∀ x, R < ‖x‖ → f x = 0) :
    X.pairTest f = ∑ x ∈ (X.finite_closedBall 0 R).toFinset, (X.mult x : ℝ) * f x := by
  unfold CountingConfig.pairTest
  rw [tsum_eq_sum]
  intro x hx
  rw [Set.Finite.mem_toFinset] at hx
  by_cases hm : X.mult x = 0
  · simp [hm]
  · have hnot : ¬ (x ∈ Metric.closedBall (0 : E4) R) := fun hmem => hx ⟨hmem, hm⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hnot
    push Not at hnot
    simp [hf x hnot]

/-- `pairTest` for a function vanishing outside `Metric.ball 0 R` is a finite sum over `locallyFinite R`. -/
private lemma pairTest_eq_sum_ball (X : CountingConfig) {f : E4 → ℝ} {R : ℝ}
    (hf : ∀ x, R ≤ ‖x‖ → f x = 0) :
    X.pairTest f = ∑ x ∈ (X.locallyFinite R).toFinset, (X.mult x : ℝ) * f x := by
  unfold CountingConfig.pairTest
  rw [tsum_eq_sum]
  intro x hx
  rw [Set.Finite.mem_toFinset] at hx
  by_cases hm : X.mult x = 0
  · simp [hm]
  · have hnot : ¬ (x ∈ Metric.ball (0 : E4) R) := fun hmem => hx ⟨hmem, hm⟩
    rw [Metric.mem_ball, dist_zero_right] at hnot
    push Not at hnot
    simp [hf x hnot]

private lemma pairTest_sub (X : CountingConfig) (f g : CcE4) :
    X.pairTest (fun x => f.1 x - g.1 x) = X.pairTest f.1 - X.pairTest g.1 := by
  obtain ⟨R1, hR1⟩ := f.2.2.isCompact.isBounded.subset_closedBall (0 : E4)
  obtain ⟨R2, hR2⟩ := g.2.2.isCompact.isBounded.subset_closedBall (0 : E4)
  let R : ℝ := max (max R1 R2) 0
  have hf : ∀ x, R < ‖x‖ → f.1 x = 0 := fun x hx => by
    by_contra hne
    have hmem : x ∈ tsupport f.1 := subset_tsupport _ hne
    have := Metric.mem_closedBall.mp (hR1 hmem)
    rw [dist_zero_right] at this
    linarith [le_max_left R1 R2, le_max_left (max R1 R2) 0]
  have hg : ∀ x, R < ‖x‖ → g.1 x = 0 := fun x hx => by
    by_contra hne
    have hmem : x ∈ tsupport g.1 := subset_tsupport _ hne
    have := Metric.mem_closedBall.mp (hR2 hmem)
    rw [dist_zero_right] at this
    linarith [le_max_right R1 R2, le_max_left (max R1 R2) 0]
  have hfg : ∀ x, R < ‖x‖ → f.1 x - g.1 x = 0 := fun x hx => by simp [hf x hx, hg x hx]
  rw [pairTest_eq_sum_closedBall X hfg, pairTest_eq_sum_closedBall X hf,
    pairTest_eq_sum_closedBall X hg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => by ring

private lemma abs_pairTest_le_of_le (X : CountingConfig) {f g : E4 → ℝ} {R : ℝ}
    (hf : ∀ x, R < ‖x‖ → f x = 0) (hg : ∀ x, R < ‖x‖ → g x = 0)
    (hle : ∀ x, |f x| ≤ g x) :
    |X.pairTest f| ≤ X.pairTest g := by
  rw [pairTest_eq_sum_closedBall X hf, pairTest_eq_sum_closedBall X hg]
  calc |∑ x ∈ (X.finite_closedBall 0 R).toFinset, (X.mult x : ℝ) * f x|
      ≤ ∑ x ∈ (X.finite_closedBall 0 R).toFinset, |(X.mult x : ℝ) * f x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ (X.finite_closedBall 0 R).toFinset, (X.mult x : ℝ) * |f x| := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ ∑ x ∈ (X.finite_closedBall 0 R).toFinset, (X.mult x : ℝ) * g x := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hle x) (Nat.cast_nonneg _)

/-- Continuity of `X ↦ X.pairTest f.1` in the vague topology. -/
private lemma continuous_pairTest (f : CcE4) : Continuous (fun X : CountingConfig => X.pairTest f.1) :=
  (continuous_apply f).comp
    (continuous_induced_dom (f := fun X : CountingConfig => fun g : CcE4 => X.pairTest g.1))

/-- Every `X ↦ X.countInBall R` is lower semicontinuous: `{ X | X.countInBall R ≤ M }` is closed. -/
private lemma isClosed_countInBall_le (R : ℝ) (M : ℕ) :
    IsClosed {X : CountingConfig | X.countInBall R ≤ M} := by
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_forall_mem_open]
  intro X hX
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hX
  set S : Finset E4 := (X.locallyFinite R).toFinset
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : X.countInBall R = 0 := by
      unfold CountingConfig.countInBall
      change ∑ x ∈ S, X.mult x = 0
      rw [hemp]; simp
    omega
  have hR_pos : 0 < R := by
    obtain ⟨x, hx⟩ := hS_ne
    have hx1 : x ∈ Metric.ball (0 : E4) R := ((Set.Finite.mem_toFinset _).mp hx).1
    rw [Metric.mem_ball, dist_zero_right] at hx1
    linarith [norm_nonneg x]
  let rmax : ℝ := S.sup' hS_ne (fun x => ‖x‖)
  have hrmax_lt : rmax < R := by
    rw [Finset.sup'_lt_iff]
    intro x hx
    have hx1 : x ∈ Metric.ball (0 : E4) R := ((Set.Finite.mem_toFinset _).mp hx).1
    simpa [Metric.mem_ball, dist_zero_right] using hx1
  let r : ℝ := (rmax + R) / 2
  have hrmax_le_r : rmax ≤ r := by dsimp only [r]; linarith
  have hr_lt_R : r < R := by dsimp only [r]; linarith
  let ψfun : E4 → ℝ := fun y => max 0 (min 1 ((R - ‖y‖) / (R - r)))
  have hψ_cont : Continuous ψfun :=
    continuous_const.max (continuous_const.min ((continuous_const.sub continuous_norm).div_const _))
  have hψ_supp : HasCompactSupport ψfun := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) R) ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    apply hy
    have hneg : (R - ‖y‖) / (R - r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp [ψfun, min_eq_right (le_trans hneg zero_le_one), max_eq_left hneg]
  let ψ : CcE4 := ⟨ψfun, hψ_cont, hψ_supp⟩
  have hψ_zero : ∀ y, R ≤ ‖y‖ → ψ.1 y = 0 := fun y hy => by
    have hneg : (R - ‖y‖) / (R - r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp [ψ, ψfun, min_eq_right (le_trans hneg zero_le_one), max_eq_left hneg]
  have hψ_le_one : ∀ y, ψ.1 y ≤ 1 := fun y => max_le zero_le_one (min_le_left _ _)
  have hψ_one_on_S : ∀ x ∈ S, ψ.1 x = 1 := fun x hx => by
    have hxle : ‖x‖ ≤ r := le_trans (Finset.le_sup' (f := fun z : E4 => ‖z‖) hx) hrmax_le_r
    have hge1 : 1 ≤ (R - ‖x‖) / (R - r) := by
      rw [one_le_div (by linarith)]
      linarith
    simp [ψ, ψfun, min_eq_left hge1]
  refine ⟨{Y : CountingConfig | (M : ℝ) + 1 / 2 < Y.pairTest ψ.1}, ?_, ?_, ?_⟩
  · intro Y hY
    simp only [Set.mem_ofPred_eq] at hY
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    have hY_le : Y.pairTest ψ.1 ≤ (Y.countInBall R : ℝ) := by
      rw [pairTest_eq_sum_ball Y hψ_zero]
      unfold CountingConfig.countInBall
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have := mul_le_mul_of_nonneg_left (hψ_le_one y) (Nat.cast_nonneg (α := ℝ) (Y.mult y))
      simpa using this
    have hlt : (M : ℝ) < (Y.countInBall R : ℝ) := by linarith
    exact_mod_cast hlt
  · exact isOpen_lt continuous_const (continuous_pairTest ψ)
  · simp only [Set.mem_ofPred_eq]
    have hX_eq : X.pairTest ψ.1 = (X.countInBall R : ℝ) := by
      rw [pairTest_eq_sum_ball X hψ_zero]
      unfold CountingConfig.countInBall
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun x hx => by rw [hψ_one_on_S x hx, mul_one]
    rw [hX_eq]
    have hM1 : (M : ℝ) + 1 ≤ (X.countInBall R : ℝ) := by exact_mod_cast hX
    linarith

/-- Countable dense family of test functions on `E4` witnessing metrizability and second
countability of the vague topology on `CountingConfig`. -/
private noncomputable def denseSeqOnBall (R : ℕ) :
    ℕ → C(Metric.closedBall (0 : E4) (R + 1 : ℝ), ℝ) :=
  Classical.choose (TopologicalSpace.exists_dense_seq C(Metric.closedBall (0 : E4) (R + 1 : ℝ), ℝ))

private lemma denseRange_denseSeqOnBall (R : ℕ) : DenseRange (denseSeqOnBall R) :=
  Classical.choose_spec
    (TopologicalSpace.exists_dense_seq C(Metric.closedBall (0 : E4) (R + 1 : ℝ), ℝ))

/-- Extend a continuous function on `closedBall 0 (R + 1)` multiplied by `bumpCutoff R` to all of
`E4`. -/
private noncomputable def extendCutoff (R : ℕ)
    (g : C(Metric.closedBall (0 : E4) (R + 1 : ℝ), ℝ)) (x : E4) : ℝ := by
  classical
  exact if h : x ∈ Metric.closedBall (0 : E4) (R + 1 : ℝ) then bumpCutoff R x * g ⟨x, h⟩ else 0

private lemma extendCutoff_of_mem {R : ℕ}
    (g : C(Metric.closedBall (0 : E4) (R + 1 : ℝ), ℝ)) {x : E4}
    (hx : x ∈ Metric.closedBall (0 : E4) (R + 1 : ℝ)) :
    extendCutoff R g x = bumpCutoff R x * g ⟨x, hx⟩ := by
  classical
  unfold extendCutoff
  simp [hx]

private lemma extendCutoff_of_not_mem {R : ℕ}
    (g : C(Metric.closedBall (0 : E4) (R + 1 : ℝ), ℝ)) {x : E4}
    (hx : x ∉ Metric.closedBall (0 : E4) (R + 1 : ℝ)) :
    extendCutoff R g x = 0 := by
  classical
  unfold extendCutoff
  simp [hx]

private lemma continuous_extendCutoff (R : ℕ)
    (g : C(Metric.closedBall (0 : E4) (R + 1 : ℝ), ℝ)) :
    Continuous (extendCutoff R g) := by
  let A : Set E4 := Metric.closedBall (0 : E4) (R + 1 : ℝ)
  let B : Set E4 := {x : E4 | (R + 1 : ℝ) ≤ ‖x‖}
  have hA : IsClosed A := Metric.isClosed_closedBall
  have hB : IsClosed B := isClosed_le continuous_const continuous_norm
  have hcov : A ∪ B = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, Metric.mem_closedBall, dist_zero_right,
      Set.mem_ofPred_eq]
    exact le_total ‖x‖ (R + 1 : ℝ)
  have hcontA : ContinuousOn (extendCutoff R g) A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : A.domRestrict (extendCutoff R g) =
        fun x : A => bumpCutoff R x.1 * g x := by
      ext ⟨x, hx⟩
      exact extendCutoff_of_mem g hx
    rw [heq]
    exact ((continuous_bumpCutoff R).comp continuous_subtypeVal).mul g.continuous
  have hcontB : ContinuousOn (extendCutoff R g) B := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx => ?_
    simp only [B, Set.mem_ofPred_eq] at hx
    by_cases hmem : x ∈ Metric.closedBall (0 : E4) (R + 1 : ℝ)
    · rw [extendCutoff_of_mem g hmem, bumpCutoff_eq_zero hx, zero_mul]
    · exact extendCutoff_of_not_mem g hmem
  rw [← continuousOn_univ, ← hcov]
  exact hcontA.union_of_isClosed hcontB hA hB

private lemma hasCompactSupport_extendCutoff (R : ℕ)
    (g : C(Metric.closedBall (0 : E4) (R + 1 : ℝ), ℝ)) :
    HasCompactSupport (extendCutoff R g) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (R + 1 : ℝ)) ?_
  intro x hx
  by_contra hnot
  exact hx (extendCutoff_of_not_mem g hnot)

private noncomputable def testFn (p : ℕ × ℕ) : CcE4 :=
  match p.2 with
  | 0 => bumpCutoffCc p.1
  | m + 1 =>
    ⟨extendCutoff p.1 (denseSeqOnBall p.1 m),
      continuous_extendCutoff p.1 (denseSeqOnBall p.1 m),
      hasCompactSupport_extendCutoff p.1 (denseSeqOnBall p.1 m)⟩

/-- Embedding of `CountingConfig` into the countable product `(ℕ × ℕ) → ℝ`. -/
private noncomputable def embedConfig (X : CountingConfig) : (ℕ × ℕ) → ℝ :=
  fun p => X.pairTest (testFn p).1

private lemma isInducing_embedConfig : Topology.IsInducing embedConfig := by
  rw [Topology.isInducing_iff_nhds]
  intro X
  apply le_antisymm
  · exact ((continuous_pi fun p => continuous_pairTest (testFn p)).continuousAt).tendsto.le_comap
  · change Filter.Tendsto id (Filter.comap embedConfig (nhds (embedConfig X))) (nhds X)
    rw [nhds_induced, Filter.tendsto_comap_iff, tendsto_pi_nhds]
    intro f
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R0, hR0⟩ := f.2.2.isCompact.isBounded.subset_closedBall (0 : E4)
    let R : ℕ := Nat.ceil (max R0 0)
    have hf_supp : ∀ x, (R : ℝ) < ‖x‖ → f.1 x = 0 := fun x hx => by
      by_contra hne
      have hmem := Metric.mem_closedBall.mp (hR0 (subset_tsupport _ hne))
      rw [dist_zero_right] at hmem
      have hR0_le : R0 ≤ (R : ℝ) := le_trans (le_max_left R0 0) (Nat.le_ceil _)
      linarith
    have hM_nn : 0 ≤ X.pairTest (bumpCutoff R) := by
      rw [pairTest_eq_sum_closedBall X (R := (R + 1 : ℝ)) (fun x hx => bumpCutoff_eq_zero hx.le)]
      exact Finset.sum_nonneg fun x _ =>
        mul_nonneg (Nat.cast_nonneg _) (bumpCutoff_nonneg R x)
    let M : ℝ := X.pairTest (bumpCutoff R) + 1
    have hM_pos : 0 < M := by dsimp only [M]; linarith
    let δ : ℝ := ε / (3 * M)
    have hδ_pos : 0 < δ := by positivity
    let fRestr : C(Metric.closedBall (0 : E4) (R + 1 : ℝ), ℝ) :=
      ⟨fun x => f.1 x.1, f.2.1.comp continuous_subtypeVal⟩
    obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp (denseRange_denseSeqOnBall R) fRestr δ hδ_pos
    have hpoint : ∀ x : E4, |extendCutoff R (denseSeqOnBall R m) x - f.1 x| ≤ δ * bumpCutoff R x := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (0 : E4) (R + 1 : ℝ)
      · have hdist : |denseSeqOnBall R m ⟨x, hx⟩ - f.1 x| ≤ δ := by
          have h1 : dist (fRestr ⟨x, hx⟩) (denseSeqOnBall R m ⟨x, hx⟩) ≤ dist fRestr (denseSeqOnBall R m) :=
            ContinuousMap.dist_apply_le_dist (f := fRestr) (g := denseSeqOnBall R m) ⟨x, hx⟩
          rw [Real.dist_eq, abs_sub_comm] at h1
          exact le_trans h1 hm.le
        have hfx : f.1 x = bumpCutoff R x * f.1 x := by
          by_cases hxr : ‖x‖ ≤ (R : ℝ)
          · rw [bumpCutoff_eq_one hxr, one_mul]
          · push Not at hxr
            rw [hf_supp x hxr, mul_zero]
        rw [extendCutoff_of_mem _ hx]
        conv_lhs => rw [hfx]
        rw [← mul_sub, abs_mul, abs_of_nonneg (bumpCutoff_nonneg R x)]
        calc bumpCutoff R x * |denseSeqOnBall R m ⟨x, hx⟩ - f.1 x|
            ≤ bumpCutoff R x * δ := mul_le_mul_of_nonneg_left hdist (bumpCutoff_nonneg R x)
          _ = δ * bumpCutoff R x := mul_comm _ _
      · have hgt : (R + 1 : ℝ) < ‖x‖ := by
          rw [Metric.mem_closedBall, dist_zero_right] at hx
          push Not at hx
          exact hx
        have hfx0 : f.1 x = 0 := hf_supp x (by linarith)
        rw [extendCutoff_of_not_mem _ hx, hfx0, bumpCutoff_eq_zero hgt.le]
        simp
    let gCc : CcE4 := testFn (R, m + 1)
    have hdiff_bound : ∀ Y : CountingConfig,
        |Y.pairTest gCc.1 - Y.pairTest f.1| ≤ δ * Y.pairTest (bumpCutoff R) := by
      intro Y
      rw [← pairTest_sub Y gCc f]
      have h1 := abs_pairTest_le_of_le Y (R := (R + 1 : ℝ))
        (f := fun x => gCc.1 x - f.1 x)
        (g := fun x => δ * bumpCutoff R x)
        (fun x hx => by
          have hnot : x ∉ Metric.closedBall (0 : E4) (R + 1 : ℝ) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            linarith
          have hg0 : gCc.1 x = 0 := extendCutoff_of_not_mem _ hnot
          simp [hg0, hf_supp x (by linarith)])
        (fun x hx => by simp [bumpCutoff_eq_zero hx.le])
        (fun x => hpoint x)
      have h2 : Y.pairTest (fun x => δ * bumpCutoff R x) = δ * Y.pairTest (bumpCutoff R) := by
        rw [pairTest_eq_sum_closedBall Y (R := (R + 1 : ℝ)) (fun x hx => by simp [bumpCutoff_eq_zero hx.le]),
          pairTest_eq_sum_closedBall Y (R := (R + 1 : ℝ)) (fun x hx => bumpCutoff_eq_zero hx.le),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      linarith
    have hev0 : ∀ᶠ Y in Filter.comap embedConfig (nhds (embedConfig X)),
        |Y.pairTest (bumpCutoff R) - X.pairTest (bumpCutoff R)| < 1 := by
      have hopen : IsOpen {v : (ℕ × ℕ) → ℝ | |v (R, 0) - embedConfig X (R, 0)| < 1} :=
        isOpen_lt ((continuous_apply (R, 0)).sub continuous_const).abs continuous_const
      refine Filter.mem_comap.mpr ⟨{v | |v (R, 0) - embedConfig X (R, 0)| < 1},
        hopen.mem_nhds (by simp), fun Y hY => ?_⟩
      simpa [embedConfig, testFn, bumpCutoffCc] using hY
    have hev1 : ∀ᶠ Y in Filter.comap embedConfig (nhds (embedConfig X)),
        |Y.pairTest gCc.1 - X.pairTest gCc.1| < ε / 3 := by
      have hopen : IsOpen {v : (ℕ × ℕ) → ℝ | |v (R, m + 1) - embedConfig X (R, m + 1)| < ε / 3} :=
        isOpen_lt ((continuous_apply (R, m + 1)).sub continuous_const).abs continuous_const
      refine Filter.mem_comap.mpr ⟨{v | |v (R, m + 1) - embedConfig X (R, m + 1)| < ε / 3},
        hopen.mem_nhds (by simp [hε]), fun Y hY => ?_⟩
      simpa [embedConfig, gCc] using hY
    filter_upwards [hev0, hev1] with Y hY0 hY1
    rw [Function.comp_apply, id_eq, Real.dist_eq]
    have hYM : Y.pairTest (bumpCutoff R) < M := by
      have := (abs_lt.mp hY0).2
      dsimp only [M]
      linarith
    have hXM : X.pairTest (bumpCutoff R) < M := by
      dsimp only [M]; linarith
    have hY_diff : |Y.pairTest gCc.1 - Y.pairTest f.1| ≤ δ * Y.pairTest (bumpCutoff R) :=
      hdiff_bound Y
    have hX_diff : |X.pairTest gCc.1 - X.pairTest f.1| ≤ δ * X.pairTest (bumpCutoff R) :=
      hdiff_bound X
    have hδM : δ * M = ε / 3 := by
      dsimp only [δ]
      field_simp [hM_pos.ne']
    have hY_lt : |Y.pairTest gCc.1 - Y.pairTest f.1| < ε / 3 := by
      have : δ * Y.pairTest (bumpCutoff R) < δ * M := mul_lt_mul_of_pos_left hYM hδ_pos
      linarith
    have hX_lt : |X.pairTest gCc.1 - X.pairTest f.1| < ε / 3 := by
      have : δ * X.pairTest (bumpCutoff R) < δ * M := mul_lt_mul_of_pos_left hXM hδ_pos
      linarith
    have htri : |Y.pairTest f.1 - X.pairTest f.1| ≤
        |Y.pairTest gCc.1 - Y.pairTest f.1| + |Y.pairTest gCc.1 - X.pairTest gCc.1| +
          |X.pairTest gCc.1 - X.pairTest f.1| := by
      have h1 : Y.pairTest f.1 - X.pairTest f.1 =
          -(Y.pairTest gCc.1 - Y.pairTest f.1) +
            ((Y.pairTest gCc.1 - X.pairTest gCc.1) + (X.pairTest gCc.1 - X.pairTest f.1)) := by ring
      rw [h1]
      calc |-(Y.pairTest gCc.1 - Y.pairTest f.1) +
              ((Y.pairTest gCc.1 - X.pairTest gCc.1) + (X.pairTest gCc.1 - X.pairTest f.1))|
          ≤ |-(Y.pairTest gCc.1 - Y.pairTest f.1)| +
              |(Y.pairTest gCc.1 - X.pairTest gCc.1) + (X.pairTest gCc.1 - X.pairTest f.1)| :=
            abs_add_le _ _
        _ ≤ |Y.pairTest gCc.1 - Y.pairTest f.1| +
              (|Y.pairTest gCc.1 - X.pairTest gCc.1| + |X.pairTest gCc.1 - X.pairTest f.1|) := by
            rw [abs_neg]
            gcongr
            exact abs_add_le _ _
        _ = _ := by ring
    linarith

private lemma injective_embedConfig : Function.Injective embedConfig := by
  intro X Y hXY
  have hnhds : nhds X = nhds Y := by
    rw [isInducing_embedConfig.nhds_eq_comap, isInducing_embedConfig.nhds_eq_comap, hXY]
  have hpair : ∀ f : CcE4, X.pairTest f.1 = Y.pairTest f.1 := by
    intro f
    have h1 : Tendsto (fun Z : CountingConfig => Z.pairTest f.1) (nhds X) (nhds (X.pairTest f.1)) :=
      (continuous_pairTest f).continuousAt
    have h2 : Tendsto (fun Z : CountingConfig => Z.pairTest f.1) (nhds X) (nhds (Y.pairTest f.1)) := by
      rw [hnhds]
      exact (continuous_pairTest f).continuousAt
    exact tendsto_nhds_unique h1 h2
  cases X with | mk multX lfX =>
  cases Y with | mk multY lfY =>
  congr 1
  funext x
  let S : Finset E4 := ((⟨multX, lfX⟩ : CountingConfig).finite_ball x 1).toFinset ∪
    ((⟨multY, lfY⟩ : CountingConfig).finite_ball x 1).toFinset
  let S' : Finset E4 := S.erase x
  let r : ℝ := if h : S'.Nonempty then min 1 (S'.inf' h (fun y => ‖y - x‖)) / 2 else 1 / 2
  have hr_pos : 0 < r := by
    dsimp only [r]
    split_ifs with h
    · have hinf : 0 < S'.inf' h (fun y => ‖y - x‖) := by
        rw [Finset.lt_inf'_iff]
        intro y hy
        exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hy))
      have : 0 < min 1 (S'.inf' h (fun y => ‖y - x‖)) := lt_min zero_lt_one hinf
      linarith
    · norm_num
  have hr_le_one : r ≤ 1 := by
    dsimp only [r]
    split_ifs with h
    · have := min_le_left (1 : ℝ) (S'.inf' h (fun y => ‖y - x‖))
      linarith
    · norm_num
  have hr_sep : ∀ y : E4, y ≠ x → (multX y ≠ 0 ∨ multY y ≠ 0) → r ≤ ‖y - x‖ := by
    intro y hyx hne
    by_cases h1 : ‖y - x‖ < 1
    · have hyS' : y ∈ S' := by
        rw [Finset.mem_erase]
        refine ⟨hyx, Finset.mem_union.mpr ?_⟩
        rcases hne with hX | hY
        · left; rw [Set.Finite.mem_toFinset]; exact ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact h1, hX⟩
        · right; rw [Set.Finite.mem_toFinset]; exact ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact h1, hY⟩
      have hne' : S'.Nonempty := ⟨y, hyS'⟩
      have hle : S'.inf' hne' (fun z => ‖z - x‖) ≤ ‖y - x‖ := Finset.inf'_le _ hyS'
      dsimp only [r]
      simp only [hne', ↓reduceDIte]
      have hmin := min_le_right (1 : ℝ) (S'.inf' hne' (fun z => ‖z - x‖))
      linarith [norm_nonneg (y - x)]
    · push Not at h1
      linarith
  let tent : E4 → ℝ := fun y => max 0 (1 - ‖y - x‖ / r)
  have htent_cont : Continuous tent :=
    continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).norm.div_const r))
  have htent_supp : HasCompactSupport tent := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r) ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hgt
    push Not at hgt
    apply hy
    have : 1 - ‖y - x‖ / r ≤ 0 := by
      have : 1 ≤ ‖y - x‖ / r := (one_le_div hr_pos).mpr hgt.le
      linarith
    simp [tent, max_eq_left this]
  have htent_eq : ∀ (Z : CountingConfig), (∀ y, y ≠ x → Z.mult y ≠ 0 → r ≤ ‖y - x‖) →
      Z.pairTest tent = (Z.mult x : ℝ) := by
    intro Z hZ
    unfold CountingConfig.pairTest
    rw [tsum_eq_single x]
    · simp [tent]
    · intro y hyx
      by_cases hm : Z.mult y = 0
      · simp [hm]
      · have hge := hZ y hyx hm
        have h1 : 1 ≤ ‖y - x‖ / r := (one_le_div hr_pos).mpr hge
        have : tent y = 0 := by simp [tent, max_eq_left (show 1 - ‖y - x‖ / r ≤ 0 by linarith)]
        simp [this]
  have hXeq := htent_eq ⟨multX, lfX⟩ (fun y hyx hm => hr_sep y hyx (Or.inl hm))
  have hYeq := htent_eq ⟨multY, lfY⟩ (fun y hyx hm => hr_sep y hyx (Or.inr hm))
  have heq := hpair ⟨tent, htent_cont, htent_supp⟩
  rw [hXeq, hYeq] at heq
  exact_mod_cast heq

private lemma isEmbedding_embedConfig : Topology.IsEmbedding embedConfig :=
  ⟨isInducing_embedConfig, injective_embedConfig⟩

private instance instT2SpaceCountingConfig : T2Space CountingConfig :=
  isEmbedding_embedConfig.t2Space

private instance instRegularSpaceCountingConfig : RegularSpace CountingConfig :=
  isInducing_embedConfig.regularSpace

private instance instSecondCountableTopologyCountingConfig :
    SecondCountableTopology CountingConfig :=
  isInducing_embedConfig.secondCountableTopology

private instance instSeparableSpaceCountingConfig :
    TopologicalSpace.SeparableSpace CountingConfig :=
  inferInstance

private instance instMetrizableSpaceCountingConfig :
    TopologicalSpace.MetrizableSpace CountingConfig :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable CountingConfig

/-! ### Compact Subsets `K_B` in the Vague Topology -/

/-- Bounded-count sets `K_B = { X | ∀ n, X.countInBall (n + 1) ≤ B n }`. -/
private def countBoundSet (B : ℕ → ℕ) : Set CountingConfig :=
  {X : CountingConfig | ∀ n : ℕ, X.countInBall (n + 1 : ℝ) ≤ B n}

private lemma isClosed_countBoundSet (B : ℕ → ℕ) : IsClosed (countBoundSet B) := by
  have heq : countBoundSet B = ⋂ n : ℕ, {X : CountingConfig | X.countInBall (n + 1 : ℝ) ≤ B n} := by
    ext X; simp [countBoundSet]
  rw [heq]
  exact isClosed_iInter fun n => isClosed_countInBall_le (n + 1 : ℝ) (B n)

/-- Evaluate a function `f : E4 → ℝ` on `closedBall 0 n ⊕ Unit`, returning `0` on `inr ()`. -/
private def evalSum {n : ℕ} (f : E4 → ℝ) : (Metric.closedBall (0 : E4) (n : ℝ) ⊕ Unit) → ℝ :=
  Sum.elim (f ∘ Subtype.val) (fun _ => 0)

private lemma continuous_evalSum {n : ℕ} {f : E4 → ℝ} (hf : Continuous f) :
    Continuous (evalSum (n := n) f) :=
  (hf.comp continuous_subtypeVal).sumElim continuous_const

/-- Encode all occurrences (with multiplicity) of `X` in `closedBall 0 n` into a fixed-length tuple. -/
private noncomputable def encodeClosedBall (B : ℕ → ℕ) (X : CountingConfig) (n : ℕ) :
    Fin (B n) → (Metric.closedBall (0 : E4) (n : ℝ) ⊕ Unit) :=
  let L : List E4 :=
    (X.finite_closedBall 0 (n : ℝ)).toFinset.toList.flatMap fun x => List.replicate (X.mult x) x
  fun i =>
    if h : i.1 < L.length then
      Sum.inl ⟨L[i.1], by
        have hmem : L[i.1] ∈ L := List.getElem_mem h
        rw [List.mem_flatMap] at hmem
        obtain ⟨x, hx1, hx2⟩ := hmem
        rw [Finset.mem_toList, Set.Finite.mem_toFinset] at hx1
        rw [List.mem_replicate] at hx2
        rw [hx2.2]
        exact hx1.1⟩
    else
      Sum.inr ()

private lemma countInClosedBall_le_countInBall (X : CountingConfig) (n : ℕ) :
    X.countInClosedBall 0 (n : ℝ) ≤ X.countInBall (n + 1 : ℝ) := by
  unfold CountingConfig.countInClosedBall CountingConfig.countInBall
  refine Finset.sum_le_sum_of_subset ?_
  intro x hx
  rw [Set.Finite.mem_toFinset] at hx ⊢
  refine ⟨?_, hx.2⟩
  rw [Metric.mem_ball, dist_zero_right]
  have h1 := Metric.mem_closedBall.mp hx.1
  rw [dist_zero_right] at h1
  linarith

private lemma list_sum_flatMap_real {α : Type*} (l : List α) (g : α → List ℝ) :
    (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma pairTest_eq_sum_encodeClosedBall (B : ℕ → ℕ) {X : CountingConfig}
    {n : ℕ} (hXn : X.countInBall (n + 1 : ℝ) ≤ B n) {f : E4 → ℝ} (hf : ∀ x, (n : ℝ) ≤ ‖x‖ → f x = 0) :
    X.pairTest f = ∑ i : Fin (B n), evalSum f (encodeClosedBall B X n i) := by
  set L : List E4 :=
    (X.finite_closedBall 0 (n : ℝ)).toFinset.toList.flatMap fun x => List.replicate (X.mult x) x
  have hL_len : L.length = X.countInClosedBall 0 (n : ℝ) := by
    dsimp only [L]
    unfold CountingConfig.countInClosedBall
    rw [List.length_flatMap]
    simp only [List.length_replicate]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  have hL_le : L.length ≤ B n := by
    rw [hL_len]
    exact le_trans (countInClosedBall_le_countInBall X n) hXn
  have hrhs : ∑ i : Fin (B n), evalSum f (encodeClosedBall B X n i) = (L.map f).sum := by
    have hsplit : ∑ i : Fin (B n), evalSum f (encodeClosedBall B X n i) =
        ∑ i : Fin (B n), if h : i.1 < L.length then f L[i.1] else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold encodeClosedBall evalSum
      dsimp only [L]
      split_ifs <;> rfl
    rw [hsplit]
    have hfin : (∑ i : Fin (B n), if h : i.1 < L.length then f L[i.1] else 0) =
        ∑ j : Fin L.length, f L[j.1] := by
      have hfilt : (∑ i : Fin (B n), if h : i.1 < L.length then f L[i.1] else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (B n) => i.1 < L.length),
            if h : i.1 < L.length then f L[i.1] else 0 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi]
      rw [hfilt]
      symm
      refine Finset.sum_nbij (fun j : Fin L.length => (⟨j.1, lt_of_lt_of_le j.2 hL_le⟩ : Fin (B n)))
        ?_ ?_ ?_ ?_
      · intro j _; simp [j.2]
      · intro j₁ _ j₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.1, hi⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
      · intro j _; simp [j.2]
    rw [hfin]
    have hsum_list : (L.map f).sum = ∑ j : Fin (L.map f).length, (L.map f)[j.1] :=
      (Fin.sum_univ_getElem (L.map f)).symm
    rw [hsum_list]
    refine Finset.sum_nbij (fun j : Fin L.length => (⟨j.1, by simp [j.2]⟩ : Fin (L.map f).length))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.1, by simpa using j.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
      (fun j _ => by simp)
  rw [hrhs, pairTest_eq_sum_closedBall X (R := (n : ℝ)) (fun x hx => hf x hx.le)]
  dsimp only [L]
  rw [List.map_flatMap, list_sum_flatMap_real]
  have hmap : ((X.finite_closedBall 0 (n : ℝ)).toFinset.toList.map fun x =>
        ((List.replicate (X.mult x) x).map f).sum) =
      ((X.finite_closedBall 0 (n : ℝ)).toFinset.toList.map fun x => (X.mult x : ℝ) * f x) := by
    refine List.map_congr_left fun x _ => ?_
    rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  rw [hmap, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Compactness of `countBoundSet B` in the vague topology on `CountingConfig`. -/
private lemma isCompact_countBoundSet (B : ℕ → ℕ) : IsCompact (countBoundSet B) := by
  rw [isCompact_iff_isSeqCompact]
  intro X hX
  let E : Type := ∀ n : ℕ, Fin (B n) → (Metric.closedBall (0 : E4) (n : ℝ) ⊕ Unit)
  have : ∀ n : ℕ, SecondCountableTopology (Metric.closedBall (0 : E4) (n : ℝ) ⊕ Unit) :=
    fun _ => inferInstance
  have : ∀ n : ℕ, SecondCountableTopology (Fin (B n) → (Metric.closedBall (0 : E4) (n : ℝ) ⊕ Unit)) :=
    fun _ => inferInstance
  have hscE : SecondCountableTopology E := inferInstance
  have : FirstCountableTopology E := @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology E _ hscE
  let seq : ℕ → E := fun k n => encodeClosedBall B (X k) n
  have hcompE : IsCompact (Set.univ : Set E) := isCompact_univ
  obtain ⟨Llim, -, ψ, hψ_mono, hψ_lim⟩ := hcompE.tendsto_subseq (fun k => Set.mem_univ (seq k))
  have hlim_pair : ∀ (n : ℕ) (f : CcE4), (∀ x, (n : ℝ) ≤ ‖x‖ → f.1 x = 0) →
      Tendsto (fun k => (X (ψ k)).pairTest f.1) atTop
        (nhds (∑ i : Fin (B n), evalSum f.1 (Llim n i))) := by
    intro n f hf
    have heq : (fun k => (X (ψ k)).pairTest f.1) =
        fun k => ∑ i : Fin (B n), evalSum f.1 (seq (ψ k) n i) := by
      funext k
      exact pairTest_eq_sum_encodeClosedBall B (hX (ψ k) n) hf
    rw [heq]
    have hcont_sum : Continuous (fun e : E => ∑ i : Fin (B n), evalSum f.1 (e n i)) := by
      have hterm : ∀ i : Fin (B n), Continuous (fun e : E => evalSum f.1 (e n i)) := fun i =>
        (continuous_evalSum f.2.1).comp ((continuous_apply i).comp (continuous_apply n))
      have hgen : ∀ s : Finset (Fin (B n)), Continuous (fun e : E => ∑ i ∈ s, evalSum f.1 (e n i)) := by
        intro s
        refine Finset.induction_on s (by simpa using continuous_const) fun a s ha ih => ?_
        have : (fun e : E => ∑ i ∈ insert a s, evalSum f.1 (e n i)) =
            fun e : E => evalSum f.1 (e n a) + ∑ i ∈ s, evalSum f.1 (e n i) := by
          funext e; exact Finset.sum_insert ha
        rw [this]
        exact (hterm a).add ih
      exact hgen Finset.univ
    exact (hcont_sum.continuousAt).tendsto.comp hψ_lim
  let multAt (n : ℕ) (x : E4) (hx : x ∈ Metric.closedBall (0 : E4) (n : ℝ)) : ℕ := by
    classical
    exact (Finset.univ.filter fun i : Fin (B n) => Llim n i = Sum.inl ⟨x, hx⟩).card
  have hmult_indep : ∀ (n₁ n₂ : ℕ) (x : E4) (h1 : ‖x‖ < (n₁ : ℝ)) (h2 : ‖x‖ < (n₂ : ℝ)),
      multAt n₁ x (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h1.le)) =
      multAt n₂ x (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h2.le)) := by
    classical
    intro n₁ n₂ x h1 h2
    let pts1 : Finset E4 := Finset.univ.biUnion fun i : Fin (B n₁) =>
      match Llim n₁ i with | Sum.inl y => {y.1} | Sum.inr _ => ∅
    let pts2 : Finset E4 := Finset.univ.biUnion fun i : Fin (B n₂) =>
      match Llim n₂ i with | Sum.inl y => {y.1} | Sum.inr _ => ∅
    let others : Finset E4 := (pts1 ∪ pts2).erase x
    let gap : ℝ := min ((n₁ : ℝ) - ‖x‖) ((n₂ : ℝ) - ‖x‖)
    have hgap_pos : 0 < gap := lt_min (by linarith) (by linarith)
    let r : ℝ := if h : others.Nonempty then min gap (others.inf' h (fun y => ‖y - x‖)) / 2 else gap / 2
    have hr_pos : 0 < r := by
      dsimp only [r]
      split_ifs with h
      · have hinf : 0 < others.inf' h (fun y => ‖y - x‖) := by
          rw [Finset.lt_inf'_iff]
          intro y hy
          exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hy))
        have := lt_min hgap_pos hinf
        linarith
      · linarith
    have hr_lt_gap : r < gap := by
      dsimp only [r]
      split_ifs with h
      · have := min_le_left gap (others.inf' h (fun y => ‖y - x‖))
        linarith
      · linarith
    let tentFun : E4 → ℝ := fun y => max 0 (1 - ‖y - x‖ / r)
    have htent_cont : Continuous tentFun :=
      continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).norm.div_const r))
    have htent_supp : HasCompactSupport tentFun := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r) ?_
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm]
      by_contra hgt
      push Not at hgt
      apply hy
      have : 1 ≤ ‖y - x‖ / r := (one_le_div hr_pos).mpr hgt.le
      simp [tentFun, max_eq_left (show 1 - ‖y - x‖ / r ≤ 0 by linarith)]
    let tent : CcE4 := ⟨tentFun, htent_cont, htent_supp⟩
    have htent_zero_n : ∀ (m : ℕ), r < (m : ℝ) - ‖x‖ → ∀ y, (m : ℝ) ≤ ‖y‖ → tent.1 y = 0 := by
      intro m hm y hy
      have hdist : r ≤ ‖y - x‖ := by
        have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
          calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
            _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        linarith
      have : 1 ≤ ‖y - x‖ / r := (one_le_div hr_pos).mpr hdist
      simp [tent, tentFun, max_eq_left (show 1 - ‖y - x‖ / r ≤ 0 by linarith)]
    have heval1 : ∑ i : Fin (B n₁), evalSum tent.1 (Llim n₁ i) =
        (multAt n₁ x (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h1.le)) : ℝ) := by
      have hterm : ∀ i : Fin (B n₁), evalSum tent.1 (Llim n₁ i) =
          if Llim n₁ i = Sum.inl ⟨x, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h1.le)⟩
          then 1 else 0 := by
        intro i
        cases hLi : Llim n₁ i with
        | inr u => simp [evalSum]
        | inl y =>
          by_cases hyx : y.1 = x
          · have hy_eq : y = ⟨x, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h1.le)⟩ :=
              Subtype.ext hyx
            simp [evalSum, hy_eq, tent, tentFun]
          · have hne : ¬ ((Sum.inl y : Metric.closedBall (0 : E4) (n₁ : ℝ) ⊕ Unit) =
                Sum.inl ⟨x, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h1.le)⟩) :=
              fun h => hyx (congrArg Subtype.val (Sum.inl.inj h))
            rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
            have hy_mem : y.1 ∈ others := by
              rw [Finset.mem_erase]
              refine ⟨hyx, Finset.mem_union_left _ ?_⟩
              rw [Finset.mem_biUnion]
              exact ⟨i, Finset.mem_univ _, by rw [hLi]; simp⟩
            have hne_oth : others.Nonempty := ⟨y.1, hy_mem⟩
            have hr_le : r ≤ ‖y.1 - x‖ := by
              dsimp only [r]
              simp only [hne_oth, ↓reduceDIte]
              have hle1 := min_le_right gap (others.inf' hne_oth (fun z => ‖z - x‖))
              have hle2 := Finset.inf'_le (f := fun z : E4 => ‖z - x‖) hy_mem
              linarith [norm_nonneg (y.1 - x)]
            have : 1 ≤ ‖y.1 - x‖ / r := (one_le_div hr_pos).mpr hr_le
            simp [evalSum, tent, tentFun, max_eq_left (show 1 - ‖y.1 - x‖ / r ≤ 0 by linarith)]
      simp_rw [hterm, Finset.sum_boole]
      rfl
    have heval2 : ∑ i : Fin (B n₂), evalSum tent.1 (Llim n₂ i) =
        (multAt n₂ x (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h2.le)) : ℝ) := by
      have hterm : ∀ i : Fin (B n₂), evalSum tent.1 (Llim n₂ i) =
          if Llim n₂ i = Sum.inl ⟨x, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h2.le)⟩
          then 1 else 0 := by
        intro i
        cases hLi : Llim n₂ i with
        | inr u => simp [evalSum]
        | inl y =>
          by_cases hyx : y.1 = x
          · have hy_eq : y = ⟨x, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h2.le)⟩ :=
              Subtype.ext hyx
            simp [evalSum, hy_eq, tent, tentFun]
          · have hne : ¬ ((Sum.inl y : Metric.closedBall (0 : E4) (n₂ : ℝ) ⊕ Unit) =
                Sum.inl ⟨x, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h2.le)⟩) :=
              fun h => hyx (congrArg Subtype.val (Sum.inl.inj h))
            rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
            have hy_mem : y.1 ∈ others := by
              rw [Finset.mem_erase]
              refine ⟨hyx, Finset.mem_union_right _ ?_⟩
              rw [Finset.mem_biUnion]
              exact ⟨i, Finset.mem_univ _, by rw [hLi]; simp⟩
            have hne_oth : others.Nonempty := ⟨y.1, hy_mem⟩
            have hr_le : r ≤ ‖y.1 - x‖ := by
              dsimp only [r]
              simp only [hne_oth, ↓reduceDIte]
              have hle1 := min_le_right gap (others.inf' hne_oth (fun z => ‖z - x‖))
              have hle2 := Finset.inf'_le (f := fun z : E4 => ‖z - x‖) hy_mem
              linarith [norm_nonneg (y.1 - x)]
            have : 1 ≤ ‖y.1 - x‖ / r := (one_le_div hr_pos).mpr hr_le
            simp [evalSum, tent, tentFun, max_eq_left (show 1 - ‖y.1 - x‖ / r ≤ 0 by linarith)]
      simp_rw [hterm, Finset.sum_boole]
      rfl
    have hlim1 := hlim_pair n₁ tent (htent_zero_n n₁ (lt_of_lt_of_le hr_lt_gap (min_le_left _ _)))
    have hlim2 := hlim_pair n₂ tent (htent_zero_n n₂ (lt_of_lt_of_le hr_lt_gap (min_le_right _ _)))
    have heqR := tendsto_nhds_unique hlim1 hlim2
    rw [heval1, heval2] at heqR
    exact_mod_cast heqR
  let Xlim : CountingConfig :=
    { mult := fun x =>
        multAt (Nat.floor ‖x‖ + 1) x
          (Metric.mem_closedBall.mpr (by
            rw [dist_zero_right]
            push_cast
            exact (Nat.lt_floor_add_one ‖x‖).le))
      locallyFinite := fun R => by
        classical
        let n : ℕ := Nat.ceil (max R 0) + 1
        let pts : Finset E4 := Finset.univ.biUnion fun i : Fin (B n) =>
          match Llim n i with | Sum.inl y => {y.1} | Sum.inr _ => ∅
        refine pts.finite_toSet.subset fun x hx => ?_
        have hx1 : x ∈ Metric.ball (0 : E4) R := hx.1
        rw [Metric.mem_ball, dist_zero_right] at hx1
        have hxn : ‖x‖ < (n : ℝ) := by
          dsimp only [n]
          push_cast
          have h1 : R ≤ (Nat.ceil (max R 0) : ℝ) := le_trans (le_max_left R 0) (Nat.le_ceil _)
          linarith
        have heq_m := hmult_indep (Nat.floor ‖x‖ + 1) n x
          (by push_cast; exact Nat.lt_floor_add_one ‖x‖) hxn
        have hpos : 0 < multAt n x (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hxn.le)) := by
          rw [← heq_m]
          exact Nat.pos_of_ne_zero hx.2
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_coe, Finset.mem_biUnion]
        exact ⟨i, Finset.mem_univ _, by rw [hi.2]; simp⟩ }
  have hconv : Tendsto (X ∘ ψ) atTop (nhds Xlim) := by
    rw [nhds_induced, Filter.tendsto_comap_iff, tendsto_pi_nhds]
    intro f
    obtain ⟨R0, hR0⟩ := f.2.2.isCompact.isBounded.subset_closedBall (0 : E4)
    let n : ℕ := Nat.ceil (max R0 0) + 1
    have hf_zero : ∀ x, (n : ℝ) ≤ ‖x‖ → f.1 x = 0 := fun x hx => by
      by_contra hne
      have hmem := Metric.mem_closedBall.mp (hR0 (subset_tsupport _ hne))
      rw [dist_zero_right] at hmem
      have h1 : R0 ≤ (Nat.ceil (max R0 0) : ℝ) := le_trans (le_max_left R0 0) (Nat.le_ceil _)
      dsimp only [n] at hx
      push_cast at hx
      linarith
    have hXlim_eq : Xlim.pairTest f.1 = ∑ i : Fin (B n), evalSum f.1 (Llim n i) := by
      classical
      rw [pairTest_eq_sum_ball Xlim hf_zero]
      let I_ball : Finset (Fin (B n)) := Finset.univ.filter fun i =>
        match Llim n i with
        | Sum.inl y => y.1 ∈ Metric.ball (0 : E4) (n : ℝ)
        | Sum.inr _ => False
      have hsum_restrict : ∑ i : Fin (B n), evalSum f.1 (Llim n i) =
          ∑ i ∈ I_ball, evalSum f.1 (Llim n i) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        simp only [I_ball, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases hLi : Llim n i with
        | inr u => rfl
        | inl y =>
          simp only [hLi, Metric.mem_ball, dist_zero_right, not_lt] at hi
          exact hf_zero y.1 hi
      rw [hsum_restrict]
      let toPt : Fin (B n) → E4 := fun i =>
        match Llim n i with | Sum.inl y => y.1 | Sum.inr _ => 0
      have hmaps : ∀ i ∈ I_ball, toPt i ∈ (Xlim.locallyFinite (n : ℝ)).toFinset := by
        intro i hi
        simp only [I_ball, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases hLi : Llim n i with
        | inr u => simp [hLi] at hi
        | inl y =>
          simp only [hLi] at hi
          rw [Set.Finite.mem_toFinset]
          have hyn : ‖y.1‖ < (n : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hi
          refine ⟨by simp [toPt, hLi, hi], ?_⟩
          have heqm := hmult_indep (Nat.floor ‖y.1‖ + 1) n y.1
            (by push_cast; exact Nat.lt_floor_add_one ‖y.1‖) hyn
          change multAt (Nat.floor ‖toPt i‖ + 1) (toPt i) _ ≠ 0
          simp only [toPt, hLi]
          rw [heqm]
          have hmem : i ∈ Finset.univ.filter (fun j : Fin (B n) =>
              Llim n j = Sum.inl ⟨y.1, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hyn.le)⟩) := by
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hLi⟩
          exact (Finset.card_pos.mpr ⟨i, hmem⟩).ne'
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Set.Finite.mem_toFinset] at hx
      have hxn : ‖x‖ < (n : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
      have hfib : I_ball.filter (fun i => toPt i = x) =
          Finset.univ.filter (fun i : Fin (B n) =>
            Llim n i = Sum.inl ⟨x, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hxn.le)⟩) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, I_ball, toPt]
        cases hLi : Llim n i with
        | inr u => simp
        | inl y =>
          constructor
          · rintro ⟨_, rfl⟩; rfl
          · intro h
            have hyx : y.1 = x := congrArg Subtype.val (Sum.inl.inj h)
            exact ⟨by dsimp only; rw [hyx]; exact hx.1, hyx⟩
      rw [hfib]
      have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin (B n) =>
          Llim n i = Sum.inl ⟨x, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hxn.le)⟩),
          evalSum f.1 (Llim n i) = f.1 x := by
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
        rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have heqm := hmult_indep (Nat.floor ‖x‖ + 1) n x
        (by push_cast; exact Nat.lt_floor_add_one ‖x‖) hxn
      exact_mod_cast heqm
    rw [hXlim_eq]
    exact hlim_pair n f hf_zero
  have hXlim_mem : Xlim ∈ countBoundSet B :=
    (isClosed_countBoundSet B).mem_of_tendsto hconv (Eventually.of_forall fun k => hX (ψ k))
  exact ⟨Xlim, hXlim_mem, ψ, hψ_mono, hconv⟩

/-! ### Measurability of Local Counts and Tightness of `recenteredLaw` -/

private lemma measurable_countInBall (M : ℝ) :
    Measurable (fun X : CountingConfig => X.countInBall M) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun k _ => ?_
  have heq : (fun X : CountingConfig => X.countInBall M) ⁻¹' {k} =
      if k = 0 then {X : CountingConfig | X.countInBall M ≤ 0}
      else {X : CountingConfig | X.countInBall M ≤ k} \
        {X : CountingConfig | X.countInBall M ≤ k - 1} := by
    ext X
    split_ifs with hk
    · subst hk; simp
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      omega
  rw [heq]
  split_ifs
  · exact (isClosed_countInBall_le M 0).measurableSet
  · exact (isClosed_countInBall_le M k).measurableSet.diff
      (isClosed_countInBall_le M (k - 1)).measurableSet

/-- Exact formula for `(shiftListToConfig Y u).countInBall M` as a sum of ball indicators. -/
private lemma shiftListToConfig_countInBall (Y : List E4) (u : E4) (M : ℝ) :
    (shiftListToConfig Y u).countInBall M =
      ∑ i : Fin Y.length, Set.indicator (Metric.ball Y[i] M) (fun _ => (1 : ℕ)) u := by
  classical
  have hcard : (shiftListToConfig Y u).countInBall M =
      (Finset.univ.filter fun i : Fin Y.length => Y[i] - u ∈ Metric.ball (0 : E4) M).card := by
    let S : Finset E4 := ((shiftListToConfig Y u).locallyFinite M).toFinset
    have hmaps : ∀ i ∈ Finset.univ.filter (fun i : Fin Y.length => Y[i] - u ∈ Metric.ball (0 : E4) M),
        Y[i] - u ∈ S := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Set.Finite.mem_toFinset]
      refine ⟨hi.2, ?_⟩
      change (Y.filter (fun y => decide (y - u = Y[i] - u))).length ≠ 0
      have hmem : Y[i] ∈ Y.filter (fun y => decide (y - u = Y[i] - u)) := by
        rw [List.mem_filter, decide_eq_true_eq]
        exact ⟨List.getElem_mem i.2, rfl⟩
      exact (List.length_pos_of_mem hmem).ne'
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hfib]
    unfold CountingConfig.countInBall
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Set.Finite.mem_toFinset] at hx
    have hfilt : (Finset.univ.filter fun i : Fin Y.length => Y[i] - u ∈ Metric.ball (0 : E4) M).filter
        (fun i => Y[i] - u = x) =
        Finset.univ.filter (fun i : Fin Y.length => Y[i] - u = x) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hx.1, h⟩⟩
    rw [hfilt]
    change (Y.filter (fun y => decide (y - u = x))).length = _
    clear hfib hmaps hfilt S hx
    induction Y with
    | nil => simp
    | cons a l ih =>
      have hfin : (Finset.univ.filter (fun i : Fin (a :: l).length => (a :: l)[i] - u = x)).card =
          (if a - u = x then 1 else 0) +
          (Finset.univ.filter (fun i : Fin l.length => l[i] - u = x)).card := by
        rw [Fin.univ_succ, Finset.filter_cons]
        by_cases ha : a - u = x
        · simp [ha, Finset.filter_map, add_comm]
        · simp [ha, Finset.filter_map]
      rw [hfin, ← ih, List.filter_cons]
      by_cases ha : a - u = x
      · simp [ha, add_comm]
      · simp [ha]
  rw [hcard, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiff : ‖Y[i] - u‖ < M ↔ u ∈ Metric.ball Y[i] M := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  by_cases hu : u ∈ Metric.ball Y[i] M
  · have hmem : Y[i] - u ∈ Metric.ball (0 : E4) M := by
      simpa [Metric.mem_ball, dist_zero_right] using hiff.mpr hu
    rw [Set.indicator_of_mem hu]
    simp only [hmem, ↓reduceIte]
  · have hnmem : Y[i] - u ∉ Metric.ball (0 : E4) M := by
      simpa [Metric.mem_ball, dist_zero_right] using mt hiff.mp hu
    rw [Set.indicator_of_notMem hu]
    simp only [hnmem, ↓reduceIte]

/-- Uniform first-moment bound for `countInBall M` under `recenteredLaw Y R`. -/
private lemma lintegral_countInBall_recenteredLaw_le (Y : List E4) {R M : ℝ}
    (hR : 0 < R) (_hM : 0 < M) :
    ∫⁻ X, ((X.countInBall M : ℕ) : ℝ≥0∞) ∂(recenteredLaw Y R) ≤
      ENNReal.ofReal (((Y.length : ℝ) / volume.real (Metric.ball (0 : E4) R)) *
        volume.real (Metric.ball (0 : E4) M)) := by
  unfold recenteredLaw
  have hmeas_enn : Measurable (fun X : CountingConfig => ((X.countInBall M : ℕ) : ℝ≥0∞)) :=
    measurable_from_top.comp (measurable_countInBall M)
  rw [lintegral_map hmeas_enn (continuous_shiftListToConfig Y).measurable]
  have hrew : (fun u : E4 => (((shiftListToConfig Y u).countInBall M : ℕ) : ℝ≥0∞)) =
      fun u : E4 => ∑ i : Fin Y.length, Set.indicator (Metric.ball Y[i] M) (fun _ => (1 : ℝ≥0∞)) u := by
    funext u
    rw [shiftListToConfig_countInBall, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hu : u ∈ Metric.ball Y[i] M
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, Nat.cast_one]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, Nat.cast_zero]
  rw [hrew]
  have hsum_lint : ∀ s : Finset (Fin Y.length),
      ∫⁻ u, ∑ i ∈ s, Set.indicator (Metric.ball Y[i] M) (fun _ => (1 : ℝ≥0∞)) u ∂(uniformBallMeasure R) =
        ∑ i ∈ s, ∫⁻ u, Set.indicator (Metric.ball Y[i] M) (fun _ => (1 : ℝ≥0∞)) u ∂(uniformBallMeasure R) := by
    intro s
    classical
    refine Finset.induction_on s (by simp) fun a s ha ih => ?_
    have h1 : (fun u : E4 => ∑ i ∈ insert a s, Set.indicator (Metric.ball Y[i] M) (fun _ => (1 : ℝ≥0∞)) u) =
        fun u : E4 => Set.indicator (Metric.ball Y[a] M) (fun _ => (1 : ℝ≥0∞)) u +
          ∑ i ∈ s, Set.indicator (Metric.ball Y[i] M) (fun _ => (1 : ℝ≥0∞)) u := by
      funext u; exact Finset.sum_insert ha
    rw [h1, lintegral_add_left (measurable_const.indicator Metric.isOpen_ball.measurableSet),
      ih, Finset.sum_insert ha]
  rw [hsum_lint Finset.univ]
  have hterm : ∀ i : Fin Y.length,
      ∫⁻ u, Set.indicator (Metric.ball Y[i] M) (fun _ => (1 : ℝ≥0∞)) u ∂(uniformBallMeasure R) ≤
        (volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M) := by
    intro i
    rw [lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_const, one_mul,
      Measure.restrict_apply_univ]
    unfold uniformBallMeasure
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc volume (Metric.ball Y[i] M ∩ Metric.ball (0 : E4) R)
        ≤ volume (Metric.ball Y[i] M) := measure_mono Set.inter_subset_left
      _ = volume (Metric.ball (0 : E4) M) := by
          rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
  calc ∑ i : Fin Y.length,
        ∫⁻ u, Set.indicator (Metric.ball Y[i] M) (fun _ => (1 : ℝ≥0∞)) u ∂(uniformBallMeasure R)
      ≤ ∑ _i : Fin Y.length,
        (volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (Y.length : ℝ≥0∞) * ((volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M)) := by
        simp [nsmul_eq_mul]
    _ = ENNReal.ofReal (((Y.length : ℝ) / volume.real (Metric.ball (0 : E4) R)) *
          volume.real (Metric.ball (0 : E4) M)) := by
        have hvolR_pos : 0 < volume.real (Metric.ball (0 : E4) R) :=
          ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hR).ne' measure_ball_lt_top.ne
        have hvolM_nn : 0 ≤ volume.real (Metric.ball (0 : E4) M) := ENNReal.toReal_nonneg
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos hvolR_pos,
          ENNReal.ofReal_natCast, div_eq_mul_inv, mul_assoc]
        congr 1
        rw [Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne,
          Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne, mul_comm]

/-- §2 Existence of a vague subsequential weak limit for any competitive sequence satisfying `(1)`. -/
theorem exists_vague_subseq_limit
    {Y : ℕ → List E4} {R : ℕ → ℝ} {a : ℝ}
    (ha : 0 < a) (h1 : SatisfiesHyp1 Y R)
    (hcomp : Filter.limsup (fun j => ENNReal.ofReal (finiteEnergy a (Y j))) atTop ≤
      ENNReal.ofReal (energyD4 a)) :
    ∃ (φ : ℕ → ℕ) (μ : Measure CountingConfig),
      StrictMono φ ∧
      WeaklyConverges (fun k => recenteredLaw (Y (φ k)) (R (φ k))) μ := by
  obtain ⟨D0, hD0⟩ := bounded_energy_density_bddAbove ha h1 hcomp
  let D : ℝ := max D0 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right D0 1)
  have hD : ∀ j, ((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)) ≤ D :=
    fun j => le_trans (hD0 j) (le_max_left D0 1)
  let μP : ℕ → ProbabilityMeasure CountingConfig :=
    fun j => ⟨recenteredLaw (Y j) (R j), isProbabilityMeasure_recenteredLaw (Y j) (h1.1 j)⟩
  have htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure CountingConfig) : Measure CountingConfig) | ν ∈ Set.range μP} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
      by_cases htop : ε = ⊤
      · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
      · refine ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, ?_⟩
        rw [ENNReal.ofReal_toReal htop]
    let B : ℕ → ℕ := fun n =>
      Nat.ceil ((2 : ℝ) ^ (n + 1) * (D * volume.real (Metric.ball (0 : E4) (n + 1 : ℝ))) / δ)
    refine ⟨countBoundSet B, isCompact_countBoundSet B, ?_⟩
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    change recenteredLaw (Y j) (R j) (countBoundSet B)ᶜ ≤ ε
    have hcompl : (countBoundSet B)ᶜ =
        ⋃ n : ℕ, {X : CountingConfig | B n < X.countInBall (n + 1 : ℝ)} := by
      ext X
      simp [countBoundSet]
    rw [hcompl]
    calc recenteredLaw (Y j) (R j) (⋃ n : ℕ, {X : CountingConfig | B n < X.countInBall (n + 1 : ℝ)})
        ≤ ∑' n : ℕ, recenteredLaw (Y j) (R j) {X : CountingConfig | B n < X.countInBall (n + 1 : ℝ)} :=
          measure_iUnion_le _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (δ / (2 : ℝ) ^ (n + 1)) := by
          refine tsum_le_tsum fun n => ?_
          have hvol_pos : 0 < volume.real (Metric.ball (0 : E4) (n + 1 : ℝ)) :=
            ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by positivity)).ne' measure_ball_lt_top.ne
          have hmarkov : ((B n + 1 : ℕ) : ℝ≥0∞) *
              recenteredLaw (Y j) (R j) {X : CountingConfig | B n < X.countInBall (n + 1 : ℝ)} ≤
              ∫⁻ X, ((X.countInBall (n + 1 : ℝ) : ℕ) : ℝ≥0∞) ∂(recenteredLaw (Y j) (R j)) := by
            have hsub : {X : CountingConfig | B n < X.countInBall (n + 1 : ℝ)} ⊆
                {X : CountingConfig | ((B n + 1 : ℕ) : ℝ≥0∞) ≤ ((X.countInBall (n + 1 : ℝ) : ℕ) : ℝ≥0∞)} := by
              intro X hX
              simp only [Set.mem_ofPred_eq] at hX ⊢
              exact_mod_cast hX
            calc ((B n + 1 : ℕ) : ℝ≥0∞) *
                  recenteredLaw (Y j) (R j) {X : CountingConfig | B n < X.countInBall (n + 1 : ℝ)}
                ≤ ((B n + 1 : ℕ) : ℝ≥0∞) *
                  recenteredLaw (Y j) (R j) {X : CountingConfig | ((B n + 1 : ℕ) : ℝ≥0∞) ≤
                    ((X.countInBall (n + 1 : ℝ) : ℕ) : ℝ≥0∞)} := by gcongr
              _ ≤ ∫⁻ X, ((X.countInBall (n + 1 : ℝ) : ℕ) : ℝ≥0∞) ∂(recenteredLaw (Y j) (R j)) :=
                  mul_meas_ge_le_lintegral₀ (measurable_from_top.comp (measurable_countInBall _)).aemeasurable _
          have h1st := lintegral_countInBall_recenteredLaw_le (Y j) (h1.1 j) (M := (n + 1 : ℝ)) (by positivity)
          have hD_le : ENNReal.ofReal (((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)) *
              volume.real (Metric.ball (0 : E4) (n + 1 : ℝ))) ≤
              ENNReal.ofReal (D * volume.real (Metric.ball (0 : E4) (n + 1 : ℝ))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hD j) hvol_pos.le)
          have hcomb := le_trans hmarkov (le_trans h1st hD_le)
          have hB_ge : (2 : ℝ) ^ (n + 1) * (D * volume.real (Metric.ball (0 : E4) (n + 1 : ℝ))) / δ ≤
              ((B n + 1 : ℕ) : ℝ) := by
            have hceil := Nat.le_ceil
              ((2 : ℝ) ^ (n + 1) * (D * volume.real (Metric.ball (0 : E4) (n + 1 : ℝ))) / δ)
            push_cast
            linarith
          have hdiv_le : (D * volume.real (Metric.ball (0 : E4) (n + 1 : ℝ))) / ((B n + 1 : ℕ) : ℝ) ≤
              δ / (2 : ℝ) ^ (n + 1) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 := (div_le_iff₀ hδ_pos).mp hB_ge
            linarith
          have hne0 : ((B n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
          have hnetop : ((B n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          calc recenteredLaw (Y j) (R j) {X : CountingConfig | B n < X.countInBall (n + 1 : ℝ)}
              ≤ ENNReal.ofReal (D * volume.real (Metric.ball (0 : E4) (n + 1 : ℝ))) /
                  ((B n + 1 : ℕ) : ℝ≥0∞) :=
                (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop)).mpr (by rw [mul_comm]; exact hcomb)
            _ = ENNReal.ofReal ((D * volume.real (Metric.ball (0 : E4) (n + 1 : ℝ))) /
                  ((B n + 1 : ℕ) : ℝ)) := by
                rw [← ENNReal.ofReal_natCast (B n + 1), ENNReal.ofReal_div_of_pos (by positivity)]
            _ ≤ ENNReal.ofReal (δ / (2 : ℝ) ^ (n + 1)) := ENNReal.ofReal_le_ofReal hdiv_le
      _ = ENNReal.ofReal δ := by
          have hgeom : ∑' n : ℕ, ENNReal.ofReal (δ / (2 : ℝ) ^ (n + 1)) =
              ENNReal.ofReal (∑' n : ℕ, δ / (2 : ℝ) ^ (n + 1)) := by
            symm
            refine ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) ?_
            have h1 : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) :=
              summable_geometric_of_lt_one (by norm_num) (by norm_num)
            have h2 := h1.mul_left (δ / 2)
            refine h2.congr fun n => ?_
            rw [pow_succ, one_div_pow]
            ring
          rw [hgeom]
          congr 1
          have hsum : (∑' n : ℕ, δ / (2 : ℝ) ^ (n + 1)) = (δ / 2) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
            rw [← tsum_mul_left]
            congr 1
            funext n
            rw [pow_succ, one_div_pow]
            ring
          rw [hsum, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          ring
      _ ≤ ε := hδ_le
  have hcomp_cl : IsCompact (closure (Set.range μP)) :=
    isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨μ, -, φ, hφ_mono, hφ_lim⟩ :=
    hcomp_cl.tendsto_subseq (fun j => subset_closure (Set.mem_range_self j))
  refine ⟨φ, (μ : Measure CountingConfig), hφ_mono, ?_⟩
  refine ⟨μ.prop, fun k => isProbabilityMeasure_recenteredLaw (Y (φ k)) (h1.1 (φ k)), ?_⟩
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim)

/-! ## Section 3: Stationarity, Boundary Strip, Second Moments, Intensity, and Pair Transfer -/

/-- `SatisfiesHyp1` is preserved under strictly monotone subsequences. -/
private lemma satisfiesHyp1_comp {Y : ℕ → List E4} {R : ℕ → ℝ} {φ : ℕ → ℕ}
    (h1 : SatisfiesHyp1 Y R) (hφ : StrictMono φ) :
    SatisfiesHyp1 (Y ∘ φ) (R ∘ φ) := by
  refine ⟨fun k => h1.1 (φ k), h1.2.1.comp hφ.tendsto_atTop, fun k => h1.2.2.1 (φ k),
    fun k => h1.2.2.2.1 (φ k), ?_, fun L hL => (h1.2.2.2.2.2 L hL).comp hφ.tendsto_atTop⟩
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  have hlt : b < Filter.liminf
      (fun j => ENNReal.ofReal (((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j))))
      atTop := lt_of_lt_of_le hb h1.2.2.2.2.1
  have hev := Filter.eventually_lt_of_lt_liminf hlt
  have hev' : ∀ᶠ k in atTop, b ≤ ENNReal.ofReal
      (((Y (φ k)).length : ℝ) / volume.real (Metric.ball (0 : E4) (R (φ k)))) :=
    (hφ.tendsto_atTop.eventually hev).mono fun _ hk => hk.le
  exact Filter.le_liminf_of_le (by isBoundedDefault) hev'

/-- `limsup` only decreases along a subsequence. -/
private lemma limsup_comp_le {f : ℕ → ℝ≥0∞} {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Filter.limsup (f ∘ φ) atTop ≤ Filter.limsup f atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  have hev := Filter.eventually_lt_of_limsup_lt hb
  have hev' : ∀ᶠ k in atTop, f (φ k) ≤ b :=
    (hφ.tendsto_atTop.eventually hev).mono fun _ hk => hk.le
  exact Filter.limsup_le_of_le (by isBoundedDefault) hev'

/-- Continuity of spatial translation `CountingConfig.translate v`. -/
private lemma continuous_translate (v : E4) : Continuous (CountingConfig.translate v) := by
  rw [continuous_induced_rng]
  refine continuous_pi fun f => ?_
  let fv : CcE4 :=
    ⟨fun x => f.1 (x + v), f.2.1.comp (continuous_id.add continuous_const),
      f.2.2.comp_homeomorph (Homeomorph.addRight v)⟩
  have heq : (fun X : CountingConfig => (CountingConfig.translate v X).pairTest f.1) =
      fun X : CountingConfig => X.pairTest fv.1 := by
    funext X
    unfold CountingConfig.pairTest CountingConfig.translate
    dsimp only [fv]
    have h1 := Equiv.tsum_eq (Equiv.subRight v) (fun x : E4 => (X.mult x : ℝ) * f.1 (x + v))
    refine Eq.trans ?_ h1
    congr 1
    funext x
    simp
  change Continuous (fun X : CountingConfig => (CountingConfig.translate v X).pairTest f.1)
  rw [heq]
  exact continuous_pairTest fv

private lemma translate_shiftListToConfig (Y : List E4) (v u : E4) :
    CountingConfig.translate v (shiftListToConfig Y u) = shiftListToConfig Y (u - v) := by
  cases h1 : CountingConfig.translate v (shiftListToConfig Y u) with | mk m1 lf1 =>
  cases h2 : shiftListToConfig Y (u - v) with | mk m2 lf2 =>
  congr 1
  funext x
  have hm1 : m1 x = (CountingConfig.translate v (shiftListToConfig Y u)).mult x := by rw [h1]
  have hm2 : m2 x = (shiftListToConfig Y (u - v)).mult x := by rw [h2]
  rw [hm1, hm2]
  classical
  unfold CountingConfig.translate shiftListToConfig
  dsimp only
  congr 1
  refine List.filter_congr fun y _ => ?_
  simp only [decide_eq_decide]
  constructor
  · intro h
    calc y - (u - v) = (y - u) + v := by abel
      _ = (x - v) + v := by rw [h]
      _ = x := sub_add_cancel x v
  · intro h
    calc y - u = (y - (u - v)) - v := by abel
      _ = x - v := by rw [h]

/-- Spatial stationarity of any vague weak limit of recentered laws with `R k → ∞`. -/
private lemma weaklyConverges_stationary
    {Y : ℕ → List E4} {R : ℕ → ℝ} {μ : Measure CountingConfig}
    (hRpos : ∀ k, 0 < R k) (hRtop : Tendsto R atTop atTop)
    (hweak : WeaklyConverges (fun k => recenteredLaw (Y k) (R k)) μ) :
    ∀ v : E4, μ.map (CountingConfig.translate v) = μ := by
  classical
  have : IsProbabilityMeasure μ := hweak.1
  intro v
  have hmeas_tr : Measurable (CountingConfig.translate v) := (continuous_translate v).measurable
  have : IsProbabilityMeasure (μ.map (CountingConfig.translate v)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_tr.aemeasurable).mpr hweak.1
  let μ1 : FiniteMeasure CountingConfig := ⟨μ.map (CountingConfig.translate v), inferInstance⟩
  let μ2 : FiniteMeasure CountingConfig := ⟨μ, inferInstance⟩
  suffices hfin : μ1 = μ2 from congrArg Subtype.val hfin
  refine FiniteMeasure.ext_of_forall_integral_eq fun Φ => ?_
  change ∫ X, Φ X ∂(μ.map (CountingConfig.translate v)) = ∫ X, Φ X ∂μ
  let Φv : BoundedContinuousFunction CountingConfig ℝ :=
    Φ.compContinuous ⟨CountingConfig.translate v, continuous_translate v⟩
  have hmap_eq : ∫ X, Φ X ∂(μ.map (CountingConfig.translate v)) = ∫ X, Φv X ∂μ := by
    rw [integral_map hmeas_tr.aemeasurable Φ.continuous.aestronglyMeasurable]
    rfl
  rw [hmap_eq]
  have hlim1 : Tendsto (fun k => ∫ X, Φv X ∂(recenteredLaw (Y k) (R k))) atTop
      (nhds (∫ X, Φv X ∂μ)) := hweak.2.2 Φv
  have hlim2 : Tendsto (fun k => ∫ X, Φ X ∂(recenteredLaw (Y k) (R k))) atTop
      (nhds (∫ X, Φ X ∂μ)) := hweak.2.2 Φ
  have hdiff0 : Tendsto
      (fun k => ∫ X, Φv X ∂(recenteredLaw (Y k) (R k)) - ∫ X, Φ X ∂(recenteredLaw (Y k) (R k)))
      atTop (nhds 0) := by
    have hbound : ∀ᶠ k in atTop,
        |∫ X, Φv X ∂(recenteredLaw (Y k) (R k)) - ∫ X, Φ X ∂(recenteredLaw (Y k) (R k))| ≤
          ‖Φ‖ * ((1 + ‖v‖ / R k) ^ 4 - (1 - ‖v‖ / R k) ^ 4) := by
      filter_upwards [hRtop.eventually_gt_atTop ‖v‖] with k hk
      have hRk : 0 < R k := hRpos k
      let g : E4 → ℝ := fun u => Φ (shiftListToConfig (Y k) u)
      have hg_cont : Continuous g := Φ.continuous.comp (continuous_shiftListToConfig (Y k))
      have hg_bdd : ∀ u : E4, ‖g u‖ ≤ ‖Φ‖ := fun u => Φ.norm_coe_le_norm _
      have hInt1 : ∫ X, Φv X ∂(recenteredLaw (Y k) (R k)) =
          (volume.real (Metric.ball (0 : E4) (R k)))⁻¹ *
            ∫ u, (Metric.ball (0 : E4) (R k)).indicator (fun w => g (w - v)) u ∂volume := by
        unfold recenteredLaw
        rw [integral_map (continuous_shiftListToConfig (Y k)).measurable.aemeasurable
          Φv.continuous.aestronglyMeasurable]
        unfold uniformBallMeasure
        rw [integral_smul_measure]
        simp only [ENNReal.toReal_inv, smul_eq_mul, Measure.real]
        congr 1
        rw [← integral_indicator Metric.isOpen_ball.measurableSet]
        congr 1
        funext u
        by_cases hu : u ∈ Metric.ball (0 : E4) (R k)
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
          change Φ (CountingConfig.translate v (shiftListToConfig (Y k) u)) = g (u - v)
          rw [translate_shiftListToConfig]
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
      have hInt1' : ∫ u, (Metric.ball (0 : E4) (R k)).indicator (fun w => g (w - v)) u ∂volume =
          ∫ w, (if w + v ∈ Metric.ball (0 : E4) (R k) then g w else 0) ∂volume := by
        classical
        rw [← integral_add_right_eq_self (f := fun u =>
          (Metric.ball (0 : E4) (R k)).indicator (fun w => g (w - v)) u) v]
        congr 1
        funext w
        by_cases hw : w + v ∈ Metric.ball (0 : E4) (R k)
        · rw [Set.indicator_of_mem hw, add_sub_cancel_right]
          simp only [hw, ↓reduceIte]
        · rw [Set.indicator_of_notMem hw]
          simp only [hw, ↓reduceIte]
      have hInt2 : ∫ X, Φ X ∂(recenteredLaw (Y k) (R k)) =
          (volume.real (Metric.ball (0 : E4) (R k)))⁻¹ *
            ∫ w, (if w ∈ Metric.ball (0 : E4) (R k) then g w else 0) ∂volume := by
        classical
        unfold recenteredLaw
        rw [integral_map (continuous_shiftListToConfig (Y k)).measurable.aemeasurable
          Φ.continuous.aestronglyMeasurable]
        unfold uniformBallMeasure
        rw [integral_smul_measure]
        simp only [ENNReal.toReal_inv, smul_eq_mul, Measure.real]
        congr 1
        rw [← integral_indicator Metric.isOpen_ball.measurableSet]
        congr 1
      have hint_a : Integrable (fun w : E4 => if w + v ∈ Metric.ball (0 : E4) (R k) then g w else 0) volume := by
        classical
        have h1 : (fun w : E4 => if w + v ∈ Metric.ball (0 : E4) (R k) then g w else 0) =
            (Metric.ball (-v) (R k)).indicator g := by
          funext w
          have hiff : w + v ∈ Metric.ball (0 : E4) (R k) ↔ w ∈ Metric.ball (-v) (R k) := by
            rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_eq_norm, sub_neg_eq_add]
          by_cases hw : w ∈ Metric.ball (-v) (R k)
          · rw [Set.indicator_of_mem hw]; simp only [hiff.mpr hw, ↓reduceIte]
          · rw [Set.indicator_of_notMem hw]; simp only [mt hiff.mp hw, ↓reduceIte]
        rw [h1]
        exact (IntegrableOn.integrable_indicator
          (IntegrableOn.of_bound measure_ball_lt_top hg_cont.aestronglyMeasurable ‖Φ‖
            (ae_of_all _ fun w => hg_bdd w))
          Metric.isOpen_ball.measurableSet)
      have hint_b : Integrable (fun w : E4 => if w ∈ Metric.ball (0 : E4) (R k) then g w else 0) volume := by
        classical
        have h1 : (fun w : E4 => if w ∈ Metric.ball (0 : E4) (R k) then g w else 0) =
            (Metric.ball (0 : E4) (R k)).indicator g := by
          funext w
          by_cases hw : w ∈ Metric.ball (0 : E4) (R k)
          · rw [Set.indicator_of_mem hw]; simp only [hw, ↓reduceIte]
          · rw [Set.indicator_of_notMem hw]; simp only [hw, ↓reduceIte]
        rw [h1]
        exact (IntegrableOn.integrable_indicator
          (IntegrableOn.of_bound measure_ball_lt_top hg_cont.aestronglyMeasurable ‖Φ‖
            (ae_of_all _ fun w => hg_bdd w))
          Metric.isOpen_ball.measurableSet)
      let A : Set E4 := Metric.ball (0 : E4) (R k + ‖v‖) \ Metric.ball (0 : E4) (R k - ‖v‖)
      have hA_meas : MeasurableSet A :=
        Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
      have hA_fin : volume A < ⊤ :=
        lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top
      have hpt : ∀ w : E4,
          ‖(if w + v ∈ Metric.ball (0 : E4) (R k) then g w else 0) -
            (if w ∈ Metric.ball (0 : E4) (R k) then g w else 0)‖ ≤
          A.indicator (fun _ => ‖Φ‖) w := by
        classical
        intro w
        by_cases hwA : w ∈ A
        · rw [Set.indicator_of_mem hwA]
          split_ifs
          · simp [norm_nonneg]
          · simpa using hg_bdd w
          · simpa [norm_neg] using hg_bdd w
          · simp [norm_nonneg]
        · rw [Set.indicator_of_notMem hwA]
          have heq_mem : (w + v ∈ Metric.ball (0 : E4) (R k)) ↔ (w ∈ Metric.ball (0 : E4) (R k)) := by
            simp only [A, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_and, not_not] at hwA ⊢
            by_cases hbig : ‖w‖ < R k + ‖v‖
            · have hsmall : ‖w‖ < R k - ‖v‖ := hwA hbig
              have h1 : ‖w + v‖ < R k := lt_of_le_of_lt (norm_add_le w v) (by linarith)
              have h2 : ‖w‖ < R k := by linarith [norm_nonneg v]
              exact ⟨fun _ => h2, fun _ => h1⟩
            · push Not at hbig
              have h1 : ¬ (‖w + v‖ < R k) := by
                have htri : ‖w‖ ≤ ‖w + v‖ + ‖v‖ := by
                  calc ‖w‖ = ‖(w + v) - v‖ := by rw [add_sub_cancel_right]
                    _ ≤ ‖w + v‖ + ‖v‖ := norm_sub_le _ _
                linarith
              have h2 : ¬ (‖w‖ < R k) := by linarith [norm_nonneg v]
              exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
          by_cases hw : w ∈ Metric.ball (0 : E4) (R k)
          · simp [hw, heq_mem.mpr hw]
          · simp [hw, mt heq_mem.mp hw]
      have hInt_diff :
          |∫ w, (if w + v ∈ Metric.ball (0 : E4) (R k) then g w else 0) ∂volume -
            ∫ w, (if w ∈ Metric.ball (0 : E4) (R k) then g w else 0) ∂volume| ≤
          ‖Φ‖ * volume.real A := by
        rw [← integral_sub hint_a hint_b, ← Real.norm_eq_abs]
        calc ‖∫ w, ((if w + v ∈ Metric.ball (0 : E4) (R k) then g w else 0) -
                (if w ∈ Metric.ball (0 : E4) (R k) then g w else 0)) ∂volume‖
            ≤ ∫ w, ‖(if w + v ∈ Metric.ball (0 : E4) (R k) then g w else 0) -
                (if w ∈ Metric.ball (0 : E4) (R k) then g w else 0)‖ ∂volume :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ w, A.indicator (fun _ => ‖Φ‖) w ∂volume :=
              integral_mono (hint_a.sub hint_b).norm
                (IntegrableOn.integrable_indicator (integrableOn_const hA_fin.ne) hA_meas) hpt
          _ = ‖Φ‖ * volume.real A := by
              rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_comm]
      have hvolA : volume.real A =
          volume.real (Metric.ball (0 : E4) (R k + ‖v‖)) -
            volume.real (Metric.ball (0 : E4) (R k - ‖v‖)) := by
        have hsub : Metric.ball (0 : E4) (R k - ‖v‖) ⊆ Metric.ball (0 : E4) (R k + ‖v‖) :=
          Metric.ball_subset_ball (by linarith [norm_nonneg v])
        unfold Measure.real A
        rw [measure_sdiff hsub Metric.isOpen_ball.measurableSet.nullMeasurableSet measure_ball_lt_top.ne,
          ENNReal.toReal_sub_of_le (measure_mono hsub) measure_ball_lt_top.ne]
      have hvolR_pos : 0 < volume.real (Metric.ball (0 : E4) (R k)) :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hRk).ne' measure_ball_lt_top.ne
      rw [hInt1, hInt1', hInt2, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hvolR_pos.le)]
      calc (volume.real (Metric.ball (0 : E4) (R k)))⁻¹ *
            |∫ w, (if w + v ∈ Metric.ball (0 : E4) (R k) then g w else 0) ∂volume -
              ∫ w, (if w ∈ Metric.ball (0 : E4) (R k) then g w else 0) ∂volume|
          ≤ (volume.real (Metric.ball (0 : E4) (R k)))⁻¹ * (‖Φ‖ * volume.real A) :=
            mul_le_mul_of_nonneg_left hInt_diff (inv_nonneg.mpr hvolR_pos.le)
        _ = ‖Φ‖ * ((1 + ‖v‖ / R k) ^ 4 - (1 - ‖v‖ / R k) ^ 4) := by
            rw [hvolA, volume_real_ball_E4 (r := R k + ‖v‖) (by linarith [norm_nonneg v]),
              volume_real_ball_E4 (r := R k - ‖v‖) (by linarith),
              volume_real_ball_E4 (r := R k) hRk.le]
            have hvol1_ne : volume.real (Metric.ball (0 : E4) 1) ≠ 0 :=
              (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
                measure_ball_lt_top.ne).ne'
            field_simp [hRk.ne', hvol1_ne]
    have hlim_rhs : Tendsto (fun k => ‖Φ‖ * ((1 + ‖v‖ / R k) ^ 4 - (1 - ‖v‖ / R k) ^ 4))
        atTop (nhds 0) := by
      have h0 : Tendsto (fun k => ‖v‖ / R k) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hRtop
      have h1 : Tendsto (fun k => 1 + ‖v‖ / R k) atTop (nhds (1 + 0)) := tendsto_const_nhds.add h0
      have h2 : Tendsto (fun k => 1 - ‖v‖ / R k) atTop (nhds (1 - 0)) := tendsto_const_nhds.sub h0
      have h3 := tendsto_const_nhds (x := ‖Φ‖).mul ((h1.pow 4).sub (h2.pow 4))
      simpa using h3
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hbound.mono fun k hk => by simpa [Real.norm_eq_abs] using hk) hlim_rhs
  have hsub_lim : Tendsto
      (fun k => ∫ X, Φv X ∂(recenteredLaw (Y k) (R k)) - ∫ X, Φ X ∂(recenteredLaw (Y k) (R k)))
      atTop (nhds (∫ X, Φv X ∂μ - ∫ X, Φ X ∂μ)) := hlim1.sub hlim2
  have heq0 : ∫ X, Φv X ∂μ - ∫ X, Φ X ∂μ = 0 := tendsto_nhds_unique hsub_lim hdiff0
  linarith

/-- Half-open unit cube `[0, 1)⁴` in `E4`. -/
private def unitCube01 : Set E4 :=
  {t : E4 | ∀ i : Fin 4, 0 ≤ t i ∧ t i < 1}

private lemma measurableSet_unitCube01 : MeasurableSet unitCube01 := by
  have heq : unitCube01 = ⋂ i : Fin 4, (fun t : E4 => t i) ⁻¹' Set.Ico (0 : ℝ) 1 := by
    ext t; simp [unitCube01]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable

private lemma volume_unitCube01 : volume unitCube01 = 1 := by
  have hpre : (@WithLp.toLp 2 (Fin 4 → ℝ)) ⁻¹' unitCube01 =
      Set.univ.pi (fun _ : Fin 4 => Set.Ico (0 : ℝ) 1) := by
    ext t; simp [unitCube01]
  rw [← (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage measurableSet_unitCube01.nullMeasurableSet,
    hpre, MeasureTheory.volume_pi_pi]
  simp

/-- Number of entries of `Y` in the boundary strip `R - W ≤ ‖Y[i]‖`. -/
private noncomputable def stripCount (Y : List E4) (R W : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin Y.length => R - W ≤ ‖Y[i]‖).card

/-- Boundary-strip bound: for any fixed width `W > 0`, `stripCount (Y k) (R k) W / vol(B_{R k}) → 0`. -/
private lemma stripCount_div_vol_tendsto_zero
    {Y : ℕ → List E4} {R : ℕ → ℝ} {a E W : ℝ}
    (ha : 0 < a) (hW : 0 < W)
    (hRpos : ∀ k, 0 < R k) (hRtop : Tendsto R atTop atTop)
    (hN : ∀ k, (Y k).length ≠ 0) (hball : ∀ k, ListInBall (Y k) (R k))
    (hD : ∃ D, ∀ k, ((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k)) ≤ D)
    (hE : Filter.limsup (fun k => ENNReal.ofReal (finiteEnergy a (Y k))) atTop ≤ ENNReal.ofReal E) :
    Tendsto (fun k => (stripCount (Y k) (R k) W : ℝ) / volume.real (Metric.ball (0 : E4) (R k)))
      atTop (nhds 0) := by
  classical
  obtain ⟨D0, hD0⟩ := hD
  let D : ℝ := max D0 1
  have hD_ge : ∀ k, ((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k)) ≤ D :=
    fun k => le_trans (hD0 k) (le_max_left _ _)
  have hE_ev := eventually_le_of_limsup_ofReal_le hE
  let C : ℝ := D * (1 + Real.exp (4 * a) * (max E 0 + 1))
  have hC_nn : 0 ≤ C := by
    have : 0 ≤ D := le_trans zero_le_one (le_max_right D0 1)
    have : 0 ≤ Real.exp (4 * a) := (Real.exp_pos _).le
    have : 0 ≤ max E 0 + 1 := by linarith [le_max_right E 0]
    dsimp only [C]; positivity
  have hsq_bound : ∀ᶠ k in atTop,
      ((stripCount (Y k) (R k) W : ℝ) / volume.real (Metric.ball (0 : E4) (R k))) ^ 2 ≤
        ((1 + 2 / R k) ^ 4 - (1 - (W + 2) / R k) ^ 4) * C := by
    filter_upwards [hE_ev, hRtop.eventually_gt_atTop (W + 2)] with k hEk hRkW
    have hRk : 0 < R k := hRpos k
    set S_ann : Finset (Fin 4 → ℤ) :=
      (intBox4 (Nat.ceil (R k))).filter fun c =>
        ∃ x : E4, R k - W ≤ ‖x‖ ∧ ‖x‖ < R k ∧ cubeIdx x = c
    -- Every strip point has its cubeIdx in S_ann
    have hstrip_le : (stripCount (Y k) (R k) W : ℝ) ≤ ∑ c ∈ S_ann, (cubeCount (Y k) c : ℝ) := by
      have hnat : stripCount (Y k) (R k) W ≤ ∑ c ∈ S_ann, cubeCount (Y k) c := by
        unfold stripCount cubeCount
        rw [← Finset.card_biUnion]
        · refine Finset.card_le_card fun i hi => ?_
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_biUnion]
          refine ⟨cubeIdx (Y k)[i], ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨cubeIdx_mem_intBox4 hRk.le (hball k i), (Y k)[i], hi.2, ?_, rfl⟩
            simpa [Metric.mem_ball, dist_zero_right] using hball k i
          · simp
        · intro c₁ _ c₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro i hi₁ hi₂
          exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
      exact_mod_cast hnat
    -- Bound S_ann.card by the volume of B_{R k + 2} \ B_{R k - W - 2}
    let cubeSet (c : Fin 4 → ℤ) : Set E4 :=
      (fun t => ((EuclideanSpace.equiv (Fin 4) ℝ).symm fun i => (c i : ℝ)) + t) '' unitCube01
    have hcube_vol : ∀ c : Fin 4 → ℤ, volume (cubeSet c) = 1 := fun c => by
      have heq : cubeSet c =
          (fun z => z + -((EuclideanSpace.equiv (Fin 4) ℝ).symm fun i => (c i : ℝ))) ⁻¹' unitCube01 := by
        ext z
        simp only [cubeSet, Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨t, ht, rfl⟩; simpa [add_comm] using ht
        · intro hz; exact ⟨z + -((EuclideanSpace.equiv (Fin 4) ℝ).symm fun i => (c i : ℝ)), hz, by abel⟩
      rw [heq, measure_preimage_add_right, volume_unitCube01]
    have hcube_meas : ∀ c : Fin 4 → ℤ, MeasurableSet (cubeSet c) := fun c => by
      have heq : cubeSet c =
          (fun z => z + -((EuclideanSpace.equiv (Fin 4) ℝ).symm fun i => (c i : ℝ))) ⁻¹' unitCube01 := by
        ext z
        simp only [cubeSet, Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨t, ht, rfl⟩; simpa [add_comm] using ht
        · intro hz; exact ⟨z + -((EuclideanSpace.equiv (Fin 4) ℝ).symm fun i => (c i : ℝ)), hz, by abel⟩
      rw [heq]
      exact measurableSet_unitCube01.preimage (measurable_add_const _)
    have hcube_disj : Set.PairwiseDisjoint (S_ann : Set (Fin 4 → ℤ)) cubeSet := by
      intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
      apply hne
      funext i
      have hcoord : (c₁ i : ℝ) + t₁ i = (c₂ i : ℝ) + t₂ i := by
        have := congrArg (fun v : E4 => v i) heq
        simpa using this.symm
      have h1 := ht₁ i
      have h2 := ht₂ i
      have hlt1 : (c₁ i : ℝ) - (c₂ i : ℝ) < 1 := by linarith
      have hgt1 : (-1 : ℝ) < (c₁ i : ℝ) - (c₂ i : ℝ) := by linarith
      have hk1 : c₁ i - c₂ i < 1 := by exact_mod_cast hlt1
      have hk2 : -1 < c₁ i - c₂ i := by exact_mod_cast hgt1
      omega
    have hcube_sub : (⋃ c ∈ S_ann, cubeSet c) ⊆
        Metric.ball (0 : E4) (R k + 2) \ Metric.ball (0 : E4) (R k - W - 2) := by
      intro z hz
      rw [Set.mem_iUnion₂] at hz
      obtain ⟨c, hc, t, ht, rfl⟩ := hz
      obtain ⟨_, x, hxlo, hxhi, hxc⟩ := Finset.mem_filter.mp hc
      have hzx_sq : ‖((EuclideanSpace.equiv (Fin 4) ℝ).symm fun i => (c i : ℝ)) + t - x‖ ^ 2 ≤ 4 := by
        apply norm_sub_sq_le_four_of_cubeIdx_eq
        funext i
        change Int.floor ((c i : ℝ) + t i) = Int.floor (x i)
        have hfl : Int.floor ((c i : ℝ) + t i) = c i := by
          rw [Int.floor_eq_iff]
          exact ⟨by linarith [(ht i).1], by linarith [(ht i).2]⟩
        rw [hfl, ← congrFun hxc i]
        rfl
      have hzx : ‖((EuclideanSpace.equiv (Fin 4) ℝ).symm fun i => (c i : ℝ)) + t - x‖ ≤ 2 := by
        nlinarith [norm_nonneg (((EuclideanSpace.equiv (Fin 4) ℝ).symm fun i => (c i : ℝ)) + t - x)]
      rw [Set.mem_sdiff, Metric.mem_ball, Metric.mem_ball, dist_zero_right]
      dsimp only
      constructor
      · have htri : ‖((EuclideanSpace.equiv (Fin 4) ℝ).symm fun i => (c i : ℝ)) + t‖ ≤
            ‖x‖ + ‖((EuclideanSpace.equiv (Fin 4) ℝ).symm fun i => (c i : ℝ)) + t - x‖ := by
          calc ‖((EuclideanSpace.equiv (Fin 4) ℝ).symm fun i => (c i : ℝ)) + t‖
              = ‖x + (((EuclideanSpace.equiv (Fin 4) ℝ).symm fun i => (c i : ℝ)) + t - x)‖ := by
                rw [add_sub_cancel]
            _ ≤ _ := norm_add_le _ _
        linarith
      · push Not
        have htri : ‖x‖ ≤ ‖((EuclideanSpace.equiv (Fin 4) ℝ).symm fun i => (c i : ℝ)) + t‖ +
            ‖((EuclideanSpace.equiv (Fin 4) ℝ).symm fun i => (c i : ℝ)) + t - x‖ := by
          calc ‖x‖
              = ‖(((EuclideanSpace.equiv (Fin 4) ℝ).symm fun i => (c i : ℝ)) + t) -
                  (((EuclideanSpace.equiv (Fin 4) ℝ).symm fun i => (c i : ℝ)) + t - x)‖ := by
                rw [sub_sub_cancel]
            _ ≤ _ := norm_sub_le _ _
        linarith
    have hvol_union : volume (⋃ c ∈ S_ann, cubeSet c) = (S_ann.card : ℝ≥0∞) := by
      rw [measure_biUnion_finset hcube_disj (fun c _ => hcube_meas c)]
      simp [hcube_vol]
    have hcard_le_vol : (S_ann.card : ℝ) ≤
        volume.real (Metric.ball (0 : E4) (R k + 2)) -
          volume.real (Metric.ball (0 : E4) (R k - W - 2)) := by
      have hsubB : Metric.ball (0 : E4) (R k - W - 2) ⊆ Metric.ball (0 : E4) (R k + 2) :=
        Metric.ball_subset_ball (by linarith)
      have h1 : (S_ann.card : ℝ≥0∞) ≤
          volume (Metric.ball (0 : E4) (R k + 2) \ Metric.ball (0 : E4) (R k - W - 2)) := by
        rw [← hvol_union]
        exact measure_mono hcube_sub
      have hfin : volume (Metric.ball (0 : E4) (R k + 2) \ Metric.ball (0 : E4) (R k - W - 2)) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top).ne
      have h2 := ENNReal.toReal_mono hfin h1
      rw [ENNReal.toReal_natCast,
        measure_sdiff hsubB Metric.isOpen_ball.measurableSet.nullMeasurableSet measure_ball_lt_top.ne,
        ENNReal.toReal_sub_of_le (measure_mono hsubB) measure_ball_lt_top.ne] at h2
      exact h2
    -- Apply Cauchy-Schwarz and `unitCube_sq_sum_le`
    have hcs : (stripCount (Y k) (R k) W : ℝ) ^ 2 ≤
        (S_ann.card : ℝ) * ∑ c ∈ S_ann, (cubeCount (Y k) c : ℝ) ^ 2 := by
      calc (stripCount (Y k) (R k) W : ℝ) ^ 2
          ≤ (∑ c ∈ S_ann, (cubeCount (Y k) c : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hstrip_le 2
        _ ≤ (S_ann.card : ℝ) * ∑ c ∈ S_ann, (cubeCount (Y k) c : ℝ) ^ 2 :=
            sq_sum_le_card_mul_sum_sq
    have hsq := unitCube_sq_sum_le ha (Y k) (hN k) S_ann
    have hvolR_pos : 0 < volume.real (Metric.ball (0 : E4) (R k)) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hRk).ne' measure_ball_lt_top.ne
    have hcard_div : (S_ann.card : ℝ) / volume.real (Metric.ball (0 : E4) (R k)) ≤
        (1 + 2 / R k) ^ 4 - (1 - (W + 2) / R k) ^ 4 := by
      rw [div_le_iff₀ hvolR_pos]
      refine le_trans hcard_le_vol ?_
      rw [volume_real_ball_E4 (r := R k + 2) (by linarith),
        volume_real_ball_E4 (r := R k - W - 2) (by linarith),
        volume_real_ball_E4 (r := R k) hRk.le]
      have hvol1_ne : volume.real (Metric.ball (0 : E4) 1) ≠ 0 :=
        (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
          measure_ball_lt_top.ne).ne'
      have heq_alg : ((1 + 2 / R k) ^ 4 - (1 - (W + 2) / R k) ^ 4) *
            (R k ^ 4 * volume.real (Metric.ball (0 : E4) 1)) =
          (R k + 2) ^ 4 * volume.real (Metric.ball (0 : E4) 1) -
            (R k - W - 2) ^ 4 * volume.real (Metric.ball (0 : E4) 1) := by
        field_simp [hRk.ne']
        ring
      rw [heq_alg]
    have hEfac : 1 + Real.exp (4 * a) * finiteEnergy a (Y k) ≤
        1 + Real.exp (4 * a) * (max E 0 + 1) := by
      have : 0 ≤ Real.exp (4 * a) := (Real.exp_pos _).le
      nlinarith
    have hD_nn : 0 ≤ ((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k)) := by positivity
    have hnn_E : 0 ≤ 1 + Real.exp (4 * a) * finiteEnergy a (Y k) := by
      have := finiteEnergy_nonneg a (Y k)
      have := (Real.exp_pos (4 * a)).le
      nlinarith
    have hsecond : (((Y k).length : ℝ) * (1 + Real.exp (4 * a) * finiteEnergy a (Y k))) /
        volume.real (Metric.ball (0 : E4) (R k)) ≤ C := by
      rw [mul_div_right_comm]
      exact mul_le_mul (hD_ge k) hEfac hnn_E (le_trans zero_le_one (le_max_right D0 1))
    rw [div_pow, sq (volume.real (Metric.ball (0 : E4) (R k)))]
    calc (stripCount (Y k) (R k) W : ℝ) ^ 2 /
          (volume.real (Metric.ball (0 : E4) (R k)) * volume.real (Metric.ball (0 : E4) (R k)))
        ≤ ((S_ann.card : ℝ) * ((Y k).length : ℝ) * (1 + Real.exp (4 * a) * finiteEnergy a (Y k))) /
          (volume.real (Metric.ball (0 : E4) (R k)) * volume.real (Metric.ball (0 : E4) (R k))) := by
            have h1 : (stripCount (Y k) (R k) W : ℝ) ^ 2 ≤
                (S_ann.card : ℝ) * ((Y k).length : ℝ) * (1 + Real.exp (4 * a) * finiteEnergy a (Y k)) := by
              rw [mul_assoc]
              exact le_trans hcs (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
            exact div_le_div_of_nonneg_right h1 (by positivity)
      _ = ((S_ann.card : ℝ) / volume.real (Metric.ball (0 : E4) (R k))) *
          ((((Y k).length : ℝ) * (1 + Real.exp (4 * a) * finiteEnergy a (Y k))) /
            volume.real (Metric.ball (0 : E4) (R k))) := by ring
      _ ≤ ((1 + 2 / R k) ^ 4 - (1 - (W + 2) / R k) ^ 4) * C :=
          mul_le_mul hcard_div hsecond (by positivity) (by
            have h1 : 0 ≤ (S_ann.card : ℝ) / volume.real (Metric.ball (0 : E4) (R k)) := by positivity
            linarith)
  have hlim_rhs : Tendsto (fun k => ((1 + 2 / R k) ^ 4 - (1 - (W + 2) / R k) ^ 4) * C)
      atTop (nhds 0) := by
    have h0a : Tendsto (fun k => 2 / R k) atTop (nhds 0) := tendsto_const_nhds.div_atTop hRtop
    have h0b : Tendsto (fun k => (W + 2) / R k) atTop (nhds 0) := tendsto_const_nhds.div_atTop hRtop
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ)).add h0a).pow 4).sub
      ((tendsto_const_nhds (x := (1 : ℝ)).sub h0b).pow 4)
    simpa using h1.mul (tendsto_const_nhds (x := C))
  have hsq_lim : Tendsto
      (fun k => ((stripCount (Y k) (R k) W : ℝ) / volume.real (Metric.ball (0 : E4) (R k))) ^ 2)
      atTop (nhds 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) hsq_bound hlim_rhs
  have hsqrt := (Real.continuous_sqrt.continuousAt).tendsto.comp hsq_lim
  simp only [Function.comp_def, Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' (Eventually.of_forall fun k => ?_)
  exact Real.sqrt_sq (by
    have hvolR_pos : 0 < volume.real (Metric.ball (0 : E4) (R k)) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (hRpos k)).ne' measure_ball_lt_top.ne
    positivity)

/-- Uniform second-moment bound for `countInBall M` under `recenteredLaw Y R`. -/
private lemma lintegral_countInBall_sq_recenteredLaw_le {a : ℝ} (ha : 0 < a)
    (Y : List E4) (hN : Y.length ≠ 0) {R M : ℝ} (hR : 0 < R) (hM : 0 < M) :
    ∫⁻ X, ENNReal.ofReal (((X.countInBall M : ℕ) : ℝ) ^ 2) ∂(recenteredLaw Y R) ≤
      ENNReal.ofReal (((Y.length : ℝ) / volume.real (Metric.ball (0 : E4) R)) *
        volume.real (Metric.ball (0 : E4) M) *
        (1 + Real.exp (4 * a * M ^ 2) * finiteEnergy a Y)) := by
  classical
  unfold recenteredLaw
  have hmeas_sq : Measurable (fun X : CountingConfig => ENNReal.ofReal (((X.countInBall M : ℕ) : ℝ) ^ 2)) :=
    (measurable_from_top (f := fun n : ℕ => ENNReal.ofReal ((n : ℝ) ^ 2))).comp (measurable_countInBall M)
  rw [lintegral_map hmeas_sq (continuous_shiftListToConfig Y).measurable]
  have hrew : (fun u : E4 => ENNReal.ofReal ((((shiftListToConfig Y u).countInBall M : ℕ) : ℝ) ^ 2)) =
      fun u : E4 => ∑ i : Fin Y.length, ∑ j : Fin Y.length,
        (Metric.ball Y[i] M ∩ Metric.ball Y[j] M).indicator (fun _ => (1 : ℝ≥0∞)) u := by
    funext u
    rw [shiftListToConfig_countInBall, Nat.cast_sum, sq]
    have hprod : (∑ i : Fin Y.length, (((Metric.ball Y[i] M).indicator (fun _ => (1 : ℕ)) u : ℕ) : ℝ)) *
        (∑ j : Fin Y.length, (((Metric.ball Y[j] M).indicator (fun _ => (1 : ℕ)) u : ℕ) : ℝ)) =
        ∑ i : Fin Y.length, ∑ j : Fin Y.length,
          ((Metric.ball Y[i] M ∩ Metric.ball Y[j] M).indicator (fun _ => (1 : ℝ)) u) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : u ∈ Metric.ball Y[i] M <;> by_cases hj : u ∈ Metric.ball Y[j] M
      · have hij : u ∈ Metric.ball Y[i] M ∩ Metric.ball Y[j] M := ⟨hi, hj⟩
        rw [Set.indicator_of_mem hi, Set.indicator_of_mem hj, Set.indicator_of_mem hij]; norm_num
      · have hij : u ∉ Metric.ball Y[i] M ∩ Metric.ball Y[j] M := fun h => hj h.2
        rw [Set.indicator_of_mem hi, Set.indicator_of_notMem hj, Set.indicator_of_notMem hij]; norm_num
      · have hij : u ∉ Metric.ball Y[i] M ∩ Metric.ball Y[j] M := fun h => hi h.1
        rw [Set.indicator_of_notMem hi, Set.indicator_of_mem hj, Set.indicator_of_notMem hij]; norm_num
      · have hij : u ∉ Metric.ball Y[i] M ∩ Metric.ball Y[j] M := fun h => hi h.1
        rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hj, Set.indicator_of_notMem hij]; norm_num
    rw [hprod, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : u ∈ Metric.ball Y[i] M ∩ Metric.ball Y[j] M
        · rw [Set.indicator_of_mem hij, Set.indicator_of_mem hij, ENNReal.ofReal_one]
        · rw [Set.indicator_of_notMem hij, Set.indicator_of_notMem hij, ENNReal.ofReal_zero]
      · intro j _; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · intro i _; exact Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  rw [hrew]
  have hsum_lint : ∀ (ι : Type) (s : Finset ι) (F : ι → E4 → ℝ≥0∞),
      (∀ i ∈ s, Measurable (F i)) →
      ∫⁻ u, ∑ i ∈ s, F i u ∂(uniformBallMeasure R) = ∑ i ∈ s, ∫⁻ u, F i u ∂(uniformBallMeasure R) := by
    intro ι s F
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert b s hb ih =>
      intro hF
      have h1 : (fun u => ∑ i ∈ insert b s, F i u) = fun u => F b u + ∑ i ∈ s, F i u := by
        funext u; exact Finset.sum_insert hb
      rw [h1, lintegral_add_left (hF b (Finset.mem_insert_self b s)),
        ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hb]
  rw [hsum_lint _ Finset.univ _ (fun i _ =>
    Finset.measurable_sum _ fun j _ =>
      measurable_const.indicator (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet)]
  have hterm : ∀ i j : Fin Y.length,
      ∫⁻ u, (Metric.ball Y[i] M ∩ Metric.ball Y[j] M).indicator (fun _ => (1 : ℝ≥0∞)) u
        ∂(uniformBallMeasure R) ≤
      (volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M) *
        ENNReal.ofReal (if i = j then 1 else Real.exp (4 * a * M ^ 2) * gaussianKernel a (Y[i] - Y[j])) := by
    intro i j
    rw [lintegral_indicator (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet,
      lintegral_const, one_mul, Measure.restrict_apply_univ]
    by_cases hne_inter : (Metric.ball Y[i] M ∩ Metric.ball Y[j] M).Nonempty
    · have hdist : ‖Y[i] - Y[j]‖ < 2 * M := by
        obtain ⟨u, hu1, hu2⟩ := hne_inter
        rw [Metric.mem_ball, dist_eq_norm] at hu1 hu2
        have htri : ‖Y[i] - Y[j]‖ ≤ ‖u - Y[i]‖ + ‖u - Y[j]‖ := by
          calc ‖Y[i] - Y[j]‖ = ‖(u - Y[j]) - (u - Y[i])‖ := by abel_nf
            _ ≤ ‖u - Y[j]‖ + ‖u - Y[i]‖ := norm_sub_le _ _
            _ = ‖u - Y[i]‖ + ‖u - Y[j]‖ := add_comm _ _
        linarith
      have hge1 : (1 : ℝ) ≤ if i = j then 1 else Real.exp (4 * a * M ^ 2) * gaussianKernel a (Y[i] - Y[j]) := by
        split_ifs with hij
        · exact le_rfl
        · unfold gaussianKernel
          rw [← Real.exp_add]
          have hsq : ‖Y[i] - Y[j]‖ ^ 2 ≤ 4 * M ^ 2 := by nlinarith [norm_nonneg (Y[i] - Y[j])]
          have harg : 0 ≤ 4 * a * M ^ 2 + -a * ‖Y[i] - Y[j]‖ ^ 2 := by nlinarith
          exact Real.one_le_exp harg
      have hmeas_le : uniformBallMeasure R (Metric.ball Y[i] M ∩ Metric.ball Y[j] M) ≤
          (volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M) := by
        unfold uniformBallMeasure
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          Measure.restrict_apply (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc volume ((Metric.ball Y[i] M ∩ Metric.ball Y[j] M) ∩ Metric.ball (0 : E4) R)
            ≤ volume (Metric.ball Y[i] M) := measure_mono (Set.inter_subset_left.trans Set.inter_subset_left)
          _ = volume (Metric.ball (0 : E4) M) := by
              rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
      calc uniformBallMeasure R (Metric.ball Y[i] M ∩ Metric.ball Y[j] M)
          ≤ (volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M) := hmeas_le
        _ = (volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa using ENNReal.ofReal_le_ofReal hge1) (by positivity)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne_inter, measure_empty]
      positivity
  have hsum_ij : ∑ i : Fin Y.length, ∫⁻ u, ∑ j : Fin Y.length,
        (Metric.ball Y[i] M ∩ Metric.ball Y[j] M).indicator (fun _ => (1 : ℝ≥0∞)) u ∂(uniformBallMeasure R) ≤
      ((volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M)) *
        ENNReal.ofReal ((Y.length : ℝ) * (1 + Real.exp (4 * a * M ^ 2) * finiteEnergy a Y)) := by
    have hinner : ∀ i : Fin Y.length,
        ∫⁻ u, ∑ j : Fin Y.length,
          (Metric.ball Y[i] M ∩ Metric.ball Y[j] M).indicator (fun _ => (1 : ℝ≥0∞)) u ∂(uniformBallMeasure R) ≤
        ((volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M)) *
          ∑ j : Fin Y.length,
            ENNReal.ofReal (if i = j then 1 else Real.exp (4 * a * M ^ 2) * gaussianKernel a (Y[i] - Y[j])) := by
      intro i
      rw [hsum_lint _ Finset.univ _ (fun j _ =>
        measurable_const.indicator (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet),
        Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hterm i j
    calc ∑ i : Fin Y.length, ∫⁻ u, ∑ j : Fin Y.length,
          (Metric.ball Y[i] M ∩ Metric.ball Y[j] M).indicator (fun _ => (1 : ℝ≥0∞)) u ∂(uniformBallMeasure R)
        ≤ ∑ i : Fin Y.length, ((volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M)) *
          ∑ j : Fin Y.length,
            ENNReal.ofReal (if i = j then 1 else Real.exp (4 * a * M ^ 2) * gaussianKernel a (Y[i] - Y[j])) :=
          Finset.sum_le_sum fun i _ => hinner i
      _ = ((volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M)) *
          ∑ i : Fin Y.length, ∑ j : Fin Y.length,
            ENNReal.ofReal (if i = j then 1 else Real.exp (4 * a * M ^ 2) * gaussianKernel a (Y[i] - Y[j])) := by
          rw [Finset.mul_sum]
      _ = ((volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M)) *
          ENNReal.ofReal ((Y.length : ℝ) * (1 + Real.exp (4 * a * M ^ 2) * finiteEnergy a Y)) := by
          congr 1
          have hinner_ofReal : ∀ i : Fin Y.length,
              ∑ j : Fin Y.length,
                ENNReal.ofReal (if i = j then 1 else Real.exp (4 * a * M ^ 2) * gaussianKernel a (Y[i] - Y[j])) =
              ENNReal.ofReal (∑ j : Fin Y.length,
                if i = j then 1 else Real.exp (4 * a * M ^ 2) * gaussianKernel a (Y[i] - Y[j])) := fun i =>
            (ENNReal.ofReal_sum_of_nonneg fun j _ => by
              split_ifs
              · exact zero_le_one
              · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le).symm
          simp_rw [hinner_ofReal]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => by
            split_ifs
            · exact zero_le_one
            · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
          congr 1
          have hNpos : (0 : ℝ) < (Y.length : ℝ) := by positivity
          have hsplit : ∑ i : Fin Y.length, ∑ j : Fin Y.length,
                (if i = j then (1 : ℝ) else Real.exp (4 * a * M ^ 2) * gaussianKernel a (Y[i] - Y[j])) =
              (Y.length : ℝ) + Real.exp (4 * a * M ^ 2) *
                ∑ i : Fin Y.length, ∑ j : Fin Y.length,
                  if i ≠ j then gaussianKernel a (Y[i] - Y[j]) else 0 := by
            have h1 : ∀ i : Fin Y.length,
                ∑ j : Fin Y.length,
                  (if i = j then (1 : ℝ) else Real.exp (4 * a * M ^ 2) * gaussianKernel a (Y[i] - Y[j])) =
                1 + Real.exp (4 * a * M ^ 2) *
                  ∑ j : Fin Y.length, if i ≠ j then gaussianKernel a (Y[i] - Y[j]) else 0 := by
              intro i
              rw [Finset.mul_sum]
              have hterm' : ∀ j : Fin Y.length,
                  (if i = j then (1 : ℝ) else Real.exp (4 * a * M ^ 2) * gaussianKernel a (Y[i] - Y[j])) =
                  (if i = j then (1 : ℝ) else 0) +
                    Real.exp (4 * a * M ^ 2) * (if i ≠ j then gaussianKernel a (Y[i] - Y[j]) else 0) := by
                intro j
                by_cases h : i = j <;> simp [h]
              simp_rw [hterm', Finset.sum_add_distrib]
              simp
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, ← Finset.mul_sum]
          rw [hsplit]
          unfold finiteEnergy
          field_simp [hNpos.ne']
  refine le_trans hsum_ij ?_
  have hvolR_pos : 0 < volume.real (Metric.ball (0 : E4) R) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hR).ne' measure_ball_lt_top.ne
  have hvolM_nn : 0 ≤ volume.real (Metric.ball (0 : E4) M) := ENNReal.toReal_nonneg
  have hE_nn : 0 ≤ 1 + Real.exp (4 * a * M ^ 2) * finiteEnergy a Y := by
    have := finiteEnergy_nonneg a Y
    have := (Real.exp_pos (4 * a * M ^ 2)).le
    nlinarith
  have heq_vol : (volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M) =
      ENNReal.ofReal (volume.real (Metric.ball (0 : E4) M) / volume.real (Metric.ball (0 : E4) R)) := by
    rw [ENNReal.ofReal_div_of_pos hvolR_pos, Measure.real, Measure.real,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne, ENNReal.ofReal_toReal measure_ball_lt_top.ne,
      div_eq_mul_inv, mul_comm]
  rw [heq_vol, ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  ring

/-- Monotone increasing continuous compactly supported approximations `β_{M, m} ↑ 1_{B_M}`. -/
private noncomputable def ballApprox (M : ℝ) (m : ℕ) (x : E4) : ℝ :=
  max 0 (min 1 (((m : ℝ) + 1) * (M - ‖x‖)))

private lemma continuous_ballApprox (M : ℝ) (m : ℕ) : Continuous (ballApprox M m) :=
  continuous_const.max (continuous_const.min (continuous_const.mul (continuous_const.sub continuous_norm)))

private lemma hasCompactSupport_ballApprox (M : ℝ) (m : ℕ) : HasCompactSupport (ballApprox M m) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (max M 0)) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  apply hx
  have hle0 : ((m : ℝ) + 1) * (M - ‖x‖) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [le_max_left M 0])
  unfold ballApprox
  rw [min_eq_right (le_trans hle0 zero_le_one), max_eq_left hle0]

private noncomputable def ballApproxCc (M : ℝ) (m : ℕ) : CcE4 :=
  ⟨ballApprox M m, continuous_ballApprox M m, hasCompactSupport_ballApprox M m⟩

private lemma ballApprox_nonneg (M : ℝ) (m : ℕ) (x : E4) : 0 ≤ ballApprox M m x :=
  le_max_left _ _

private lemma ballApprox_le_one (M : ℝ) (m : ℕ) (x : E4) : ballApprox M m x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma ballApprox_zero_of_ge {M : ℝ} (m : ℕ) {x : E4} (hx : M ≤ ‖x‖) :
    ballApprox M m x = 0 := by
  have hle0 : ((m : ℝ) + 1) * (M - ‖x‖) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  unfold ballApprox
  rw [min_eq_right (le_trans hle0 zero_le_one), max_eq_left hle0]

private lemma ballApprox_mono (M : ℝ) (x : E4) : Monotone (fun m => ballApprox M m x) := by
  intro m₁ m₂ hm
  unfold ballApprox
  by_cases h : M - ‖x‖ ≥ 0
  · have hmR : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm
    have hmul : ((m₁ : ℝ) + 1) * (M - ‖x‖) ≤ ((m₂ : ℝ) + 1) * (M - ‖x‖) :=
      mul_le_mul_of_nonneg_right (by linarith) h
    exact max_le_max_left 0 (min_le_min_left 1 hmul)
  · push Not at h
    have h1 : ((m₁ : ℝ) + 1) * (M - ‖x‖) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le
    have h2 : ((m₂ : ℝ) + 1) * (M - ‖x‖) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le
    dsimp only
    rw [min_eq_right (le_trans h1 zero_le_one), min_eq_right (le_trans h2 zero_le_one),
      max_eq_left h1, max_eq_left h2]

private lemma tendsto_ballApprox (M : ℝ) (x : E4) :
    Tendsto (fun m : ℕ => ballApprox M m x) atTop
      (nhds ((Metric.ball (0 : E4) M).indicator (fun _ => (1 : ℝ)) x)) := by
  by_cases hx : x ∈ Metric.ball (0 : E4) M
  · rw [Set.indicator_of_mem hx]
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hpos : 0 < M - ‖x‖ := by linarith
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (1 / (M - ‖x‖))) fun m hm => ?_
    have hge1 : 1 ≤ ((m : ℝ) + 1) * (M - ‖x‖) := by
      have h1 : 1 / (M - ‖x‖) ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hm)
      have h2 : 1 ≤ (m : ℝ) * (M - ‖x‖) := (div_le_iff₀ hpos).mp h1
      nlinarith
    unfold ballApprox
    rw [min_eq_left hge1, max_eq_right zero_le_one]
  · rw [Set.indicator_of_notMem hx]
    rw [Metric.mem_ball, dist_zero_right] at hx
    push Not at hx
    exact tendsto_const_nhds.congr fun m => (ballApprox_zero_of_ge m hx).symm

private lemma iSup_pairTest_ballApprox (X : CountingConfig) (M : ℝ) :
    (⨆ m : ℕ, ENNReal.ofReal (X.pairTest (ballApprox M m))) = ((X.countInBall M : ℕ) : ℝ≥0∞) := by
  have hle : ∀ m : ℕ, ENNReal.ofReal (X.pairTest (ballApprox M m)) ≤ ((X.countInBall M : ℕ) : ℝ≥0∞) := by
    intro m
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    rw [pairTest_eq_sum_ball X (fun x hx => ballApprox_zero_of_ge m hx)]
    unfold CountingConfig.countInBall
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have := mul_le_mul_of_nonneg_left (ballApprox_le_one M m x) (Nat.cast_nonneg (α := ℝ) (X.mult x))
    simpa using this
  apply le_antisymm (iSup_le hle)
  by_cases hemp : (X.locallyFinite M).toFinset = ∅
  · have h0 : X.countInBall M = 0 := by unfold CountingConfig.countInBall; rw [hemp]; simp
    simp [h0]
  · have hne : (X.locallyFinite M).toFinset.Nonempty := Finset.ne_empty_iff_nonempty.mp hemp
    let rmax : ℝ := (X.locallyFinite M).toFinset.sup' hne (fun x => ‖x‖)
    have hrmax_lt : rmax < M := by
      rw [Finset.sup'_lt_iff]
      intro x hx
      have hx1 : x ∈ Metric.ball (0 : E4) M := ((Set.Finite.mem_toFinset _).mp hx).1
      simpa [Metric.mem_ball, dist_zero_right] using hx1
    let m : ℕ := Nat.ceil (1 / (M - rmax))
    refine le_trans ?_ (le_iSup (fun k : ℕ => ENNReal.ofReal (X.pairTest (ballApprox M k))) m)
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    rw [pairTest_eq_sum_ball X (fun x hx => ballApprox_zero_of_ge m hx)]
    unfold CountingConfig.countInBall
    rw [Nat.cast_sum]
    refine le_of_eq (Finset.sum_congr rfl fun x hx => ?_)
    have hxle : ‖x‖ ≤ rmax := Finset.le_sup' (f := fun z : E4 => ‖z‖) hx
    have hpos : 0 < M - rmax := by linarith
    have hge1 : 1 ≤ ((m : ℝ) + 1) * (M - ‖x‖) := by
      have h1 : 1 / (M - rmax) ≤ (m : ℝ) := Nat.le_ceil _
      have h2 : 1 ≤ (m : ℝ) * (M - rmax) := (div_le_iff₀ hpos).mp h1
      nlinarith
    have h1 : ballApprox M m x = 1 := by
      unfold ballApprox
      rw [min_eq_left hge1, max_eq_right zero_le_one]
    rw [h1, mul_one]

/-- Fatou / lower-semicontinuous transfer for continuous nonnegative functions under `WeaklyConverges`. -/
private lemma lintegral_le_liminf_of_weaklyConverges
    {μs : ℕ → Measure CountingConfig} {μ : Measure CountingConfig}
    (hweak : WeaklyConverges μs μ) {g : CountingConfig → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ X, 0 ≤ g X) :
    ∫⁻ X, ENNReal.ofReal (g X) ∂μ ≤
      Filter.liminf (fun k => ∫⁻ X, ENNReal.ofReal (g X) ∂(μs k)) atTop := by
  have : IsProbabilityMeasure μ := hweak.1
  have : ∀ k, IsProbabilityMeasure (μs k) := hweak.2.1
  have hsup : (fun X => ENNReal.ofReal (g X)) =
      fun X => ⨆ T : ℕ, ENNReal.ofReal (min (T : ℝ) (g X)) := by
    funext X
    apply le_antisymm
    · refine le_trans ?_ (le_iSup (fun T : ℕ => ENNReal.ofReal (min (T : ℝ) (g X))) (Nat.ceil (g X)))
      rw [min_eq_right (Nat.le_ceil (g X))]
    · exact iSup_le fun T => ENNReal.ofReal_le_ofReal (min_le_right _ _)
  rw [hsup, lintegral_iSup]
  · refine iSup_le fun T => ?_
    let gT : BoundedContinuousFunction CountingConfig ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun X => min (T : ℝ) (g X), continuous_const.min hg_cont⟩
        (T : ℝ)
        (fun X Y => by
          rw [Real.dist_eq]
          dsimp only [ContinuousMap.coe_mk]
          have hX1 : 0 ≤ min (T : ℝ) (g X) := le_min (Nat.cast_nonneg T) (hg_nn X)
          have hX2 : min (T : ℝ) (g X) ≤ (T : ℝ) := min_le_left _ _
          have hY1 : 0 ≤ min (T : ℝ) (g Y) := le_min (Nat.cast_nonneg T) (hg_nn Y)
          have hY2 : min (T : ℝ) (g Y) ≤ (T : ℝ) := min_le_left _ _
          rw [abs_le]
          constructor <;> linarith)
    have hlim := hweak.2.2 gT
    have hnn_T : ∀ X, 0 ≤ gT X := fun X => le_min (Nat.cast_nonneg T) (hg_nn X)
    have hEq_μ : ∫⁻ X, ENNReal.ofReal (gT X) ∂μ = ENNReal.ofReal (∫ X, gT X ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (BoundedContinuousFunction.integrable μ gT)
        (Eventually.of_forall hnn_T)]
    have hEq_k : ∀ k, ∫⁻ X, ENNReal.ofReal (gT X) ∂(μs k) = ENNReal.ofReal (∫ X, gT X ∂(μs k)) := fun k => by
      rw [ofReal_integral_eq_lintegral_ofReal (BoundedContinuousFunction.integrable (μs k) gT)
        (Eventually.of_forall hnn_T)]
    change ∫⁻ X, ENNReal.ofReal (gT X) ∂μ ≤ _
    rw [hEq_μ]
    have hlim_enn : Tendsto (fun k => ENNReal.ofReal (∫ X, gT X ∂(μs k))) atTop
        (nhds (ENNReal.ofReal (∫ X, gT X ∂μ))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
    rw [← hlim_enn.liminf_eq]
    refine Filter.liminf_le_liminf (Eventually.of_forall fun k => ?_) (by isBoundedDefault) (by isBoundedDefault)
    rw [← hEq_k k]
    exact lintegral_mono fun X => le_iSup (fun T' : ℕ => ENNReal.ofReal (min (T' : ℝ) (g X))) T
  · intro T
    exact ENNReal.continuous_ofReal.measurable.comp (continuous_const.min hg_cont).measurable
  · intro T₁ T₂ hT X
    exact ENNReal.ofReal_le_ofReal (min_le_min_right (g X) (by exact_mod_cast hT))

/-- Uniform `L²` bound on `countInBall M` passes to the weak limit `μ`. -/
private lemma lintegral_countInBall_sq_le_of_weaklyConverges
    {μs : ℕ → Measure CountingConfig} {μ : Measure CountingConfig}
    (hweak : WeaklyConverges μs μ) {M B : ℝ} (_hB : 0 ≤ B)
    (hbdd : ∀ᶠ k in atTop, ∫⁻ X, ENNReal.ofReal (((X.countInBall M : ℕ) : ℝ) ^ 2) ∂(μs k) ≤
      ENNReal.ofReal B) :
    ∫⁻ X, ENNReal.ofReal (((X.countInBall M : ℕ) : ℝ) ^ 2) ∂μ ≤ ENNReal.ofReal B := by
  have hsup : (fun X : CountingConfig => ENNReal.ofReal (((X.countInBall M : ℕ) : ℝ) ^ 2)) =
      fun X => ⨆ m : ℕ, ENNReal.ofReal ((X.pairTest (ballApprox M m)) ^ 2) := by
    funext X
    have h1 := iSup_pairTest_ballApprox X M
    have hnn : ∀ m, 0 ≤ X.pairTest (ballApprox M m) := fun m => by
      rw [pairTest_eq_sum_ball X (fun x hx => ballApprox_zero_of_ge m hx)]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _) (ballApprox_nonneg M m x)
    have hmono : Monotone (fun m => ENNReal.ofReal (X.pairTest (ballApprox M m))) := fun m₁ m₂ hm => by
      apply ENNReal.ofReal_le_ofReal
      rw [pairTest_eq_sum_ball X (fun x hx => ballApprox_zero_of_ge m₁ hx),
        pairTest_eq_sum_ball X (fun x hx => ballApprox_zero_of_ge m₂ hx)]
      exact Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (ballApprox_mono M x hm) (Nat.cast_nonneg _)
    have hlhs : ENNReal.ofReal (((X.countInBall M : ℕ) : ℝ) ^ 2) =
        (((X.countInBall M : ℕ) : ℝ≥0∞)) ^ 2 := by
      rw [sq, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, sq]
    rw [hlhs, ← h1]
    apply le_antisymm
    · rw [sq, ENNReal.iSup_mul]
      refine iSup_le fun m₁ => ?_
      rw [ENNReal.mul_iSup]
      refine iSup_le fun m₂ => ?_
      refine le_trans ?_ (le_iSup (fun m => ENNReal.ofReal ((X.pairTest (ballApprox M m)) ^ 2)) (max m₁ m₂))
      rw [sq, ENNReal.ofReal_mul (hnn (max m₁ m₂))]
      exact mul_le_mul' (hmono (le_max_left m₁ m₂)) (hmono (le_max_right m₁ m₂))
    · refine iSup_le fun m => ?_
      rw [sq, ENNReal.ofReal_mul (hnn m), sq]
      exact mul_le_mul'
        (le_iSup (fun k : ℕ => ENNReal.ofReal (X.pairTest (ballApprox M k))) m)
        (le_iSup (fun k : ℕ => ENNReal.ofReal (X.pairTest (ballApprox M k))) m)
  rw [hsup, lintegral_iSup]
  · refine iSup_le fun m => ?_
    have hcont : Continuous (fun X : CountingConfig => (X.pairTest (ballApprox M m)) ^ 2) :=
      (continuous_pairTest (ballApproxCc M m)).pow 2
    have hfatou := lintegral_le_liminf_of_weaklyConverges hweak hcont (fun X => sq_nonneg _)
    refine le_trans hfatou ?_
    refine Filter.liminf_le_of_le (by isBoundedDefault) ?_
    intro b hb
    -- Need `b ≤ ENNReal.ofReal B`
    have hle_k : ∀ᶠ k in atTop,
        ∫⁻ X, ENNReal.ofReal ((X.pairTest (ballApprox M m)) ^ 2) ∂(μs k) ≤ ENNReal.ofReal B := by
      filter_upwards [hbdd] with k hk
      refine le_trans (lintegral_mono fun X => ?_) hk
      apply ENNReal.ofReal_le_ofReal
      have hnn_m : 0 ≤ X.pairTest (ballApprox M m) := by
        rw [pairTest_eq_sum_ball X (fun x hx => ballApprox_zero_of_ge m hx)]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _) (ballApprox_nonneg M m x)
      have hle_m : X.pairTest (ballApprox M m) ≤ (X.countInBall M : ℝ) := by
        rw [pairTest_eq_sum_ball X (fun x hx => ballApprox_zero_of_ge m hx)]
        unfold CountingConfig.countInBall
        rw [Nat.cast_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        have := mul_le_mul_of_nonneg_left (ballApprox_le_one M m x) (Nat.cast_nonneg (α := ℝ) (X.mult x))
        simpa using this
      exact pow_le_pow_left₀ hnn_m hle_m 2
    have hboth := hb.and hle_k
    obtain ⟨k, hk1, hk2⟩ := hboth.exists
    exact le_trans hk1 hk2
  · intro m
    exact ENNReal.continuous_ofReal.measurable.comp ((continuous_pairTest (ballApproxCc M m)).pow 2).measurable
  · intro m₁ m₂ hm X
    apply ENNReal.ofReal_le_ofReal
    have hnn1 : 0 ≤ X.pairTest (ballApprox M m₁) := by
      rw [pairTest_eq_sum_ball X (fun x hx => ballApprox_zero_of_ge m₁ hx)]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _) (ballApprox_nonneg M m₁ x)
    have hle12 : X.pairTest (ballApprox M m₁) ≤ X.pairTest (ballApprox M m₂) := by
      rw [pairTest_eq_sum_ball X (fun x hx => ballApprox_zero_of_ge m₁ hx),
        pairTest_eq_sum_ball X (fun x hx => ballApprox_zero_of_ge m₂ hx)]
      exact Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (ballApprox_mono M x hm) (Nat.cast_nonneg _)
    exact pow_le_pow_left₀ hnn1 hle12 2

/-- Uniform `L²`-bounded continuous functions converge in expectation under `WeaklyConverges`. -/
private lemma tendsto_integral_of_weak_of_sq_bdd
    {μs : ℕ → Measure CountingConfig} {μ : Measure CountingConfig}
    (hweak : WeaklyConverges μs μ) {g : CountingConfig → ℝ}
    (hg_cont : Continuous g) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ᶠ k in atTop, ∫⁻ X, ENNReal.ofReal ((g X) ^ 2) ∂(μs k) ≤ ENNReal.ofReal B) :
    Integrable g μ ∧ Tendsto (fun k => ∫ X, g X ∂(μs k)) atTop (nhds (∫ X, g X ∂μ)) := by
  have : IsProbabilityMeasure μ := hweak.1
  have : ∀ k, IsProbabilityMeasure (μs k) := hweak.2.1
  have hsq_μ : ∫⁻ X, ENNReal.ofReal ((g X) ^ 2) ∂μ ≤ ENNReal.ofReal B := by
    have hfatou := lintegral_le_liminf_of_weaklyConverges hweak (hg_cont.pow 2) (fun _ => sq_nonneg _)
    refine le_trans hfatou (Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
    obtain ⟨k, hk1, hk2⟩ := (hb.and hbdd).exists
    exact le_trans hk1 hk2
  have hint_of_sq : ∀ (ν : Measure CountingConfig) [IsProbabilityMeasure ν],
      ∫⁻ X, ENNReal.ofReal ((g X) ^ 2) ∂ν ≤ ENNReal.ofReal B →
      Integrable g ν ∧ Integrable (fun X => (g X) ^ 2) ν := by
    intro ν _ hν
    have hsq_int : Integrable (fun X => (g X) ^ 2) ν := by
      refine ⟨(hg_cont.pow 2).aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have heq : (fun X => ‖(g X) ^ 2‖ₑ) = fun X => ENNReal.ofReal ((g X) ^ 2) := by
        funext X
        rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
      rw [heq]
      exact lt_of_le_of_lt hν ENNReal.ofReal_lt_top
    have hg_int : Integrable g ν := by
      refine Integrable.mono' (hsq_int.add (integrable_const (1 : ℝ))) hg_cont.aestronglyMeasurable
        (Eventually.of_forall fun X => ?_)
      rw [Real.norm_eq_abs]
      dsimp only [Pi.add_apply]
      nlinarith [sq_abs (g X)]
    exact ⟨hg_int, hsq_int⟩
  have hμ_int := hint_of_sq μ hsq_μ
  refine ⟨hμ_int.1, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let T : ℝ := max (3 * (B + 1) / ε) 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let gT : BoundedContinuousFunction CountingConfig ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun X => max (-T) (min T (g X)), continuous_const.max (continuous_const.min hg_cont)⟩
      (2 * T)
      (fun X Y => by
        rw [Real.dist_eq]
        dsimp only [ContinuousMap.coe_mk]
        have hX1 : -T ≤ max (-T) (min T (g X)) := le_max_left _ _
        have hX2 : max (-T) (min T (g X)) ≤ T := max_le (by linarith) (min_le_left _ _)
        have hY1 : -T ≤ max (-T) (min T (g Y)) := le_max_left _ _
        have hY2 : max (-T) (min T (g Y)) ≤ T := max_le (by linarith) (min_le_left _ _)
        rw [abs_le]
        constructor <;> linarith)
  have htrunc_pt : ∀ X : CountingConfig, |g X - gT X| ≤ (g X) ^ 2 / T := by
    intro X
    change |g X - max (-T) (min T (g X))| ≤ (g X) ^ 2 / T
    by_cases h1 : g X > T
    · have hEq : max (-T) (min T (g X)) = T := by
        rw [min_eq_left h1.le, max_eq_right (by linarith)]
      rw [hEq, abs_of_nonneg (by linarith), le_div_iff₀ hT_pos]
      nlinarith
    · by_cases h2 : g X < -T
      · have hEq : max (-T) (min T (g X)) = -T := by
          rw [min_eq_right (by linarith), max_eq_left h2.le]
        rw [hEq, abs_of_nonpos (by linarith), le_div_iff₀ hT_pos]
        nlinarith
      · push Not at h1 h2
        have hEq : max (-T) (min T (g X)) = g X := by
          rw [min_eq_right h1, max_eq_right h2]
        rw [hEq, sub_self, abs_zero]
        positivity
  have htrunc_err : ∀ (ν : Measure CountingConfig) [IsProbabilityMeasure ν],
      ∫⁻ X, ENNReal.ofReal ((g X) ^ 2) ∂ν ≤ ENNReal.ofReal B →
      |∫ X, g X ∂ν - ∫ X, gT X ∂ν| ≤ B / T := by
    intro ν _ hν
    have hint := hint_of_sq ν hν
    rw [← integral_sub hint.1 (BoundedContinuousFunction.integrable ν gT), ← Real.norm_eq_abs]
    calc ‖∫ X, (g X - gT X) ∂ν‖
        ≤ ∫ X, ‖g X - gT X‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ X, (g X) ^ 2 / T ∂ν :=
          integral_mono (hint.1.sub (BoundedContinuousFunction.integrable ν gT)).norm
            (hint.2.div_const T) (fun X => by simpa [Real.norm_eq_abs] using htrunc_pt X)
      _ = (∫ X, (g X) ^ 2 ∂ν) / T := integral_div T _
      _ ≤ B / T := by
          refine div_le_div_of_nonneg_right ?_ hT_pos.le
          have h1 : ENNReal.ofReal (∫ X, (g X) ^ 2 ∂ν) ≤ ENNReal.ofReal B := by
            rw [ofReal_integral_eq_lintegral_ofReal hint.2 (Eventually.of_forall fun _ => sq_nonneg _)]
            exact hν
          exact (ENNReal.ofReal_le_ofReal_iff hB).mp h1
  have hBT : B / T < ε / 3 := by
    have hTge : 3 * (B + 1) / ε ≤ T := le_max_left _ _
    have h1 : 3 * (B + 1) ≤ T * ε := (div_le_iff₀ hε).mp hTge
    rw [div_lt_iff₀ hT_pos]
    nlinarith
  have hweak_T := Metric.tendsto_nhds.mp (hweak.2.2 gT) (ε / 3) (by positivity)
  filter_upwards [hbdd, hweak_T] with k hk hTk
  rw [Real.dist_eq] at hTk ⊢
  have he1 := htrunc_err (μs k) hk
  have he2 := htrunc_err μ hsq_μ
  have htri : |∫ X, g X ∂(μs k) - ∫ X, g X ∂μ| ≤
      |∫ X, g X ∂(μs k) - ∫ X, gT X ∂(μs k)| +
      |∫ X, gT X ∂(μs k) - ∫ X, gT X ∂μ| +
      |∫ X, g X ∂μ - ∫ X, gT X ∂μ| := by
    have h1 : ∫ X, g X ∂(μs k) - ∫ X, g X ∂μ =
        (∫ X, g X ∂(μs k) - ∫ X, gT X ∂(μs k)) +
        ((∫ X, gT X ∂(μs k) - ∫ X, gT X ∂μ) - (∫ X, g X ∂μ - ∫ X, gT X ∂μ)) := by ring
    rw [h1]
    calc |(∫ X, g X ∂(μs k) - ∫ X, gT X ∂(μs k)) +
            ((∫ X, gT X ∂(μs k) - ∫ X, gT X ∂μ) - (∫ X, g X ∂μ - ∫ X, gT X ∂μ))|
        ≤ |∫ X, g X ∂(μs k) - ∫ X, gT X ∂(μs k)| +
            |(∫ X, gT X ∂(μs k) - ∫ X, gT X ∂μ) - (∫ X, g X ∂μ - ∫ X, gT X ∂μ)| :=
          abs_add_le _ _
      _ ≤ |∫ X, g X ∂(μs k) - ∫ X, gT X ∂(μs k)| +
            (|∫ X, gT X ∂(μs k) - ∫ X, gT X ∂μ| + |∫ X, g X ∂μ - ∫ X, gT X ∂μ|) := by
          gcongr
          exact abs_sub _ _
      _ = _ := by ring
  linarith

/-- Exact first-moment identity for `pairTest f` under a limiting law with intensity `q`. -/
private lemma integral_pairTest_eq_q_mul_integral
    {Y : ℕ → List E4} {R : ℕ → ℝ} {a E q : ℝ} {μ : Measure CountingConfig}
    (ha : 0 < a) (hRpos : ∀ k, 0 < R k) (hRtop : Tendsto R atTop atTop)
    (hN : ∀ k, (Y k).length ≠ 0) (hball : ∀ k, ListInBall (Y k) (R k))
    (hdens : Tendsto (fun k => ((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k)))
      atTop (nhds q))
    (hE : Filter.limsup (fun k => ENNReal.ofReal (finiteEnergy a (Y k))) atTop ≤ ENNReal.ofReal E)
    (hweak : WeaklyConverges (fun k => recenteredLaw (Y k) (R k)) μ)
    (f : CcE4) :
    ∫ X, X.pairTest f.1 ∂μ = q * ∫ x, f.1 x ∂volume := by
  obtain ⟨R0, hR0⟩ := f.2.2.isCompact.isBounded.subset_closedBall (0 : E4)
  let M : ℝ := max R0 0 + 1
  have hM_pos : 0 < M := by dsimp only [M]; linarith [le_max_right R0 0]
  have hf_zero : ∀ x, M ≤ ‖x‖ → f.1 x = 0 := fun x hx => by
    by_contra hne
    have hmem := Metric.mem_closedBall.mp (hR0 (subset_tsupport _ hne))
    rw [dist_zero_right] at hmem
    dsimp only [M] at hx
    linarith [le_max_left R0 0]
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ x, |f.1 x| ≤ Cf := by
    have hcomp : IsCompact (Metric.closedBall (0 : E4) M) := isCompact_closedBall _ _
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn f.2.1.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : ‖x‖ ≤ M
    · have h1 := hC x (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx))
      rw [Real.norm_eq_abs] at h1
      exact le_trans h1 (le_max_left _ _)
    · push Not at hx
      rw [hf_zero x hx.le, abs_zero]
      exact le_max_right _ _
  -- Step 1: Uniform L² bound for `X ↦ X.pairTest f.1` under `recenteredLaw (Y k) (R k)`
  have hD_bdd : ∃ D, ∀ k, ((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k)) ≤ D := by
    obtain ⟨D, hD⟩ := hdens.bddAbove_range
    exact ⟨D, fun k => hD ⟨k, rfl⟩⟩
  obtain ⟨D0, hD0⟩ := hD_bdd
  let D : ℝ := max D0 1
  have hE_ev := eventually_le_of_limsup_ofReal_le hE
  let B : ℝ := Cf ^ 2 * (D * volume.real (Metric.ball (0 : E4) M) *
    (1 + Real.exp (4 * a * M ^ 2) * (max E 0 + 1)))
  have hB_nn : 0 ≤ B := by
    have : 0 ≤ D := le_trans zero_le_one (le_max_right D0 1)
    have : 0 ≤ volume.real (Metric.ball (0 : E4) M) := ENNReal.toReal_nonneg
    have : 0 ≤ Real.exp (4 * a * M ^ 2) := (Real.exp_pos _).le
    have : 0 ≤ max E 0 + 1 := by linarith [le_max_right E 0]
    dsimp only [B]; positivity
  have hsq_ev : ∀ᶠ k in atTop,
      ∫⁻ X, ENNReal.ofReal ((X.pairTest f.1) ^ 2) ∂(recenteredLaw (Y k) (R k)) ≤ ENNReal.ofReal B := by
    filter_upwards [hE_ev] with k hEk
    have hpt : ∀ X : CountingConfig,
        ENNReal.ofReal ((X.pairTest f.1) ^ 2) ≤
          ENNReal.ofReal (Cf ^ 2) * ENNReal.ofReal (((X.countInBall M : ℕ) : ℝ) ^ 2) := by
      intro X
      rw [← ENNReal.ofReal_mul (sq_nonneg Cf)]
      apply ENNReal.ofReal_le_ofReal
      have habs : |X.pairTest f.1| ≤ Cf * (X.countInBall M : ℝ) := by
        rw [pairTest_eq_sum_ball X hf_zero]
        unfold CountingConfig.countInBall
        rw [Nat.cast_sum, Finset.mul_sum]
        calc |∑ x ∈ (X.locallyFinite M).toFinset, (X.mult x : ℝ) * f.1 x|
            ≤ ∑ x ∈ (X.locallyFinite M).toFinset, |(X.mult x : ℝ) * f.1 x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x ∈ (X.locallyFinite M).toFinset, Cf * (X.mult x : ℝ) := by
              refine Finset.sum_le_sum fun x _ => ?_
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm Cf]
              exact mul_le_mul_of_nonneg_left (hCf.2 x) (Nat.cast_nonneg _)
      have hsq : (X.pairTest f.1) ^ 2 ≤ (Cf * (X.countInBall M : ℝ)) ^ 2 := by
        rw [← sq_abs (X.pairTest f.1)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      linarith [mul_pow Cf (X.countInBall M : ℝ) 2]
    calc ∫⁻ X, ENNReal.ofReal ((X.pairTest f.1) ^ 2) ∂(recenteredLaw (Y k) (R k))
        ≤ ∫⁻ X, ENNReal.ofReal (Cf ^ 2) * ENNReal.ofReal (((X.countInBall M : ℕ) : ℝ) ^ 2)
            ∂(recenteredLaw (Y k) (R k)) := lintegral_mono hpt
      _ = ENNReal.ofReal (Cf ^ 2) *
            ∫⁻ X, ENNReal.ofReal (((X.countInBall M : ℕ) : ℝ) ^ 2) ∂(recenteredLaw (Y k) (R k)) :=
          lintegral_const_mul _
            ((measurable_from_top (f := fun n : ℕ => ENNReal.ofReal ((n : ℝ) ^ 2))).comp (measurable_countInBall M))
      _ ≤ ENNReal.ofReal (Cf ^ 2) *
            ENNReal.ofReal (((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k)) *
              volume.real (Metric.ball (0 : E4) M) *
              (1 + Real.exp (4 * a * M ^ 2) * finiteEnergy a (Y k))) :=
          mul_le_mul_of_nonneg_left
            (lintegral_countInBall_sq_recenteredLaw_le ha (Y k) (hN k) (hRpos k) hM_pos) (by positivity)
      _ ≤ ENNReal.ofReal B := by
          rw [← ENNReal.ofReal_mul (sq_nonneg Cf)]
          apply ENNReal.ofReal_le_ofReal
          have hDk : ((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k)) ≤ D :=
            le_trans (hD0 k) (le_max_left _ _)
          have h1 : 1 + Real.exp (4 * a * M ^ 2) * finiteEnergy a (Y k) ≤
              1 + Real.exp (4 * a * M ^ 2) * (max E 0 + 1) := by
            have := (Real.exp_pos (4 * a * M ^ 2)).le; nlinarith
          have hnn1 : 0 ≤ 1 + Real.exp (4 * a * M ^ 2) * finiteEnergy a (Y k) := by
            have := finiteEnergy_nonneg a (Y k); have := (Real.exp_pos (4 * a * M ^ 2)).le; nlinarith
          have hvolM_nn : 0 ≤ volume.real (Metric.ball (0 : E4) M) := ENNReal.toReal_nonneg
          have hD_nn : 0 ≤ D := le_trans zero_le_one (le_max_right D0 1)
          have hmul1 : ((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k)) *
                volume.real (Metric.ball (0 : E4) M) ≤ D * volume.real (Metric.ball (0 : E4) M) :=
            mul_le_mul_of_nonneg_right hDk hvolM_nn
          have hmul2 := mul_le_mul hmul1 h1 hnn1 (mul_nonneg hD_nn hvolM_nn)
          exact mul_le_mul_of_nonneg_left hmul2 (sq_nonneg Cf)
  have hlim_weak := (tendsto_integral_of_weak_of_sq_bdd hweak (continuous_pairTest f) hB_nn hsq_ev).2
  -- Step 2: Direct calculation of `∫ X, X.pairTest f.1 ∂(recenteredLaw (Y k) (R k))` → `q * ∫ f`
  have hf_int : Integrable f.1 volume := f.2.1.integrable_of_hasCompactSupport f.2.2
  have hstrip := stripCount_div_vol_tendsto_zero ha hM_pos hRpos hRtop hN hball ⟨D0, hD0⟩ hE
  have hlim_direct : Tendsto (fun k => ∫ X, X.pairTest f.1 ∂(recenteredLaw (Y k) (R k)))
      atTop (nhds (q * ∫ x, f.1 x ∂volume)) := by
    have hdiff_le : ∀ k,
        |∫ X, X.pairTest f.1 ∂(recenteredLaw (Y k) (R k)) -
          (((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k))) * (∫ x, f.1 x ∂volume)| ≤
        ((stripCount (Y k) (R k) M : ℝ) / volume.real (Metric.ball (0 : E4) (R k))) *
          (2 * ∫ x, |f.1 x| ∂volume) := by
      intro k
      classical
      have hRk : 0 < R k := hRpos k
      have hvolR_pos : 0 < volume.real (Metric.ball (0 : E4) (R k)) :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hRk).ne' measure_ball_lt_top.ne
      have hInt_k : ∫ X, X.pairTest f.1 ∂(recenteredLaw (Y k) (R k)) =
          (volume.real (Metric.ball (0 : E4) (R k)))⁻¹ *
            ∑ i : Fin (Y k).length, ∫ u in Metric.ball (0 : E4) (R k), f.1 ((Y k)[i] - u) ∂volume := by
        unfold recenteredLaw
        rw [integral_map (continuous_shiftListToConfig (Y k)).measurable.aemeasurable
          (continuous_pairTest f).aestronglyMeasurable]
        unfold uniformBallMeasure
        rw [integral_smul_measure]
        simp only [ENNReal.toReal_inv, smul_eq_mul, Measure.real]
        congr 1
        have hpt_f : (fun u : E4 => (shiftListToConfig (Y k) u).pairTest f.1) =
            fun u => ∑ i : Fin (Y k).length, f.1 ((Y k)[i] - u) := by
          funext u; exact shiftListToConfig_pairTest (Y k) u f.1
        rw [hpt_f]
        have hsum_int : ∀ s : Finset (Fin (Y k).length),
            IntegrableOn (fun u : E4 => ∑ i ∈ s, f.1 ((Y k)[i] - u)) (Metric.ball (0 : E4) (R k)) volume ∧
            ∫ u in Metric.ball (0 : E4) (R k), (∑ i ∈ s, f.1 ((Y k)[i] - u)) ∂volume =
              ∑ i ∈ s, ∫ u in Metric.ball (0 : E4) (R k), f.1 ((Y k)[i] - u) ∂volume := by
          intro s
          induction s using Finset.induction_on with
          | empty => exact ⟨by simp, by simp⟩
          | insert b s hb ih =>
            have h1 : (fun u : E4 => ∑ i ∈ insert b s, f.1 ((Y k)[i] - u)) =
                fun u => f.1 ((Y k)[b] - u) + ∑ i ∈ s, f.1 ((Y k)[i] - u) := by
              funext u; exact Finset.sum_insert hb
            rw [h1]
            refine ⟨(hf_int.comp_sub_left (Y k)[b]).integrableOn.add ih.1, ?_⟩
            rw [integral_add (hf_int.comp_sub_left (Y k)[b]).integrableOn ih.1, ih.2, Finset.sum_insert hb]
        exact (hsum_int Finset.univ).2
      have hfull : ∀ i : Fin (Y k).length,
          ∫ u, f.1 ((Y k)[i] - u) ∂volume = ∫ x, f.1 x ∂volume := fun i =>
        integral_sub_left_eq_self f.1 volume (Y k)[i]
      have hterm_diff : ∀ i : Fin (Y k).length,
          |∫ u in Metric.ball (0 : E4) (R k), f.1 ((Y k)[i] - u) ∂volume - ∫ x, f.1 x ∂volume| ≤
          if R k - M ≤ ‖(Y k)[i]‖ then 2 * ∫ x, |f.1 x| ∂volume else 0 := by
        intro i
        by_cases hstrip_i : R k - M ≤ ‖(Y k)[i]‖
        · simp only [hstrip_i, ↓reduceIte]
          have h1 : |∫ u in Metric.ball (0 : E4) (R k), f.1 ((Y k)[i] - u) ∂volume| ≤
              ∫ x, |f.1 x| ∂volume := by
            rw [← Real.norm_eq_abs]
            calc ‖∫ u in Metric.ball (0 : E4) (R k), f.1 ((Y k)[i] - u) ∂volume‖
                ≤ ∫ u in Metric.ball (0 : E4) (R k), |f.1 ((Y k)[i] - u)| ∂volume := by
                  simpa [Real.norm_eq_abs] using
                    norm_integral_le_integral_norm (μ := volume.restrict (Metric.ball (0 : E4) (R k)))
                      (fun u => f.1 ((Y k)[i] - u))
              _ ≤ ∫ u, |f.1 ((Y k)[i] - u)| ∂volume :=
                  setIntegral_le_integral (hf_int.abs.comp_sub_left (Y k)[i])
                    (Eventually.of_forall fun _ => abs_nonneg _)
              _ = ∫ x, |f.1 x| ∂volume := integral_sub_left_eq_self (fun x => |f.1 x|) volume (Y k)[i]
          have h2 : |∫ x, f.1 x ∂volume| ≤ ∫ x, |f.1 x| ∂volume := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume) f.1
          calc |∫ u in Metric.ball (0 : E4) (R k), f.1 ((Y k)[i] - u) ∂volume - ∫ x, f.1 x ∂volume|
              ≤ |∫ u in Metric.ball (0 : E4) (R k), f.1 ((Y k)[i] - u) ∂volume| + |∫ x, f.1 x ∂volume| :=
                abs_sub _ _
            _ ≤ 2 * ∫ x, |f.1 x| ∂volume := by linarith
        · simp only [hstrip_i, ↓reduceIte]
          push Not at hstrip_i
          have heq_in : ∫ u in Metric.ball (0 : E4) (R k), f.1 ((Y k)[i] - u) ∂volume =
              ∫ u, f.1 ((Y k)[i] - u) ∂volume := by
            rw [← integral_indicator Metric.isOpen_ball.measurableSet]
            congr 1
            funext u
            by_cases hu : u ∈ Metric.ball (0 : E4) (R k)
            · rw [Set.indicator_of_mem hu]
            · rw [Set.indicator_of_notMem hu]
              symm
              apply hf_zero
              rw [Metric.mem_ball, dist_zero_right] at hu
              push Not at hu
              have htri : ‖u‖ ≤ ‖(Y k)[i]‖ + ‖(Y k)[i] - u‖ := by
                calc ‖u‖ = ‖(Y k)[i] - ((Y k)[i] - u)‖ := by rw [sub_sub_cancel]
                  _ ≤ _ := norm_sub_le _ _
              linarith
          rw [heq_in, hfull i, sub_self, abs_zero]
      rw [hInt_k]
      have hrewrite :
          (volume.real (Metric.ball (0 : E4) (R k)))⁻¹ *
            (∑ i : Fin (Y k).length, ∫ u in Metric.ball (0 : E4) (R k), f.1 ((Y k)[i] - u) ∂volume) -
          (((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k))) * (∫ x, f.1 x ∂volume) =
          (volume.real (Metric.ball (0 : E4) (R k)))⁻¹ *
            ∑ i : Fin (Y k).length,
              (∫ u in Metric.ball (0 : E4) (R k), f.1 ((Y k)[i] - u) ∂volume - ∫ x, f.1 x ∂volume) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hrewrite, abs_mul, abs_of_nonneg (inv_nonneg.mpr hvolR_pos.le)]
      calc (volume.real (Metric.ball (0 : E4) (R k)))⁻¹ *
            |∑ i : Fin (Y k).length,
              (∫ u in Metric.ball (0 : E4) (R k), f.1 ((Y k)[i] - u) ∂volume - ∫ x, f.1 x ∂volume)|
          ≤ (volume.real (Metric.ball (0 : E4) (R k)))⁻¹ *
            ∑ i : Fin (Y k).length,
              |∫ u in Metric.ball (0 : E4) (R k), f.1 ((Y k)[i] - u) ∂volume - ∫ x, f.1 x ∂volume| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hvolR_pos.le)
        _ ≤ (volume.real (Metric.ball (0 : E4) (R k)))⁻¹ *
            ∑ i : Fin (Y k).length, (if R k - M ≤ ‖(Y k)[i]‖ then 2 * ∫ x, |f.1 x| ∂volume else 0) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm_diff i)
              (inv_nonneg.mpr hvolR_pos.le)
        _ = ((stripCount (Y k) (R k) M : ℝ) / volume.real (Metric.ball (0 : E4) (R k))) *
            (2 * ∫ x, |f.1 x| ∂volume) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            unfold stripCount
            ring
    have hlim_main : Tendsto
        (fun k => (((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k))) * (∫ x, f.1 x ∂volume))
        atTop (nhds (q * ∫ x, f.1 x ∂volume)) := hdens.mul tendsto_const_nhds
    have hlim_err : Tendsto
        (fun k => ∫ X, X.pairTest f.1 ∂(recenteredLaw (Y k) (R k)) -
          (((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k))) * (∫ x, f.1 x ∂volume))
        atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun k => by simpa [Real.norm_eq_abs] using hdiff_le k) ?_
      simpa using hstrip.mul tendsto_const_nhds
    have hadd := hlim_err.add hlim_main
    simpa [sub_add_cancel] using hadd
  exact tendsto_nhds_unique hlim_weak hlim_direct

/-- Exact expectation of `X.countInBall R'` under a limiting law with intensity `q`. -/
private lemma integral_countInBall_eq_q_mul_vol
    {Y : ℕ → List E4} {R : ℕ → ℝ} {a E q : ℝ} {μ : Measure CountingConfig}
    (ha : 0 < a) (hRpos : ∀ k, 0 < R k) (hRtop : Tendsto R atTop atTop)
    (hN : ∀ k, (Y k).length ≠ 0) (hball : ∀ k, ListInBall (Y k) (R k))
    (hdens : Tendsto (fun k => ((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k)))
      atTop (nhds q))
    (hE : Filter.limsup (fun k => ENNReal.ofReal (finiteEnergy a (Y k))) atTop ≤ ENNReal.ofReal E)
    (hweak : WeaklyConverges (fun k => recenteredLaw (Y k) (R k)) μ)
    {R' : ℝ} (hR' : 0 < R') :
    ∫ X, ((X.countInBall R' : ℕ) : ℝ) ∂μ = q * volume.real (Metric.ball (0 : E4) R') := by
  have hq_nn : 0 ≤ q := ge_of_tendsto' hdens fun k => by
    have hvolR_pos : 0 < volume.real (Metric.ball (0 : E4) (R k)) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (hRpos k)).ne' measure_ball_lt_top.ne
    positivity
  have hlint : ∫⁻ X, ((X.countInBall R' : ℕ) : ℝ≥0∞) ∂μ =
      ENNReal.ofReal (q * volume.real (Metric.ball (0 : E4) R')) := by
    have hfun : (fun X : CountingConfig => ((X.countInBall R' : ℕ) : ℝ≥0∞)) =
        fun X => ⨆ m : ℕ, ENNReal.ofReal (X.pairTest (ballApprox R' m)) := by
      funext X; exact (iSup_pairTest_ballApprox X R').symm
    rw [hfun, lintegral_iSup]
    · have hterm : ∀ m : ℕ,
          ∫⁻ X, ENNReal.ofReal (X.pairTest (ballApprox R' m)) ∂μ =
            ENNReal.ofReal (q * ∫ x, ballApprox R' m x ∂volume) := by
        intro m
        have hnn_m : ∀ X : CountingConfig, 0 ≤ X.pairTest (ballApprox R' m) := fun X => by
          rw [pairTest_eq_sum_ball X (fun x hx => ballApprox_zero_of_ge m hx)]
          exact Finset.sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _) (ballApprox_nonneg R' m x)
        -- Use `integral_pairTest_eq_q_mul_integral` and `ofReal_integral_eq_lintegral_ofReal`
        have hint_m : Integrable (fun X : CountingConfig => X.pairTest (ballApprox R' m)) μ := by
          obtain ⟨D, hD⟩ := hdens.bddAbove_range
          let D' : ℝ := max D 1
          have hE_ev := eventually_le_of_limsup_ofReal_le hE
          let B : ℝ := D' * volume.real (Metric.ball (0 : E4) R') *
            (1 + Real.exp (4 * a * R' ^ 2) * (max E 0 + 1))
          have hB_nn : 0 ≤ B := by
            have : 0 ≤ D' := le_trans zero_le_one (le_max_right D 1)
            have : 0 ≤ volume.real (Metric.ball (0 : E4) R') := ENNReal.toReal_nonneg
            have : 0 ≤ Real.exp (4 * a * R' ^ 2) := (Real.exp_pos _).le
            have : 0 ≤ max E 0 + 1 := by linarith [le_max_right E 0]
            dsimp only [B]; positivity
          have hsq_ev : ∀ᶠ k in atTop,
              ∫⁻ X, ENNReal.ofReal ((X.pairTest (ballApprox R' m)) ^ 2) ∂(recenteredLaw (Y k) (R k)) ≤
                ENNReal.ofReal B := by
            filter_upwards [hE_ev] with k hEk
            refine le_trans (lintegral_mono fun X => ?_)
              (le_trans (lintegral_countInBall_sq_recenteredLaw_le ha (Y k) (hN k) (hRpos k) hR') ?_)
            · apply ENNReal.ofReal_le_ofReal
              have hle : X.pairTest (ballApprox R' m) ≤ (X.countInBall R' : ℝ) := by
                rw [pairTest_eq_sum_ball X (fun x hx => ballApprox_zero_of_ge m hx)]
                unfold CountingConfig.countInBall
                rw [Nat.cast_sum]
                refine Finset.sum_le_sum fun x _ => ?_
                have := mul_le_mul_of_nonneg_left (ballApprox_le_one R' m x)
                  (Nat.cast_nonneg (α := ℝ) (X.mult x))
                simpa using this
              exact pow_le_pow_left₀ (hnn_m X) hle 2
            · apply ENNReal.ofReal_le_ofReal
              have hDk : ((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k)) ≤ D' :=
                le_trans (hD ⟨k, rfl⟩) (le_max_left _ _)
              have h1 : 1 + Real.exp (4 * a * R' ^ 2) * finiteEnergy a (Y k) ≤
                  1 + Real.exp (4 * a * R' ^ 2) * (max E 0 + 1) := by
                have := (Real.exp_pos (4 * a * R' ^ 2)).le; nlinarith
              have hnn1 : 0 ≤ 1 + Real.exp (4 * a * R' ^ 2) * finiteEnergy a (Y k) := by
                have := finiteEnergy_nonneg a (Y k); have := (Real.exp_pos (4 * a * R' ^ 2)).le; nlinarith
              have hvol_nn : 0 ≤ volume.real (Metric.ball (0 : E4) R') := ENNReal.toReal_nonneg
              have hD'_nn : 0 ≤ D' := le_trans zero_le_one (le_max_right D 1)
              exact mul_le_mul (mul_le_mul_of_nonneg_right hDk hvol_nn) h1 hnn1 (mul_nonneg hD'_nn hvol_nn)
          exact (tendsto_integral_of_weak_of_sq_bdd hweak (continuous_pairTest (ballApproxCc R' m))
            hB_nn hsq_ev).1
        rw [← ofReal_integral_eq_lintegral_ofReal hint_m (Eventually.of_forall hnn_m)]
        have hpair_m := integral_pairTest_eq_q_mul_integral ha hRpos hRtop hN hball hdens hE hweak (ballApproxCc R' m)
        exact congrArg ENNReal.ofReal hpair_m
      simp_rw [hterm]
      have hmono_int : Monotone (fun m : ℕ => ENNReal.ofReal (q * ∫ x, ballApprox R' m x ∂volume)) := by
        intro m₁ m₂ hm
        apply ENNReal.ofReal_le_ofReal
        refine mul_le_mul_of_nonneg_left ?_ hq_nn
        exact integral_mono
          ((continuous_ballApprox R' m₁).integrable_of_hasCompactSupport (hasCompactSupport_ballApprox R' m₁))
          ((continuous_ballApprox R' m₂).integrable_of_hasCompactSupport (hasCompactSupport_ballApprox R' m₂))
          (fun x => ballApprox_mono R' x hm)
      have hlim_vol : Tendsto (fun m : ℕ => ∫ x, ballApprox R' m x ∂volume) atTop
          (nhds (volume.real (Metric.ball (0 : E4) R'))) := by
        have hdom : Integrable ((Metric.ball (0 : E4) R').indicator (fun _ => (1 : ℝ))) volume :=
          IntegrableOn.integrable_indicator (integrableOn_const measure_ball_lt_top.ne)
            Metric.isOpen_ball.measurableSet
        have h := tendsto_integral_of_dominated_convergence
          (fun x => (Metric.ball (0 : E4) R').indicator (fun _ => (1 : ℝ)) x)
          (fun m => (continuous_ballApprox R' m).aestronglyMeasurable)
          hdom
          (fun m => Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (ballApprox_nonneg R' m x)]
            by_cases hx : x ∈ Metric.ball (0 : E4) R'
            · rw [Set.indicator_of_mem hx]; exact ballApprox_le_one R' m x
            · rw [Set.indicator_of_notMem hx]
              rw [Metric.mem_ball, dist_zero_right] at hx
              push Not at hx
              rw [ballApprox_zero_of_ge m hx])
          (Eventually.of_forall fun x => tendsto_ballApprox R' x)
        have heq_ind : ∫ x, (Metric.ball (0 : E4) R').indicator (fun _ => (1 : ℝ)) x ∂volume =
            volume.real (Metric.ball (0 : E4) R') := by
          rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
        rwa [heq_ind] at h
      have hlim_enn : Tendsto (fun m : ℕ => ENNReal.ofReal (q * ∫ x, ballApprox R' m x ∂volume))
          atTop (nhds (ENNReal.ofReal (q * volume.real (Metric.ball (0 : E4) R')))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul hlim_vol)
      exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_int) hlim_enn
    · intro m
      exact ENNReal.continuous_ofReal.measurable.comp (continuous_pairTest (ballApproxCc R' m)).measurable
    · intro m₁ m₂ hm X
      apply ENNReal.ofReal_le_ofReal
      rw [pairTest_eq_sum_ball X (fun x hx => ballApprox_zero_of_ge m₁ hx),
        pairTest_eq_sum_ball X (fun x hx => ballApprox_zero_of_ge m₂ hx)]
      exact Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (ballApprox_mono R' x hm) (Nat.cast_nonneg _)
  have hint : Integrable (fun X : CountingConfig => ((X.countInBall R' : ℕ) : ℝ)) μ := by
    refine ⟨(measurable_from_top.comp (measurable_countInBall R')).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have heq : (fun X : CountingConfig => ‖((X.countInBall R' : ℕ) : ℝ)‖ₑ) =
        fun X => ((X.countInBall R' : ℕ) : ℝ≥0∞) := by
      funext X
      rw [Real.eNorm_eq_ofReal (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [heq, hlint]
    exact ENNReal.ofReal_lt_top
  have hEq : ENNReal.ofReal (∫ X, ((X.countInBall R' : ℕ) : ℝ) ∂μ) =
      ENNReal.ofReal (q * volume.real (Metric.ball (0 : E4) R')) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => Nat.cast_nonneg _)]
    simpa [ENNReal.ofReal_natCast] using hlint
  have h1 := congrArg ENNReal.toReal hEq
  have hnn_rhs : 0 ≤ q * volume.real (Metric.ball (0 : E4) R') := mul_nonneg hq_nn ENNReal.toReal_nonneg
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => Nat.cast_nonneg _),
    ENNReal.toReal_ofReal hnn_rhs] at h1
  exact h1

/-- Eventual `≥ 0.7 N_k` `0.85`-separated sites from `hAJ.base_weight_bound`. -/
private lemma eventually_isolated_list_of_base_weight
    (hAJ : InputAJ) {Y : ℕ → List E4} {R : ℕ → ℝ} {a : ℝ}
    (ha : 0 < a) (h1 : SatisfiesHyp1 Y R)
    (hcomp : Filter.limsup (fun k => ENNReal.ofReal (finiteEnergy a (Y k))) atTop ≤
      ENNReal.ofReal (energyD4 a)) :
    ∀ᶠ k in atTop,
      (7 / 10 : ℝ) * ((Y k).length : ℝ) ≤
        ((Finset.univ.filter fun i : Fin (Y k).length =>
          ∀ j : Fin (Y k).length, j ≠ i →
            (85 / 100 : ℝ) < ‖(Y k)[i] - (Y k)[j]‖).card : ℝ) := by
  classical
  have hbw := hAJ.base_weight_bound Y R a ha h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 hcomp
  have hlt : Filter.limsup (fun k => ENNReal.ofReal (finiteWeightedSum ajBaseWeight (Y k))) atTop <
      ENNReal.ofReal (24 / 10 : ℝ) := by
    refine lt_of_le_of_lt hbw ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  have hev := Filter.eventually_lt_of_limsup_lt hlt
  filter_upwards [hev] with k hk
  have hsum_lt : finiteWeightedSum ajBaseWeight (Y k) < 24 / 10 := by
    by_contra hnot
    push Not at hnot
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hnot) hk
  let good : Finset (Fin (Y k).length) := Finset.univ.filter fun i =>
    ∀ j : Fin (Y k).length, j ≠ i → (85 / 100 : ℝ) < ‖(Y k)[i] - (Y k)[j]‖
  let bad : Finset (Fin (Y k).length) := Finset.univ.filter fun i =>
    ∃ j : Fin (Y k).length, j ≠ i ∧ ‖(Y k)[i] - (Y k)[j]‖ ≤ 85 / 100
  have hdisj : Disjoint good bad := by
    rw [Finset.disjoint_left]
    intro i hig hib
    obtain ⟨j, hjne, hjle⟩ := (Finset.mem_filter.mp hib).2
    have hjgt := (Finset.mem_filter.mp hig).2 j hjne
    linarith
  have hunion : good ∪ bad = Finset.univ := by
    ext i
    simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h : ∀ j : Fin (Y k).length, j ≠ i → (85 / 100 : ℝ) < ‖(Y k)[i] - (Y k)[j]‖
    · exact Or.inl h
    · push Not at h
      exact Or.inr h
  have hcard_add : good.card + bad.card = (Y k).length := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hbw_nn : ∀ r : ℝ, 0 ≤ ajBaseWeight r := fun r => by
    unfold ajBaseWeight; split_ifs <;> norm_num
  have hbad_le : 8 * (bad.card : ℝ) ≤ ((Y k).length : ℝ) * finiteWeightedSum ajBaseWeight (Y k) := by
    have hNpos : (0 : ℝ) < ((Y k).length : ℝ) := by have := h1.2.2.1 k; positivity
    have hE_eq : ((Y k).length : ℝ) * finiteWeightedSum ajBaseWeight (Y k) =
        ∑ i : Fin (Y k).length, ∑ j : Fin (Y k).length,
          if i ≠ j then ajBaseWeight ‖(Y k)[i] - (Y k)[j]‖ else 0 := by
      unfold finiteWeightedSum
      field_simp [hNpos.ne']
    rw [hE_eq]
    calc 8 * (bad.card : ℝ)
        = ∑ _i ∈ bad, (8 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ bad, ∑ j : Fin (Y k).length,
            if i ≠ j then ajBaseWeight ‖(Y k)[i] - (Y k)[j]‖ else 0 := by
          refine Finset.sum_le_sum fun i hi => ?_
          obtain ⟨j, hjne, hjle⟩ := (Finset.mem_filter.mp hi).2
          have hsingle := Finset.single_le_sum
            (f := fun j' : Fin (Y k).length =>
              if i ≠ j' then ajBaseWeight ‖(Y k)[i] - (Y k)[j']‖ else 0)
            (fun j' _ => by split_ifs <;> [exact hbw_nn _; exact le_rfl])
            (Finset.mem_univ j)
          have hne_ij : i ≠ j := hjne.symm
          simp only [hne_ij, ne_eq, not_false_eq_true, ↓reduceIte] at hsingle
          have h8 : ajBaseWeight ‖(Y k)[i] - (Y k)[j]‖ = 8 := by
            unfold ajBaseWeight
            simp only [hjle, ↓reduceIte]
          linarith
      _ ≤ ∑ i : Fin (Y k).length, ∑ j : Fin (Y k).length,
            if i ≠ j then ajBaseWeight ‖(Y k)[i] - (Y k)[j]‖ else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
            Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hbw_nn _; exact le_rfl]
  have hcard_addR : (good.card : ℝ) + (bad.card : ℝ) = ((Y k).length : ℝ) := by exact_mod_cast hcard_add
  have hN_nn : (0 : ℝ) ≤ ((Y k).length : ℝ) := Nat.cast_nonneg _
  change (7 / 10 : ℝ) * ((Y k).length : ℝ) ≤ (good.card : ℝ)
  nlinarith

/-! ## Section 3B: Intensity Measure, Pair-Intensity Measure, and Master Transfer Lemma -/

/-- Total multiplicity of `X` in an arbitrary set `s ⊆ E4`, as an extended nonnegative real. -/
private noncomputable def countInSet (X : CountingConfig) (s : Set E4) : ℝ≥0∞ :=
  ∑' x : E4, s.indicator (fun y => (X.mult y : ℝ≥0∞)) x

private lemma countInSet_ball_eq (X : CountingConfig) (R : ℝ) :
    countInSet X (Metric.ball (0 : E4) R) = ((X.countInBall R : ℕ) : ℝ≥0∞) := by
  unfold countInSet CountingConfig.countInBall
  rw [tsum_eq_sum (s := (X.locallyFinite R).toFinset)]
  · rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Set.indicator_of_mem ((Set.Finite.mem_toFinset _).mp hx).1]
  · intro x hx
    by_cases hmem : x ∈ Metric.ball (0 : E4) R
    · rw [Set.indicator_of_mem hmem]
      by_cases hm : X.mult x = 0
      · simp [hm]
      · exfalso; exact hx ((Set.Finite.mem_toFinset _).mpr ⟨hmem, hm⟩)
    · rw [Set.indicator_of_notMem hmem]

/-- Monotone increasing `CcE4` approximations `openApprox U N m ↑ 1_U` for open `U ⊆ B_N`. -/
private noncomputable def openApprox (U : Set E4) (m : ℕ) (x : E4) : ℝ :=
  min 1 (((m : ℝ) + 1) * Metric.infDist x Uᶜ)

private lemma continuous_openApprox (U : Set E4) (m : ℕ) : Continuous (openApprox U m) :=
  continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ))

private lemma openApprox_nonneg (U : Set E4) (m : ℕ) (x : E4) : 0 ≤ openApprox U m x :=
  le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg)

private lemma openApprox_le_one (U : Set E4) (m : ℕ) (x : E4) : openApprox U m x ≤ 1 :=
  min_le_left _ _

private lemma openApprox_zero_of_notMem {U : Set E4} (m : ℕ) {x : E4} (hx : x ∉ U) :
    openApprox U m x = 0 := by
  unfold openApprox
  have h0 : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hx
  rw [h0, mul_zero, min_eq_right zero_le_one]

private lemma openApprox_mono (U : Set E4) (x : E4) : Monotone (fun m => openApprox U m x) := by
  intro m₁ m₂ hm
  unfold openApprox
  dsimp only
  have hmR : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm
  exact min_le_min_left 1 (mul_le_mul_of_nonneg_right (by linarith) Metric.infDist_nonneg)

private lemma hasCompactSupport_openApprox {U : Set E4} {N : ℕ} (hU : U ⊆ Metric.ball (0 : E4) (N : ℝ))
    (m : ℕ) : HasCompactSupport (openApprox U m) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (N : ℝ)) ?_
  intro x hx
  have hxU : x ∈ U := by
    by_contra hnot
    exact hx (openApprox_zero_of_notMem m hnot)
  have hball := hU hxU
  exact Metric.ball_subset_closedBall hball

private noncomputable def openApproxCc {U : Set E4} {N : ℕ} (hU : U ⊆ Metric.ball (0 : E4) (N : ℝ))
    (m : ℕ) : CcE4 :=
  ⟨openApprox U m, continuous_openApprox U m, hasCompactSupport_openApprox hU m⟩

private lemma openApprox_eq_one_eventually {U : Set E4} {N : ℕ} (hUo : IsOpen U)
    (hU : U ⊆ Metric.ball (0 : E4) (N : ℝ)) {x : E4} (hx : x ∈ U) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, openApprox U m x = 1 := by
  have hne : Uᶜ.Nonempty := by
    let y : E4 := (N + 1 : ℝ) • stdBasis4 0
    refine ⟨y, fun hy => ?_⟩
    have hball := Metric.mem_ball.mp (hU hy)
    rw [dist_zero_right] at hball
    have hny : ‖y‖ = (N + 1 : ℝ) := by
      dsimp only [y]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖stdBasis4 0‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
        simp [stdBasis4]
      rw [h1, mul_one]
    linarith
  have hd_pos : 0 < Metric.infDist x Uᶜ := by
    rw [← hUo.isClosed_compl.notMem_iff_infDist_pos hne]
    exact not_not.mpr hx
  refine ⟨Nat.ceil (1 / Metric.infDist x Uᶜ), fun m hm => ?_⟩
  unfold openApprox
  have hge1 : 1 ≤ ((m : ℝ) + 1) * Metric.infDist x Uᶜ := by
    have h1 : 1 / Metric.infDist x Uᶜ ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hm)
    have h2 : 1 ≤ (m : ℝ) * Metric.infDist x Uᶜ := (div_le_iff₀ hd_pos).mp h1
    nlinarith
  rw [min_eq_left hge1]

private lemma countInSet_eq_iSup_openApprox (X : CountingConfig) {U : Set E4} {N : ℕ}
    (hUo : IsOpen U) (hU : U ⊆ Metric.ball (0 : E4) (N : ℝ)) :
    countInSet X U = ⨆ m : ℕ, ENNReal.ofReal (X.pairTest (openApprox U m)) := by
  have hzero : ∀ m x, (N : ℝ) ≤ ‖x‖ → openApprox U m x = 0 := fun m x hx =>
    openApprox_zero_of_notMem m fun hxU => by
      have hb := Metric.mem_ball.mp (hU hxU)
      rw [dist_zero_right] at hb
      linarith
  have hsum_U : countInSet X U =
      ∑ x ∈ (X.locallyFinite (N : ℝ)).toFinset, U.indicator (fun y => (X.mult y : ℝ≥0∞)) x := by
    unfold countInSet
    rw [tsum_eq_sum]
    intro x hx
    by_cases hxU : x ∈ U
    · rw [Set.indicator_of_mem hxU]
      by_cases hm : X.mult x = 0
      · simp [hm]
      · exfalso; exact hx ((Set.Finite.mem_toFinset _).mpr ⟨hU hxU, hm⟩)
    · rw [Set.indicator_of_notMem hxU]
  rw [hsum_U]
  apply le_antisymm
  · -- Pick one m large enough for all finitely many points in U ∩ (X.locallyFinite N)
    let S : Finset E4 := (X.locallyFinite (N : ℝ)).toFinset
    have hex : ∀ x ∈ S, ∃ m₀ : ℕ, ∀ m ≥ m₀,
        U.indicator (fun y => (X.mult y : ℝ≥0∞)) x ≤ ENNReal.ofReal ((X.mult x : ℝ) * openApprox U m x) := by
      intro x _
      by_cases hxU : x ∈ U
      · obtain ⟨m₀, hm₀⟩ := openApprox_eq_one_eventually hUo hU hxU
        refine ⟨m₀, fun m hm => ?_⟩
        rw [Set.indicator_of_mem hxU, hm₀ m hm, mul_one, ENNReal.ofReal_natCast]
      · refine ⟨0, fun m _ => ?_⟩
        rw [Set.indicator_of_notMem hxU]; positivity
    choose mOf hmOf using hex
    let M0 : ℕ := S.attach.sup (fun x => mOf x.1 x.2)
    refine le_trans ?_ (le_iSup (fun m => ENNReal.ofReal (X.pairTest (openApprox U m))) M0)
    rw [pairTest_eq_sum_ball X (hzero M0),
      ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (Nat.cast_nonneg _) (openApprox_nonneg U M0 x))]
    refine Finset.sum_le_sum fun x hx => ?_
    exact hmOf x hx M0 (Finset.le_sup (f := fun y : {y // y ∈ S} => mOf y.1 y.2) (Finset.mem_attach S ⟨x, hx⟩))
  · refine iSup_le fun m => ?_
    rw [pairTest_eq_sum_ball X (hzero m),
      ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (Nat.cast_nonneg _) (openApprox_nonneg U m x))]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hxU : x ∈ U
    · rw [Set.indicator_of_mem hxU, ← ENNReal.ofReal_natCast]
      apply ENNReal.ofReal_le_ofReal
      have := mul_le_mul_of_nonneg_left (openApprox_le_one U m x) (Nat.cast_nonneg (α := ℝ) (X.mult x))
      simpa using this
    · rw [Set.indicator_of_notMem hxU, openApprox_zero_of_notMem m hxU, mul_zero, ENNReal.ofReal_zero]

private lemma countInSet_iUnion_disjoint (X : CountingConfig) {s : ℕ → Set E4}
    (hdisj : Pairwise (Function.onFun Disjoint s)) :
    countInSet X (⋃ n, s n) = ∑' n, countInSet X (s n) := by
  unfold countInSet
  rw [tsum_comm]
  congr 1
  funext x
  by_cases hx : ∃ n, x ∈ s n
  · obtain ⟨n₀, hn₀⟩ := hx
    rw [Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨n₀, hn₀⟩), tsum_eq_single n₀]
    · rw [Set.indicator_of_mem hn₀]
    · intro n hn
      have hnot : x ∉ s n := fun hmem => (Set.disjoint_left.mp (hdisj hn) hmem) hn₀
      rw [Set.indicator_of_notMem hnot]
  · push Not at hx
    rw [Set.indicator_of_notMem (by simpa using hx)]
    symm
    refine tsum_eq_zero_iff.mpr fun n => ?_
    rw [Set.indicator_of_notMem (hx n)]

private lemma countInSet_add_compl (X : CountingConfig) (s t : Set E4) :
    countInSet X (s ∩ t) + countInSet X (sᶜ ∩ t) = countInSet X t := by
  unfold countInSet
  rw [← tsum_add]
  congr 1
  funext x
  by_cases hxt : x ∈ t
  · by_cases hxs : x ∈ s
    · have hm1 : x ∈ s ∩ t := ⟨hxs, hxt⟩
      have hm2 : x ∉ sᶜ ∩ t := fun h => h.1 hxs
      rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, Set.indicator_of_mem hxt, add_zero]
    · have hm1 : x ∉ s ∩ t := fun h => hxs h.1
      have hm2 : x ∈ sᶜ ∩ t := ⟨hxs, hxt⟩
      rw [Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2, Set.indicator_of_mem hxt, zero_add]
  · have hm1 : x ∉ s ∩ t := fun h => hxt h.2
    have hm2 : x ∉ sᶜ ∩ t := fun h => hxt h.2
    rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2, Set.indicator_of_notMem hxt, add_zero]

/-- `X ↦ countInSet X s` is Borel measurable for every Borel set `s ⊆ E4`. -/
private lemma measurable_countInSet {s : Set E4} (hs : MeasurableSet s) :
    Measurable (fun X : CountingConfig => countInSet X s) := by
  have hball_inter : ∀ (N : ℕ) {t : Set E4} (_ht : MeasurableSet t),
      Measurable (fun X : CountingConfig => countInSet X (t ∩ Metric.ball (0 : E4) (N : ℝ))) := by
    intro N t ht
    induction t, ht using MeasurableSpace.induction_on_inter
      (BorelSpace.measurable_eq (α := E4)) (@isPiSystem_isOpen E4 _) with
    | empty =>
      simp only [Set.empty_inter, countInSet, Set.indicator_empty, tsum_zero]
      exact measurable_const
    | basic U hUo =>
      have hsub : U ∩ Metric.ball (0 : E4) (N : ℝ) ⊆ Metric.ball (0 : E4) (N : ℝ) := Set.inter_subset_right
      have heq : (fun X : CountingConfig => countInSet X (U ∩ Metric.ball (0 : E4) (N : ℝ))) =
          fun X => ⨆ m : ℕ, ENNReal.ofReal (X.pairTest (openApprox (U ∩ Metric.ball (0 : E4) (N : ℝ)) m)) := by
        funext X
        exact countInSet_eq_iSup_openApprox X (hUo.inter Metric.isOpen_ball) hsub
      rw [heq]
      exact Measurable.iSup fun m =>
        ENNReal.continuous_ofReal.measurable.comp (continuous_pairTest (openApproxCc hsub m)).measurable
    | compl t _ ih =>
      have hsub : (fun X : CountingConfig => countInSet X (tᶜ ∩ Metric.ball (0 : E4) (N : ℝ))) =
          fun X => ((X.countInBall (N : ℝ) : ℕ) : ℝ≥0∞) - countInSet X (t ∩ Metric.ball (0 : E4) (N : ℝ)) := by
        funext X
        have hadd := countInSet_add_compl X t (Metric.ball (0 : E4) (N : ℝ))
        rw [countInSet_ball_eq X (N : ℝ), add_comm] at hadd
        have hfin : countInSet X (t ∩ Metric.ball (0 : E4) (N : ℝ)) ≠ ⊤ := by
          have hle : countInSet X (t ∩ Metric.ball (0 : E4) (N : ℝ)) ≤ ((X.countInBall (N : ℝ) : ℕ) : ℝ≥0∞) := by
            rw [← hadd]; exact le_add_self
          exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hle
        exact ENNReal.eq_sub_of_add_eq hfin hadd
      rw [hsub]
      exact ((measurable_from_top (f := fun n : ℕ => (n : ℝ≥0∞))).comp (measurable_countInBall (N : ℝ))).sub ih
    | iUnion f hdisj _ ih =>
      have heq : (fun X : CountingConfig => countInSet X ((⋃ n, f n) ∩ Metric.ball (0 : E4) (N : ℝ))) =
          fun X => ⨆ s : Finset ℕ, ∑ n ∈ s, countInSet X (f n ∩ Metric.ball (0 : E4) (N : ℝ)) := by
        funext X
        rw [Set.iUnion_inter, ← tsum_eq_iSup_sum]
        refine countInSet_iUnion_disjoint X fun i j hij => ?_
        exact (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
      rw [heq]
      exact Measurable.iSup fun s => Finset.measurable_sum s fun n _ => ih n
  have hsup : (fun X : CountingConfig => countInSet X s) =
      fun X => ⨆ N : ℕ, countInSet X (s ∩ Metric.ball (0 : E4) (N : ℝ)) := by
    funext X
    unfold countInSet
    rw [tsum_eq_iSup_sum]
    apply le_antisymm
    · refine iSup_le fun F => ?_
      let R : ℝ := if h : F.Nonempty then F.sup' h (fun x => ‖x‖) + 1 else 1
      let N : ℕ := Nat.ceil (max R 0) + 1
      refine le_trans ?_ (le_iSup (fun n : ℕ => ∑' x, (s ∩ Metric.ball (0 : E4) (n : ℝ)).indicator (fun y => (X.mult y : ℝ≥0∞)) x) N)
      refine le_trans ?_ (sum_le_tsum F)
      refine Finset.sum_le_sum fun x hx => ?_
      have hxN : x ∈ Metric.ball (0 : E4) (N : ℝ) := by
        rw [Metric.mem_ball, dist_zero_right]
        have hne : F.Nonempty := ⟨x, hx⟩
        have hle : ‖x‖ ≤ F.sup' hne (fun y => ‖y‖) := Finset.le_sup' (f := fun y : E4 => ‖y‖) hx
        have hR : R = F.sup' hne (fun y => ‖y‖) + 1 := by dsimp only [R]; simp [hne]
        have h1 : R ≤ (Nat.ceil (max R 0) : ℝ) := le_trans (le_max_left R 0) (Nat.le_ceil _)
        dsimp only [N]; push_cast; linarith
      by_cases hxs : x ∈ s
      · have hxsN : x ∈ s ∩ Metric.ball (0 : E4) (N : ℝ) := ⟨hxs, hxN⟩
        rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxsN]
      · rw [Set.indicator_of_notMem hxs]; positivity
    · refine iSup_le fun N => ?_
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun F => le_trans ?_ (le_iSup _ F)
      refine Finset.sum_le_sum fun x _ => ?_
      exact Set.indicator_le_indicator_of_subset Set.inter_subset_left (fun _ => by positivity) x
  rw [hsup]
  exact Measurable.iSup fun N => hball_inter N hs

/-- Intensity measure `ν_1(s) = ∫⁻ X, countInSet X s ∂μ` of a law `μ` on `CountingConfig`. -/
private noncomputable def intensityMeasure (μ : Measure CountingConfig) : Measure E4 :=
  Measure.ofMeasurable
    (fun s _ => ∫⁻ X, countInSet X s ∂μ)
    (by simp [countInSet])
    (fun f hf hdisj => by
      have heq : (fun X : CountingConfig => countInSet X (⋃ i, f i)) =
          fun X => ∑' i, countInSet X (f i) := by
        funext X; exact countInSet_iUnion_disjoint X hdisj
      rw [heq, lintegral_tsum fun i => (measurable_countInSet (hf i)).aemeasurable])

private lemma intensityMeasure_apply (μ : Measure CountingConfig) {s : Set E4} (hs : MeasurableSet s) :
    intensityMeasure μ s = ∫⁻ X, countInSet X s ∂μ :=
  Measure.ofMeasurable_apply s hs

private lemma intensityMeasure_eq_smul_volume {μ : Measure CountingConfig} {q : ℝ} (hq : 0 ≤ q)
    (hstat : ∀ v : E4, μ.map (CountingConfig.translate v) = μ)
    (hball : ∀ R' : ℝ, 0 < R' →
      ∫ X, ((X.countInBall R' : ℕ) : ℝ) ∂μ = q * volume.real (Metric.ball (0 : E4) R'))
    (hint : ∀ R' : ℝ, 0 < R' → Integrable (fun X : CountingConfig => ((X.countInBall R' : ℕ) : ℝ)) μ) :
    intensityMeasure μ = ENNReal.ofReal q • volume := by
  have hball_enn : ∀ R' : ℝ, 0 < R' →
      intensityMeasure μ (Metric.ball (0 : E4) R') =
        ENNReal.ofReal q * volume (Metric.ball (0 : E4) R') := by
    intro R' hR'
    rw [intensityMeasure_apply μ Metric.isOpen_ball.measurableSet]
    have h1 : (fun X : CountingConfig => countInSet X (Metric.ball (0 : E4) R')) =
        fun X => ENNReal.ofReal ((X.countInBall R' : ℕ) : ℝ) := by
      funext X; rw [countInSet_ball_eq, ENNReal.ofReal_natCast]
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hint R' hR') (Eventually.of_forall fun _ => Nat.cast_nonneg _),
      hball R' hR', ENNReal.ofReal_mul hq, Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hinv : (intensityMeasure μ).IsAddLeftInvariant := by
    refine ⟨fun v => ?_⟩
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply (measurable_const_add v) hs,
      intensityMeasure_apply μ (hs.preimage (measurable_const_add v)),
      intensityMeasure_apply μ hs]
    conv_rhs => rw [← hstat v]
    rw [lintegral_map (measurable_countInSet hs) (continuous_translate v).measurable]
    congr 1
    funext X
    unfold countInSet CountingConfig.translate
    have heq := Equiv.tsum_eq (Equiv.addLeft v) (fun z : E4 => s.indicator (fun y => (X.mult (y - v) : ℝ≥0∞)) z)
    rw [← heq]
    congr 1
    funext x
    change ((fun y => v + y) ⁻¹' s).indicator (fun y => (X.mult y : ℝ≥0∞)) x =
      s.indicator (fun y => (X.mult (y - v) : ℝ≥0∞)) (v + x)
    by_cases hx : v + x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ (fun y => v + y) ⁻¹' s from hx),
        add_sub_cancel_left]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ (fun y => v + y) ⁻¹' s from hx)]
  have hfin : IsFiniteMeasureOnCompacts (intensityMeasure μ) := by
    refine ⟨fun K hK => ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E4)
    let R' : ℝ := max R 0 + 1
    have hR'_pos : 0 < R' := by dsimp only [R']; linarith [le_max_right R 0]
    have hsub : K ⊆ Metric.ball (0 : E4) R' := fun x hx => by
      have hm := Metric.mem_closedBall.mp (hR hx)
      rw [dist_zero_right] at hm
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [R']; linarith [le_max_left R 0]
    calc intensityMeasure μ K
        ≤ intensityMeasure μ (Metric.ball (0 : E4) R') := measure_mono hsub
      _ = ENNReal.ofReal q * volume (Metric.ball (0 : E4) R') := hball_enn R' hR'_pos
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hsmul := Measure.isAddLeftInvariant_eq_smul (intensityMeasure μ) volume
  have hc_eq : ((Measure.addHaarScalarFactor (intensityMeasure μ) volume : NNReal) : ℝ≥0∞) =
      ENNReal.ofReal q := by
    have h1 := congrArg (fun ν : Measure E4 => ν (Metric.ball (0 : E4) 1)) hsmul
    rw [hball_enn 1 zero_lt_one, FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at h1
    have hvol1_ne0 : volume (Metric.ball (0 : E4) 1) ≠ 0 :=
      (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
    have hvol1_netop : volume (Metric.ball (0 : E4) 1) ≠ ⊤ := measure_ball_lt_top.ne
    exact (ENNReal.mul_left_inj hvol1_ne0 hvol1_netop).mp h1.symm
  rw [hsmul]
  ext s hs
  rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
    ENNReal.smul_def, smul_eq_mul, smul_eq_mul, hc_eq]

/-! ### Pair-Count Functional, Continuity of `pairTest2`, and `pairMeasure` -/

/-- Sum over all distinct occurrences `y` of `X` weighted by `f(y - x)`. -/
private noncomputable def otherSum (f : E4 → ℝ≥0∞) (X : CountingConfig) (x : E4) : ℝ≥0∞ :=
  ((X.mult x - 1 : ℕ) : ℝ≥0∞) * f 0 +
    ∑' y : E4, if y ≠ x then (X.mult y : ℝ≥0∞) * f (y - x) else 0

/-- Total weighted distinct-occurrence pairs with first point in `s`. -/
private noncomputable def pairCountInSet (X : CountingConfig) (s : Set E4) (f : E4 → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x : E4, s.indicator (fun y => (X.mult y : ℝ≥0∞) * otherSum f X y) x

/-- Real-valued double pairing `∑_{occ i ≠ j} ψ(x_i) f(x_j - x_i)`. -/
private noncomputable def pairTest2 (ψ f : E4 → ℝ) (X : CountingConfig) : ℝ :=
  ∑' x : E4, ψ x * (X.mult x : ℝ) *
    (((X.mult x - 1 : ℕ) : ℝ) * f 0 +
      ∑' y : E4, if y ≠ x then (X.mult y : ℝ) * f (y - x) else 0)

/-- Pair evaluation on `closedBall 0 M ⊕ Unit`. -/
private def evalPair {M : ℕ} (ψ f : E4 → ℝ) :
    (Metric.closedBall (0 : E4) (M : ℝ) ⊕ Unit) →
    (Metric.closedBall (0 : E4) (M : ℝ) ⊕ Unit) → ℝ
  | Sum.inl x, Sum.inl y => ψ x.1 * f (y.1 - x.1)
  | _, _ => 0

private lemma continuous_evalPair {M : ℕ} {ψ f : E4 → ℝ} (hψ : Continuous ψ) (hf : Continuous f) :
    Continuous (fun p : (Metric.closedBall (0 : E4) (M : ℝ) ⊕ Unit) ×
        (Metric.closedBall (0 : E4) (M : ℝ) ⊕ Unit) => evalPair ψ f p.1 p.2) := by
  -- Use `continuous_iff_continuousAt` and cases on Sum
  rw [continuous_iff_continuousAt]
  intro ⟨a, b⟩
  cases a with
  | inr u =>
    have hopen : IsOpen (Set.range (Sum.inr : Unit → Metric.closedBall (0 : E4) (M : ℝ) ⊕ Unit) ×ˢ
        (Set.univ : Set (Metric.closedBall (0 : E4) (M : ℝ) ⊕ Unit))) :=
      isOpen_range_inr.prod isOpen_univ
    refine continuousAt_const (y := (0 : ℝ)).congr ?_
    filter_upwards [hopen.mem_nhds ⟨⟨u, rfl⟩, trivial⟩] with ⟨a', b'⟩ ⟨⟨u', hu'⟩, _⟩
    subst hu'; rfl
  | inl x =>
    cases b with
    | inr v =>
      have hopen : IsOpen ((Set.univ : Set (Metric.closedBall (0 : E4) (M : ℝ) ⊕ Unit)) ×ˢ
          Set.range (Sum.inr : Unit → Metric.closedBall (0 : E4) (M : ℝ) ⊕ Unit)) :=
        isOpen_univ.prod isOpen_range_inr
      refine continuousAt_const (y := (0 : ℝ)).congr ?_
      filter_upwards [hopen.mem_nhds ⟨trivial, ⟨v, rfl⟩⟩] with ⟨a', b'⟩ ⟨_, ⟨v', hv'⟩⟩
      subst hv'
      cases a' <;> rfl
    | inl y =>
      let U : Set ((Metric.closedBall (0 : E4) (M : ℝ) ⊕ Unit) ×
          (Metric.closedBall (0 : E4) (M : ℝ) ⊕ Unit)) :=
        Set.range (Sum.inl : Metric.closedBall (0 : E4) (M : ℝ) → Metric.closedBall (0 : E4) (M : ℝ) ⊕ Unit) ×ˢ
        Set.range (Sum.inl : Metric.closedBall (0 : E4) (M : ℝ) → Metric.closedBall (0 : E4) (M : ℝ) ⊕ Unit)
      have hUopen : IsOpen U := isOpen_range_inl.prod isOpen_range_inl
      let getPt : (Metric.closedBall (0 : E4) (M : ℝ) ⊕ Unit) → E4 :=
        Sum.elim Subtype.val (fun _ => 0)
      have hget_cont : Continuous getPt := continuous_subtypeVal.sumElim continuous_const
      have hcont_g : Continuous (fun p : (Metric.closedBall (0 : E4) (M : ℝ) ⊕ Unit) ×
          (Metric.closedBall (0 : E4) (M : ℝ) ⊕ Unit) =>
          ψ (getPt p.1) * f (getPt p.2 - getPt p.1)) :=
        (hψ.comp (hget_cont.comp continuous_fst)).mul
          (hf.comp ((hget_cont.comp continuous_snd).sub (hget_cont.comp continuous_fst)))
      refine hcont_g.continuousAt.congr ?_
      filter_upwards [hUopen.mem_nhds ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩] with ⟨a', b'⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩
      subst hx'; subst hy'; rfl

private lemma card_fin_eq_list_count (L : List E4) (x : E4) :
    (Finset.univ.filter fun i : Fin L.length => L[i.1] = x).card = L.count x := by
  classical
  have h1 : L.count x = (L.filter (fun y => decide (y = x))).length := by
    rw [List.count_eq_length_filter]
    rfl
  rw [h1]
  clear h1
  induction L with
  | nil => simp
  | cons a t ih =>
    have hfin : (Finset.univ.filter (fun i : Fin (a :: t).length => (a :: t)[i.1] = x)).card =
        (if a = x then 1 else 0) + (Finset.univ.filter (fun i : Fin t.length => t[i.1] = x)).card := by
      rw [Fin.univ_succ, Finset.filter_cons]
      by_cases ha : a = x
      · simp [ha, Finset.filter_map, add_comm]
      · simp [ha, Finset.filter_map]
    rw [hfin, ih, List.filter_cons]
    by_cases ha : a = x
    · simp [ha, add_comm]
    · simp [ha]

/-- Exact formula expressing `pairTest2 ψ f X` as a double sum over `encodeClosedBall`. -/
private lemma pairTest2_eq_double_sum {ψ f : E4 → ℝ} {n B : ℕ} {X : CountingConfig}
    (hψ : ∀ x, (n : ℝ) ≤ ‖x‖ → ψ x = 0)
    (hf : ∀ z, (n : ℝ) ≤ ‖z‖ → f z = 0)
    (hXB : X.countInBall (2 * n + 1 : ℝ) ≤ B) :
    pairTest2 ψ f X =
      ∑ i : Fin B, ∑ j : Fin B,
        if i ≠ j then evalPair ψ f (encodeClosedBall (fun _ => B) X (2 * n) i)
          (encodeClosedBall (fun _ => B) X (2 * n) j) else 0 := by
  classical
  set M : ℕ := 2 * n
  set L : List E4 :=
    (X.finite_closedBall 0 (M : ℝ)).toFinset.toList.flatMap fun x => List.replicate (X.mult x) x
  have hL_len : L.length = X.countInClosedBall 0 (M : ℝ) := by
    dsimp only [L]
    unfold CountingConfig.countInClosedBall
    rw [List.length_flatMap]
    simp only [List.length_replicate]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  have hL_le : L.length ≤ B := by
    rw [hL_len]
    have hXB' : X.countInBall ((M : ℝ) + 1) ≤ B := by
      dsimp only [M]; push_cast; exact hXB
    exact le_trans (countInClosedBall_le_countInBall X M) hXB'
  have henc_val : ∀ i j : Fin B,
      evalPair ψ f (encodeClosedBall (fun _ => B) X M i) (encodeClosedBall (fun _ => B) X M j) =
        if hi : i.1 < L.length then if hj : j.1 < L.length then ψ L[i.1] * f (L[j.1] - L[i.1]) else 0 else 0 := by
    intro i j
    unfold encodeClosedBall
    change evalPair ψ f
      (if h : i.1 < L.length then Sum.inl ⟨L[i.1], _⟩ else Sum.inr ())
      (if h : j.1 < L.length then Sum.inl ⟨L[j.1], _⟩ else Sum.inr ()) = _
    by_cases hi : i.1 < L.length
    · by_cases hj : j.1 < L.length
      · simp only [hi, hj, ↓reduceDIte, evalPair]
      · simp only [hi, hj, ↓reduceDIte, evalPair]
    · simp only [hi, ↓reduceDIte]
      by_cases hj : j.1 < L.length
      · rfl
      · rfl
  have hrhs1 : (∑ i : Fin B, ∑ j : Fin B,
        if i ≠ j then evalPair ψ f (encodeClosedBall (fun _ => B) X M i)
          (encodeClosedBall (fun _ => B) X M j) else 0) =
      ∑ i : Fin L.length, ∑ j : Fin L.length,
        if i ≠ j then ψ L[i.1] * f (L[j.1] - L[i.1]) else 0 := by
    simp_rw [henc_val]
    have hinner : ∀ i : Fin B,
        (∑ j : Fin B, if i ≠ j then
          (if hi : i.1 < L.length then if hj : j.1 < L.length then ψ L[i.1] * f (L[j.1] - L[i.1]) else 0 else 0)
          else 0) =
        if hi : i.1 < L.length then
          ∑ j : Fin L.length, if i.1 ≠ j.1 then ψ L[i.1] * f (L[j.1] - L[i.1]) else 0
        else 0 := by
      intro i
      by_cases hi : i.1 < L.length
      · simp only [hi, ↓reduceDIte]
        have hfilt : (∑ j : Fin B, if i ≠ j then
            (if hj : j.1 < L.length then ψ L[i.1] * f (L[j.1] - L[i.1]) else 0) else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin B => j.1 < L.length),
              if i ≠ j then (if hj : j.1 < L.length then ψ L[i.1] * f (L[j.1] - L[i.1]) else 0) else 0 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          split_ifs <;> rfl
        rw [hfilt]
        symm
        refine Finset.sum_nbij (fun j : Fin L.length => (⟨j.1, lt_of_lt_of_le j.2 hL_le⟩ : Fin B))
          (fun j _ => by simp [j.2])
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.1, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
          (fun j _ => by
            have hne_iff : (i ≠ (⟨j.1, lt_of_lt_of_le j.2 hL_le⟩ : Fin B)) ↔ i.1 ≠ j.1 := by
              constructor
              · intro h hval; exact h (Fin.ext hval)
              · intro h hfin; exact h (congrArg Fin.val hfin)
            by_cases hij : i.1 = j.1
            · simp [hij, mt hne_iff.mp (not_not.mpr hij)]
            · have hneB : i ≠ (⟨j.1, lt_of_lt_of_le j.2 hL_le⟩ : Fin B) := hne_iff.mpr hij
              simp only [hij, hneB, ne_eq, not_false_eq_true, ↓reduceIte, j.2, ↓reduceDIte])
      · simp only [hi, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs <;> rfl
    simp_rw [hinner]
    have hfilt_i : (∑ i : Fin B, if hi : i.1 < L.length then
        ∑ j : Fin L.length, if i.1 ≠ j.1 then ψ L[i.1] * f (L[j.1] - L[i.1]) else 0 else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin B => i.1 < L.length),
          if hi : i.1 < L.length then
            ∑ j : Fin L.length, if i.1 ≠ j.1 then ψ L[i.1] * f (L[j.1] - L[i.1]) else 0 else 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi]
    rw [hfilt_i]
    symm
    refine Finset.sum_nbij (fun i : Fin L.length => (⟨i.1, lt_of_lt_of_le i.2 hL_le⟩ : Fin B))
      (fun i _ => by simp [i.2])
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.1, hi⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
      (fun i _ => by
        simp only [i.2, ↓reduceDIte]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j
        · subst h; simp
        · have h1 : i.1 ≠ j.1 := fun hv => h (Fin.ext hv)
          simp [h, h1])
  rw [hrhs1]
  set S : Finset E4 := (X.finite_closedBall 0 (M : ℝ)).toFinset
  have hmem_S : ∀ i : Fin L.length, L[i.1] ∈ S := fun i => by
    have hmem := List.getElem_mem i.2
    rw [List.mem_flatMap] at hmem
    obtain ⟨x, hx1, hx2⟩ := hmem
    rw [Finset.mem_toList] at hx1
    rw [List.mem_replicate] at hx2
    rwa [hx2.2]
  have hcard_fib : ∀ x ∈ S, (Finset.univ.filter fun i : Fin L.length => L[i.1] = x).card = X.mult x := by
    intro x hx
    rw [card_fin_eq_list_count L x]
    dsimp only [L]
    rw [List.count_flatMap]
    have hnodup : S.toList.Nodup := Finset.nodup_toList S
    have hx_in : x ∈ S.toList := Finset.mem_toList.mpr hx
    have hmap : S.toList.map (List.count x ∘ fun y => List.replicate (X.mult y) y) =
        S.toList.map (fun y => if y = x then X.mult x else 0) := by
      refine List.map_congr_left fun y _ => ?_
      dsimp only [Function.comp_def]
      rw [List.count_replicate]
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy]
    rw [hmap]
    have hsum_nodup : ∀ (l : List E4), l.Nodup → x ∈ l →
        (l.map (fun y => if y = x then X.mult x else 0)).sum = X.mult x := by
      intro l
      induction l with
      | nil => intro _ h; cases h
      | cons a t ih =>
        intro hnd hmem
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | ht
        · have h0 : (t.map (fun y => if y = x then X.mult x else 0)).sum = 0 := by
            refine List.sum_eq_zero fun r hr => ?_
            rw [List.mem_map] at hr
            obtain ⟨y, hy, rfl⟩ := hr
            have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
            simp [hne]
          simp [h0]
        · have hne : a ≠ x := fun h => hnd.1 (h ▸ ht)
          simp [hne, ih hnd.2 ht]
    exact hsum_nodup S.toList hnodup hx_in
  -- Rewrite the double sum over Fin L.length by grouping i by L[i] ∈ S and j by L[j] ∈ S
  have hgroup : (∑ i : Fin L.length, ∑ j : Fin L.length,
        if i ≠ j then ψ L[i.1] * f (L[j.1] - L[i.1]) else 0) =
      ∑ x ∈ S, ψ x * (X.mult x : ℝ) *
        (((X.mult x - 1 : ℕ) : ℝ) * f 0 +
          ∑ y ∈ S, if y ≠ x then (X.mult y : ℝ) * f (y - x) else 0) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := S) (g := fun i : Fin L.length => L[i.1]) (fun i _ => hmem_S i)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hinner_i : ∀ i ∈ Finset.univ.filter (fun i : Fin L.length => L[i.1] = x),
        (∑ j : Fin L.length, if i ≠ j then ψ L[i.1] * f (L[j.1] - L[i.1]) else 0) =
        ψ x * (((X.mult x - 1 : ℕ) : ℝ) * f 0 +
          ∑ y ∈ S, if y ≠ x then (X.mult y : ℝ) * f (y - x) else 0) := by
      intro i hi
      have hLi : L[i.1] = x := (Finset.mem_filter.mp hi).2
      rw [← Finset.sum_fiberwise_of_maps_to (t := S) (g := fun j : Fin L.length => L[j.1]) (fun j _ => hmem_S j)]
      rw [← Finset.add_sum_erase S _ hx]
      have hsame : (∑ j ∈ Finset.univ.filter (fun j : Fin L.length => L[j.1] = x),
            if i ≠ j then ψ L[i.1] * f (L[j.1] - L[i.1]) else 0) =
          ψ x * (((X.mult x - 1 : ℕ) : ℝ) * f 0) := by
        set Fx := Finset.univ.filter (fun j : Fin L.length => L[j.1] = x)
        have hiFx : i ∈ Fx := hi
        rw [← Finset.add_sum_erase Fx _ hiFx]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        have hconst : ∀ j ∈ Fx.erase i,
            (if i ≠ j then ψ L[i.1] * f (L[j.1] - L[i.1]) else 0) = ψ x * f 0 := by
          intro j hj
          have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          have hLj : L[j.1] = x := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
          simp [hne, hLi, hLj]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem hiFx, hcard_fib x hx]
        ring
      have hdiff : (∑ y ∈ S.erase x, ∑ j ∈ Finset.univ.filter (fun j : Fin L.length => L[j.1] = y),
            if i ≠ j then ψ L[i.1] * f (L[j.1] - L[i.1]) else 0) =
          ψ x * ∑ y ∈ S, if y ≠ x then (X.mult y : ℝ) * f (y - x) else 0 := by
        rw [Finset.mul_sum, ← Finset.add_sum_erase S _ hx]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hyx : y ≠ x := Finset.ne_of_mem_erase hy
        have hyS : y ∈ S := Finset.mem_of_mem_erase hy
        simp only [hyx, not_false_eq_true, ↓reduceIte]
        have hconst : ∀ j ∈ Finset.univ.filter (fun j : Fin L.length => L[j.1] = y),
            (if i ≠ j then ψ L[i.1] * f (L[j.1] - L[i.1]) else 0) = ψ x * f (y - x) := by
          intro j hj
          have hLj : L[j.1] = y := (Finset.mem_filter.mp hj).2
          have hne : i ≠ j := fun h => hyx (by rw [← hLj, ← h, hLi])
          simp [hne, hLi, hLj]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_fib y hyS]
        ring
      rw [hsame, hdiff]
      ring
    rw [Finset.sum_congr rfl hinner_i, Finset.sum_const, nsmul_eq_mul, hcard_fib x hx]
    ring
  rw [hgroup]
  -- Step 3: Compare with `pairTest2 ψ f X` (all terms outside S vanish!)
  unfold pairTest2
  rw [tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hxn : ‖x‖ < (n : ℝ)
    · congr 1
      congr 1
      rw [tsum_eq_sum (s := S)]
      intro y hy
      by_cases hyx : y = x
      · simp [hyx]
      · simp only [hyx, ne_eq, not_false_eq_true, ↓reduceIte]
        by_cases hmy : X.mult y = 0
        · simp [hmy]
        · have hy_out : (M : ℝ) < ‖y‖ := by
            by_contra hle
            push Not at hle
            exact hy ((Set.Finite.mem_toFinset _).mpr ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hle), hmy⟩)
          have hsub_ge : (n : ℝ) ≤ ‖y - x‖ := by
            have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
              calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
                _ ≤ _ := norm_add_le _ _
            dsimp only [M] at hy_out
            push_cast at hy_out
            linarith
          rw [hf (y - x) hsub_ge, mul_zero]
    · push Not at hxn
      rw [hψ x hxn]
      ring
  · intro x hx
    by_cases hmx : X.mult x = 0
    · simp [hmx]
    · have hx_out : (M : ℝ) < ‖x‖ := by
        by_contra hle
        push Not at hle
        exact hx ((Set.Finite.mem_toFinset _).mpr ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hle), hmx⟩)
      have hxn : (n : ℝ) ≤ ‖x‖ := by dsimp only [M] at hx_out; push_cast at hx_out; linarith
      rw [hψ x hxn]
      ring

/-- Continuity of `pairTest2 ψ f` on `CountingConfig` for any `ψ, f ∈ CcE4`. -/
private lemma continuous_pairTest2 (ψ f : CcE4) : Continuous (pairTest2 ψ.1 f.1) := by
  rw [continuous_iff_seqContinuous]
  intro Xseq X hX
  obtain ⟨R1, hR1⟩ := ψ.2.2.isCompact.isBounded.subset_closedBall (0 : E4)
  obtain ⟨R2, hR2⟩ := f.2.2.isCompact.isBounded.subset_closedBall (0 : E4)
  let n : ℕ := Nat.ceil (max (max R1 R2) 0) + 1
  have hψ : ∀ x, (n : ℝ) ≤ ‖x‖ → ψ.1 x = 0 := fun x hx => by
    by_contra hne
    have hm := Metric.mem_closedBall.mp (hR1 (subset_tsupport _ hne))
    rw [dist_zero_right] at hm
    have h1 : R1 ≤ (Nat.ceil (max (max R1 R2) 0) : ℝ) :=
      le_trans (le_trans (le_max_left R1 R2) (le_max_left _ 0)) (Nat.le_ceil _)
    dsimp only [n] at hx; push_cast at hx; linarith
  have hf : ∀ z, (n : ℝ) ≤ ‖z‖ → f.1 z = 0 := fun z hz => by
    by_contra hne
    have hm := Metric.mem_closedBall.mp (hR2 (subset_tsupport _ hne))
    rw [dist_zero_right] at hm
    have h1 : R2 ≤ (Nat.ceil (max (max R1 R2) 0) : ℝ) :=
      le_trans (le_trans (le_max_right R1 R2) (le_max_left _ 0)) (Nat.le_ceil _)
    dsimp only [n] at hz; push_cast at hz; linarith
  -- Bound `countInBall (2 * n + 1)` eventually along `Xseq`
  let M : ℕ := 2 * n
  have hlim_bump : Tendsto (fun k => (Xseq k).pairTest (bumpCutoff (M + 1))) atTop
      (nhds (X.pairTest (bumpCutoff (M + 1)))) :=
    (continuous_pairTest (bumpCutoffCc (M + 1))).continuousAt.tendsto.comp hX
  let B : ℕ := max (Nat.ceil (X.pairTest (bumpCutoff (M + 1)) + 2)) (X.countInBall (M + 1 : ℝ))
  have hB_ev : ∀ᶠ k in atTop, (Xseq k).countInBall (M + 1 : ℝ) ≤ B := by
    have hlt := Metric.tendsto_nhds.mp hlim_bump 1 zero_lt_one
    filter_upwards [hlt] with k hk
    rw [Real.dist_eq] at hk
    have hcnt_le : ((Xseq k).countInBall (M + 1 : ℝ) : ℝ) ≤ (Xseq k).pairTest (bumpCutoff (M + 1)) := by
      rw [pairTest_eq_sum_closedBall (Xseq k) (R := ((M + 1 : ℕ) + 1 : ℝ))
        (fun x hx => bumpCutoff_eq_zero hx.le)]
      unfold CountingConfig.countInBall
      rw [Nat.cast_sum]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := ((Xseq k).locallyFinite (M + 1 : ℝ)).toFinset)
        (fun x hx => by
          rw [Set.Finite.mem_toFinset] at hx ⊢
          refine ⟨Metric.mem_closedBall.mpr ?_, hx.2⟩
          rw [dist_zero_right]
          have h1 := Metric.mem_ball.mp hx.1
          rw [dist_zero_right] at h1
          push_cast; linarith)
        (fun x _ _ => mul_nonneg (Nat.cast_nonneg _) (bumpCutoff_nonneg (M + 1) x)))
      refine Finset.sum_le_sum fun x hx => ?_
      have h1 := Metric.mem_ball.mp ((Set.Finite.mem_toFinset _).mp hx).1
      rw [dist_zero_right] at h1
      have hb1 : bumpCutoff (M + 1) x = 1 := bumpCutoff_eq_one (by push_cast; linarith)
      rw [hb1, mul_one]
    have hleB : ((Xseq k).countInBall (M + 1 : ℝ) : ℝ) ≤ (B : ℝ) := by
      have h1 : (Xseq k).pairTest (bumpCutoff (M + 1)) < X.pairTest (bumpCutoff (M + 1)) + 1 := by
        linarith [(abs_lt.mp hk).2]
      have h2 : X.pairTest (bumpCutoff (M + 1)) + 2 ≤ (Nat.ceil (X.pairTest (bumpCutoff (M + 1)) + 2) : ℝ) :=
        Nat.le_ceil _
      have h3 : (Nat.ceil (X.pairTest (bumpCutoff (M + 1)) + 2) : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast le_max_left _ _
      linarith
    exact_mod_cast hleB
  -- Prove `pairTest2 ψ.1 f.1 (Xseq k) → pairTest2 ψ.1 f.1 X` by subsequence contradiction
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨α, hα_mono, hα_ge⟩ := extraction_of_frequently_atTop hfreq
  have hα : Tendsto α atTop atTop := hα_mono.tendsto_atTop
  have hB_α : ∀ᶠ m in atTop, (Xseq (α m)).countInBall (M + 1 : ℝ) ≤ B := hα.eventually hB_ev
  rw [Filter.eventually_atTop] at hB_α
  obtain ⟨m₀, hm₀⟩ := hB_α
  let E := Fin B → (Metric.closedBall (0 : E4) (M : ℝ) ⊕ Unit)
  have : SecondCountableTopology (Metric.closedBall (0 : E4) (M : ℝ) ⊕ Unit) := inferInstance
  have hscE : SecondCountableTopology E := inferInstance
  have : FirstCountableTopology E := @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology E _ hscE
  let seq : ℕ → E := fun m => encodeClosedBall (fun _ => B) (Xseq (α (m + m₀))) M
  obtain ⟨Llim, -, β, hβ_mono, hβ_lim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set E)).tendsto_subseq (fun m => Set.mem_univ (seq m))
  let γ : ℕ → ℕ := fun k => β k + m₀
  have hγ_top : Tendsto γ atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => le_trans hk (le_trans (hβ_mono.id_le k) (Nat.le_add_right _ _))⟩
  suffices hsub_lim : Tendsto (fun k => pairTest2 ψ.1 f.1 (Xseq (α (γ k)))) atTop (nhds (pairTest2 ψ.1 f.1 X)) by
    have hev_lt := Metric.tendsto_nhds.mp hsub_lim ε hε
    obtain ⟨k, hk⟩ := hev_lt.exists
    exact not_lt_of_ge (hα_ge (γ k)) hk
  -- For any `g : CcE4` vanishing for `‖x‖ ≥ M`, `X.pairTest g = ∑ i, evalSum g (Llim i)`
  have hX_repr : ∀ g : CcE4, (∀ x, (M : ℝ) ≤ ‖x‖ → g.1 x = 0) →
      X.pairTest g.1 = ∑ i : Fin B, evalSum g.1 (Llim i) := by
    intro g hg
    have hlim1 : Tendsto (fun k => (Xseq (α (γ k))).pairTest g.1) atTop (nhds (X.pairTest g.1)) :=
      ((continuous_pairTest g).continuousAt.tendsto.comp hX).comp (hα.comp hγ_top)
    have hlim2 : Tendsto (fun k => (Xseq (α (γ k))).pairTest g.1) atTop
        (nhds (∑ i : Fin B, evalSum g.1 (Llim i))) := by
      have heq : (fun k => (Xseq (α (γ k))).pairTest g.1) =
          fun k => ∑ i : Fin B, evalSum g.1 (seq (β k) i) := by
        funext k
        exact pairTest_eq_sum_encodeClosedBall (fun _ => B) (X := Xseq (α (γ k)))
          (n := M) (hm₀ (γ k) (Nat.le_add_left m₀ (β k))) hg
      rw [heq]
      have hcont_s : Continuous (fun e : E => ∑ i : Fin B, evalSum g.1 (e i)) := by
        have hgen : ∀ s : Finset (Fin B), Continuous (fun e : E => ∑ i ∈ s, evalSum g.1 (e i)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a s ha ih =>
            have : (fun e : E => ∑ i ∈ insert a s, evalSum g.1 (e i)) =
                fun e => evalSum g.1 (e a) + ∑ i ∈ s, evalSum g.1 (e i) := by
              funext e; exact Finset.sum_insert ha
            rw [this]
            exact ((continuous_evalSum g.2.1).comp (continuous_apply a)).add ih
        exact hgen Finset.univ
      exact hcont_s.continuousAt.tendsto.comp hβ_lim
    exact tendsto_nhds_unique hlim1 hlim2
  -- Show for every `x ∈ ball 0 M`, `X.mult x = #{ i : Fin B | Llim i = Sum.inl ⟨x, _⟩ }`
  have hmult_Llim : ∀ x : E4, (hx : ‖x‖ < (M : ℝ)) →
      X.mult x = (Finset.univ.filter fun i : Fin B =>
        Llim i = Sum.inl ⟨x, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.le)⟩).card := by
    classical
    intro x hx
    let ptsX : Finset E4 := (X.locallyFinite (M : ℝ)).toFinset
    let ptsL : Finset E4 := Finset.univ.biUnion fun i : Fin B =>
      match Llim i with | Sum.inl y => {y.1} | Sum.inr _ => ∅
    let others : Finset E4 := (ptsX ∪ ptsL).erase x
    let gap : ℝ := (M : ℝ) - ‖x‖
    have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
    let r : ℝ := if h : others.Nonempty then min gap (others.inf' h (fun y => ‖y - x‖)) / 2 else gap / 2
    have hr_pos : 0 < r := by
      dsimp only [r]
      split_ifs with h
      · have hinf : 0 < others.inf' h (fun y => ‖y - x‖) := by
          rw [Finset.lt_inf'_iff]; intro y hy
          exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hy))
        have := lt_min hgap_pos hinf; linarith
      · linarith
    have hr_lt_gap : r < gap := by
      dsimp only [r]
      split_ifs with h
      · have := min_le_left gap (others.inf' h (fun y => ‖y - x‖)); linarith
      · linarith
    let tentFun : E4 → ℝ := fun y => max 0 (1 - ‖y - x‖ / r)
    have htent_cont : Continuous tentFun :=
      continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).norm.div_const r))
    have htent_supp : HasCompactSupport tentFun := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r) ?_
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm]
      by_contra hgt; push Not at hgt; apply hy
      have : 1 ≤ ‖y - x‖ / r := (one_le_div hr_pos).mpr hgt.le
      simp [tentFun, max_eq_left (show 1 - ‖y - x‖ / r ≤ 0 by linarith)]
    let tent : CcE4 := ⟨tentFun, htent_cont, htent_supp⟩
    have htent_zero : ∀ y, (M : ℝ) ≤ ‖y‖ → tent.1 y = 0 := fun y hy => by
      have hdist : r ≤ ‖y - x‖ := by
        have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
          calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
            _ ≤ _ := norm_add_le _ _
        dsimp only [gap] at hr_lt_gap; linarith
      have : 1 ≤ ‖y - x‖ / r := (one_le_div hr_pos).mpr hdist
      simp [tent, tentFun, max_eq_left (show 1 - ‖y - x‖ / r ≤ 0 by linarith)]
    have hX_val : X.pairTest tent.1 = (X.mult x : ℝ) := by
      unfold CountingConfig.pairTest
      rw [tsum_eq_single x]
      · simp [tent, tentFun]
      · intro y hyx
        by_cases hm : X.mult y = 0
        · simp [hm]
        · by_cases hyM : ‖y‖ < (M : ℝ)
          · have hy_mem : y ∈ others := by
              rw [Finset.mem_erase]
              refine ⟨hyx, Finset.mem_union_left _ ?_⟩
              rw [Set.Finite.mem_toFinset]
              exact ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hyM), hm⟩
            have hne_oth : others.Nonempty := ⟨y, hy_mem⟩
            have hr_le : r ≤ ‖y - x‖ := by
              dsimp only [r]; simp only [hne_oth, ↓reduceDIte]
              have h1 := min_le_right gap (others.inf' hne_oth (fun z => ‖z - x‖))
              have h2 := Finset.inf'_le (f := fun z : E4 => ‖z - x‖) hy_mem
              linarith [norm_nonneg (y - x)]
            have : 1 ≤ ‖y - x‖ / r := (one_le_div hr_pos).mpr hr_le
            simp [tent, tentFun, max_eq_left (show 1 - ‖y - x‖ / r ≤ 0 by linarith)]
          · push Not at hyM
            rw [htent_zero y hyM, mul_zero]
    have hL_val : ∑ i : Fin B, evalSum tent.1 (Llim i) =
        ((Finset.univ.filter fun i : Fin B =>
          Llim i = Sum.inl ⟨x, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.le)⟩).card : ℝ) := by
      have hterm : ∀ i : Fin B, evalSum tent.1 (Llim i) =
          if Llim i = Sum.inl ⟨x, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.le)⟩
          then 1 else 0 := by
        intro i
        cases hLi : Llim i with
        | inr u => simp [evalSum]
        | inl y =>
          by_cases hyx : y.1 = x
          · have hy_eq : y = ⟨x, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.le)⟩ :=
              Subtype.ext hyx
            simp [evalSum, hy_eq, tent, tentFun]
          · have hne : ¬ ((Sum.inl y : Metric.closedBall (0 : E4) (M : ℝ) ⊕ Unit) =
                Sum.inl ⟨x, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.le)⟩) :=
              fun h => hyx (congrArg Subtype.val (Sum.inl.inj h))
            rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
            have hy_mem : y.1 ∈ others := by
              rw [Finset.mem_erase]
              refine ⟨hyx, Finset.mem_union_right _ ?_⟩
              rw [Finset.mem_biUnion]
              exact ⟨i, Finset.mem_univ _, by rw [hLi]; simp⟩
            have hne_oth : others.Nonempty := ⟨y.1, hy_mem⟩
            have hr_le : r ≤ ‖y.1 - x‖ := by
              dsimp only [r]; simp only [hne_oth, ↓reduceDIte]
              have h1 := min_le_right gap (others.inf' hne_oth (fun z => ‖z - x‖))
              have h2 := Finset.inf'_le (f := fun z : E4 => ‖z - x‖) hy_mem
              linarith [norm_nonneg (y.1 - x)]
            have : 1 ≤ ‖y.1 - x‖ / r := (one_le_div hr_pos).mpr hr_le
            simp [evalSum, tent, tentFun, max_eq_left (show 1 - ‖y.1 - x‖ / r ≤ 0 by linarith)]
      simp_rw [hterm, Finset.sum_boole]
    have hEq := hX_repr tent htent_zero
    rw [hX_val, hL_val] at hEq
    exact_mod_cast hEq
  -- Now prove `∑_{i ≠ j} evalPair ψ.1 f.1 (Llim i) (Llim j) = pairTest2 ψ.1 f.1 X`
  have hX_double : pairTest2 ψ.1 f.1 X =
      ∑ i : Fin B, ∑ j : Fin B, if i ≠ j then evalPair ψ.1 f.1 (Llim i) (Llim j) else 0 := by
    classical
    let I_ball : Finset (Fin B) := Finset.univ.filter fun i =>
      match Llim i with
      | Sum.inl y => y.1 ∈ Metric.ball (0 : E4) (M : ℝ)
      | Sum.inr _ => False
    have hzero_out : ∀ i j : Fin B, (i ∉ I_ball ∨ j ∉ I_ball) →
        evalPair ψ.1 f.1 (Llim i) (Llim j) = 0 := by
      intro i j hij
      cases hLi : Llim i with
      | inr _ => rfl
      | inl x =>
        cases hLj : Llim j with
        | inr _ => rfl
        | inl y =>
          rcases hij with hi | hj
          · simp only [I_ball, Finset.mem_filter, Finset.mem_univ, true_and, hLi, Metric.mem_ball,
              dist_zero_right, not_lt] at hi
            have hxn : (n : ℝ) ≤ ‖x.1‖ := by dsimp only [M] at hi; push_cast at hi; linarith
            simp [evalPair, hψ x.1 hxn]
          · simp only [I_ball, Finset.mem_filter, Finset.mem_univ, true_and, hLj, Metric.mem_ball,
              dist_zero_right, not_lt] at hj
            by_cases hxn : ‖x.1‖ < (n : ℝ)
            · have hsub : (n : ℝ) ≤ ‖y.1 - x.1‖ := by
                have htri : ‖y.1‖ ≤ ‖y.1 - x.1‖ + ‖x.1‖ := by
                  calc ‖y.1‖ = ‖(y.1 - x.1) + x.1‖ := by rw [sub_add_cancel]
                    _ ≤ _ := norm_add_le _ _
                dsimp only [M] at hj; push_cast at hj; linarith
              simp [evalPair, hf (y.1 - x.1) hsub]
            · push Not at hxn
              simp [evalPair, hψ x.1 hxn]
    have hrestrict : (∑ i : Fin B, ∑ j : Fin B, if i ≠ j then evalPair ψ.1 f.1 (Llim i) (Llim j) else 0) =
        ∑ i ∈ I_ball, ∑ j ∈ I_ball, if i ≠ j then evalPair ψ.1 f.1 (Llim i) (Llim j) else 0 := by
      have h1 : ∀ i : Fin B,
          (∑ j : Fin B, if i ≠ j then evalPair ψ.1 f.1 (Llim i) (Llim j) else 0) =
          ∑ j ∈ I_ball, if i ≠ j then evalPair ψ.1 f.1 (Llim i) (Llim j) else 0 := fun i => by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
        split_ifs
        · exact hzero_out i j (Or.inr hj)
        · rfl
      simp_rw [h1]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs
      · exact hzero_out i j (Or.inl hi)
      · rfl
    rw [hrestrict]
    let toPt : Fin B → E4 := fun i => match Llim i with | Sum.inl y => y.1 | Sum.inr _ => 0
    set S : Finset E4 := (X.locallyFinite (M : ℝ)).toFinset
    have hmaps : ∀ i ∈ I_ball, toPt i ∈ S := by
      intro i hi
      simp only [I_ball, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases hLi : Llim i with
      | inr _ => simp [hLi] at hi
      | inl y =>
        simp only [hLi] at hi
        have hyM : ‖y.1‖ < (M : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hi
        rw [Set.Finite.mem_toFinset]
        refine ⟨by simp [toPt, hLi, hi], ?_⟩
        simp only [toPt, hLi]
        rw [hmult_Llim y.1 hyM]
        exact (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLi⟩⟩).ne'
    have hfib_eq : ∀ (x : E4) (hx : x ∈ S),
        I_ball.filter (fun i => toPt i = x) =
        Finset.univ.filter (fun i : Fin B =>
          Llim i = Sum.inl ⟨x, Metric.mem_closedBall.mpr (by
            rw [dist_zero_right]
            exact le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using ((Set.Finite.mem_toFinset _).mp hx).1))⟩) := by
      intro x hx
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, I_ball, toPt]
      cases hLi : Llim i with
      | inr _ => simp
      | inl y =>
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · intro h
          have hyx : y.1 = x := congrArg Subtype.val (Sum.inl.inj h)
          exact ⟨by dsimp only; rw [hyx]; exact ((Set.Finite.mem_toFinset _).mp hx).1, hyx⟩
    have hfib_card : ∀ x ∈ S, (I_ball.filter (fun i => toPt i = x)).card = X.mult x := by
      intro x hx
      rw [hfib_eq x hx]
      have hxM : ‖x‖ < (M : ℝ) := by
        simpa [Metric.mem_ball, dist_zero_right] using ((Set.Finite.mem_toFinset _).mp hx).1
      exact (hmult_Llim x hxM).symm
    have hval_eval : ∀ i ∈ I_ball, ∀ j ∈ I_ball,
        evalPair ψ.1 f.1 (Llim i) (Llim j) = ψ.1 (toPt i) * f.1 (toPt j - toPt i) := by
      intro i hi j hj
      simp only [I_ball, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      cases hLi : Llim i with
      | inr _ => simp [hLi] at hi
      | inl x =>
        cases hLj : Llim j with
        | inr _ => simp [hLj] at hj
        | inl y => simp [evalPair, toPt, hLi, hLj]
    have hgroup_lim : (∑ i ∈ I_ball, ∑ j ∈ I_ball, if i ≠ j then evalPair ψ.1 f.1 (Llim i) (Llim j) else 0) =
        ∑ x ∈ S, ψ.1 x * (X.mult x : ℝ) *
          (((X.mult x - 1 : ℕ) : ℝ) * f.1 0 +
            ∑ y ∈ S, if y ≠ x then (X.mult y : ℝ) * f.1 (y - x) else 0) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hinner_i : ∀ i ∈ I_ball.filter (fun i => toPt i = x),
          (∑ j ∈ I_ball, if i ≠ j then evalPair ψ.1 f.1 (Llim i) (Llim j) else 0) =
          ψ.1 x * (((X.mult x - 1 : ℕ) : ℝ) * f.1 0 +
            ∑ y ∈ S, if y ≠ x then (X.mult y : ℝ) * f.1 (y - x) else 0) := by
        intro i hi
        have hiI : i ∈ I_ball := (Finset.mem_filter.mp hi).1
        have hti : toPt i = x := (Finset.mem_filter.mp hi).2
        rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.add_sum_erase S _ hx]
        have hsame : (∑ j ∈ I_ball.filter (fun j => toPt j = x),
              if i ≠ j then evalPair ψ.1 f.1 (Llim i) (Llim j) else 0) =
            ψ.1 x * (((X.mult x - 1 : ℕ) : ℝ) * f.1 0) := by
          set Fx := I_ball.filter (fun j => toPt j = x)
          rw [← Finset.add_sum_erase Fx _ hi]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
          have hconst : ∀ j ∈ Fx.erase i,
              (if i ≠ j then evalPair ψ.1 f.1 (Llim i) (Llim j) else 0) = ψ.1 x * f.1 0 := by
            intro j hj
            have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
            have hjF := Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)
            simp [hne, hval_eval i hiI j hjF.1, hti, hjF.2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
            Finset.card_erase_of_mem hi, hfib_card x hx]
          ring
        have hdiff : (∑ y ∈ S.erase x, ∑ j ∈ I_ball.filter (fun j => toPt j = y),
              if i ≠ j then evalPair ψ.1 f.1 (Llim i) (Llim j) else 0) =
            ψ.1 x * ∑ y ∈ S, if y ≠ x then (X.mult y : ℝ) * f.1 (y - x) else 0 := by
          rw [Finset.mul_sum, ← Finset.add_sum_erase S _ hx]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hyx : y ≠ x := Finset.ne_of_mem_erase hy
          have hyS : y ∈ S := Finset.mem_of_mem_erase hy
          simp only [hyx, not_false_eq_true, ↓reduceIte]
          have hconst : ∀ j ∈ I_ball.filter (fun j => toPt j = y),
              (if i ≠ j then evalPair ψ.1 f.1 (Llim i) (Llim j) else 0) = ψ.1 x * f.1 (y - x) := by
            intro j hj
            have hjF := Finset.mem_filter.mp hj
            have hne : i ≠ j := fun h => hyx (by rw [← hjF.2, ← h, hti])
            simp [hne, hval_eval i hiI j hjF.1, hti, hjF.2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib_card y hyS]
          ring
        rw [hsame, hdiff]; ring
      rw [Finset.sum_congr rfl hinner_i, Finset.sum_const, nsmul_eq_mul, hfib_card x hx]
      ring
    rw [hgroup_lim]
    unfold pairTest2
    rw [tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      by_cases hxn : ‖x‖ < (n : ℝ)
      · congr 1; congr 1
        rw [tsum_eq_sum (s := S)]
        intro y hy
        by_cases hyx : y = x
        · simp [hyx]
        · simp only [hyx, ne_eq, not_false_eq_true, ↓reduceIte]
          by_cases hmy : X.mult y = 0
          · simp [hmy]
          · have hy_out : (M : ℝ) ≤ ‖y‖ := by
              by_contra hlt; push Not at hlt
              exact hy ((Set.Finite.mem_toFinset _).mpr ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hlt), hmy⟩)
            have hsub : (n : ℝ) ≤ ‖y - x‖ := by
              have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
                calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
                  _ ≤ _ := norm_add_le _ _
              dsimp only [M] at hy_out; push_cast at hy_out; linarith
            rw [hf (y - x) hsub, mul_zero]
      · push Not at hxn; rw [hψ x hxn]; ring
    · intro x hx
      by_cases hmx : X.mult x = 0
      · simp [hmx]
      · have hx_out : (M : ℝ) ≤ ‖x‖ := by
          by_contra hlt; push Not at hlt
          exact hx ((Set.Finite.mem_toFinset _).mpr ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hlt), hmx⟩)
        have hxn : (n : ℝ) ≤ ‖x‖ := by dsimp only [M] at hx_out; push_cast at hx_out; linarith
        rw [hψ x hxn]; ring
  rw [hX_double]
  have heq_seq : (fun k => pairTest2 ψ.1 f.1 (Xseq (α (γ k)))) =
      fun k => ∑ i : Fin B, ∑ j : Fin B, if i ≠ j then evalPair ψ.1 f.1 (seq (β k) i) (seq (β k) j) else 0 := by
    funext k
    have hcnt : (Xseq (α (γ k))).countInBall (2 * (n : ℝ) + 1) ≤ B := by
      have hM2 : (2 * (n : ℝ) + 1) = (M : ℝ) + 1 := by dsimp only [M]; push_cast; rfl
      rw [hM2]
      exact hm₀ (γ k) (Nat.le_add_left m₀ (β k))
    exact pairTest2_eq_double_sum hψ hf hcnt
  rw [heq_seq]
  have hcont_dbl : Continuous (fun e : E =>
      ∑ i : Fin B, ∑ j : Fin B, if i ≠ j then evalPair ψ.1 f.1 (e i) (e j) else 0) := by
    have hterm : ∀ i j : Fin B, Continuous (fun e : E =>
        if i ≠ j then evalPair ψ.1 f.1 (e i) (e j) else 0) := fun i j => by
      by_cases hij : i = j
      · subst hij; simpa using continuous_const
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
        exact (continuous_evalPair (M := M) ψ.2.1 f.2.1).comp
          ((continuous_apply (A := fun _ : Fin B => Metric.closedBall (0 : E4) (M : ℝ) ⊕ Unit) i).prodMk
            (continuous_apply (A := fun _ : Fin B => Metric.closedBall (0 : E4) (M : ℝ) ⊕ Unit) j))
    have hgen_sum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (F : ι → E → ℝ),
        (∀ a ∈ s, Continuous (F a)) → Continuous (fun e : E => ∑ a ∈ s, F a e) := by
      intro ι _ s F
      induction s using Finset.induction_on with
      | empty => intro _; simpa using continuous_const
      | insert a s ha ih =>
        intro hF
        have : (fun e : E => ∑ b ∈ insert a s, F b e) = fun e => F a e + ∑ b ∈ s, F b e := by
          funext e; exact Finset.sum_insert ha
        rw [this]
        exact (hF a (Finset.mem_insert_self a s)).add (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))
    exact hgen_sum Finset.univ _ fun i _ => hgen_sum Finset.univ _ fun j _ => hterm i j
  exact hcont_dbl.continuousAt.tendsto.comp hβ_lim

/-! ### Measurability of `pairCountInSet`, `pairMeasure`, and Master Transfer Lemma -/

private lemma pairCountInSet_iUnion_disjoint (X : CountingConfig) {s : ℕ → Set E4}
    (hdisj : Pairwise (Function.onFun Disjoint s)) (f : E4 → ℝ≥0∞) :
    pairCountInSet X (⋃ n, s n) f = ∑' n, pairCountInSet X (s n) f := by
  unfold pairCountInSet
  rw [tsum_comm]
  congr 1
  funext x
  by_cases hx : ∃ n, x ∈ s n
  · obtain ⟨n₀, hn₀⟩ := hx
    rw [Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨n₀, hn₀⟩), tsum_eq_single n₀]
    · rw [Set.indicator_of_mem hn₀]
    · intro n hn
      have hnot : x ∉ s n := fun hmem => (Set.disjoint_left.mp (hdisj hn) hmem) hn₀
      rw [Set.indicator_of_notMem hnot]
  · push Not at hx
    rw [Set.indicator_of_notMem (by simpa using hx)]
    symm
    refine tsum_eq_zero_iff.mpr fun n => ?_
    rw [Set.indicator_of_notMem (hx n)]

private lemma pairCountInSet_add_compl (X : CountingConfig) (s t : Set E4) (f : E4 → ℝ≥0∞) :
    pairCountInSet X (s ∩ t) f + pairCountInSet X (sᶜ ∩ t) f = pairCountInSet X t f := by
  unfold pairCountInSet
  rw [← tsum_add]
  congr 1
  funext x
  by_cases hxt : x ∈ t
  · by_cases hxs : x ∈ s
    · have hm1 : x ∈ s ∩ t := ⟨hxs, hxt⟩
      have hm2 : x ∉ sᶜ ∩ t := fun h => h.1 hxs
      rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, Set.indicator_of_mem hxt, add_zero]
    · have hm1 : x ∉ s ∩ t := fun h => hxs h.1
      have hm2 : x ∈ sᶜ ∩ t := ⟨hxs, hxt⟩
      rw [Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2, Set.indicator_of_mem hxt, zero_add]
  · have hm1 : x ∉ s ∩ t := fun h => hxt h.2
    have hm2 : x ∉ sᶜ ∩ t := fun h => hxt h.2
    rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2, Set.indicator_of_notMem hxt, add_zero]

private lemma otherSum_ofReal_eq_of_Cc (X : CountingConfig) (x : E4) {f : CcE4}
    (hf_nn : ∀ z, 0 ≤ f.1 z) :
    otherSum (fun z => ENNReal.ofReal (f.1 z)) X x =
      ENNReal.ofReal (((X.mult x - 1 : ℕ) : ℝ) * f.1 0 +
        ∑' y : E4, if y ≠ x then (X.mult y : ℝ) * f.1 (y - x) else 0) := by
  obtain ⟨Rf, hRf⟩ := f.2.2.isCompact.isBounded.subset_closedBall (0 : E4)
  let R : ℝ := max Rf 0 + 1
  have hf_zero : ∀ z, R ≤ ‖z‖ → f.1 z = 0 := fun z hz => by
    by_contra hne
    have hm := Metric.mem_closedBall.mp (hRf (subset_tsupport _ hne))
    rw [dist_zero_right] at hm
    dsimp only [R] at hz; linarith [le_max_left Rf 0]
  set Sy : Finset E4 := (X.finite_ball x R).toFinset
  have hsum_R : (∑' y : E4, if y ≠ x then (X.mult y : ℝ) * f.1 (y - x) else 0) =
      ∑ y ∈ Sy, if y ≠ x then (X.mult y : ℝ) * f.1 (y - x) else 0 := by
    rw [tsum_eq_sum]
    intro y hy
    by_cases hyx : y = x
    · simp [hyx]
    · simp only [hyx, ne_eq, not_false_eq_true, ↓reduceIte]
      by_cases hmy : X.mult y = 0
      · simp [hmy]
      · have hy_out : R ≤ ‖y - x‖ := by
          by_contra hlt; push Not at hlt
          exact hy ((Set.Finite.mem_toFinset _).mpr ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hlt), hmy⟩)
        rw [hf_zero (y - x) hy_out, mul_zero]
  have hsum_E : (∑' y : E4, if y ≠ x then (X.mult y : ℝ≥0∞) * ENNReal.ofReal (f.1 (y - x)) else 0) =
      ∑ y ∈ Sy, if y ≠ x then (X.mult y : ℝ≥0∞) * ENNReal.ofReal (f.1 (y - x)) else 0 := by
    rw [tsum_eq_sum]
    intro y hy
    by_cases hyx : y = x
    · simp [hyx]
    · simp only [hyx, ne_eq, not_false_eq_true, ↓reduceIte]
      by_cases hmy : X.mult y = 0
      · simp [hmy]
      · have hy_out : R ≤ ‖y - x‖ := by
          by_contra hlt; push Not at hlt
          exact hy ((Set.Finite.mem_toFinset _).mpr ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hlt), hmy⟩)
        rw [hf_zero (y - x) hy_out, ENNReal.ofReal_zero, mul_zero]
  unfold otherSum
  rw [hsum_R, hsum_E, ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (hf_nn 0))
    (Finset.sum_nonneg fun y _ => by split_ifs <;> [exact mul_nonneg (Nat.cast_nonneg _) (hf_nn _); exact le_rfl])]
  congr 1
  · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => by split_ifs <;> [exact mul_nonneg (Nat.cast_nonneg _) (hf_nn _); exact le_rfl])]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    · rw [ENNReal.ofReal_zero]

private lemma pairTest2_ofReal_eq (X : CountingConfig) {ψ f : CcE4}
    (hψ_nn : ∀ x, 0 ≤ ψ.1 x) (hf_nn : ∀ z, 0 ≤ f.1 z) :
    ENNReal.ofReal (pairTest2 ψ.1 f.1 X) =
      ∑' x : E4, ENNReal.ofReal (ψ.1 x) *
        ((X.mult x : ℝ≥0∞) * otherSum (fun z => ENNReal.ofReal (f.1 z)) X x) := by
  obtain ⟨R1, hR1⟩ := ψ.2.2.isCompact.isBounded.subset_closedBall (0 : E4)
  let R : ℝ := max R1 0 + 1
  have hψ_zero : ∀ x, R ≤ ‖x‖ → ψ.1 x = 0 := fun x hx => by
    by_contra hne
    have hm := Metric.mem_closedBall.mp (hR1 (subset_tsupport _ hne))
    rw [dist_zero_right] at hm
    dsimp only [R] at hx; linarith [le_max_left R1 0]
  set Sx : Finset E4 := (X.locallyFinite R).toFinset
  have hother_nn : ∀ x : E4, 0 ≤ ((X.mult x - 1 : ℕ) : ℝ) * f.1 0 +
      ∑' y : E4, if y ≠ x then (X.mult y : ℝ) * f.1 (y - x) else 0 := fun x =>
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf_nn 0))
      (tsum_nonneg fun y => by split_ifs <;> [exact mul_nonneg (Nat.cast_nonneg _) (hf_nn _); exact le_rfl])
  unfold pairTest2
  rw [tsum_eq_sum (s := Sx) (fun x hx => by
      by_cases hmx : X.mult x = 0
      · simp [hmx]
      · have hx_out : R ≤ ‖x‖ := by
          by_contra hlt; push Not at hlt
          exact hx ((Set.Finite.mem_toFinset _).mpr ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hlt), hmx⟩)
        rw [hψ_zero x hx_out]; ring),
    tsum_eq_sum (s := Sx) (fun x hx => by
      by_cases hmx : X.mult x = 0
      · simp [hmx]
      · have hx_out : R ≤ ‖x‖ := by
          by_contra hlt; push Not at hlt
          exact hx ((Set.Finite.mem_toFinset _).mpr ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hlt), hmx⟩)
        rw [hψ_zero x hx_out, ENNReal.ofReal_zero, zero_mul]),
    ENNReal.ofReal_sum_of_nonneg (fun x _ =>
      mul_nonneg (mul_nonneg (hψ_nn x) (Nat.cast_nonneg _)) (hother_nn x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [otherSum_ofReal_eq_of_Cc X x hf_nn, ENNReal.ofReal_mul (mul_nonneg (hψ_nn x) (Nat.cast_nonneg _)),
    ENNReal.ofReal_mul (hψ_nn x), ENNReal.ofReal_natCast, mul_assoc]

private lemma pairCountInSet_ball_ne_top_of_Cc (X : CountingConfig) (N : ℕ) {f : CcE4}
    (hf_nn : ∀ z, 0 ≤ f.1 z) :
    pairCountInSet X (Metric.ball (0 : E4) (N : ℝ)) (fun z => ENNReal.ofReal (f.1 z)) ≠ ⊤ := by
  unfold pairCountInSet
  rw [tsum_eq_sum (s := (X.locallyFinite (N : ℝ)).toFinset) (fun x hx => by
    by_cases hmem : x ∈ Metric.ball (0 : E4) (N : ℝ)
    · rw [Set.indicator_of_mem hmem]
      by_cases hm : X.mult x = 0
      · simp [hm]
      · exfalso; exact hx ((Set.Finite.mem_toFinset _).mpr ⟨hmem, hm⟩)
    · rw [Set.indicator_of_notMem hmem])]
  refine (ENNReal.sum_lt_top.mpr fun x _ => ?_).ne
  by_cases hmem : x ∈ Metric.ball (0 : E4) (N : ℝ)
  · rw [Set.indicator_of_mem hmem, otherSum_ofReal_eq_of_Cc X x hf_nn]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top
  · rw [Set.indicator_of_notMem hmem]; exact ENNReal.zero_lt_top

private lemma pairCountInSet_eq_iSup_openApprox (X : CountingConfig) {U : Set E4} {N : ℕ}
    (hUo : IsOpen U) (hU : U ⊆ Metric.ball (0 : E4) (N : ℝ)) {f : CcE4} (hf_nn : ∀ z, 0 ≤ f.1 z) :
    pairCountInSet X U (fun z => ENNReal.ofReal (f.1 z)) =
      ⨆ m : ℕ, ENNReal.ofReal (pairTest2 (openApprox U m) f.1 X) := by
  have hterm_eq : ∀ m : ℕ,
      ENNReal.ofReal (pairTest2 (openApprox U m) f.1 X) =
        ∑ x ∈ (X.locallyFinite (N : ℝ)).toFinset,
          ENNReal.ofReal (openApprox U m x) *
            ((X.mult x : ℝ≥0∞) * otherSum (fun z => ENNReal.ofReal (f.1 z)) X x) := by
    intro m
    change ENNReal.ofReal (pairTest2 (openApproxCc hU m).1 f.1 X) = _
    rw [pairTest2_ofReal_eq X (ψ := openApproxCc hU m) (openApprox_nonneg U m) hf_nn]
    refine Eq.trans (tsum_eq_sum (s := (X.locallyFinite (N : ℝ)).toFinset) fun x hx => ?_) rfl
    by_cases hxU : x ∈ U
    · by_cases hm : X.mult x = 0
      · simp [hm]
      · exfalso; exact hx ((Set.Finite.mem_toFinset _).mpr ⟨hU hxU, hm⟩)
    · change ENNReal.ofReal (openApprox U m x) * _ = 0
      rw [openApprox_zero_of_notMem m hxU, ENNReal.ofReal_zero, zero_mul]
  have hsum_U : pairCountInSet X U (fun z => ENNReal.ofReal (f.1 z)) =
      ∑ x ∈ (X.locallyFinite (N : ℝ)).toFinset,
        U.indicator (fun y => (X.mult y : ℝ≥0∞) * otherSum (fun z => ENNReal.ofReal (f.1 z)) X y) x := by
    unfold pairCountInSet
    rw [tsum_eq_sum]
    intro x hx
    by_cases hxU : x ∈ U
    · rw [Set.indicator_of_mem hxU]
      by_cases hm : X.mult x = 0
      · simp [hm]
      · exfalso; exact hx ((Set.Finite.mem_toFinset _).mpr ⟨hU hxU, hm⟩)
    · rw [Set.indicator_of_notMem hxU]
  simp_rw [hterm_eq]
  rw [hsum_U]
  apply le_antisymm
  · let S : Finset E4 := (X.locallyFinite (N : ℝ)).toFinset
    have hex : ∀ x ∈ S, ∃ m₀ : ℕ, ∀ m ≥ m₀,
        U.indicator (fun y => (X.mult y : ℝ≥0∞) * otherSum (fun z => ENNReal.ofReal (f.1 z)) X y) x ≤
          ENNReal.ofReal (openApprox U m x) *
            ((X.mult x : ℝ≥0∞) * otherSum (fun z => ENNReal.ofReal (f.1 z)) X x) := by
      intro x _
      by_cases hxU : x ∈ U
      · obtain ⟨m₀, hm₀⟩ := openApprox_eq_one_eventually hUo hU hxU
        refine ⟨m₀, fun m hm => ?_⟩
        rw [Set.indicator_of_mem hxU, hm₀ m hm, ENNReal.ofReal_one, one_mul]
      · refine ⟨0, fun m _ => ?_⟩
        rw [Set.indicator_of_notMem hxU]; positivity
    choose mOf hmOf using hex
    let M0 : ℕ := S.attach.sup (fun x => mOf x.1 x.2)
    refine le_trans ?_ (le_iSup (fun m => ∑ x ∈ S, ENNReal.ofReal (openApprox U m x) *
        ((X.mult x : ℝ≥0∞) * otherSum (fun z => ENNReal.ofReal (f.1 z)) X x)) M0)
    refine Finset.sum_le_sum fun x hx => ?_
    exact hmOf x hx M0 (Finset.le_sup (f := fun y : {y // y ∈ S} => mOf y.1 y.2) (Finset.mem_attach S ⟨x, hx⟩))
  · refine iSup_le fun m => Finset.sum_le_sum fun x _ => ?_
    by_cases hxU : x ∈ U
    · rw [Set.indicator_of_mem hxU]
      calc ENNReal.ofReal (openApprox U m x) *
            ((X.mult x : ℝ≥0∞) * otherSum (fun z => ENNReal.ofReal (f.1 z)) X x)
          ≤ 1 * ((X.mult x : ℝ≥0∞) * otherSum (fun z => ENNReal.ofReal (f.1 z)) X x) :=
            mul_le_mul_of_nonneg_right (by simpa using ENNReal.ofReal_le_ofReal (openApprox_le_one U m x)) (by positivity)
        _ = _ := one_mul _
    · rw [Set.indicator_of_notMem hxU, openApprox_zero_of_notMem m hxU, ENNReal.ofReal_zero, zero_mul]

/-- `X ↦ pairCountInSet X s (ofReal ∘ f)` is Borel measurable for every `f ∈ CcE4`, `f ≥ 0` and Borel `s`. -/
private lemma measurable_pairCountInSet_of_Cc {f : CcE4} (hf_nn : ∀ z, 0 ≤ f.1 z)
    {s : Set E4} (hs : MeasurableSet s) :
    Measurable (fun X : CountingConfig => pairCountInSet X s (fun z => ENNReal.ofReal (f.1 z))) := by
  have hball_inter : ∀ (N : ℕ) {t : Set E4} (_ht : MeasurableSet t),
      Measurable (fun X : CountingConfig =>
        pairCountInSet X (t ∩ Metric.ball (0 : E4) (N : ℝ)) (fun z => ENNReal.ofReal (f.1 z))) := by
    intro N t ht
    induction t, ht using MeasurableSpace.induction_on_inter
      (BorelSpace.measurable_eq (α := E4)) (@isPiSystem_isOpen E4 _) with
    | empty =>
      simp only [Set.empty_inter, pairCountInSet, Set.indicator_empty, tsum_zero]
      exact measurable_const
    | basic U hUo =>
      have hsub : U ∩ Metric.ball (0 : E4) (N : ℝ) ⊆ Metric.ball (0 : E4) (N : ℝ) := Set.inter_subset_right
      have heq : (fun X : CountingConfig =>
          pairCountInSet X (U ∩ Metric.ball (0 : E4) (N : ℝ)) (fun z => ENNReal.ofReal (f.1 z))) =
          fun X => ⨆ m : ℕ, ENNReal.ofReal (pairTest2 (openApprox (U ∩ Metric.ball (0 : E4) (N : ℝ)) m) f.1 X) := by
        funext X
        exact pairCountInSet_eq_iSup_openApprox X (hUo.inter Metric.isOpen_ball) hsub hf_nn
      rw [heq]
      exact Measurable.iSup fun m =>
        ENNReal.continuous_ofReal.measurable.comp (continuous_pairTest2 (openApproxCc hsub m) f).measurable
    | compl t _ ih =>
      have hball_meas : Measurable (fun X : CountingConfig =>
          pairCountInSet X (Metric.ball (0 : E4) (N : ℝ)) (fun z => ENNReal.ofReal (f.1 z))) := by
        have heq : (fun X : CountingConfig =>
            pairCountInSet X (Metric.ball (0 : E4) (N : ℝ)) (fun z => ENNReal.ofReal (f.1 z))) =
            fun X => ⨆ m : ℕ, ENNReal.ofReal (pairTest2 (openApprox (Metric.ball (0 : E4) (N : ℝ)) m) f.1 X) := by
          funext X
          exact pairCountInSet_eq_iSup_openApprox X Metric.isOpen_ball Set.Subset.rfl hf_nn
        rw [heq]
        exact Measurable.iSup fun m =>
          ENNReal.continuous_ofReal.measurable.comp (continuous_pairTest2 (openApproxCc Set.Subset.rfl m) f).measurable
      have hsub : (fun X : CountingConfig =>
          pairCountInSet X (tᶜ ∩ Metric.ball (0 : E4) (N : ℝ)) (fun z => ENNReal.ofReal (f.1 z))) =
          fun X => pairCountInSet X (Metric.ball (0 : E4) (N : ℝ)) (fun z => ENNReal.ofReal (f.1 z)) -
            pairCountInSet X (t ∩ Metric.ball (0 : E4) (N : ℝ)) (fun z => ENNReal.ofReal (f.1 z)) := by
        funext X
        have hadd := pairCountInSet_add_compl X t (Metric.ball (0 : E4) (N : ℝ)) (fun z => ENNReal.ofReal (f.1 z))
        rw [add_comm] at hadd
        have hfin : pairCountInSet X (t ∩ Metric.ball (0 : E4) (N : ℝ)) (fun z => ENNReal.ofReal (f.1 z)) ≠ ⊤ := by
          have hle : pairCountInSet X (t ∩ Metric.ball (0 : E4) (N : ℝ)) (fun z => ENNReal.ofReal (f.1 z)) ≤
              pairCountInSet X (Metric.ball (0 : E4) (N : ℝ)) (fun z => ENNReal.ofReal (f.1 z)) := by
            rw [← hadd]; exact le_add_self
          exact ne_top_of_le_ne_top (pairCountInSet_ball_ne_top_of_Cc X N hf_nn) hle
        exact ENNReal.eq_sub_of_add_eq hfin hadd
      rw [hsub]
      exact hball_meas.sub ih
    | iUnion g hdisj _ ih =>
      have heq : (fun X : CountingConfig =>
          pairCountInSet X ((⋃ n, g n) ∩ Metric.ball (0 : E4) (N : ℝ)) (fun z => ENNReal.ofReal (f.1 z))) =
          fun X => ⨆ F : Finset ℕ, ∑ n ∈ F,
            pairCountInSet X (g n ∩ Metric.ball (0 : E4) (N : ℝ)) (fun z => ENNReal.ofReal (f.1 z)) := by
        funext X
        rw [Set.iUnion_inter, ← tsum_eq_iSup_sum]
        refine pairCountInSet_iUnion_disjoint X (fun i j hij => ?_) _
        exact (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
      rw [heq]
      exact Measurable.iSup fun F => Finset.measurable_sum F fun n _ => ih n
  have hsup : (fun X : CountingConfig => pairCountInSet X s (fun z => ENNReal.ofReal (f.1 z))) =
      fun X => ⨆ N : ℕ, pairCountInSet X (s ∩ Metric.ball (0 : E4) (N : ℝ)) (fun z => ENNReal.ofReal (f.1 z)) := by
    funext X
    unfold pairCountInSet
    rw [tsum_eq_iSup_sum]
    apply le_antisymm
    · refine iSup_le fun F => ?_
      let R : ℝ := if h : F.Nonempty then F.sup' h (fun x => ‖x‖) + 1 else 1
      let N : ℕ := Nat.ceil (max R 0) + 1
      refine le_trans ?_ (le_iSup (fun n : ℕ => ∑' x, (s ∩ Metric.ball (0 : E4) (n : ℝ)).indicator
        (fun y => (X.mult y : ℝ≥0∞) * otherSum (fun z => ENNReal.ofReal (f.1 z)) X y) x) N)
      refine le_trans ?_ (sum_le_tsum F)
      refine Finset.sum_le_sum fun x hx => ?_
      have hxN : x ∈ Metric.ball (0 : E4) (N : ℝ) := by
        rw [Metric.mem_ball, dist_zero_right]
        have hne : F.Nonempty := ⟨x, hx⟩
        have hle : ‖x‖ ≤ F.sup' hne (fun y => ‖y‖) := Finset.le_sup' (f := fun y : E4 => ‖y‖) hx
        have hR : R = F.sup' hne (fun y => ‖y‖) + 1 := by dsimp only [R]; simp [hne]
        have h1 : R ≤ (Nat.ceil (max R 0) : ℝ) := le_trans (le_max_left R 0) (Nat.le_ceil _)
        dsimp only [N]; push_cast; linarith
      by_cases hxs : x ∈ s
      · have hxsN : x ∈ s ∩ Metric.ball (0 : E4) (N : ℝ) := ⟨hxs, hxN⟩
        rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxsN]
      · rw [Set.indicator_of_notMem hxs]; positivity
    · refine iSup_le fun N => ?_
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun F => le_trans ?_ (le_iSup _ F)
      refine Finset.sum_le_sum fun x _ => ?_
      exact Set.indicator_le_indicator_of_subset Set.inter_subset_left (fun _ => by positivity) x
  rw [hsup]
  exact Measurable.iSup fun N => hball_inter N hs

private lemma tsum_iSup_mono_ennreal {ι : Type*} {F : ℕ → ι → ℝ≥0∞}
    (hmono : ∀ x, Monotone (fun m => F m x)) :
    (∑' x : ι, ⨆ m : ℕ, F m x) = ⨆ m : ℕ, ∑' x : ι, F m x := by
  apply le_antisymm
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have hfin : ∀ (t : Finset ι), (∑ x ∈ t, ⨆ m : ℕ, F m x) ≤ ⨆ m : ℕ, ∑ x ∈ t, F m x := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        refine le_trans (add_le_add_right ih _) ?_
        rw [ENNReal.iSup_add]
        refine iSup_le fun m₁ => ?_
        rw [ENNReal.add_iSup]
        refine iSup_le fun m₂ => ?_
        refine le_trans ?_ (le_iSup (fun m => ∑ x ∈ insert a t, F m x) (max m₁ m₂))
        rw [Finset.sum_insert ha]
        exact add_le_add (hmono a (le_max_left m₁ m₂))
          (Finset.sum_le_sum fun x _ => hmono x (le_max_right m₁ m₂))
    refine le_trans (hfin s) (iSup_le fun m => ?_)
    exact le_trans (sum_le_tsum s) (le_iSup (fun k => ∑' x, F k x) m)
  · refine iSup_le fun m => tsum_le_tsum fun x => le_iSup (fun k => F k x) m

private lemma pairCountInSet_iSup_mono (X : CountingConfig) (s : Set E4) {f : ℕ → E4 → ℝ≥0∞}
    (hf_mono : ∀ z, Monotone (fun m => f m z)) :
    pairCountInSet X s (fun z => ⨆ m, f m z) = ⨆ m, pairCountInSet X s (f m) := by
  have hother : ∀ x : E4, otherSum (fun z => ⨆ m, f m z) X x = ⨆ m, otherSum (f m) X x := by
    intro x
    unfold otherSum
    have htsum : (∑' y : E4, if y ≠ x then (X.mult y : ℝ≥0∞) * (⨆ m, f m (y - x)) else 0) =
        ⨆ m, ∑' y : E4, if y ≠ x then (X.mult y : ℝ≥0∞) * f m (y - x) else 0 := by
      have hterm : (fun y : E4 => if y ≠ x then (X.mult y : ℝ≥0∞) * (⨆ m, f m (y - x)) else 0) =
          fun y => ⨆ m, if y ≠ x then (X.mult y : ℝ≥0∞) * f m (y - x) else 0 := by
        funext y
        by_cases hyx : y = x
        · simp [hyx]
        · simp only [hyx, ne_eq, not_false_eq_true, ↓reduceIte, ENNReal.mul_iSup]
      rw [hterm]
      exact tsum_iSup_mono_ennreal fun y m₁ m₂ hm => by
        by_cases hyx : y = x
        · simp [hyx]
        · simp only [hyx, ne_eq, not_false_eq_true, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (hf_mono (y - x) hm) (by positivity)
    rw [ENNReal.mul_iSup, htsum]
    apply le_antisymm
    · rw [ENNReal.iSup_add]
      refine iSup_le fun m₁ => ?_
      rw [ENNReal.add_iSup]
      refine iSup_le fun m₂ => ?_
      refine le_trans ?_ (le_iSup (fun m => ((X.mult x - 1 : ℕ) : ℝ≥0∞) * f m 0 +
        ∑' y : E4, if y ≠ x then (X.mult y : ℝ≥0∞) * f m (y - x) else 0) (max m₁ m₂))
      refine add_le_add (mul_le_mul_of_nonneg_left (hf_mono 0 (le_max_left m₁ m₂)) (by positivity))
        (tsum_le_tsum fun y => ?_)
      by_cases hyx : y = x
      · simp [hyx]
      · simp only [hyx, ne_eq, not_false_eq_true, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (hf_mono (y - x) (le_max_right m₁ m₂)) (by positivity)
    · refine iSup_le fun m => add_le_add
        (le_iSup (fun k => ((X.mult x - 1 : ℕ) : ℝ≥0∞) * f k 0) m)
        (le_iSup (fun k => ∑' y : E4, if y ≠ x then (X.mult y : ℝ≥0∞) * f k (y - x) else 0) m)
  unfold pairCountInSet
  have hpt : (fun x : E4 => s.indicator (fun y => (X.mult y : ℝ≥0∞) * otherSum (fun z => ⨆ m, f m z) X y) x) =
      fun x => ⨆ m, s.indicator (fun y => (X.mult y : ℝ≥0∞) * otherSum (f m) X y) x := by
    funext x
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs, hother x, ENNReal.mul_iSup]
      congr 1; funext m; rw [Set.indicator_of_mem hxs]
    · rw [Set.indicator_of_notMem hxs]
      exact (le_antisymm (iSup_le fun m => by rw [Set.indicator_of_notMem hxs]) (by positivity)).symm
  rw [hpt]
  exact tsum_iSup_mono_ennreal fun x m₁ m₂ hm => by
    dsimp only
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxs]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      unfold otherSum
      refine add_le_add (mul_le_mul_of_nonneg_left (hf_mono 0 hm) (by positivity)) (tsum_le_tsum fun y => ?_)
      by_cases hyx : y = x
      · simp [hyx]
      · simp only [hyx, ne_eq, not_false_eq_true, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (hf_mono (y - x) hm) (by positivity)
    · rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxs]

private lemma measurable_pairCountInSet_of_iSup_Cc {f : ℕ → CcE4} {g : E4 → ℝ≥0∞}
    (hf_nn : ∀ m z, 0 ≤ (f m).1 z) (hf_mono : ∀ z, Monotone (fun m => (f m).1 z))
    (hg : ∀ z, g z = ⨆ m, ENNReal.ofReal ((f m).1 z)) {s : Set E4} (hs : MeasurableSet s) :
    Measurable (fun X : CountingConfig => pairCountInSet X s g) := by
  have heq : (fun X : CountingConfig => pairCountInSet X s g) =
      fun X => ⨆ m, pairCountInSet X s (fun z => ENNReal.ofReal ((f m).1 z)) := by
    funext X
    have hgf : g = fun z => ⨆ m, ENNReal.ofReal ((f m).1 z) := funext hg
    rw [hgf]
    exact pairCountInSet_iSup_mono X s fun z m₁ m₂ hm => ENNReal.ofReal_le_ofReal (hf_mono z hm)
  rw [heq]
  exact Measurable.iSup fun m => measurable_pairCountInSet_of_Cc (hf_nn m) hs

private lemma measurable_pairCountInSet_of_iInf_Cc {f : ℕ → CcE4} {g : E4 → ℝ≥0∞} {R₀ : ℝ}
    (_hR₀ : 0 ≤ R₀) (hf_nn : ∀ m z, 0 ≤ (f m).1 z)
    (hf_anti : ∀ z, Antitone (fun m => (f m).1 z))
    (hf_supp : ∀ m z, R₀ ≤ ‖z‖ → (f m).1 z = 0)
    (hg_ev : ∀ z, ∃ m₀, ∀ m ≥ m₀, ENNReal.ofReal ((f m).1 z) = g z)
    {s : Set E4} (hs : MeasurableSet s) :
    Measurable (fun X : CountingConfig => pairCountInSet X s g) := by
  have hg_zero : ∀ z, R₀ ≤ ‖z‖ → g z = 0 := fun z hz => by
    obtain ⟨m₀, hm₀⟩ := hg_ev z
    rw [← hm₀ m₀ le_rfl, hf_supp m₀ z hz, ENNReal.ofReal_zero]
  have hball_meas : ∀ N : ℕ,
      Measurable (fun X : CountingConfig => pairCountInSet X (s ∩ Metric.ball (0 : E4) (N : ℝ)) g) := by
    intro N
    have heq : (fun X : CountingConfig => pairCountInSet X (s ∩ Metric.ball (0 : E4) (N : ℝ)) g) =
        fun X => ⨅ m, pairCountInSet X (s ∩ Metric.ball (0 : E4) (N : ℝ)) (fun z => ENNReal.ofReal ((f m).1 z)) := by
      funext X
      -- Both sides are finite sums over `x ∈ Sx` and `y ∈ Sy`
      set Sx : Finset E4 := (X.locallyFinite (N : ℝ)).toFinset
      set Sy : Finset E4 := (X.locallyFinite ((N : ℝ) + R₀ + 1)).toFinset
      have hfin_expr : ∀ (h : E4 → ℝ≥0∞), (∀ z, R₀ ≤ ‖z‖ → h z = 0) →
          pairCountInSet X (s ∩ Metric.ball (0 : E4) (N : ℝ)) h =
            ∑ x ∈ Sx, (s ∩ Metric.ball (0 : E4) (N : ℝ)).indicator (fun y => (X.mult y : ℝ≥0∞) *
              (((X.mult y - 1 : ℕ) : ℝ≥0∞) * h 0 +
                ∑ z ∈ Sy, if z ≠ y then (X.mult z : ℝ≥0∞) * h (z - y) else 0)) x := by
        intro h hh
        unfold pairCountInSet
        rw [tsum_eq_sum (s := Sx)]
        · refine Finset.sum_congr rfl fun x hx => ?_
          by_cases hmem : x ∈ s ∩ Metric.ball (0 : E4) (N : ℝ)
          · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
            congr 1; unfold otherSum; congr 1
            rw [tsum_eq_sum (s := Sy)]
            intro y hy
            by_cases hyx : y = x
            · simp [hyx]
            · simp only [hyx, ne_eq, not_false_eq_true, ↓reduceIte]
              by_cases hmy : X.mult y = 0
              · simp [hmy]
              · have hy_out : (N : ℝ) + R₀ + 1 ≤ ‖y‖ := by
                  by_contra hlt; push Not at hlt
                  exact hy ((Set.Finite.mem_toFinset _).mpr ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hlt), hmy⟩)
                have hxN : ‖x‖ < (N : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hmem.2
                have hsub : R₀ ≤ ‖y - x‖ := by
                  have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
                    calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
                      _ ≤ _ := norm_add_le _ _
                  linarith
                rw [hh (y - x) hsub, mul_zero]
          · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
        · intro x hx
          by_cases hmem : x ∈ s ∩ Metric.ball (0 : E4) (N : ℝ)
          · rw [Set.indicator_of_mem hmem]
            by_cases hm : X.mult x = 0
            · simp [hm]
            · exfalso; exact hx ((Set.Finite.mem_toFinset _).mpr ⟨hmem.2, hm⟩)
          · rw [Set.indicator_of_notMem hmem]
      -- Pick M0 so that ENNReal.ofReal ((f m).1 z) = g z for all z ∈ {0} ∪ {y - x | x ∈ Sx, y ∈ Sy}
      let diffs : Finset E4 := insert 0 (Sx.biUnion fun x => Sy.image fun y => y - x)
      choose mOf hmOf using hg_ev
      let M0 : ℕ := diffs.sup mOf
      have hg_le : ∀ m z, g z ≤ ENNReal.ofReal ((f m).1 z) := fun m z => by
        rw [← hmOf z (max m (mOf z)) (le_max_right m (mOf z))]
        exact ENNReal.ofReal_le_ofReal (hf_anti z (le_max_left m (mOf z)))
      apply le_antisymm
      · refine le_iInf fun m => ?_
        unfold pairCountInSet
        refine tsum_le_tsum fun x => ?_
        by_cases hmem : x ∈ s ∩ Metric.ball (0 : E4) (N : ℝ)
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          unfold otherSum
          refine add_le_add (mul_le_mul_of_nonneg_left (hg_le m 0) (by positivity)) (tsum_le_tsum fun y => ?_)
          by_cases hyx : y = x
          · simp [hyx]
          · simp only [hyx, ne_eq, not_false_eq_true, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left (hg_le m (y - x)) (by positivity)
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
      · refine le_trans (iInf_le _ M0) (le_of_eq ?_)
        rw [hfin_expr (fun z => ENNReal.ofReal ((f M0).1 z)) (fun z hz => by rw [hf_supp M0 z hz, ENNReal.ofReal_zero]),
          hfin_expr g hg_zero]
        refine Finset.sum_congr rfl fun x hx => ?_
        by_cases hmem : x ∈ s ∩ Metric.ball (0 : E4) (N : ℝ)
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
          congr 1; congr 1
          · rw [hmOf 0 M0 (Finset.le_sup (f := mOf) (Finset.mem_insert_self 0 _))]
          · refine Finset.sum_congr rfl fun y hy => ?_
            split_ifs
            · have hmem_d : y - x ∈ diffs := Finset.mem_insert_of_mem
                (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩)
              rw [hmOf (y - x) M0 (Finset.le_sup (f := mOf) hmem_d)]
            · rfl
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
    rw [heq]
    exact Measurable.iInf fun m =>
      measurable_pairCountInSet_of_Cc (hf_nn m) (hs.inter Metric.isOpen_ball.measurableSet)
  have hsup : (fun X : CountingConfig => pairCountInSet X s g) =
      fun X => ⨆ N : ℕ, pairCountInSet X (s ∩ Metric.ball (0 : E4) (N : ℝ)) g := by
    funext X
    unfold pairCountInSet
    rw [tsum_eq_iSup_sum]
    apply le_antisymm
    · refine iSup_le fun F => ?_
      let R : ℝ := if h : F.Nonempty then F.sup' h (fun x => ‖x‖) + 1 else 1
      let N : ℕ := Nat.ceil (max R 0) + 1
      refine le_trans ?_ (le_iSup (fun n : ℕ => ∑' x, (s ∩ Metric.ball (0 : E4) (n : ℝ)).indicator
        (fun y => (X.mult y : ℝ≥0∞) * otherSum g X y) x) N)
      refine le_trans ?_ (sum_le_tsum F)
      refine Finset.sum_le_sum fun x hx => ?_
      have hxN : x ∈ Metric.ball (0 : E4) (N : ℝ) := by
        rw [Metric.mem_ball, dist_zero_right]
        have hne : F.Nonempty := ⟨x, hx⟩
        have hle : ‖x‖ ≤ F.sup' hne (fun y => ‖y‖) := Finset.le_sup' (f := fun y : E4 => ‖y‖) hx
        have hR : R = F.sup' hne (fun y => ‖y‖) + 1 := by dsimp only [R]; simp [hne]
        have h1 : R ≤ (Nat.ceil (max R 0) : ℝ) := le_trans (le_max_left R 0) (Nat.le_ceil _)
        dsimp only [N]; push_cast; linarith
      by_cases hxs : x ∈ s
      · have hxsN : x ∈ s ∩ Metric.ball (0 : E4) (N : ℝ) := ⟨hxs, hxN⟩
        rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxsN]
      · rw [Set.indicator_of_notMem hxs]; positivity
    · refine iSup_le fun N => ?_
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun F => le_trans ?_ (le_iSup _ F)
      refine Finset.sum_le_sum fun x _ => ?_
      exact Set.indicator_le_indicator_of_subset Set.inter_subset_left (fun _ => by positivity) x
  rw [hsup]
  exact Measurable.iSup hball_meas

/-- The pair-intensity measure `ν_f(s) = ∫⁻ X, pairCountInSet X s f ∂μ` on `E4`. -/
private noncomputable def pairMeasure (μ : Measure CountingConfig) (f : E4 → ℝ≥0∞)
    (hf_meas : ∀ s : Set E4, MeasurableSet s → Measurable (fun X => pairCountInSet X s f)) :
    Measure E4 :=
  Measure.ofMeasurable
    (fun s _ => ∫⁻ X, pairCountInSet X s f ∂μ)
    (by simp [pairCountInSet])
    (fun g hg hdisj => by
      have heq : (fun X : CountingConfig => pairCountInSet X (⋃ i, g i) f) =
          fun X => ∑' i, pairCountInSet X (g i) f := by
        funext X; exact pairCountInSet_iUnion_disjoint X hdisj f
      rw [heq, lintegral_tsum fun i => (hf_meas (g i) (hg i)).aemeasurable])

private lemma pairMeasure_apply (μ : Measure CountingConfig) (f : E4 → ℝ≥0∞)
    (hf_meas : ∀ s : Set E4, MeasurableSet s → Measurable (fun X => pairCountInSet X s f))
    {s : Set E4} (hs : MeasurableSet s) :
    pairMeasure μ f hf_meas s = ∫⁻ X, pairCountInSet X s f ∂μ :=
  Measure.ofMeasurable_apply s hs

private lemma pairMeasure_isAddLeftInvariant {μ : Measure CountingConfig}
    (hstat : ∀ v : E4, μ.map (CountingConfig.translate v) = μ) (f : E4 → ℝ≥0∞)
    (hf_meas : ∀ s : Set E4, MeasurableSet s → Measurable (fun X => pairCountInSet X s f)) :
    (pairMeasure μ f hf_meas).IsAddLeftInvariant := by
  refine ⟨fun v => ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (measurable_const_add v) hs,
    pairMeasure_apply μ f hf_meas (hs.preimage (measurable_const_add v)),
    pairMeasure_apply μ f hf_meas hs]
  conv_rhs => rw [← hstat v]
  rw [lintegral_map (hf_meas s hs) (continuous_translate v).measurable]
  congr 1
  funext X
  unfold pairCountInSet
  have heq := Equiv.tsum_eq (Equiv.addLeft v)
    (fun z : E4 => s.indicator (fun y => ((CountingConfig.translate v X).mult y : ℝ≥0∞) *
      otherSum f (CountingConfig.translate v X) y) z)
  rw [← heq]
  congr 1
  funext x
  change ((fun y => v + y) ⁻¹' s).indicator (fun y => (X.mult y : ℝ≥0∞) * otherSum f X y) x =
    s.indicator (fun y => ((CountingConfig.translate v X).mult y : ℝ≥0∞) *
      otherSum f (CountingConfig.translate v X) y) (v + x)
  have hother : otherSum f (CountingConfig.translate v X) (v + x) = otherSum f X x := by
    unfold otherSum CountingConfig.translate
    dsimp only
    rw [add_sub_cancel_left]
    congr 1
    have h2 := Equiv.tsum_eq (Equiv.addLeft v)
      (fun w : E4 => if w ≠ v + x then (X.mult (w - v) : ℝ≥0∞) * f (w - (v + x)) else 0)
    rw [← h2]
    congr 1
    funext y
    change (if v + y ≠ v + x then (X.mult ((v + y) - v) : ℝ≥0∞) * f ((v + y) - (v + x)) else 0) = _
    by_cases hyx : y = x
    · subst hyx; simp
    · have hne : v + y ≠ v + x := fun h => hyx (add_left_cancel h)
      simp only [hyx, hne, ne_eq, not_false_eq_true, ↓reduceIte, add_sub_cancel_left]
      congr 2; abel_nf
  by_cases hx : v + x ∈ s
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ (fun y => v + y) ⁻¹' s from hx),
      hother]
    simp [CountingConfig.translate]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ (fun y => v + y) ⁻¹' s from hx)]

/-- Integration against `pairMeasure μ f` equals expectation over `μ` of the `g`-weighted sum. -/
private lemma lintegral_pairMeasure_eq (μ : Measure CountingConfig) (f : E4 → ℝ≥0∞)
    (hf_meas : ∀ s : Set E4, MeasurableSet s → Measurable (fun X => pairCountInSet X s f))
    {g : E4 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(pairMeasure μ f hf_meas) =
      ∫⁻ X, ∑' x : E4, g x * ((X.mult x : ℝ≥0∞) * otherSum f X x) ∂μ := by
  have hmeas_sf : ∀ ψ : SimpleFunc E4 ℝ≥0∞,
      Measurable (fun X : CountingConfig => ∑' x : E4, ψ x * ((X.mult x : ℝ≥0∞) * otherSum f X x)) := by
    intro ψ
    refine SimpleFunc.induction ?_ ?_ ψ
    · intro c s hs
      have heq : (fun X : CountingConfig => ∑' x : E4,
          (SimpleFunc.piecewise s hs (SimpleFunc.const E4 c) (SimpleFunc.const E4 0)) x *
            ((X.mult x : ℝ≥0∞) * otherSum f X x)) =
          fun X => c * pairCountInSet X s f := by
        funext X; unfold pairCountInSet; rw [← ENNReal.tsum_mul_left]; congr 1; funext x
        rw [SimpleFunc.piecewise_apply]
        by_cases hxs : x ∈ s
        · simp only [hxs, ↓reduceIte, SimpleFunc.const_apply, Set.indicator_of_mem]
        · simp only [hxs, ↓reduceIte, SimpleFunc.const_apply, zero_mul]
          rw [Set.indicator_of_notMem hxs, mul_zero]
      rw [heq]; exact measurable_const.mul (hf_meas s hs)
    · intro ψ₁ ψ₂ _ h₁ h₂
      have heq : (fun X : CountingConfig => ∑' x : E4,
          (ψ₁ + ψ₂) x * ((X.mult x : ℝ≥0∞) * otherSum f X x)) =
          fun X => (∑' x : E4, ψ₁ x * ((X.mult x : ℝ≥0∞) * otherSum f X x)) +
            (∑' x : E4, ψ₂ x * ((X.mult x : ℝ≥0∞) * otherSum f X x)) := by
        funext X; rw [← tsum_add]; congr 1; funext x
        simp only [FunLike.coe_add, Pi.add_apply, add_mul]
      rw [heq]; exact h₁.add h₂
  have hsf : ∀ φ : SimpleFunc E4 ℝ≥0∞,
      ∫⁻ x, φ x ∂(pairMeasure μ f hf_meas) =
        ∫⁻ X, ∑' x : E4, φ x * ((X.mult x : ℝ≥0∞) * otherSum f X x) ∂μ := by
    intro φ
    refine SimpleFunc.induction ?_ ?_ φ
    · intro c s hs
      simp only [SimpleFunc.coe_piecewise, SimpleFunc.coe_const, SimpleFunc.const_zero,
        FunLike.coe_zero, Set.piecewise_eq_indicator]
      rw [lintegral_indicator hs]
      change ∫⁻ _ in s, c ∂(pairMeasure μ f hf_meas) = _
      rw [lintegral_const, Measure.restrict_apply_univ,
        pairMeasure_apply μ f hf_meas hs, ← lintegral_const_mul _ (hf_meas s hs)]
      congr 1; funext X
      unfold pairCountInSet
      rw [← ENNReal.tsum_mul_left]
      congr 1; funext x
      by_cases hxs : x ∈ s
      · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxs, Function.const_apply]
      · rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxs, zero_mul, mul_zero]
    · intro φ₁ φ₂ _ ih₁ ih₂
      simp only [FunLike.coe_add, Pi.add_apply]
      rw [lintegral_add_left φ₁.measurable, ih₁, ih₂, ← lintegral_add_left (hmeas_sf φ₁)]
      congr 1; funext X
      rw [← tsum_add]; congr 1; funext x; ring
  have h1 : g = fun x => ⨆ n, (SimpleFunc.eapprox g n) x := by
    funext x; exact (SimpleFunc.iSup_eapprox_apply hg x).symm
  conv_lhs => rw [h1]
  rw [lintegral_iSup (fun n => (SimpleFunc.eapprox g n).measurable) (fun m₁ m₂ hm x => SimpleFunc.monotone_eapprox g hm x)]
  simp_rw [hsf]
  rw [← lintegral_iSup (fun n => hmeas_sf (SimpleFunc.eapprox g n))
    (fun m₁ m₂ hm X => tsum_le_tsum fun x =>
      mul_le_mul_of_nonneg_right (SimpleFunc.monotone_eapprox g hm x) (by positivity))]
  congr 1; funext X
  rw [← tsum_iSup_mono_ennreal (F := fun n x => (SimpleFunc.eapprox g n) x *
    ((X.mult x : ℝ≥0∞) * otherSum f X x)) (fun x m₁ m₂ hm =>
      mul_le_mul_of_nonneg_right (SimpleFunc.monotone_eapprox g hm x) (by positivity))]
  congr 1; funext x
  rw [← ENNReal.iSup_mul, SimpleFunc.iSup_eapprox_apply hg x]

/-- Any translation-invariant measure on `E4` finite on a positive ball is `ν(unitCube01) • volume`. -/
private lemma addLeftInvariant_eq_smul_volume_of_ball_lt_top (ν : Measure E4)
    [ν.IsAddLeftInvariant] {r : ℝ} (hr : 0 < r) (hball : ν (Metric.ball (0 : E4) r) < ⊤) :
    ν = ν unitCube01 • volume := by
  have hfin : IsFiniteMeasureOnCompacts ν := by
    refine ⟨fun K hK => ?_⟩
    have hcov : K ⊆ ⋃ x ∈ K, Metric.ball x r := fun x hx =>
      Set.mem_biUnion hx (Metric.mem_ball_self hr)
    obtain ⟨F, _, hFfin, hFcov⟩ := hK.elim_finite_subcover_image (fun x _ => Metric.isOpen_ball) hcov
    calc ν K ≤ ν (⋃ x ∈ F, Metric.ball x r) := measure_mono hFcov
      _ ≤ ∑ x ∈ hFfin.toFinset, ν (Metric.ball x r) := by
          have : (⋃ x ∈ F, Metric.ball x r) = ⋃ x ∈ hFfin.toFinset, Metric.ball x r := by simp
          rw [this]
          exact measure_biUnion_finset_le _ _
      _ < ⊤ := ENNReal.sum_lt_top.mpr fun x _ => by
          have heq_ball : Metric.ball x r = (fun y => (-x) + y) ⁻¹' Metric.ball (0 : E4) r := by
            ext y; simp [Metric.mem_ball, dist_eq_norm, add_comm, sub_eq_add_neg]
          rw [heq_ball, measure_preimage_add]
          exact hball
  have hsmul := Measure.isAddLeftInvariant_eq_smul ν volume
  have hc : ((Measure.addHaarScalarFactor ν volume : NNReal) : ℝ≥0∞) = ν unitCube01 := by
    have h1 := congrArg (fun m : Measure E4 => m unitCube01) hsmul
    rw [FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, volume_unitCube01, mul_one] at h1
    exact h1.symm
  ext s hs
  conv_lhs => rw [hsmul]
  rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
    ENNReal.smul_def, smul_eq_mul, smul_eq_mul, hc]

/-- Unnormalized unit tent bump `x ↦ max 0 (1 - ‖x‖)`. -/
private noncomputable def unitTent (x : E4) : ℝ := max 0 (1 - ‖x‖)

private lemma continuous_unitTent : Continuous unitTent :=
  continuous_const.max (continuous_const.sub continuous_norm)

private lemma hasCompactSupport_unitTent : HasCompactSupport unitTent := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) 1) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt; apply hx
  unfold unitTent; rw [max_eq_left (by linarith)]

private lemma integral_unitTent_pos : 0 < ∫ x : E4, unitTent x ∂volume := by
  have hint : Integrable unitTent volume :=
    continuous_unitTent.integrable_of_hasCompactSupport hasCompactSupport_unitTent
  have hlow : (Metric.ball (0 : E4) (1 / 2)).indicator (fun _ => (1 / 2 : ℝ)) ≤ unitTent := by
    intro x
    by_cases hx : x ∈ Metric.ball (0 : E4) (1 / 2)
    · rw [Set.indicator_of_mem hx]
      rw [Metric.mem_ball, dist_zero_right] at hx
      unfold unitTent
      exact le_trans (by linarith) (le_max_right _ _)
    · rw [Set.indicator_of_notMem hx]
      exact le_max_left _ _
  have h1 : (1 / 2 : ℝ) * volume.real (Metric.ball (0 : E4) (1 / 2)) ≤ ∫ x : E4, unitTent x ∂volume := by
    have hind : ∫ x : E4, (Metric.ball (0 : E4) (1 / 2)).indicator (fun _ => (1 / 2 : ℝ)) x ∂volume =
        (1 / 2 : ℝ) * volume.real (Metric.ball (0 : E4) (1 / 2)) := by
      rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hind]
    exact integral_mono
      (IntegrableOn.integrable_indicator (integrableOn_const measure_ball_lt_top.ne) Metric.isOpen_ball.measurableSet)
      hint hlow
  have hvol_pos : 0 < volume.real (Metric.ball (0 : E4) (1 / 2)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
  nlinarith

/-- Normalized radial tent bump `normBump ∈ CcE4` with `0 ≤ normBump`, `∫ normBump = 1`. -/
private noncomputable def normBump : CcE4 :=
  ⟨fun x => (∫ y : E4, unitTent y ∂volume)⁻¹ * unitTent x,
    continuous_const.mul continuous_unitTent,
    hasCompactSupport_unitTent.mul_left⟩

private lemma normBump_nonneg (x : E4) : 0 ≤ normBump.1 x :=
  mul_nonneg (inv_nonneg.mpr integral_unitTent_pos.le) (le_max_left _ _)

private lemma integral_normBump : ∫ x : E4, normBump.1 x ∂volume = 1 := by
  change ∫ x : E4, (∫ y : E4, unitTent y ∂volume)⁻¹ * unitTent x ∂volume = 1
  rw [integral_const_mul, inv_mul_cancel₀ integral_unitTent_pos.ne']

private lemma lintegral_normBump : ∫⁻ x : E4, ENNReal.ofReal (normBump.1 x) ∂volume = 1 := by
  have hint : Integrable normBump.1 volume := normBump.2.1.integrable_of_hasCompactSupport normBump.2.2
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall normBump_nonneg),
    integral_normBump, ENNReal.ofReal_one]

/-- Exact formula for `pairTest2 ψ f (shiftListToConfig Y u)`. -/
private lemma pairTest2_shiftListToConfig (Y : List E4) (u : E4) (ψ f : E4 → ℝ) :
    pairTest2 ψ f (shiftListToConfig Y u) =
      ∑ i : Fin Y.length, ∑ j : Fin Y.length, if i ≠ j then ψ (Y[i] - u) * f (Y[j] - Y[i]) else 0 := by
  classical
  set X := shiftListToConfig Y u
  set S : Finset E4 := (Y.map (fun y => y - u)).toFinset
  have hmaps : ∀ i : Fin Y.length, Y[i] - u ∈ S := fun i =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨Y[i], List.getElem_mem i.2, rfl⟩)
  have hmult_eq : ∀ x : E4, X.mult x = (Finset.univ.filter fun i : Fin Y.length => Y[i] - u = x).card := by
    intro x
    change (Y.filter (fun y => decide (y - u = x))).length = _
    clear hmaps S X
    induction Y with
    | nil => simp
    | cons a t ih =>
      have hfin : (Finset.univ.filter (fun i : Fin (a :: t).length => (a :: t)[i] - u = x)).card =
          (if a - u = x then 1 else 0) + (Finset.univ.filter (fun i : Fin t.length => t[i] - u = x)).card := by
        rw [Fin.univ_succ, Finset.filter_cons]
        by_cases ha : a - u = x
        · simp [ha, Finset.filter_map, add_comm]
        · simp [ha, Finset.filter_map]
      rw [hfin, ← ih, List.filter_cons]
      by_cases ha : a - u = x
      · simp [ha, add_comm]
      · simp [ha]
  have hsupp : ∀ x : E4, x ∉ S → X.mult x = 0 := fun x hx => by
    rw [hmult_eq x, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    exact hx (hi ▸ hmaps i)
  -- Group RHS by `x = Y[i] - u ∈ S` and `y = Y[j] - u ∈ S`
  have hrhs : (∑ i : Fin Y.length, ∑ j : Fin Y.length,
        if i ≠ j then ψ (Y[i] - u) * f (Y[j] - Y[i]) else 0) =
      ∑ x ∈ S, ψ x * (X.mult x : ℝ) *
        (((X.mult x - 1 : ℕ) : ℝ) * f 0 +
          ∑ y ∈ S, if y ≠ x then (X.mult y : ℝ) * f (y - x) else 0) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := S) (g := fun i : Fin Y.length => Y[i] - u) (fun i _ => hmaps i)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hinner_i : ∀ i ∈ Finset.univ.filter (fun i : Fin Y.length => Y[i] - u = x),
        (∑ j : Fin Y.length, if i ≠ j then ψ (Y[i] - u) * f (Y[j] - Y[i]) else 0) =
        ψ x * (((X.mult x - 1 : ℕ) : ℝ) * f 0 +
          ∑ y ∈ S, if y ≠ x then (X.mult y : ℝ) * f (y - x) else 0) := by
      intro i hi
      have hYi : Y[i] - u = x := (Finset.mem_filter.mp hi).2
      rw [← Finset.sum_fiberwise_of_maps_to (t := S) (g := fun j : Fin Y.length => Y[j] - u) (fun j _ => hmaps j),
        ← Finset.add_sum_erase S _ hx]
      have hsame : (∑ j ∈ Finset.univ.filter (fun j : Fin Y.length => Y[j] - u = x),
            if i ≠ j then ψ (Y[i] - u) * f (Y[j] - Y[i]) else 0) =
          ψ x * (((X.mult x - 1 : ℕ) : ℝ) * f 0) := by
        set Fx := Finset.univ.filter (fun j : Fin Y.length => Y[j] - u = x)
        rw [← Finset.add_sum_erase Fx _ hi]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        have hconst : ∀ j ∈ Fx.erase i,
            (if i ≠ j then ψ (Y[i] - u) * f (Y[j] - Y[i]) else 0) = ψ x * f 0 := by
          intro j hj
          have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          have hYj : Y[j] - u = x := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
          have hdiff0 : Y[j] - Y[i] = 0 := by
            calc Y[j] - Y[i] = (Y[j] - u) - (Y[i] - u) := by abel
              _ = x - x := by rw [hYj, hYi]
              _ = 0 := sub_self x
          simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
          exact congrArg₂ (· * ·) (congrArg ψ hYi) (congrArg f hdiff0)
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem hi, ← hmult_eq x]
        ring
      have hdiff : (∑ y ∈ S.erase x, ∑ j ∈ Finset.univ.filter (fun j : Fin Y.length => Y[j] - u = y),
            if i ≠ j then ψ (Y[i] - u) * f (Y[j] - Y[i]) else 0) =
          ψ x * ∑ y ∈ S, if y ≠ x then (X.mult y : ℝ) * f (y - x) else 0 := by
        rw [Finset.mul_sum, ← Finset.add_sum_erase S _ hx]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hyx : y ≠ x := Finset.ne_of_mem_erase hy
        simp only [hyx, not_false_eq_true, ↓reduceIte]
        have hconst : ∀ j ∈ Finset.univ.filter (fun j : Fin Y.length => Y[j] - u = y),
            (if i ≠ j then ψ (Y[i] - u) * f (Y[j] - Y[i]) else 0) = ψ x * f (y - x) := by
          intro j hj
          have hYj : Y[j] - u = y := (Finset.mem_filter.mp hj).2
          have hne : i ≠ j := fun h => hyx (by rw [← hYj, ← h, hYi])
          have hdiff_yx : Y[j] - Y[i] = y - x := by
            calc Y[j] - Y[i] = (Y[j] - u) - (Y[i] - u) := by abel
              _ = y - x := by rw [hYj, hYi]
          simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
          exact congrArg₂ (· * ·) (congrArg ψ hYi) (congrArg f hdiff_yx)
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← hmult_eq y]
        ring
      rw [hsame, hdiff]; ring
    rw [Finset.sum_congr rfl hinner_i, Finset.sum_const, nsmul_eq_mul, ← hmult_eq x]
    ring
  rw [hrhs]
  unfold pairTest2
  rw [tsum_eq_sum (s := S) (fun x hx => by simp [hsupp x hx])]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1; congr 1
  rw [tsum_eq_sum (s := S) (fun y hy => by split_ifs <;> simp [hsupp y hy])]

/-- Master Transfer Lemma (for `CcE4` test weights bounded by radial weight `w`):
`pairMeasure μ (ofReal ∘ f) unitCube01 ≤ ofReal q * ofReal W`. -/
private lemma pairMeasure_unitCube01_le_of_Cc
    {Y : ℕ → List E4} {R : ℕ → ℝ} {q W : ℝ} {μ : Measure CountingConfig}
    (hq : 0 ≤ q) (hW : 0 ≤ W)
    (hRpos : ∀ k, 0 < R k) (hN : ∀ k, (Y k).length ≠ 0)
    (hdens : Tendsto (fun k => ((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k)))
      atTop (nhds q))
    (hweak : WeaklyConverges (fun k => recenteredLaw (Y k) (R k)) μ)
    (hstat : ∀ v : E4, μ.map (CountingConfig.translate v) = μ)
    {w : ℝ → ℝ} (hw_lim : Filter.limsup (fun k => ENNReal.ofReal (finiteWeightedSum w (Y k))) atTop ≤
      ENNReal.ofReal W)
    {f : CcE4} (hf_nn : ∀ z, 0 ≤ f.1 z) (hf_le : ∀ z, f.1 z ≤ w ‖z‖) :
    pairMeasure μ (fun z => ENNReal.ofReal (f.1 z)) (fun _ hs => measurable_pairCountInSet_of_Cc hf_nn hs)
        unitCube01 ≤ ENNReal.ofReal q * ENNReal.ofReal W := by
  let ν : Measure E4 := pairMeasure μ (fun z => ENNReal.ofReal (f.1 z))
    (fun _ hs => measurable_pairCountInSet_of_Cc hf_nn hs)
  have : ν.IsAddLeftInvariant := pairMeasure_isAddLeftInvariant hstat _ _
  have hbump_bound : ∫⁻ x, ENNReal.ofReal (normBump.1 x) ∂ν ≤ ENNReal.ofReal q * ENNReal.ofReal W := by
    dsimp only [ν]
    rw [lintegral_pairMeasure_eq μ _ _ (g := fun x => ENNReal.ofReal (normBump.1 x))
      (ENNReal.continuous_ofReal.measurable.comp normBump.2.1.measurable)]
    have hpt_eq : (fun X : CountingConfig => ∑' x : E4, ENNReal.ofReal (normBump.1 x) *
        ((X.mult x : ℝ≥0∞) * otherSum (fun z => ENNReal.ofReal (f.1 z)) X x)) =
        fun X => ENNReal.ofReal (pairTest2 normBump.1 f.1 X) := by
      funext X; exact (pairTest2_ofReal_eq X normBump_nonneg hf_nn).symm
    rw [hpt_eq]
    have hnn_pt2 : ∀ X : CountingConfig, 0 ≤ pairTest2 normBump.1 f.1 X := fun X => by
      unfold pairTest2
      refine tsum_nonneg fun x => mul_nonneg (mul_nonneg (normBump_nonneg x) (Nat.cast_nonneg _)) ?_
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf_nn 0))
        (tsum_nonneg fun y => by split_ifs <;> [exact mul_nonneg (Nat.cast_nonneg _) (hf_nn _); exact le_rfl])
    have hfatou := lintegral_le_liminf_of_weaklyConverges hweak (continuous_pairTest2 normBump f) hnn_pt2
    -- Bound each `k` term by `d_k * finiteWeightedSum w (Y k)`
    have hterm_k : ∀ k : ℕ,
        ∫⁻ X, ENNReal.ofReal (pairTest2 normBump.1 f.1 X) ∂(recenteredLaw (Y k) (R k)) ≤
          ENNReal.ofReal (((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k))) *
            ENNReal.ofReal (finiteWeightedSum w (Y k)) := by
      intro k
      classical
      unfold recenteredLaw
      have hmeas_pt2 : Measurable (fun X : CountingConfig => ENNReal.ofReal (pairTest2 normBump.1 f.1 X)) :=
        ENNReal.continuous_ofReal.measurable.comp (continuous_pairTest2 normBump f).measurable
      rw [lintegral_map hmeas_pt2 (continuous_shiftListToConfig (Y k)).measurable]
      have hrew : (fun u : E4 => ENNReal.ofReal (pairTest2 normBump.1 f.1 (shiftListToConfig (Y k) u))) =
          fun u => ∑ i : Fin (Y k).length, ∑ j : Fin (Y k).length,
            if i ≠ j then ENNReal.ofReal (normBump.1 ((Y k)[i] - u)) * ENNReal.ofReal (f.1 ((Y k)[j] - (Y k)[i])) else 0 := by
        funext u
        rw [pairTest2_shiftListToConfig,
          ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => by
            split_ifs <;> [exact mul_nonneg (normBump_nonneg _) (hf_nn _); exact le_rfl])]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by
            split_ifs <;> [exact mul_nonneg (normBump_nonneg _) (hf_nn _); exact le_rfl])]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · exact ENNReal.ofReal_mul (normBump_nonneg _)
        · exact ENNReal.ofReal_zero
      rw [hrew]
      have hsum_lint : ∀ (ι : Type) (s : Finset ι) (F : ι → E4 → ℝ≥0∞),
          (∀ i ∈ s, Measurable (F i)) →
          ∫⁻ u, ∑ i ∈ s, F i u ∂(uniformBallMeasure (R k)) =
            ∑ i ∈ s, ∫⁻ u, F i u ∂(uniformBallMeasure (R k)) := by
        intro ι s F
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert b s hb ih =>
          intro hF
          have h1 : (fun u => ∑ i ∈ insert b s, F i u) = fun u => F b u + ∑ i ∈ s, F i u := by
            funext u; exact Finset.sum_insert hb
          rw [h1, lintegral_add_left (hF b (Finset.mem_insert_self b s)),
            ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hb]
      have hmeas_ij : ∀ i j : Fin (Y k).length,
          Measurable (fun u : E4 => if i ≠ j then
            ENNReal.ofReal (normBump.1 ((Y k)[i] - u)) * ENNReal.ofReal (f.1 ((Y k)[j] - (Y k)[i])) else 0) := by
        intro i j
        by_cases hij : i = j
        · subst hij; simp only [ne_eq, not_true_eq_false, ↓reduceIte]; exact measurable_const
        · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
          exact (ENNReal.continuous_ofReal.measurable.comp
            (normBump.2.1.measurable.comp (measurable_const.sub measurable_id))).mul measurable_const
      rw [hsum_lint _ Finset.univ _ (fun i _ => Finset.measurable_sum _ fun j _ => hmeas_ij i j)]
      have hpair_le : ∀ i j : Fin (Y k).length,
          ∫⁻ u, (if i ≠ j then ENNReal.ofReal (normBump.1 ((Y k)[i] - u)) *
              ENNReal.ofReal (f.1 ((Y k)[j] - (Y k)[i])) else 0) ∂(uniformBallMeasure (R k)) ≤
            (volume (Metric.ball (0 : E4) (R k)))⁻¹ *
              (if i ≠ j then ENNReal.ofReal (f.1 ((Y k)[j] - (Y k)[i])) else 0) := by
        intro i j
        by_cases hij : i = j
        · subst hij; simp
        · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
          have hmeas_b : Measurable (fun u : E4 => ENNReal.ofReal (normBump.1 ((Y k)[i] - u))) :=
            ENNReal.continuous_ofReal.measurable.comp
              (normBump.2.1.measurable.comp (measurable_const.sub measurable_id))
          rw [lintegral_mul_const _ hmeas_b]
          unfold uniformBallMeasure
          rw [lintegral_smul_measure, smul_eq_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hle_vol : ∫⁻ u in Metric.ball (0 : E4) (R k), ENNReal.ofReal (normBump.1 ((Y k)[i] - u)) ∂volume ≤ 1 := by
            calc ∫⁻ u in Metric.ball (0 : E4) (R k), ENNReal.ofReal (normBump.1 ((Y k)[i] - u)) ∂volume
                ≤ ∫⁻ u, ENNReal.ofReal (normBump.1 ((Y k)[i] - u)) ∂volume := setLIntegral_le_lintegral _ _
              _ = ∫⁻ x, ENNReal.ofReal (normBump.1 x) ∂volume :=
                  lintegral_sub_left_eq_self (fun x => ENNReal.ofReal (normBump.1 x)) (Y k)[i]
              _ = 1 := lintegral_normBump
          calc (∫⁻ u in Metric.ball (0 : E4) (R k), ENNReal.ofReal (normBump.1 ((Y k)[i] - u)) ∂volume) *
                ENNReal.ofReal (f.1 ((Y k)[j] - (Y k)[i]))
              ≤ 1 * ENNReal.ofReal (f.1 ((Y k)[j] - (Y k)[i])) :=
                mul_le_mul_of_nonneg_right hle_vol (by positivity)
            _ = ENNReal.ofReal (f.1 ((Y k)[j] - (Y k)[i])) := one_mul _
      have hinner : ∀ i : Fin (Y k).length,
          ∫⁻ u, ∑ j : Fin (Y k).length,
            (if i ≠ j then ENNReal.ofReal (normBump.1 ((Y k)[i] - u)) *
              ENNReal.ofReal (f.1 ((Y k)[j] - (Y k)[i])) else 0) ∂(uniformBallMeasure (R k)) ≤
          (volume (Metric.ball (0 : E4) (R k)))⁻¹ *
            ∑ j : Fin (Y k).length, if i ≠ j then ENNReal.ofReal (f.1 ((Y k)[j] - (Y k)[i])) else 0 := by
        intro i
        rw [hsum_lint _ Finset.univ _ (fun j _ => hmeas_ij i j), Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => hpair_le i j
      calc ∑ i : Fin (Y k).length, ∫⁻ u, ∑ j : Fin (Y k).length,
              (if i ≠ j then ENNReal.ofReal (normBump.1 ((Y k)[i] - u)) *
                ENNReal.ofReal (f.1 ((Y k)[j] - (Y k)[i])) else 0) ∂(uniformBallMeasure (R k))
          ≤ ∑ i : Fin (Y k).length, (volume (Metric.ball (0 : E4) (R k)))⁻¹ *
              ∑ j : Fin (Y k).length, if i ≠ j then ENNReal.ofReal (f.1 ((Y k)[j] - (Y k)[i])) else 0 :=
            Finset.sum_le_sum fun i _ => hinner i
        _ = (volume (Metric.ball (0 : E4) (R k)))⁻¹ *
              ∑ i : Fin (Y k).length, ∑ j : Fin (Y k).length,
                if i ≠ j then ENNReal.ofReal (f.1 ((Y k)[j] - (Y k)[i])) else 0 := by
            rw [Finset.mul_sum]
        _ ≤ (volume (Metric.ball (0 : E4) (R k)))⁻¹ *
              ENNReal.ofReal (∑ i : Fin (Y k).length, ∑ j : Fin (Y k).length,
                if i ≠ j then w ‖(Y k)[i] - (Y k)[j]‖ else 0) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 : ∑ i : Fin (Y k).length, ∑ j : Fin (Y k).length,
                (if i ≠ j then ENNReal.ofReal (f.1 ((Y k)[j] - (Y k)[i])) else 0) =
                ENNReal.ofReal (∑ i : Fin (Y k).length, ∑ j : Fin (Y k).length,
                  if i ≠ j then f.1 ((Y k)[j] - (Y k)[i]) else 0) := by
              rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => by
                split_ifs <;> [exact hf_nn _; exact le_rfl])]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by split_ifs <;> [exact hf_nn _; exact le_rfl])]
              refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
            rw [h1]
            apply ENNReal.ofReal_le_ofReal
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            split_ifs
            · rw [norm_sub_rev]; exact hf_le _
            · exact le_rfl
        _ = ENNReal.ofReal (((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k))) *
              ENNReal.ofReal (finiteWeightedSum w (Y k)) := by
            have hNpos : (0 : ℝ) < ((Y k).length : ℝ) := by have := hN k; positivity
            have hvolR_pos : 0 < volume.real (Metric.ball (0 : E4) (R k)) :=
              ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (hRpos k)).ne' measure_ball_lt_top.ne
            have hw_sum_nn : 0 ≤ ∑ i : Fin (Y k).length, ∑ j : Fin (Y k).length,
                if i ≠ j then w ‖(Y k)[i] - (Y k)[j]‖ else 0 :=
              Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
                split_ifs
                · exact le_trans (hf_nn _) (by rw [norm_sub_rev]; exact hf_le _)
                · exact le_rfl
            have hvol_inv : (volume (Metric.ball (0 : E4) (R k)))⁻¹ =
                ENNReal.ofReal ((volume.real (Metric.ball (0 : E4) (R k)))⁻¹) := by
              rw [ENNReal.ofReal_inv_of_pos hvolR_pos, Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
            rw [hvol_inv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            unfold finiteWeightedSum
            field_simp [hNpos.ne', hvolR_pos.ne']
    -- Combine Fatou with `d_k → q` and `limsup finiteWeightedSum w (Y k) ≤ W`
    refine le_trans hfatou ?_
    refine le_trans (Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)) ?_
    refine le_trans (Filter.limsup_le_limsup (Eventually.of_forall hterm_k) (by isBoundedDefault) (by isBoundedDefault)) ?_
    have hdens_enn : Tendsto (fun k => ENNReal.ofReal (((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k))))
        atTop (nhds (ENNReal.ofReal q)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdens
    refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
    -- Show `limsup (d_k * w_k) ≤ b` for every `b > ENNReal.ofReal q * ENNReal.ofReal W`
    have hfin_rhs : ENNReal.ofReal q * ENNReal.ofReal W < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧
        ENNReal.ofReal (q + δ) * ENNReal.ofReal (W + δ) < b := by
      have hcont : ContinuousAt (fun t : ℝ => ENNReal.ofReal ((q + t) * (W + t))) 0 :=
        (ENNReal.continuous_ofReal.comp ((continuous_const.add continuous_id).mul
          (continuous_const.add continuous_id))).continuousAt
      have h0 : ENNReal.ofReal ((q + 0) * (W + 0)) < b := by
        simpa [ENNReal.ofReal_mul hq] using hb
      have hnhds := hcont.eventually (gt_mem_nhds h0)
      rw [Metric.eventually_nhds_iff] at hnhds
      obtain ⟨r, hr_pos, hr⟩ := hnhds
      refine ⟨r / 2, by linarith, ?_⟩
      have hlt' := hr (y := r / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
      rwa [ENNReal.ofReal_mul (by linarith)] at hlt'
    have hev_d : ∀ᶠ k in atTop,
        ENNReal.ofReal (((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k))) ≤ ENNReal.ofReal (q + δ) := by
      have hlt_q : ENNReal.ofReal q < ENNReal.ofReal (q + δ) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      exact (hdens_enn.eventually (gt_mem_nhds hlt_q)).mono fun _ h => h.le
    have hev_w : ∀ᶠ k in atTop,
        ENNReal.ofReal (finiteWeightedSum w (Y k)) ≤ ENNReal.ofReal (W + δ) := by
      have hlt : Filter.limsup (fun k => ENNReal.ofReal (finiteWeightedSum w (Y k))) atTop <
          ENNReal.ofReal (W + δ) :=
        lt_of_le_of_lt hw_lim ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
      exact (Filter.eventually_lt_of_limsup_lt hlt).mono fun _ h => h.le
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev_d, hev_w] with k hdk hwk
    exact le_trans (mul_le_mul' hdk hwk) hδ_lt.le
  -- Step 2: Deduce `ν (Metric.ball 0 (1/2)) < ⊤`, hence `ν = ν unitCube01 • volume`
  have hball_lt_top : ν (Metric.ball (0 : E4) (1 / 2)) < ⊤ := by
    let c : ℝ := (∫ y : E4, unitTent y ∂volume)⁻¹ * (1 / 2 : ℝ)
    have hc_pos : 0 < c := mul_pos (inv_pos.mpr integral_unitTent_pos) (by norm_num)
    have hlow : ENNReal.ofReal c * ν (Metric.ball (0 : E4) (1 / 2)) ≤
        ∫⁻ x, ENNReal.ofReal (normBump.1 x) ∂ν := by
      calc ENNReal.ofReal c * ν (Metric.ball (0 : E4) (1 / 2))
          = ∫⁻ x, (Metric.ball (0 : E4) (1 / 2)).indicator (fun _ => ENNReal.ofReal c) x ∂ν := by
            rw [lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_const,
              Measure.restrict_apply_univ]
        _ ≤ ∫⁻ x, ENNReal.ofReal (normBump.1 x) ∂ν := by
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ Metric.ball (0 : E4) (1 / 2)
            · rw [Set.indicator_of_mem hx]
              apply ENNReal.ofReal_le_ofReal
              rw [Metric.mem_ball, dist_zero_right] at hx
              change (∫ y : E4, unitTent y ∂volume)⁻¹ * (1 / 2 : ℝ) ≤
                (∫ y : E4, unitTent y ∂volume)⁻¹ * max 0 (1 - ‖x‖)
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr integral_unitTent_pos.le)
              exact le_trans (by linarith) (le_max_right _ _)
            · rw [Set.indicator_of_notMem hx]; positivity
    have hmul_lt : ENNReal.ofReal c * ν (Metric.ball (0 : E4) (1 / 2)) < ⊤ :=
      lt_of_le_of_lt (le_trans hlow hbump_bound) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hmul_lt
    exact lt_irrefl ⊤ hmul_lt
  have hsmul := addLeftInvariant_eq_smul_volume_of_ball_lt_top ν (by norm_num : (0 : ℝ) < 1 / 2) hball_lt_top
  have heval : ∫⁻ x, ENNReal.ofReal (normBump.1 x) ∂ν = ν unitCube01 := by
    conv_lhs => rw [hsmul]
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_normBump, mul_one]
  rwa [← heval]

/-- Master Transfer Lemma for monotone `iSup` of `CcE4` test weights bounded by radial `w`. -/
private lemma pairMeasure_unitCube01_le_of_iSup_Cc
    {Y : ℕ → List E4} {R : ℕ → ℝ} {q W : ℝ} {μ : Measure CountingConfig}
    (hq : 0 ≤ q) (hW : 0 ≤ W)
    (hRpos : ∀ k, 0 < R k) (hN : ∀ k, (Y k).length ≠ 0)
    (hdens : Tendsto (fun k => ((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k)))
      atTop (nhds q))
    (hweak : WeaklyConverges (fun k => recenteredLaw (Y k) (R k)) μ)
    (hstat : ∀ v : E4, μ.map (CountingConfig.translate v) = μ)
    {w : ℝ → ℝ} (hw_lim : Filter.limsup (fun k => ENNReal.ofReal (finiteWeightedSum w (Y k))) atTop ≤
      ENNReal.ofReal W)
    {f : ℕ → CcE4} {g : E4 → ℝ≥0∞}
    (hf_nn : ∀ m z, 0 ≤ (f m).1 z) (hf_mono : ∀ z, Monotone (fun m => (f m).1 z))
    (hf_le : ∀ m z, (f m).1 z ≤ w ‖z‖)
    (hg : ∀ z, g z = ⨆ m, ENNReal.ofReal ((f m).1 z)) :
    let hmeas := fun (s : Set E4) (hs : MeasurableSet s) =>
      measurable_pairCountInSet_of_iSup_Cc hf_nn hf_mono hg hs
    pairMeasure μ g hmeas unitCube01 ≤ ENNReal.ofReal q * ENNReal.ofReal W ∧
      pairMeasure μ g hmeas = (pairMeasure μ g hmeas unitCube01) • volume := by
  intro hmeas
  have hle_uc : pairMeasure μ g hmeas unitCube01 ≤ ENNReal.ofReal q * ENNReal.ofReal W := by
    rw [pairMeasure_apply μ g hmeas measurableSet_unitCube01]
    have hfun : (fun X : CountingConfig => pairCountInSet X unitCube01 g) =
        fun X => ⨆ m, pairCountInSet X unitCube01 (fun z => ENNReal.ofReal ((f m).1 z)) := by
      funext X
      have hgf : g = fun z => ⨆ m, ENNReal.ofReal ((f m).1 z) := funext hg
      rw [hgf]
      exact pairCountInSet_iSup_mono X unitCube01 fun z m₁ m₂ hm => ENNReal.ofReal_le_ofReal (hf_mono z hm)
    rw [hfun, lintegral_iSup (fun m => measurable_pairCountInSet_of_Cc (hf_nn m) measurableSet_unitCube01)
      (fun m₁ m₂ hm X => by
        unfold pairCountInSet
        refine tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ unitCube01
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          unfold otherSum
          refine add_le_add (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hf_mono 0 hm)) (by positivity))
            (tsum_le_tsum fun y => ?_)
          by_cases hyx : y = x
          · simp [hyx]
          · simp only [hyx, ne_eq, not_false_eq_true, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hf_mono (y - x) hm)) (by positivity)
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx])]
    refine iSup_le fun m => ?_
    rw [← pairMeasure_apply μ (fun z => ENNReal.ofReal ((f m).1 z))
      (fun _ hs => measurable_pairCountInSet_of_Cc (hf_nn m) hs) measurableSet_unitCube01]
    exact pairMeasure_unitCube01_le_of_Cc hq hW hRpos hN hdens hweak hstat hw_lim (hf_nn m) (hf_le m)
  refine ⟨hle_uc, ?_⟩
  have : (pairMeasure μ g hmeas).IsAddLeftInvariant := pairMeasure_isAddLeftInvariant hstat g hmeas
  have hball_lt : pairMeasure μ g hmeas (Metric.ball (0 : E4) (1 / 4)) < ⊤ := by
    have hshift : (fun y : E4 => halfVec + y) '' Metric.ball (0 : E4) (1 / 4) ⊆ unitCube01 := by
      rintro _ ⟨y, hy, rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at hy
      intro i
      have hyi : |y i| ≤ ‖y‖ := PiLp.norm_apply_le y i
      have h1 := abs_lt.mp (lt_of_le_of_lt hyi hy)
      have hh : halfVec i = (1 / 2 : ℝ) := by simp [halfVec]
      change 0 ≤ halfVec i + y i ∧ halfVec i + y i < 1
      rw [hh]
      constructor <;> linarith
    have heq_pre : (fun y : E4 => halfVec + y) '' Metric.ball (0 : E4) (1 / 4) =
        (fun z : E4 => (-halfVec) + z) ⁻¹' Metric.ball (0 : E4) (1 / 4) := by
      ext z; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hz; exact ⟨(-halfVec) + z, hz, by abel⟩
    calc pairMeasure μ g hmeas (Metric.ball (0 : E4) (1 / 4))
        = pairMeasure μ g hmeas ((fun z : E4 => (-halfVec) + z) ⁻¹' Metric.ball (0 : E4) (1 / 4)) := by
          rw [measure_preimage_add]
      _ = pairMeasure μ g hmeas ((fun y : E4 => halfVec + y) '' Metric.ball (0 : E4) (1 / 4)) := by
          rw [heq_pre]
      _ ≤ pairMeasure μ g hmeas unitCube01 := measure_mono hshift
      _ < ⊤ := lt_of_le_of_lt hle_uc (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  exact addLeftInvariant_eq_smul_volume_of_ball_lt_top _ (by norm_num : (0 : ℝ) < 1 / 4) hball_lt

/-! ## Section 4: Dyadic Cubes, `isolatedCountInBall`, Measurable Selector, and Lattice Data -/

/-- Dyadic half-open cube `∏ i, [z_i / 2^k, (z_i + 1) / 2^k)` in `E4`. -/
private def dyadicCube (k : ℕ) (z : Fin 4 → ℤ) : Set E4 :=
  {x : E4 | ∀ i : Fin 4, (z i : ℝ) / (2 : ℝ) ^ k ≤ x i ∧ x i < ((z i : ℝ) + 1) / (2 : ℝ) ^ k}

private lemma measurableSet_dyadicCube (k : ℕ) (z : Fin 4 → ℤ) : MeasurableSet (dyadicCube k z) := by
  have heq : dyadicCube k z = ⋂ i : Fin 4,
      (fun x : E4 => x i) ⁻¹' Set.Ico ((z i : ℝ) / (2 : ℝ) ^ k) (((z i : ℝ) + 1) / (2 : ℝ) ^ k) := by
    ext x; simp [dyadicCube]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable

/-- Unique dyadic cube index of `x` at scale `2^{-k}`. -/
private noncomputable def dyadicIdx (k : ℕ) (x : E4) : Fin 4 → ℤ :=
  fun i => Int.floor (x i * (2 : ℝ) ^ k)

private lemma mem_dyadicCube_iff (k : ℕ) (z : Fin 4 → ℤ) (x : E4) :
    x ∈ dyadicCube k z ↔ dyadicIdx k x = z := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  constructor
  · intro hx
    funext i
    have h1 := (hx i).1
    have h2 := (hx i).2
    rw [div_le_iff₀ h2pos] at h1
    rw [lt_div_iff₀ h2pos] at h2
    exact Int.floor_eq_iff.mpr ⟨h1, h2⟩
  · rintro rfl i
    have h1 : (Int.floor (x i * (2 : ℝ) ^ k) : ℝ) ≤ x i * (2 : ℝ) ^ k := Int.floor_le _
    have h2 : x i * (2 : ℝ) ^ k < (Int.floor (x i * (2 : ℝ) ^ k) : ℝ) + 1 := Int.lt_floor_add_one _
    exact ⟨(div_le_iff₀ h2pos).mpr h1, (lt_div_iff₀ h2pos).mpr h2⟩

private lemma norm_sub_le_of_mem_dyadicCube {k : ℕ} {z : Fin 4 → ℤ} {x y : E4}
    (hx : x ∈ dyadicCube k z) (hy : y ∈ dyadicCube k z) :
    ‖x - y‖ ≤ 2 / (2 : ℝ) ^ k := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsq : ‖x - y‖ ^ 2 ≤ (2 / (2 : ℝ) ^ k) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin 4, ‖(x - y) i‖ ^ 2 ≤ (1 / (2 : ℝ) ^ k) ^ 2 := fun i => by
      have hx1 := (hx i).1; have hx2 := (hx i).2
      have hy1 := (hy i).1; have hy2 := (hy i).2
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hdiff : |(x i - y i)| ≤ 1 / (2 : ℝ) ^ k := by
        rw [abs_le]
        constructor <;> linarith [show ((z i : ℝ) + 1) / (2 : ℝ) ^ k - (z i : ℝ) / (2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k by ring]
      nlinarith [sq_abs (x i - y i), abs_nonneg (x i - y i)]
    calc ∑ i : Fin 4, ‖(x - y) i‖ ^ 2
        ≤ ∑ _i : Fin 4, (1 / (2 : ℝ) ^ k) ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
      _ = (2 / (2 : ℝ) ^ k) ^ 2 := by simp; ring
  nlinarith [norm_nonneg (x - y), div_nonneg (by norm_num : (0 : ℝ) ≤ 2) h2pos.le]

/-- Open ball indicator `1_{B(0, r)}` as a function `E4 → ℝ≥0∞`. -/
private noncomputable def openBallInd (r : ℝ) : E4 → ℝ≥0∞ :=
  (Metric.ball (0 : E4) r).indicator (fun _ => (1 : ℝ≥0∞))

private lemma openBallInd_eq_iSup_ballApprox (r : ℝ) (z : E4) :
    openBallInd r z = ⨆ m : ℕ, ENNReal.ofReal (ballApprox r m z) := by
  apply le_antisymm
  · by_cases hz : z ∈ Metric.ball (0 : E4) r
    · rw [openBallInd, Set.indicator_of_mem hz]
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hpos : 0 < r - ‖z‖ := by linarith
      let m : ℕ := Nat.ceil (1 / (r - ‖z‖))
      refine le_trans ?_ (le_iSup (fun k => ENNReal.ofReal (ballApprox r k z)) m)
      have hge1 : 1 ≤ ((m : ℝ) + 1) * (r - ‖z‖) := by
        have h1 : 1 / (r - ‖z‖) ≤ (m : ℝ) := Nat.le_ceil _
        have h2 : 1 ≤ (m : ℝ) * (r - ‖z‖) := (div_le_iff₀ hpos).mp h1
        nlinarith
      have hb1 : ballApprox r m z = 1 := by
        unfold ballApprox; rw [min_eq_left hge1, max_eq_right zero_le_one]
      rw [hb1, ENNReal.ofReal_one]
    · rw [openBallInd, Set.indicator_of_notMem hz]; positivity
  · refine iSup_le fun m => ?_
    by_cases hz : z ∈ Metric.ball (0 : E4) r
    · rw [openBallInd, Set.indicator_of_mem hz]
      simpa using ENNReal.ofReal_le_ofReal (ballApprox_le_one r m z)
    · rw [openBallInd, Set.indicator_of_notMem hz]
      rw [Metric.mem_ball, dist_zero_right] at hz
      push Not at hz
      rw [ballApprox_zero_of_ge m hz, ENNReal.ofReal_zero]

private lemma measurable_pairCountInSet_openBallInd (r : ℝ) {s : Set E4} (hs : MeasurableSet s) :
    Measurable (fun X : CountingConfig => pairCountInSet X s (openBallInd r)) :=
  measurable_pairCountInSet_of_iSup_Cc (f := ballApproxCc r)
    (fun m z => ballApprox_nonneg r m z) (fun z => ballApprox_mono r z)
    (openBallInd_eq_iSup_ballApprox r) hs

/-- `X ↦ (isolatedCountInBall X R' : ℝ)` is Borel measurable for every `R' : ℝ`. -/
private lemma measurable_isolatedCountInBall (R' : ℝ) :
    Measurable (fun X : CountingConfig => (isolatedCountInBall X R' : ℝ)) := by
  classical
  let box (k : ℕ) : Finset (Fin 4 → ℤ) := intBox4 (Nat.ceil (max R' 0 * (2 : ℝ) ^ k) + 1)
  let approx (k : ℕ) (X : CountingConfig) : ℝ :=
    ∑ z ∈ box k,
      if countInSet X (dyadicCube k z ∩ Metric.ball (0 : E4) R') = 1 ∧
        pairCountInSet X (dyadicCube k z ∩ Metric.ball (0 : E4) R') (openBallInd (85 / 100)) = 0
      then (1 : ℝ) else 0
  have hmeas_approx : ∀ k : ℕ, Measurable (approx k) := fun k => by
    refine Finset.measurable_sum _ fun z _ => ?_
    have hset : MeasurableSet {X : CountingConfig |
        countInSet X (dyadicCube k z ∩ Metric.ball (0 : E4) R') = 1 ∧
        pairCountInSet X (dyadicCube k z ∩ Metric.ball (0 : E4) R') (openBallInd (85 / 100)) = 0} := by
      have hm1 : MeasurableSet (dyadicCube k z ∩ Metric.ball (0 : E4) R') :=
        (measurableSet_dyadicCube k z).inter Metric.isOpen_ball.measurableSet
      exact ((measurable_countInSet hm1) (measurableSet_singleton 1)).inter
        ((measurable_pairCountInSet_openBallInd (85 / 100) hm1) (measurableSet_singleton 0))
    exact measurable_const.ite hset measurable_const
  refine measurable_of_tendsto_metrizable hmeas_approx (tendsto_pi_nhds.mpr fun X => ?_)
  -- For large k, every support point of `X ∩ B_{R'}` is isolated in its own dyadic cube
  set S : Finset E4 := (X.locallyFinite R').toFinset
  let pairs : Finset (E4 × E4) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
  let k₀ : ℕ :=
    if h : pairs.Nonempty then
      Nat.ceil (4 / pairs.inf' h (fun p => ‖p.1 - p.2‖)) + 1
    else 0
  refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk => ?_
  have h2k_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / (2 : ℝ) ^ k < ‖x - y‖ := by
    intro x hx y hy hxy
    have hmem : (x, y) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
    have hne : pairs.Nonempty := ⟨(x, y), hmem⟩
    have hinf_pos : 0 < pairs.inf' hne (fun p => ‖p.1 - p.2‖) := by
      rw [Finset.lt_inf'_iff]; intro p hp
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
    have hinf_le : pairs.inf' hne (fun p => ‖p.1 - p.2‖) ≤ ‖x - y‖ :=
      Finset.inf'_le (f := fun p : E4 × E4 => ‖p.1 - p.2‖) hmem
    have hk_ge : (Nat.ceil (4 / pairs.inf' hne (fun p => ‖p.1 - p.2‖)) : ℝ) + 1 ≤ (k : ℝ) := by
      have hk0 : k₀ = Nat.ceil (4 / pairs.inf' hne (fun p => ‖p.1 - p.2‖)) + 1 := by
        dsimp only [k₀]; simp [hne]
      rw [hk0] at hk; exact_mod_cast hk
    have hpow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    have h4 : 4 / pairs.inf' hne (fun p => ‖p.1 - p.2‖) < (2 : ℝ) ^ k :=
      lt_of_le_of_lt (le_trans (Nat.le_ceil _) (by linarith)) hpow
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hmul : 4 < (2 : ℝ) ^ k * pairs.inf' hne (fun p => ‖p.1 - p.2‖) := (div_lt_iff₀ hinf_pos).mp h4
    rw [div_lt_iff₀ h2pos]
    nlinarith
  have hmaps : ∀ x ∈ S, dyadicIdx k x ∈ box k := by
    intro x hx
    have hxball : ‖x‖ < R' := by simpa [Metric.mem_ball, dist_zero_right] using ((Set.Finite.mem_toFinset _).mp hx).1
    have hR'_pos : 0 < R' := lt_of_le_of_lt (norm_nonneg x) hxball
    unfold box intBox4
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hxi : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hmul : |x i * (2 : ℝ) ^ k| < max R' 0 * (2 : ℝ) ^ k := by
      rw [abs_mul, abs_of_pos h2pos]
      have : |x i| < max R' 0 := lt_of_le_of_lt hxi (lt_of_lt_of_le hxball (le_max_left _ _))
      exact mul_lt_mul_of_pos_right this h2pos
    have hceil : max R' 0 * (2 : ℝ) ^ k ≤ (Nat.ceil (max R' 0 * (2 : ℝ) ^ k) : ℝ) := Nat.le_ceil _
    constructor
    · apply Int.le_floor.mpr
      push_cast
      linarith [(abs_lt.mp hmul).1]
    · apply le_of_lt
      apply Int.floor_lt.mpr
      push_cast
      linarith [(abs_lt.mp hmul).2]
  have hinj : ∀ x ∈ S, ∀ y ∈ S, dyadicIdx k x = dyadicIdx k y → x = y := by
    intro x hx y hy heq
    by_contra hne
    have h1 := h2k_sep x hx y hy hne
    have h2 := norm_sub_le_of_mem_dyadicCube ((mem_dyadicCube_iff k _ x).mpr rfl)
      ((mem_dyadicCube_iff k _ y).mpr heq.symm)
    linarith
  have hsingle_cube : ∀ x ∈ S,
      countInSet X (dyadicCube k (dyadicIdx k x) ∩ Metric.ball (0 : E4) R') = (X.mult x : ℝ≥0∞) ∧
      pairCountInSet X (dyadicCube k (dyadicIdx k x) ∩ Metric.ball (0 : E4) R') (openBallInd (85 / 100)) =
        (X.mult x : ℝ≥0∞) * otherSum (openBallInd (85 / 100)) X x := by
    intro x hx
    have hx_mem : x ∈ dyadicCube k (dyadicIdx k x) ∩ Metric.ball (0 : E4) R' :=
      ⟨(mem_dyadicCube_iff k _ x).mpr rfl, ((Set.Finite.mem_toFinset _).mp hx).1⟩
    constructor
    · unfold countInSet
      rw [tsum_eq_single x]
      · rw [Set.indicator_of_mem hx_mem]
      · intro y hyx
        by_cases hmem : y ∈ dyadicCube k (dyadicIdx k x) ∩ Metric.ball (0 : E4) R'
        · rw [Set.indicator_of_mem hmem]
          by_cases hmy : X.mult y = 0
          · simp [hmy]
          · have hyS : y ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨hmem.2, hmy⟩
            exact absurd (hinj y hyS x hx ((mem_dyadicCube_iff k _ y).mp hmem.1)) hyx
        · rw [Set.indicator_of_notMem hmem]
    · unfold pairCountInSet
      rw [tsum_eq_single x]
      · rw [Set.indicator_of_mem hx_mem]
      · intro y hyx
        by_cases hmem : y ∈ dyadicCube k (dyadicIdx k x) ∩ Metric.ball (0 : E4) R'
        · rw [Set.indicator_of_mem hmem]
          by_cases hmy : X.mult y = 0
          · simp [hmy]
          · have hyS : y ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨hmem.2, hmy⟩
            exact absurd (hinj y hyS x hx ((mem_dyadicCube_iff k _ y).mp hmem.1)) hyx
        · rw [Set.indicator_of_notMem hmem]
  have hiso_iff : ∀ x ∈ S,
      (countInSet X (dyadicCube k (dyadicIdx k x) ∩ Metric.ball (0 : E4) R') = 1 ∧
        pairCountInSet X (dyadicCube k (dyadicIdx k x) ∩ Metric.ball (0 : E4) R') (openBallInd (85 / 100)) = 0) ↔
      (X.mult x = 1 ∧ ∀ y : E4, y ≠ x → X.mult y ≠ 0 → (85 / 100 : ℝ) ≤ ‖y - x‖) := by
    intro x hx
    rw [(hsingle_cube x hx).1, (hsingle_cube x hx).2]
    constructor
    · rintro ⟨h1, h0⟩
      have hm1 : X.mult x = 1 := by exact_mod_cast h1
      refine ⟨hm1, fun y hyx hmy => ?_⟩
      rw [hm1, Nat.cast_one, one_mul] at h0
      unfold otherSum at h0
      have htsum0 : (∑' z : E4, if z ≠ x then (X.mult z : ℝ≥0∞) * openBallInd (85 / 100) (z - x) else 0) = 0 :=
        (add_eq_zero.mp h0).2
      have hy0 := tsum_eq_zero_iff.mp htsum0 y
      simp only [hyx, ne_eq, not_false_eq_true, ↓reduceIte] at hy0
      rcases mul_eq_zero.mp hy0 with hmy0 | hind0
      · exact absurd (by exact_mod_cast hmy0) hmy
      · by_contra hlt; push Not at hlt
        have hmem : y - x ∈ Metric.ball (0 : E4) (85 / 100) := by
          rw [Metric.mem_ball, dist_zero_right]; exact hlt
        unfold openBallInd at hind0
        rw [Set.indicator_of_mem hmem] at hind0
        exact one_ne_zero hind0
    · rintro ⟨hm1, hsep⟩
      refine ⟨by simp [hm1], ?_⟩
      rw [hm1, Nat.cast_one, one_mul]
      unfold otherSum
      rw [hm1]
      simp only [tsub_self, Nat.cast_zero, zero_mul, zero_add]
      refine tsum_eq_zero_iff.mpr fun y => ?_
      by_cases hyx : y = x
      · simp [hyx]
      · simp only [hyx, ne_eq, not_false_eq_true, ↓reduceIte]
        by_cases hmy : X.mult y = 0
        · simp [hmy]
        · have hge := hsep y hyx hmy
          have hnmem : y - x ∉ Metric.ball (0 : E4) (85 / 100) := by
            rw [Metric.mem_ball, dist_zero_right]; linarith
          unfold openBallInd
          rw [Set.indicator_of_notMem hnmem, mul_zero]
  -- Now compare `approx k X` with `isolatedCountInBall X R'`
  dsimp only [approx]
  unfold isolatedCountInBall
  rw [Finset.card_filter, Nat.cast_sum]
  have hzero_outside : ∀ z ∈ box k, z ∉ S.image (dyadicIdx k) →
      (if countInSet X (dyadicCube k z ∩ Metric.ball (0 : E4) R') = 1 ∧
        pairCountInSet X (dyadicCube k z ∩ Metric.ball (0 : E4) R') (openBallInd (85 / 100)) = 0
      then (1 : ℝ) else 0) = 0 := by
    intro z _ hz_not
    have hcnt0 : countInSet X (dyadicCube k z ∩ Metric.ball (0 : E4) R') = 0 := by
      unfold countInSet
      refine tsum_eq_zero_iff.mpr fun x => ?_
      by_cases hx : x ∈ dyadicCube k z ∩ Metric.ball (0 : E4) R'
      · rw [Set.indicator_of_mem hx]
        by_cases hm : X.mult x = 0
        · simp [hm]
        · exfalso
          apply hz_not
          refine Finset.mem_image.mpr ⟨x, (Set.Finite.mem_toFinset _).mpr ⟨hx.2, hm⟩,
            (mem_dyadicCube_iff k z x).mp hx.1⟩
      · rw [Set.indicator_of_notMem hx]
    rw [hcnt0]
    simp
  have hsub_im : S.image (dyadicIdx k) ⊆ box k := by
    intro z hz
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hz
    exact hmaps x hxS
  rw [← Finset.sum_subset hsub_im hzero_outside, Finset.sum_image (fun x hx y hy h => hinj x hx y hy h)]
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases h : X.mult x = 1 ∧ ∀ y : E4, y ≠ x → X.mult y ≠ 0 → (85 / 100 : ℝ) ≤ ‖y - x‖
  · have h' := (hiso_iff x hx).mpr h
    rw [ite_eq_left_iff.mpr (fun hn => absurd h' hn), ite_eq_left_iff.mpr (fun hn => absurd h hn), Nat.cast_one]
  · have h' : ¬ (countInSet X (dyadicCube k (dyadicIdx k x) ∩ Metric.ball (0 : E4) R') = 1 ∧
        pairCountInSet X (dyadicCube k (dyadicIdx k x) ∩ Metric.ball (0 : E4) R') (openBallInd (85 / 100)) = 0) :=
      fun hc => h ((hiso_iff x hx).mp hc)
    rw [ite_eq_right_iff.mpr (fun hc => absurd hc h'), ite_eq_right_iff.mpr (fun hc => absurd hc h), Nat.cast_zero]

/-- Joint measurability of `(X, x) ↦ (X.mult x : ℝ)` on `CountingConfig × E4`. -/
private lemma measurable_mult_uncurry :
    Measurable (fun p : CountingConfig × E4 => (p.1.mult p.2 : ℝ)) := by
  let approx (m : ℕ) (p : CountingConfig × E4) : ℝ :=
    p.1.pairTest (fun y => max 0 (1 - ((m : ℝ) + 1) * ‖y - p.2‖))
  have hcont : ∀ m : ℕ, Continuous (approx m) := by
    intro m
    rw [continuous_iff_seqContinuous]
    intro pseq p hp
    have hX : Tendsto (fun k => (pseq k).1) atTop (nhds p.1) := continuous_fst.continuousAt.tendsto.comp hp
    have hx : Tendsto (fun k => (pseq k).2) atTop (nhds p.2) := continuous_snd.continuousAt.tendsto.comp hp
    let R : ℕ := Nat.ceil ‖p.2‖ + 2
    let t_fn (c y : E4) : ℝ := max 0 (1 - ((m : ℝ) + 1) * ‖y - c‖)
    have ht_cont : ∀ c, Continuous (t_fn c) := fun c =>
      continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const).norm))
    have ht_supp : ∀ c, HasCompactSupport (t_fn c) := fun c => by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c 1) ?_
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm]
      by_contra hgt; push Not at hgt; apply hy
      dsimp only [t_fn]
      have : 1 - ((m : ℝ) + 1) * ‖y - c‖ ≤ 0 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        nlinarith
      rw [max_eq_left this]
    let tCc (c : E4) : CcE4 := ⟨t_fn c, ht_cont c, ht_supp c⟩
    have hlim1 : Tendsto (fun k => (pseq k).1.pairTest (t_fn p.2)) atTop (nhds (p.1.pairTest (t_fn p.2))) :=
      (continuous_pairTest (tCc p.2)).continuousAt.tendsto.comp hX
    have hlim_bump : Tendsto (fun k => (pseq k).1.pairTest (bumpCutoff R)) atTop
        (nhds (p.1.pairTest (bumpCutoff R))) :=
      (continuous_pairTest (bumpCutoffCc R)).continuousAt.tendsto.comp hX
    have hdiff0 : Tendsto (fun k => approx m (pseq k) - (pseq k).1.pairTest (t_fn p.2)) atTop (nhds 0) := by
      have hbound : ∀ᶠ k in atTop,
          |approx m (pseq k) - (pseq k).1.pairTest (t_fn p.2)| ≤
            ((m : ℝ) + 1) * ‖(pseq k).2 - p.2‖ * (pseq k).1.pairTest (bumpCutoff R) := by
        have hclose := Metric.tendsto_nhds.mp hx 1 zero_lt_one
        filter_upwards [hclose] with k hk
        rw [dist_eq_norm] at hk
        change |(pseq k).1.pairTest (tCc (pseq k).2).1 - (pseq k).1.pairTest (tCc p.2).1| ≤ _
        rw [← pairTest_sub (pseq k).1 (tCc (pseq k).2) (tCc p.2)]
        have hpt : ∀ y : E4,
            |(tCc (pseq k).2).1 y - (tCc p.2).1 y| ≤ ((m : ℝ) + 1) * ‖(pseq k).2 - p.2‖ * bumpCutoff R y := by
          intro y
          by_cases hy : ‖y‖ ≤ (R : ℝ)
          · rw [bumpCutoff_eq_one hy, mul_one]
            change |max 0 (1 - ((m : ℝ) + 1) * ‖y - (pseq k).2‖) -
              max 0 (1 - ((m : ℝ) + 1) * ‖y - p.2‖)| ≤ _
            have hlip : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
              rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
              · rw [max_eq_right ha, max_eq_right hb]
              · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
                linarith [le_abs_self (a - b)]
              · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
                linarith [neg_abs_le (a - b)]
              · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
                exact abs_nonneg _
            refine le_trans (hlip _ _) ?_
            have hsub : (1 - ((m : ℝ) + 1) * ‖y - (pseq k).2‖) - (1 - ((m : ℝ) + 1) * ‖y - p.2‖) =
                ((m : ℝ) + 1) * (‖y - p.2‖ - ‖y - (pseq k).2‖) := by ring
            rw [hsub, abs_mul, abs_of_pos (by positivity)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hrev := abs_norm_sub_norm_le (y - p.2) (y - (pseq k).2)
            have heq_sub : (y - p.2) - (y - (pseq k).2) = (pseq k).2 - p.2 := by abel
            rwa [heq_sub] at hrev
          · push Not at hy
            have hy1 : 1 < ‖y - (pseq k).2‖ := by
              have htri : ‖y‖ ≤ ‖y - (pseq k).2‖ + (‖(pseq k).2 - p.2‖ + ‖p.2‖) := by
                calc ‖y‖ = ‖(y - (pseq k).2) + ((pseq k).2 - p.2 + p.2)‖ := by abel_nf
                  _ ≤ ‖y - (pseq k).2‖ + ‖(pseq k).2 - p.2 + p.2‖ := norm_add_le _ _
                  _ ≤ _ := add_le_add_right (norm_add_le _ _) _
              have hceil : ‖p.2‖ ≤ (Nat.ceil ‖p.2‖ : ℝ) := Nat.le_ceil _
              dsimp only [R] at hy; push_cast at hy; linarith
            have hy2 : 1 < ‖y - p.2‖ := by
              have htri : ‖y‖ ≤ ‖y - p.2‖ + ‖p.2‖ := by
                calc ‖y‖ = ‖(y - p.2) + p.2‖ := by rw [sub_add_cancel]
                  _ ≤ _ := norm_add_le _ _
              have hceil : ‖p.2‖ ≤ (Nat.ceil ‖p.2‖ : ℝ) := Nat.le_ceil _
              dsimp only [R] at hy; push_cast at hy; linarith
            have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
            have hz1 : (tCc (pseq k).2).1 y = 0 := by
              change max 0 (1 - ((m : ℝ) + 1) * ‖y - (pseq k).2‖) = 0
              rw [max_eq_left (by nlinarith)]
            have hz2 : (tCc p.2).1 y = 0 := by
              change max 0 (1 - ((m : ℝ) + 1) * ‖y - p.2‖) = 0
              rw [max_eq_left (by nlinarith)]
            rw [hz1, hz2, sub_self, abs_zero]
            exact mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) (bumpCutoff_nonneg R y)
        have h1 := abs_pairTest_le_of_le (pseq k).1 (R := (R + 1 : ℝ))
          (fun y hy => by
            have hy1 : 1 < ‖y - (pseq k).2‖ := by
              have htri : ‖y‖ ≤ ‖y - (pseq k).2‖ + (‖(pseq k).2 - p.2‖ + ‖p.2‖) := by
                calc ‖y‖ = ‖(y - (pseq k).2) + ((pseq k).2 - p.2 + p.2)‖ := by abel_nf
                  _ ≤ ‖y - (pseq k).2‖ + ‖(pseq k).2 - p.2 + p.2‖ := norm_add_le _ _
                  _ ≤ _ := add_le_add_right (norm_add_le _ _) _
              have hceil : ‖p.2‖ ≤ (Nat.ceil ‖p.2‖ : ℝ) := Nat.le_ceil _
              dsimp only [R] at hy; push_cast at hy; linarith
            have hy2 : 1 < ‖y - p.2‖ := by
              have htri : ‖y‖ ≤ ‖y - p.2‖ + ‖p.2‖ := by
                calc ‖y‖ = ‖(y - p.2) + p.2‖ := by rw [sub_add_cancel]
                  _ ≤ _ := norm_add_le _ _
              have hceil : ‖p.2‖ ≤ (Nat.ceil ‖p.2‖ : ℝ) := Nat.le_ceil _
              dsimp only [R] at hy; push_cast at hy; linarith
            have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
            have hz1 : (tCc (pseq k).2).1 y = 0 := by
              change max 0 (1 - ((m : ℝ) + 1) * ‖y - (pseq k).2‖) = 0; rw [max_eq_left (by nlinarith)]
            have hz2 : (tCc p.2).1 y = 0 := by
              change max 0 (1 - ((m : ℝ) + 1) * ‖y - p.2‖) = 0; rw [max_eq_left (by nlinarith)]
            simp [hz1, hz2])
          (fun y hy => by simp [bumpCutoff_eq_zero hy.le])
          hpt
        have h2 : (pseq k).1.pairTest (fun y => ((m : ℝ) + 1) * ‖(pseq k).2 - p.2‖ * bumpCutoff R y) =
            ((m : ℝ) + 1) * ‖(pseq k).2 - p.2‖ * (pseq k).1.pairTest (bumpCutoff R) := by
          rw [pairTest_eq_sum_closedBall (pseq k).1 (R := (R + 1 : ℝ)) (fun y hy => by simp [bumpCutoff_eq_zero hy.le]),
            pairTest_eq_sum_closedBall (pseq k).1 (R := (R + 1 : ℝ)) (fun y hy => bumpCutoff_eq_zero hy.le),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        linarith
      have hnorm0 : Tendsto (fun k => ‖(pseq k).2 - p.2‖) atTop (nhds 0) := by
        simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hx
      have hrhs0 : Tendsto (fun k => ((m : ℝ) + 1) * ‖(pseq k).2 - p.2‖ * (pseq k).1.pairTest (bumpCutoff R))
          atTop (nhds 0) := by
        simpa using (tendsto_const_nhds.mul hnorm0).mul hlim_bump
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (hbound.mono fun k hk => by simpa [Real.norm_eq_abs] using hk) hrhs0
    have hadd := hdiff0.add hlim1
    change Tendsto (fun k => approx m (pseq k)) atTop (nhds (p.1.pairTest (t_fn p.2)))
    simpa [sub_add_cancel] using hadd
  refine measurable_of_tendsto_metrizable (fun m => (hcont m).measurable) (tendsto_pi_nhds.mpr fun p => ?_)
  -- Pointwise convergence: eventually `approx m p = (p.1.mult p.2 : ℝ)`
  let S' : Finset E4 := (p.1.finite_ball p.2 1).toFinset.erase p.2
  let m₀ : ℕ := if h : S'.Nonempty then Nat.ceil (1 / S'.inf' h (fun y => ‖y - p.2‖)) + 1 else 0
  refine tendsto_atTop_of_eventually_const (i₀ := m₀) fun m hm => ?_
  dsimp only [approx]
  unfold CountingConfig.pairTest
  rw [tsum_eq_single p.2]
  · simp
  · intro y hyp
    by_cases hmy : p.1.mult y = 0
    · simp [hmy]
    · have hge1 : 1 ≤ ((m : ℝ) + 1) * ‖y - p.2‖ := by
        by_cases hy1 : ‖y - p.2‖ < 1
        · have hyS' : y ∈ S' := Finset.mem_erase.mpr
            ⟨hyp, (Set.Finite.mem_toFinset _).mpr ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hy1), hmy⟩⟩
          have hne : S'.Nonempty := ⟨y, hyS'⟩
          have hinf_pos : 0 < S'.inf' hne (fun z => ‖z - p.2‖) := by
            rw [Finset.lt_inf'_iff]; intro z hz
            exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hz))
          have hinf_le : S'.inf' hne (fun z => ‖z - p.2‖) ≤ ‖y - p.2‖ :=
            Finset.inf'_le (f := fun z : E4 => ‖z - p.2‖) hyS'
          have hm_ge : (Nat.ceil (1 / S'.inf' hne (fun z => ‖z - p.2‖)) : ℝ) ≤ (m : ℝ) := by
            have hm0 : m₀ = Nat.ceil (1 / S'.inf' hne (fun z => ‖z - p.2‖)) + 1 := by
              dsimp only [m₀]; simp [hne]
            rw [hm0] at hm; exact_mod_cast le_trans (Nat.le_succ _) hm
          have h1 : 1 ≤ (m : ℝ) * S'.inf' hne (fun z => ‖z - p.2‖) :=
            (div_le_iff₀ hinf_pos).mp (le_trans (Nat.le_ceil _) hm_ge)
          nlinarith
        · push Not at hy1
          have : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          nlinarith
      dsimp only
      rw [max_eq_left (by linarith), mul_zero]

/-! ### Constructive Borel Measurable Selector `pickSite : CountingConfig → E4` -/

private noncomputable def enumZ4 : ℕ → (Fin 4 → ℤ) :=
  Classical.choose (exists_surjective_nat (Fin 4 → ℤ))

private lemma enumZ4_surjective : Function.Surjective enumZ4 :=
  Classical.choose_spec (exists_surjective_nat (Fin 4 → ℤ))

private noncomputable def initCube (X : CountingConfig) : Fin 4 → ℤ := by
  classical
  exact if h : ∃ m : ℕ, countInSet X (dyadicCube 0 (enumZ4 m)) ≠ 0
    then enumZ4 (Nat.find h) else 0

private lemma measurable_initCube : Measurable initCube := by
  classical
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun z _ => ?_
  have hmeas_m : ∀ m : ℕ, MeasurableSet {X : CountingConfig | countInSet X (dyadicCube 0 (enumZ4 m)) ≠ 0} :=
    fun m => ((measurable_countInSet (measurableSet_dyadicCube 0 (enumZ4 m))) (measurableSet_singleton 0)).compl
  have hfirst : ∀ m : ℕ, MeasurableSet
      {X : CountingConfig | countInSet X (dyadicCube 0 (enumZ4 m)) ≠ 0 ∧
        ∀ j < m, countInSet X (dyadicCube 0 (enumZ4 j)) = 0} := fun m => by
    have heq : {X : CountingConfig | countInSet X (dyadicCube 0 (enumZ4 m)) ≠ 0 ∧
        ∀ j < m, countInSet X (dyadicCube 0 (enumZ4 j)) = 0} =
        {X | countInSet X (dyadicCube 0 (enumZ4 m)) ≠ 0} ∩
          ⋂ j ∈ Finset.range m, {X | countInSet X (dyadicCube 0 (enumZ4 j)) = 0} := by
      ext X; simp [Finset.mem_range]
    rw [heq]
    exact (hmeas_m m).inter (MeasurableSet.biInter (Set.to_countable _) fun j _ =>
      (measurable_countInSet (measurableSet_dyadicCube 0 (enumZ4 j))) (measurableSet_singleton 0))
  have hempty_meas : MeasurableSet {X : CountingConfig | ∀ m : ℕ, countInSet X (dyadicCube 0 (enumZ4 m)) = 0} := by
    have heq : {X : CountingConfig | ∀ m : ℕ, countInSet X (dyadicCube 0 (enumZ4 m)) = 0} =
        ⋂ m : ℕ, {X | countInSet X (dyadicCube 0 (enumZ4 m)) = 0} := by ext X; simp
    rw [heq]
    exact MeasurableSet.iInter fun m =>
      (measurable_countInSet (measurableSet_dyadicCube 0 (enumZ4 m))) (measurableSet_singleton 0)
  have hpre : initCube ⁻¹' {z} =
      (⋃ m ∈ {m : ℕ | enumZ4 m = z},
        {X : CountingConfig | countInSet X (dyadicCube 0 (enumZ4 m)) ≠ 0 ∧
          ∀ j < m, countInSet X (dyadicCube 0 (enumZ4 j)) = 0}) ∪
      (if z = 0 then {X : CountingConfig | ∀ m : ℕ, countInSet X (dyadicCube 0 (enumZ4 m)) = 0} else ∅) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
    unfold initCube
    by_cases hex : ∃ m : ℕ, countInSet X (dyadicCube 0 (enumZ4 m)) ≠ 0
    · simp only [hex, ↓reduceDIte]
      constructor
      · intro hfind
        left
        refine ⟨Nat.find hex, hfind, Nat.find_spec hex, fun j hj => ?_⟩
        by_contra hne
        exact Nat.find_min hex hj hne
      · rintro (⟨m, hm_eq, hm_ne, hm_min⟩ | hzero)
        · have hfeq : Nat.find hex = m := by
            apply le_antisymm
            · exact Nat.find_min' hex hm_ne
            · by_contra hlt; push Not at hlt
              exact Nat.find_spec hex (hm_min (Nat.find hex) hlt)
          rw [hfeq, hm_eq]
        · split_ifs at hzero with hz0
          · obtain ⟨m, hm⟩ := hex; exact absurd (hzero m) hm
          · exact False.elim hzero
    · simp only [hex, ↓reduceDIte]
      have hall0 : ∀ m : ℕ, countInSet X (dyadicCube 0 (enumZ4 m)) = 0 := fun m => by
        by_contra hne; exact hex ⟨m, hne⟩
      constructor
      · intro h0
        right
        have hz0 : z = 0 := h0.symm
        simp [hz0, hall0]
      · rintro (⟨m, _, hm_ne, _⟩ | hzero)
        · exact absurd (hall0 m) hm_ne
        · split_ifs at hzero with hz0
          · exact hz0.symm
          · exact False.elim hzero
  rw [hpre]
  refine (MeasurableSet.biUnion (Set.to_countable _) fun m _ => hfirst m).union ?_
  split_ifs
  · exact hempty_meas
  · exact MeasurableSet.empty

private def childCodeNat (m : ℕ) (i : Fin 4) : ℤ :=
  (((m / 2 ^ i.1) % 2 : ℕ) : ℤ)

private lemma childCodeNat_bounds (m : ℕ) (i : Fin 4) :
    childCodeNat m i = 0 ∨ childCodeNat m i = 1 := by
  unfold childCodeNat
  have h := Nat.mod_two_eq_zero_or_one (m / 2 ^ i.1)
  rcases h with h0 | h1
  · left; simp [h0]
  · right; simp [h1]

private lemma exists_childCodeNat_of_mem_dyadicCube {t : ℕ} {z : Fin 4 → ℤ} {x : E4}
    (hx : x ∈ dyadicCube t z) :
    ∃ m : ℕ, m < 16 ∧ x ∈ dyadicCube (t + 1) (fun i => 2 * z i + childCodeNat m i) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have hbit : ∀ i : Fin 4, ∃ b : ℕ, b < 2 ∧
      ((2 * z i + (b : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ (t + 1) ≤ x i ∧
      x i < (((2 * z i + (b : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ) ^ (t + 1) := by
    intro i
    have h1 := (hx i).1; have h2 := (hx i).2
    by_cases hmid : x i < ((2 * z i + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (t + 1)
    · refine ⟨0, by omega, ?_, by simpa using hmid⟩
      have heq : ((2 * z i + ((0 : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ (t + 1) = (z i : ℝ) / (2 : ℝ) ^ t := by
        push_cast; rw [pow_succ]; ring
      rwa [heq]
    · push Not at hmid
      refine ⟨1, by omega, by simpa using hmid, ?_⟩
      have heq : (((2 * z i + ((1 : ℕ) : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ) ^ (t + 1) = ((z i : ℝ) + 1) / (2 : ℝ) ^ t := by
        push_cast; rw [pow_succ]; ring
      rwa [heq]
  choose b hb_lt hb_lo hb_hi using hbit
  let m : ℕ := b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3
  have hm_lt : m < 16 := by
    have h0 := hb_lt 0; have h1 := hb_lt 1; have h2 := hb_lt 2; have h3 := hb_lt 3
    dsimp only [m]; omega
  refine ⟨m, hm_lt, fun i => ?_⟩
  have hcode : childCodeNat m i = (b i : ℤ) := by
    unfold childCodeNat
    have h0 := hb_lt 0; have h1 := hb_lt 1; have h2 := hb_lt 2; have h3 := hb_lt 3
    have hnat : (m / 2 ^ i.1) % 2 = b i := by
      fin_cases i
      · change (b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3) / 1 % 2 = b 0; omega
      · change (b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3) / 2 % 2 = b 1; omega
      · change (b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3) / 4 % 2 = b 2; omega
      · change (b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3) / 8 % 2 = b 3; omega
    exact_mod_cast hnat
  dsimp only
  rw [hcode]
  exact ⟨by simpa using hb_lo i, by simpa using hb_hi i⟩

private lemma dyadicCube_child_subset (t : ℕ) (z : Fin 4 → ℤ) (m : ℕ) :
    dyadicCube (t + 1) (fun i => 2 * z i + childCodeNat m i) ⊆ dyadicCube t z := by
  intro x hx i
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have h1 : ((2 * z i + childCodeNat m i : ℤ) : ℝ) / (2 : ℝ) ^ (t + 1) ≤ x i := (hx i).1
  have h2 : x i < (((2 * z i + childCodeNat m i : ℤ) : ℝ) + 1) / (2 : ℝ) ^ (t + 1) := (hx i).2
  rcases childCodeNat_bounds m i with h0 | h1c
  · rw [h0] at h1 h2
    have heq1 : ((2 * z i + 0 : ℤ) : ℝ) / (2 : ℝ) ^ (t + 1) = (z i : ℝ) / (2 : ℝ) ^ t := by
      push_cast; rw [pow_succ]; ring
    have heq2 : (((2 * z i + 0 : ℤ) : ℝ) + 1) / (2 : ℝ) ^ (t + 1) ≤ ((z i : ℝ) + 1) / (2 : ℝ) ^ t := by
      push_cast; rw [pow_succ]
      rw [div_le_div_iff₀ (by positivity) h2pos]
      nlinarith
    exact ⟨by linarith, lt_of_lt_of_le h2 heq2⟩
  · rw [h1c] at h1 h2
    have heq1 : (z i : ℝ) / (2 : ℝ) ^ t ≤ ((2 * z i + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (t + 1) := by
      push_cast; rw [pow_succ]
      rw [div_le_div_iff₀ h2pos (by positivity)]
      nlinarith
    have heq2 : (((2 * z i + 1 : ℤ) : ℝ) + 1) / (2 : ℝ) ^ (t + 1) = ((z i : ℝ) + 1) / (2 : ℝ) ^ t := by
      push_cast; rw [pow_succ]; ring
    exact ⟨le_trans heq1 h1, by linarith⟩

private noncomputable def bisectChild (t : ℕ) (z : Fin 4 → ℤ) (X : CountingConfig) : Fin 4 → ℤ := by
  classical
  exact if h : ∃ m : ℕ, m < 16 ∧
      countInSet X (dyadicCube (t + 1) (fun i => 2 * z i + childCodeNat m i)) ≠ 0
    then fun i => 2 * z i + childCodeNat (Nat.find h) i
    else fun i => 2 * z i

private noncomputable def bisectStep : ℕ → CountingConfig → (Fin 4 → ℤ)
  | 0, X => initCube X
  | t + 1, X => bisectChild t (bisectStep t X) X

private lemma measurable_bisectStep (t : ℕ) : Measurable (bisectStep t) := by
  classical
  induction t with
  | zero => exact measurable_initCube
  | succ t ih =>
    intro s _
    rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion (Set.to_countable s) fun w _ => ?_
    -- Split by the value `z = bisectStep t X`
    have hsplit : bisectStep (t + 1) ⁻¹' {w} =
        ⋃ z : Fin 4 → ℤ, (bisectStep t ⁻¹' {z}) ∩ {X : CountingConfig | bisectChild t z X = w} := by
      ext X; simp [bisectStep]
    rw [hsplit]
    refine MeasurableSet.iUnion fun z => (ih (measurableSet_singleton z)).inter ?_
    have hmeas_m : ∀ m : ℕ, MeasurableSet
        {X : CountingConfig | countInSet X (dyadicCube (t + 1) (fun i => 2 * z i + childCodeNat m i)) ≠ 0} :=
      fun m => ((measurable_countInSet (measurableSet_dyadicCube (t + 1) _)) (measurableSet_singleton 0)).compl
    have hfirst : ∀ m : ℕ, MeasurableSet
        {X : CountingConfig | countInSet X (dyadicCube (t + 1) (fun i => 2 * z i + childCodeNat m i)) ≠ 0 ∧
          ∀ j < m, countInSet X (dyadicCube (t + 1) (fun i => 2 * z i + childCodeNat j i)) = 0} := fun m => by
      have heq : {X : CountingConfig | countInSet X (dyadicCube (t + 1) (fun i => 2 * z i + childCodeNat m i)) ≠ 0 ∧
          ∀ j < m, countInSet X (dyadicCube (t + 1) (fun i => 2 * z i + childCodeNat j i)) = 0} =
          {X | countInSet X (dyadicCube (t + 1) (fun i => 2 * z i + childCodeNat m i)) ≠ 0} ∩
            ⋂ j ∈ Finset.range m,
              {X | countInSet X (dyadicCube (t + 1) (fun i => 2 * z i + childCodeNat j i)) = 0} := by
        ext X; simp [Finset.mem_range]
      rw [heq]
      exact (hmeas_m m).inter (MeasurableSet.biInter (Set.to_countable _) fun j _ =>
        (measurable_countInSet (measurableSet_dyadicCube (t + 1) _)) (measurableSet_singleton 0))
    have hnone : MeasurableSet
        {X : CountingConfig | ∀ m < 16,
          countInSet X (dyadicCube (t + 1) (fun i => 2 * z i + childCodeNat m i)) = 0} := by
      have heq : {X : CountingConfig | ∀ m < 16,
          countInSet X (dyadicCube (t + 1) (fun i => 2 * z i + childCodeNat m i)) = 0} =
          ⋂ m ∈ Finset.range 16,
            {X | countInSet X (dyadicCube (t + 1) (fun i => 2 * z i + childCodeNat m i)) = 0} := by
        ext X; simp [Finset.mem_range]
      rw [heq]
      exact MeasurableSet.biInter (Set.to_countable _) fun m _ =>
        (measurable_countInSet (measurableSet_dyadicCube (t + 1) _)) (measurableSet_singleton 0)
    have hchild : {X : CountingConfig | bisectChild t z X = w} =
        (⋃ m ∈ (Finset.range 16).filter (fun m => (fun i => 2 * z i + childCodeNat m i) = w),
          {X : CountingConfig | countInSet X (dyadicCube (t + 1) (fun i => 2 * z i + childCodeNat m i)) ≠ 0 ∧
            ∀ j < m, countInSet X (dyadicCube (t + 1) (fun i => 2 * z i + childCodeNat j i)) = 0}) ∪
        (if (fun i => 2 * z i) = w then
          {X : CountingConfig | ∀ m < 16,
            countInSet X (dyadicCube (t + 1) (fun i => 2 * z i + childCodeNat m i)) = 0} else ∅) := by
      ext X
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
      unfold bisectChild
      by_cases hex : ∃ m : ℕ, m < 16 ∧
          countInSet X (dyadicCube (t + 1) (fun i => 2 * z i + childCodeNat m i)) ≠ 0
      · simp only [hex, ↓reduceDIte]
        constructor
        · intro heqw
          left
          refine ⟨Nat.find hex, ⟨(Nat.find_spec hex).1, heqw⟩, (Nat.find_spec hex).2, fun j hj => ?_⟩
          by_contra hne
          exact Nat.find_min hex hj ⟨lt_trans hj (Nat.find_spec hex).1, hne⟩
        · rintro (⟨m, ⟨hm16, hmw⟩, hmne, hmmin⟩ | hno)
          · have hfeq : Nat.find hex = m := by
              apply le_antisymm
              · exact Nat.find_min' hex ⟨hm16, hmne⟩
              · by_contra hlt; push Not at hlt
                exact (Nat.find_spec hex).2 (hmmin (Nat.find hex) hlt)
            rw [hfeq, hmw]
          · split_ifs at hno with hw0
            · obtain ⟨m, hm16, hmne⟩ := hex; exact absurd (hno m hm16) hmne
            · exact False.elim hno
      · simp only [hex, ↓reduceDIte]
        have hall0 : ∀ m < 16, countInSet X (dyadicCube (t + 1) (fun i => 2 * z i + childCodeNat m i)) = 0 :=
          fun m hm => by by_contra hne; exact hex ⟨m, hm, hne⟩
        constructor
        · intro hw0; right; simp only [hw0, ↓reduceIte]; exact hall0
        · rintro (⟨m, ⟨hm16, _⟩, hmne, _⟩ | hno)
          · exact absurd (hall0 m hm16) hmne
          · split_ifs at hno with hw0
            · exact hw0
            · exact False.elim hno
    rw [hchild]
    refine (MeasurableSet.biUnion (Set.to_countable _) fun m _ => hfirst m).union ?_
    split_ifs
    · exact hnone
    · exact MeasurableSet.empty

private noncomputable def bisectCorner (t : ℕ) (X : CountingConfig) : E4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm fun i => (bisectStep t X i : ℝ) / (2 : ℝ) ^ t

private lemma measurable_bisectCorner (t : ℕ) : Measurable (bisectCorner t) := by
  have h1 : Measurable (fun z : Fin 4 → ℤ =>
      (EuclideanSpace.equiv (Fin 4) ℝ).symm fun i => (z i : ℝ) / (2 : ℝ) ^ t) :=
    Measurable.of_discrete
  exact h1.comp (measurable_bisectStep t)

/-- Constructive Borel measurable site selector: returns a support point of `X` if `X` is nonempty,
and `0` if `X` is empty. -/
private noncomputable def pickSite (X : CountingConfig) : E4 :=
  limUnder atTop (fun t => bisectCorner t X)

private lemma tendsto_bisectCorner_of_empty {X : CountingConfig} (hemp : ∀ x : E4, X.mult x = 0) :
    Tendsto (fun t => bisectCorner t X) atTop (nhds (0 : E4)) := by
  have hcnt0 : ∀ s : Set E4, countInSet X s = 0 := fun s => by
    unfold countInSet
    refine tsum_eq_zero_iff.mpr fun x => ?_
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, hemp x, Nat.cast_zero]
    · rw [Set.indicator_of_notMem hx]
  have hstep0 : ∀ t : ℕ, bisectStep t X = 0 := by
    intro t
    induction t with
    | zero =>
      unfold bisectStep initCube
      have hno : ¬ ∃ m : ℕ, countInSet X (dyadicCube 0 (enumZ4 m)) ≠ 0 := by
        rintro ⟨m, hm⟩; exact hm (hcnt0 _)
      simp [hno]
    | succ t ih =>
      change bisectChild t (bisectStep t X) X = 0
      rw [ih]
      unfold bisectChild
      have hno : ¬ ∃ m : ℕ, m < 16 ∧
          countInSet X (dyadicCube (t + 1) (fun i => 2 * (0 : Fin 4 → ℤ) i + childCodeNat m i)) ≠ 0 := by
        rintro ⟨m, _, hm⟩; exact hm (hcnt0 _)
      simp only [hno, ↓reduceDIte]
      funext i; simp
  have hzero : ∀ t : ℕ, bisectCorner t X = 0 := fun t => by
    ext i; simp [bisectCorner, hstep0 t]
  exact tendsto_const_nhds.congr fun t => (hzero t).symm

private lemma exists_support_tendsto_bisectCorner {X : CountingConfig}
    (hne : ∃ x : E4, X.mult x ≠ 0) :
    ∃ x₀ : E4, X.mult x₀ ≠ 0 ∧ Tendsto (fun t => bisectCorner t X) atTop (nhds x₀) := by
  classical
  have hne_step : ∀ t : ℕ, countInSet X (dyadicCube t (bisectStep t X)) ≠ 0 := by
    intro t
    induction t with
    | zero =>
      obtain ⟨x, hx⟩ := hne
      obtain ⟨m, hm⟩ := enumZ4_surjective (dyadicIdx 0 x)
      have hex : ∃ m' : ℕ, countInSet X (dyadicCube 0 (enumZ4 m')) ≠ 0 := by
        refine ⟨m, ?_⟩
        intro h0
        have hx0 := tsum_eq_zero_iff.mp h0 x
        have hxmem : x ∈ dyadicCube 0 (enumZ4 m) := (mem_dyadicCube_iff 0 _ x).mpr hm.symm
        rw [Set.indicator_of_mem hxmem] at hx0
        exact hx (by exact_mod_cast hx0)
      unfold bisectStep initCube
      simp only [hex, ↓reduceDIte]
      exact Nat.find_spec hex
    | succ t ih =>
      have hex_pt : ∃ x : E4, x ∈ dyadicCube t (bisectStep t X) ∧ X.mult x ≠ 0 := by
        by_contra hall; push Not at hall
        apply ih
        unfold countInSet
        refine tsum_eq_zero_iff.mpr fun x => ?_
        by_cases hx : x ∈ dyadicCube t (bisectStep t X)
        · rw [Set.indicator_of_mem hx, hall x hx, Nat.cast_zero]
        · rw [Set.indicator_of_notMem hx]
      obtain ⟨x, hxmem, hxm⟩ := hex_pt
      obtain ⟨m, hm16, hxm_child⟩ := exists_childCodeNat_of_mem_dyadicCube hxmem
      have hex : ∃ m' : ℕ, m' < 16 ∧
          countInSet X (dyadicCube (t + 1) (fun i => 2 * bisectStep t X i + childCodeNat m' i)) ≠ 0 := by
        refine ⟨m, hm16, fun h0 => ?_⟩
        have hx0 := tsum_eq_zero_iff.mp h0 x
        rw [Set.indicator_of_mem hxm_child] at hx0
        exact hxm (by exact_mod_cast hx0)
      unfold bisectStep bisectChild
      simp only [hex, ↓reduceDIte]
      exact (Nat.find_spec hex).2
  have hnest : ∀ t : ℕ, dyadicCube (t + 1) (bisectStep (t + 1) X) ⊆ dyadicCube t (bisectStep t X) := by
    intro t
    have hex_pt : ∃ x : E4, x ∈ dyadicCube t (bisectStep t X) ∧ X.mult x ≠ 0 := by
      by_contra hall; push Not at hall
      apply hne_step t
      unfold countInSet
      refine tsum_eq_zero_iff.mpr fun x => ?_
      by_cases hx : x ∈ dyadicCube t (bisectStep t X)
      · rw [Set.indicator_of_mem hx, hall x hx, Nat.cast_zero]
      · rw [Set.indicator_of_notMem hx]
    obtain ⟨x, hxmem, hxm⟩ := hex_pt
    obtain ⟨m, hm16, hxm_child⟩ := exists_childCodeNat_of_mem_dyadicCube hxmem
    have hex : ∃ m' : ℕ, m' < 16 ∧
        countInSet X (dyadicCube (t + 1) (fun i => 2 * bisectStep t X i + childCodeNat m' i)) ≠ 0 := by
      refine ⟨m, hm16, fun h0 => ?_⟩
      have hx0 := tsum_eq_zero_iff.mp h0 x
      rw [Set.indicator_of_mem hxm_child] at hx0
      exact hxm (by exact_mod_cast hx0)
    change dyadicCube (t + 1) (bisectChild t (bisectStep t X) X) ⊆ dyadicCube t (bisectStep t X)
    unfold bisectChild
    simp only [hex, ↓reduceDIte]
    exact dyadicCube_child_subset t (bisectStep t X) (Nat.find hex)
  have hnest_le : ∀ {s t : ℕ}, s ≤ t → dyadicCube t (bisectStep t X) ⊆ dyadicCube s (bisectStep s X) := by
    intro s t hst
    induction hst with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact (hnest _).trans ih
  -- Initial cube `dyadicCube 0 (initCube X)` is bounded, so `S₀ := X.support ∩ dyadicCube 0 (initCube X)` is finite
  have hsub_ball : dyadicCube 0 (bisectStep 0 X) ⊆
      Metric.ball (0 : E4) (‖bisectCorner 0 X‖ + 3) := fun x hx => by
    rw [Metric.mem_ball, dist_zero_right]
    have hc_mem : bisectCorner 0 X ∈ dyadicCube 0 (bisectStep 0 X) := fun i => by
      change (bisectStep 0 X i : ℝ) / (2 : ℝ) ^ 0 ≤ (bisectStep 0 X i : ℝ) / (2 : ℝ) ^ 0 ∧
        (bisectStep 0 X i : ℝ) / (2 : ℝ) ^ 0 < ((bisectStep 0 X i : ℝ) + 1) / (2 : ℝ) ^ 0
      simp
    have hd := norm_sub_le_of_mem_dyadicCube hx hc_mem
    have htri : ‖x‖ ≤ ‖x - bisectCorner 0 X‖ + ‖bisectCorner 0 X‖ := by
      calc ‖x‖ = ‖(x - bisectCorner 0 X) + bisectCorner 0 X‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    simp at hd
    linarith
  have hfin0 : ({x : E4 | x ∈ dyadicCube 0 (bisectStep 0 X) ∧ X.mult x ≠ 0}).Finite :=
    (X.locallyFinite (‖bisectCorner 0 X‖ + 3)).subset fun x hx => ⟨hsub_ball hx.1, hx.2⟩
  set S₀ : Finset E4 := hfin0.toFinset
  -- Pick `t₀` large enough that `2 / 2^t₀ < min dist` in `S₀`
  let pairs : Finset (E4 × E4) := (S₀ ×ˢ S₀).filter fun p => p.1 ≠ p.2
  let t₀ : ℕ :=
    if h : pairs.Nonempty then Nat.ceil (4 / pairs.inf' h (fun p => ‖p.1 - p.2‖)) + 1 else 0
  have hpt_t0 : ∃ x₀ : E4, x₀ ∈ dyadicCube t₀ (bisectStep t₀ X) ∧ X.mult x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne_step t₀
    unfold countInSet
    refine tsum_eq_zero_iff.mpr fun x => ?_
    by_cases hx : x ∈ dyadicCube t₀ (bisectStep t₀ X)
    · rw [Set.indicator_of_mem hx, hall x hx, Nat.cast_zero]
    · rw [Set.indicator_of_notMem hx]
  obtain ⟨x₀, hx₀_mem, hx₀_mult⟩ := hpt_t0
  have hx₀_S₀ : x₀ ∈ S₀ := (Set.Finite.mem_toFinset _).mpr ⟨hnest_le (Nat.zero_le t₀) hx₀_mem, hx₀_mult⟩
  -- For EVERY `t ≥ t₀`, `x₀` is the UNIQUE support point of `X` in `dyadicCube t (bisectStep t X)`
  have hx₀_unique : ∀ t ≥ t₀, x₀ ∈ dyadicCube t (bisectStep t X) := by
    intro t ht
    have hpt_t : ∃ y : E4, y ∈ dyadicCube t (bisectStep t X) ∧ X.mult y ≠ 0 := by
      by_contra hall; push Not at hall
      apply hne_step t
      unfold countInSet
      refine tsum_eq_zero_iff.mpr fun y => ?_
      by_cases hy : y ∈ dyadicCube t (bisectStep t X)
      · rw [Set.indicator_of_mem hy, hall y hy, Nat.cast_zero]
      · rw [Set.indicator_of_notMem hy]
    obtain ⟨y, hy_mem, hy_mult⟩ := hpt_t
    have hy_t0 : y ∈ dyadicCube t₀ (bisectStep t₀ X) := hnest_le ht hy_mem
    have hy_S₀ : y ∈ S₀ := (Set.Finite.mem_toFinset _).mpr ⟨hnest_le (Nat.zero_le t₀) hy_t0, hy_mult⟩
    have hy_eq : y = x₀ := by
      by_contra hne_yx
      have hmem : (y, x₀) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy_S₀, hx₀_S₀⟩, hne_yx⟩
      have hne_p : pairs.Nonempty := ⟨(y, x₀), hmem⟩
      have hinf_pos : 0 < pairs.inf' hne_p (fun p => ‖p.1 - p.2‖) := by
        rw [Finset.lt_inf'_iff]; intro p hp
        exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
      have hinf_le : pairs.inf' hne_p (fun p => ‖p.1 - p.2‖) ≤ ‖y - x₀‖ :=
        Finset.inf'_le (f := fun p : E4 × E4 => ‖p.1 - p.2‖) hmem
      have ht0_eq : t₀ = Nat.ceil (4 / pairs.inf' hne_p (fun p => ‖p.1 - p.2‖)) + 1 := by
        dsimp only [t₀]; simp [hne_p]
      have hpow : (t₀ : ℝ) < (2 : ℝ) ^ t₀ := by exact_mod_cast Nat.lt_two_pow_self (n := t₀)
      have h4 : 4 / pairs.inf' hne_p (fun p => ‖p.1 - p.2‖) < (2 : ℝ) ^ t₀ := by
        have h1 : 4 / pairs.inf' hne_p (fun p => ‖p.1 - p.2‖) ≤ (t₀ : ℝ) := by
          rw [ht0_eq]; push_cast; linarith [Nat.le_ceil (4 / pairs.inf' hne_p (fun p => ‖p.1 - p.2‖))]
        exact lt_of_le_of_lt h1 hpow
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ t₀ := by positivity
      have hmul : 4 < (2 : ℝ) ^ t₀ * pairs.inf' hne_p (fun p => ‖p.1 - p.2‖) := (div_lt_iff₀ hinf_pos).mp h4
      have hd := norm_sub_le_of_mem_dyadicCube hy_t0 hx₀_mem
      have hd' : ‖y - x₀‖ * (2 : ℝ) ^ t₀ ≤ 2 := (le_div_iff₀ h2pos).mp hd
      nlinarith
    rwa [← hy_eq]
  refine ⟨x₀, hx₀_mult, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ t in atTop, ‖bisectCorner t X - x₀‖ ≤ 2 / (2 : ℝ) ^ t := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hc_mem : bisectCorner t X ∈ dyadicCube t (bisectStep t X) := fun i => by
      change (bisectStep t X i : ℝ) / (2 : ℝ) ^ t ≤ (bisectStep t X i : ℝ) / (2 : ℝ) ^ t ∧
        (bisectStep t X i : ℝ) / (2 : ℝ) ^ t < ((bisectStep t X i : ℝ) + 1) / (2 : ℝ) ^ t
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
      exact ⟨le_rfl, (div_lt_div_iff_of_pos_right h2pos).mpr (by linarith)⟩
    exact norm_sub_le_of_mem_dyadicCube hc_mem (hx₀_unique t ht)
  have hlim0 : Tendsto (fun t : ℕ => 2 / (2 : ℝ) ^ t) atTop (nhds 0) := by
    have heq : (fun t : ℕ => 2 / (2 : ℝ) ^ t) = fun t => 2 * (1 / 2 : ℝ) ^ t := by
      funext t; rw [one_div_pow]; ring
    rw [heq]
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim0

private lemma measurable_pickSite : Measurable pickSite := by
  refine measurable_of_tendsto_metrizable measurable_bisectCorner (tendsto_pi_nhds.mpr fun X => ?_)
  by_cases hne : ∃ x : E4, X.mult x ≠ 0
  · obtain ⟨x₀, _, hx₀⟩ := exists_support_tendsto_bisectCorner hne
    have heq : pickSite X = x₀ := hx₀.limUnder_eq
    rwa [heq]
  · push Not at hne
    have h0 := tendsto_bisectCorner_of_empty hne
    have heq : pickSite X = 0 := h0.limUnder_eq
    rwa [heq]

private lemma pickSite_eq_zero_of_empty {X : CountingConfig} (hemp : ∀ x : E4, X.mult x = 0) :
    pickSite X = 0 :=
  (tendsto_bisectCorner_of_empty hemp).limUnder_eq

private lemma pickSite_mem_support {X : CountingConfig} (hne : ∃ x : E4, X.mult x ≠ 0) :
    X.mult (pickSite X) ≠ 0 := by
  obtain ⟨x₀, hx₀m, hx₀lim⟩ := exists_support_tendsto_bisectCorner hne
  rwa [show pickSite X = x₀ from hx₀lim.limUnder_eq]

/-! ### Five Concrete Pair-Weight Approximations (`k_a`, `ajBaseWeight`, `ajBoostedWeight`, `0`, `‖·‖=1`) -/

private noncomputable def gaussApproxCc (a : ℝ) (m : ℕ) : CcE4 :=
  ⟨fun z => bumpCutoff m z * gaussianKernel a z,
    (continuous_bumpCutoff m).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))),
    (hasCompactSupport_bumpCutoff m).mul_right⟩

private lemma bumpCutoff_mono (z : E4) : Monotone (fun m : ℕ => bumpCutoff m z) := by
  intro m₁ m₂ hm
  unfold bumpCutoff
  dsimp only
  have hmR : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm
  exact max_le_max_left 0 (min_le_min_left 1 (by linarith))

private lemma gaussianKernel_eq_iSup_gaussApprox (a : ℝ) (z : E4) :
    ENNReal.ofReal (gaussianKernel a z) = ⨆ m : ℕ, ENNReal.ofReal ((gaussApproxCc a m).1 z) := by
  apply le_antisymm
  · let m : ℕ := Nat.ceil ‖z‖
    refine le_trans ?_ (le_iSup (fun k => ENNReal.ofReal ((gaussApproxCc a k).1 z)) m)
    change ENNReal.ofReal (gaussianKernel a z) ≤ ENNReal.ofReal (bumpCutoff m z * gaussianKernel a z)
    rw [bumpCutoff_eq_one (Nat.le_ceil ‖z‖), one_mul]
  · refine iSup_le fun m => ENNReal.ofReal_le_ofReal ?_
    change bumpCutoff m z * gaussianKernel a z ≤ gaussianKernel a z
    unfold gaussianKernel
    have := mul_le_mul_of_nonneg_right (bumpCutoff_le_one m z) (Real.exp_pos (-a * ‖z‖ ^ 2)).le
    simpa using this

private noncomputable def boostedApproxCc (r₀ : ℝ) (m : ℕ) : CcE4 :=
  ⟨fun z => 7 * ballApprox r₀ m z + 2 * ballApprox (110 / 100) m z,
    (continuous_const.mul (continuous_ballApprox r₀ m)).add
      (continuous_const.mul (continuous_ballApprox (110 / 100) m)),
    ((hasCompactSupport_ballApprox r₀ m).mul_left).add ((hasCompactSupport_ballApprox (110 / 100) m).mul_left)⟩

private lemma boosted_eq_iSup_approx {r₀ : ℝ} (hr₀ : r₀ < 110 / 100) (z : E4) :
    ENNReal.ofReal (ajBoostedWeight r₀ ‖z‖) = ⨆ m : ℕ, ENNReal.ofReal ((boostedApproxCc r₀ m).1 z) := by
  have hsplit : ENNReal.ofReal (ajBoostedWeight r₀ ‖z‖) =
      7 * openBallInd r₀ z + 2 * openBallInd (110 / 100) z := by
    unfold ajBoostedWeight twoStepOpenWeight openBallInd
    by_cases h1 : ‖z‖ < r₀
    · have h2 : ‖z‖ < 110 / 100 := lt_trans h1 hr₀
      have hm1 : z ∈ Metric.ball (0 : E4) r₀ := by rw [Metric.mem_ball, dist_zero_right]; exact h1
      have hm2 : z ∈ Metric.ball (0 : E4) (110 / 100) := by rw [Metric.mem_ball, dist_zero_right]; exact h2
      simp only [h1, ↓reduceIte]
      rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
      norm_num
    · by_cases h2 : ‖z‖ < 110 / 100
      · have hm1 : z ∉ Metric.ball (0 : E4) r₀ := by rw [Metric.mem_ball, dist_zero_right]; exact h1
        have hm2 : z ∈ Metric.ball (0 : E4) (110 / 100) := by rw [Metric.mem_ball, dist_zero_right]; exact h2
        simp only [h1, h2, ↓reduceIte]
        rw [Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2]
        norm_num
      · have hm1 : z ∉ Metric.ball (0 : E4) r₀ := by rw [Metric.mem_ball, dist_zero_right]; exact h1
        have hm2 : z ∉ Metric.ball (0 : E4) (110 / 100) := by rw [Metric.mem_ball, dist_zero_right]; exact h2
        simp only [h1, h2, ↓reduceIte]
        rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
        norm_num
  rw [hsplit, openBallInd_eq_iSup_ballApprox, openBallInd_eq_iSup_ballApprox,
    ENNReal.mul_iSup, ENNReal.mul_iSup]
  apply le_antisymm
  · rw [ENNReal.iSup_add]
    refine iSup_le fun m₁ => ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun m₂ => ?_
    refine le_trans ?_ (le_iSup (fun m => ENNReal.ofReal ((boostedApproxCc r₀ m).1 z)) (max m₁ m₂))
    change 7 * ENNReal.ofReal (ballApprox r₀ m₁ z) + 2 * ENNReal.ofReal (ballApprox (110 / 100) m₂ z) ≤
      ENNReal.ofReal (7 * ballApprox r₀ (max m₁ m₂) z + 2 * ballApprox (110 / 100) (max m₁ m₂) z)
    rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (ballApprox_nonneg _ _ _))
      (mul_nonneg (by norm_num) (ballApprox_nonneg _ _ _)),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
    have h7 : ENNReal.ofReal 7 = 7 := by norm_num
    have h2 : ENNReal.ofReal 2 = 2 := by norm_num
    rw [h7, h2]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (ballApprox_mono r₀ z (le_max_left m₁ m₂))) (by positivity))
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (ballApprox_mono (110 / 100) z (le_max_right m₁ m₂))) (by positivity))
  · refine iSup_le fun m => ?_
    change ENNReal.ofReal (7 * ballApprox r₀ m z + 2 * ballApprox (110 / 100) m z) ≤ _
    rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (ballApprox_nonneg _ _ _))
      (mul_nonneg (by norm_num) (ballApprox_nonneg _ _ _)),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
    have h7 : ENNReal.ofReal 7 = 7 := by norm_num
    have h2 : ENNReal.ofReal 2 = 2 := by norm_num
    rw [h7, h2]
    exact add_le_add
      (le_iSup (fun k => 7 * ENNReal.ofReal (ballApprox r₀ k z)) m)
      (le_iSup (fun k => 2 * ENNReal.ofReal (ballApprox (110 / 100) k z)) m)

private noncomputable def indZero : E4 → ℝ≥0∞ :=
  ({(0 : E4)} : Set E4).indicator (fun _ => (1 : ℝ≥0∞))

private noncomputable def zeroApproxCc (m : ℕ) : CcE4 :=
  ⟨fun z => max 0 (1 - ((m : ℝ) + 1) * ‖z‖),
    continuous_const.max (continuous_const.sub (continuous_const.mul continuous_norm)),
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) 1) fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt; apply hz
      have : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      dsimp only
      rw [max_eq_left (by nlinarith)]⟩

private lemma measurable_pairCountInSet_indZero {s : Set E4} (hs : MeasurableSet s) :
    Measurable (fun X : CountingConfig => pairCountInSet X s indZero) := by
  refine measurable_pairCountInSet_of_iInf_Cc (f := zeroApproxCc) (R₀ := 1) zero_le_one
    (fun m z => le_max_left _ _)
    (fun z m₁ m₂ hm => by
      dsimp only [zeroApproxCc]
      have hmR : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm
      exact max_le_max_left 0 (by nlinarith [norm_nonneg z]))
    (fun m z hz => by
      change max 0 (1 - ((m : ℝ) + 1) * ‖z‖) = 0
      have : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [max_eq_left (by nlinarith)])
    (fun z => by
      by_cases hz : z = 0
      · subst hz
        refine ⟨0, fun m _ => ?_⟩
        simp [zeroApproxCc, indZero]
      · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        refine ⟨Nat.ceil (1 / ‖z‖), fun m hm => ?_⟩
        have hmR : (Nat.ceil (1 / ‖z‖) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have h1 : 1 ≤ ((m : ℝ) + 1) * ‖z‖ := by
          have := (div_le_iff₀ hpos).mp (le_trans (Nat.le_ceil _) hmR)
          nlinarith
        have h0 : (zeroApproxCc m).1 z = 0 := by
          change max 0 (1 - ((m : ℝ) + 1) * ‖z‖) = 0
          rw [max_eq_left (by linarith)]
        rw [h0, ENNReal.ofReal_zero]
        unfold indZero
        rw [Set.indicator_of_notMem (by simpa using hz)])
    hs

private noncomputable def indUnitSphere : E4 → ℝ≥0∞ :=
  ({z : E4 | ‖z‖ = 1}).indicator (fun _ => (1 : ℝ≥0∞))

private noncomputable def sphereApproxCc (m : ℕ) : CcE4 :=
  ⟨fun z => max 0 (1 - ((m : ℝ) + 1) * |‖z‖ - 1|),
    continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_norm.sub continuous_const).abs)),
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) 2) fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt; apply hz
      have h1 : 1 ≤ |‖z‖ - 1| := by rw [abs_of_nonneg (by linarith)]; linarith
      have : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      dsimp only
      rw [max_eq_left (by nlinarith)]⟩

private lemma measurable_pairCountInSet_indUnitSphere {s : Set E4} (hs : MeasurableSet s) :
    Measurable (fun X : CountingConfig => pairCountInSet X s indUnitSphere) := by
  refine measurable_pairCountInSet_of_iInf_Cc (f := sphereApproxCc) (R₀ := 2) (by norm_num)
    (fun m z => le_max_left _ _)
    (fun z m₁ m₂ hm => by
      dsimp only [sphereApproxCc]
      have hmR : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm
      exact max_le_max_left 0 (by nlinarith [abs_nonneg (‖z‖ - 1)]))
    (fun m z hz => by
      change max 0 (1 - ((m : ℝ) + 1) * |‖z‖ - 1|) = 0
      have h1 : 1 ≤ |‖z‖ - 1| := by rw [abs_of_nonneg (by linarith)]; linarith
      have : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [max_eq_left (by nlinarith)])
    (fun z => by
      by_cases hz : ‖z‖ = 1
      · refine ⟨0, fun m _ => ?_⟩
        have hmem : z ∈ {w : E4 | ‖w‖ = 1} := hz
        unfold indUnitSphere
        rw [Set.indicator_of_mem hmem]
        simp [sphereApproxCc, hz]
      · have hpos : 0 < |‖z‖ - 1| := abs_pos.mpr (sub_ne_zero.mpr hz)
        refine ⟨Nat.ceil (1 / |‖z‖ - 1|), fun m hm => ?_⟩
        have hmR : (Nat.ceil (1 / |‖z‖ - 1|) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have h1 : 1 ≤ ((m : ℝ) + 1) * |‖z‖ - 1| := by
          have := (div_le_iff₀ hpos).mp (le_trans (Nat.le_ceil _) hmR)
          nlinarith
        have h0 : (sphereApproxCc m).1 z = 0 := by
          change max 0 (1 - ((m : ℝ) + 1) * |‖z‖ - 1|) = 0
          rw [max_eq_left (by linarith)]
        rw [h0, ENNReal.ofReal_zero]
        unfold indUnitSphere
        rw [Set.indicator_of_notMem (show z ∉ {w : E4 | ‖w‖ = 1} from hz)])
    hs

/-- Measurability of `ZSpan.fract b` for any finite basis `b` of `E4`. -/
private lemma measurable_zspan_fract {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E4) :
    Measurable (ZSpan.fract b) := by
  have heq : (ZSpan.fract b : E4 → E4) =
      fun x => x - ∑ i : ι, (Int.floor (b.repr x i) : ℝ) • b i := by
    funext x
    rw [ZSpan.fract_apply, ZSpan.floor]
    congr 1
    simp [Int.cast_smul_eq_zsmul ℝ]
  rw [heq]
  refine measurable_id.sub (Finset.measurable_sum Finset.univ fun i _ => ?_)
  have hcoord : Continuous (fun x : E4 => b.repr x i) :=
    LinearMap.continuous_of_finiteDimensional (b.coord i)
  have hmeas_fl : Measurable (Int.floor : ℝ → ℤ) := by
    intro s _
    rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion (Set.to_countable s) fun k _ => ?_
    have heq : (Int.floor : ℝ → ℤ) ⁻¹' {k} = Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
      ext x; simp
    rw [heq]
    exact measurableSet_Ico
  have hfloor : Measurable (fun x : E4 => (Int.floor (b.repr x i) : ℝ)) :=
    (Measurable.of_discrete (f := fun k : ℤ => (k : ℝ))).comp (hmeas_fl.comp hcoord.measurable)
  exact hfloor.smul measurable_const

/-- Helper: converting an `ENNReal` `tsum` of `ofReal` of nonnegative terms to a real `tsum`. -/
private lemma tsum_real_eq_of_tsum_ofReal_eq {ι : Type*} {f : ι → ℝ} {S : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hS : 0 ≤ S)
    (heq : (∑' i : ι, ENNReal.ofReal (f i)) = ENNReal.ofReal S) :
    (∑' i : ι, f i) = S := by
  have hsum : Summable f := by
    rw [← summable_norm_iff]
    have hne_top : (∑' i : ι, ENNReal.ofReal ‖f i‖) ≠ ⊤ := by
      have h1 : (fun i => ENNReal.ofReal ‖f i‖) = fun i => ENNReal.ofReal (f i) := by
        funext i; rw [Real.norm_of_nonneg (hf i)]
      rw [h1, heq]
      exact ENNReal.ofReal_ne_top
    refine summable_of_sum_le (c := S) (fun _ => norm_nonneg _) fun F => ?_
    have hle : ENNReal.ofReal (∑ i ∈ F, ‖f i‖) ≤ ENNReal.ofReal S := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
      have h1 : (∑ i ∈ F, ENNReal.ofReal ‖f i‖) = ∑ i ∈ F, ENNReal.ofReal (f i) :=
        Finset.sum_congr rfl fun i _ => by rw [Real.norm_of_nonneg (hf i)]
      rw [h1, ← heq]
      exact sum_le_tsum F
    exact (ENNReal.ofReal_le_ofReal_iff hS).mp hle
  have h1 : ENNReal.ofReal (∑' i : ι, f i) = ENNReal.ofReal S := by
    rw [ENNReal.ofReal_tsum_of_nonneg hf hsum, heq]
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_ofReal (tsum_nonneg hf), ENNReal.toReal_ofReal hS] at h2

/-- Any upper bound `E` on `limsup E_a(Y_k)` under `SatisfiesHyp1` is nonnegative. -/
private lemma energy_nonneg_of_hyp1
    {Y : ℕ → List E4} {R : ℕ → ℝ} {a E : ℝ}
    (ha : 0 < a) (h1 : SatisfiesHyp1 Y R)
    (hE_lim : Filter.limsup (fun k => ENNReal.ofReal (finiteEnergy a (Y k))) atTop ≤ ENNReal.ofReal E) :
    0 ≤ E := by
  by_contra hlt; push Not at hlt
  have h0 : ENNReal.ofReal E = 0 := ENNReal.ofReal_of_nonpos hlt.le
  rw [h0, nonpos_iff_eq_zero] at hE_lim
  have hvol1_pos : 0 < volume.real (Metric.ball (0 : E4) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let c : ℝ := min 1 (volume.real (Metric.ball (0 : E4) 1) / (8 * 81 + 1))
  have hc_pos : 0 < c := lt_min zero_lt_one (by positivity)
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have hc4_lt : c ^ 4 * (3 ^ 4 / volume.real (Metric.ball (0 : E4) 1)) < 1 / 8 := by
    have hc_le : c ≤ volume.real (Metric.ball (0 : E4) 1) / (8 * 81 + 1) := min_le_right _ _
    have hc4_le : c ^ 4 ≤ c := by
      have h2 : c ^ 2 ≤ c := by nlinarith
      have h3 : c ^ 3 ≤ c := by nlinarith
      nlinarith
    have h1 : c * (3 ^ 4 / volume.real (Metric.ball (0 : E4) 1)) < 1 / 8 := by
      have h2 : c * (81 / volume.real (Metric.ball (0 : E4) 1)) ≤
          (volume.real (Metric.ball (0 : E4) 1) / (8 * 81 + 1)) * (81 / volume.real (Metric.ball (0 : E4) 1)) :=
        mul_le_mul_of_nonneg_right hc_le (by positivity)
      have h3 : (volume.real (Metric.ball (0 : E4) 1) / (8 * 81 + 1)) * (81 / volume.real (Metric.ball (0 : E4) 1)) =
          81 / (8 * 81 + 1) := by field_simp [hvol1_pos.ne']
      norm_num at h2 h3 ⊢
      linarith
    have h4 := mul_le_mul_of_nonneg_right hc4_le (show (0 : ℝ) ≤ 3 ^ 4 / volume.real (Metric.ball (0 : E4) 1) by positivity)
    linarith
  let eps : ℝ := Real.exp (-(4 * a / c ^ 2))
  have heps_pos : 0 < eps := Real.exp_pos _
  have hev_E : ∀ᶠ k in atTop, finiteEnergy a (Y k) < eps := by
    have hlt_eps : Filter.limsup (fun k => ENNReal.ofReal (finiteEnergy a (Y k))) atTop <
        ENNReal.ofReal eps := by rw [hE_lim]; exact ENNReal.ofReal_pos.mpr heps_pos
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt_eps] with k hk
    by_contra hge; push Not at hge
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hge) hk
  have hev_R : ∀ᶠ k in atTop, 3 / c ≤ R k := h1.2.1.eventually_ge_atTop (3 / c)
  have hev_d : ∀ᶠ k in atTop, (1 / 4 : ℝ) < ((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k)) := by
    have hlt_d : ENNReal.ofReal (1 / 4 : ℝ) <
        Filter.liminf (fun k => ENNReal.ofReal (((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k))))
          atTop :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)) h1.2.2.2.2.1
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt_d] with k hk
    by_contra hle; push Not at hle
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hk
  obtain ⟨k, hEk, hRk, hdk⟩ := (hev_E.and (hev_R.and hev_d)).exists
  let Yc : List E4 := (Y k).map (fun x => c • x)
  have hYc_len : Yc.length = (Y k).length := List.length_map ..
  have hYc_ball : ListInBall Yc (c * R k) := fun i => by
    have hi : i.1 < (Y k).length := hYc_len ▸ i.2
    have helem : Yc[i] = c • (Y k)[i.1] := List.getElem_map ..
    rw [helem, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc_pos.le]
    have hball_k := Metric.mem_ball.mp (h1.2.2.2.1 k ⟨i.1, hi⟩)
    rw [dist_zero_right] at hball_k
    exact mul_lt_mul_of_pos_left hball_k hc_pos
  have hYc_E : finiteEnergy (a / c ^ 2) Yc = finiteEnergy a (Y k) := by
    unfold finiteEnergy
    congr 1
    · rw [hYc_len]
    · refine Finset.sum_nbij (fun i : Fin Yc.length => (⟨i.1, hYc_len ▸ i.2⟩ : Fin (Y k).length))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.1, hYc_len.symm ▸ i.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
        (fun i _ => ?_)
      refine Finset.sum_nbij (fun j : Fin Yc.length => (⟨j.1, hYc_len ▸ j.2⟩ : Fin (Y k).length))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, hYc_len.symm ▸ j.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
        (fun j _ => ?_)
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : (⟨i.1, hYc_len ▸ i.2⟩ : Fin (Y k).length) ≠ ⟨j.1, hYc_len ▸ j.2⟩ := by
          intro h'; exact hij (Fin.ext (by simpa using congrArg Fin.val h'))
        simp only [hij, hij', ne_eq, not_false_eq_true, ↓reduceIte]
        unfold gaussianKernel
        have hi_e : Yc[i.1] = c • (Y k)[i.1] := List.getElem_map ..
        have hj_e : Yc[j.1] = c • (Y k)[j.1] := List.getElem_map ..
        change Real.exp (-(a / c ^ 2) * ‖Yc[i.1] - Yc[j.1]‖ ^ 2) =
          Real.exp (-a * ‖(Y k)[i.1] - (Y k)[j.1]‖ ^ 2)
        rw [hi_e, hj_e, ← smul_sub, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow]
        congr 1
        field_simp [hc_pos.ne']
  have hbd := list_density_le_of_finiteEnergy (a := a / c ^ 2) (R := c * R k)
    (div_pos ha (sq_pos_of_pos hc_pos)) (mul_pos hc_pos (h1.1 k)) (hYc_len ▸ h1.2.2.1 k) hYc_ball
  rw [hYc_len, hYc_E, volume_real_ball_E4 (r := c * R k) (mul_nonneg hc_pos.le (h1.1 k).le),
    mul_pow, mul_assoc (c ^ 4), ← volume_real_ball_E4 (r := R k) (h1.1 k).le] at hbd
  have hbd2 : ((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k)) ≤
      c ^ 4 * ((2 + 3 / (c * R k)) ^ 4 / volume.real (Metric.ball (0 : E4) 1)) *
        (1 + Real.exp (4 * (a / c ^ 2)) * finiteEnergy a (Y k)) := by
    have h1' : ((Y k).length : ℝ) / (c ^ 4 * volume.real (Metric.ball (0 : E4) (R k))) =
        ((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k)) / c ^ 4 := by ring
    rw [h1', div_le_iff₀ (pow_pos hc_pos 4)] at hbd
    linarith
  have h3c : 2 + 3 / (c * R k) ≤ 3 := by
    have h1' : 3 ≤ c * R k := by linarith [(div_le_iff₀ hc_pos).mp hRk]
    have h2 : 3 / (c * R k) ≤ 1 := (div_le_one (mul_pos hc_pos (h1.1 k))).mpr h1'
    linarith
  have h3pow : (2 + 3 / (c * R k)) ^ 4 ≤ 3 ^ 4 :=
    pow_le_pow_left₀ (add_nonneg (by norm_num) (div_nonneg (by norm_num) (mul_nonneg hc_pos.le (h1.1 k).le))) h3c 4
  have hEfac : 1 + Real.exp (4 * (a / c ^ 2)) * finiteEnergy a (Y k) < 2 := by
    have hmul : Real.exp (4 * (a / c ^ 2)) * finiteEnergy a (Y k) <
        Real.exp (4 * (a / c ^ 2)) * eps := mul_lt_mul_of_pos_left hEk (Real.exp_pos _)
    have hcancel : Real.exp (4 * (a / c ^ 2)) * eps = 1 := by
      dsimp only [eps]; rw [← Real.exp_add]; have : 4 * (a / c ^ 2) + -(4 * a / c ^ 2) = 0 := by ring
      rw [this, Real.exp_zero]
    linarith
  have hfac1 : c ^ 4 * ((2 + 3 / (c * R k)) ^ 4 / volume.real (Metric.ball (0 : E4) 1)) ≤
      c ^ 4 * (3 ^ 4 / volume.real (Metric.ball (0 : E4) 1)) := by
    gcongr
  have hnn_E : 0 ≤ 1 + Real.exp (4 * (a / c ^ 2)) * finiteEnergy a (Y k) := by
    have := finiteEnergy_nonneg a (Y k)
    have := (Real.exp_pos (4 * (a / c ^ 2))).le
    nlinarith
  have hfinal : ((Y k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R k)) ≤ (1 / 8 : ℝ) * 2 := by
    have h1' := le_trans hbd2 (mul_le_mul hfac1 hEfac.le hnn_E (by positivity))
    have h2 := mul_le_mul_of_nonneg_right hc4_lt.le (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  linarith

private lemma isolatedCountInBall_le_countInBall (X : CountingConfig) (R' : ℝ) :
    isolatedCountInBall X R' ≤ X.countInBall R' := by
  classical
  unfold isolatedCountInBall CountingConfig.countInBall
  rw [Finset.card_eq_sum_ones]
  refine le_trans (Finset.sum_le_sum fun x hx => ?_) (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  exact Nat.pos_of_ne_zero ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hx).1).2

/-- §4 Construction of `StationaryLatticeData L μ a q C U A_ka` from stationary intensity and
pair-intensity identities. -/
private lemma build_stationaryLatticeData
    {μ : Measure CountingConfig} {a q C U A_ka : ℝ}
    (hprob : IsProbabilityMeasure μ) (ha : 0 < a) (hq : (1 / 2 : ℝ) ≤ q)
    (hC_nn : 0 ≤ C) (hU_nn : 0 ≤ U) (hA_nn : 0 ≤ A_ka)
    (hboost : 9 * C + 2 * U ≤ 18 / 10)
    (hstat : ∀ v : E4, μ.map (CountingConfig.translate v) = μ)
    (hcount_sq_int : ∀ M : ℝ, 0 < M → Integrable (fun X : CountingConfig => ((X.countInBall M : ℕ) : ℝ) ^ 2) μ)
    (hintensity_eq : intensityMeasure μ = ENNReal.ofReal q • volume)
    (hka_meas : ∀ s : Set E4, MeasurableSet s →
      Measurable (fun X : CountingConfig => pairCountInSet X s (fun z => ENNReal.ofReal (gaussianKernel a z))))
    (hka_smul : pairMeasure μ (fun z => ENNReal.ofReal (gaussianKernel a z)) hka_meas =
      ENNReal.ofReal (q * A_ka) • volume)
    (hzero_meas : ∀ s : Set E4, MeasurableSet s → Measurable (fun X => pairCountInSet X s indZero))
    (hzero_smul : pairMeasure μ indZero hzero_meas = ENNReal.ofReal (q * C) • volume)
    (hsphere_meas : ∀ s : Set E4, MeasurableSet s → Measurable (fun X => pairCountInSet X s indUnitSphere))
    (hsphere_smul : pairMeasure μ indUnitSphere hsphere_meas = ENNReal.ofReal (q * U) • volume)
    (L : Submodule ℤ E4) [DiscreteTopology L] [IsZLattice ℝ L]
    (hae_L : ∀ᵐ X ∂μ, ∀ x y : E4, X.mult x ≠ 0 → X.mult y ≠ 0 → x - y ∈ L) :
    Nonempty (StationaryLatticeData L μ a q C U A_ka) := by
  have : IsProbabilityMeasure μ := hprob
  have hq_pos : 0 < q := by linarith
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  let bZ := Module.Free.chooseBasis ℤ L
  let bR := bZ.ofZLatticeBasis ℝ L
  have hspan_bR : Submodule.span ℤ (Set.range bR) = L := bZ.ofZLatticeBasis_span ℝ
  have hfd : IsAddFundamentalDomain L (ZSpan.fundamentalDomain bR) volume :=
    ZLattice.isAddFundamentalDomain bZ volume
  let F : Set E4 := ZSpan.fundamentalDomain bR
  have hF_meas : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet bR
  let V : ℝ := ZLattice.covolume L volume
  have hvol_F_real : volume.real F = V :=
    (ZLattice.covolume_eq_measure_fundamentalDomain L volume hfd).symm
  have hvol_F_lt_top : volume F < ⊤ :=
    Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded bR)
  have hvol_F_enn : volume F = ENNReal.ofReal V := by
    rw [← hvol_F_real, Measure.real, ENNReal.ofReal_toReal hvol_F_lt_top.ne]
  have hcov_pos : 0 < V := ZLattice.covolume_pos L volume
  let shift : CountingConfig → E4 := fun X => ZSpan.fract bR (pickSite X)
  have hmeas_shift : Measurable shift := (measurable_zspan_fract bR).comp measurable_pickSite
  have hmeas_n : ∀ v : E4, Measurable (fun X : CountingConfig => (X.mult (shift X + v) : ℝ)) := fun v =>
    measurable_mult_uncurry.comp (measurable_id.prodMk (hmeas_shift.add measurable_const))
  have hshift_in_F : ∀ X : CountingConfig, shift X ∈ F := fun X =>
    ZSpan.fract_mem_fundamentalDomain bR (pickSite X)
  have hshift_norm_le : ∀ X : CountingConfig, ‖shift X‖ ≤ ∑ i, ‖bR i‖ := fun X =>
    ZSpan.norm_fract_le bR (pickSite X)
  have hint_sq_n : ∀ v ∈ L, Integrable (fun X : CountingConfig => ((X.mult (shift X + v) : ℝ)) ^ 2) μ := by
    intro v _
    let Mv : ℝ := (∑ i, ‖bR i‖) + ‖v‖ + 1
    have hMv_pos : 0 < Mv := by
      dsimp only [Mv]
      have h1 : 0 ≤ ∑ i, ‖bR i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith [norm_nonneg v]
    refine Integrable.mono' (hcount_sq_int Mv hMv_pos) ((hmeas_n v).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle_cnt : (X.mult (shift X + v) : ℝ) ≤ (X.countInBall Mv : ℝ) := by
      have hnat : X.mult (shift X + v) ≤ X.countInBall Mv := by
        by_cases hm : X.mult (shift X + v) = 0
        · simp [hm]
        · unfold CountingConfig.countInBall
          have hmem : shift X + v ∈ (X.locallyFinite Mv).toFinset := by
            rw [Set.Finite.mem_toFinset]
            refine ⟨Metric.mem_ball.mpr ?_, hm⟩
            rw [dist_zero_right]
            have htri : ‖shift X + v‖ ≤ ‖shift X‖ + ‖v‖ := norm_add_le _ _
            have hsn := hshift_norm_le X
            dsimp only [Mv]; linarith
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      exact_mod_cast hnat
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle_cnt 2
  have hint_n : ∀ v ∈ L, Integrable (fun X : CountingConfig => (X.mult (shift X + v) : ℝ)) μ := fun v hv =>
    Integrable.mono' ((hint_sq_n v hv).add (integrable_const (1 : ℝ))) (hmeas_n v).aestronglyMeasurable
      (Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        dsimp only [Pi.add_apply]
        nlinarith [Nat.cast_nonneg (α := ℝ) (X.mult (shift X + v))])
  have hae_supp : ∀ᵐ X ∂μ, ∀ x : E4, X.mult x ≠ 0 → x - shift X ∈ L := by
    filter_upwards [hae_L] with X hX x hxm
    have hps_m : X.mult (pickSite X) ≠ 0 := pickSite_mem_support ⟨x, hxm⟩
    have hdiff1 : x - pickSite X ∈ L := hX x (pickSite X) hxm hps_m
    have hdiff2 : pickSite X - shift X ∈ L := by
      dsimp only [shift]
      rw [ZSpan.fract_apply, sub_sub_cancel]
      have hmem : ∀ z : E4, z ∈ Submodule.span ℤ (Set.range bR) → z ∈ L := fun z hz => hspan_bR ▸ hz
      exact hmem _ (ZSpan.floor bR (pickSite X)).2
    have hadd : x - shift X = (x - pickSite X) + (pickSite X - shift X) := by abel
    rw [hadd]
    exact L.add_mem hdiff1 hdiff2
  have hshift_inv : ∀ u ∈ L, ∀ᵐ X ∂μ, shift (CountingConfig.translate (-u) X) = shift X := by
    intro u hu
    filter_upwards [hae_L] with X hX
    by_cases hne : ∃ x : E4, X.mult x ≠ 0
    · have hne_tr : ∃ y : E4, (CountingConfig.translate (-u) X).mult y ≠ 0 := by
        obtain ⟨x, hxm⟩ := hne
        exact ⟨x - u, by simp [CountingConfig.translate, sub_neg_eq_add, hxm]⟩
      have hps1 : X.mult (pickSite X) ≠ 0 := pickSite_mem_support hne
      have hps2 : (CountingConfig.translate (-u) X).mult (pickSite (CountingConfig.translate (-u) X)) ≠ 0 :=
        pickSite_mem_support hne_tr
      have hps2' : X.mult (pickSite (CountingConfig.translate (-u) X) + u) ≠ 0 := by
        simpa [CountingConfig.translate, sub_neg_eq_add] using hps2
      have hdiff : (pickSite (CountingConfig.translate (-u) X) + u) - pickSite X ∈ L :=
        hX _ _ hps2' hps1
      have hdiff2 : -pickSite (CountingConfig.translate (-u) X) + pickSite X ∈ Submodule.span ℤ (Set.range bR) := by
        rw [hspan_bR]
        have heq : -pickSite (CountingConfig.translate (-u) X) + pickSite X =
            u - ((pickSite (CountingConfig.translate (-u) X) + u) - pickSite X) := by abel
        rw [heq]
        exact L.sub_mem hu hdiff
      exact (ZSpan.fract_eq_fract bR _ _).mpr hdiff2
    · push Not at hne
      have hne_tr : ∀ y : E4, (CountingConfig.translate (-u) X).mult y = 0 := fun y => by
        simp [CountingConfig.translate, hne]
      dsimp only [shift]
      rw [pickSite_eq_zero_of_empty hne, pickSite_eq_zero_of_empty hne_tr]
  have hae_F_count : ∀ᵐ X ∂μ, countInSet X F = (X.mult (shift X) : ℝ≥0∞) := by
    filter_upwards [hae_supp] with X hX
    unfold countInSet
    rw [tsum_eq_single (shift X)]
    · rw [Set.indicator_of_mem (hshift_in_F X)]
    · intro x hx_ne
      by_cases hxF : x ∈ F
      · rw [Set.indicator_of_mem hxF]
        by_contra hne0
        have hxm : X.mult x ≠ 0 := by intro h0; exact hne0 (by simp [h0])
        have hdiff : -x + shift X ∈ Submodule.span ℤ (Set.range bR) := by
          rw [hspan_bR]
          have : -x + shift X = -(x - shift X) := by abel
          rw [this]; exact L.neg_mem (hX x hxm)
        have hfr : ZSpan.fract bR x = ZSpan.fract bR (shift X) := (ZSpan.fract_eq_fract bR _ _).mpr hdiff
        rw [(ZSpan.fract_eq_self (b := bR)).mpr hxF, (ZSpan.fract_eq_self (b := bR)).mpr (hshift_in_F X)] at hfr
        exact hx_ne hfr
      · rw [Set.indicator_of_notMem hxF]
  have hae_F_pair : ∀ (f : E4 → ℝ≥0∞), ∀ᵐ X ∂μ,
      pairCountInSet X F f =
        (X.mult (shift X) : ℝ≥0∞) * (((X.mult (shift X) - 1 : ℕ) : ℝ≥0∞) * f 0 +
          ∑' v : L, if v.1 ≠ 0 then (X.mult (shift X + v.1) : ℝ≥0∞) * f v.1 else 0) := by
    intro f
    filter_upwards [hae_supp] with X hX
    have hsingle : pairCountInSet X F f = (X.mult (shift X) : ℝ≥0∞) * otherSum f X (shift X) := by
      unfold pairCountInSet
      rw [tsum_eq_single (shift X)]
      · rw [Set.indicator_of_mem (hshift_in_F X)]
      · intro x hx_ne
        by_cases hxF : x ∈ F
        · rw [Set.indicator_of_mem hxF]
          by_cases hxm : X.mult x = 0
          · simp [hxm]
          · exfalso
            have hdiff : -x + shift X ∈ Submodule.span ℤ (Set.range bR) := by
              rw [hspan_bR]
              have : -x + shift X = -(x - shift X) := by abel
              rw [this]; exact L.neg_mem (hX x hxm)
            have hfr : ZSpan.fract bR x = ZSpan.fract bR (shift X) := (ZSpan.fract_eq_fract bR _ _).mpr hdiff
            rw [(ZSpan.fract_eq_self (b := bR)).mpr hxF, (ZSpan.fract_eq_self (b := bR)).mpr (hshift_in_F X)] at hfr
            exact hx_ne hfr
        · rw [Set.indicator_of_notMem hxF]
    rw [hsingle]
    congr 1
    unfold otherSum
    congr 1
    have hshift_eq := Equiv.tsum_eq (Equiv.addLeft (shift X))
      (fun y : E4 => if y ≠ shift X then (X.mult y : ℝ≥0∞) * f (y - shift X) else 0)
    rw [← hshift_eq]
    have hrew : (fun v : E4 => if shift X + v ≠ shift X then
        (X.mult (shift X + v) : ℝ≥0∞) * f ((shift X + v) - shift X) else 0) =
        fun v => if v ≠ 0 then (X.mult (shift X + v) : ℝ≥0∞) * f v else 0 := by
      funext v
      by_cases hv : v = 0
      · subst hv; simp
      · have hne : shift X + v ≠ shift X := fun h => hv (by simpa using h)
        simp only [hv, hne, ne_eq, not_false_eq_true, ↓reduceIte, add_sub_cancel_left]
    change (∑' v : E4, if shift X + v ≠ shift X then
      (X.mult (shift X + v) : ℝ≥0∞) * f ((shift X + v) - shift X) else 0) = _
    rw [hrew]
    symm
    have hsubL : (∑' v : (L : Set E4), if v.1 ≠ 0 then (X.mult (shift X + v.1) : ℝ≥0∞) * f v.1 else 0) =
        ∑' v : E4, if v ≠ 0 then (X.mult (shift X + v) : ℝ≥0∞) * f v else 0 := by
      refine tsum_subtype_eq_of_support_subset (s := (L : Set E4))
        (f := fun v : E4 => if v ≠ 0 then (X.mult (shift X + v) : ℝ≥0∞) * f v else 0) ?_
      intro v hv
      simp only [Function.mem_support, ne_eq] at hv
      by_cases hv0 : v = 0
      · subst hv0; simp at hv
      · simp only [hv0, not_false_eq_true, ↓reduceIte] at hv
        have hxm : X.mult (shift X + v) ≠ 0 := by intro h0; exact hv (by simp [h0])
        simpa [add_sub_cancel_left] using hX (shift X + v) hxm
    exact hsubL
  have hmeas_n0 : Measurable (fun X : CountingConfig => (X.mult (shift X) : ℝ)) := by
    simpa using hmeas_n 0
  have hint_sq0 : Integrable (fun X : CountingConfig => ((X.mult (shift X) : ℝ)) ^ 2) μ := by
    simpa using hint_sq_n 0 L.zero_mem
  have hint0 : Integrable (fun X : CountingConfig => (X.mult (shift X) : ℝ)) μ := by
    simpa using hint_n 0 L.zero_mem
  have hmeas_n_enn : ∀ v : E4, Measurable (fun X : CountingConfig => (X.mult (shift X + v) : ℝ≥0∞)) := fun v => by
    have h1 : Measurable (fun X : CountingConfig => ENNReal.ofReal (X.mult (shift X + v) : ℝ)) :=
      ENNReal.continuous_ofReal.measurable.comp (hmeas_n v)
    have heq : (fun X : CountingConfig => ENNReal.ofReal (X.mult (shift X + v) : ℝ)) =
        fun X => (X.mult (shift X + v) : ℝ≥0∞) := funext fun X => ENNReal.ofReal_natCast _
    rwa [heq] at h1
  have hmeas_n0_enn : Measurable (fun X : CountingConfig => (X.mult (shift X) : ℝ≥0∞)) := by
    simpa using hmeas_n_enn 0
  have hmean_zero : ∫ X, (X.mult (shift X) : ℝ) ∂μ = q * V := by
    have hlint : ∫⁻ X, (X.mult (shift X) : ℝ≥0∞) ∂μ = ENNReal.ofReal (q * V) := by
      calc ∫⁻ X, (X.mult (shift X) : ℝ≥0∞) ∂μ
          = ∫⁻ X, countInSet X F ∂μ := lintegral_congr_ae (hae_F_count.mono fun _ h => h.symm)
        _ = intensityMeasure μ F := (intensityMeasure_apply μ hF_meas).symm
        _ = ENNReal.ofReal q * volume F := by
            rw [hintensity_eq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        _ = ENNReal.ofReal (q * V) := by
            rw [hvol_F_enn, ← ENNReal.ofReal_mul hq_pos.le]
    have hEq : ENNReal.ofReal (∫ X, (X.mult (shift X) : ℝ) ∂μ) = ENNReal.ofReal (q * V) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint0 (Eventually.of_forall fun _ => Nat.cast_nonneg _)]
      simpa [ENNReal.ofReal_natCast] using hlint
    have h1 := congrArg ENNReal.toReal hEq
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ => Nat.cast_nonneg _),
      ENNReal.toReal_ofReal (mul_nonneg hq_pos.le hcov_pos.le)] at h1
  have hmean_eq : ∀ v ∈ L, ∫ X, (X.mult (shift X + v) : ℝ) ∂μ = q * V := by
    intro v hv
    rw [← hmean_zero]
    conv_rhs => rw [← hstat (-v)]
    rw [integral_map (continuous_translate (-v)).measurable.aemeasurable hmeas_n0.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hshift_inv v hv] with X hX
    rw [hX]
    simp [CountingConfig.translate, sub_neg_eq_add]
  have hpair_stat : ∀ u ∈ L, ∀ v ∈ L,
      ∫ X, (X.mult (shift X + (u + v)) : ℝ) * (X.mult (shift X + u) : ℝ) ∂μ =
        ∫ X, (X.mult (shift X + v) : ℝ) * (X.mult (shift X) : ℝ) ∂μ := by
    intro u hu v _
    conv_rhs => rw [← hstat (-u)]
    have hmeas_prod : Measurable (fun X : CountingConfig => (X.mult (shift X + v) : ℝ) * (X.mult (shift X) : ℝ)) :=
      (hmeas_n v).mul hmeas_n0
    rw [integral_map (continuous_translate (-u)).measurable.aemeasurable hmeas_prod.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hshift_inv u hu] with X hX
    rw [hX]
    simp only [CountingConfig.translate, sub_neg_eq_add]
    congr 2; abel_nf
  have heq_C : ∫ X, (X.mult (shift X) : ℝ) * ((X.mult (shift X) : ℝ) - 1) ∂μ = (q * V) * C := by
    have hpt_C : ∀ X : CountingConfig,
        ((X.mult (shift X) : ℝ) * ((X.mult (shift X) : ℝ) - 1)) =
          ((X.mult (shift X) * (X.mult (shift X) - 1) : ℕ) : ℝ) := fun X => by
      rcases Nat.eq_zero_or_pos (X.mult (shift X)) with h0 | hpos
      · simp [h0]
      · rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
    have hlint_C : ∫⁻ X, ENNReal.ofReal ((X.mult (shift X) : ℝ) * ((X.mult (shift X) : ℝ) - 1)) ∂μ =
        ENNReal.ofReal ((q * V) * C) := by
      have hcongr : ∀ᵐ X ∂μ,
          ENNReal.ofReal ((X.mult (shift X) : ℝ) * ((X.mult (shift X) : ℝ) - 1)) = pairCountInSet X F indZero := by
        filter_upwards [hae_F_pair indZero] with X hX
        rw [hX, hpt_C X, ENNReal.ofReal_natCast, Nat.cast_mul]
        have h0 : indZero 0 = 1 := by unfold indZero; rw [Set.indicator_of_mem (Set.mem_singleton _)]
        have htsum0 : (∑' v : L, if v.1 ≠ 0 then (X.mult (shift X + v.1) : ℝ≥0∞) * indZero v.1 else 0) = 0 := by
          refine tsum_eq_zero_iff.mpr fun v => ?_
          by_cases hv : v.1 = 0
          · simp [hv]
          · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte]
            unfold indZero
            rw [Set.indicator_of_notMem (show v.1 ∉ ({(0 : E4)} : Set E4) from hv), mul_zero]
        rw [h0, mul_one, htsum0, add_zero]
      calc ∫⁻ X, ENNReal.ofReal ((X.mult (shift X) : ℝ) * ((X.mult (shift X) : ℝ) - 1)) ∂μ
          = ∫⁻ X, pairCountInSet X F indZero ∂μ := lintegral_congr_ae hcongr
        _ = pairMeasure μ indZero hzero_meas F := (pairMeasure_apply μ indZero hzero_meas hF_meas).symm
        _ = ENNReal.ofReal (q * C) * volume F := by
            rw [hzero_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        _ = ENNReal.ofReal ((q * V) * C) := by
            rw [hvol_F_enn, ← ENNReal.ofReal_mul (mul_nonneg hq_pos.le hC_nn)]
            exact congrArg ENNReal.ofReal (by ring)
    have hint_C : Integrable (fun X : CountingConfig => (X.mult (shift X) : ℝ) * ((X.mult (shift X) : ℝ) - 1)) μ := by
      have heq : (fun X : CountingConfig => (X.mult (shift X) : ℝ) * ((X.mult (shift X) : ℝ) - 1)) =
          fun X => ((X.mult (shift X) : ℝ) ^ 2) - (X.mult (shift X) : ℝ) := by funext X; ring
      rw [heq]
      exact hint_sq0.sub hint0
    have hnn_C : ∀ X : CountingConfig, 0 ≤ (X.mult (shift X) : ℝ) * ((X.mult (shift X) : ℝ) - 1) := fun X => by
      rw [hpt_C X]; exact Nat.cast_nonneg _
    have hEq := (ofReal_integral_eq_lintegral_ofReal hint_C (Eventually.of_forall hnn_C)).trans hlint_C
    have h1 := congrArg ENNReal.toReal hEq
    rwa [ENNReal.toReal_ofReal (integral_nonneg hnn_C),
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hq_pos.le hcov_pos.le) hC_nn)] at h1
  have hint_prod : ∀ v ∈ L,
      Integrable (fun X : CountingConfig => (X.mult (shift X) : ℝ) * (X.mult (shift X + v) : ℝ)) μ := by
    intro v hv
    refine Integrable.mono' (hint_sq0.add (hint_sq_n v hv))
      (hmeas_n0.mul (hmeas_n v)).aestronglyMeasurable
      (Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg ((X.mult (shift X) : ℝ) - (X.mult (shift X + v) : ℝ))]
  have heq_U :
      ∑' v : {v : E4 // v ∈ L ∧ ‖v‖ = 1},
        (∫ X, (X.mult (shift X) : ℝ) * (X.mult (shift X + v.1) : ℝ) ∂μ) = (q * V) * U := by
    have : Countable L := inferInstance
    have : Countable {v : E4 // v ∈ L ∧ ‖v‖ = 1} :=
      Function.Injective.countable (f := fun v : {v : E4 // v ∈ L ∧ ‖v‖ = 1} => (⟨v.1, v.2.1⟩ : L))
        fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)
    refine tsum_real_eq_of_tsum_ofReal_eq
      (fun v => integral_nonneg fun X => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (mul_nonneg hq_pos.le hcov_pos.le) hU_nn) ?_
    have hterm : ∀ v : {v : E4 // v ∈ L ∧ ‖v‖ = 1},
        ENNReal.ofReal (∫ X, (X.mult (shift X) : ℝ) * (X.mult (shift X + v.1) : ℝ) ∂μ) =
          ∫⁻ X, (X.mult (shift X) : ℝ≥0∞) * (X.mult (shift X + v.1) : ℝ≥0∞) ∂μ := fun v => by
      rw [ofReal_integral_eq_lintegral_ofReal (hint_prod v.1 v.2.1)
        (Eventually.of_forall fun _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      congr 1; funext X
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    simp_rw [hterm]
    have hmeas_uv : ∀ v : {v : E4 // v ∈ L ∧ ‖v‖ = 1},
        AEMeasurable (fun X : CountingConfig => (X.mult (shift X) : ℝ≥0∞) * (X.mult (shift X + v.1) : ℝ≥0∞)) μ :=
      fun v => (hmeas_n0_enn.mul (hmeas_n_enn v.1)).aemeasurable
    rw [← lintegral_tsum hmeas_uv]
    have hcongr : ∀ᵐ X ∂μ,
        (∑' v : {v : E4 // v ∈ L ∧ ‖v‖ = 1}, (X.mult (shift X) : ℝ≥0∞) * (X.mult (shift X + v.1) : ℝ≥0∞)) =
          pairCountInSet X F indUnitSphere := by
      filter_upwards [hae_F_pair indUnitSphere] with X hX
      rw [hX]
      have h0 : indUnitSphere 0 = 0 := by
        unfold indUnitSphere
        rw [Set.indicator_of_notMem (show (0 : E4) ∉ {w : E4 | ‖w‖ = 1} by simp)]
      rw [h0, mul_zero, zero_add, ← ENNReal.tsum_mul_left]
      let e : {v : L // ‖v.1‖ = 1} ≃ {v : E4 // v ∈ L ∧ ‖v‖ = 1} :=
        { toFun := fun v => ⟨v.1.1, v.1.2, v.2⟩
          invFun := fun v => ⟨⟨v.1, v.2.1⟩, v.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.tsum_eq e (fun v => (X.mult (shift X) : ℝ≥0∞) * (X.mult (shift X + v.1) : ℝ≥0∞))]
      have hsub_eq : (∑' v : {v : L // ‖v.1‖ = 1}, (X.mult (shift X) : ℝ≥0∞) * (X.mult (shift X + v.1.1) : ℝ≥0∞)) =
          ∑' v : L, (X.mult (shift X) : ℝ≥0∞) *
            if v.1 ≠ 0 then (X.mult (shift X + v.1) : ℝ≥0∞) * indUnitSphere v.1 else 0 := by
        have hpt : ∀ v : {v : L // ‖v.1‖ = 1},
            (X.mult (shift X) : ℝ≥0∞) * (X.mult (shift X + v.1.1) : ℝ≥0∞) =
            (X.mult (shift X) : ℝ≥0∞) *
              if v.1.1 ≠ 0 then (X.mult (shift X + v.1.1) : ℝ≥0∞) * indUnitSphere v.1.1 else 0 := fun v => by
          have hne0 : v.1.1 ≠ 0 := fun h0 => by have := v.2; rw [h0, norm_zero] at this; norm_num at this
          simp only [hne0, ne_eq, not_false_eq_true, ↓reduceIte]
          unfold indUnitSphere
          rw [Set.indicator_of_mem (show v.1.1 ∈ {w : E4 | ‖w‖ = 1} from v.2), mul_one]
        simp_rw [hpt]
        refine tsum_subtype_eq_of_support_subset (s := {v : L | ‖v.1‖ = 1})
          (f := fun v : L => (X.mult (shift X) : ℝ≥0∞) *
            if v.1 ≠ 0 then (X.mult (shift X + v.1) : ℝ≥0∞) * indUnitSphere v.1 else 0) ?_
        intro v hv
        simp only [Function.mem_support, ne_eq] at hv
        by_contra hnot
        apply hv
        by_cases hv0 : v.1 = 0
        · simp [hv0]
        · simp only [hv0, not_false_eq_true, ↓reduceIte]
          unfold indUnitSphere
          rw [Set.indicator_of_notMem (show v.1 ∉ {w : E4 | ‖w‖ = 1} from hnot), mul_zero, mul_zero]
      exact hsub_eq
    calc ∫⁻ X, (∑' v : {v : E4 // v ∈ L ∧ ‖v‖ = 1}, (X.mult (shift X) : ℝ≥0∞) * (X.mult (shift X + v.1) : ℝ≥0∞)) ∂μ
        = ∫⁻ X, pairCountInSet X F indUnitSphere ∂μ := lintegral_congr_ae hcongr
      _ = pairMeasure μ indUnitSphere hsphere_meas F := (pairMeasure_apply μ indUnitSphere hsphere_meas hF_meas).symm
      _ = ENNReal.ofReal (q * U) * volume F := by
          rw [hsphere_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      _ = ENNReal.ofReal ((q * V) * U) := by
          rw [hvol_F_enn, ← ENNReal.ofReal_mul (mul_nonneg hq_pos.le hU_nn)]
          exact congrArg ENNReal.ofReal (by ring)
  have heq_A :
      ∑' v : L, gaussianKernel a v.1 *
        (∫ X, (X.mult (shift X) : ℝ) * (X.mult (shift X + v.1) : ℝ) ∂μ) = (q * V) * (1 + A_ka) := by
    have : Countable L := inferInstance
    refine tsum_real_eq_of_tsum_ofReal_eq
      (fun v => mul_nonneg (Real.exp_pos _).le
        (integral_nonneg fun X => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (mul_nonneg (mul_nonneg hq_pos.le hcov_pos.le) (by linarith)) ?_
    have hterm : ∀ v : L,
        ENNReal.ofReal (gaussianKernel a v.1 * ∫ X, (X.mult (shift X) : ℝ) * (X.mult (shift X + v.1) : ℝ) ∂μ) =
          ∫⁻ X, ENNReal.ofReal (gaussianKernel a v.1) *
            ((X.mult (shift X) : ℝ≥0∞) * (X.mult (shift X + v.1) : ℝ≥0∞)) ∂μ := fun v => by
      rw [ENNReal.ofReal_mul (show 0 ≤ gaussianKernel a v.1 from (Real.exp_pos _).le),
        ofReal_integral_eq_lintegral_ofReal (hint_prod v.1 v.2)
          (Eventually.of_forall fun _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
        ← lintegral_const_mul]
      · congr 1; funext X
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      · exact ENNReal.continuous_ofReal.measurable.comp (hmeas_n0.mul (hmeas_n v.1))
    simp_rw [hterm]
    have hmeas_Av : ∀ v : L,
        AEMeasurable (fun X : CountingConfig => ENNReal.ofReal (gaussianKernel a v.1) *
          ((X.mult (shift X) : ℝ≥0∞) * (X.mult (shift X + v.1) : ℝ≥0∞))) μ :=
      fun v => (measurable_const.mul (hmeas_n0_enn.mul (hmeas_n_enn v.1))).aemeasurable
    rw [← lintegral_tsum hmeas_Av]
    have hcongr : ∀ᵐ X ∂μ,
        (∑' v : L, ENNReal.ofReal (gaussianKernel a v.1) *
          ((X.mult (shift X) : ℝ≥0∞) * (X.mult (shift X + v.1) : ℝ≥0∞))) =
          countInSet X F + pairCountInSet X F (fun z => ENNReal.ofReal (gaussianKernel a z)) := by
      filter_upwards [hae_F_count, hae_F_pair (fun z => ENNReal.ofReal (gaussianKernel a z))] with X hXc hXp
      rw [hXc, hXp]
      have hsplit0 : (∑' v : L, ENNReal.ofReal (gaussianKernel a v.1) *
            ((X.mult (shift X) : ℝ≥0∞) * (X.mult (shift X + v.1) : ℝ≥0∞))) =
          ((X.mult (shift X) : ℝ≥0∞) * (X.mult (shift X) : ℝ≥0∞)) +
          ∑' v : L, (X.mult (shift X) : ℝ≥0∞) *
            (if v.1 ≠ 0 then (X.mult (shift X + v.1) : ℝ≥0∞) * ENNReal.ofReal (gaussianKernel a v.1) else 0) := by
        have h1 : (∑' v : L, ENNReal.ofReal (gaussianKernel a v.1) *
            ((X.mult (shift X) : ℝ≥0∞) * (X.mult (shift X + v.1) : ℝ≥0∞))) =
            (∑' v : L, if v = (0 : L) then (X.mult (shift X) : ℝ≥0∞) * (X.mult (shift X) : ℝ≥0∞) else 0) +
            ∑' v : L, (X.mult (shift X) : ℝ≥0∞) *
              (if v.1 ≠ 0 then (X.mult (shift X + v.1) : ℝ≥0∞) * ENNReal.ofReal (gaussianKernel a v.1) else 0) := by
          rw [← tsum_add]
          congr 1; funext v
          by_cases hv : v = 0
          · subst hv; simp [gaussianKernel]
          · have hv1 : v.1 ≠ 0 := fun h => hv (Subtype.ext h)
            simp only [hv, hv1, ne_eq, not_false_eq_true, ↓reduceIte, zero_add]
            ring
        rw [h1, tsum_ite_eq]
      rw [hsplit0, ENNReal.tsum_mul_left]
      have hk0 : ENNReal.ofReal (gaussianKernel a 0) = 1 := by simp [gaussianKernel]
      rw [hk0, mul_one, mul_add]
      have hdiag : (X.mult (shift X) : ℝ≥0∞) * (X.mult (shift X) : ℝ≥0∞) =
          (X.mult (shift X) : ℝ≥0∞) + (X.mult (shift X) : ℝ≥0∞) * ((X.mult (shift X) - 1 : ℕ) : ℝ≥0∞) := by
        rcases Nat.eq_zero_or_pos (X.mult (shift X)) with h0 | hpos
        · simp [h0]
        · have : X.mult (shift X) = 1 + (X.mult (shift X) - 1) := by omega
          conv_lhs => rhs; rw [this]
          push_cast; ring
      rw [hdiag, add_assoc]
    calc ∫⁻ X, (∑' v : L, ENNReal.ofReal (gaussianKernel a v.1) *
            ((X.mult (shift X) : ℝ≥0∞) * (X.mult (shift X + v.1) : ℝ≥0∞))) ∂μ
        = ∫⁻ X, (countInSet X F + pairCountInSet X F (fun z => ENNReal.ofReal (gaussianKernel a z))) ∂μ :=
          lintegral_congr_ae hcongr
      _ = intensityMeasure μ F + pairMeasure μ (fun z => ENNReal.ofReal (gaussianKernel a z)) hka_meas F := by
          rw [lintegral_add_left (measurable_countInSet hF_meas),
            intensityMeasure_apply μ hF_meas, pairMeasure_apply μ _ hka_meas hF_meas]
      _ = ENNReal.ofReal q * volume F + ENNReal.ofReal (q * A_ka) * volume F := by
          rw [hintensity_eq, hka_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      _ = ENNReal.ofReal ((q * V) * (1 + A_ka)) := by
          rw [hvol_F_enn, ← ENNReal.ofReal_mul hq_pos.le,
            ← ENNReal.ofReal_mul (mul_nonneg hq_pos.le hA_nn),
            ← ENNReal.ofReal_add (mul_nonneg hq_pos.le hcov_pos.le)
              (mul_nonneg (mul_nonneg hq_pos.le hA_nn) hcov_pos.le)]
          exact congrArg ENNReal.ofReal (by ring)
  exact ⟨{
    hprob := hprob
    ha := ha
    hq := hq
    hC := hC_nn
    hU := hU_nn
    hA := hA_nn
    hboost := hboost
    shift := shift
    ae_supported := hae_supp
    measurable_n := hmeas_n
    integrable_sq_n := hint_sq_n
    mean_eq := hmean_eq
    pair_stationary := hpair_stat
    eq_C := heq_C
    eq_U := heq_U
    eq_A := heq_A }⟩

/-- §2 + §4: Any vague subsequential weak limit `μ` of a competitive sequence satisfying `(1)`
with `limsup E_a(Y_{φ k}) ≤ E ≤ E_a(D)` refines to a `CompetitiveVagueLimit` with energy
`A_ka ≤ E` and produces `StationaryLatticeData L μ a q C U A_ka` for every full discrete
lattice `L` containing all pair differences `μ`-a.e. -/
theorem vague_limit_to_lattice_data
    (hAJ : InputAJ)
    {Y : ℕ → List E4} {R : ℕ → ℝ} {a E : ℝ} {φ : ℕ → ℕ} {μ : Measure CountingConfig}
    (ha : 0 < a) (h1 : SatisfiesHyp1 Y R) (hφ : StrictMono φ)
    (hE_le : E ≤ energyD4 a)
    (hE_lim : Filter.limsup (fun k => ENNReal.ofReal (finiteEnergy a (Y (φ k)))) atTop ≤
      ENNReal.ofReal E)
    (hweak : WeaklyConverges (fun k => recenteredLaw (Y (φ k)) (R (φ k))) μ) :
    ∃ (φ' : ℕ → ℕ) (q A_ka : ℝ),
      StrictMono φ' ∧
      CompetitiveVagueLimit Y R a (φ ∘ φ') μ q ∧
      0 ≤ A_ka ∧ A_ka ≤ E ∧
      ∀ (L : Submodule ℤ E4) [DiscreteTopology L] [IsZLattice ℝ L],
        (∀ᵐ X ∂μ, ∀ x y : E4, X.mult x ≠ 0 → X.mult y ≠ 0 → x - y ∈ L) →
        ∃ C U : ℝ, Nonempty (StationaryLatticeData L μ a q C U A_ka) := by
  have : IsProbabilityMeasure μ := hweak.1
  have h1_φ : SatisfiesHyp1 (Y ∘ φ) (R ∘ φ) := satisfiesHyp1_comp h1 hφ
  obtain ⟨D0, hD0⟩ := bounded_energy_density_bddAbove ha h1_φ hE_lim
  let D : ℝ := max D0 1
  have hmem_Icc : ∀ k : ℕ,
      ((Y (φ k)).length : ℝ) / volume.real (Metric.ball (0 : E4) (R (φ k))) ∈ Set.Icc (0 : ℝ) D := by
    intro k
    refine ⟨?_, le_trans (hD0 k) (le_max_left _ _)⟩
    have hvol_pos : 0 < volume.real (Metric.ball (0 : E4) (R (φ k))) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (h1.1 (φ k))).ne' measure_ball_lt_top.ne
    positivity
  obtain ⟨q, hq_Icc, φ', hφ'_mono, hdens⟩ := isCompact_Icc.tendsto_subseq hmem_Icc
  let ψ : ℕ → ℕ := φ ∘ φ'
  have hψ_mono : StrictMono ψ := hφ.comp hφ'_mono
  have h1_ψ : SatisfiesHyp1 (Y ∘ ψ) (R ∘ ψ) := satisfiesHyp1_comp h1 hψ_mono
  have hweak_ψ : WeaklyConverges (fun k => recenteredLaw (Y (ψ k)) (R (ψ k))) μ :=
    ⟨hweak.1, fun k => hweak.2.1 (φ' k), fun Φ => (hweak.2.2 Φ).comp hφ'_mono.tendsto_atTop⟩
  have hE_lim_ψ : Filter.limsup (fun k => ENNReal.ofReal (finiteEnergy a (Y (ψ k)))) atTop ≤ ENNReal.ofReal E :=
    le_trans (limsup_comp_le (f := fun k => ENNReal.ofReal (finiteEnergy a (Y (φ k)))) hφ'_mono) hE_lim
  have hE_comp_ψ : Filter.limsup (fun k => ENNReal.ofReal (finiteEnergy a (Y (ψ k)))) atTop ≤
      ENNReal.ofReal (energyD4 a) := le_trans hE_lim_ψ (ENNReal.ofReal_le_ofReal hE_le)
  have hE_nn : 0 ≤ E := energy_nonneg_of_hyp1 ha h1_ψ hE_lim_ψ
  have hq_ge_half : (1 / 2 : ℝ) ≤ q := by
    have hlim_enn : Tendsto
        (fun k => ENNReal.ofReal (((Y (ψ k)).length : ℝ) / volume.real (Metric.ball (0 : E4) (R (ψ k)))))
        atTop (nhds (ENNReal.ofReal q)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdens
    have hle : ENNReal.ofReal (1 / 2 : ℝ) ≤ ENNReal.ofReal q := by
      rw [← hlim_enn.liminf_eq]
      exact h1_ψ.2.2.2.2.1
    exact (ENNReal.ofReal_le_ofReal_iff hq_Icc.1).mp hle
  have hq_pos : 0 < q := by linarith
  have hstat : ∀ v : E4, μ.map (CountingConfig.translate v) = μ :=
    weaklyConverges_stationary h1_ψ.1 h1_ψ.2.1 hweak_ψ
  have hball_int_eq : ∀ R' : ℝ, 0 < R' →
      ∫ X, ((X.countInBall R' : ℕ) : ℝ) ∂μ = q * volume.real (Metric.ball (0 : E4) R') := fun R' hR' =>
    integral_countInBall_eq_q_mul_vol ha h1_ψ.1 h1_ψ.2.1 h1_ψ.2.2.1 h1_ψ.2.2.2.1 hdens hE_lim_ψ hweak_ψ hR'
  have hcount_sq_int : ∀ M : ℝ, 0 < M →
      Integrable (fun X : CountingConfig => (((X.countInBall M : ℕ) : ℝ)) ^ 2) μ := by
    intro M hM
    have hE_ev := eventually_le_of_limsup_ofReal_le hE_lim_ψ
    let B : ℝ := D * volume.real (Metric.ball (0 : E4) M) * (1 + Real.exp (4 * a * M ^ 2) * (max E 0 + 1))
    have hB_nn : 0 ≤ B := by
      have : 0 ≤ D := le_trans zero_le_one (le_max_right D0 1)
      have : 0 ≤ volume.real (Metric.ball (0 : E4) M) := ENNReal.toReal_nonneg
      have : 0 ≤ Real.exp (4 * a * M ^ 2) := (Real.exp_pos _).le
      have : 0 ≤ max E 0 + 1 := by linarith [le_max_right E 0]
      dsimp only [B]; positivity
    have hsq_ev : ∀ᶠ k in atTop,
        ∫⁻ X, ENNReal.ofReal (((X.countInBall M : ℕ) : ℝ) ^ 2) ∂(recenteredLaw (Y (ψ k)) (R (ψ k))) ≤
          ENNReal.ofReal B := by
      filter_upwards [hE_ev] with k hEk
      refine le_trans (lintegral_countInBall_sq_recenteredLaw_le ha (Y (ψ k)) (h1_ψ.2.2.1 k) (h1_ψ.1 k) hM) ?_
      apply ENNReal.ofReal_le_ofReal
      have hDk : ((Y (ψ k)).length : ℝ) / volume.real (Metric.ball (0 : E4) (R (ψ k))) ≤ D :=
        (hmem_Icc (φ' k)).2
      have h1' : 1 + Real.exp (4 * a * M ^ 2) * finiteEnergy a (Y (ψ k)) ≤
          1 + Real.exp (4 * a * M ^ 2) * (max E 0 + 1) := by
        have := (Real.exp_pos (4 * a * M ^ 2)).le; nlinarith
      have hnn1 : 0 ≤ 1 + Real.exp (4 * a * M ^ 2) * finiteEnergy a (Y (ψ k)) := by
        have := finiteEnergy_nonneg a (Y (ψ k)); have := (Real.exp_pos (4 * a * M ^ 2)).le; nlinarith
      have hvol_nn : 0 ≤ volume.real (Metric.ball (0 : E4) M) := ENNReal.toReal_nonneg
      have hD_nn : 0 ≤ D := le_trans zero_le_one (le_max_right D0 1)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hDk hvol_nn) h1' hnn1 (mul_nonneg hD_nn hvol_nn)
    have hsq_μ := lintegral_countInBall_sq_le_of_weaklyConverges hweak_ψ hB_nn hsq_ev
    refine ⟨((measurable_from_top (f := fun n : ℕ => ((n : ℝ) ^ 2))).comp (measurable_countInBall M)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have heq : (fun X : CountingConfig => ‖((X.countInBall M : ℕ) : ℝ) ^ 2‖ₑ) =
        fun X => ENNReal.ofReal (((X.countInBall M : ℕ) : ℝ) ^ 2) := by
      funext X; rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [heq]
    exact lt_of_le_of_lt hsq_μ ENNReal.ofReal_lt_top
  have hcount_int : ∀ M : ℝ, 0 < M →
      Integrable (fun X : CountingConfig => ((X.countInBall M : ℕ) : ℝ)) μ := fun M hM =>
    Integrable.mono' ((hcount_sq_int M hM).add (integrable_const (1 : ℝ)))
      (measurable_from_top.comp (measurable_countInBall M)).aestronglyMeasurable
      (Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        dsimp only [Pi.add_apply]
        nlinarith [Nat.cast_nonneg (α := ℝ) (X.countInBall M)])
  have hintensity_eq : intensityMeasure μ = ENNReal.ofReal q • volume :=
    intensityMeasure_eq_smul_volume hq_Icc.1 hstat hball_int_eq hcount_int
  have hka_meas : ∀ s : Set E4, MeasurableSet s →
      Measurable (fun X : CountingConfig => pairCountInSet X s (fun z => ENNReal.ofReal (gaussianKernel a z))) :=
    fun _ hs => measurable_pairCountInSet_of_iSup_Cc (f := gaussApproxCc a)
      (fun m z => mul_nonneg (bumpCutoff_nonneg m z) (Real.exp_pos _).le)
      (fun z m₁ m₂ hm => mul_le_mul_of_nonneg_right (bumpCutoff_mono z hm) (Real.exp_pos _).le)
      (gaussianKernel_eq_iSup_gaussApprox a) hs
  have hka_transfer :
      pairMeasure μ (fun z => ENNReal.ofReal (gaussianKernel a z)) hka_meas unitCube01 ≤
        ENNReal.ofReal q * ENNReal.ofReal E ∧
      pairMeasure μ (fun z => ENNReal.ofReal (gaussianKernel a z)) hka_meas =
        pairMeasure μ (fun z => ENNReal.ofReal (gaussianKernel a z)) hka_meas unitCube01 • volume := by
    have hE_eq_w : (fun k => ENNReal.ofReal (finiteWeightedSum (fun r => Real.exp (-a * r ^ 2)) (Y (ψ k)))) =
        fun k => ENNReal.ofReal (finiteEnergy a (Y (ψ k))) := by
      funext k; rfl
    exact pairMeasure_unitCube01_le_of_iSup_Cc (w := fun r => Real.exp (-a * r ^ 2))
      hq_Icc.1 hE_nn h1_ψ.1 h1_ψ.2.2.1 hdens hweak_ψ hstat (hE_eq_w ▸ hE_lim_ψ)
      (f := gaussApproxCc a)
      (fun m z => mul_nonneg (bumpCutoff_nonneg m z) (Real.exp_pos _).le)
      (fun z m₁ m₂ hm => mul_le_mul_of_nonneg_right (bumpCutoff_mono z hm) (Real.exp_pos _).le)
      (fun m z => by
        change bumpCutoff m z * Real.exp (-a * ‖z‖ ^ 2) ≤ Real.exp (-a * ‖z‖ ^ 2)
        have := mul_le_mul_of_nonneg_right (bumpCutoff_le_one m z) (Real.exp_pos (-a * ‖z‖ ^ 2)).le
        simpa using this)
      (gaussianKernel_eq_iSup_gaussApprox a)
  let A_ka : ℝ := (pairMeasure μ (fun z => ENNReal.ofReal (gaussianKernel a z)) hka_meas unitCube01).toReal / q
  have hA_ka_nn : 0 ≤ A_ka := div_nonneg ENNReal.toReal_nonneg hq_pos.le
  have hA_ka_ne_top : pairMeasure μ (fun z => ENNReal.ofReal (gaussianKernel a z)) hka_meas unitCube01 ≠ ⊤ :=
    (lt_of_le_of_lt hka_transfer.1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne
  have hA_ka_le_E : A_ka ≤ E := by
    dsimp only [A_ka]
    rw [div_le_iff₀ hq_pos]
    have h1' := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne hka_transfer.1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq_pos.le, ENNReal.toReal_ofReal hE_nn] at h1'
    linarith
  have hA_ka_enn : pairMeasure μ (fun z => ENNReal.ofReal (gaussianKernel a z)) hka_meas unitCube01 =
      ENNReal.ofReal (q * A_ka) := by
    have hqA : q * A_ka = (pairMeasure μ (fun z => ENNReal.ofReal (gaussianKernel a z)) hka_meas unitCube01).toReal := by
      dsimp only [A_ka]; field_simp [hq_pos.ne']
    rw [hqA, ENNReal.ofReal_toReal hA_ka_ne_top]
  have hka_smul : pairMeasure μ (fun z => ENNReal.ofReal (gaussianKernel a z)) hka_meas =
      ENNReal.ofReal (q * A_ka) • volume := by
    rw [← hA_ka_enn]; exact hka_transfer.2
  have h85_transfer :
      pairMeasure μ (openBallInd (85 / 100)) (fun _ hs => measurable_pairCountInSet_openBallInd (85 / 100) hs) unitCube01 ≤
        ENNReal.ofReal q * ENNReal.ofReal (9 / 40 : ℝ) ∧
      pairMeasure μ (openBallInd (85 / 100)) (fun _ hs => measurable_pairCountInSet_openBallInd (85 / 100) hs) =
        pairMeasure μ (openBallInd (85 / 100)) (fun _ hs => measurable_pairCountInSet_openBallInd (85 / 100) hs) unitCube01 • volume := by
    have hbw := hAJ.base_weight_bound (Y ∘ ψ) (R ∘ ψ) a ha h1_ψ.1 h1_ψ.2.1 h1_ψ.2.2.1 h1_ψ.2.2.2.1
      h1_ψ.2.2.2.2.1 hE_comp_ψ
    have hbw8 : Filter.limsup (fun k => ENNReal.ofReal (finiteWeightedSum (fun r => ajBaseWeight r / 8) (Y (ψ k))))
        atTop ≤ ENNReal.ofReal (9 / 40 : ℝ) := by
      have hdiv8 : ∀ k, ENNReal.ofReal (finiteWeightedSum (fun r => ajBaseWeight r / 8) (Y (ψ k))) =
          ENNReal.ofReal (1 / 8 : ℝ) * ENNReal.ofReal (finiteWeightedSum ajBaseWeight (Y (ψ k))) := fun k => by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        unfold finiteWeightedSum
        have h1' : ∑ i : Fin (Y (ψ k)).length, ∑ j : Fin (Y (ψ k)).length,
            (if i ≠ j then ajBaseWeight ‖(Y (ψ k))[i] - (Y (ψ k))[j]‖ / 8 else 0) =
            (1 / 8 : ℝ) * ∑ i : Fin (Y (ψ k)).length, ∑ j : Fin (Y (ψ k)).length,
              if i ≠ j then ajBaseWeight ‖(Y (ψ k))[i] - (Y (ψ k))[j]‖ else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
        rw [h1']; ring
      simp_rw [hdiv8]
      refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
      have hfin : ENNReal.ofReal (9 / 40 : ℝ) < b := hb
      obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal ((1 / 8 : ℝ) * (18 / 10 + δ)) < b := by
        have hcont : ContinuousAt (fun t : ℝ => ENNReal.ofReal ((1 / 8 : ℝ) * (18 / 10 + t))) 0 :=
          (ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_const.add continuous_id))).continuousAt
        have h0 : ENNReal.ofReal ((1 / 8 : ℝ) * (18 / 10 + 0)) < b := by norm_num; exact hfin
        obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (gt_mem_nhds h0))
        exact ⟨r / 2, by linarith, hr (y := r / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)⟩
      have hlt_bw : Filter.limsup (fun k => ENNReal.ofReal (finiteWeightedSum ajBaseWeight (Y (ψ k)))) atTop <
          ENNReal.ofReal (18 / 10 + δ) :=
        lt_of_le_of_lt hbw ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlt_bw] with k hk
      calc ENNReal.ofReal (1 / 8 : ℝ) * ENNReal.ofReal (finiteWeightedSum ajBaseWeight (Y (ψ k)))
          ≤ ENNReal.ofReal (1 / 8 : ℝ) * ENNReal.ofReal (18 / 10 + δ) :=
            mul_le_mul_of_nonneg_left hk.le (by positivity)
        _ = ENNReal.ofReal ((1 / 8 : ℝ) * (18 / 10 + δ)) := (ENNReal.ofReal_mul (by norm_num)).symm
        _ ≤ b := hδ_lt.le
    exact pairMeasure_unitCube01_le_of_iSup_Cc (w := fun r => ajBaseWeight r / 8)
      hq_Icc.1 (by norm_num) h1_ψ.1 h1_ψ.2.2.1 hdens hweak_ψ hstat hbw8
      (f := ballApproxCc (85 / 100))
      (fun m z => ballApprox_nonneg _ m z) (fun z => ballApprox_mono _ z)
      (fun m z => by
        by_cases hz : ‖z‖ ≤ 85 / 100
        · unfold ajBaseWeight
          simp only [hz, ↓reduceIte]
          have := ballApprox_le_one (85 / 100) m z
          change ballApprox (85 / 100) m z ≤ 8 / 8
          linarith
        · push Not at hz
          change ballApprox (85 / 100) m z ≤ ajBaseWeight ‖z‖ / 8
          rw [ballApprox_zero_of_ge m hz.le]
          unfold ajBaseWeight; split_ifs <;> norm_num)
      (openBallInd_eq_iSup_ballApprox (85 / 100))
  have hcomp_lim : CompetitiveVagueLimit Y R a (φ ∘ φ') μ q := by
    refine ⟨hq_ge_half, hdens, hweak_ψ, hstat,
      eventually_isolated_list_of_base_weight hAJ ha h1_ψ hE_comp_ψ, ?_, ?_⟩
    · intro R' hR'
      refine Integrable.mono' (hcount_int R' hR') (measurable_isolatedCountInBall R').aestronglyMeasurable
        (Eventually.of_forall fun X => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast isolatedCountInBall_le_countInBall X R'
    · intro R' hR'
      have hint_iso : Integrable (fun X : CountingConfig => (isolatedCountInBall X R' : ℝ)) μ :=
        Integrable.mono' (hcount_int R' hR') (measurable_isolatedCountInBall R').aestronglyMeasurable
          (Eventually.of_forall fun X => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast isolatedCountInBall_le_countInBall X R')
      have hpt_iso : ∀ X : CountingConfig,
          ((X.countInBall R' : ℕ) : ℝ≥0∞) ≤
            ((isolatedCountInBall X R' : ℕ) : ℝ≥0∞) +
              pairCountInSet X (Metric.ball (0 : E4) R') (openBallInd (85 / 100)) := by
        classical
        intro X
        set S : Finset E4 := (X.locallyFinite R').toFinset
        have hpair_eq : pairCountInSet X (Metric.ball (0 : E4) R') (openBallInd (85 / 100)) =
            ∑ x ∈ S, (X.mult x : ℝ≥0∞) * otherSum (openBallInd (85 / 100)) X x := by
          unfold pairCountInSet
          rw [tsum_eq_sum (s := S)]
          · refine Finset.sum_congr rfl fun x hx => ?_
            rw [Set.indicator_of_mem ((Set.Finite.mem_toFinset _).mp hx).1]
          · intro x hx
            by_cases hmem : x ∈ Metric.ball (0 : E4) R'
            · rw [Set.indicator_of_mem hmem]
              by_cases hm : X.mult x = 0
              · simp [hm]
              · exfalso; exact hx ((Set.Finite.mem_toFinset _).mpr ⟨hmem, hm⟩)
            · rw [Set.indicator_of_notMem hmem]
        have hiso_eq : ((isolatedCountInBall X R' : ℕ) : ℝ≥0∞) =
            ∑ x ∈ S, if X.mult x = 1 ∧ ∀ y : E4, y ≠ x → X.mult y ≠ 0 → (85 / 100 : ℝ) ≤ ‖y - x‖
              then (1 : ℝ≥0∞) else 0 := by
          unfold isolatedCountInBall
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
        rw [hpair_eq, hiso_eq]
        unfold CountingConfig.countInBall
        rw [Nat.cast_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x hx => ?_
        by_cases h : X.mult x = 1 ∧ ∀ y : E4, y ≠ x → X.mult y ≠ 0 → (85 / 100 : ℝ) ≤ ‖y - x‖
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), h.1, Nat.cast_one]
          exact le_self_add
        · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h), zero_add]
          have hother_ge1 : (1 : ℝ≥0∞) ≤ otherSum (openBallInd (85 / 100)) X x := by
            unfold otherSum
            by_cases hm1 : X.mult x = 1
            · have hnot_all : ¬ ∀ y : E4, y ≠ x → X.mult y ≠ 0 → (85 / 100 : ℝ) ≤ ‖y - x‖ :=
                fun hall => h ⟨hm1, hall⟩
              push Not at hnot_all
              obtain ⟨y, hyx, hmy, hlt⟩ := hnot_all
              refine le_trans ?_ le_add_self
              have hsingle : (if y ≠ x then (X.mult y : ℝ≥0∞) * openBallInd (85 / 100) (y - x) else 0) ≤
                  ∑' z : E4, if z ≠ x then (X.mult z : ℝ≥0∞) * openBallInd (85 / 100) (z - x) else 0 :=
                le_tsum (fun z : E4 => if z ≠ x then (X.mult z : ℝ≥0∞) * openBallInd (85 / 100) (z - x) else 0) y
              refine le_trans ?_ hsingle
              simp only [hyx, ne_eq, not_false_eq_true, ↓reduceIte]
              have hmem : y - x ∈ Metric.ball (0 : E4) (85 / 100) := by
                rw [Metric.mem_ball, dist_zero_right]; exact hlt
              unfold openBallInd
              rw [Set.indicator_of_mem hmem, mul_one]
              exact_mod_cast Nat.pos_of_ne_zero hmy
            · have hm_pos : 0 < X.mult x := Nat.pos_of_ne_zero ((Set.Finite.mem_toFinset _).mp hx).2
              have hm_ge2 : 1 ≤ X.mult x - 1 := by omega
              refine le_trans ?_ le_self_add
              have h0 : openBallInd (85 / 100) 0 = 1 := by
                unfold openBallInd
                rw [Set.indicator_of_mem (Metric.mem_ball_self (by norm_num))]
              rw [h0, mul_one]
              exact_mod_cast hm_ge2
          calc (X.mult x : ℝ≥0∞) = (X.mult x : ℝ≥0∞) * 1 := (mul_one _).symm
            _ ≤ (X.mult x : ℝ≥0∞) * otherSum (openBallInd (85 / 100)) X x :=
                mul_le_mul_of_nonneg_left hother_ge1 (by positivity)
      have hlint_ineq := lintegral_mono (μ := μ) hpt_iso
      have hmeas_iso_enn : Measurable (fun X : CountingConfig => ((isolatedCountInBall X R' : ℕ) : ℝ≥0∞)) := by
        have h1' : Measurable (fun X : CountingConfig => ENNReal.ofReal (isolatedCountInBall X R' : ℝ)) :=
          ENNReal.continuous_ofReal.measurable.comp (measurable_isolatedCountInBall R')
        have heq : (fun X : CountingConfig => ENNReal.ofReal (isolatedCountInBall X R' : ℝ)) =
            fun X => ((isolatedCountInBall X R' : ℕ) : ℝ≥0∞) := by
          funext X; exact ENNReal.ofReal_natCast _
        rwa [heq] at h1'
      rw [lintegral_add_left hmeas_iso_enn] at hlint_ineq
      have hlhs : ∫⁻ X, ((X.countInBall R' : ℕ) : ℝ≥0∞) ∂μ =
          ENNReal.ofReal (q * volume.real (Metric.ball (0 : E4) R')) := by
        have hfun : (fun X : CountingConfig => ((X.countInBall R' : ℕ) : ℝ≥0∞)) =
            fun X => ENNReal.ofReal ((X.countInBall R' : ℕ) : ℝ) := by
          funext X; exact (ENNReal.ofReal_natCast _).symm
        rw [hfun, ← ofReal_integral_eq_lintegral_ofReal (hcount_int R' hR') (Eventually.of_forall fun _ => Nat.cast_nonneg _),
          hball_int_eq R' hR']
      have hrhs1 : ∫⁻ X, ((isolatedCountInBall X R' : ℕ) : ℝ≥0∞) ∂μ =
          ENNReal.ofReal (∫ X, (isolatedCountInBall X R' : ℝ) ∂μ) := by
        have hfun : (fun X : CountingConfig => ((isolatedCountInBall X R' : ℕ) : ℝ≥0∞)) =
            fun X => ENNReal.ofReal (isolatedCountInBall X R' : ℝ) := by
          funext X; exact (ENNReal.ofReal_natCast _).symm
        rw [hfun, ofReal_integral_eq_lintegral_ofReal hint_iso (Eventually.of_forall fun _ => Nat.cast_nonneg _)]
      have hrhs2 : ∫⁻ X, pairCountInSet X (Metric.ball (0 : E4) R') (openBallInd (85 / 100)) ∂μ ≤
          ENNReal.ofReal (q * (9 / 40 : ℝ) * volume.real (Metric.ball (0 : E4) R')) := by
        rw [← pairMeasure_apply μ (openBallInd (85 / 100))
          (fun _ hs => measurable_pairCountInSet_openBallInd (85 / 100) hs) Metric.isOpen_ball.measurableSet,
          h85_transfer.2, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        calc pairMeasure μ (openBallInd (85 / 100)) _ unitCube01 * volume (Metric.ball (0 : E4) R')
            ≤ (ENNReal.ofReal q * ENNReal.ofReal (9 / 40 : ℝ)) * volume (Metric.ball (0 : E4) R') :=
              mul_le_mul_of_nonneg_right h85_transfer.1 (by positivity)
          _ = ENNReal.ofReal (q * (9 / 40 : ℝ) * volume.real (Metric.ball (0 : E4) R')) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hq_pos.le,
                Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      have hcomb : ENNReal.ofReal (q * volume.real (Metric.ball (0 : E4) R')) ≤
          ENNReal.ofReal ((∫ X, (isolatedCountInBall X R' : ℝ) ∂μ) +
            q * (9 / 40 : ℝ) * volume.real (Metric.ball (0 : E4) R')) := by
        rw [ENNReal.ofReal_add (integral_nonneg fun _ => Nat.cast_nonneg _) (by positivity)]
        rw [hlhs, hrhs1] at hlint_ineq
        exact le_trans hlint_ineq (add_le_add le_rfl hrhs2)
      have hreal := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg hq_pos.le (by norm_num)) ENNReal.toReal_nonneg))).mp hcomb
      change q * volume.real (Metric.ball (0 : E4) R') ≤
        (∫ X, (isolatedCountInBall X R' : ℝ) ∂μ) + q * (9 / 40 : ℝ) * volume.real (Metric.ball (0 : E4) R') at hreal
      have hvol_nn : 0 ≤ volume.real (Metric.ball (0 : E4) R') := ENNReal.toReal_nonneg
      have h31 : (31 / 40 : ℝ) * q * volume.real (Metric.ball (0 : E4) R') ≤
          ∫ X, (isolatedCountInBall X R' : ℝ) ∂μ := by linarith
      have h35 : (35 / 100 : ℝ) ≤ (31 / 40 : ℝ) * q := by linarith
      have hmul := mul_le_mul_of_nonneg_right h35 hvol_nn
      linarith
  obtain ⟨r₀, hr₀_pos, hr₀_lt85, hr₀_bound⟩ := sec2_uniform_boosted_weight_bound_proof hAJ
  have hr₀_lt110 : r₀ < 110 / 100 := by linarith
  have hboost_meas : ∀ s : Set E4, MeasurableSet s →
      Measurable (fun X : CountingConfig => pairCountInSet X s (fun z => ENNReal.ofReal (ajBoostedWeight r₀ ‖z‖))) :=
    fun _ hs => measurable_pairCountInSet_of_iSup_Cc (f := boostedApproxCc r₀)
      (fun m z => add_nonneg (mul_nonneg (by norm_num) (ballApprox_nonneg _ m z))
        (mul_nonneg (by norm_num) (ballApprox_nonneg _ m z)))
      (fun z m₁ m₂ hm => add_le_add
        (mul_le_mul_of_nonneg_left (ballApprox_mono r₀ z hm) (by norm_num))
        (mul_le_mul_of_nonneg_left (ballApprox_mono (110 / 100) z hm) (by norm_num)))
      (boosted_eq_iSup_approx hr₀_lt110) hs
  have hboost_transfer := pairMeasure_unitCube01_le_of_iSup_Cc (w := ajBoostedWeight r₀)
    hq_Icc.1 (by norm_num) h1_ψ.1 h1_ψ.2.2.1 hdens hweak_ψ hstat
    (hr₀_bound (Y ∘ ψ) (R ∘ ψ) a ha h1_ψ.1 h1_ψ.2.1 h1_ψ.2.2.1 h1_ψ.2.2.2.1 h1_ψ.2.2.2.2.1 hE_comp_ψ)
    (f := boostedApproxCc r₀)
    (fun m z => add_nonneg (mul_nonneg (by norm_num) (ballApprox_nonneg _ m z))
      (mul_nonneg (by norm_num) (ballApprox_nonneg _ m z)))
    (fun z m₁ m₂ hm => add_le_add
      (mul_le_mul_of_nonneg_left (ballApprox_mono r₀ z hm) (by norm_num))
      (mul_le_mul_of_nonneg_left (ballApprox_mono (110 / 100) z hm) (by norm_num)))
    (fun m z => by
      change 7 * ballApprox r₀ m z + 2 * ballApprox (110 / 100) m z ≤ ajBoostedWeight r₀ ‖z‖
      unfold ajBoostedWeight twoStepOpenWeight
      by_cases h1' : ‖z‖ < r₀
      · simp only [h1', ↓reduceIte]
        linarith [ballApprox_le_one r₀ m z, ballApprox_le_one (110 / 100) m z]
      · by_cases h2 : ‖z‖ < 110 / 100
        · simp only [h1', h2, ↓reduceIte]
          push Not at h1'
          rw [ballApprox_zero_of_ge m h1']
          linarith [ballApprox_le_one (110 / 100) m z]
        · simp only [h1', h2, ↓reduceIte]
          push Not at h1' h2
          rw [ballApprox_zero_of_ge m h1', ballApprox_zero_of_ge m h2]; norm_num)
    (boosted_eq_iSup_approx hr₀_lt110)
  have hzero_meas : ∀ s : Set E4, MeasurableSet s →
      Measurable (fun X : CountingConfig => pairCountInSet X s indZero) :=
    fun _ hs => measurable_pairCountInSet_indZero hs
  have hsphere_meas : ∀ s : Set E4, MeasurableSet s →
      Measurable (fun X : CountingConfig => pairCountInSet X s indUnitSphere) :=
    fun _ hs => measurable_pairCountInSet_indUnitSphere hs
  have h9C_2U_pt : ∀ z : E4,
      9 * indZero z + 2 * indUnitSphere z ≤ ENNReal.ofReal (ajBoostedWeight r₀ ‖z‖) := by
    intro z
    unfold indZero indUnitSphere ajBoostedWeight twoStepOpenWeight
    by_cases hz0 : z = 0
    · subst hz0
      have hn1 : ¬ (‖(0 : E4)‖ = 1) := by simp
      rw [Set.indicator_of_mem (Set.mem_singleton _), Set.indicator_of_notMem hn1]
      simp only [norm_zero, hr₀_pos, ↓reduceIte, mul_one, mul_zero, add_zero]
      norm_num
    · have hm0 : z ∉ ({(0 : E4)} : Set E4) := hz0
      rw [Set.indicator_of_notMem hm0, mul_zero, zero_add]
      by_cases hz1 : ‖z‖ = 1
      · rw [Set.indicator_of_mem (show z ∈ {w : E4 | ‖w‖ = 1} from hz1), mul_one, hz1]
        have hnotr : ¬ ((1 : ℝ) < r₀) := by linarith
        have hlt110 : (1 : ℝ) < 110 / 100 := by norm_num
        simp only [hnotr, hlt110, ↓reduceIte]
        norm_num
      · rw [Set.indicator_of_notMem (show z ∉ {w : E4 | ‖w‖ = 1} from hz1), mul_zero]
        positivity
  have h9C_2U_uc :
      9 * pairMeasure μ indZero hzero_meas unitCube01 +
        2 * pairMeasure μ indUnitSphere hsphere_meas unitCube01 ≤
        ENNReal.ofReal q * ENNReal.ofReal (18 / 10 : ℝ) := by
    refine le_trans ?_ hboost_transfer.1
    have h9m : Measurable (fun X : CountingConfig => 9 * pairCountInSet X unitCube01 indZero) :=
      measurable_const.mul (hzero_meas unitCube01 measurableSet_unitCube01)
    rw [pairMeasure_apply μ indZero hzero_meas measurableSet_unitCube01,
      pairMeasure_apply μ indUnitSphere hsphere_meas measurableSet_unitCube01,
      pairMeasure_apply μ _ hboost_meas measurableSet_unitCube01,
      ← lintegral_const_mul _ (hzero_meas unitCube01 measurableSet_unitCube01),
      ← lintegral_const_mul _ (hsphere_meas unitCube01 measurableSet_unitCube01),
      ← lintegral_add_left h9m]
    refine lintegral_mono fun X => ?_
    unfold pairCountInSet
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ unitCube01
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      calc 9 * ((X.mult x : ℝ≥0∞) * otherSum indZero X x) +
            2 * ((X.mult x : ℝ≥0∞) * otherSum indUnitSphere X x)
          = (X.mult x : ℝ≥0∞) * (9 * otherSum indZero X x + 2 * otherSum indUnitSphere X x) := by ring
        _ ≤ (X.mult x : ℝ≥0∞) * otherSum (fun z => ENNReal.ofReal (ajBoostedWeight r₀ ‖z‖)) X x := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            unfold otherSum
            rw [mul_add, mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
            calc 9 * (((X.mult x - 1 : ℕ) : ℝ≥0∞) * indZero 0) +
                  (∑' y : E4, 9 * if y ≠ x then (X.mult y : ℝ≥0∞) * indZero (y - x) else 0) +
                  (2 * (((X.mult x - 1 : ℕ) : ℝ≥0∞) * indUnitSphere 0) +
                  (∑' y : E4, 2 * if y ≠ x then (X.mult y : ℝ≥0∞) * indUnitSphere (y - x) else 0))
                = ((X.mult x - 1 : ℕ) : ℝ≥0∞) * (9 * indZero 0 + 2 * indUnitSphere 0) +
                  ∑' y : E4, ((9 * if y ≠ x then (X.mult y : ℝ≥0∞) * indZero (y - x) else 0) +
                    (2 * if y ≠ x then (X.mult y : ℝ≥0∞) * indUnitSphere (y - x) else 0)) := by
                  rw [tsum_add]; ring
              _ ≤ ((X.mult x - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (ajBoostedWeight r₀ ‖(0 : E4)‖) +
                  ∑' y : E4, if y ≠ x then (X.mult y : ℝ≥0∞) * ENNReal.ofReal (ajBoostedWeight r₀ ‖y - x‖) else 0 := by
                  refine add_le_add (mul_le_mul_of_nonneg_left (h9C_2U_pt 0) (by positivity)) (tsum_le_tsum fun y => ?_)
                  by_cases hyx : y = x
                  · simp [hyx]
                  · simp only [hyx, ne_eq, not_false_eq_true, ↓reduceIte]
                    calc 9 * ((X.mult y : ℝ≥0∞) * indZero (y - x)) + 2 * ((X.mult y : ℝ≥0∞) * indUnitSphere (y - x))
                        = (X.mult y : ℝ≥0∞) * (9 * indZero (y - x) + 2 * indUnitSphere (y - x)) := by ring
                      _ ≤ _ := mul_le_mul_of_nonneg_left (h9C_2U_pt (y - x)) (by positivity)
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simp
  have hzero_lt_top : pairMeasure μ indZero hzero_meas unitCube01 < ⊤ := by
    have hle : pairMeasure μ indZero hzero_meas unitCube01 ≤
        9 * pairMeasure μ indZero hzero_meas unitCube01 + 2 * pairMeasure μ indUnitSphere hsphere_meas unitCube01 := by
      refine le_trans ?_ le_self_add
      calc pairMeasure μ indZero hzero_meas unitCube01
          = 1 * pairMeasure μ indZero hzero_meas unitCube01 := (one_mul _).symm
        _ ≤ 9 * pairMeasure μ indZero hzero_meas unitCube01 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact lt_of_le_of_lt (le_trans hle h9C_2U_uc) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hsphere_lt_top : pairMeasure μ indUnitSphere hsphere_meas unitCube01 < ⊤ := by
    have hle : pairMeasure μ indUnitSphere hsphere_meas unitCube01 ≤
        9 * pairMeasure μ indZero hzero_meas unitCube01 + 2 * pairMeasure μ indUnitSphere hsphere_meas unitCube01 := by
      refine le_trans ?_ le_add_self
      calc pairMeasure μ indUnitSphere hsphere_meas unitCube01
          = 1 * pairMeasure μ indUnitSphere hsphere_meas unitCube01 := (one_mul _).symm
        _ ≤ 2 * pairMeasure μ indUnitSphere hsphere_meas unitCube01 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact lt_of_le_of_lt (le_trans hle h9C_2U_uc) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hzero_smul_uc : pairMeasure μ indZero hzero_meas =
      pairMeasure μ indZero hzero_meas unitCube01 • volume := by
    have : (pairMeasure μ indZero hzero_meas).IsAddLeftInvariant :=
      pairMeasure_isAddLeftInvariant hstat indZero hzero_meas
    have hball_lt : pairMeasure μ indZero hzero_meas (Metric.ball (0 : E4) (1 / 4)) < ⊤ := by
      have hshift : (fun y : E4 => halfVec + y) '' Metric.ball (0 : E4) (1 / 4) ⊆ unitCube01 := by
        rintro _ ⟨y, hy, rfl⟩
        rw [Metric.mem_ball, dist_zero_right] at hy
        intro i
        have h1' := abs_lt.mp (lt_of_le_of_lt (PiLp.norm_apply_le y i) hy)
        have hh : halfVec i = (1 / 2 : ℝ) := by simp [halfVec]
        change 0 ≤ halfVec i + y i ∧ halfVec i + y i < 1
        rw [hh]; constructor <;> linarith
      have heq_pre : (fun y : E4 => halfVec + y) '' Metric.ball (0 : E4) (1 / 4) =
          (fun z : E4 => (-halfVec) + z) ⁻¹' Metric.ball (0 : E4) (1 / 4) := by
        ext z; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨y, hy, heq⟩ => by rw [← heq]; simpa using hy, fun hz => ⟨(-halfVec) + z, hz, by abel⟩⟩
      calc pairMeasure μ indZero hzero_meas (Metric.ball (0 : E4) (1 / 4))
          = pairMeasure μ indZero hzero_meas ((fun z : E4 => (-halfVec) + z) ⁻¹' Metric.ball (0 : E4) (1 / 4)) := by
            rw [measure_preimage_add]
        _ = pairMeasure μ indZero hzero_meas ((fun y : E4 => halfVec + y) '' Metric.ball (0 : E4) (1 / 4)) := by
            rw [heq_pre]
        _ ≤ pairMeasure μ indZero hzero_meas unitCube01 := measure_mono hshift
        _ < ⊤ := hzero_lt_top
    exact addLeftInvariant_eq_smul_volume_of_ball_lt_top _ (by norm_num : (0 : ℝ) < 1 / 4) hball_lt
  have hsphere_smul_uc : pairMeasure μ indUnitSphere hsphere_meas =
      pairMeasure μ indUnitSphere hsphere_meas unitCube01 • volume := by
    have : (pairMeasure μ indUnitSphere hsphere_meas).IsAddLeftInvariant :=
      pairMeasure_isAddLeftInvariant hstat indUnitSphere hsphere_meas
    have hball_lt : pairMeasure μ indUnitSphere hsphere_meas (Metric.ball (0 : E4) (1 / 4)) < ⊤ := by
      have hshift : (fun y : E4 => halfVec + y) '' Metric.ball (0 : E4) (1 / 4) ⊆ unitCube01 := by
        rintro _ ⟨y, hy, rfl⟩
        rw [Metric.mem_ball, dist_zero_right] at hy
        intro i
        have h1' := abs_lt.mp (lt_of_le_of_lt (PiLp.norm_apply_le y i) hy)
        have hh : halfVec i = (1 / 2 : ℝ) := by simp [halfVec]
        change 0 ≤ halfVec i + y i ∧ halfVec i + y i < 1
        rw [hh]; constructor <;> linarith
      have heq_pre : (fun y : E4 => halfVec + y) '' Metric.ball (0 : E4) (1 / 4) =
          (fun z : E4 => (-halfVec) + z) ⁻¹' Metric.ball (0 : E4) (1 / 4) := by
        ext z; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨y, hy, heq⟩ => by rw [← heq]; simpa using hy, fun hz => ⟨(-halfVec) + z, hz, by abel⟩⟩
      calc pairMeasure μ indUnitSphere hsphere_meas (Metric.ball (0 : E4) (1 / 4))
          = pairMeasure μ indUnitSphere hsphere_meas ((fun z : E4 => (-halfVec) + z) ⁻¹' Metric.ball (0 : E4) (1 / 4)) := by
            rw [measure_preimage_add]
        _ = pairMeasure μ indUnitSphere hsphere_meas ((fun y : E4 => halfVec + y) '' Metric.ball (0 : E4) (1 / 4)) := by
            rw [heq_pre]
        _ ≤ pairMeasure μ indUnitSphere hsphere_meas unitCube01 := measure_mono hshift
        _ < ⊤ := hsphere_lt_top
    exact addLeftInvariant_eq_smul_volume_of_ball_lt_top _ (by norm_num : (0 : ℝ) < 1 / 4) hball_lt
  let C : ℝ := (pairMeasure μ indZero hzero_meas unitCube01).toReal / q
  let U : ℝ := (pairMeasure μ indUnitSphere hsphere_meas unitCube01).toReal / q
  have hC_nn : 0 ≤ C := div_nonneg ENNReal.toReal_nonneg hq_pos.le
  have hU_nn : 0 ≤ U := div_nonneg ENNReal.toReal_nonneg hq_pos.le
  have hboost_ineq : 9 * C + 2 * U ≤ 18 / 10 := by
    have hreal := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne h9C_2U_uc
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) hzero_lt_top.ne)
        (ENNReal.mul_ne_top (by norm_num) hsphere_lt_top.ne),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hq_pos.le, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 18 / 10)] at hreal
    have h9 : (9 : ℝ≥0∞).toReal = 9 := by norm_num
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h9, h2] at hreal
    have hqC : q * C = (pairMeasure μ indZero hzero_meas unitCube01).toReal := by
      dsimp only [C]; field_simp [hq_pos.ne']
    have hqU : q * U = (pairMeasure μ indUnitSphere hsphere_meas unitCube01).toReal := by
      dsimp only [U]; field_simp [hq_pos.ne']
    nlinarith
  have hzero_smul : pairMeasure μ indZero hzero_meas = ENNReal.ofReal (q * C) • volume := by
    have hqC : q * C = (pairMeasure μ indZero hzero_meas unitCube01).toReal := by
      dsimp only [C]; field_simp [hq_pos.ne']
    rw [hqC, ENNReal.ofReal_toReal hzero_lt_top.ne]
    exact hzero_smul_uc
  have hsphere_smul : pairMeasure μ indUnitSphere hsphere_meas = ENNReal.ofReal (q * U) • volume := by
    have hqU : q * U = (pairMeasure μ indUnitSphere hsphere_meas unitCube01).toReal := by
      dsimp only [U]; field_simp [hq_pos.ne']
    rw [hqU, ENNReal.ofReal_toReal hsphere_lt_top.ne]
    exact hsphere_smul_uc
  refine ⟨φ', q, A_ka, hφ'_mono, hcomp_lim, hA_ka_nn, hA_ka_le_E, ?_⟩
  intro L _ _ hae_L
  exact ⟨C, U, build_stationaryLatticeData hweak.1 ha hq_ge_half hC_nn hU_nn hA_ka_nn hboost_ineq
    hstat hcount_sq_int hintensity_eq hka_meas hka_smul hzero_meas hzero_smul hsphere_meas hsphere_smul
    L hae_L⟩

end LocalSqDist
