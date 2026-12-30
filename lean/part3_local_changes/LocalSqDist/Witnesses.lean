-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalSqDist.Defs

@[expose] public section

/-!
# Concrete Non-Vacuous Witnesses for the paper

Verifies that our core objects (`D4`, `P4`, `A4Set`, `tetraH`, `CountingConfig`, `recenteredLaw`,
`distInt`, `SatisfiesHyp1`, `IsFiniteBenchmarkMixture`, `energyD4`) are genuinely populated,
non-degenerate, and match their intended mathematical definitions:
- concrete roots and distance witnesses for `D4`, `P4`, `tetraH`, `A4Set`, `distInt`;
- Gaussian summability on `P4` and `D4` and strict positivity `0 < energyD4 a`;
- continuity of `shiftListToConfig` and `IsProbabilityMeasure` for `uniformBallMeasure` and
  `recenteredLaw`;
- a concrete nonzero finite-benchmark positive mixture (`Measure.dirac 1`);
- centered-ball density `1/2` of `D4Config` and a concrete sequence satisfying `SatisfiesHyp1`.
-/

namespace LocalSqDist

open Filter MeasureTheory Topology
open scoped ENNReal

/-- `0 ∈ D₄`. -/
theorem zero_mem_D4 : (0 : E4) ∈ D4 := by
  refine ⟨fun _ => ⟨0, by simp⟩, ⟨0, by simp⟩⟩

/-- `(1, 1, 0, 0) ∈ D₄` has squared norm `2`. -/
noncomputable def d4Root01 : E4 :=
  stdBasis4 0 + stdBasis4 1

theorem d4Root01_mem_D4 : d4Root01 ∈ D4 := by
  constructor
  · intro i
    fin_cases i
    · exact ⟨1, by simp [d4Root01, stdBasis4]⟩
    · exact ⟨1, by simp [d4Root01, stdBasis4]⟩
    · exact ⟨0, by simp [d4Root01, stdBasis4]⟩
    · exact ⟨0, by simp [d4Root01, stdBasis4]⟩
  · refine ⟨1, ?_⟩
    simp [d4Root01, stdBasis4, Fin.sum_univ_four]
    norm_num

theorem d4Root01_norm_sq : ‖d4Root01‖ ^ 2 = 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [d4Root01, stdBasis4, Fin.sum_univ_four]
  norm_num

/-- `D4` is contained in `P4`. -/
theorem D4_subset_P4 : D4 ⊆ P4 := fun _ hx => Or.inl hx.1

/-- `halfVec = (1/2, 1/2, 1/2, 1/2)` belongs to `P4 \ D4` and has norm `1`. -/
theorem halfVec_mem_P4 : halfVec ∈ P4 :=
  Or.inr fun _ => ⟨0, by simp [halfVec]⟩

theorem halfVec_not_mem_D4 : halfVec ∉ D4 := by
  intro h
  obtain ⟨k, hk⟩ := h.1 0
  have h0 : halfVec 0 = (1 / 2 : ℝ) := by simp [halfVec]
  rw [h0] at hk
  have : (2 : ℝ) * (k : ℝ) = 1 := by linarith
  have h2 : (2 : ℤ) * k = 1 := by exact_mod_cast this
  omega

theorem halfVec_norm_sq : ‖halfVec‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [halfVec]
  norm_num

/-- All four vertices of `tetraH` lie in `P4`, and distinct vertices are at distance `1`. -/
theorem tetraH_mem_P4 (i : Fin 4) : tetraH i ∈ P4 := by
  fin_cases i
  · exact Or.inl fun _ => ⟨0, by simp [tetraH]⟩
  · refine Or.inl fun j => ?_
    fin_cases j <;> simp [tetraH, stdBasis4]
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  · exact halfVec_mem_P4
  · refine Or.inr fun j => ?_
    fin_cases j
    · exact ⟨0, by simp [tetraH, halfVec, stdBasis4]⟩
    · exact ⟨-1, by simp [tetraH, halfVec, stdBasis4]; norm_num⟩
    · exact ⟨0, by simp [tetraH, halfVec, stdBasis4]⟩
    · exact ⟨0, by simp [tetraH, halfVec, stdBasis4]⟩

theorem tetraH_pairwise_dist (i j : Fin 4) (hij : i ≠ j) :
    ‖tetraH i - tetraH j‖ ^ 2 = 1 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (rw [EuclideanSpace.norm_sq_eq]
       simp [tetraH, halfVec, stdBasis4, Fin.sum_univ_four]
       norm_num)
    | (rw [EuclideanSpace.norm_sq_eq]
       simp [tetraH, halfVec, stdBasis4])

/-- `(1, -1, 0, 0, 0) ∈ A₄` is a nonzero vector of squared norm `2`. -/
noncomputable def a4Root01 : E5 :=
  EuclideanSpace.single 0 (1 : ℝ) - EuclideanSpace.single 1 (1 : ℝ)

theorem a4Root01_mem_A4Set : a4Root01 ∈ A4Set := by
  constructor
  · intro i
    fin_cases i
    · exact ⟨1, by simp [a4Root01]⟩
    · exact ⟨-1, by simp [a4Root01]⟩
    · exact ⟨0, by simp [a4Root01]⟩
    · exact ⟨0, by simp [a4Root01]⟩
    · exact ⟨0, by simp [a4Root01]⟩
  · simp [a4Root01]

theorem a4Root01_norm_sq : ‖a4Root01‖ ^ 2 = 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rw [Fin.sum_univ_five]
  simp [a4Root01]
  norm_num

/-- `distInt` vanishes on integers and equals `1/2` at `1/2`. -/
theorem distInt_int (k : ℤ) : distInt (k : ℝ) = 0 := by
  simp [distInt]

theorem distInt_half : distInt (1 / 2 : ℝ) = 1 / 2 := by
  unfold distInt
  have hround : round (1 / 2 : ℝ) = 1 := by
    rw [round_eq]
    norm_num
  rw [hround]
  norm_num

/-- `D4` is locally finite. -/
theorem D4_locallyFinite : IsLocallyFiniteSet D4 := by
  intro R
  let bound : ℤ := Int.ceil (max R 0) + 1
  let box : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-bound) bound
  let embed : (Fin 4 → ℤ) → E4 := fun k => (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i => (k i : ℝ))
  refine (box.image embed).finite_toSet.subset fun x hx => ?_
  rcases hx with ⟨⟨hint, _⟩, hball⟩
  rw [Metric.mem_ball, dist_zero_right] at hball
  choose k hk using hint
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨k, ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hxi : |(k i : ℝ)| ≤ ‖x‖ := by
      rw [← hk i]
      exact PiLp.norm_apply_le x i
    have hlt : |(k i : ℝ)| < max R 0 := lt_of_le_of_lt hxi (lt_of_lt_of_le hball (le_max_left R 0))
    have hle : (k i : ℝ) ≤ (bound : ℝ) := by
      have h1 : (k i : ℝ) ≤ max R 0 := le_of_lt (lt_of_le_of_lt (le_abs_self _) hlt)
      have h2 : max R 0 ≤ (Int.ceil (max R 0) : ℝ) := Int.le_ceil _
      push_cast [bound]
      linarith
    have hge : (-bound : ℝ) ≤ (k i : ℝ) := by
      have h1 : -(max R 0) ≤ (k i : ℝ) := by
        have := neg_abs_le (k i : ℝ)
        linarith [lt_of_le_of_lt (abs_nonneg _) hlt]
      have h2 : max R 0 ≤ (Int.ceil (max R 0) : ℝ) := Int.le_ceil _
      push_cast [bound]
      linarith
    exact ⟨by exact_mod_cast hge, by exact_mod_cast hle⟩
  · ext i
    exact (hk i).symm

/-- Canonical counting measure of `D₄`, non-vacuously supported at `0` and `d4Root01`. -/
noncomputable def D4Config : CountingConfig :=
  CountingConfig.ofSet D4 D4_locallyFinite

theorem D4Config_mult_zero : D4Config.mult 0 = 1 := by
  simp [D4Config, CountingConfig.ofSet, zero_mem_D4]

theorem D4Config_isRigidCopyOfD4 : D4Config.IsRigidCopyOfD4 := by
  refine ⟨LinearIsometryEquiv.refl ℝ E4, 0, fun x => ?_⟩
  simp only [D4Config, CountingConfig.ofSet]
  by_cases hx : x ∈ D4
  · simp [hx]
  · simp [hx]

/-- Every list of points from `D₄` has zero global near-integral failures and zero `J_L`
exceptional pairs at every step bound `L`. -/
theorem D4_list_zero_exceptional (Y : List E4) (hY : ∀ i : Fin Y.length, Y[i] ∈ D4) (L : ℝ) :
    globalNearIntFailCount Y = 0 ∧ exceptionalPairCount Y L = 0 := by
  have hsq : ∀ x ∈ D4, ∀ y ∈ D4, ∃ n : ℤ, ‖x - y‖ ^ 2 = (n : ℝ) := by
    intro x hx y hy
    choose kx hkx using hx.1
    choose ky hky using hy.1
    refine ⟨∑ i : Fin 4, (kx i - ky i) ^ 2, ?_⟩
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hkx i, hky i, sq_abs]
  have heta : 0 < eta0 := by
    unfold eta0
    positivity
  constructor
  · unfold globalNearIntFailCount
    classical
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _
    obtain ⟨n, hn⟩ := hsq _ (hY p.1) _ (hY p.2)
    rw [hn, distInt_int]
    linarith
  · unfold exceptionalPairCount
    classical
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _
    rintro ⟨m, _, hgt⟩
    obtain ⟨n1, hn1⟩ := hsq _ (hY m) _ (hY p.2)
    obtain ⟨n2, hn2⟩ := hsq _ (hY p.1) _ (hY p.2)
    have hchg : sqDistChange Y[p.1] Y[m] Y[p.2] = ((n1 - n2 : ℤ) : ℝ) := by
      unfold sqDistChange
      push_cast
      linarith
    rw [hchg, distInt_int] at hgt
    linarith

/-- Non-vacuous witness that `ajDataRows` has 17 rows and `ajExtraCheckPieces` has 18 pieces. -/
theorem aj_data_counts : ajDataRows.length = 17 ∧ ajExtraCheckPieces.length = 18 := by
  decide

/-! ## Foundational Summability, Probability, and Density Witnesses -/

/-- 1D Gaussian summability on `ℤ` for every `c > 0`. -/
theorem summable_exp_neg_mul_sq_int {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) := by
  have hr : 0 ≤ Real.exp (-c) ∧ Real.exp (-c) < 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by linarith)⟩
  have hnat : Summable (fun n : ℕ => Real.exp (-c) ^ n) :=
    summable_geometric_of_lt_one hr.1 hr.2
  have h1 : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hnat
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases n with _ | m
      · norm_num
      · push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨h1, ?_⟩
  simpa using h1

/-- 4D Gaussian summability on `ℤ⁴` for every `c > 0`. -/
theorem summable_exp_neg_mul_sq_int4 {c : ℝ} (hc : 0 < c) :
    Summable (fun k : Fin 4 → ℤ =>
      Real.exp (-c * ∑ i : Fin 4, (k i : ℝ) ^ 2)) := by
  have h1 : Summable (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) :=
    summable_exp_neg_mul_sq_int hc
  have h2 : Summable (fun p : ℤ × ℤ =>
      Real.exp (-c * (p.1 : ℝ) ^ 2) * Real.exp (-c * (p.2 : ℝ) ^ 2)) :=
    h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have h4 : Summable (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
      (Real.exp (-c * (p.1.1 : ℝ) ^ 2) * Real.exp (-c * (p.1.2 : ℝ) ^ 2)) *
      (Real.exp (-c * (p.2.1 : ℝ) ^ 2) * Real.exp (-c * (p.2.2 : ℝ) ^ 2))) :=
    h2.mul_of_nonneg h2
      (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  let e : (Fin 4 → ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) :=
    { toFun := fun k => ((k 0, k 1), (k 2, k 3))
      invFun := fun p i => match i with
        | ⟨0, _⟩ => p.1.1
        | ⟨1, _⟩ => p.1.2
        | ⟨2, _⟩ => p.2.1
        | ⟨3, _⟩ => p.2.2
      left_inv := fun k => by ext i; fin_cases i <;> rfl
      right_inv := fun p => by rcases p with ⟨⟨a, b⟩, ⟨c', d⟩⟩; rfl }
  have heq : (fun k : Fin 4 → ℤ => Real.exp (-c * ∑ i : Fin 4, (k i : ℝ) ^ 2)) =
      (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
        (Real.exp (-c * (p.1.1 : ℝ) ^ 2) * Real.exp (-c * (p.1.2 : ℝ) ^ 2)) *
        (Real.exp (-c * (p.2.1 : ℝ) ^ 2) * Real.exp (-c * (p.2.2 : ℝ) ^ 2))) ∘ e := by
    funext k
    change Real.exp (-c * ∑ i : Fin 4, (k i : ℝ) ^ 2) =
      (Real.exp (-c * (k 0 : ℝ) ^ 2) * Real.exp (-c * (k 1 : ℝ) ^ 2)) *
      (Real.exp (-c * (k 2 : ℝ) ^ 2) * Real.exp (-c * (k 3 : ℝ) ^ 2))
    rw [Fin.sum_univ_four, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact h4.comp_injective e.injective

/-- Gaussian summability on the dual lattice `P₄` for every `a > 0`. -/
theorem summable_gaussian_P4 {a : ℝ} (ha : 0 < a) :
    Summable (fun v : P4 => gaussianKernel a v.1) := by
  have h2Z : ∀ v : P4, ∃ k : Fin 4 → ℤ, ∀ i : Fin 4, 2 * v.1 i = (k i : ℝ) := by
    intro v
    rcases v.2 with hInt | hHalf
    · choose k hk using hInt
      exact ⟨fun i => 2 * k i, fun i => by push_cast; linarith [hk i]⟩
    · choose k hk using hHalf
      exact ⟨fun i => 2 * k i + 1, fun i => by push_cast; linarith [hk i]⟩
  choose φ hφ using h2Z
  have hφ_inj : Function.Injective φ := by
    intro v w hvw
    apply Subtype.ext
    ext i
    have hv := hφ v i
    have hw := hφ w i
    rw [hvw] at hv
    linarith
  have hsum : Summable (fun k : Fin 4 → ℤ =>
      Real.exp (-(a / 4) * ∑ i : Fin 4, (k i : ℝ) ^ 2)) :=
    summable_exp_neg_mul_sq_int4 (by linarith)
  have hcomp := hsum.comp_injective hφ_inj
  refine hcomp.congr fun v => ?_
  simp only [Function.comp_apply, gaussianKernel, EuclideanSpace.norm_sq_eq]
  congr 1
  have hsq : ∑ i : Fin 4, (φ v i : ℝ) ^ 2 = 4 * ∑ i : Fin 4, ‖v.1 i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hφ v i, Real.norm_eq_abs, sq_abs]
    ring
  rw [hsq]
  ring

/-- Gaussian summability on the checkerboard lattice `D₄` for every `a > 0`. -/
theorem summable_gaussian_D4 {a : ℝ} (ha : 0 < a) :
    Summable (fun v : D4 => gaussianKernel a v.1) := by
  have hP := summable_gaussian_P4 ha
  let incl : D4 → P4 := fun v => ⟨v.1, D4_subset_P4 v.2⟩
  have hincl : Function.Injective incl := fun u v h => by
    apply Subtype.ext
    exact congrArg (fun x : P4 => x.1) h
  have hcomp : Summable (fun v : D4 => (fun w : P4 => gaussianKernel a w.1) (incl v)) :=
    hP.comp_injective hincl
  exact hcomp

/-- The checkerboard benchmark Gaussian energy `E_a(D)` is strictly positive for all `a > 0`. -/
theorem energyD4_pos {a : ℝ} (ha : 0 < a) : 0 < energyD4 a := by
  unfold energyD4 thetaD4 thetaLattice
  have hsum : Summable (fun v : D4 => gaussianKernel a v.1) := summable_gaussian_D4 ha
  let v0 : D4 := ⟨0, zero_mem_D4⟩
  let v1 : D4 := ⟨d4Root01, d4Root01_mem_D4⟩
  have hne : v0 ≠ v1 := by
    intro h
    have hval : (0 : E4) = d4Root01 := congrArg (fun x : D4 => x.1) h
    have hsq : ‖(0 : E4)‖ ^ 2 = ‖d4Root01‖ ^ 2 := congrArg (fun x : E4 => ‖x‖ ^ 2) hval
    rw [norm_zero, zero_pow two_ne_zero, d4Root01_norm_sq] at hsq
    norm_num at hsq
  have hpair : ∑ v ∈ ({v0, v1} : Finset D4), gaussianKernel a v.1 ≤
      ∑' v : D4, gaussianKernel a v.1 :=
    hsum.sum_le_tsum {v0, v1} (fun v _ => (Real.exp_pos _).le)
  rw [Finset.sum_pair hne] at hpair
  have hv0 : gaussianKernel a v0.1 = 1 := by
    change Real.exp (-a * ‖(0 : E4)‖ ^ 2) = 1
    simp
  have hv1 : 0 < gaussianKernel a v1.1 := Real.exp_pos _
  linarith

private theorem length_filter_eq_card_fin (Y : List E4) (p : E4 → Prop) [DecidablePred p] :
    (Y.filter (fun y => decide (p y))).length =
      (Finset.univ.filter (fun i : Fin Y.length => p Y[i])).card := by
  induction Y with
  | nil => simp
  | cons a l ih =>
    have hfin : (Finset.univ.filter (fun i : Fin (a :: l).length => p (a :: l)[i])).card =
        (if p a then 1 else 0) +
        (Finset.univ.filter (fun i : Fin l.length => p l[i])).card := by
      rw [Fin.univ_succ, Finset.filter_cons]
      by_cases ha : p a
      · simp [ha, Finset.filter_map, add_comm]
      · simp [ha, Finset.filter_map]
    rw [hfin, ← ih, List.filter_cons]
    by_cases ha : p a
    · simp [ha, add_comm]
    · simp [ha]

/-- Pairing `shiftListToConfig Y u` against any function `f` equals `∑_{i} f(Y[i] - u)`. -/
theorem shiftListToConfig_pairTest (Y : List E4) (u : E4) (f : E4 → ℝ) :
    (shiftListToConfig Y u).pairTest f = ∑ i : Fin Y.length, f (Y[i] - u) := by
  classical
  unfold CountingConfig.pairTest shiftListToConfig
  dsimp only
  let S : Finset E4 := (Y.map (fun y => y - u)).toFinset
  have hsupp : ∀ x : E4, x ∉ S →
      (((Y.filter (fun y => decide (y - u = x))).length : ℕ) : ℝ) * f x = 0 := by
    intro x hx
    have hemp : Y.filter (fun y => decide (y - u = x)) = [] := by
      by_contra hne
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
      rw [List.mem_filter, decide_eq_true_eq] at hy
      apply hx
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨y, hy.1, hy.2⟩
    simp [hemp]
  rw [tsum_eq_sum hsupp]
  calc ∑ x ∈ S, (((Y.filter (fun y => decide (y - u = x))).length : ℕ) : ℝ) * f x
      = ∑ x ∈ S, ((Finset.univ.filter (fun i : Fin Y.length => Y[i] - u = x)).card : ℝ) * f x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [length_filter_eq_card_fin Y (fun y => y - u = x)]
    _ = ∑ x ∈ S, ∑ i ∈ Finset.univ.filter (fun i : Fin Y.length => Y[i] - u = x), f (Y[i] - u) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_congr rfl (fun i hi => by
          rw [(Finset.mem_filter.mp hi).2])]
        simp [nsmul_eq_mul]
    _ = ∑ i : Fin Y.length, f (Y[i] - u) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin Y.length => Y[i] - u)]
        intro i _
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨Y[i], List.getElem_mem i.2, rfl⟩

/-- Translating a finite list `Y` by `-u` is continuous in `u` into the vague topology on
`CountingConfig`. -/
theorem continuous_shiftListToConfig (Y : List E4) :
    Continuous (shiftListToConfig Y) := by
  rw [continuous_induced_rng]
  refine continuous_pi fun f => ?_
  have heq : (fun a : E4 => ((fun X g => X.pairTest g.1) ∘ shiftListToConfig Y) a f) =
      fun u : E4 => ∑ i : Fin Y.length, f.1 (Y[i] - u) := by
    funext u
    exact shiftListToConfig_pairTest Y u f.1
  rw [heq]
  have hsum : ∀ s : Finset (Fin Y.length),
      Continuous (fun u : E4 => ∑ i ∈ s, f.1 (Y[i] - u)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using continuous_const
    · intro a s ha ih
      have : (fun u : E4 => ∑ i ∈ insert a s, f.1 (Y[i] - u)) =
          fun u : E4 => f.1 (Y[a] - u) + ∑ i ∈ s, f.1 (Y[i] - u) := by
        funext u
        exact Finset.sum_insert ha
      rw [this]
      exact (f.2.1.comp (continuous_const.sub continuous_id)).add ih
  exact hsum Finset.univ

/-- For every `R > 0`, `uniformBallMeasure R` is a probability measure on `E4`. -/
theorem isProbabilityMeasure_uniformBallMeasure {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (uniformBallMeasure R) := by
  constructor
  unfold uniformBallMeasure
  rw [FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  have hpos : volume (Metric.ball (0 : E4) R) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : E4) hR).ne'
  have hfin : volume (Metric.ball (0 : E4) R) ≠ ⊤ :=
    measure_ball_lt_top.ne
  exact ENNReal.inv_mul_cancel hpos hfin

/-- For every `R > 0` and finite list `Y`, `recenteredLaw Y R` is a probability measure. -/
theorem isProbabilityMeasure_recenteredLaw (Y : List E4) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (recenteredLaw Y R) := by
  have : IsProbabilityMeasure (uniformBallMeasure R) :=
    isProbabilityMeasure_uniformBallMeasure hR
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_shiftListToConfig Y).measurable.aemeasurable).mpr this

/-- The Dirac measure at `a = 1` is a valid nonzero finite-benchmark positive mixture. -/
theorem isFiniteBenchmarkMixture_dirac_one :
    IsFiniteBenchmarkMixture (Measure.dirac (1 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Measure.dirac_apply' _ measurableSet_Iic]
    simp
  · rw [Measure.dirac_apply' _ measurableSet_Ioi]
    simp
  · rw [setLIntegral_dirac (fun a => ENNReal.ofReal (energyD4 a)) (Set.Ioi (0 : ℝ))]
    simp [ENNReal.ofReal_lt_top]

/-- Unit half-open cube `[0, 1)⁴ ⊂ E4`. -/
private def unitCube4 : Set E4 :=
  {t : E4 | ∀ i : Fin 4, 0 ≤ t i ∧ t i < 1}

private theorem volume_unitCube4 : volume unitCube4 = 1 := by
  have hm : MeasurableSet (Set.univ.pi (fun _ : Fin 4 => Set.Ico (0 : ℝ) 1)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hpre : (@WithLp.toLp 2 (Fin 4 → ℝ)) ⁻¹' unitCube4 =
      Set.univ.pi (fun _ : Fin 4 => Set.Ico (0 : ℝ) 1) := by
    ext t
    simp [unitCube4]
  have hmeas : MeasurableSet unitCube4 := by
    have heq : unitCube4 = ⋂ i : Fin 4, (fun t : E4 => t i) ⁻¹' Set.Ico (0 : ℝ) 1 := by
      ext t
      simp [unitCube4]
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable
  rw [← (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage hmeas.nullMeasurableSet, hpre,
    MeasureTheory.volume_pi_pi]
  simp

/-- Disjointness of integer-shifted unit cubes. -/
private theorem unitCube4_shift_disjoint {x y : E4}
    (hx : ∀ i : Fin 4, ∃ k : ℤ, x i = (k : ℝ))
    (hy : ∀ i : Fin 4, ∃ k : ℤ, y i = (k : ℝ))
    (hxy : x ≠ y) :
    Disjoint ((fun t => x + t) '' unitCube4) ((fun t => y + t) '' unitCube4) := by
  rw [Set.disjoint_left]
  rintro z ⟨tx, htx, rfl⟩ ⟨ty, hty, heq⟩
  apply hxy
  ext i
  obtain ⟨kx, hkx⟩ := hx i
  obtain ⟨ky, hky⟩ := hy i
  have hcoord : x i + tx i = y i + ty i := by
    have := congrArg (fun v : E4 => v i) heq
    simpa using this.symm
  rw [hkx, hky] at hcoord
  have htxi := htx i
  have htyi := hty i
  have hlt1 : (kx : ℝ) - (ky : ℝ) < 1 := by linarith
  have hgt1 : (-1 : ℝ) < (kx : ℝ) - (ky : ℝ) := by linarith
  have hk1 : kx - ky < 1 := by exact_mod_cast hlt1
  have hk2 : -1 < kx - ky := by exact_mod_cast hgt1
  have hkeq : kx = ky := by omega
  rw [hkx, hky, hkeq]

/-- Two-cube fundamental cell of `D₄` at `x ∈ D₄`: `(x + [0,1)⁴) ∪ (x + e₀ + [0,1)⁴)`. -/
private noncomputable def d4Cell (x : E4) : Set E4 :=
  ((fun t => x + t) '' unitCube4) ∪ ((fun t => x + stdBasis4 0 + t) '' unitCube4)

private theorem measurableSet_unitCube4 : MeasurableSet unitCube4 := by
  have heq : unitCube4 = ⋂ i : Fin 4, (fun t : E4 => t i) ⁻¹' Set.Ico (0 : ℝ) 1 := by
    ext t
    simp [unitCube4]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable

private theorem add_stdBasis4_zero_int {x : E4} (hx : ∀ i : Fin 4, ∃ k : ℤ, x i = (k : ℝ)) :
    ∀ i : Fin 4, ∃ k : ℤ, (x + stdBasis4 0) i = (k : ℝ) := by
  intro i
  obtain ⟨k, hk⟩ := hx i
  by_cases hi : i = 0
  · subst hi
    refine ⟨k + 1, ?_⟩
    push_cast
    simp [stdBasis4, hk]
  · refine ⟨k, ?_⟩
    simp [stdBasis4, hi, hk]

private theorem volume_d4Cell (x : E4) (hx : x ∈ D4) : volume (d4Cell x) = 2 := by
  have hdisj : Disjoint ((fun t => x + t) '' unitCube4)
      ((fun t => x + stdBasis4 0 + t) '' unitCube4) := by
    apply unitCube4_shift_disjoint hx.1 (add_stdBasis4_zero_int hx.1)
    intro h
    have := congrArg (fun v : E4 => v 0) h
    simp [stdBasis4] at this
  have hm2 : MeasurableSet ((fun t => x + stdBasis4 0 + t) '' unitCube4) := by
    simpa [Set.image_add_left] using measurableSet_unitCube4.preimage (measurable_const_add _)
  unfold d4Cell
  rw [measure_union hdisj hm2]
  have hv1 : volume ((fun t => x + t) '' unitCube4) = 1 := by
    simpa [Set.image_add_left] using (measure_preimage_add volume (-x) unitCube4).trans volume_unitCube4
  have hv2 : volume ((fun t => x + stdBasis4 0 + t) '' unitCube4) = 1 := by
    simpa [Set.image_add_left] using
      (measure_preimage_add volume (-(x + stdBasis4 0)) unitCube4).trans volume_unitCube4
  rw [hv1, hv2]
  norm_num

private theorem d4Cell_pairwise_disjoint : Set.PairwiseDisjoint D4 d4Cell := by
  intro x hx y hy hxy
  have hx1 := add_stdBasis4_zero_int hx.1
  have hy1 := add_stdBasis4_zero_int hy.1
  have hparity : ∀ u ∈ D4, ∀ v ∈ D4, u ≠ v + stdBasis4 0 := by
    intro u hu v hv heq
    obtain ⟨mu, hmu⟩ := hu.2
    obtain ⟨mv, hmv⟩ := hv.2
    have hsum : (∑ i : Fin 4, u i) = (∑ i : Fin 4, v i) + 1 := by
      rw [heq]
      simp [Fin.sum_univ_four, stdBasis4]
      ring
    rw [hmu, hmv] at hsum
    have hint : 2 * mu = 2 * mv + 1 := by exact_mod_cast hsum
    omega
  unfold d4Cell
  refine Disjoint.union_left
    (Disjoint.union_right
      (unitCube4_shift_disjoint hx.1 hy.1 hxy)
      (unitCube4_shift_disjoint hx.1 hy1 (hparity x hx y hy)))
    (Disjoint.union_right
      (unitCube4_shift_disjoint hx1 hy.1 (Ne.symm (hparity y hy x hx)))
      (unitCube4_shift_disjoint hx1 hy1 (fun h => hxy (add_right_cancel h))))

private theorem d4Cell_dist_le (x z : E4) (hz : z ∈ d4Cell x) : ‖z - x‖ ≤ 3 := by
  rcases hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · have hsq : ‖x + t - x‖ ^ 2 ≤ 9 := by
      rw [add_sub_cancel_left, EuclideanSpace.norm_sq_eq]
      have hle : ∑ i : Fin 4, ‖t i‖ ^ 2 ≤ ∑ _i : Fin 4, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (ht i).1]
        nlinarith [(ht i).1, (ht i).2]
      have h4 : (∑ _i : Fin 4, (1 : ℝ)) = 4 := by norm_num
      linarith
    nlinarith [norm_nonneg (x + t - x)]
  · have hsq : ‖x + stdBasis4 0 + t - x‖ ^ 2 ≤ 9 := by
      have heq : x + stdBasis4 0 + t - x = stdBasis4 0 + t := by abel
      rw [heq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have h0 : ‖(stdBasis4 0 + t) 0‖ ^ 2 ≤ 4 := by
        have hv : (stdBasis4 0 + t) 0 = 1 + t 0 := by simp [stdBasis4]
        rw [hv, Real.norm_eq_abs, abs_of_nonneg (by linarith [(ht 0).1])]
        nlinarith [(ht 0).1, (ht 0).2]
      have h1 : ‖(stdBasis4 0 + t) 1‖ ^ 2 ≤ 1 := by
        have hv : (stdBasis4 0 + t) 1 = t 1 := by simp [stdBasis4]
        rw [hv, Real.norm_eq_abs, abs_of_nonneg (ht 1).1]
        nlinarith [(ht 1).1, (ht 1).2]
      have h2 : ‖(stdBasis4 0 + t) 2‖ ^ 2 ≤ 1 := by
        have hv : (stdBasis4 0 + t) 2 = t 2 := by simp [stdBasis4]
        rw [hv, Real.norm_eq_abs, abs_of_nonneg (ht 2).1]
        nlinarith [(ht 2).1, (ht 2).2]
      have h3 : ‖(stdBasis4 0 + t) 3‖ ^ 2 ≤ 1 := by
        have hv : (stdBasis4 0 + t) 3 = t 3 := by simp [stdBasis4]
        rw [hv, Real.norm_eq_abs, abs_of_nonneg (ht 3).1]
        nlinarith [(ht 3).1, (ht 3).2]
      linarith
    nlinarith [norm_nonneg (x + stdBasis4 0 + t - x)]

private theorem exists_d4Cell_mem (z : E4) : ∃ x ∈ D4, z ∈ d4Cell x := by
  let k : Fin 4 → ℤ := fun i => Int.floor (z i)
  let s : ℤ := ∑ i : Fin 4, k i
  by_cases hs : Even s
  · obtain ⟨m, hm⟩ := hs
    let x : E4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i => (k i : ℝ))
    refine ⟨x, ⟨fun i => ⟨k i, rfl⟩, ⟨m, ?_⟩⟩, Or.inl ⟨z - x, ?_, add_sub_cancel x z⟩⟩
    · have : (∑ i : Fin 4, (k i : ℝ)) = (s : ℝ) := by simp [s]
      change (∑ i : Fin 4, (k i : ℝ)) = 2 * (m : ℝ)
      rw [this, hm]
      push_cast
      ring
    · intro i
      change 0 ≤ z i - (k i : ℝ) ∧ z i - (k i : ℝ) < 1
      exact ⟨sub_nonneg.mpr (Int.floor_le (z i)),
        sub_lt_iff_lt_add'.mpr (by simpa [add_comm] using Int.lt_floor_add_one (z i))⟩
  · have hodd : Odd s := Int.not_even_iff_odd.mp hs
    obtain ⟨m, hm⟩ := hodd
    let k' : Fin 4 → ℤ := fun i => if i = 0 then k 0 - 1 else k i
    let x : E4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i => (k' i : ℝ))
    refine ⟨x, ⟨fun i => ⟨k' i, rfl⟩, ⟨m, ?_⟩⟩,
      Or.inr ⟨z - (x + stdBasis4 0), ?_, add_sub_cancel _ z⟩⟩
    · change (∑ i : Fin 4, (k' i : ℝ)) = 2 * (m : ℝ)
      have hsum : (∑ i : Fin 4, (k' i : ℝ)) = (s : ℝ) - 1 := by
        simp [k', s, Fin.sum_univ_four]
        ring
      rw [hsum, hm]
      push_cast
      ring
    · intro i
      have hxi : (x + stdBasis4 0) i = (k i : ℝ) := by
        fin_cases i <;> simp [x, k', stdBasis4]
      change 0 ≤ z i - (x + stdBasis4 0) i ∧ z i - (x + stdBasis4 0) i < 1
      rw [hxi]
      exact ⟨sub_nonneg.mpr (Int.floor_le (z i)),
        sub_lt_iff_lt_add'.mpr (by simpa [add_comm] using Int.lt_floor_add_one (z i))⟩

/-- Volume bounds on the count of `D₄` points in `B_R` for all `R > 3`. -/
theorem D4_countInBall_volume_bounds {R : ℝ} (_hR : 3 < R) :
    volume.real (Metric.ball (0 : E4) (R - 3)) ≤ 2 * (D4Config.countInBall R : ℝ) ∧
    2 * (D4Config.countInBall R : ℝ) ≤ volume.real (Metric.ball (0 : E4) (R + 3)) := by
  let S : Finset E4 := (D4Config.locallyFinite R).toFinset
  have hS_sub : ∀ x ∈ S, x ∈ D4 ∧ x ∈ Metric.ball (0 : E4) R := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    refine ⟨?_, hx.1⟩
    by_contra hnot
    exact hx.2 (by simp [D4Config, CountingConfig.ofSet, hnot])
  have hcount : (D4Config.countInBall R : ℝ) = (S.card : ℝ) := by
    unfold CountingConfig.countInBall
    have hsum : ∑ x ∈ S, D4Config.mult x = S.card := by
      calc ∑ x ∈ S, D4Config.mult x
          = ∑ _x ∈ S, (1 : ℕ) := Finset.sum_congr rfl fun x hx => by
              simp [D4Config, CountingConfig.ofSet, (hS_sub x hx).1]
        _ = S.card := by simp
    exact_mod_cast hsum
  have hmeas_cell : ∀ x : E4, MeasurableSet (d4Cell x) := fun x =>
    MeasurableSet.union
      (by simpa [Set.image_add_left] using measurableSet_unitCube4.preimage (measurable_const_add _))
      (by simpa [Set.image_add_left] using measurableSet_unitCube4.preimage (measurable_const_add _))
  have hunion_vol : volume (⋃ x ∈ S, d4Cell x) = (2 * S.card : ℝ≥0∞) := by
    rw [measure_biUnion_finset]
    · calc ∑ x ∈ S, volume (d4Cell x)
          = ∑ _x ∈ S, (2 : ℝ≥0∞) := Finset.sum_congr rfl fun x hx => volume_d4Cell x (hS_sub x hx).1
        _ = (S.card : ℝ≥0∞) * 2 := by simp [nsmul_eq_mul]
        _ = (2 * S.card : ℝ≥0∞) := mul_comm _ _
    · intro x hx y hy hxy
      exact d4Cell_pairwise_disjoint (hS_sub x hx).1 (hS_sub y hy).1 hxy
    · intro x _
      exact hmeas_cell x
  have hlower_sub : Metric.ball (0 : E4) (R - 3) ⊆ ⋃ x ∈ S, d4Cell x := by
    intro z hz
    obtain ⟨x, hxD, hzx⟩ := exists_d4Cell_mem z
    rw [Set.mem_iUnion₂]
    refine ⟨x, ?_, hzx⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, by simp [D4Config, CountingConfig.ofSet, hxD]⟩
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    have hzx' := d4Cell_dist_le x z hzx
    have htri : ‖x‖ ≤ ‖z‖ + ‖z - x‖ := by
      calc ‖x‖ = ‖z - (z - x)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖z‖ + ‖z - x‖ := norm_sub_le z (z - x)
    linarith
  have hupper_sub : (⋃ x ∈ S, d4Cell x) ⊆ Metric.ball (0 : E4) (R + 3) := by
    intro z hz
    rw [Set.mem_iUnion₂] at hz
    obtain ⟨x, hxS, hzx⟩ := hz
    have hxball := (hS_sub x hxS).2
    rw [Metric.mem_ball, dist_zero_right] at hxball ⊢
    have hzx' := d4Cell_dist_le x z hzx
    have htri : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by
      calc ‖z‖ = ‖x + (z - x)‖ := by rw [add_sub_cancel]
        _ ≤ ‖x‖ + ‖z - x‖ := norm_add_le x (z - x)
    linarith
  have h1 : volume (Metric.ball (0 : E4) (R - 3)) ≤ (2 * S.card : ℝ≥0∞) := by
    rw [← hunion_vol]
    exact measure_mono hlower_sub
  have h2 : (2 * S.card : ℝ≥0∞) ≤ volume (Metric.ball (0 : E4) (R + 3)) := by
    rw [← hunion_vol]
    exact measure_mono hupper_sub
  have hfin1 : (2 * S.card : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hfin2 : volume (Metric.ball (0 : E4) (R + 3)) ≠ ⊤ := measure_ball_lt_top.ne
  rw [hcount]
  constructor
  · have := ENNReal.toReal_mono hfin1 h1
    simpa [Measure.real, ENNReal.toReal_mul] using this
  · have := ENNReal.toReal_mono hfin2 h2
    simpa [Measure.real, ENNReal.toReal_mul] using this

/-- Ball volume scaling in `E4`: `vol(B_r) = r⁴ vol(B_1)` for `r ≥ 0`. -/
theorem volume_real_ball_E4 {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball (0 : E4) r) = r ^ 4 * volume.real (Metric.ball (0 : E4) 1) := by
  have hvol := EuclideanSpace.volume_ball (x := (0 : E4)) (r := r)
  have hvol1 := EuclideanSpace.volume_ball (x := (0 : E4)) (r := (1 : ℝ))
  simp only [Measure.real, hvol, hvol1, Fintype.card_fin]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal zero_le_one, one_pow, one_mul]

/-- The canonical checkerboard configuration `D4Config` has centered-ball density `1/2`. -/
theorem D4Config_hasDensity_half : D4Config.HasDensity (1 / 2 : ℝ) := by
  unfold CountingConfig.HasDensity
  have hvol1_pos : 0 < volume.real (Metric.ball (0 : E4) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hlo : Tendsto (fun R : ℝ => (1 / 2 : ℝ) * (1 - 3 / R) ^ 4) atTop (nhds (1 / 2 : ℝ)) := by
    have h3 : Tendsto (fun R : ℝ => (3 : ℝ) / R) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h1 : Tendsto (fun R : ℝ => (1 : ℝ) - 3 / R) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub h3
    have h2 : Tendsto (fun R : ℝ => (1 / 2 : ℝ) * (1 - 3 / R) ^ 4) atTop
        (nhds ((1 / 2 : ℝ) * (1 - 0) ^ 4)) :=
      tendsto_const_nhds.mul (h1.pow 4)
    simpa using h2
  have hhi : Tendsto (fun R : ℝ => (1 / 2 : ℝ) * (1 + 3 / R) ^ 4) atTop (nhds (1 / 2 : ℝ)) := by
    have h3 : Tendsto (fun R : ℝ => (3 : ℝ) / R) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h1 : Tendsto (fun R : ℝ => (1 : ℝ) + 3 / R) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add h3
    have h2 : Tendsto (fun R : ℝ => (1 / 2 : ℝ) * (1 + 3 / R) ^ 4) atTop
        (nhds ((1 / 2 : ℝ) * (1 + 0) ^ 4)) :=
      tendsto_const_nhds.mul (h1.pow 4)
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (3 : ℝ)] with R hR
    have hR0 : 0 < R := by linarith
    have hbd := (D4_countInBall_volume_bounds hR).1
    rw [volume_real_ball_E4 (by linarith : 0 ≤ R - 3)] at hbd
    rw [volume_real_ball_E4 hR0.le]
    have hdenom : 0 < R ^ 4 * volume.real (Metric.ball (0 : E4) 1) := by positivity
    rw [le_div_iff₀ hdenom]
    have hpow : (1 - 3 / R) ^ 4 * R ^ 4 = (R - 3) ^ 4 := by
      rw [← mul_pow]
      congr 1
      field_simp
    nlinarith
  · filter_upwards [eventually_gt_atTop (3 : ℝ)] with R hR
    have hR0 : 0 < R := by linarith
    have hbd := (D4_countInBall_volume_bounds hR).2
    rw [volume_real_ball_E4 (by linarith : 0 ≤ R + 3)] at hbd
    rw [volume_real_ball_E4 hR0.le]
    have hdenom : 0 < R ^ 4 * volume.real (Metric.ball (0 : E4) 1) := by positivity
    rw [div_le_iff₀ hdenom]
    have hpow : (1 + 3 / R) ^ 4 * R ^ 4 = (R + 3) ^ 4 := by
      rw [← mul_pow]
      congr 1
      field_simp
    nlinarith

/-- Length of `X.toListInBall R` equals `X.countInBall R`. -/
theorem toListInBall_length (X : CountingConfig) (R : ℝ) :
    (X.toListInBall R).length = X.countInBall R := by
  unfold CountingConfig.toListInBall CountingConfig.countInBall
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Every entry of `X.toListInBall R` lies in `Metric.ball 0 R` and has nonzero multiplicity. -/
theorem toListInBall_mem (X : CountingConfig) (R : ℝ) (i : Fin (X.toListInBall R).length) :
    (X.toListInBall R)[i] ∈ Metric.ball (0 : E4) R ∧
      X.mult ((X.toListInBall R)[i]) ≠ 0 := by
  have hmem : (X.toListInBall R)[i] ∈ X.toListInBall R := List.getElem_mem i.2
  have hmem' : (X.toListInBall R)[i] ∈
      (X.locallyFinite R).toFinset.toList.flatMap fun x => List.replicate (X.mult x) x := hmem
  rw [List.mem_flatMap] at hmem'
  obtain ⟨x, hx1, hx2⟩ := hmem'
  rw [Finset.mem_toList, Set.Finite.mem_toFinset] at hx1
  rw [List.mem_replicate] at hx2
  rw [hx2.2]
  exact hx1

/-- Concrete non-vacuous witness that checkerboard truncations `D₄ ∩ B_{R_j}` satisfy
hypothesis `(1)` (`SatisfiesHyp1`). -/
theorem D4Config_satisfiesHyp1 (R : ℕ → ℝ) (hRge : ∀ j, 4 ≤ R j) (hRtop : Tendsto R atTop atTop) :
    SatisfiesHyp1 (fun j => D4Config.toListInBall (R j)) R := by
  refine ⟨fun j => by linarith [hRge j], hRtop, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [toListInBall_length]
    have hbd := (D4_countInBall_volume_bounds (by linarith [hRge j] : 3 < R j)).1
    have hpos : 0 < volume.real (Metric.ball (0 : E4) (R j - 3)) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by linarith [hRge j])).ne'
        measure_ball_lt_top.ne
    intro h0
    rw [h0] at hbd
    norm_num at hbd
    linarith
  · intro j i
    exact (toListInBall_mem D4Config (R j) i).1
  · have hdens : Tendsto
        (fun j => ENNReal.ofReal
          (((D4Config.toListInBall (R j)).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j))))
        atTop (nhds (ENNReal.ofReal (1 / 2 : ℝ))) := by
      have h1 := D4Config_hasDensity_half.comp hRtop
      have h2 := (ENNReal.continuous_ofReal.tendsto (1 / 2 : ℝ)).comp h1
      refine h2.congr fun j => ?_
      simp [Function.comp_apply, toListInBall_length]
    rw [hdens.liminf_eq]
  · intro L _
    have hzero : ∀ j,
        (exceptionalPairCount (D4Config.toListInBall (R j)) L : ℝ) /
          (((D4Config.toListInBall (R j)).length : ℝ) ^ 2) = 0 := by
      intro j
      have hmemD : ∀ i : Fin (D4Config.toListInBall (R j)).length,
          (D4Config.toListInBall (R j))[i] ∈ D4 := by
        intro i
        set x : E4 := (D4Config.toListInBall (R j))[i]
        have hne : D4Config.mult x ≠ 0 := (toListInBall_mem D4Config (R j) i).2
        by_contra hnot
        have h0 : D4Config.mult x = 0 := by
          classical
          change (if x ∈ D4 then 1 else 0) = 0
          exact ite_eq_right_iff.mpr fun h => absurd h hnot
        exact hne h0
      rw [(D4_list_zero_exceptional _ hmemD L).2]
      simp
    simp only [hzero]
    exact tendsto_const_nhds

end LocalSqDist
