-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IntegralSquaredDist.Sec4GlobalGap
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Sequences

@[expose] public section

/-!
# Section 4 (Part B): Vague Subsequential Compactness and Proof of Theorem 2

Proves `theorem_2_proof` by contradiction:
- Center witnessing noncongruent configurations `X_k` at `0` with radii `k + 1 → ∞`.
- Uniform unit-ball count bound (`uniform_unit_ball_bound_of_unit_gap`) yields a vague
  subsequential limit `Y_∞` (counting configuration, translation bounded, convergence on all
  Schwartz tests, hence `HasUnitFourierGap Y_∞`, and persistence of `(1)` everywhere).
- `theorem_2_global_integral_proof` forces `Y_∞.IsRigidCopyOfD4`.
- Bijective convergence on an enlarged ball `B_{r₀ + 3}` transfers `NeighborSqDistErr · e₀` to
  every site of `Y_{σ j}` in `closedBall 0 r₀`, contradicting `InputH.one_ball_rigidity`.
-/

namespace IntegralSquaredDist

open Filter MeasureTheory Topology

section OneBallHelpers

open scoped FourierTransform RealInnerProductSpace

/-! ### Coordinate helpers and the 24 roots of `D₄` -/

private noncomputable def mkE4FromFn (f : Fin 4 → ℝ) : E4 :=
  mkE4 (f 0) (f 1) (f 2) (f 3)

@[simp]
private lemma mkE4FromFn_apply (f : Fin 4 → ℝ) (i : Fin 4) :
    mkE4FromFn f i = f i := by
  fin_cases i <;> simp [mkE4FromFn]

private lemma coord_sq_le_norm_sq (x : E4) (i : Fin 4) : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at h
  rw [← sq_abs (x i)]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

private lemma abs_coord_le_norm (x : E4) (i : Fin 4) : |x i| ≤ ‖x‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg x)]
  exact Real.sqrt_le_sqrt (coord_sq_le_norm_sq x i)

private lemma norm_add_three_le (a b c : E4) : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  linarith [norm_add_le (a + b) c, norm_add_le a b]

private def pairOfFin6 (c : Fin 6) : Fin 4 × Fin 4 :=
  if c.1 = 0 then (0, 1)
  else if c.1 = 1 then (0, 2)
  else if c.1 = 2 then (0, 3)
  else if c.1 = 3 then (1, 2)
  else if c.1 = 4 then (1, 3)
  else (2, 3)

private def signPairOfFin4 (d : Fin 4) : Bool × Bool :=
  if d.1 = 0 then (true, true)
  else if d.1 = 1 then (true, false)
  else if d.1 = 2 then (false, true)
  else (false, false)

private lemma pairOfFin6_lt (c : Fin 6) : (pairOfFin6 c).1 < (pairOfFin6 c).2 := by
  fin_cases c <;> simp [pairOfFin6]

private lemma pairOfFin6_injective : Function.Injective pairOfFin6 := by
  intro c₁ c₂ h
  fin_cases c₁ <;> fin_cases c₂ <;> simp_all [pairOfFin6]

private lemma signPairOfFin4_injective : Function.Injective signPairOfFin4 := by
  intro d₁ d₂ h
  fin_cases d₁ <;> fin_cases d₂ <;> simp_all [signPairOfFin4]

private def signInt (b : Bool) : ℤ := if b then 1 else -1

private def signReal (b : Bool) : ℝ := if b then 1 else -1

private lemma signInt_cast (b : Bool) : ((signInt b : ℤ) : ℝ) = signReal b := by
  cases b <;> simp [signInt, signReal]

private lemma signReal_sq (b : Bool) : (signReal b) ^ 2 = 1 := by
  cases b <;> norm_num [signReal]

private lemma signReal_ne_zero (b : Bool) : signReal b ≠ 0 := by
  cases b <;> norm_num [signReal]

private lemma signReal_inj {b₁ b₂ : Bool} (h : signReal b₁ = signReal b₂) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> first | rfl | (simp [signReal] at h; norm_num at h)

private def rootCoord (idx : Fin 6 × Fin 4) (i : Fin 4) : ℝ :=
  if i = (pairOfFin6 idx.1).1 then signReal (signPairOfFin4 idx.2).1
  else if i = (pairOfFin6 idx.1).2 then signReal (signPairOfFin4 idx.2).2
  else 0

private noncomputable def rootOf (idx : Fin 6 × Fin 4) : E4 :=
  mkE4FromFn (rootCoord idx)

private lemma sum_rootCoord (idx : Fin 6 × Fin 4) :
    (∑ i : Fin 4, rootCoord idx i) =
      signReal (signPairOfFin4 idx.2).1 + signReal (signPairOfFin4 idx.2).2 := by
  rcases idx with ⟨c, d⟩
  rw [Fin.sum_univ_four]
  fin_cases c <;> simp [rootCoord, pairOfFin6]

private lemma rootOf_mem_D4 (idx : Fin 6 × Fin 4) : rootOf idx ∈ D4 := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [rootOf, mkE4FromFn_apply]
    unfold rootCoord
    split_ifs
    · exact ⟨signInt (signPairOfFin4 idx.2).1, (signInt_cast _).symm⟩
    · exact ⟨signInt (signPairOfFin4 idx.2).2, (signInt_cast _).symm⟩
    · exact ⟨0, by norm_num⟩
  · simp_rw [rootOf, mkE4FromFn_apply]
    rw [sum_rootCoord]
    rcases idx with ⟨c, d⟩
    fin_cases d
    · refine ⟨1, ?_⟩; simp [signPairOfFin4, signReal]; norm_num
    · refine ⟨0, ?_⟩; simp [signPairOfFin4, signReal]
    · refine ⟨0, ?_⟩; simp [signPairOfFin4, signReal]
    · refine ⟨-1, ?_⟩; simp [signPairOfFin4, signReal]; norm_num

private lemma rootOf_norm_sq (idx : Fin 6 × Fin 4) : ‖rootOf idx‖ ^ 2 = 2 := by
  rcases idx with ⟨c, d⟩
  rw [norm_sq_E4]
  simp only [rootOf, mkE4FromFn_apply]
  fin_cases c <;> simp [rootCoord, pairOfFin6, signReal_sq] <;> norm_num

private lemma rootOf_norm (idx : Fin 6 × Fin 4) : ‖rootOf idx‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), rootOf_norm_sq]

private lemma rootOf_ne_zero (idx : Fin 6 × Fin 4) : rootOf idx ≠ 0 := by
  intro h
  have hsq := rootOf_norm_sq idx
  rw [h, norm_zero] at hsq
  norm_num at hsq

private lemma rootCoord_ne_zero_iff (idx : Fin 6 × Fin 4) (i : Fin 4) :
    rootCoord idx i ≠ 0 ↔ (i = (pairOfFin6 idx.1).1 ∨ i = (pairOfFin6 idx.1).2) := by
  unfold rootCoord
  by_cases h1 : i = (pairOfFin6 idx.1).1
  · simp [h1, signReal_ne_zero]
  · by_cases h2 : i = (pairOfFin6 idx.1).2
    · have hne : (pairOfFin6 idx.1).2 ≠ (pairOfFin6 idx.1).1 := ne_of_gt (pairOfFin6_lt idx.1)
      simp [h2, hne, signReal_ne_zero]
    · simp [h1, h2]

private lemma rootOf_injective : Function.Injective rootOf := by
  intro idx₁ idx₂ h
  have hcoord (i : Fin 4) : rootCoord idx₁ i = rootCoord idx₂ i := by
    have hi := congr_arg (fun v : E4 => v i) h
    simpa only [rootOf, mkE4FromFn_apply] using hi
  let a₁ := (pairOfFin6 idx₁.1).1
  let b₁ := (pairOfFin6 idx₁.1).2
  let a₂ := (pairOfFin6 idx₂.1).1
  let b₂ := (pairOfFin6 idx₂.1).2
  have hab₁ : a₁ < b₁ := pairOfFin6_lt idx₁.1
  have hab₂ : a₂ < b₂ := pairOfFin6_lt idx₂.1
  have ha₁_ne : rootCoord idx₂ a₁ ≠ 0 := by
    rw [← hcoord a₁, rootCoord_ne_zero_iff]; exact Or.inl rfl
  have hb₁_ne : rootCoord idx₂ b₁ ≠ 0 := by
    rw [← hcoord b₁, rootCoord_ne_zero_iff]; exact Or.inr rfl
  have ha₁_mem : a₁ = a₂ ∨ a₁ = b₂ := (rootCoord_ne_zero_iff idx₂ a₁).mp ha₁_ne
  have hb₁_mem : b₁ = a₂ ∨ b₁ = b₂ := (rootCoord_ne_zero_iff idx₂ b₁).mp hb₁_ne
  have ha₁_val : a₁.1 = a₂.1 ∨ a₁.1 = b₂.1 :=
    ha₁_mem.imp (congr_arg Fin.val) (congr_arg Fin.val)
  have hb₁_val : b₁.1 = a₂.1 ∨ b₁.1 = b₂.1 :=
    hb₁_mem.imp (congr_arg Fin.val) (congr_arg Fin.val)
  have hlt₁ : a₁.1 < b₁.1 := hab₁
  have hlt₂ : a₂.1 < b₂.1 := hab₂
  have hab_val : a₁.1 = a₂.1 ∧ b₁.1 = b₂.1 := by omega
  have ha_eq : a₁ = a₂ := Fin.ext hab_val.1
  have hb_eq : b₁ = b₂ := Fin.ext hab_val.2
  have hc_eq : idx₁.1 = idx₂.1 := pairOfFin6_injective (Prod.ext ha_eq hb_eq)
  have hba_ne : b₁ ≠ a₁ := ne_of_gt hab₁
  have hba₂_ne : b₁ ≠ (pairOfFin6 idx₂.1).1 := by
    change b₁ ≠ a₂; rw [← ha_eq]; exact hba_ne
  have hca := hcoord a₁
  unfold rootCoord at hca
  rw [if_pos (rfl : a₁ = (pairOfFin6 idx₁.1).1),
    if_pos (ha_eq : a₁ = (pairOfFin6 idx₂.1).1)] at hca
  have hs₁ : (signPairOfFin4 idx₁.2).1 = (signPairOfFin4 idx₂.2).1 := signReal_inj hca
  have hcb := hcoord b₁
  unfold rootCoord at hcb
  rw [if_neg (hba_ne : b₁ ≠ (pairOfFin6 idx₁.1).1),
    if_pos (rfl : b₁ = (pairOfFin6 idx₁.1).2),
    if_neg hba₂_ne,
    if_pos (hb_eq : b₁ = (pairOfFin6 idx₂.1).2)] at hcb
  have hs₂ : (signPairOfFin4 idx₁.2).2 = (signPairOfFin4 idx₂.2).2 := signReal_inj hcb
  have hd_eq : idx₁.2 = idx₂.2 := signPairOfFin4_injective (Prod.ext hs₁ hs₂)
  exact Prod.ext hc_eq hd_eq

open scoped Classical

/-! ### Translation invariance of counting-configuration properties -/

private def shiftEquiv (t : E4) : E4 ≃ E4 where
  toFun x := x - t
  invFun x := x + t
  left_inv x := sub_add_cancel x t
  right_inv x := add_sub_cancel_right x t

private lemma countInClosedBall_translate (X : CountingConfig) (t y : E4) (r : ℝ) :
    (X.translate t).countInClosedBall y r = X.countInClosedBall (y - t) r := by
  unfold CountingConfig.countInClosedBall
  refine Finset.sum_equiv (shiftEquiv t) (fun x => ?_) (fun _ _ => rfl)
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, shiftEquiv, Equiv.coe_fn_mk,
    Metric.mem_closedBall, dist_eq_norm, CountingConfig.translate]
  have hnorm : ‖x - t - (y - t)‖ = ‖x - y‖ := by congr 1; abel
  rw [hnorm]

private lemma isTranslationBounded_translate {X : CountingConfig}
    (htb : X.IsTranslationBounded) (t : E4) :
    (X.translate t).IsTranslationBounded := by
  rcases htb with ⟨M, hM⟩
  refine ⟨M, fun c => ?_⟩
  rw [countInClosedBall_translate]
  exact hM (c - t)

private lemma hasUnitFourierGap_translate {X : CountingConfig}
    (hgap : X.HasUnitFourierGap) (t : E4) :
    (X.translate t).HasUnitFourierGap := by
  intro ψ hψ
  let g : E4 → ℂ :=
    (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) ∘ (fun v : E4 => (-2 * Real.pi) * ⟪v, t⟫)
  have hg_arg : Function.HasTemperateGrowth (fun v : E4 => (-2 * Real.pi) * ⟪v, t⟫) :=
    (Function.HasTemperateGrowth.const (-2 * Real.pi)).fun_mul
      (Function.hasTemperateGrowth_inner_left t)
  have hg : g.HasTemperateGrowth := Complex.hasTemperateGrowth_exp_mul_I.comp hg_arg
  let ψ_t : SchwartzMap E4 ℂ := SchwartzMap.smulLeftCLM ℂ g ψ
  have hsupp : tsupport (ψ_t : E4 → ℂ) ⊆ Metric.ball (0 : E4) 1 :=
    (SchwartzMap.tsupport_smulLeftCLM_subset g ψ).trans (Set.inter_subset_left.trans hψ)
  have h0 : ψ_t 0 = ψ 0 := by
    rw [SchwartzMap.smulLeftCLM_apply_apply hg ψ 0]
    simp [g]
  have hfourier (y : E4) : 𝓕 (ψ_t : E4 → ℂ) y = 𝓕 (ψ : E4 → ℂ) (y + t) := by
    rw [Real.fourier_eq', Real.fourier_eq']
    congr 1; ext v
    simp only [ψ_t, SchwartzMap.smulLeftCLM_apply_apply hg, g, Function.comp_apply,
      smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 1; congr 1
    rw [inner_add_right]
    push_cast
    ring
  rw [← (shiftEquiv t).symm.tsum_eq]
  have hterm :
      (fun y : E4 => (((X.translate t).mult ((shiftEquiv t).symm y) : ℕ) : ℂ) *
        𝓕 (ψ : E4 → ℂ) ((shiftEquiv t).symm y)) =
      (fun y : E4 => (X.mult y : ℂ) * 𝓕 (ψ_t : E4 → ℂ) y) := by
    ext y
    change ((X.mult ((y + t) - t) : ℕ) : ℂ) * 𝓕 (ψ : E4 → ℂ) (y + t) =
      (X.mult y : ℂ) * 𝓕 (ψ_t : E4 → ℂ) y
    rw [add_sub_cancel_right, hfourier y]
  rw [hterm, hgap ψ_t hsupp, h0]

private lemma satisfiesCond1On_translate_neg {X : CountingConfig} {c : E4} {R : ℝ}
    (h : SatisfiesCond1On X (Metric.closedBall c R)) :
    SatisfiesCond1On (X.translate (-c)) (Metric.closedBall (0 : E4) R) := by
  have hmem_shift {x : E4} (hx : x ∈ Metric.closedBall (0 : E4) R) :
      x - (-c) ∈ Metric.closedBall c R := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_sub_cancel_right]
    exact hx
  refine ⟨fun x hx => h.1 (x - (-c)) (hmem_shift hx),
    fun x hx y hy hmx hmy hxy => ?_⟩
  have hxy' : x - (-c) ≠ y - (-c) := fun heq =>
    hxy (by simpa [sub_neg_eq_add] using heq)
  rcases h.2 (x - (-c)) (hmem_shift hx) (y - (-c)) (hmem_shift hy) hmx hmy hxy' with
    ⟨n, hn1, hdist⟩
  have hdiff : (x - (-c)) - (y - (-c)) = x - y := by abel
  rw [hdiff] at hdist
  exact ⟨n, hn1, hdist⟩

private lemma isRigidCopyOfD4_of_translate {X : CountingConfig} {t : E4}
    (h : (X.translate t).IsRigidCopyOfD4) : X.IsRigidCopyOfD4 := by
  rcases h with ⟨t₀, U, hmult⟩
  refine ⟨t₀ - t, U, fun x => ?_⟩
  have hx := hmult (x + t)
  change X.mult ((x + t) - t) =
    if x + t ∈ (fun v => t₀ + U v) '' D4 then 1 else 0 at hx
  rw [add_sub_cancel_right] at hx
  have hiff : x + t ∈ (fun v => t₀ + U v) '' D4 ↔
      x ∈ (fun v => (t₀ - t) + U v) '' D4 := by
    constructor
    · rintro ⟨v, hv, hv_eq⟩
      dsimp only at hv_eq
      refine ⟨v, hv, ?_⟩
      calc
        (t₀ - t) + U v = (t₀ + U v) - t := by abel
        _ = (x + t) - t := by rw [hv_eq]
        _ = x := add_sub_cancel_right x t
    · rintro ⟨v, hv, hv_eq⟩
      dsimp only at hv_eq
      refine ⟨v, hv, ?_⟩
      calc
        t₀ + U v = ((t₀ - t) + U v) + t := by abel
        _ = x + t := by rw [hv_eq]
  rw [hx]
  by_cases hmem : x ∈ (fun v => (t₀ - t) + U v) '' D4
  · rw [if_pos (hiff.mpr hmem), if_pos hmem]
  · rw [if_neg (fun hc => hmem (hiff.mp hc)), if_neg hmem]

/-! ### Unit-cube covering bound and Schwartz tail estimates -/

private noncomputable def gridIdx (x : E4) : Fin 4 → ℤ :=
  fun i => Int.floor (x i)

private noncomputable def cubeCenter (m : Fin 4 → ℤ) : E4 :=
  mkE4FromFn (fun i => (m i : ℝ) + 1 / 2)

private lemma mem_closedBall_cubeCenter (x : E4) :
    x ∈ Metric.closedBall (cubeCenter (gridIdx x)) 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hcoord (i : Fin 4) : (x i - cubeCenter (gridIdx x) i) ^ 2 ≤ 1 / 4 := by
    rw [cubeCenter, mkE4FromFn_apply]
    have h1 : ((gridIdx x i : ℤ) : ℝ) ≤ x i := Int.floor_le (x i)
    have h2 : x i < ((gridIdx x i : ℤ) : ℝ) + 1 := Int.lt_floor_add_one (x i)
    nlinarith
  have hsq : ‖x - cubeCenter (gridIdx x)‖ ^ 2 ≤ 1 := by
    rw [norm_sq_E4]
    simp only [PiLp.sub_apply]
    linarith [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
  nlinarith [norm_nonneg (x - cubeCenter (gridIdx x))]

private lemma countInClosedBall_le_of_unit_bound
    (X : CountingConfig) (M : ℕ) (hM : ∀ y : E4, X.countInClosedBall y 1 ≤ M)
    (y : E4) (r : ℝ) (_hr : 0 ≤ r) :
    X.countInClosedBall y r ≤ (2 * Nat.ceil r + 1) ^ 4 * M := by
  let K : ℕ := Nat.ceil r
  let I : Fin 4 → Finset ℤ :=
    fun i => Finset.Icc (Int.floor (y i) - (K : ℤ)) (Int.floor (y i) + (K : ℤ))
  let box : Finset (Fin 4 → ℤ) := Fintype.piFinset I
  have hcard_I (i : Fin 4) : (I i).card = 2 * K + 1 := by
    simp only [I, Int.card_Icc]; omega
  have hcard_box : box.card = (2 * K + 1) ^ 4 := by
    simp only [box, Fintype.card_piFinset, hcard_I, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  let S : Finset E4 := (X.finite_closedBall y r).toFinset
  have hmaps : ∀ x ∈ S, gridIdx x ∈ box := by
    intro x hxS
    have hx_ball : x ∈ Metric.closedBall y r := by
      simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hxS
      exact hxS.1
    rw [Metric.mem_closedBall, dist_eq_norm] at hx_ball
    rw [Fintype.mem_piFinset]
    intro i
    have h_abs : |x i - y i| ≤ r := by
      have h1 := abs_coord_le_norm (x - y) i
      simp only [PiLp.sub_apply] at h1
      exact h1.trans hx_ball
    have h_rK : r ≤ (K : ℝ) := Nat.le_ceil r
    have h_abs_bounds := abs_le.mp h_abs
    have h_fl_le : ((Int.floor (y i) : ℤ) : ℝ) ≤ y i := Int.floor_le (y i)
    have h_lt_fl : y i < ((Int.floor (y i) : ℤ) : ℝ) + 1 := Int.lt_floor_add_one (y i)
    rw [Finset.mem_Icc]
    refine ⟨Int.le_floor.mpr ?_, Int.floor_le_iff.mpr ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  have hfiber (m : Fin 4 → ℤ) : ∑ x ∈ S with gridIdx x = m, X.mult x ≤ M := by
    have hsub : S.filter (fun x => gridIdx x = m) ⊆
        (X.finite_closedBall (cubeCenter m) 1).toFinset := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hgm⟩
      simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hxS ⊢
      refine ⟨?_, hxS.2⟩
      rw [← hgm]
      exact mem_closedBall_cubeCenter x
    exact (Finset.sum_le_sum_of_subset hsub).trans (hM (cubeCenter m))
  unfold CountingConfig.countInClosedBall
  change ∑ x ∈ S, X.mult x ≤ (2 * K + 1) ^ 4 * M
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    ∑ m ∈ box, ∑ x ∈ S with gridIdx x = m, X.mult x
        ≤ ∑ _m ∈ box, M := Finset.sum_le_sum (fun m _ => hfiber m)
    _ = box.card * M := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
    _ = (2 * K + 1) ^ 4 * M := by rw [hcard_box]

private noncomputable def schwartzDecayConst (φ : SchwartzMap E4 ℂ) : ℝ :=
  SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 7 0 φ

private lemma schwartzDecayConst_nonneg (φ : SchwartzMap E4 ℂ) :
    0 ≤ schwartzDecayConst φ := by
  have h0 : 0 ≤ SchwartzMap.seminorm ℝ 0 0 φ :=
    (norm_nonneg (φ 0)).trans (SchwartzMap.norm_le_seminorm ℝ φ 0)
  have h7 : 0 ≤ SchwartzMap.seminorm ℝ 7 0 φ :=
    (mul_nonneg (pow_nonneg (norm_nonneg (0 : E4)) 7) (norm_nonneg (φ 0))).trans
      (SchwartzMap.norm_pow_mul_le_seminorm ℝ φ 7 0)
  unfold schwartzDecayConst
  linarith

private lemma norm_le_schwartzDecayConst (φ : SchwartzMap E4 ℂ) (x : E4) :
    ‖φ x‖ ≤ schwartzDecayConst φ := by
  have h0 : ‖φ x‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ :=
    SchwartzMap.norm_le_seminorm ℝ φ x
  have h7 : 0 ≤ SchwartzMap.seminorm ℝ 7 0 φ :=
    (mul_nonneg (pow_nonneg (norm_nonneg (0 : E4)) 7) (norm_nonneg (φ 0))).trans
      (SchwartzMap.norm_pow_mul_le_seminorm ℝ φ 7 0)
  unfold schwartzDecayConst
  linarith

private lemma schwartz_decay_seven (φ : SchwartzMap E4 ℂ) (x : E4) :
    (1 + ‖x‖ ^ 7) * ‖φ x‖ ≤ schwartzDecayConst φ := by
  have h0 : ‖φ x‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ :=
    SchwartzMap.norm_le_seminorm ℝ φ x
  have h7 : ‖x‖ ^ 7 * ‖φ x‖ ≤ SchwartzMap.seminorm ℝ 7 0 φ :=
    SchwartzMap.norm_pow_mul_le_seminorm ℝ φ 7 x
  unfold schwartzDecayConst
  linarith

private lemma sum_Ico_inv_sub (N₀ K : ℕ) :
    ∑ n ∈ Finset.Ico N₀ (N₀ + K), (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) =
      1 / (N₀ : ℝ) - 1 / ((N₀ + K : ℕ) : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right N₀ K), ih]
    push_cast
    ring

private lemma finite_tail_bound_of_unit_bound
    (X : CountingConfig) (M : ℕ) (hM : ∀ y : E4, X.countInClosedBall y 1 ≤ M)
    (φ : SchwartzMap E4 ℂ) (N₀ : ℕ) (hN₀ : 1 ≤ N₀)
    (F : Finset E4) (hF : ∀ x ∈ F, X.mult x ≠ 0 → (N₀ : ℝ) ≤ ‖x‖) :
    ∑ x ∈ F, (X.mult x : ℝ) * ‖φ x‖ ≤
      (625 * (M : ℝ) * schwartzDecayConst φ) / (N₀ : ℝ) := by
  let F' : Finset E4 := F.filter (fun x => X.mult x ≠ 0)
  have hF_eq : ∑ x ∈ F, (X.mult x : ℝ) * ‖φ x‖ = ∑ x ∈ F', (X.mult x : ℝ) * ‖φ x‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun x => X.mult x ≠ 0)]
    have hzero : ∑ x ∈ F.filter (fun x => ¬ X.mult x ≠ 0), (X.mult x : ℝ) * ‖φ x‖ = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hmx : X.mult x = 0 := not_not.mp (Finset.mem_filter.mp hx).2
      simp [hmx]
    rw [hzero, add_zero]
  rw [hF_eq]
  let K : ℕ := (F'.sup (fun z => Nat.floor ‖z‖)) + 1
  let I : Finset ℕ := Finset.Ico N₀ (N₀ + K)
  have hmaps : ∀ x ∈ F', Nat.floor ‖x‖ ∈ I := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxF, hmx⟩
    have hlo : N₀ ≤ Nat.floor ‖x‖ := Nat.le_floor (hF x hxF hmx)
    have hhi : Nat.floor ‖x‖ ≤ F'.sup (fun z => Nat.floor ‖z‖) :=
      Finset.le_sup (f := fun z => Nat.floor ‖z‖) hx
    rw [Finset.mem_Ico]
    exact ⟨hlo, by dsimp [K]; omega⟩
  have hshell : ∀ n ∈ I,
      ∑ x ∈ F' with Nat.floor ‖x‖ = n, (X.mult x : ℝ) * ‖φ x‖ ≤
        (625 * (M : ℝ) * schwartzDecayConst φ) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
    intro n hnI
    have hn1 : 1 ≤ n := hN₀.trans (Finset.mem_Ico.mp hnI).1
    let S_n : Finset E4 := F'.filter (fun x => Nat.floor ‖x‖ = n)
    have hsub_n : S_n ⊆ (X.finite_closedBall 0 ((n + 1 : ℕ) : ℝ)).toFinset := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxF', hfl⟩
      have hmx : X.mult x ≠ 0 := (Finset.mem_filter.mp hxF').2
      have hlt : ‖x‖ < (n : ℝ) + 1 := by
        rw [← hfl]; exact Nat.lt_floor_add_one ‖x‖
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Metric.mem_closedBall,
        dist_zero_right]
      exact ⟨by push_cast; linarith, hmx⟩
    have hsum_nat : ∑ x ∈ S_n, X.mult x ≤ 625 * n ^ 4 * M := by
      have hb1 := (Finset.sum_le_sum_of_subset hsub_n).trans
        (countInClosedBall_le_of_unit_bound X M hM 0 ((n + 1 : ℕ) : ℝ) (by positivity))
      rw [Nat.ceil_natCast] at hb1
      have hb2 : (2 * (n + 1) + 1) ^ 4 ≤ (5 * n) ^ 4 :=
        Nat.pow_le_pow_left (by omega) 4
      have hb3 : (5 * n) ^ 4 * M = 625 * n ^ 4 * M := by ring
      exact hb1.trans ((Nat.mul_le_mul_right M hb2).trans (le_of_eq hb3))
    have hsum_real : (∑ x ∈ S_n, (X.mult x : ℝ)) ≤ 625 * (M : ℝ) * (n : ℝ) ^ 4 := by
      have hcast : ((∑ x ∈ S_n, X.mult x : ℕ) : ℝ) ≤ ((625 * n ^ 4 * M : ℕ) : ℝ) :=
        Nat.cast_le.mpr hsum_nat
      push_cast at hcast
      linarith
    let D_n : ℝ := (n : ℝ) ^ 4 * ((n : ℝ) * ((n : ℝ) + 1))
    have hpt : ∀ x ∈ S_n,
        D_n * ((X.mult x : ℝ) * ‖φ x‖) ≤ (X.mult x : ℝ) * schwartzDecayConst φ := by
      intro x hx
      have hfl : Nat.floor ‖x‖ = n := (Finset.mem_filter.mp hx).2
      have hnx : (n : ℝ) ≤ ‖x‖ := by rw [← hfl]; exact Nat.floor_le (norm_nonneg x)
      have hn7 : (n : ℝ) ^ 7 ≤ ‖x‖ ^ 7 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnx 7
      have hpoly : D_n ≤ 1 + ‖x‖ ^ 7 := by
        dsimp only [D_n]
        by_cases h_eq1 : n = 1
        · subst h_eq1; norm_num at hn7 ⊢; linarith
        · have hn2 : 2 ≤ n := by omega
          let k : ℕ := n - 2
          have hnk : n = k + 2 := by omega
          rw [hnk] at hn7 ⊢
          push_cast at hn7 ⊢
          have hid : 1 + ((k : ℝ) + 2) ^ 7 -
              ((k : ℝ) + 2) ^ 4 * (((k : ℝ) + 2) * ((k : ℝ) + 2 + 1)) =
              1 + ((k : ℝ) + 2) ^ 5 * ((k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) := by ring
          have hpos : 0 ≤ 1 + ((k : ℝ) + 2) ^ 5 * ((k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) := by
            positivity
          linarith
      have hdec : D_n * ‖φ x‖ ≤ schwartzDecayConst φ :=
        (mul_le_mul_of_nonneg_right hpoly (norm_nonneg (φ x))).trans (schwartz_decay_seven φ x)
      calc
        D_n * ((X.mult x : ℝ) * ‖φ x‖)
            = (X.mult x : ℝ) * (D_n * ‖φ x‖) := by ring
        _ ≤ (X.mult x : ℝ) * schwartzDecayConst φ :=
            mul_le_mul_of_nonneg_left hdec (Nat.cast_nonneg _)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hD_pos : 0 < D_n := by dsimp [D_n]; positivity
    have htelesc : ((n : ℝ) * ((n : ℝ) + 1)) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) = 1 := by
      field_simp; ring
    have hmul_le :
        D_n * (∑ x ∈ S_n, (X.mult x : ℝ) * ‖φ x‖) ≤
          D_n * ((625 * (M : ℝ) * schwartzDecayConst φ) *
            (1 / (n : ℝ) - 1 / ((n : ℝ) + 1))) := by
      calc
        D_n * (∑ x ∈ S_n, (X.mult x : ℝ) * ‖φ x‖)
            = ∑ x ∈ S_n, D_n * ((X.mult x : ℝ) * ‖φ x‖) := Finset.mul_sum ..
        _ ≤ ∑ x ∈ S_n, (X.mult x : ℝ) * schwartzDecayConst φ := Finset.sum_le_sum hpt
        _ = (∑ x ∈ S_n, (X.mult x : ℝ)) * schwartzDecayConst φ := (Finset.sum_mul ..).symm
        _ ≤ (625 * (M : ℝ) * (n : ℝ) ^ 4) * schwartzDecayConst φ :=
            mul_le_mul_of_nonneg_right hsum_real (schwartzDecayConst_nonneg φ)
        _ = (625 * (M : ℝ) * (n : ℝ) ^ 4 * schwartzDecayConst φ) * 1 := by ring
        _ = (625 * (M : ℝ) * (n : ℝ) ^ 4 * schwartzDecayConst φ) *
              (((n : ℝ) * ((n : ℝ) + 1)) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1))) := by
            rw [htelesc]
        _ = D_n * ((625 * (M : ℝ) * schwartzDecayConst φ) *
              (1 / (n : ℝ) - 1 / ((n : ℝ) + 1))) := by
            dsimp [D_n]; ring
    exact le_of_mul_le_mul_left hmul_le hD_pos
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hC_nonneg : 0 ≤ 625 * (M : ℝ) * schwartzDecayConst φ :=
    mul_nonneg (by positivity) (schwartzDecayConst_nonneg φ)
  calc
    ∑ n ∈ I, ∑ x ∈ F' with Nat.floor ‖x‖ = n, (X.mult x : ℝ) * ‖φ x‖
        ≤ ∑ n ∈ I, (625 * (M : ℝ) * schwartzDecayConst φ) *
            (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := Finset.sum_le_sum hshell
    _ = (625 * (M : ℝ) * schwartzDecayConst φ) *
          ∑ n ∈ I, (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := (Finset.mul_sum ..).symm
    _ = (625 * (M : ℝ) * schwartzDecayConst φ) *
          (1 / (N₀ : ℝ) - 1 / ((N₀ + K : ℕ) : ℝ)) := by
          dsimp [I]; rw [sum_Ico_inv_sub]
    _ ≤ (625 * (M : ℝ) * schwartzDecayConst φ) * (1 / (N₀ : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hC_nonneg
          have hinv_nonneg : 0 ≤ 1 / ((N₀ + K : ℕ) : ℝ) := by positivity
          linarith
    _ = (625 * (M : ℝ) * schwartzDecayConst φ) / (N₀ : ℝ) := by ring

private lemma summable_mult_mul_schwartz
    (X : CountingConfig) (M : ℕ) (hM : ∀ y : E4, X.countInClosedBall y 1 ≤ M)
    (φ : SchwartzMap E4 ℂ) :
    Summable (fun x : E4 => (X.mult x : ℂ) * φ x) := by
  refine Summable.of_norm (summable_of_sum_le (fun _ => norm_nonneg _)
    (c := 626 * (M : ℝ) * schwartzDecayConst φ) fun F => ?_)
  rw [← Finset.sum_filter_add_sum_filter_not F (fun x => ‖x‖ < ((1 : ℕ) : ℝ))]
  let F₁ := F.filter (fun x => ‖x‖ < ((1 : ℕ) : ℝ))
  let F₂ := F.filter (fun x => ¬ (‖x‖ < ((1 : ℕ) : ℝ)))
  have h₁ : ∑ x ∈ F₁, ‖(X.mult x : ℂ) * φ x‖ ≤ (M : ℝ) * schwartzDecayConst φ := by
    rw [← Finset.sum_filter_add_sum_filter_not F₁ (fun x => X.mult x ≠ 0)]
    have hz : ∑ x ∈ F₁.filter (fun x => ¬ X.mult x ≠ 0), ‖(X.mult x : ℂ) * φ x‖ = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hmx : X.mult x = 0 := not_not.mp (Finset.mem_filter.mp hx).2
      simp [hmx]
    rw [hz, add_zero]
    let F₁' := F₁.filter (fun x => X.mult x ≠ 0)
    have hsub : F₁' ⊆ (X.finite_closedBall 0 1).toFinset := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxF₁, hmx⟩
      have hlt : ‖x‖ < ((1 : ℕ) : ℝ) := (Finset.mem_filter.mp hxF₁).2
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Metric.mem_closedBall,
        dist_zero_right]
      exact ⟨by push_cast at hlt; linarith, hmx⟩
    have hcount : (∑ x ∈ F₁', (X.mult x : ℝ)) ≤ (M : ℝ) := by
      exact_mod_cast (Finset.sum_le_sum_of_subset hsub).trans (hM 0)
    calc
      ∑ x ∈ F₁', ‖(X.mult x : ℂ) * φ x‖
          = ∑ x ∈ F₁', (X.mult x : ℝ) * ‖φ x‖ := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [norm_mul, Complex.norm_natCast]
      _ ≤ ∑ x ∈ F₁', (X.mult x : ℝ) * schwartzDecayConst φ :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (norm_le_schwartzDecayConst φ x) (Nat.cast_nonneg _)
      _ = (∑ x ∈ F₁', (X.mult x : ℝ)) * schwartzDecayConst φ := (Finset.sum_mul ..).symm
      _ ≤ (M : ℝ) * schwartzDecayConst φ :=
            mul_le_mul_of_nonneg_right hcount (schwartzDecayConst_nonneg φ)
  have h₂ : ∑ x ∈ F₂, ‖(X.mult x : ℂ) * φ x‖ ≤ 625 * (M : ℝ) * schwartzDecayConst φ := by
    have hnorm_eq : ∑ x ∈ F₂, ‖(X.mult x : ℂ) * φ x‖ = ∑ x ∈ F₂, (X.mult x : ℝ) * ‖φ x‖ := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [norm_mul, Complex.norm_natCast]
    rw [hnorm_eq]
    have htail := finite_tail_bound_of_unit_bound X M hM φ 1 (le_refl 1) F₂
      (fun x hx _ => not_lt.mp (Finset.mem_filter.mp hx).2)
    simpa using htail
  change (∑ x ∈ F₁, ‖(X.mult x : ℂ) * φ x‖) + (∑ x ∈ F₂, ‖(X.mult x : ℂ) * φ x‖) ≤ _
  linarith

private lemma tsum_tail_bound_of_unit_bound
    (X : CountingConfig) (M : ℕ) (hM : ∀ y : E4, X.countInClosedBall y 1 ≤ M)
    (φ : SchwartzMap E4 ℂ) (N₀ : ℕ) (hN₀ : 1 ≤ N₀) (R : ℝ) (hR : (N₀ : ℝ) ≤ R) :
    ‖(∑' x : E4, (X.mult x : ℂ) * φ x) -
      (∑ x ∈ (X.locallyFinite R).toFinset, (X.mult x : ℂ) * φ x)‖ ≤
      (625 * (M : ℝ) * schwartzDecayConst φ) / (N₀ : ℝ) := by
  let S_R : Finset E4 := (X.locallyFinite R).toFinset
  let f : E4 → ℂ := fun x => (X.mult x : ℂ) * φ x
  have hf_summable : Summable f := summable_mult_mul_schwartz X M hM φ
  have hsplit : (∑ x ∈ S_R, f x) + (∑' z : ↑(S_R : Set E4)ᶜ, f z.1) = ∑' x : E4, f x :=
    hf_summable.sum_add_tsum_compl
  have hdiff : (∑' x : E4, f x) - (∑ x ∈ S_R, f x) = ∑' z : ↑(S_R : Set E4)ᶜ, f z.1 := by
    rw [← hsplit, add_sub_cancel_left]
  change ‖(∑' x : E4, f x) - (∑ x ∈ S_R, f x)‖ ≤ _
  rw [hdiff]
  have h_fin_compl (u : Finset ↑(S_R : Set E4)ᶜ) :
      ∑ z ∈ u, ‖f z.1‖ ≤ (625 * (M : ℝ) * schwartzDecayConst φ) / (N₀ : ℝ) := by
    have himg_eq : ∑ z ∈ u, ‖f z.1‖ = ∑ x ∈ u.image Subtype.val, (X.mult x : ℝ) * ‖φ x‖ := by
      rw [Finset.sum_image Subtype.coe_injective.injOn]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [f, norm_mul, Complex.norm_natCast]
    rw [himg_eq]
    refine finite_tail_bound_of_unit_bound X M hM φ N₀ hN₀ (u.image Subtype.val) ?_
    intro x hx_img hmx
    rcases Finset.mem_image.mp hx_img with ⟨z, _, rfl⟩
    have hz_not : z.1 ∉ S_R := fun h => z.2 h
    have hnot_ball : z.1 ∉ Metric.ball (0 : E4) R := by
      intro hball
      apply hz_not
      simp only [S_R, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨hball, hmx⟩
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hnot_ball
    exact hR.trans hnot_ball
  have h_norm_summable : Summable (fun z : ↑(S_R : Set E4)ᶜ => ‖f z.1‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) h_fin_compl
  exact (norm_tsum_le_tsum_norm h_norm_summable).trans
    (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) h_fin_compl)

/-! ### Elementary finite-set real helpers -/

private lemma exists_pos_lt_finset (B : Finset ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ B, 0 < r → δ < r := by
  let S := B.filter (fun r => 0 < r)
  by_cases hS : S.Nonempty
  · let m := S.min' hS
    have hm_pos : 0 < m := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    refine ⟨m / 2, half_pos hm_pos, fun r hrB hr_pos => ?_⟩
    have hm_le : m ≤ r := Finset.min'_le S r (Finset.mem_filter.mpr ⟨hrB, hr_pos⟩)
    linarith
  · refine ⟨1, zero_lt_one, fun r hrB hr_pos => ?_⟩
    exact absurd ⟨r, Finset.mem_filter.mpr ⟨hrB, hr_pos⟩⟩ hS

private lemma exists_mem_Ioo_notMem_finset {a b : ℝ} (hab : a < b) (B : Finset ℝ) :
    ∃ R : ℝ, a < R ∧ R < b ∧ R ∉ B := by
  let n := B.card + 1
  let pt : Fin n → ℝ := fun k => a + ((k.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hpt_mono : StrictMono pt := by
    intro k₁ k₂ hk
    have hk_lt : k₁.1 + 1 < k₂.1 + 1 := Nat.add_lt_add_right hk 1
    have hk_real : ((k₁.1 + 1 : ℕ) : ℝ) < ((k₂.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hk_lt
    have hdiv : ((k₁.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) <
        ((k₂.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_pos_right hk_real (inv_pos.mpr hn_pos)
    have hmul : ((k₁.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (b - a) <
        ((k₂.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (b - a) :=
      mul_lt_mul_of_pos_right hdiv hba
    dsimp [pt]
    linarith
  have hnot_sub : ¬ (Finset.univ.image pt ⊆ B) := by
    intro hsub
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hpt_mono.injective,
      Finset.card_univ, Fintype.card_fin] at hcard
    omega
  rcases Finset.not_subset.mp hnot_sub with ⟨R, hR_img, hR_notB⟩
  rcases Finset.mem_image.mp hR_img with ⟨k, _, rfl⟩
  have hk_pos : (0 : ℝ) < ((k.1 + 1 : ℕ) : ℝ) := by positivity
  have hk_lt : ((k.1 + 1 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_lt_add_right k.2 1
  have hfrac_pos : 0 < ((k.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := div_pos hk_pos hn_pos
  have hfrac_lt : ((k.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) < 1 := (div_lt_one hn_pos).mpr hk_lt
  refine ⟨pt k, ?_, ?_, hR_notB⟩
  · have hpos_prod : 0 < ((k.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (b - a) :=
      mul_pos hfrac_pos hba
    dsimp [pt]; linarith
  · have hlt_prod : ((k.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (b - a) < 1 * (b - a) :=
      mul_lt_mul_of_pos_right hfrac_lt hba
    dsimp [pt]; linarith

private lemma exists_avoiding_radius (X : CountingConfig) {a b : ℝ} (hab : a < b) :
    ∃ R : ℝ, a < R ∧ R < b ∧ ∀ x : E4, X.mult x ≠ 0 → ‖x‖ ≠ R := by
  let B : Finset ℝ := ((X.locallyFinite b).toFinset).image (fun x => ‖x‖)
  rcases exists_mem_Ioo_notMem_finset hab B with ⟨R, haR, hRb, hR_notB⟩
  refine ⟨R, haR, hRb, fun x hmx hnorm => hR_notB ?_⟩
  refine Finset.mem_image.mpr ⟨x, ?_, hnorm⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
  exact ⟨hnorm.symm ▸ hRb, hmx⟩

/-! ### Ball occurrence enumerations and Bolzano-Weierstrass diagonal compactness -/

private def IsBallEnum (X : CountingConfig) (R : ℝ) (m : ℕ) (q : Fin m → E4) : Prop :=
  (∀ i : Fin m, q i ∈ Metric.closedBall (0 : E4) R) ∧
  (∀ x ∈ Metric.closedBall (0 : E4) R,
    (Finset.univ.filter (fun i : Fin m => q i = x)).card = X.mult x)

private lemma exists_ballEnum (X : CountingConfig) (R : ℝ) :
    ∃ q : Fin (X.countInClosedBall 0 R) → E4,
      IsBallEnum X R (X.countInClosedBall 0 R) q := by
  let S : Finset E4 := (X.finite_closedBall 0 R).toFinset
  let sigS : Finset (Σ x : E4, Fin (X.mult x)) := S.sigma (fun _ => Finset.univ)
  have hcard : Fintype.card ↥sigS = X.countInClosedBall 0 R := by
    rw [Fintype.card_coe, Finset.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin]
    rfl
  let e : Fin (X.countInClosedBall 0 R) ≃ ↥sigS := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => (e i).1.1, ?_, ?_⟩
  · intro i
    have hmem : (e i).1 ∈ sigS := (e i).2
    rw [Finset.mem_sigma] at hmem
    have hS := hmem.1
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hS
    exact hS.1
  · intro x hx
    by_cases hmx : X.mult x = 0
    · rw [hmx, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ heq
      have hmem : (e i).1 ∈ sigS := (e i).2
      rw [Finset.mem_sigma] at hmem
      have hS := hmem.1
      simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hS
      exact hS.2 (by dsimp only at heq; rw [heq]; exact hmx)
    · have hxS : x ∈ S := by
        simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨hx, hmx⟩
      let fwd : Fin (X.mult x) → Fin (X.countInClosedBall 0 R) :=
        fun j => e.symm ⟨⟨x, j⟩, Finset.mem_sigma.mpr ⟨hxS, Finset.mem_univ j⟩⟩
      have hfwd_inj : Function.Injective fwd := by
        intro j₁ j₂ h
        have heq := congr_arg Subtype.val (e.symm.injective h)
        exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have himg : Finset.univ.image fwd = Finset.univ.filter (fun i => (e i).1.1 = x) := by
        ext i
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨j, rfl⟩
          simp [fwd]
        · intro hi
          rcases h_ei : e i with ⟨⟨y, j⟩, hy_mem⟩
          have hyx : y = x := by
            have h1 : (e i).1.1 = x := hi
            rw [h_ei] at h1
            exact h1
          subst hyx
          refine ⟨j, ?_⟩
          have hsub : (⟨⟨y, j⟩, Finset.mem_sigma.mpr ⟨hxS, Finset.mem_univ j⟩⟩ : ↥sigS) = e i := by
            rw [h_ei]
          dsimp [fwd]
          rw [hsub, e.symm_apply_apply]
      rw [← himg, Finset.card_image_of_injective _ hfwd_inj,
        Finset.card_univ, Fintype.card_fin]

private lemma exists_ballEnum_of_eq (X : CountingConfig) (R : ℝ) (m : ℕ)
    (hm : X.countInClosedBall 0 R = m) :
    ∃ q : Fin m → E4, IsBallEnum X R m q := by
  subst hm
  exact exists_ballEnum X R

private lemma IsBallEnum.mult_ne_zero {X : CountingConfig} {R : ℝ} {m : ℕ} {q : Fin m → E4}
    (hq : IsBallEnum X R m q) (i : Fin m) : X.mult (q i) ≠ 0 := by
  have h1 := hq.2 (q i) (hq.1 i)
  have hpos : 0 < (Finset.univ.filter (fun k : Fin m => q k = q i)).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  omega

private lemma IsBallEnum.card_filter_closedBall
    {X : CountingConfig} {R : ℝ} {m : ℕ} {q : Fin m → E4}
    (hq : IsBallEnum X R m q) (y : E4) (s : ℝ)
    (hsub : Metric.closedBall y s ⊆ Metric.closedBall (0 : E4) R) :
    (Finset.univ.filter (fun i : Fin m => q i ∈ Metric.closedBall y s)).card =
      X.countInClosedBall y s := by
  let T : Finset E4 := (X.finite_closedBall y s).toFinset
  let A : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => q i ∈ Metric.closedBall y s)
  have hmaps : ∀ i ∈ A, q i ∈ T := by
    intro i hi
    have hi_ball : q i ∈ Metric.closedBall y s := (Finset.mem_filter.mp hi).2
    simp only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨hi_ball, hq.mult_ne_zero i⟩
  change A.card = ∑ x ∈ T, X.mult x
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun x hxT => ?_
  have hx_ball : x ∈ Metric.closedBall y s := by
    simp only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hxT
    exact hxT.1
  have hfib : A.filter (fun i => q i = x) = Finset.univ.filter (fun i => q i = x) := by
    ext i
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hx_ball, h⟩⟩
  rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_one, hfib, hq.2 x (hsub hx_ball)]

private lemma IsBallEnum.sum_filter_ball
    {X : CountingConfig} {R : ℝ} {m : ℕ} {q : Fin m → E4}
    (hq : IsBallEnum X R m q) (r : ℝ) (hr : r ≤ R) (f : E4 → ℂ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => q i ∈ Metric.ball (0 : E4) r), f (q i) =
      ∑ x ∈ (X.locallyFinite r).toFinset, (X.mult x : ℂ) * f x := by
  let T : Finset E4 := (X.locallyFinite r).toFinset
  let A : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => q i ∈ Metric.ball (0 : E4) r)
  have hmaps : ∀ i ∈ A, q i ∈ T := by
    intro i hi
    have hi_ball : q i ∈ Metric.ball (0 : E4) r := (Finset.mem_filter.mp hi).2
    simp only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨hi_ball, hq.mult_ne_zero i⟩
  change ∑ i ∈ A, f (q i) = ∑ x ∈ T, (X.mult x : ℂ) * f x
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun x hxT => ?_
  have hx_ball : x ∈ Metric.ball (0 : E4) r := by
    simp only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hxT
    exact hxT.1
  have hx_cball : x ∈ Metric.closedBall (0 : E4) R :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball hr hx_ball)
  have hfib : A.filter (fun i => q i = x) = Finset.univ.filter (fun i => q i = x) := by
    ext i
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hx_ball, h⟩⟩
  calc
    ∑ i ∈ A with q i = x, f (q i)
        = ∑ _i ∈ A.filter (fun i => q i = x), f x := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.mp hi).2]
    _ = ((A.filter (fun i => q i = x)).card : ℂ) * f x := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (X.mult x : ℂ) * f x := by
          rw [hfib, hq.2 x hx_cball]

private lemma exists_const_nat_subseq (u : ℕ → ℕ) (M : ℕ) (hu : ∀ k, u k ≤ M) :
    ∃ (m : ℕ) (ρ : ℕ → ℕ), m ≤ M ∧ StrictMono ρ ∧ ∀ j, u (ρ j) = m := by
  have hfreq_ex : ∃ m ≤ M, ∀ K : ℕ, ∃ k ≥ K, u k = m := by
    by_contra hnot
    have hall : ∀ m ≤ M, ∃ K : ℕ, ∀ k ≥ K, u k ≠ m := by
      intro m hm
      by_contra hm_not
      apply hnot
      refine ⟨m, hm, fun K => ?_⟩
      by_contra hK_not
      exact hm_not ⟨K, fun k hk heq => hK_not ⟨k, hk, heq⟩⟩
    let B : ℕ → ℕ := fun m => if hm : m ≤ M then Classical.choose (hall m hm) else 0
    let K_big : ℕ := ∑ m ∈ Finset.range (M + 1), B m
    let m₀ : ℕ := u K_big
    have hm₀ : m₀ ≤ M := hu K_big
    have hm₀_mem : m₀ ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm₀)
    have hle : B m₀ ≤ K_big := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm₀_mem
    have hB_eq : B m₀ = Classical.choose (hall m₀ hm₀) := dif_pos hm₀
    rw [hB_eq] at hle
    exact (Classical.choose_spec (hall m₀ hm₀) K_big hle) rfl
  rcases hfreq_ex with ⟨m, hm, hfreq⟩
  let ρ : ℕ → ℕ := fun j => Nat.recOn j (Classical.choose (hfreq 0))
    (fun _ prev => Classical.choose (hfreq (prev + 1)))
  have hρ_mono : StrictMono ρ := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    exact (Classical.choose_spec (hfreq (ρ j + 1))).1
  have hρ_val : ∀ j, u (ρ j) = m := by
    intro j
    cases j with
    | zero => exact (Classical.choose_spec (hfreq 0)).2
    | succ j => exact (Classical.choose_spec (hfreq (ρ j + 1))).2
  exact ⟨m, ρ, hm, hρ_mono, hρ_val⟩

private structure BallSubseqData (Y : ℕ → CountingConfig) (R : ℝ) (τ : ℕ → ℕ) where
  ρ : ℕ → ℕ
  m : ℕ
  q : ℕ → Fin m → E4
  p : Fin m → E4
  hρ : StrictMono ρ
  hq : ∀ j : ℕ, IsBallEnum (Y (τ (ρ j))) R m (q j)
  hp_mem : ∀ i : Fin m, p i ∈ Metric.closedBall (0 : E4) R
  hp_lim : ∀ i : Fin m, Tendsto (fun j => q j i) atTop (nhds (p i))

private lemma extract_ball_subseq
    (Y : ℕ → CountingConfig) (R : ℝ) (M : ℕ)
    (hM : ∀ k : ℕ, (Y k).countInClosedBall 0 R ≤ M)
    (τ : ℕ → ℕ) :
    Nonempty (BallSubseqData Y R τ) := by
  rcases exists_const_nat_subseq (fun k => (Y (τ k)).countInClosedBall 0 R) M (fun k => hM (τ k))
    with ⟨m, ρ₁, _hm, hρ₁, hcount⟩
  choose q₀ hq₀ using fun j => exists_ballEnum_of_eq (Y (τ (ρ₁ j))) R m (hcount j)
  let Kset : Set (Fin m → E4) := Set.pi Set.univ (fun _ : Fin m => Metric.closedBall (0 : E4) R)
  have hK : IsCompact Kset := isCompact_univ_pi (fun _ => isCompact_closedBall (0 : E4) R)
  have hq₀_mem : ∀ j, q₀ j ∈ Kset := fun j i _ => (hq₀ j).1 i
  rcases hK.tendsto_subseq hq₀_mem with ⟨p, hpK, ρ₂, hρ₂, hlim⟩
  rw [tendsto_pi_nhds] at hlim
  exact ⟨{
    ρ := ρ₁ ∘ ρ₂
    m := m
    q := fun j => q₀ (ρ₂ j)
    p := p
    hρ := hρ₁.comp hρ₂
    hq := fun j => hq₀ (ρ₂ j)
    hp_mem := fun i => hpK i (Set.mem_univ i)
    hp_lim := hlim
  }⟩

private structure DiagStage (Y : ℕ → CountingConfig) (N : ℕ) where
  ρ : ℕ → ℕ
  τ : ℕ → ℕ
  hρ : StrictMono ρ
  hτ : StrictMono τ
  m : ℕ
  q : ℕ → Fin m → E4
  p : Fin m → E4
  hq : ∀ j : ℕ, IsBallEnum (Y (τ j)) ((N + 1 : ℕ) : ℝ) m (q j)
  hp_mem : ∀ i : Fin m, p i ∈ Metric.closedBall (0 : E4) ((N + 1 : ℕ) : ℝ)
  hp_lim : ∀ i : Fin m, Tendsto (fun j => q j i) atTop (nhds (p i))

private noncomputable def buildStages
    (Y : ℕ → CountingConfig) (M₀ : ℕ)
    (h_unit : ∀ (k : ℕ) (y : E4), (Y k).countInClosedBall y 1 ≤ M₀) :
    (N : ℕ) → DiagStage Y N
  | 0 =>
    let d := Classical.choice (extract_ball_subseq Y ((0 + 1 : ℕ) : ℝ)
      ((2 * Nat.ceil ((0 + 1 : ℕ) : ℝ) + 1) ^ 4 * M₀)
      (fun k => countInClosedBall_le_of_unit_bound (Y k) M₀ (h_unit k) 0
        ((0 + 1 : ℕ) : ℝ) (by positivity))
      id)
    { ρ := d.ρ
      τ := id ∘ d.ρ
      hρ := d.hρ
      hτ := strictMono_id.comp d.hρ
      m := d.m
      q := d.q
      p := d.p
      hq := d.hq
      hp_mem := d.hp_mem
      hp_lim := d.hp_lim }
  | N + 1 =>
    let prev := buildStages Y M₀ h_unit N
    let d := Classical.choice (extract_ball_subseq Y ((N + 1 + 1 : ℕ) : ℝ)
      ((2 * Nat.ceil ((N + 1 + 1 : ℕ) : ℝ) + 1) ^ 4 * M₀)
      (fun k => countInClosedBall_le_of_unit_bound (Y k) M₀ (h_unit k) 0
        ((N + 1 + 1 : ℕ) : ℝ) (by positivity))
      prev.τ)
    { ρ := d.ρ
      τ := prev.τ ∘ d.ρ
      hρ := d.hρ
      hτ := prev.hτ.comp d.hρ
      m := d.m
      q := d.q
      p := d.p
      hq := d.hq
      hp_mem := d.hp_mem
      hp_lim := d.hp_lim }

private lemma buildStages_tau_succ
    (Y : ℕ → CountingConfig) (M₀ : ℕ)
    (h_unit : ∀ (k : ℕ) (y : E4), (Y k).countInClosedBall y 1 ≤ M₀) (N : ℕ) :
    (buildStages Y M₀ h_unit (N + 1)).τ =
      (buildStages Y M₀ h_unit N).τ ∘ (buildStages Y M₀ h_unit (N + 1)).ρ :=
  rfl

private noncomputable def tailMap
    {Y : ℕ → CountingConfig} (st : (N : ℕ) → DiagStage Y N) (N : ℕ) : ℕ → (ℕ → ℕ)
  | 0 => id
  | d + 1 => (tailMap st N d) ∘ (st (N + d + 1)).ρ

private lemma tailMap_strictMono
    {Y : ℕ → CountingConfig} (st : (N : ℕ) → DiagStage Y N) (N d : ℕ) :
    StrictMono (tailMap st N d) := by
  induction d with
  | zero => exact strictMono_id
  | succ d ih => exact ih.comp (st (N + d + 1)).hρ

private lemma buildStages_tau_add
    (Y : ℕ → CountingConfig) (M₀ : ℕ)
    (h_unit : ∀ (k : ℕ) (y : E4), (Y k).countInClosedBall y 1 ≤ M₀) (N d : ℕ) :
    (buildStages Y M₀ h_unit (N + d)).τ =
      (buildStages Y M₀ h_unit N).τ ∘ tailMap (buildStages Y M₀ h_unit) N d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (buildStages Y M₀ h_unit ((N + d) + 1)).τ =
      (buildStages Y M₀ h_unit N).τ ∘
        (tailMap (buildStages Y M₀ h_unit) N d ∘ (buildStages Y M₀ h_unit (N + d + 1)).ρ)
    rw [buildStages_tau_succ Y M₀ h_unit (N + d), ih]
    rfl

private structure DiagLimit (Y : ℕ → CountingConfig) where
  σ : ℕ → ℕ
  hσ : StrictMono σ
  m : ℕ → ℕ
  p : (N : ℕ) → Fin (m N) → E4
  Q : (N : ℕ) → ℕ → Fin (m N) → E4
  hQ_enum : ∀ (N : ℕ) {j : ℕ}, N ≤ j → IsBallEnum (Y (σ j)) ((N + 1 : ℕ) : ℝ) (m N) (Q N j)
  hp_mem : ∀ (N : ℕ) (i : Fin (m N)), p N i ∈ Metric.closedBall (0 : E4) ((N + 1 : ℕ) : ℝ)
  hp_lim : ∀ (N : ℕ) (i : Fin (m N)), Tendsto (fun j => Q N j i) atTop (nhds (p N i))

private noncomputable def buildDiagLimit
    (Y : ℕ → CountingConfig) (M₀ : ℕ)
    (h_unit : ∀ (k : ℕ) (y : E4), (Y k).countInClosedBall y 1 ≤ M₀) :
    DiagLimit Y := by
  let st := buildStages Y M₀ h_unit
  let σ : ℕ → ℕ := fun j => (st j).τ j
  have hσ : StrictMono σ := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    change (st j).τ j < (st (j + 1)).τ (j + 1)
    rw [buildStages_tau_succ Y M₀ h_unit j]
    have hle : j + 1 ≤ (st (j + 1)).ρ (j + 1) := ((st (j + 1)).hρ).id_le (j + 1)
    exact (st j).hτ (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hle)
  let diagIdx : ℕ → ℕ → ℕ := fun N j => tailMap st N (j - N) j
  have h_diagIdx_tendsto (N : ℕ) : Tendsto (diagIdx N) atTop atTop :=
    tendsto_atTop_mono (fun j => (tailMap_strictMono st N (j - N)).id_le j) tendsto_id
  refine {
    σ := σ
    hσ := hσ
    m := fun N => (st N).m
    p := fun N => (st N).p
    Q := fun N j => (st N).q (diagIdx N j)
    hQ_enum := fun N {j} hj => ?_
    hp_mem := fun N i => (st N).hp_mem i
    hp_lim := fun N i => ((st N).hp_lim i).comp (h_diagIdx_tendsto N)
  }
  have htau : (st N).τ (diagIdx N j) = σ j := by
    have hadd : N + (j - N) = j := Nat.add_sub_of_le hj
    change ((st N).τ ∘ tailMap st N (j - N)) j = (st j).τ j
    rw [← buildStages_tau_add Y M₀ h_unit N (j - N)]
    exact congr_arg (fun k => (st k).τ j) hadd
  have hq := (st N).hq (diagIdx N j)
  rwa [htau] at hq

/-! ### Limiting counting configuration `L.limitConfig` and its properties -/

private lemma DiagLimit.card_filter_eq_count_eventually
    {Y : ℕ → CountingConfig} (L : DiagLimit Y)
    (N : ℕ) (x : E4) (δ : ℝ) (hδ_pos : 0 < δ)
    (hxδ : ‖x‖ + δ ≤ ((N + 1 : ℕ) : ℝ))
    (hsep : ∀ i : Fin (L.m N), L.p N i ≠ x → 2 * δ < ‖L.p N i - x‖) :
    ∀ᶠ j in atTop,
      (Finset.univ.filter (fun i : Fin (L.m N) => L.p N i = x)).card =
        (Y (L.σ j)).countInClosedBall x δ := by
  have hclose : ∀ᶠ j in atTop, ∀ i : Fin (L.m N), dist (L.Q N j i) (L.p N i) < δ :=
    eventually_all.mpr fun i => Metric.tendsto_nhds.mp (L.hp_lim N i) δ hδ_pos
  filter_upwards [eventually_ge_atTop N, hclose] with j hj hdist
  have henum := L.hQ_enum N hj
  have hsub : Metric.closedBall x δ ⊆ Metric.closedBall (0 : E4) ((N + 1 : ℕ) : ℝ) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have htr : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - x) x
    linarith
  rw [← henum.card_filter_closedBall x δ hsub]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Metric.mem_closedBall]
  constructor
  · intro hpi
    rw [← hpi]
    exact le_of_lt (hdist i)
  · intro hQi
    by_contra hne
    have h2δ : 2 * δ < dist (L.p N i) x := by
      rw [dist_eq_norm]; exact hsep i hne
    have htr : dist (L.p N i) x ≤ dist (L.Q N j i) (L.p N i) + dist (L.Q N j i) x := by
      rw [dist_comm (L.Q N j i) (L.p N i)]
      exact dist_triangle (L.p N i) (L.Q N j i) x
    linarith [hdist i]

private lemma DiagLimit.well_defined
    {Y : ℕ → CountingConfig} (L : DiagLimit Y)
    (x : E4) (N₁ N₂ : ℕ)
    (hx₁ : ‖x‖ < ((N₁ + 1 : ℕ) : ℝ)) (hx₂ : ‖x‖ < ((N₂ + 1 : ℕ) : ℝ)) :
    (Finset.univ.filter (fun i : Fin (L.m N₁) => L.p N₁ i = x)).card =
      (Finset.univ.filter (fun i : Fin (L.m N₂) => L.p N₂ i = x)).card := by
  let B₁ : Finset ℝ := Finset.univ.image (fun i : Fin (L.m N₁) => ‖L.p N₁ i - x‖ / 2)
  let B₂ : Finset ℝ := Finset.univ.image (fun i : Fin (L.m N₂) => ‖L.p N₂ i - x‖ / 2)
  rcases exists_pos_lt_finset (B₁ ∪ B₂) with ⟨δ₀, hδ₀_pos, hδ₀⟩
  let δ : ℝ := min δ₀ (min ((((N₁ + 1 : ℕ) : ℝ) - ‖x‖) / 2) ((((N₂ + 1 : ℕ) : ℝ) - ‖x‖) / 2))
  have hδ_pos : 0 < δ :=
    lt_min hδ₀_pos (lt_min (half_pos (sub_pos.mpr hx₁)) (half_pos (sub_pos.mpr hx₂)))
  have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
  have hδ_le1 : δ ≤ (((N₁ + 1 : ℕ) : ℝ) - ‖x‖) / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le2 : δ ≤ (((N₂ + 1 : ℕ) : ℝ) - ‖x‖) / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hev₁ := L.card_filter_eq_count_eventually N₁ x δ hδ_pos (by linarith) fun i hne => by
    have hpos : 0 < ‖L.p N₁ i - x‖ / 2 := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hmem : ‖L.p N₁ i - x‖ / 2 ∈ B₁ ∪ B₂ :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hlt := hδ₀ _ hmem hpos
    linarith
  have hev₂ := L.card_filter_eq_count_eventually N₂ x δ hδ_pos (by linarith) fun i hne => by
    have hpos : 0 < ‖L.p N₂ i - x‖ / 2 := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hmem : ‖L.p N₂ i - x‖ / 2 ∈ B₁ ∪ B₂ :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hlt := hδ₀ _ hmem hpos
    linarith
  rcases (hev₁.and hev₂).exists with ⟨j, hj₁, hj₂⟩
  exact hj₁.trans hj₂.symm

private noncomputable def DiagLimit.limitConfig
    {Y : ℕ → CountingConfig} (L : DiagLimit Y) : CountingConfig where
  mult x :=
    (Finset.univ.filter (fun i : Fin (L.m (Nat.floor ‖x‖)) => L.p (Nat.floor ‖x‖) i = x)).card
  locallyFinite R := by
    let N : ℕ := Nat.ceil (max R 0)
    have hRN : R < ((N + 1 : ℕ) : ℝ) := by
      have h1 : R ≤ max R 0 := le_max_left R 0
      have h2 : max R 0 ≤ (N : ℝ) := Nat.le_ceil (max R 0)
      push_cast; linarith
    refine (Set.finite_range (L.p N)).subset fun x hx => ?_
    rcases hx with ⟨hx_ball, hmx⟩
    rw [Metric.mem_ball, dist_zero_right] at hx_ball
    have hx_ltN : ‖x‖ < ((N + 1 : ℕ) : ℝ) := hx_ball.trans hRN
    have hx_fl : ‖x‖ < ((Nat.floor ‖x‖ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one ‖x‖
    have hcard_eq := L.well_defined x (Nat.floor ‖x‖) N hx_fl hx_ltN
    rw [hcard_eq] at hmx
    rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hmx) with ⟨i, hi⟩
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩

private lemma DiagLimit.limitConfig_mult_eq
    {Y : ℕ → CountingConfig} (L : DiagLimit Y)
    (N : ℕ) (x : E4) (hx : ‖x‖ < ((N + 1 : ℕ) : ℝ)) :
    L.limitConfig.mult x =
      (Finset.univ.filter (fun i : Fin (L.m N) => L.p N i = x)).card := by
  have hx_fl : ‖x‖ < ((Nat.floor ‖x‖ + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one ‖x‖
  exact L.well_defined x (Nat.floor ‖x‖) N hx_fl hx

private lemma DiagLimit.limitConfig_mult_p_ne_zero
    {Y : ℕ → CountingConfig} (L : DiagLimit Y)
    (N : ℕ) (i : Fin (L.m N)) (hi : ‖L.p N i‖ < ((N + 1 : ℕ) : ℝ)) :
    L.limitConfig.mult (L.p N i) ≠ 0 := by
  rw [L.limitConfig_mult_eq N (L.p N i) hi]
  have hpos : 0 < (Finset.univ.filter (fun k : Fin (L.m N) => L.p N k = L.p N i)).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  omega

private lemma DiagLimit.limitConfig_unit_bound
    {Y : ℕ → CountingConfig} (L : DiagLimit Y) (M₀ : ℕ)
    (h_unit : ∀ (k : ℕ) (y : E4), (Y k).countInClosedBall y 1 ≤ M₀) (y : E4) :
    L.limitConfig.countInClosedBall y 1 ≤ 625 * M₀ := by
  let N : ℕ := Nat.floor ‖y‖ + 2
  have hyN : ‖y‖ + 2 < ((N + 1 : ℕ) : ℝ) := by
    have hfl := Nat.lt_floor_add_one ‖y‖
    dsimp [N]; push_cast; linarith
  let T : Finset E4 := (L.limitConfig.finite_closedBall y 1).toFinset
  let A : Finset (Fin (L.m N)) :=
    Finset.univ.filter (fun i : Fin (L.m N) => L.p N i ∈ Metric.closedBall y 1)
  have hmaps : ∀ i ∈ A, L.p N i ∈ T := by
    intro i hi
    have hi_ball : L.p N i ∈ Metric.closedBall y 1 := (Finset.mem_filter.mp hi).2
    have hi_norm : ‖L.p N i‖ < ((N + 1 : ℕ) : ℝ) := by
      have hd : ‖L.p N i - y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hi_ball
      have htr : ‖L.p N i‖ ≤ ‖L.p N i - y‖ + ‖y‖ := by
        simpa [sub_add_cancel] using norm_add_le (L.p N i - y) y
      linarith
    simp only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨hi_ball, L.limitConfig_mult_p_ne_zero N i hi_norm⟩
  have hcount_eq : L.limitConfig.countInClosedBall y 1 = A.card := by
    unfold CountingConfig.countInClosedBall
    change ∑ x ∈ T, L.limitConfig.mult x = A.card
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun x hxT => ?_
    have hx_ball : x ∈ Metric.closedBall y 1 := by
      simp only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hxT
      exact hxT.1
    have hx_norm : ‖x‖ < ((N + 1 : ℕ) : ℝ) := by
      have hd : ‖x - y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx_ball
      have htr : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (x - y) y
      linarith
    have hfib : A.filter (fun i => L.p N i = x) = Finset.univ.filter (fun i => L.p N i = x) := by
      ext i
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hx_ball, h⟩⟩
    rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_one, hfib, L.limitConfig_mult_eq N x hx_norm]
  rw [hcount_eq]
  have hclose : ∀ᶠ j in atTop, ∀ i : Fin (L.m N), dist (L.Q N j i) (L.p N i) < 1 :=
    eventually_all.mpr fun i => Metric.tendsto_nhds.mp (L.hp_lim N i) 1 zero_lt_one
  rcases ((eventually_ge_atTop N).and hclose).exists with ⟨j, hjN, hdist⟩
  have hA_sub : A ⊆ Finset.univ.filter (fun i : Fin (L.m N) => L.Q N j i ∈ Metric.closedBall y 2) := by
    intro i hi
    have hi_ball : dist (L.p N i) y ≤ 1 :=
      Metric.mem_closedBall.mp (Finset.mem_filter.mp hi).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, Metric.mem_closedBall.mpr ?_⟩
    have htr := dist_triangle (L.Q N j i) (L.p N i) y
    linarith [hdist i]
  have hsub_N : Metric.closedBall y 2 ⊆ Metric.closedBall (0 : E4) ((N + 1 : ℕ) : ℝ) := by
    intro z hz
    have hd : ‖z - y‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have htr : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (z - y) y
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have henum := L.hQ_enum N hjN
  calc
    A.card ≤ (Finset.univ.filter (fun i : Fin (L.m N) => L.Q N j i ∈ Metric.closedBall y 2)).card :=
      Finset.card_le_card hA_sub
    _ = (Y (L.σ j)).countInClosedBall y 2 := henum.card_filter_closedBall y 2 hsub_N
    _ ≤ (2 * Nat.ceil ((2 : ℕ) : ℝ) + 1) ^ 4 * M₀ := by
      simpa using countInClosedBall_le_of_unit_bound (Y (L.σ j)) M₀ (h_unit (L.σ j)) y 2
        (by norm_num)
    _ = 625 * M₀ := by rw [Nat.ceil_natCast]; ring

private lemma DiagLimit.limitConfig_sum_ball_eq
    {Y : ℕ → CountingConfig} (L : DiagLimit Y)
    (R : ℝ) (N : ℕ) (hRN : R < ((N + 1 : ℕ) : ℝ)) (f : E4 → ℂ) :
    ∑ x ∈ (L.limitConfig.locallyFinite R).toFinset, (L.limitConfig.mult x : ℂ) * f x =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (L.m N) => ‖L.p N i‖ < R), f (L.p N i) := by
  let T : Finset E4 := (L.limitConfig.locallyFinite R).toFinset
  let I_R : Finset (Fin (L.m N)) := Finset.univ.filter (fun i : Fin (L.m N) => ‖L.p N i‖ < R)
  have hmaps : ∀ i ∈ I_R, L.p N i ∈ T := by
    intro i hi
    have hi_lt : ‖L.p N i‖ < R := (Finset.mem_filter.mp hi).2
    simp only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    exact ⟨hi_lt, L.limitConfig_mult_p_ne_zero N i (hi_lt.trans hRN)⟩
  change ∑ x ∈ T, (L.limitConfig.mult x : ℂ) * f x = ∑ i ∈ I_R, f (L.p N i)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun x hxT => ?_
  have hx_lt : ‖x‖ < R := by
    simp only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right] at hxT
    exact hxT.1
  have hfib : I_R.filter (fun i => L.p N i = x) = Finset.univ.filter (fun i => L.p N i = x) := by
    ext i
    simp only [I_R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hx_lt, h⟩⟩
  calc
    (L.limitConfig.mult x : ℂ) * f x
        = ((I_R.filter (fun i => L.p N i = x)).card : ℂ) * f x := by
          rw [hfib, L.limitConfig_mult_eq N x (hx_lt.trans hRN)]
    _ = ∑ _i ∈ I_R.filter (fun i => L.p N i = x), f x := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ i ∈ I_R with L.p N i = x, f (L.p N i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.mp hi).2]

private lemma DiagLimit.eventually_ball_bijection
    {Y : ℕ → CountingConfig} (L : DiagLimit Y)
    (R : ℝ) (hR_avoid : ∀ x : E4, L.limitConfig.mult x ≠ 0 → ‖x‖ ≠ R)
    (N : ℕ) (hRN : R < ((N + 1 : ℕ) : ℝ)) :
    ∀ᶠ j in atTop, N ≤ j ∧
      ∀ i : Fin (L.m N),
        (L.Q N j i ∈ Metric.ball (0 : E4) R ↔
          i ∈ Finset.univ.filter (fun k : Fin (L.m N) => ‖L.p N k‖ < R)) := by
  have hp_ne (i : Fin (L.m N)) : ‖L.p N i‖ ≠ R := by
    intro heq
    have hlt : ‖L.p N i‖ < ((N + 1 : ℕ) : ℝ) := heq.symm ▸ hRN
    exact hR_avoid (L.p N i) (L.limitConfig_mult_p_ne_zero N i hlt) heq
  have hev_i : ∀ᶠ j in atTop, ∀ i : Fin (L.m N),
      dist (L.Q N j i) (L.p N i) < |‖L.p N i‖ - R| :=
    eventually_all.mpr fun i =>
      Metric.tendsto_nhds.mp (L.hp_lim N i) |‖L.p N i‖ - R|
        (abs_pos.mpr (sub_ne_zero.mpr (hp_ne i)))
  filter_upwards [eventually_ge_atTop N, hev_i] with j hj hdist
  refine ⟨hj, fun i => ?_⟩
  simp only [Metric.mem_ball, dist_zero_right, Finset.mem_filter, Finset.mem_univ, true_and]
  have hd : |‖L.Q N j i‖ - ‖L.p N i‖| < |‖L.p N i‖ - R| := by
    have h1 : |‖L.Q N j i‖ - ‖L.p N i‖| ≤ ‖L.Q N j i - L.p N i‖ :=
      abs_norm_sub_norm_le (L.Q N j i) (L.p N i)
    have h2 : ‖L.Q N j i - L.p N i‖ < |‖L.p N i‖ - R| := by
      simpa only [dist_eq_norm] using hdist i
    exact h1.trans_lt h2
  rcases lt_or_gt_of_ne (hp_ne i) with hlt | hgt
  · have h_abs : |‖L.p N i‖ - R| = R - ‖L.p N i‖ := by
      rw [abs_of_neg (sub_neg.mpr hlt)]; ring
    rw [h_abs] at hd
    have hbounds := abs_lt.mp hd
    exact ⟨fun _ => hlt, fun _ => by linarith⟩
  · have h_abs : |‖L.p N i‖ - R| = ‖L.p N i‖ - R := abs_of_pos (sub_pos.mpr hgt)
    rw [h_abs] at hd
    have hbounds := abs_lt.mp hd
    exact ⟨fun hq => by linarith, fun hp => absurd hp (not_lt_of_gt hgt)⟩

private lemma DiagLimit.tendsto_schwartz
    {Y : ℕ → CountingConfig} (L : DiagLimit Y) (M₀ : ℕ)
    (h_unit : ∀ (k : ℕ) (y : E4), (Y k).countInClosedBall y 1 ≤ M₀)
    (φ : SchwartzMap E4 ℂ) :
    Tendsto (fun j : ℕ => ∑' x : E4, ((Y (L.σ j)).mult x : ℂ) * φ x)
      atTop (nhds (∑' x : E4, (L.limitConfig.mult x : ℂ) * φ x)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  let M_all : ℕ := 625 * M₀ + 1
  have hY_all (k : ℕ) (y : E4) : (Y k).countInClosedBall y 1 ≤ M_all :=
    (h_unit k y).trans (by dsimp [M_all]; omega)
  have hlim_all (y : E4) : L.limitConfig.countInClosedBall y 1 ≤ M_all :=
    (L.limitConfig_unit_bound M₀ h_unit y).trans (by dsimp [M_all]; omega)
  let B_const : ℝ := 625 * (M_all : ℝ) * schwartzDecayConst φ
  have hη3 : 0 < η / 3 := by linarith
  let N₀ : ℕ := Nat.ceil (B_const / (η / 3)) + 1
  have hN₀_ge1 : 1 ≤ N₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀_ge1
  have hB_div : B_const / (N₀ : ℝ) < η / 3 := by
    have hceil : B_const / (η / 3) < (N₀ : ℝ) := by
      have hc := Nat.le_ceil (B_const / (η / 3))
      dsimp [N₀]; push_cast; linarith
    have hmul : B_const < (N₀ : ℝ) * (η / 3) := (div_lt_iff₀ hη3).mp hceil
    rw [div_lt_iff₀ hN₀_pos]
    linarith
  rcases exists_avoiding_radius L.limitConfig (lt_add_one (N₀ : ℝ)) with
    ⟨R, hR_lo, hR_hi, hR_avoid⟩
  let N : ℕ := N₀ + 1
  have hRN : R < ((N + 1 : ℕ) : ℝ) := by dsimp [N]; push_cast; linarith
  have htail_lim :
      ‖(∑' x : E4, (L.limitConfig.mult x : ℂ) * φ x) -
        (∑ x ∈ (L.limitConfig.locallyFinite R).toFinset, (L.limitConfig.mult x : ℂ) * φ x)‖ ≤
        B_const / (N₀ : ℝ) :=
    tsum_tail_bound_of_unit_bound L.limitConfig M_all hlim_all φ N₀ hN₀_ge1 R hR_lo.le
  have htail_j (j : ℕ) :
      ‖(∑' x : E4, ((Y (L.σ j)).mult x : ℂ) * φ x) -
        (∑ x ∈ ((Y (L.σ j)).locallyFinite R).toFinset, ((Y (L.σ j)).mult x : ℂ) * φ x)‖ ≤
        B_const / (N₀ : ℝ) :=
    tsum_tail_bound_of_unit_bound (Y (L.σ j)) M_all (hY_all (L.σ j)) φ N₀ hN₀_ge1 R hR_lo.le
  let I_R : Finset (Fin (L.m N)) := Finset.univ.filter (fun i : Fin (L.m N) => ‖L.p N i‖ < R)
  have hlim_fin_eq :
      ∑ x ∈ (L.limitConfig.locallyFinite R).toFinset, (L.limitConfig.mult x : ℂ) * φ x =
        ∑ i ∈ I_R, φ (L.p N i) :=
    L.limitConfig_sum_ball_eq R N hRN φ
  have hconv_fin : Tendsto (fun j : ℕ => ∑ i ∈ I_R, φ (L.Q N j i))
      atTop (nhds (∑ i ∈ I_R, φ (L.p N i))) :=
    tendsto_finsetSum I_R fun i _ => (φ.continuous.tendsto (L.p N i)).comp (L.hp_lim N i)
  have hev_fin : ∀ᶠ j in atTop,
      dist (∑ i ∈ I_R, φ (L.Q N j i)) (∑ i ∈ I_R, φ (L.p N i)) < η / 3 :=
    Metric.tendsto_nhds.mp hconv_fin (η / 3) hη3
  have hev_bij := L.eventually_ball_bijection R hR_avoid N hRN
  rcases eventually_atTop.mp (hev_bij.and hev_fin) with ⟨J, hJ⟩
  refine ⟨J, fun j hj => ?_⟩
  rcases hJ j hj with ⟨⟨hjN, hbij⟩, hfin_close⟩
  have hj_fin_eq :
      ∑ x ∈ ((Y (L.σ j)).locallyFinite R).toFinset, ((Y (L.σ j)).mult x : ℂ) * φ x =
        ∑ i ∈ I_R, φ (L.Q N j i) := by
    rw [← (L.hQ_enum N hjN).sum_filter_ball R hRN.le φ]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hbij i
  rw [dist_eq_norm] at hfin_close ⊢
  let S_j := ∑' x : E4, ((Y (L.σ j)).mult x : ℂ) * φ x
  let F_j := ∑ x ∈ ((Y (L.σ j)).locallyFinite R).toFinset, ((Y (L.σ j)).mult x : ℂ) * φ x
  let S_lim := ∑' x : E4, (L.limitConfig.mult x : ℂ) * φ x
  let F_lim := ∑ x ∈ (L.limitConfig.locallyFinite R).toFinset, (L.limitConfig.mult x : ℂ) * φ x
  have hsplit : S_j - S_lim = (S_j - F_j) + (F_j - F_lim) + (F_lim - S_lim) := by abel
  have htr : ‖S_j - S_lim‖ ≤ ‖S_j - F_j‖ + ‖F_j - F_lim‖ + ‖S_lim - F_lim‖ := by
    rw [hsplit, norm_sub_rev S_lim F_lim]
    linarith [norm_add_le (S_j - F_j + (F_j - F_lim)) (F_lim - S_lim),
      norm_add_le (S_j - F_j) (F_j - F_lim)]
  have hmid : ‖F_j - F_lim‖ < η / 3 := by
    change ‖(∑ x ∈ ((Y (L.σ j)).locallyFinite R).toFinset, ((Y (L.σ j)).mult x : ℂ) * φ x) -
      (∑ x ∈ (L.limitConfig.locallyFinite R).toFinset, (L.limitConfig.mult x : ℂ) * φ x)‖ < η / 3
    rwa [hj_fin_eq, hlim_fin_eq]
  linarith [htail_j j, htail_lim, hB_div]

private lemma DiagLimit.limitConfig_hasUnitFourierGap
    {Y : ℕ → CountingConfig} (L : DiagLimit Y) (M₀ : ℕ)
    (h_unit : ∀ (k : ℕ) (y : E4), (Y k).countInClosedBall y 1 ≤ M₀)
    (h_gap : ∀ k : ℕ, (Y k).HasUnitFourierGap) :
    L.limitConfig.HasUnitFourierGap := by
  intro ψ hψ
  let φ : SchwartzMap E4 ℂ := 𝓕 ψ
  have hconv : Tendsto (fun j : ℕ => ∑' x : E4, ((Y (L.σ j)).mult x : ℂ) * (φ : E4 → ℂ) x)
      atTop (nhds (∑' x : E4, (L.limitConfig.mult x : ℂ) * (φ : E4 → ℂ) x)) :=
    L.tendsto_schwartz M₀ h_unit φ
  have hconst_eq :
      (fun j : ℕ => ∑' x : E4, ((Y (L.σ j)).mult x : ℂ) * (φ : E4 → ℂ) x) =
        fun _ : ℕ => ((1 / 2 : ℝ) : ℂ) * ψ 0 := by
    ext j
    exact h_gap (L.σ j) ψ hψ
  rw [hconst_eq] at hconv
  exact tendsto_nhds_unique hconv tendsto_const_nhds

private lemma DiagLimit.nearPosIntSqDist_p
    {Y : ℕ → CountingConfig} (L : DiagLimit Y)
    (h_cond : ∀ k : ℕ, SatisfiesCond1On (Y k) (Metric.closedBall (0 : E4) ((k : ℝ) + 1)))
    (N : ℕ) {i₁ i₂ : Fin (L.m N)} (hne : i₁ ≠ i₂) :
    NearPosIntSqDist (L.p N i₁) (L.p N i₂) := by
  have hj_near : ∀ j : ℕ, N ≤ j → NearPosIntSqDist (L.Q N j i₁) (L.Q N j i₂) := by
    intro j hjN
    have henum := L.hQ_enum N hjN
    have hrad : ((N + 1 : ℕ) : ℝ) ≤ (L.σ j : ℝ) + 1 := by
      have h1 : N ≤ L.σ j := hjN.trans (L.hσ.id_le j)
      have h2 : (N : ℝ) ≤ (L.σ j : ℝ) := Nat.cast_le.mpr h1
      push_cast; linarith
    have hmem₁ : L.Q N j i₁ ∈ Metric.closedBall (0 : E4) ((L.σ j : ℝ) + 1) :=
      Metric.closedBall_subset_closedBall hrad (henum.1 i₁)
    have hmem₂ : L.Q N j i₂ ∈ Metric.closedBall (0 : E4) ((L.σ j : ℝ) + 1) :=
      Metric.closedBall_subset_closedBall hrad (henum.1 i₂)
    have hQ_ne : L.Q N j i₁ ≠ L.Q N j i₂ := by
      intro heq
      let z := L.Q N j i₁
      have hmult_le : (Y (L.σ j)).mult z ≤ 1 := (h_cond (L.σ j)).1 z hmem₁
      have h1_lt : 1 < (Finset.univ.filter (fun k : Fin (L.m N) => L.Q N j k = z)).card :=
        Finset.one_lt_card.mpr
          ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, rfl⟩,
           i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, heq.symm⟩, hne⟩
      rw [henum.2 z (henum.1 i₁)] at h1_lt
      omega
    exact (h_cond (L.σ j)).2 (L.Q N j i₁) hmem₁ (L.Q N j i₂) hmem₂
      (henum.mult_ne_zero i₁) (henum.mult_ne_zero i₂) hQ_ne
  let nseq : ℕ → ℕ := fun j => if hj : N ≤ j then Classical.choose (hj_near j hj) else 1
  have hnseq_ge1 {j : ℕ} (hj : N ≤ j) : 1 ≤ nseq j := by
    dsimp [nseq]; rw [dif_pos hj]; exact (Classical.choose_spec (hj_near j hj)).1
  have hnseq_err {j : ℕ} (hj : N ≤ j) :
      |‖L.Q N j i₁ - L.Q N j i₂‖ ^ 2 - (nseq j : ℝ)| ≤ (10 : ℝ) ^ (-10 : ℤ) := by
    dsimp [nseq]; rw [dif_pos hj]; exact (Classical.choose_spec (hj_near j hj)).2
  have hd_lim : Tendsto (fun j : ℕ => ‖L.Q N j i₁ - L.Q N j i₂‖ ^ 2)
      atTop (nhds (‖L.p N i₁ - L.p N i₂‖ ^ 2)) :=
    (((L.hp_lim N i₁).sub (L.hp_lim N i₂)).norm).pow 2
  rcases (Metric.tendsto_atTop.mp hd_lim) (1 / 4) (by norm_num) with ⟨J₀, hJ₀⟩
  let J : ℕ := max N J₀
  have hJN : N ≤ J := le_max_left N J₀
  have hJJ₀ : J₀ ≤ J := le_max_right N J₀
  let n₀ : ℕ := nseq J
  have hn₀_ge1 : 1 ≤ n₀ := hnseq_ge1 hJN
  have h10_small : (10 : ℝ) ^ (-10 : ℤ) < 1 / 4 := by norm_num
  have h_const_ev : ∀ j ≥ J, nseq j = n₀ := by
    intro j hjJ
    have hjN : N ≤ j := hJN.trans hjJ
    have hjJ₀ : J₀ ≤ j := hJJ₀.trans hjJ
    have hd_j : |‖L.Q N j i₁ - L.Q N j i₂‖ ^ 2 - ‖L.p N i₁ - L.p N i₂‖ ^ 2| < 1 / 4 := by
      simpa only [Real.dist_eq] using hJ₀ j hjJ₀
    have hd_J : |‖L.Q N J i₁ - L.Q N J i₂‖ ^ 2 - ‖L.p N i₁ - L.p N i₂‖ ^ 2| < 1 / 4 := by
      simpa only [Real.dist_eq] using hJ₀ J hJJ₀
    have herr_j := abs_le.mp (hnseq_err hjN)
    have herr_J := abs_le.mp (hnseq_err hJN)
    have h10_eq : (10 : ℝ) ^ (-10 : ℤ) = 1 / 10000000000 := by norm_num
    rw [h10_eq] at herr_j herr_J
    have hbd_j := abs_lt.mp hd_j
    have hbd_J := abs_lt.mp hd_J
    rcases lt_trichotomy (nseq j) n₀ with hlt | heq | hgt
    · have hgap : (nseq j : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      dsimp [n₀] at hgap
      linarith
    · exact heq
    · have hgap : (n₀ : ℝ) + 1 ≤ (nseq j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      dsimp [n₀] at hgap
      linarith
  have herr_lim : Tendsto (fun j : ℕ => |‖L.Q N j i₁ - L.Q N j i₂‖ ^ 2 - (n₀ : ℝ)|)
      atTop (nhds |‖L.p N i₁ - L.p N i₂‖ ^ 2 - (n₀ : ℝ)|) := by
    simpa only [Real.norm_eq_abs] using (hd_lim.sub tendsto_const_nhds).norm
  have hev_le : ∀ᶠ j in atTop,
      |‖L.Q N j i₁ - L.Q N j i₂‖ ^ 2 - (n₀ : ℝ)| ≤ (10 : ℝ) ^ (-10 : ℤ) := by
    filter_upwards [eventually_ge_atTop J] with j hjJ
    rw [← h_const_ev j hjJ]
    exact hnseq_err (hJN.trans hjJ)
  exact ⟨n₀, hn₀_ge1, le_of_tendsto herr_lim hev_le⟩

private lemma DiagLimit.limitConfig_satisfiesCond1
    {Y : ℕ → CountingConfig} (L : DiagLimit Y)
    (h_cond : ∀ k : ℕ, SatisfiesCond1On (Y k) (Metric.closedBall (0 : E4) ((k : ℝ) + 1))) :
    SatisfiesCond1On L.limitConfig Set.univ := by
  refine ⟨fun x _ => ?_, fun x _ y _ hmx hmy hxy => ?_⟩
  · by_contra hgt
    have h1_lt : 1 < L.limitConfig.mult x := by omega
    let N := Nat.floor ‖x‖
    have hx_lt : ‖x‖ < ((N + 1 : ℕ) : ℝ) := by
      dsimp [N]; push_cast; exact Nat.lt_floor_add_one ‖x‖
    rw [L.limitConfig_mult_eq N x hx_lt] at h1_lt
    rcases Finset.one_lt_card.mp h1_lt with ⟨i₁, hi₁, i₂, hi₂, hne⟩
    have hp₁ : L.p N i₁ = x := (Finset.mem_filter.mp hi₁).2
    have hp₂ : L.p N i₂ = x := (Finset.mem_filter.mp hi₂).2
    rcases L.nearPosIntSqDist_p h_cond N hne with ⟨n, hn1, herr⟩
    rw [hp₁, hp₂, sub_self, norm_zero] at herr
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h10_lt : (10 : ℝ) ^ (-10 : ℤ) < 1 := by norm_num
    have herr' := (abs_le.mp herr).1
    norm_num at herr'
    linarith
  · let N : ℕ := max (Nat.floor ‖x‖) (Nat.floor ‖y‖)
    have hx_lt : ‖x‖ < ((N + 1 : ℕ) : ℝ) := by
      have h1 := Nat.lt_floor_add_one ‖x‖
      have h2 : (Nat.floor ‖x‖ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
      push_cast; linarith
    have hy_lt : ‖y‖ < ((N + 1 : ℕ) : ℝ) := by
      have h1 := Nat.lt_floor_add_one ‖y‖
      have h2 : (Nat.floor ‖y‖ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      push_cast; linarith
    rw [L.limitConfig_mult_eq N x hx_lt] at hmx
    rw [L.limitConfig_mult_eq N y hy_lt] at hmy
    rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hmx) with ⟨i₁, hi₁⟩
    rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hmy) with ⟨i₂, hi₂⟩
    have hp₁ : L.p N i₁ = x := (Finset.mem_filter.mp hi₁).2
    have hp₂ : L.p N i₂ = y := (Finset.mem_filter.mp hi₂).2
    have hne : i₁ ≠ i₂ := fun h => hxy (by rw [← hp₁, ← hp₂, h])
    rw [← hp₁, ← hp₂]
    exact L.nearPosIntSqDist_p h_cond N hne

/-! ### Stage 4: Local neighbor transfer from `D₄` congruence of `L.limitConfig` -/

private lemma countInClosedBall_mono_radius (X : CountingConfig) (c : E4)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    X.countInClosedBall c r₁ ≤ X.countInClosedBall c r₂ := by
  unfold CountingConfig.countInClosedBall
  refine Finset.sum_le_sum_of_subset fun x hx => ?_
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx ⊢
  exact ⟨Metric.closedBall_subset_closedBall hr hx.1, hx.2⟩

private lemma neighborSqDistErr_mono (X : CountingConfig) (p : E4)
    {e₁ e₀ : ℝ} (he : e₁ ≤ e₀) (h : X.NeighborSqDistErr p e₁) :
    X.NeighborSqDistErr p e₀ := by
  rcases h with ⟨hmult, hlo, hhi⟩
  refine ⟨hmult, fun q hmq hqp => ?_, ?_⟩
  · linarith [hlo q hmq hqp]
  · exact hhi.trans (countInClosedBall_mono_radius X p (Real.sqrt_le_sqrt (by linarith)))

private lemma eventually_neighborSqDistErr_of_isRigidCopyOfD4
    {Y : ℕ → CountingConfig} (L : DiagLimit Y)
    (h_cond : ∀ k : ℕ, SatisfiesCond1On (Y k) (Metric.closedBall (0 : E4) ((k : ℝ) + 1)))
    (hrigid : L.limitConfig.IsRigidCopyOfD4)
    {e₁ r₀ : ℝ} (he₁_pos : 0 < e₁) (he₁_le : e₁ ≤ 1) (_hr₀_pos : 0 < r₀) :
    ∃ j : ℕ, ∀ p ∈ Metric.closedBall (0 : E4) r₀,
      (Y (L.σ j)).mult p ≠ 0 → (Y (L.σ j)).NeighborSqDistErr p e₁ := by
  rcases hrigid with ⟨t, U, hD_mult⟩
  let D' : Set E4 := (fun v => t + U v) '' D4
  have hD_eq1 {x : E4} (hx : x ∈ D') : L.limitConfig.mult x = 1 := by
    have hm := hD_mult x
    change L.limitConfig.mult x = if x ∈ D' then 1 else 0 at hm
    rw [hm, if_pos hx]
  have hD_of_ne {x : E4} (hmx : L.limitConfig.mult x ≠ 0) : x ∈ D' := by
    by_contra hnot
    have hm := hD_mult x
    change L.limitConfig.mult x = if x ∈ D' then 1 else 0 at hm
    rw [hm, if_neg hnot] at hmx
    exact hmx rfl
  have hD_min_dist {q₁ q₂ : E4} (hq₁ : q₁ ∈ D') (hq₂ : q₂ ∈ D') (hne : q₁ ≠ q₂) :
      Real.sqrt 2 ≤ ‖q₁ - q₂‖ := by
    rcases hq₁ with ⟨v₁, hv₁, rfl⟩
    rcases hq₂ with ⟨v₂, hv₂, rfl⟩
    have hv_ne : v₁ - v₂ ≠ 0 := fun h0 => hne (by rw [sub_eq_zero.mp h0])
    have hv_sub : v₁ - v₂ ∈ D4 := D4_sub_mem hv₁ hv₂
    have hsq : 2 ≤ ‖v₁ - v₂‖ ^ 2 := D4_min_sq_norm hv_sub hv_ne
    have hnorm_eq : ‖(t + U v₁) - (t + U v₂)‖ = ‖v₁ - v₂‖ := by
      have hdiff : (t + U v₁) - (t + U v₂) = U (v₁ - v₂) := by rw [map_sub]; abel
      rw [hdiff, U.norm_map]
    rw [hnorm_eq]
    exact (Real.sqrt_le_left (norm_nonneg _)).mpr hsq
  have hr34 : r₀ + 3 < r₀ + 4 := by linarith
  rcases exists_avoiding_radius L.limitConfig hr34 with ⟨Rstar, hR_lo, _hR_hi, hR_avoid⟩
  let N : ℕ := Nat.floor Rstar + 1
  have hRN : Rstar < ((N + 1 : ℕ) : ℝ) := by
    have hfl := Nat.lt_floor_add_one Rstar
    dsimp [N]; push_cast; linarith
  let I_R : Finset (Fin (L.m N)) := Finset.univ.filter (fun i : Fin (L.m N) => ‖L.p N i‖ < Rstar)
  let η : ℝ := min (1 / 8) (e₁ / 10)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le1 : η ≤ 1 / 8 := min_le_left _ _
  have hη_le2 : η ≤ e₁ / 10 := min_le_right _ _
  have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hsqrt2_ge1 : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have h_sq_lo : 2 - e₁ ≤ (Real.sqrt 2 - 2 * η) ^ 2 := by
    have hexp : (Real.sqrt 2 - 2 * η) ^ 2 =
        (Real.sqrt 2) ^ 2 - 4 * (Real.sqrt 2 * η) + 4 * (η * η) := by ring
    have hm1 : Real.sqrt 2 * η ≤ 2 * η := mul_le_mul_of_nonneg_right hsqrt2_le2 hη_pos.le
    have hm2 : 0 ≤ η * η := mul_self_nonneg η
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linarith
  have h_hi_sqrt : Real.sqrt 2 + 2 * η ≤ Real.sqrt (2 + e₁) := by
    refine (Real.le_sqrt (by linarith) (by linarith)).mpr ?_
    have hexp : (Real.sqrt 2 + 2 * η) ^ 2 =
        (Real.sqrt 2) ^ 2 + 4 * (Real.sqrt 2 * η) + 4 * (η * η) := by ring
    have hm1 : Real.sqrt 2 * η ≤ 2 * η := mul_le_mul_of_nonneg_right hsqrt2_le2 hη_pos.le
    have hm2 : η * η ≤ (1 / 8) * η := mul_le_mul_of_nonneg_right hη_le1 hη_pos.le
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linarith
  have hev_ge := eventually_ge_atTop (max N (Nat.ceil r₀))
  have hev_bij := L.eventually_ball_bijection Rstar hR_avoid N hRN
  have hev_close : ∀ᶠ j in atTop, ∀ i : Fin (L.m N), dist (L.Q N j i) (L.p N i) < η :=
    eventually_all.mpr fun i => Metric.tendsto_nhds.mp (L.hp_lim N i) η hη_pos
  rcases ((hev_ge.and hev_bij).and hev_close).exists with ⟨j, ⟨hj_max, hjN, hbij⟩, hclose⟩
  have hjr₀ : Nat.ceil r₀ ≤ j := (le_max_right N (Nat.ceil r₀)).trans hj_max
  have henum := L.hQ_enum N hjN
  refine ⟨j, fun p hp_mem hmp => ?_⟩
  have hp_norm : ‖p‖ ≤ r₀ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hp_mem
  have hp_mult1 : (Y (L.σ j)).mult p = 1 := by
    have hrad : r₀ ≤ (L.σ j : ℝ) + 1 := by
      have h1 : r₀ ≤ (Nat.ceil r₀ : ℝ) := Nat.le_ceil r₀
      have h2 : (Nat.ceil r₀ : ℝ) ≤ (L.σ j : ℝ) :=
        Nat.cast_le.mpr (hjr₀.trans (L.hσ.id_le j))
      linarith
    have hp_cond_ball : p ∈ Metric.closedBall (0 : E4) ((L.σ j : ℝ) + 1) :=
      Metric.closedBall_subset_closedBall hrad hp_mem
    have hle1 := (h_cond (L.σ j)).1 p hp_cond_ball
    omega
  have hp_ballR : p ∈ Metric.ball (0 : E4) Rstar := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hp_cballN : p ∈ Metric.closedBall (0 : E4) ((N + 1 : ℕ) : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have hp_card_pos : 0 < (Finset.univ.filter (fun i : Fin (L.m N) => L.Q N j i = p)).card := by
    rw [henum.2 p hp_cballN]; omega
  rcases Finset.card_pos.mp hp_card_pos with ⟨i_p, hi_p_mem⟩
  have hQi_p : L.Q N j i_p = p := (Finset.mem_filter.mp hi_p_mem).2
  have hi_p_IR : i_p ∈ I_R := (hbij i_p).mp (hQi_p.symm ▸ hp_ballR)
  let q : E4 := L.p N i_p
  have hq_ltR : ‖q‖ < Rstar := (Finset.mem_filter.mp hi_p_IR).2
  have hq_ltN : ‖q‖ < ((N + 1 : ℕ) : ℝ) := hq_ltR.trans hRN
  have hq_D : q ∈ D' := hD_of_ne (L.limitConfig_mult_p_ne_zero N i_p hq_ltN)
  have hpq_close : ‖p - q‖ < η := by
    rw [← hQi_p]; simpa only [dist_eq_norm] using hclose i_p
  refine ⟨hp_mult1, ?_, ?_⟩
  · intro p' hmp' hne'
    by_cases hp'_ball : p' ∈ Metric.ball (0 : E4) Rstar
    · have hp'_cballN : p' ∈ Metric.closedBall (0 : E4) ((N + 1 : ℕ) : ℝ) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball hRN.le hp'_ball)
      have hp'_card_pos :
          0 < (Finset.univ.filter (fun i : Fin (L.m N) => L.Q N j i = p')).card := by
        rw [henum.2 p' hp'_cballN]; exact Nat.pos_of_ne_zero hmp'
      rcases Finset.card_pos.mp hp'_card_pos with ⟨i', hi'_mem⟩
      have hQi' : L.Q N j i' = p' := (Finset.mem_filter.mp hi'_mem).2
      have hi'_ne : i' ≠ i_p := fun heq => hne' (by rw [← hQi', ← hQi_p, heq])
      have hi'_IR : i' ∈ I_R := (hbij i').mp (hQi'.symm ▸ hp'_ball)
      let q' : E4 := L.p N i'
      have hq'_ltN : ‖q'‖ < ((N + 1 : ℕ) : ℝ) := ((Finset.mem_filter.mp hi'_IR).2).trans hRN
      have hq'_D : q' ∈ D' := hD_of_ne (L.limitConfig_mult_p_ne_zero N i' hq'_ltN)
      have hq'_ne : q' ≠ q := by
        intro hqq
        have h1_lt : 1 < (Finset.univ.filter (fun k : Fin (L.m N) => L.p N k = q)).card :=
          Finset.one_lt_card.mpr
            ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ i', hqq⟩,
             i_p, Finset.mem_filter.mpr ⟨Finset.mem_univ i_p, rfl⟩, hi'_ne⟩
        have hmult_q : L.limitConfig.mult q = 1 := hD_eq1 hq_D
        rw [L.limitConfig_mult_eq N q hq_ltN] at hmult_q
        omega
      have hmin : Real.sqrt 2 ≤ ‖q' - q‖ := hD_min_dist hq'_D hq_D hq'_ne
      have hp'q'_close : ‖q' - p'‖ < η := by
        rw [norm_sub_rev, ← hQi']; simpa only [dist_eq_norm] using hclose i'
      have htr : ‖q' - q‖ ≤ ‖q' - p'‖ + ‖p' - p‖ + ‖p - q‖ := by
        have hid : q' - q = (q' - p') + (p' - p) + (p - q) := by abel
        rw [hid]
        exact norm_add_three_le _ _ _
      have hlo_norm : Real.sqrt 2 - 2 * η ≤ ‖p' - p‖ := by linarith
      have hlo_sq : (Real.sqrt 2 - 2 * η) ^ 2 ≤ ‖p' - p‖ ^ 2 :=
        pow_le_pow_left₀ (by linarith) hlo_norm 2
      exact h_sq_lo.trans hlo_sq
    · rw [Metric.mem_ball, dist_zero_right, not_lt] at hp'_ball
      have htr : 3 ≤ ‖p' - p‖ := by
        have hsub := norm_sub_norm_le p' p
        linarith
      have hsq9 : (3 : ℝ) ^ 2 ≤ ‖p' - p‖ ^ 2 := pow_le_pow_left₀ (by norm_num) htr 2
      linarith
  · rcases hq_D with ⟨v₀, hv₀, hq_eq⟩
    let rootFinset : Finset (Fin 6 × Fin 4) := Finset.univ ×ˢ Finset.univ
    let shiftRoot : Fin 6 × Fin 4 → E4 := fun idx => q + U (rootOf idx)
    have hshift_inj : Function.Injective shiftRoot := by
      intro idx₁ idx₂ h
      have hU : U (rootOf idx₁) = U (rootOf idx₂) := by
        calc
          U (rootOf idx₁) = (q + U (rootOf idx₁)) - q := (add_sub_cancel_left q _).symm
          _ = (q + U (rootOf idx₂)) - q := by exact congr_arg (· - q) h
          _ = U (rootOf idx₂) := add_sub_cancel_left q _
      exact rootOf_injective (U.injective hU)
    let S24 : Finset E4 := rootFinset.image shiftRoot
    have hcard24 : S24.card = 24 := by
      rw [Finset.card_image_of_injective _ hshift_inj, Finset.card_product,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    have hq_notMem : q ∉ S24 := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨idx, _, h_eq⟩
      have hU0 : U (rootOf idx) = 0 := by
        calc
          U (rootOf idx) = (q + U (rootOf idx)) - q := (add_sub_cancel_left q _).symm
          _ = q - q := by exact congr_arg (· - q) h_eq
          _ = 0 := sub_self q
      have hr0 : rootOf idx = 0 := U.injective (by rw [hU0, map_zero])
      exact rootOf_ne_zero idx hr0
    let S25 : Finset E4 := insert q S24
    have hcard25 : S25.card = 25 := by
      rw [Finset.card_insert_of_notMem hq_notMem, hcard24]
    have hS25_props : ∀ w ∈ S25, w ∈ D' ∧ ‖w - q‖ ≤ Real.sqrt 2 := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw24
      · refine ⟨⟨v₀, hv₀, hq_eq⟩, ?_⟩
        rw [sub_self, norm_zero]
        exact Real.sqrt_nonneg 2
      · rcases Finset.mem_image.mp hw24 with ⟨idx, _, rfl⟩
        refine ⟨⟨v₀ + rootOf idx, D4_add_mem hv₀ (rootOf_mem_D4 idx), ?_⟩, ?_⟩
        · dsimp [shiftRoot]; rw [← hq_eq, map_add, add_assoc]
        · dsimp [shiftRoot]; rw [add_sub_cancel_left, U.norm_map, rootOf_norm]
    have hS25_ex : ∀ w ∈ S25, ∃ k : Fin (L.m N), L.p N k = w := by
      intro w hw
      rcases hS25_props w hw with ⟨hw_D, hw_dist⟩
      have hw_ltN : ‖w‖ < ((N + 1 : ℕ) : ℝ) := by
        have hid : w = (w - q) + (q - p) + p := by abel
        have htr : ‖w‖ ≤ ‖w - q‖ + ‖q - p‖ + ‖p‖ := by
          calc ‖w‖ = ‖(w - q) + (q - p) + p‖ := congrArg norm hid
            _ ≤ ‖w - q‖ + ‖q - p‖ + ‖p‖ := norm_add_three_le _ _ _
        have hqp : ‖q - p‖ < η := by rwa [norm_sub_rev]
        linarith
      have hmult_w : L.limitConfig.mult w = 1 := hD_eq1 hw_D
      rw [L.limitConfig_mult_eq N w hw_ltN] at hmult_w
      have hpos : 0 < (Finset.univ.filter (fun k : Fin (L.m N) => L.p N k = w)).card := by
        omega
      rcases Finset.card_pos.mp hpos with ⟨k, hk⟩
      exact ⟨k, (Finset.mem_filter.mp hk).2⟩
    let liftIdx : E4 → Fin (L.m N) :=
      fun w => if hex : ∃ k : Fin (L.m N), L.p N k = w then Classical.choose hex else i_p
    have hlift_spec : ∀ {w : E4}, w ∈ S25 → L.p N (liftIdx w) = w := by
      intro w hw
      have hex := hS25_ex w hw
      dsimp [liftIdx]
      rw [dif_pos hex]
      exact Classical.choose_spec hex
    have hlift_inj : Set.InjOn liftIdx (S25 : Set E4) := by
      intro w₁ hw₁ w₂ hw₂ heq
      rw [← hlift_spec hw₁, ← hlift_spec hw₂, heq]
    have himg_sub :
        S25.image liftIdx ⊆
          Finset.univ.filter (fun k : Fin (L.m N) =>
            L.Q N j k ∈ Metric.closedBall p (Real.sqrt (2 + e₁))) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
      rcases hS25_props w hw with ⟨_, hw_dist⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Metric.mem_closedBall.mpr ?_⟩
      rw [dist_eq_norm]
      have hpk : L.p N (liftIdx w) = w := hlift_spec hw
      have hQk_close : ‖L.Q N j (liftIdx w) - w‖ < η := by
        have h := hclose (liftIdx w)
        rw [dist_eq_norm, hpk] at h
        exact h
      have hid : L.Q N j (liftIdx w) - p =
          (L.Q N j (liftIdx w) - w) + (w - q) + (q - p) := by abel
      have htr : ‖L.Q N j (liftIdx w) - p‖ ≤
          ‖L.Q N j (liftIdx w) - w‖ + ‖w - q‖ + ‖q - p‖ := by
        rw [hid]; exact norm_add_three_le _ _ _
      have hqp : ‖q - p‖ < η := by rwa [norm_sub_rev]
      linarith
    have hsqrt_le2 : Real.sqrt (2 + e₁) ≤ 2 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
    have hcball_sub :
        Metric.closedBall p (Real.sqrt (2 + e₁)) ⊆
          Metric.closedBall (0 : E4) ((N + 1 : ℕ) : ℝ) := by
      intro z hz
      have hd : ‖z - p‖ ≤ Real.sqrt (2 + e₁) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have htr : ‖z‖ ≤ ‖z - p‖ + ‖p‖ := by simpa [sub_add_cancel] using norm_add_le (z - p) p
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    rw [← henum.card_filter_closedBall p (Real.sqrt (2 + e₁)) hcball_sub]
    calc
      25 = S25.card := hcard25.symm
      _ = (S25.image liftIdx).card := (Finset.card_image_of_injOn hlift_inj).symm
      _ ≤ (Finset.univ.filter (fun k : Fin (L.m N) =>
            L.Q N j k ∈ Metric.closedBall p (Real.sqrt (2 + e₁)))).card :=
          Finset.card_le_card himg_sub

end OneBallHelpers

/-- **Theorem 2 (One-ball local rigidity test).** -/
theorem theorem_2_proof
    (hG : InputG) (hAC : InputAC) (hH : InputH) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (X : CountingConfig),
        X.IsTranslationBounded →
        X.HasUnitFourierGap →
        (∃ c : E4, SatisfiesCond1On X (Metric.closedBall c R)) →
        X.IsRigidCopyOfD4 := by
  by_contra h_not
  have h_forall (k : ℕ) :
      ∃ (X : CountingConfig) (c : E4),
        X.IsTranslationBounded ∧ X.HasUnitFourierGap ∧
          SatisfiesCond1On X (Metric.closedBall c ((k : ℝ) + 1)) ∧ ¬ X.IsRigidCopyOfD4 := by
    by_contra hk
    apply h_not
    refine ⟨(k : ℝ) + 1, by positivity, fun X htb hgap ⟨c, hcond⟩ => ?_⟩
    by_contra hnot_d4
    exact hk ⟨X, c, htb, hgap, hcond, hnot_d4⟩
  choose Xseq cseq hX_tb hX_gap hX_cond hX_not using h_forall
  let Y : ℕ → CountingConfig := fun k => (Xseq k).translate (-cseq k)
  have hY_tb (k : ℕ) : (Y k).IsTranslationBounded :=
    isTranslationBounded_translate (hX_tb k) (-cseq k)
  have hY_gap (k : ℕ) : (Y k).HasUnitFourierGap :=
    hasUnitFourierGap_translate (hX_gap k) (-cseq k)
  have hY_cond (k : ℕ) : SatisfiesCond1On (Y k) (Metric.closedBall (0 : E4) ((k : ℝ) + 1)) :=
    satisfiesCond1On_translate_neg (hX_cond k)
  have hY_not (k : ℕ) : ¬ (Y k).IsRigidCopyOfD4 :=
    fun h => hX_not k (isRigidCopyOfD4_of_translate h)
  rcases uniform_unit_ball_bound_of_unit_gap with ⟨M₀, hM₀⟩
  have hY_unit (k : ℕ) (y : E4) : (Y k).countInClosedBall y 1 ≤ M₀ :=
    hM₀ (Y k) (hY_tb k) (hY_gap k) y
  let L : DiagLimit Y := buildDiagLimit Y M₀ hY_unit
  have hlim_tb : L.limitConfig.IsTranslationBounded :=
    ⟨625 * M₀, L.limitConfig_unit_bound M₀ hY_unit⟩
  have hlim_gap : L.limitConfig.HasUnitFourierGap :=
    L.limitConfig_hasUnitFourierGap M₀ hY_unit hY_gap
  have hlim_cond : SatisfiesCond1On L.limitConfig Set.univ :=
    L.limitConfig_satisfiesCond1 hY_cond
  have hlim_d4 : L.limitConfig.IsRigidCopyOfD4 :=
    theorem_2_global_integral_proof hG hAC L.limitConfig hlim_tb hlim_gap hlim_cond
  rcases hH.one_ball_rigidity with ⟨e₀, r₀, he₀_pos, hr₀_pos, h_one_ball⟩
  let e₁ : ℝ := min e₀ 1
  have he₁_pos : 0 < e₁ := lt_min he₀_pos zero_lt_one
  have he₁_le1 : e₁ ≤ 1 := min_le_right e₀ 1
  have he₁_le0 : e₁ ≤ e₀ := min_le_left e₀ 1
  rcases eventually_neighborSqDistErr_of_isRigidCopyOfD4 L hY_cond hlim_d4
      he₁_pos he₁_le1 hr₀_pos with ⟨j, hj⟩
  have h_rig_j : (Y (L.σ j)).IsRigidCopyOfD4 :=
    h_one_ball (Y (L.σ j)) (hY_tb (L.σ j)) (hY_gap (L.σ j))
      ⟨0, fun p hp hmp => neighborSqDistErr_mono (Y (L.σ j)) p he₁_le0 (hj p hp hmp)⟩
  exact hY_not (L.σ j) h_rig_j

end IntegralSquaredDist
