-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Base

@[expose] public section
noncomputable section
namespace OddGrids
open Real MeasureTheory Filter
open scoped InnerProductSpace Topology

/-! The shell and the atom. -/

private lemma shell3_zero : shell3 0 = 6 := by
  norm_num [shell3, Fin.sum_univ_succ, Fin.card_Ioi]

private def axis (i : Fin 4) : E4 := EuclideanSpace.single i 1

private lemma plus_mem (i j : Fin 4) : axis i + axis j ∈ D4 := by
  refine ⟨fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0), ?_, ?_⟩
  · intro k
    simp [axis, EuclideanSpace.single, PiLp.single_apply]
  · simp [Finset.sum_add_distrib]

private lemma minus_mem (i j : Fin 4) : axis i - axis j ∈ D4 := by
  refine ⟨fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0), ?_, ?_⟩
  · intro k
    simp [axis, EuclideanSpace.single, PiLp.single_apply]
  · simp [Finset.sum_sub_distrib]

private def wave (v t : E4) : ℝ := cos (2 * π * ⟪v, t⟫_ℝ)
private def pair (i j : Fin 4) (t : E4) : ℝ := cos (2 * π * t i) * cos (2 * π * t j)

private lemma pair_eq (i j : Fin 4) :
    pair i j = fun t => (1/2 : ℝ) * (wave (axis i + axis j) t + wave (axis i - axis j) t) := by
  funext t
  simp only [pair, wave, axis, inner_add_left, inner_sub_left, EuclideanSpace.inner_single_left,
    map_one, one_mul, mul_add, mul_sub, cos_add, cos_sub]
  ring

section
variable {μ : Measure E4} [IsProbabilityMeasure μ]

private lemma wave_integrable (v : E4) : Integrable (wave v) μ := by
  refine Integrable.of_bound (by unfold wave; fun_prop) 1 (Eventually.of_forall fun t => ?_)
  exact (Real.norm_eq_abs _).le.trans (abs_cos_le_one _)

private lemma pair_integrable (i j : Fin 4) : Integrable (pair i j) μ := by
  rw [pair_eq]
  exact ((wave_integrable _).add (wave_integrable _)).const_mul _

private lemma pair_nonneg (hpos : PositiveCoeffs μ) (i j : Fin 4) :
    0 ≤ ∫ t, pair i j t ∂μ := by
  rw [pair_eq, integral_const_mul, integral_add (wave_integrable _) (wave_integrable _)]
  exact mul_nonneg (by norm_num)
    (add_nonneg (hpos _ (plus_mem i j)).1 (hpos _ (minus_mem i j)).1)

private lemma row_integrable (i : Fin 4) :
    Integrable (fun t => ∑ j ∈ Finset.Ioi i, pair i j t) μ :=
  integrable_finsetSum _ fun j _ => pair_integrable i j

private lemma shell_integrable : Integrable shell3 μ :=
  integrable_finsetSum _ fun i _ => row_integrable i

private lemma shell_nonneg (hpos : PositiveCoeffs μ) : 0 ≤ ∫ t, shell3 t ∂μ := by
  change 0 ≤ ∫ t, ∑ i : Fin 4, ∑ j ∈ Finset.Ioi i, pair i j t ∂μ
  rw [integral_finsetSum _ (fun i _ => row_integrable i)]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => pair_integrable i j)]
  exact Finset.sum_nonneg fun j _ => pair_nonneg hpos i j

end

/-- A two-valued function with value x at the atom and y elsewhere. -/
private def twoValues (x y : ℝ) (t : E4) : ℝ :=
  y + ({0} : Set E4).indicator (fun _ => x - y) t

private lemma twoValues_zero (x y : ℝ) : twoValues x y 0 = x := by
  simp [twoValues]

private lemma twoValues_ne (x y : ℝ) {t : E4} (ht : t ≠ 0) : twoValues x y t = y := by
  simp [twoValues, ht]

private lemma twoValues_integrable {μ : Measure E4} [IsProbabilityMeasure μ] (x y : ℝ) :
    Integrable (twoValues x y) μ :=
  (integrable_const y).add ((integrable_const (x - y)).indicator (measurableSet_singleton 0))

private lemma twoValues_integral {μ : Measure E4} [IsProbabilityMeasure μ] (x y : ℝ) :
    ∫ t, twoValues x y t ∂μ = y + μ.real {0} * (x - y) := by
  unfold twoValues
  rw [integral_add (integrable_const _)
    ((integrable_const _).indicator (measurableSet_singleton _)),
    integral_indicator_const _ (measurableSet_singleton _), integral_const]
  simp

private lemma p_three : p 3 = 1/9 := by norm_num [p, m]

/-- §2, equation (1) and its equality implication for k = 3. -/
theorem probBound_three (hO : ThreeO) {b : ℝ} (hb : 0 < b)
    (hV : ∀ μ : Measure E4, IsProbabilityMeasure μ → Integrable (V b) μ) :
    ProbBound 3 b := by
  intro μ hμ _ hpos hmass
  obtain ⟨S, hS⟩ := hO.slope
  obtain ⟨hB, hle, hstrict, hzero, _⟩ := hS b hb
  rw [shell3_zero] at hstrict
  let x := V b 0 - S b * 6
  let y := V b target + S b * (3/4)
  have hxy : 0 < x - y := by dsimp [x, y]; linarith
  let L := fun t => twoValues x y t + S b * shell3 t
  have hL : Integrable L μ :=
    (twoValues_integrable x y).add (shell_integrable.const_mul _)
  have hLoff : ∀ t, t ≠ 0 → L t = V b target + S b * (shell3 t + 3/4) := by
    intro t ht
    dsimp [L, y]
    rw [twoValues_ne _ _ ht]
    ring
  have hLV : L ≤ᵐ[μ] V b := by
    refine Eventually.of_forall fun t => ?_
    by_cases ht : t = 0
    · subst t
      simp [L, twoValues_zero, x, shell3_zero]
    · rw [hLoff t ht]
      exact hle t
  have hmean : J 3 b = y + p 3 * (x - y) := by
    rw [hO.mean b hb, p_three]
    dsimp [x, y]
    ring
  have hI : ∫ t, L t ∂μ = y + μ.real {0} * (x - y) + S b * (∫ t, shell3 t ∂μ) := by
    unfold L
    rw [integral_add (twoValues_integrable _ _) (shell_integrable.const_mul _),
      twoValues_integral, integral_const_mul]
  have hterm := mul_nonneg hB.le (shell_nonneg hpos)
  have hbase : J 3 b ≤ ∫ t, L t ∂μ := by
    rw [hI, hmean]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right hmass hxy.le) y).trans
      (le_add_of_nonneg_right hterm)
  have hbound := integral_mono_ae hL (hV μ hμ) hLV
  refine ⟨hbase.trans hbound, fun heq => ?_⟩
  have hsame := hbound.antisymm (heq.le.trans hbase)
  constructor
  · refine hmass.antisymm' (le_of_mul_le_mul_right ?_ hxy)
    rw [hsame, heq, hmean] at hI
    linarith only [hI, hterm]
  · filter_upwards [(integral_eq_iff_of_ae_le hL (hV μ hμ) hLV).mp hsame] with t ht
    by_cases ht0 : t = 0
    · subst t
      refine Or.inl ⟨0, ?_⟩
      simp
    · exact hzero t ((hLoff t ht0).symm.trans ht)

/-! Divergence of the normalized slope. No limit for the series is an input. -/
namespace Three

private lemma q_pos (b : ℝ) : 0 < q b := exp_pos _

private lemma q_lt_one {b : ℝ} (hb : 0 < b) : q b < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hb)

private lemma r_nonneg (b : ℝ) (n : ℕ) : 0 ≤ r b n := by
  have := q_pos b
  unfold r
  positivity

private lemma r_le_one (b : ℝ) (n : ℕ) : r b n ≤ 1 := by
  unfold r
  rw [div_le_iff₀ (by positivity)]
  linarith [sq_nonneg (q b ^ (2*n+1) - 1)]

private lemma P_nonneg (b : ℝ) : 0 ≤ P b := by
  apply mul_nonneg
  · exact tprod_nonneg fun n => by linarith [r_nonneg b n]
  · apply pow_nonneg
    exact tprod_nonneg fun n => by linarith [r_le_one b n]

private lemma b_nonneg (b : ℝ) (n : ℕ) : 0 ≤ bTerm b n := by
  have := r_nonneg b n
  unfold bTerm
  positivity

private lemma b_le_a (b : ℝ) (n : ℕ) : bTerm b n ≤ aTerm b n :=
  div_le_div_of_nonneg_left (r_nonneg b n) (by linarith [r_le_one b n])
    (by linarith [r_nonneg b n])

private lemma a_summable {b : ℝ} (hb : 0 < b) : Summable (aTerm b) := by
  have hq := (q_pos b).le
  have hq' := q_lt_one hb
  refine Summable.of_nonneg_of_le (fun n => (b_nonneg b n).trans (b_le_a b n)) ?_
    ((summable_geometric_of_lt_one hq hq').mul_left 4)
  intro n
  have hr : r b n ≤ 2 * q b ^ n := by
    refine (div_le_self (by positivity) (by linarith [sq_nonneg (q b ^ (2*n+1))])).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hq'.le (by omega)) (by norm_num)
  calc
    aTerm b n ≤ r b n / (1/2) :=
      div_le_div_of_nonneg_left (r_nonneg b n) (by norm_num) (by linarith [r_le_one b n])
    _ ≤ 4 * q b ^ n := by linarith

private lemma b_summable {b : ℝ} (hb : 0 < b) : Summable (bTerm b) :=
  Summable.of_nonneg_of_le (b_nonneg b) (b_le_a b) (a_summable hb)

private lemma q_tendsto : Tendsto q atTop (𝓝 1) := by
  have h : Tendsto (fun b : ℝ => -(π ^ 2) / b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [← exp_zero]
  exact h.rexp

private lemma b_tendsto (n : ℕ) : Tendsto (fun b => bTerm b n) atTop (𝓝 (2/3)) := by
  have h := q_tendsto.pow (2*n+1)
  have hr : Tendsto (fun b => r b n) atTop (𝓝 1) := by
    rw [show (1 : ℝ) = 2 * 1 ^ (2*n+1) / (1 + (1 ^ (2*n+1)) ^ 2) by norm_num]
    exact (h.const_mul 2).div ((h.pow 2).const_add 1) (by norm_num)
  rw [show (2/3 : ℝ) = 1 / (1 + 1 / 2) by norm_num]
  exact hr.div ((hr.div_const 2).const_add 1) (by norm_num)

/-- Any fixed finite block eventually contributes at least half its length. -/
private lemma series_tendsto : Tendsto (fun b => ∑' n, bTerm b n) atTop atTop := by
  refine tendsto_atTop.2 fun A => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2*A)
  have hblock : ∀ᶠ b in atTop, ∀ n ∈ Finset.range N, 1/2 ≤ bTerm b n :=
    (eventually_all_finset _).2 fun n _ => (b_tendsto n).eventually_const_le (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hblock] with b hb h
  calc
    A ≤ ∑ _n ∈ Finset.range N, (1/2 : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith
    _ ≤ ∑ n ∈ Finset.range N, bTerm b n := Finset.sum_le_sum h
    _ ≤ ∑' n, bTerm b n := (b_summable hb).sum_le_tsum _ fun n _ => b_nonneg b n

private lemma slope_lower {b B : ℝ} (hb : 0 < b) (hprod : Products b B)
    (hv : 0 < V b target) : (7/3) * (∑' n, bTerm b n) ≤ B / V b target := by
  obtain ⟨c, hc, hstar, heq, hB⟩ := hprod
  have hsum := (b_summable hb).tsum_le_tsum (b_le_a b) (a_summable hb)
  apply (le_div_iff₀ hv).2
  rw [hstar]
  calc
    _ = c * (7/3) * (P b * (∑' n, bTerm b n) + Q b * (∑' n, bTerm b n)) := by ring
    _ ≤ c * (7/3) * (P b * (∑' n, aTerm b n) + Q b * (∑' n, bTerm b n)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left hsum (P_nonneg b)) _) (by positivity)
    _ = B := by rw [heq, hB]; ring

end Three

/-- §4. The product identities of O imply divergence in the physical normalization. -/
theorem three_slope_tendsto {B : ℝ → ℝ}
    (hB : ∀ b : ℝ, 0 < b → 17/20 ≤ Three.q b → Three.Products b (B b))
    (htarget : ∀ b : ℝ, 0 < b → exp (-b/3) ≤ V b target) :
    Tendsto (fun b => B b / V b target) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (Three.series_tendsto.const_mul_atTop (r := (7/3 : ℝ)) (by norm_num))
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Three.q_tendsto.eventually_const_le (u := 17/20) (by norm_num)] with b hb hq
  exact Three.slope_lower hb (hB b hb hq) ((exp_pos _).trans_le (htarget b hb))

private lemma shell_le_far (hO : ThreeO)
    (hfar : ∃ C : ℝ, ∀ b ≥ (1 : ℝ), ∀ t, Far 3 t → V b t ≤ C * exp (-b/3))
    (htarget : ∀ b : ℝ, 0 < b → exp (-b/3) ≤ V b target)
    {t : E4} (ht : Far 3 t) : shell3 t ≤ -3/4 := by
  obtain ⟨B, hB⟩ := hO.slope
  obtain ⟨C, hC⟩ := hfar
  have hlim := three_slope_tendsto (B := B) (fun b hb => (hB b hb).2.2.2.2) htarget
  by_contra! h
  have hd : 0 < shell3 t + 3/4 := by linarith
  obtain ⟨b, hb, hlarge⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hlim.eventually (eventually_gt_atTop (|C| / (shell3 t + 3/4))))).exists
  have hb' : 0 < b := by linarith
  have hv := (exp_pos _).trans_le (htarget b hb')
  have hu : V b t ≤ |C| * V b target := by
    apply (hC b hb t ht).trans
    exact mul_le_mul (le_abs_self C) (htarget b hb') (exp_pos _).le (abs_nonneg _)
  have hl : |C| * V b target < B b * (shell3 t + 3/4) := by
    apply (lt_div_iff₀ hv).mp
    rw [← div_mul_eq_mul_div]
    exact (div_lt_iff₀ hd).mp hlarge
  linarith only [hu, hl, hv, (hB b hb').2.1 t]

/-- §4. The atom uses up the whole possible positive contribution to the shell. -/
theorem three_shell_ae (hO : ThreeO)
    (hfar : ∃ C : ℝ, ∀ b ≥ (1 : ℝ), ∀ t, Far 3 t → V b t ≤ C * exp (-b/3))
    (htarget : ∀ b : ℝ, 0 < b → exp (-b/3) ≤ V b target)
    {μ : Measure E4} [IsProbabilityMeasure μ] (hpos : PositiveCoeffs μ)
    (hmass : μ.real {0} = p 3) (hgap : ∀ᵐ t ∂μ, t = 0 ∨ Far 3 t) :
    ∀ᵐ t ∂μ, t ≠ 0 → shell3 t = -3/4 := by
  have hupper : shell3 ≤ᵐ[μ] twoValues 6 (-3/4) := by
    filter_upwards [hgap] with t ht
    by_cases ht0 : t = 0
    · subst t
      rw [shell3_zero, twoValues_zero]
    · rw [twoValues_ne _ _ ht0]
      exact shell_le_far hO hfar htarget (ht.resolve_left ht0)
  have hu : ∫ t, twoValues 6 (-3/4) t ∂μ = 0 := by
    rw [twoValues_integral, hmass, p_three]
    norm_num
  have heq := (integral_mono_ae shell_integrable (twoValues_integrable _ _) hupper).antisymm
    (hu.le.trans (shell_nonneg hpos))
  have hae := (integral_eq_iff_of_ae_le shell_integrable (twoValues_integrable _ _) hupper).mp heq
  filter_upwards [hae] with t ht ht0
  exact ht.trans (twoValues_ne _ _ ht0)

/-- A single full-measure set works simultaneously for all positive b. -/
theorem three_target_ae (hO : ThreeO)
    (hfar : ∃ C : ℝ, ∀ b ≥ (1 : ℝ), ∀ t, Far 3 t → V b t ≤ C * exp (-b/3))
    (htarget : ∀ b : ℝ, 0 < b → exp (-b/3) ≤ V b target)
    {μ : Measure E4} [IsProbabilityMeasure μ] (hpos : PositiveCoeffs μ)
    (hmass : μ.real {0} = p 3) (hgap : ∀ᵐ t ∂μ, t = 0 ∨ Far 3 t) :
    ∀ᵐ t ∂μ, t ≠ 0 → ∀ b : ℝ, 0 < b → V b target ≤ V b t := by
  obtain ⟨B, hB⟩ := hO.slope
  filter_upwards [three_shell_ae hO hfar htarget hpos hmass hgap] with t ht ht0 b hb
  have h := (hB b hb).2.1 t
  rw [ht ht0] at h
  linarith only [h]

end OddGrids
