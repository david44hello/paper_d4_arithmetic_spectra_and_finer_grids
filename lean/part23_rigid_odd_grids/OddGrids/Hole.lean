-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Base
public import OddGrids.OrbitData

@[expose] public section
noncomputable section
namespace OddGrids
open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace SchwartzMap ContDiff Topology Classical

private lemma hole_countable : Countable D4 := by
  apply Set.countable_coe_iff.mpr
  refine (Set.countable_range intVec).mono ?_
  rintro x ⟨z, hz, -⟩
  exact ⟨z, by ext i; exact (hz i).symm⟩

/-- Integrate a series with bounded multipliers against a finite measure. -/
private lemma hole_integral {α : Type} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {u : D4 → ℂ} (hu : Summable fun v => ‖u v‖)
    (z : D4 → α → ℂ) (hm : ∀ v, AEStronglyMeasurable (z v) ν)
    (hb : ∀ v, ∀ᵐ x ∂ν, ‖z v x‖ ≤ 1)
    {F : α → ℂ} (hF : ∀ᵐ x ∂ν, HasSum (fun v => z v x * u v) (F x)) :
    Integrable F ν ∧ HasSum (fun v => (∫ x, z v x ∂ν) * u v) (∫ x, F x ∂ν) := by
  let := hole_countable
  have hmeas (v : D4) : AEStronglyMeasurable (fun x => z v x * u v) ν :=
    (hm v).mul_const _
  have hbound (v : D4) : ∀ᵐ x ∂ν, ‖z v x * u v‖ ≤ ‖u v‖ := by
    filter_upwards [hb v] with x hx
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hx
  constructor
  · apply (integrable_const (∑' v, ‖u v‖)).mono'
    · exact (AEStronglyMeasurable.tsum hmeas).congr (hF.mono fun x hx => hx.tsum_eq)
    · filter_upwards [hF, ae_all_iff.mpr hbound] with x hx h
      exact hx.norm_le_of_bounded hu.hasSum h
  · have h := hasSum_integral_of_dominated_convergence (fun v _ => ‖u v‖)
      hmeas hbound (Eventually.of_forall fun _ => hu) (integrable_const _) hF
    simpa only [integral_mul_const] using h

private lemma hole_phase (v t : E4) :
    combPhase v t = Complex.exp ((↑(-(2 * π * ⟪v, t⟫_ℝ)) : ℂ) * Complex.I) := by
  unfold combPhase
  congr 1
  push_cast
  ring

private lemma hole_character (μ : Measure E4) [IsFiniteMeasure μ] (v : E4)
    (hi : (∫ t, Real.sin (2 * π * ⟪v, t⟫_ℝ) ∂μ) = 0) :
    (∫ t, combPhase v t ∂μ) = (coeff μ v : ℂ) := by
  have hint : Integrable (combPhase v) μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact (by unfold combPhase; fun_prop : Continuous _).aestronglyMeasurable
    · exact Eventually.of_forall fun t => by rw [hole_phase, Complex.norm_exp_ofReal_mul_I]
  apply Complex.ext
  · change RCLike.re (∫ t, combPhase v t ∂μ) = _
    rw [← integral_re hint, Complex.ofReal_re, coeff]
    apply integral_congr_ae
    filter_upwards with t
    change (combPhase v t).re = _
    rw [hole_phase, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  · change RCLike.im (∫ t, combPhase v t ∂μ) = _
    rw [← integral_im hint, Complex.ofReal_im, ← neg_zero, ← hi, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with t
    change (combPhase v t).im = _
    rw [hole_phase, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

variable {s : ℝ} {X : Config} {g : E4 ≃ᵢ E4}

/-- Weight the gap identity at the origin by the occupation there. -/
private lemma hole_array (L : OrbitLaw s X g) (hgap : ∀ᵐ a ∂L.ρ, ArrayGap s a)
    (μ : Measure E4)
    (hc : ∀ v ∈ D4, (∫ a, a 0 * a v ∂L.ρ) = s^4 * coeff μ v)
    (f : 𝓢(E4, ℂ)) (hf : HasCompactSupport f)
    (hball : tsupport f ⊆ Metric.ball (0 : E4) 1) (h0 : f 0 = 0)
    (hu : Summable fun v : D4 => ‖(𝓕 f) (s • v.val)‖) :
    HasSum (fun v : D4 => ((s : ℂ)^4 * (coeff μ v.val : ℂ)) * (𝓕 f) (s • v.val)) 0 := by
  let := L.prob
  have hD : (0 : E4) ∈ D4 := ⟨0, by simp, by simp⟩
  let z (v : D4) (a : E4 → ℝ) : ℂ := ↑(a 0 * a v.val)
  have hm (v : D4) : AEStronglyMeasurable (z v) L.ρ :=
    ((measurable_pi_apply 0).mul (measurable_pi_apply v.val)).complex_ofReal.aestronglyMeasurable
  have hb (v : D4) : ∀ᵐ a ∂L.ρ, ‖z v a‖ ≤ 1 := by
    filter_upwards [L.binary] with a ha
    rcases ha 0 hD with h | h <;> rcases ha v.val v.property with h' | h' <;> simp [z, h, h']
  have hF : ∀ᵐ a ∂L.ρ, HasSum (fun v : D4 => z v a * (𝓕 f) (s • v.val)) 0 := by
    filter_upwards [hgap] with a ha
    simpa only [z, zero_add, h0, mul_zero, Complex.ofReal_mul, mul_assoc] using
      (ha 0 hD f hf hball).mul_left (a 0 : ℂ)
  have h := (hole_integral hu z hm hb (F := fun _ => 0) hF).2
  rw [integral_zero] at h
  refine h.congr_fun fun v => ?_
  dsimp only [z]
  rw [integral_complex_ofReal, hc v.val v.property, Complex.ofReal_mul, Complex.ofReal_pow]

/-- The twisted comb and the array produce the same series of integrals, up to scale. -/
private lemma hole_dual (hs : 0 < s) (μ : Measure E4) [IsFiniteMeasure μ]
    (hi : ∀ v ∈ D4, (∫ t, Real.sin (2 * π * ⟪v,t⟫_ℝ) ∂μ) = 0)
    {u : D4 → ℂ} (hu : Summable fun v => ‖u v‖)
    (h : HasSum (fun v : D4 => ((s : ℂ)^4 * (coeff μ v.val : ℂ)) * u v) 0)
    {B : E4 → ℝ} (hB : 0 ≤ B)
    (ht : ∀ t, HasSum (fun v : D4 => combPhase v.val t * u v)
      ((1 / (2 * (s : ℂ)^4)) * (B t : ℂ))) :
    ∀ᵐ t ∂μ, B t = 0 := by
  let c : ℂ := 1 / (2 * (s : ℂ)^4)
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hc : c ≠ 0 := one_div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hs'))
  have hm (v : D4) : AEStronglyMeasurable (combPhase v.val) μ :=
    (by unfold combPhase; fun_prop : Continuous _).aestronglyMeasurable
  have hb (v : D4) : ∀ᵐ t ∂μ, ‖combPhase v.val t‖ ≤ 1 :=
    Eventually.of_forall fun t => by rw [hole_phase, Complex.norm_exp_ofReal_mul_I]
  obtain ⟨hI, hsum⟩ := hole_integral hu (fun v => combPhase v.val) hm hb
    (F := fun t => c * (B t : ℂ)) (Eventually.of_forall ht)
  have hzero : (s : ℂ)^4 * (∫ t, c * (B t : ℂ) ∂μ) = 0 := by
    refine HasSum.unique ?_ h
    refine (hsum.mul_left _).congr_fun fun v => ?_
    rw [hole_character μ v.val (hi v.val v.property), mul_assoc]
  rw [integral_const_mul, integral_complex_ofReal] at hzero
  have hBint : Integrable (fun t => (B t : ℂ)) μ := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using hI.const_mul c⁻¹
  have hreal : Integrable B μ := hBint.re
  apply (integral_eq_zero_iff_of_nonneg hB hreal).mp
  simpa only [mul_eq_zero, pow_ne_zero 4 hs', hc, false_or, Complex.ofReal_eq_zero] using hzero

/-- Doubling embeds the dual lattice into the checkerboard. -/
private def hole_double (w : P4) : D4 := by
  refine ⟨(2 : ℝ) • w.val, ?_⟩
  rcases w.property with ⟨z, hz⟩ | ⟨z, hz⟩
  · refine ⟨fun i => 2 * z i, ?_, ?_⟩
    · intro i
      change 2 * w.val i = _
      rw [hz]
      push_cast
      rfl
    · rw [← Finset.mul_sum]
      exact even_two_mul _
  · refine ⟨fun i => 2 * z i + 1, ?_, ?_⟩
    · intro i
      change 2 * w.val i = _
      rw [hz]
      push_cast
      ring
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact (even_two_mul _).add (by norm_num)

/-- Only finitely many lifts can meet the test support. -/
private lemma hole_lifts (hs : 0 < s) (t : E4) {b : E4 → ℝ}
    (hb : Function.support b ⊆ Metric.ball (0 : E4) 1) :
    Summable (fun w : P4 => b (s⁻¹ • (w.val - t))) := by
  have hinj : Function.Injective hole_double := by
    intro w u h
    exact Subtype.ext (smul_right_injective E4 (two_ne_zero : (2 : ℝ) ≠ 0)
      (congrArg Subtype.val h))
  apply summable_of_hasFiniteSupport
  refine ((checkerboard.finite (2 * (s + ‖t‖))).preimage hinj.injOn).subset ?_
  intro w hw
  have h : s⁻¹ • (w.val - t) ∈ Metric.ball (0 : E4) 1 := hb hw
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hs), inv_mul_lt_iff₀ hs, mul_one] at h
  change ‖(2 : ℝ) • w.val‖ < 2 * (s + ‖t‖)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  calc
    ‖w.val‖ = ‖w.val - t + t‖ := by rw [sub_add_cancel]
    _ ≤ ‖w.val - t‖ + ‖t‖ := norm_add_le _ _
    _ < s + ‖t‖ := by gcongr

private lemma hole_neg {w : E4} (hw : w ∈ P4) : -w ∈ P4 := by
  rcases hw with ⟨z, hz⟩ | ⟨z, hz⟩
  · left
    exact ⟨fun i => -z i, fun i => by change -w i = _; rw [hz, Int.cast_neg]⟩
  · right
    refine ⟨fun i => -z i - 1, fun i => ?_⟩
    change -w i = _
    rw [hz]
    push_cast
    ring

/-- Use a smooth test positive precisely on the punctured ball of radius `r`.
Its topological support lies inside the unit ball, and its value at zero vanishes. -/
private lemma hole_ball (tw : TwistedComb) (hs : 0 < s) (L : OrbitLaw s X g)
    (hgap : ∀ᵐ a ∂L.ρ, ArrayGap s a) (μ : Measure E4) [IsFiniteMeasure μ]
    (hc : ∀ v ∈ D4, (∫ a, a 0 * a v ∂L.ρ) = s^4 * coeff μ v)
    (hi : ∀ v ∈ D4, (∫ t, Real.sin (2 * π * ⟪v,t⟫_ℝ) ∂μ) = 0)
    {r : ℝ} (hr : r < 1) :
    ∀ᵐ t ∂μ, ∀ w : P4, s⁻¹ • (w.val - t) ∉ Metric.ball (0 : E4) r \ {0} := by
  have hopen : IsOpen (Metric.ball (0 : E4) r \ {0}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  obtain ⟨b, hb, hd, hpos⟩ := hopen.exists_contDiff_support_eq (n := ⊤)
  have hnonneg (x : E4) : 0 ≤ b x := (hpos (Set.mem_range_self x)).1
  have hsupp : Function.support b ⊆ Metric.closedBall (0 : E4) r := by
    rw [hb]
    exact Set.sdiff_subset.trans Metric.ball_subset_closedBall
  have hb0 : b 0 = 0 := by
    by_contra h
    have hmem : (0 : E4) ∈ Function.support b := h
    rw [hb] at hmem
    exact hmem.2 rfl
  let F := Complex.ofReal ∘ b
  have hS : tsupport F ⊆ Metric.closedBall (0 : E4) r :=
    (tsupport_comp_subset Complex.ofReal_zero b).trans
      (closure_minimal hsupp Metric.isClosed_closedBall)
  have hK : HasCompactSupport F :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport F) hS
  let f := hK.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hd)
  have hf0 : f 0 = 0 := by
    change (b 0 : ℂ) = 0
    rw [hb0, Complex.ofReal_zero]
  have hu : Summable (fun v : D4 => ‖(𝓕 f) (s • v.val)‖) := by
    simpa [combPhase] using (tw s hs 0 f).summable.norm
  have ha := hole_array L hgap μ hc f hK (hS.trans (Metric.closedBall_subset_ball hr)) hf0 hu
  let B (t : E4) := ∑' w : P4, b (s⁻¹ • (w.val - t))
  have hB : 0 ≤ B := fun _ => tsum_nonneg fun _ => hnonneg _
  have hz : ∀ᵐ t ∂μ, B t = 0 := by
    refine hole_dual hs μ hi hu ha hB (fun t => ?_)
    unfold B
    rw [Complex.ofReal_tsum]
    exact tw s hs t f
  filter_upwards [hz] with t ht
  intro w hw
  have hm := hole_lifts hs t (hsupp.trans (Metric.closedBall_subset_ball hr))
  have hle : b (s⁻¹ • (w.val - t)) ≤ B t := hm.le_tsum w fun _ _ => hnonneg _
  rw [ht] at hle
  rw [← hb] at hw
  exact hw (hle.antisymm (hnonneg _))

/-- Away from the zero class, every lift of the spectral measure is at
distance at least `s` from the origin almost surely. -/
theorem spectral_hole (tw : TwistedComb) {s : ℝ} (hs : 0 < s)
    {X : Config} {g : E4 ≃ᵢ E4} (L : OrbitLaw s X g)
    (hgap : ∀ᵐ a ∂L.ρ, ArrayGap s a) (μ : Measure E4) [IsFiniteMeasure μ]
    (hr : Reduced μ)
    (hc : ∀ v ∈ D4, (∫ a, a 0 * a v ∂L.ρ) = s^4 * coeff μ v)
    (hi : ∀ v ∈ D4, (∫ t, Real.sin (2 * π * ⟪v,t⟫_ℝ) ∂μ) = 0) :
    ∀ᵐ t ∂μ, t = 0 ∨ ∀ w ∈ P4, s^2 ≤ ‖t + w‖^2 := by
  have hall : ∀ᵐ t ∂μ, ∀ q : {q : ℚ // (q : ℝ) < 1}, ∀ w : P4,
      s⁻¹ • (w.val - t) ∉ Metric.ball (0 : E4) (q.val : ℝ) \ {0} :=
    ae_all_iff.mpr fun q => hole_ball tw hs L hgap μ hc hi q.property
  filter_upwards [hr, hall] with t ht h
  by_cases ht0 : t = 0
  · exact Or.inl ht0
  right
  intro w hw
  let u : P4 := ⟨-w, hole_neg hw⟩
  have hne : u.val ≠ t := by
    intro he
    exact ht0 (ht (he ▸ u.property))
  have hdist : s ≤ ‖t + w‖ := by
    by_contra! hlt
    have hlt' : ‖s⁻¹ • (u.val - t)‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), inv_mul_lt_iff₀ hs,
        mul_one, norm_sub_rev]
      change ‖t - -w‖ < s
      rwa [sub_neg_eq_add]
    obtain ⟨q, hq, hq1⟩ := exists_rat_btwn hlt'
    apply h ⟨q, hq1⟩ u
    exact ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hq,
      smul_ne_zero (inv_ne_zero hs.ne') (sub_ne_zero.mpr hne)⟩
  exact pow_le_pow_left₀ hs.le hdist _

end OddGrids
