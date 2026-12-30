-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import OddGrids.Stationary

@[expose] public section
noncomputable section
namespace OddGrids

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace SchwartzMap Topology ContDiff Classical

/-! ### Poisson summation on the standard integer lattice

Adapted from the periodization argument in the proof of the companion paper G.
Use the standard integer span in product coordinates for both the decay
estimate and the fundamental-domain integral. -/

private abbrev R4 := Fin 4 → ℝ
private abbrev Z4 := Fin 4 → ℤ
private abbrev grid := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 4)))

private def gridIndex : Z4 ≃ grid := by
  let e : Z4 → grid := fun z =>
    ⟨fun i => (z i : ℝ), ((Pi.basisFun ℝ (Fin 4)).mem_span_iff_repr_mem ℤ _).mpr
      (fun i => ⟨z i, by simp⟩)⟩
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro z w h
    funext i
    exact Int.cast_injective (α := ℝ) (congrArg (fun x : grid => x.val i) h)
  · intro x
    have hx : ∀ i, ∃ k : ℤ, (k : ℝ) = x.val i := fun i =>
      ((Pi.basisFun ℝ (Fin 4)).mem_span_iff_repr_mem ℤ _).mp x.property i
    choose z hz using hx
    exact ⟨z, Subtype.ext (funext hz)⟩

/-- A single summable bound for all shifts in a bounded set. -/
private lemma grid_bound (f : 𝓢(E4, ℂ)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ u : grid → ℝ, Summable u ∧
      ∀ (z : grid) (x : R4), ‖x‖ ≤ R → ‖f (WithLp.toLp 2 (z.val + x))‖ ≤ u z := by
  have hr : Module.finrank ℤ grid < 5 := by rw [ZLattice.rank ℝ]; simp
  have hu : Summable fun z : grid => (1 + ‖z‖)⁻¹ ^ 5 := by
    apply Summable.of_norm_bounded_eventually (ZLattice.summable_norm_pow_inv grid 5 hr)
    filter_upwards [eventually_cofinite_ne (0 : grid)] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (norm_pos_iff.mpr hz) (by linarith)) 5
  let C := 2 ^ 5 * ((Finset.Iic (5, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  refine ⟨_, hu.mul_left (C * (1 + R) ^ 5), fun z x hx => ?_⟩
  let y : E4 := WithLp.toLp 2 (z.val + x)
  have hL : ‖z.val + x‖ ≤ ‖y‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr (fun i => PiLp.norm_apply_le y i)
  have ht : ‖z‖ ≤ ‖z.val + x‖ + ‖x‖ := by simpa using norm_sub_le (z.val + x) x
  have hz : 1 + ‖z‖ ≤ (1 + ‖y‖) * (1 + R) := by
    nlinarith [mul_nonneg (norm_nonneg y) hR]
  have hf : (1 + ‖y‖) ^ 5 * ‖f y‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (5, 0)) le_rfl le_rfl f y
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    ‖f y‖ * (1 + ‖z‖) ^ 5 ≤ ‖f y‖ * ((1 + ‖y‖) * (1 + R)) ^ 5 := by gcongr
    _ = ((1 + ‖y‖) ^ 5 * ‖f y‖) * (1 + R) ^ 5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hf (by positivity)

private lemma summable_Z4 (f : 𝓢(E4, ℂ)) : Summable fun z : Z4 => f (intVec z) := by
  obtain ⟨u, hu, h⟩ := grid_bound f (le_refl 0)
  exact Summable.of_norm_bounded (hu.comp_injective gridIndex.injective) fun z => by
    simpa only [add_zero] using! h (gridIndex z) 0 (norm_zero.le)

private def torusProj (x : R4) : UnitAddTorus (Fin 4) := fun i => x i

private lemma torus_eq (x y : R4) : torusProj x = torusProj y ↔ x - y ∈ grid := by
  rw [Module.Basis.mem_span_iff_repr_mem, funext_iff]
  apply forall_congr'
  intro i
  change ((x i : ℝ) : UnitAddCircle) = (y i : UnitAddCircle) ↔
    ∃ n : ℤ, (n : ℝ) = x i - y i
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  simp [zsmul_eq_mul]

private lemma periodize (f : 𝓢(E4, ℂ)) :
    ∃ F : C(UnitAddTorus (Fin 4), ℂ), ∀ x : R4,
      F (torusProj x) = ∑' z : grid, f (WithLp.toLp 2 (z.val + x)) := by
  let H : R4 → ℂ := fun x => ∑' z : grid, f (WithLp.toLp 2 (z.val + x))
  have hH : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro a
    obtain ⟨u, hu, h⟩ := grid_bound f (show 0 ≤ ‖a‖ + 1 by positivity)
    have hc : ContinuousOn H (Metric.ball a 1) := by
      refine continuousOn_tsum (fun z => (f.continuous.comp (by fun_prop)).continuousOn) hu
        (fun z x hx => h z x ?_)
      have hxa := Metric.mem_ball.mp hx
      rw [dist_eq_norm] at hxa
      linarith [norm_sub_norm_le x a]
    exact hc.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have hq : IsOpenQuotientMap torusProj :=
    IsOpenQuotientMap.piMap
      (f := fun _ : Fin 4 => fun r : ℝ => (r : UnitAddCircle))
      (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)
  let F := H ∘ Function.surjInv hq.surjective
  have hF : F ∘ torusProj = H := by
    funext x
    let y := Function.surjInv hq.surjective (torusProj x)
    let a : grid := ⟨y - x, (torus_eq y x).mp (Function.surjInv_eq hq.surjective _)⟩
    change H y = H x
    unfold H
    rw [← (Equiv.addRight a).tsum_eq (fun z : grid => f (WithLp.toLp 2 (z.val + x)))]
    exact tsum_congr fun z => by simp [a, add_assoc]
  exact ⟨⟨F, hq.isQuotientMap.continuous_iff.mpr (hF.symm ▸ hH)⟩, congrFun hF⟩

private lemma grid_integral {h : R4 → ℂ} (hc : Continuous h) (hi : Integrable h) :
    (∫ x in Set.univ.pi (fun _ : Fin 4 => Set.Ioc (0 : ℝ) 1),
      ∑' z : grid, h (z.val + x)) = ∫ x, h x := by
  have hdom := ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin 4)) volume
  have hbox : Set.univ.pi (fun _ : Fin 4 => Set.Ioc (0 : ℝ) 1) =ᵐ[volume]
      ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 4)) := by
    rw [ZSpan.fundamentalDomain_pi_basisFun]
    exact Measure.ae_eq_set_pi (μ := fun _ : Fin 4 => (volume : Measure ℝ))
      (fun _ _ => Ico_ae_eq_Ioc.symm)
  have : Countable grid := Countable.of_equiv Z4 gridIndex
  have : VAddInvariantMeasure grid R4 volume :=
    inferInstanceAs (VAddInvariantMeasure grid.toAddSubgroup R4 volume)
  rw [Measure.restrict_congr_set hbox, hdom.integral_eq_tsum'' h hi]
  refine integral_tsum (f := fun (z : grid) (x : R4) => h (z.val + x))
    (fun z => (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable) ?_
  have hfin := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm, hdom.lintegral_eq_tsum'' _] at hfin
  exact hfin.ne

private lemma torus_phase (m : Z4) (x : R4) :
    UnitAddTorus.mFourier (-m) (torusProj x) = combPhase (WithLp.toLp 2 x) (intVec m) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusProj, Pi.neg_apply,
    AddCircle.fourier_coe_apply, Int.cast_neg, combPhase]
  rw [← Complex.exp_sum]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, intVec, WithLp.ofLp_toLp, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private lemma grid_coeff (f : 𝓢(E4, ℂ)) (F : C(UnitAddTorus (Fin 4), ℂ))
    (hF : ∀ x : R4, F (torusProj x) = ∑' z : grid, f (WithLp.toLp 2 (z.val + x)))
    (m : Z4) : UnitAddTorus.mFourierCoeff F m = (𝓕 f) (intVec m) := by
  let H : E4 → ℂ := fun v => combPhase v (intVec m) * f v
  have hc : Continuous H := (Continuous.cexp (by fun_prop)).mul f.continuous
  have hi : Integrable H := by
    refine f.integrable.norm.mono' hc.aestronglyMeasurable (.of_forall fun v => ?_)
    have e : -2 * (π : ℂ) * Complex.I * (⟪v, intVec m⟫_ℝ : ℂ) =
        ((-2 * π * ⟪v, intVec m⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [H, combPhase, norm_mul, e, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  have hmp := PiLp.volume_preserving_toLp (Fin 4)
  have heq := grid_integral (hc.comp (by fun_prop)) (hmp.integrable_comp_of_integrable hi)
  have hvol := hmp.integral_comp (MeasurableEquiv.toLp 2 R4).measurableEmbedding H
  rw [UnitAddTorus.mFourierCoeff_eq_integral F m (0 : R4)]
  have hbox : {x : R4 | ∀ i, x i ∈ Set.Ioc ((0 : R4) i) ((0 : R4) i + 1)} =
      Set.univ.pi (fun _ : Fin 4 => Set.Ioc (0 : ℝ) 1) := by ext; simp
  rw [hbox]
  refine Eq.trans ?_ (heq.trans (hvol.trans ?_))
  · refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun x _ => ?_
    change UnitAddTorus.mFourier (-m) (torusProj x) • F (torusProj x) = _
    rw [hF, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun z => ?_
    have hx : torusProj (z.val + x) = torusProj x :=
      (torus_eq _ _).mpr (by rw [add_sub_cancel_right]; exact z.property)
    rw [← hx, torus_phase]
    rfl
  · rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun v => ?_)
    dsimp only [H, combPhase]
    rw [smul_eq_mul]
    congr 2
    push_cast
    ring

/-- Reindex by negation to use the inverse transform and a negative translation phase. -/
private lemma poisson_Z4 (f : 𝓢(E4, ℂ)) :
    HasSum (fun z : Z4 => f (intVec z)) (∑' m : Z4, (𝓕⁻ f) (intVec m)) := by
  obtain ⟨F, hF⟩ := periodize f
  have hc := grid_coeff f F hF
  have hs : Summable (UnitAddTorus.mFourierCoeff F) :=
    (summable_Z4 (𝓕 f)).congr fun m => (hc m).symm
  have he := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs 0).tsum_eq
  have h0 : F 0 = ∑' z : Z4, f (intVec z) := by
    rw [show (0 : UnitAddTorus (Fin 4)) = torusProj 0 by ext; simp [torusProj],
      hF, ← gridIndex.tsum_eq]
    simp only [add_zero]
    rfl
  apply (summable_Z4 f).hasSum_iff.mpr
  rw [← h0, ← he, ← (Equiv.neg Z4).tsum_eq]
  refine tsum_congr fun m => ?_
  have hm : UnitAddTorus.mFourier ((Equiv.neg Z4) m) 0 = 1 :=
    by simp [UnitAddTorus.mFourier]
  rw [hc, hm, smul_eq_mul, mul_one]
  change (𝓕 f) (intVec (-m)) = (𝓕 f) (-(intVec m))
  rw [show intVec (-m) = -intVec m by ext; simp [intVec]]

/-! ### The period basis and its reciprocal basis

The first column of the period matrix is the simultaneous half shift.
The other three columns are the last three coordinate vectors. -/

private def periodBasis : E4 ≃ₗ[ℝ] E4 where
  toFun x := WithLp.toLp 2 fun i => (if i = 0 then 0 else x i) + x 0 / 2
  invFun y := WithLp.toLp 2 fun i => if i = 0 then 2 * y 0 else y i - y 0
  map_add' x y := by
    ext i
    by_cases h : i = 0 <;> simp [h] <;> ring
  map_smul' c x := by
    ext i
    by_cases h : i = 0 <;> simp [h] <;> ring
  left_inv x := by
    ext i
    by_cases h : i = 0 <;> simp [h]
    ring
  right_inv y := by
    ext i
    by_cases h : i = 0 <;> simp [h]

private lemma periodBasis_apply (x : E4) (i : Fin 4) :
    periodBasis x i = (if i = 0 then 0 else x i) + x 0 / 2 := rfl

private lemma periodBasis_det : LinearMap.det periodBasis.toLinearMap = 1 / 2 := by
  rw [← LinearMap.det_toMatrix (PiLp.basisFun 2 ℝ (Fin 4))]
  refine (Matrix.det_of_isLowerTriangular _ ?_).trans ?_
  · intro i j hij
    change i < j at hij
    have hj : 0 ≠ j := ne_of_lt (lt_of_le_of_lt (Fin.zero_le i) hij)
    simp [LinearMap.toMatrix_apply, periodBasis_apply, hij.ne, hj]
  · norm_num [Fin.prod_univ_four, LinearMap.toMatrix_apply, periodBasis_apply]

private lemma intVec_inj : Function.Injective intVec := by
  intro z w h
  funext i
  exact Int.cast_injective (α := ℝ) (congrArg (fun x : E4 => x i) h)

private def periodIndex : Z4 ≃ P4 := by
  have hmem (z : Z4) : periodBasis (intVec z) ∈ P4 := by
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' (z 0)
    · left
      refine ⟨fun i => (if i = 0 then 0 else z i) + k, fun i => ?_⟩
      by_cases h : i = 0 <;> simp [periodBasis_apply, intVec, h, hk]
    · right
      refine ⟨fun i => (if i = 0 then 0 else z i) + k, fun i => ?_⟩
      by_cases h : i = 0 <;> simp [periodBasis_apply, intVec, h, hk] <;> ring
  refine Equiv.ofBijective (fun z => ⟨_, hmem z⟩) ⟨?_, ?_⟩
  · intro a b h
    exact intVec_inj (periodBasis.injective (congrArg Subtype.val h))
  · intro w
    rcases w.property with ⟨z,hz⟩ | ⟨z,hz⟩
    · refine ⟨fun i => if i = 0 then 2 * z 0 else z i - z 0, Subtype.ext ?_⟩
      change periodBasis _ = w.val
      ext i
      by_cases h : i = 0 <;> simp [periodBasis_apply, intVec, h, hz]
    · refine ⟨fun i => if i = 0 then 2 * z 0 + 1 else z i - z 0, Subtype.ext ?_⟩
      change periodBasis _ = w.val
      ext i
      by_cases h : i = 0 <;> simp [periodBasis_apply, intVec, h, hz] <;> ring

/-- The inverse transpose of the period matrix in integer coordinates. -/
private def reciprocal (m : Z4) : Z4 :=
  ![2 * m 0 - m 1 - m 2 - m 3, m 1, m 2, m 3]

private lemma reciprocal_sum (m : Z4) : ∑ i, reciprocal m i = 2 * m 0 := by
  simp [reciprocal, Fin.sum_univ_four]
  ring

private def dualIndex : Z4 ≃ D4 := by
  let e : Z4 → D4 := fun m =>
    ⟨intVec (reciprocal m), reciprocal m, fun _ => rfl, m 0, by rw [reciprocal_sum, two_mul]⟩
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro m n h
    have he : reciprocal m = reciprocal n := intVec_inj (congrArg Subtype.val h)
    have h0 : m 0 = n 0 := by
      have hsum := reciprocal_sum m
      rw [he, reciprocal_sum] at hsum
      omega
    funext i
    fin_cases i
    · exact h0
    · exact congrFun he 1
    · exact congrFun he 2
    · exact congrFun he 3
  · intro v
    obtain ⟨z,hz,k,hk⟩ := v.property
    have h : reciprocal ![k, z 1, z 2, z 3] = z := by
      rw [Fin.sum_univ_four] at hk
      funext i
      fin_cases i <;> simp [reciprocal]
      omega
    refine ⟨![k, z 1, z 2, z 3], Subtype.ext ?_⟩
    change intVec (reciprocal _) = v.val
    rw [h]
    ext i
    exact (hz i).symm

private lemma period_inner (x : E4) (m : Z4) :
    ⟪periodBasis x, (dualIndex m).val⟫_ℝ = ⟪x, intVec m⟫_ℝ := by
  change ⟪periodBasis x, intVec (reciprocal m)⟫_ℝ = _
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four,
    periodBasis_apply, reciprocal, intVec]
  ring

/-! ### Transport of the Schwartz comb

As in the companion proof for G, pull the translated function
back to the standard lattice. Here the determinant and the reciprocal
coordinates are explicit. Mazur–Ulam supplies the linear part of the motion. -/

private def physicalBasis (g : E4 ≃ᵢ E4) {d : ℝ} (hd : 0 < d) : E4 ≃L[ℝ] E4 :=
  ((periodBasis.trans (LinearEquiv.smulOfNeZero ℝ E4 d hd.ne')).trans
    g.toRealLinearIsometryEquiv.toLinearEquiv).toContinuousLinearEquiv

private lemma physicalBasis_apply (g : E4 ≃ᵢ E4) {d : ℝ} (hd : 0 < d) (y : E4) :
    physicalBasis g hd y = g.toRealLinearIsometryEquiv (d • periodBasis y) := rfl

private lemma integral_periodBasis (H : E4 → ℂ) (hH : Continuous H) :
    (∫ y, H (periodBasis y)) = (2 : ℝ) • ∫ x, H x := by
  have hn : LinearMap.det periodBasis.toLinearMap ≠ 0 := by rw [periodBasis_det]; norm_num
  have h := integral_map (μ := (volume : Measure E4)) (f := H)
    periodBasis.toLinearMap.continuous_of_finiteDimensional.measurable.aemeasurable
    hH.aestronglyMeasurable
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), periodBasis_det] at h
  norm_num at h
  exact h.symm

private lemma integral_physicalBasis (g : E4 ≃ᵢ E4) {d : ℝ} (hd : 0 < d)
    (a : E4) (H : E4 → ℂ) (hH : Continuous H) :
    (∫ y, H (physicalBasis g hd y + a)) = (2 / (d : ℂ)^4) * ∫ x, H x := by
  let R := g.toRealLinearIsometryEquiv
  have hr := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    (fun x => H (x + a))
  have hs := Measure.integral_comp_smul_of_nonneg volume (fun x => H (R x + a)) d
    (hR := hd.le)
  have hb := integral_periodBasis (fun y => H (R (d • y) + a)) (hH.comp (by fun_prop))
  refine hb.trans ?_
  rw [hs, hr, integral_add_right_eq_self, Complex.real_smul, Complex.real_smul]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  ring

private lemma rotated_inner (g : E4 ≃ᵢ E4) {d : ℝ} (hd : 0 < d) (x v : E4) :
    ⟪g.toRealLinearIsometryEquiv (d • x), combFreq g d v⟫_ℝ = ⟪x, v⟫_ℝ := by
  change ⟪g.toRealLinearIsometryEquiv (d • x), d⁻¹ • g.toRealLinearIsometryEquiv v⟫_ℝ = _
  rw [real_inner_smul_right, LinearIsometryEquiv.inner_map_map, real_inner_smul_left,
    inv_mul_cancel_left₀ hd.ne']

private lemma physical_inner (g : E4 ≃ᵢ E4) {d : ℝ} (hd : 0 < d) (q y : E4) (m : Z4) :
    ⟪physicalBasis g hd y + g (d • q), combFreq g d (dualIndex m).val⟫_ℝ =
      ⟪y, intVec m⟫_ℝ + (⟪(dualIndex m).val, q⟫_ℝ + ⟪combFreq g d (dualIndex m).val, g 0⟫_ℝ) := by
  have hq : g (d • q) = g.toRealLinearIsometryEquiv (d • q) + g 0 := by
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply, sub_add_cancel]
  rw [physicalBasis_apply, hq, inner_add_left, inner_add_left, rotated_inner g hd,
    rotated_inner g hd, period_inner, real_inner_comm q, real_inner_comm (g 0)]

private def combPullback (g : E4 ≃ᵢ E4) {d : ℝ} (hd : 0 < d)
    (q : E4) (f : 𝓢(E4, ℂ)) : 𝓢(E4, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (physicalBasis g hd)
    (SchwartzMap.compSubConstCLM ℂ (-g (d • q)) (𝓕 f))

private lemma combPullback_apply (g : E4 ≃ᵢ E4) {d : ℝ} (hd : 0 < d)
    (q : E4) (f : 𝓢(E4, ℂ)) (y : E4) :
    combPullback g hd q f y = (𝓕 f) (physicalBasis g hd y + g (d • q)) := by
  simp only [combPullback, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]

private lemma combPullback_site (g : E4 ≃ᵢ E4) {d : ℝ} (hd : 0 < d)
    (q : E4) (f : 𝓢(E4, ℂ)) (z : Z4) :
    combPullback g hd q f (intVec z) = (𝓕 f) (g (d • (q + (periodIndex z).val))) := by
  have ha (x : E4) : g x = g.toRealLinearIsometryEquiv x + g 0 := by
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply, sub_add_cancel]
  have hz : (periodIndex z).val = periodBasis (intVec z) := rfl
  rw [combPullback_apply, physicalBasis_apply, ha (d • q), ha (d • (q + _)), hz,
    smul_add, map_add g.toRealLinearIsometryEquiv, ← add_assoc,
    add_comm (g.toRealLinearIsometryEquiv (d • periodBasis (intVec z)))]

private lemma combPullback_fourierInv (g : E4 ≃ᵢ E4) {d : ℝ} (hd : 0 < d)
    (q : E4) (f : 𝓢(E4, ℂ)) (m : Z4) :
    (𝓕⁻ (combPullback g hd q f)) (intVec m) = (2 / (d : ℂ)^4) *
      (combPhase (combFreq g d (dualIndex m).val) (g 0) *
        combPhase (dualIndex m).val q * f (combFreq g d (dualIndex m).val)) := by
  let v := (dualIndex m).val
  let ξ := combFreq g d v
  let H : E4 → ℂ := fun x =>
    Complex.exp (((2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • (𝓕 f) x
  have hH : Continuous H := (Continuous.cexp (by fun_prop)).smul (𝓕 f).continuous
  have hInv : (∫ x, H x) = f ξ := by
    have hi : (𝓕⁻ (𝓕 f)) ξ = f ξ := by rw [fourierInv_fourier_eq]
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hi
    exact hi
  have hint := integral_physicalBasis g hd (g (d • q)) H hH
  rw [hInv] at hint
  change _ = _ * (combPhase ξ (g 0) * combPhase v q * f ξ)
  rw [mul_left_comm, ← hint, ← integral_const_mul, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only [H, ξ, v, combPhase]
  rw [combPullback_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add, physical_inner]
  congr 2
  push_cast
  ring

/-- Poisson summation on a shifted, rotated and dilated P₄ comb in cycle frequencies. -/
theorem comb_poisson : CombPoisson := by
  intro g d hd q f
  rw [← periodIndex.hasSum_iff, ← dualIndex.tsum_eq, ← tsum_mul_left]
  have h := poisson_Z4 (combPullback g hd q f)
  simp_rw [combPullback_site, combPullback_fourierInv] at h
  exact h

end OddGrids
