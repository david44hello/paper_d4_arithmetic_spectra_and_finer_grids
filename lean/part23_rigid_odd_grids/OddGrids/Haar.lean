-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Compact
public import OddGrids.Gaussian
public import OddGrids.Theta

@[expose] public section
noncomputable section
namespace OddGrids
open Real MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal Classical

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private abbrev U := UnitAddTorus (Fin 4)

private def liftU (x : U) : E4 :=
  WithLp.toLp 2 (UnitAddTorus.measurableEquivPiIoc (0 : Fin 4 → ℝ) x).val

private lemma liftU_meas : Measurable liftU := by
  have hc : Continuous (fun a : Fin 4 → ℝ => (WithLp.toLp 2 a : E4)) := by fun_prop
  exact hc.measurable.comp (measurable_subtypeVal.comp
    (UnitAddTorus.measurableEquivPiIoc (0 : Fin 4 → ℝ)).measurable)

private lemma liftU_coe (x : U) (i : Fin 4) : (liftU x i : UnitAddCircle) = x i :=
  congrFun ((UnitAddTorus.measurableEquivPiIoc (0 : Fin 4 → ℝ)).symm_apply_apply x) i

private lemma liftU_add (x : U) (u : E4) :
    liftU (x + fun i => (u i : UnitAddCircle)) - (liftU x + u) ∈ P4 := by
  let y : U := fun i => (u i : UnitAddCircle)
  have h (i : Fin 4) : ∃ n : ℤ, liftU (x + y) i - (liftU x i + u i) = n := by
    have hi : ((liftU (x+y) i - (liftU x i + u i) : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_add, liftU_coe, liftU_coe]
      exact sub_self _
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hi
    exact ⟨n, by simpa using hn.symm⟩
  choose z hz using h
  exact Or.inl ⟨z,hz⟩

private def Uvol := (volume : Measure U).map liftU

private theorem Uprob : IsProbabilityMeasure Uvol := by
  constructor
  simp [Uvol, Measure.map_apply liftU_meas]

private theorem Ushift (f : E4 → ℝ) (hf : Continuous f)
    (hp : ∀ t w, w ∈ P4 → f (t + w) = f t) (u : E4) :
    (∫ t, f (t + u) ∂Uvol) = ∫ t, f t ∂Uvol := by
  unfold Uvol
  rw [integral_map liftU_meas.aemeasurable
        (show Continuous (fun t => f (t+u)) by fun_prop).aestronglyMeasurable,
      integral_map liftU_meas.aemeasurable hf.aestronglyMeasurable]
  let y : U := fun i => (u i : UnitAddCircle)
  rw [← integral_add_right_eq_self (fun x : U => f (liftU x)) y]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simpa [y] using (hp (liftU x + u) _ (liftU_add x u)).symm

private lemma periodic_trig (v : E4) (hv : v ∈ D4) (f : ℝ → ℝ)
    (hf : ∀ x (n : ℤ), f (x + n * (2*π)) = f x) :
    ∀ t w : E4, w ∈ P4 → f (2*π*⟪v,t + w⟫_ℝ) = f (2*π*⟪v,t⟫_ℝ) := by
  intro t w hw
  obtain ⟨n,hn⟩ := dual_pairing hv hw
  rw [inner_add_right, hn, mul_add, mul_comm _ (n:ℝ), hf]

private lemma Uzero (v : E4) (hv : v ∈ D4) (hne : v ≠ 0) (f : ℝ → ℝ)
    (hc : Continuous f) (hp : ∀ x (n : ℤ), f (x + n * (2*π)) = f x)
    (hπ : ∀ x, f (x+π) = -f x) :
    (∫ t, f (2*π*⟪v,t⟫_ℝ) ∂Uvol) = 0 := by
  let u := (2 * ‖v‖^2)⁻¹ • v
  have hv' := norm_ne_zero_iff.mpr hne
  have ha (t : E4) : 2*π*⟪v,t+u⟫_ℝ = 2*π*⟪v,t⟫_ℝ + π := by
    rw [inner_add_right, mul_add, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have h := Ushift (fun t => f (2*π*⟪v,t⟫_ℝ)) (by fun_prop) (periodic_trig v hv f hp) u
  simp_rw [ha, hπ, integral_neg] at h
  linarith

private lemma HaarMoments :
    ∃ H : Measure E4, IsProbabilityMeasure H ∧ Reduced H ∧
      ∀ v ∈ D4, (∫ t, wave v t ∂H) = (if v = 0 then 1 else 0) ∧
        (∫ t, sine v t ∂H) = 0 := by
  let _ := Uprob
  obtain ⟨φ,H,_,hfin,hr,h⟩ := periodic_subsequence (fun _ => Uvol)
    (fun _ => inferInstance) 1 (fun _ => by simp)
  have eq (f : E4 → ℝ) (hf : Continuous f) (hp : ∀ t w, w ∈ P4 → f (t+w) = f t) :
      (∫ t, f t ∂H) = (∫ t, f t ∂Uvol) :=
    tendsto_nhds_unique (h f hf hp) tendsto_const_nhds
  have hm : H.real Set.univ = 1 := by
    simpa using eq (fun _ => 1) continuous_const (by simp)
  have prob : IsProbabilityMeasure H := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_toReal (measure_ne_top H Set.univ)]
    change ENNReal.ofReal (H.real Set.univ) = _
    rw [hm, ENNReal.ofReal_one]
  refine ⟨H,prob,hr,fun v hv => ?_⟩
  by_cases he : v = 0
  · simp [he, wave, sine]
  rw [ite_eq_right he, eq (wave v) (by unfold wave; fun_prop)
    (periodic_trig _ hv _ Real.cos_add_int_mul_two_pi),
    eq (sine v) (by unfold sine; fun_prop) (periodic_trig _ hv _ Real.sin_add_int_mul_two_pi)]
  exact ⟨Uzero v hv he cos continuous_cos Real.cos_add_int_mul_two_pi Real.cos_add_pi,
    Uzero v hv he sin continuous_sin Real.sin_add_int_mul_two_pi Real.sin_add_pi⟩


private lemma sum_D {v w : E4} (hv : v ∈ D4) (hw : w ∈ D4) : v + w ∈ D4 := by
  obtain ⟨x,hx,he⟩ := hv
  obtain ⟨y,hy,hf⟩ := hw
  exact ⟨x+y, by simp [hx,hy], by simpa [Finset.sum_add_distrib] using he.add hf⟩

private lemma neg_D {v : E4} (hv : v ∈ D4) : -v ∈ D4 := by
  obtain ⟨x,hx,he⟩ := hv
  exact ⟨-x, by simp [hx], by simpa using he.neg⟩

private lemma orthogonality :
    ∃ H : Measure E4, IsProbabilityMeasure H ∧ Reduced H ∧
      (∀ v ∈ D4, ∀ w ∈ D4, (∫ t, wave v t * wave w t ∂H) =
        ((if w = v then (1:ℝ) else 0) + (if w = -v then (1:ℝ) else 0)) / 2) ∧
      (∀ v ∈ D4, ∀ w ∈ D4, (∫ t, sine v t * wave w t ∂H) = 0) := by
  obtain ⟨H,hp,hr,h⟩ := HaarMoments
  have hwave (v : E4) : Integrable (wave v) H :=
    Integrable.of_bound (by unfold wave; fun_prop) 1
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have hsine (v : E4) : Integrable (sine v) H :=
    Integrable.of_bound (by unfold sine; fun_prop) 1
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact abs_sin_le_one _)
  refine ⟨H,hp,hr,?_,?_⟩ <;> intro v hv w hw
  · have he (t : E4) : wave v t * wave w t =
        (wave (v + -w) t + wave (v+w) t) / 2 := by
      simp only [wave, inner_add_left, inner_neg_left, mul_add, mul_neg, cos_add, cos_neg, sin_neg]
      ring
    simp_rw [he]
    rw [integral_div, integral_add (hwave _) (hwave _),
      (h _ (sum_D hv (neg_D hw))).1, (h _ (sum_D hv hw)).1]
    simp only [show v + -w = 0 ↔ w = v by rw [← sub_eq_add_neg, sub_eq_zero, eq_comm],
        show v+w = 0 ↔ w = -v by rw [add_comm, eq_neg_iff_add_eq_zero]]
  · have he (t : E4) : sine v t * wave w t =
        (sine (v + -w) t + sine (v+w) t) / 2 := by
      simp only [sine, wave, inner_add_left, inner_neg_left, mul_add, mul_neg, sin_add, cos_neg, sin_neg]
      ring
    simp_rw [he]
    rw [integral_div, integral_add (hsine _) (hsine _),
      (h _ (sum_D hv (neg_D hw))).2, (h _ (sum_D hv hw)).2]
    norm_num


/-- A Gaussian Fourier series determines the integrated kernel against
each lattice cosine, including the zero frequency. -/
theorem haar_data (series : ∀ b : ℝ, 0 < b → ∀ t : E4,
    HasSum (fun v : D4 => exp (-(π^2 / b) * ‖v.val‖^2) * wave v.val t) (factor b * V b t)) :
    ∃ H : Measure E4, HaarData H := by
  obtain ⟨H,hp,hr,hcc,hsc⟩ := orthogonality
  refine ⟨H,hp,hr,hcc,hsc,?_⟩
  intro b hb w hw
  let _ : Countable D4 := Set.countable_coe_iff.mpr (by
    apply (Set.countable_range intVec).mono
    rintro v ⟨z,hz,_⟩
    exact ⟨z, by ext i; exact (hz i).symm⟩)
  let r : D4 → ℝ := fun v => exp (-(π^2 / b) * ‖v.val‖^2)
  let F (v : D4) (t : E4) := r v * wave w t * wave v.val t
  have bound (v : D4) (t : E4) : ‖F v t‖ ≤ r v := by
    unfold F wave
    rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (show 0 < r v from exp_pos _),
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (by unfold r; positivity) (abs_cos_le_one _)).trans
      (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _))
  have hFi (v : D4) : Integrable (F v) H :=
    Integrable.of_bound (by unfold F wave; fun_prop) _ (Eventually.of_forall (bound v))
  have hFs : Summable fun v => ∫ t, ‖F v t‖ ∂H := by
    refine (theta_hasSum (π^2/b) (by positivity)).summable.of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun v => ?_)
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (hFi v).norm (integrable_const (r v)) (bound v)
  have hs (t : E4) : ∑' v, F v t = factor b * V b t * wave w t := by
    rw [← (series b hb t).tsum_eq, ← tsum_mul_right]
    exact tsum_congr fun v => by unfold F r; ring
  simp_rw [← hs]
  rw [← integral_tsum_of_summable_integral_norm hFi hFs]
  let u : D4 := ⟨w,hw⟩
  let z : D4 := ⟨-w,neg_D hw⟩
  have integ (v : D4) : (∫ t, F v t ∂H) =
      ((if v = u then r v else 0) + (if v = z then r v else 0)) / 2 := by
    unfold F
    simp_rw [mul_assoc, integral_const_mul, hcc w hw v.val v.property]
    simp only [Subtype.ext_iff, u, z]
    split_ifs <;> ring
  simp_rw [integ, tsum_div_const]
  have hsumm (y : D4) : Summable (fun v => if v = y then r v else 0) :=
    summable_of_ne_finset_zero (s := {y}) (fun v hv => ite_eq_right (fun h => hv (Finset.mem_singleton.mpr h)))
  rw [Summable.tsum_add (hsumm u) (hsumm z),
    tsum_ite_eq, tsum_ite_eq]
  simp only [r,u,z,norm_neg]
  ring

end OddGrids
