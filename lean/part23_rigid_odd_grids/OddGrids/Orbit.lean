-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Base
public import OddGrids.OrbitData
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section
noncomputable section
namespace OddGrids
open Real Filter MeasureTheory FourierTransform
open scoped InnerProductSpace SchwartzMap ContDiff Topology ENNReal Classical

private instance countableOrbitLabels : Countable D4 := by
  apply Set.countable_coe_iff.mpr
  refine (Set.countable_range intVec).mono ?_
  rintro x ⟨z,hz,-⟩
  exact ⟨z, by ext i; exact (hz i).symm⟩

private abbrev Bits := D4 → Bool

private lemma addD {x y : E4} (hx : x ∈ D4) (hy : y ∈ D4) : x + y ∈ D4 := by
  obtain ⟨z,hz,ez⟩ := hx
  obtain ⟨w,hw,ew⟩ := hy
  exact ⟨z + w, by simp [hz, hw], by simpa [Finset.sum_add_distrib] using ez.add ew⟩

private lemma subD {x y : E4} (hx : x ∈ D4) (hy : y ∈ D4) : x - y ∈ D4 := by
  obtain ⟨z,hz,ez⟩ := hx
  obtain ⟨w,hw,ew⟩ := hy
  exact ⟨z - w, by simp [hz, hw], by simpa [Finset.sum_sub_distrib] using ez.sub ew⟩

private def shift (u : D4) (b : Bits) : Bits :=
  fun v => b ⟨v.val + u.val, addD v.property u.property⟩

private lemma shift_cont (u : D4) : Continuous (shift u) :=
  continuous_pi fun _ => continuous_apply _

private def hull (b : Bits) := closure (Set.range fun u : D4 => shift u b)

private def sampleAt (b : Bits) (x : E4) : Bits :=
  if h : x ∈ D4 then shift ⟨x,h⟩ b else b

private lemma sample_shift (b : Bits) {x : E4} (hx : x ∈ D4) (u : D4) :
    shift u (sampleAt b x) = sampleAt b (x + u.val) := by
  simp only [sampleAt, dite_eq_left hx, dite_eq_left (addD hx u.property)]
  funext v
  unfold shift
  congr 1
  exact Subtype.ext (by simp [add_assoc, add_comm u.val])

/-! Finite empirical laws and the invariant limit on the binary product. -/

private def lawAt (b : Bits) (n : ℕ) : ProbabilityMeasure Bits :=
  ⟨((fejerBox n).card : ℝ≥0∞)⁻¹ • ∑ x ∈ fejerBox n, Measure.dirac (sampleAt b x), by
    constructor
    have h := (fejerBox_nonempty n).card_pos.ne'
    simp [ENNReal.inv_mul_cancel, h]⟩

private lemma lawAt_coe (b : Bits) (n : ℕ) : (lawAt b n : Measure Bits) =
    ((fejerBox n).card : ℝ≥0∞)⁻¹ • ∑ x ∈ fejerBox n, Measure.dirac (sampleAt b x) := rfl

private lemma lawAt_outside (b : Bits) (n : ℕ) :
    (lawAt b n : Measure Bits) (hull b)ᶜ = 0 := by
  simp only [lawAt_coe, smul_apply, sum_apply, smul_eq_mul]
  suffices (∑ x ∈ fejerBox n, Measure.dirac (sampleAt b x) (hull b)ᶜ) = 0 by
    rw [this, mul_zero]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hm : sampleAt b x ∈ hull b := by
    simp only [sampleAt, dite_eq_left (mem_fejerBox.mp hx).1]
    exact subset_closure ⟨_, rfl⟩
  simp [Measure.dirac_apply, hm]

private lemma lawAt_integral (b : Bits) (n : ℕ) (f : Bits → ℝ) :
    (∫ a, f a ∂(lawAt b n : Measure Bits)) =
      (∑ x ∈ fejerBox n, f (sampleAt b x)) / (fejerBox n).card := by
  simp only [lawAt_coe, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, div_eq_inv_mul]
  rw [integral_finsetSum_measure (μ := fun x => Measure.dirac (sampleAt b x))
    (f := f) (fun _ _ => integrable_dirac (by simp))]
  simp

private lemma asymptotic_shift (b : Bits) (u : D4) (f : BoundedContinuousFunction Bits ℝ) :
    Tendsto (fun n => (∫ a, f (shift u a) ∂(lawAt b n : Measure Bits)) -
      ∫ a, f a ∂(lawAt b n : Measure Bits)) atTop (𝓝 0) := by
  let c := ‖f‖ + 1
  have hc : 0 < c := by unfold c; positivity
  have hbd (n : ℕ) (x : E4) (_ : x ∈ D4) : |f (sampleAt b x) / c| ≤ 1 := by
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc, one_mul, ← Real.norm_eq_abs]
    exact (f.norm_coe_le_norm _).trans (le_add_of_nonneg_right zero_le_one)
  have h := (tendsto_fejerBox_shift u.property
    (fun _ x => f (sampleAt b x) / c) hbd).mul_const c
  rw [zero_mul] at h
  apply h.congr
  intro n
  rw [lawAt_integral, lawAt_integral, ← Finset.sum_div, ← Finset.sum_div,
    ← sub_div, div_right_comm, div_mul_cancel₀ _ hc.ne', ← sub_div]
  congr 2
  apply Finset.sum_congr rfl
  intro x hx
  rw [sample_shift b (mem_fejerBox.mp hx).1]

private lemma invariant_law (b : Bits) :
    ∃ μ : ProbabilityMeasure Bits, (∀ᵐ a ∂(μ : Measure Bits), a ∈ hull b) ∧
      ∀ u : D4, (μ : Measure Bits).map (shift u) = (μ : Measure Bits) := by
  obtain ⟨μ, -, φ, hφ, hμ⟩ := isCompact_univ.tendsto_subseq
    (x := lawAt b) (fun _ => Set.mem_univ _)
  refine ⟨μ, ?_, ?_⟩
  · have hopen : IsOpen (hull b)ᶜ := isClosed_closure.isOpen_compl
    have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hopen
    simp only [Function.comp_apply, lawAt_outside, liminf_const, nonpos_iff_eq_zero] at h
    exact ae_iff.mpr h
  · intro u
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map (shift_cont u).measurable.aemeasurable f.continuous.aestronglyMeasurable]
    apply sub_eq_zero.mp
    have h₁ := ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace
      (f.continuous.comp (shift_cont u)) hμ
    have h₂ := ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace f.continuous hμ
    exact tendsto_nhds_unique (h₁.sub h₂) ((asymptotic_shift b u f).comp hφ.tendsto_atTop)

/-! Push the law to real arrays. The measurable event used in the pushforward
only observes the coordinates in D4. -/

private def readBits (b : Bits) (v : D4) : ℝ := if b v then 1 else 0

private lemma read_cont : Continuous readBits := by
  apply continuous_pi
  intro v
  exact (continuous_of_discreteTopology (f := fun i : Bool => if i then (1 : ℝ) else 0)).comp
    (continuous_apply v)

private def extend (b : Bits) (x : E4) : ℝ :=
  if h : x ∈ D4 then readBits b ⟨x,h⟩ else 0

private lemma extend_meas : Measurable extend := by
  apply Measurable.of_eval
  intro x
  by_cases hx : x ∈ D4
  · simp only [extend, dite_eq_left hx]
    exact ((continuous_apply (⟨x,hx⟩ : D4)).comp read_cont).measurable
  · simp only [extend, dite_eq_right hx]
    exact measurable_const

private lemma extend_shift (b : Bits) (u : D4) :
    (fun x => extend b (x + u.val)) = extend (shift u b) := by
  funext x
  by_cases hx : x ∈ D4
  · simp only [extend, dite_eq_left hx, dite_eq_left (addD hx u.property)]
    rfl
  · have hxu : x + u.val ∉ D4 := fun h => hx (by simpa using subD h u.property)
    simp [extend, hx, hxu]

private lemma real_law (b : Bits) :
    ∃ ρ : Measure (E4 → ℝ), IsProbabilityMeasure ρ ∧
      (∀ u ∈ D4, MeasurePreserving (fun (a : E4 → ℝ) v => a (v + u)) ρ ρ) ∧
      ∀ᵐ a ∂ρ, ∃ c ∈ hull b, ∀ v : D4, a v.val = readBits c v := by
  obtain ⟨μ, hμ, hinv⟩ := invariant_law b
  refine ⟨(μ : Measure Bits).map extend, inferInstance, ?_, ?_⟩
  · intro u hu
    let T : (E4 → ℝ) → E4 → ℝ := fun a x => a (x + u)
    have hT : Measurable T := Measurable.of_eval fun _ => measurable_pi_apply _
    refine ⟨hT, ?_⟩
    have heq : T ∘ extend = extend ∘ shift ⟨u,hu⟩ := funext fun c => extend_shift c ⟨u,hu⟩
    rw [Measure.map_map hT extend_meas, heq, ← Measure.map_map extend_meas
      (shift_cont _).measurable, hinv]
  · let R : (E4 → ℝ) → D4 → ℝ := fun a v => a v.val
    have hR : Measurable R := Measurable.of_eval fun _ => measurable_pi_apply _
    have hc : IsCompact (hull b) := isClosed_closure.isCompact
    have hm : MeasurableSet (R ⁻¹' (readBits '' hull b)) :=
      hR (hc.image read_cont).isClosed.measurableSet
    have h : ∀ᵐ a ∂(μ : Measure Bits).map extend, R a ∈ readBits '' hull b := by
      apply (ae_map_iff extend_meas.aemeasurable hm).mpr
      filter_upwards [hμ] with c h
      refine ⟨c, h, ?_⟩
      funext v
      simp [R, extend, v.property]
    filter_upwards [h] with a ha
    obtain ⟨c, hc', he⟩ := ha
    exact ⟨c, hc', fun v => congrFun he.symm v⟩

/-! Reindexing over the unscaled lattice and passing to a limit of shifts. -/

private def marks {ι : Type} (j : ι → D4) : Bits := fun v => decide (v ∈ Set.range j)

private def moved {ι : Type} (j : ι → D4) (u : D4) (i : ι) : D4 :=
  ⟨(j i).val - u.val, subD (j i).property u.property⟩

private lemma moved_inj {ι : Type} {j : ι → D4} (hj : Function.Injective j) (u : D4) :
    Function.Injective (moved j u) := by
  intro i k h
  apply hj
  apply Subtype.ext
  exact sub_left_inj.mp (congrArg Subtype.val h)

private lemma moved_marks {ι : Type} (j : ι → D4) (u : D4) (v : D4) :
    shift u (marks j) v = true ↔ v ∈ Set.range (moved j u) := by
  simp only [shift, marks, decide_eq_true_eq, Set.mem_range]
  apply exists_congr
  intro i
  rw [Subtype.ext_iff, Subtype.ext_iff]
  exact sub_eq_iff_eq_add.symm

private abbrev Live (c : Bits) := {v : D4 // c v = true}

private lemma live_marks (c : Bits) (v : D4) :
    c v = true ↔ v ∈ Set.range (Subtype.val : Live c → D4) :=
  ⟨fun h => ⟨⟨v,h⟩,rfl⟩, by rintro ⟨w, rfl⟩; exact w.property⟩

private def kept {E : Type} [Zero E] (c : Bits) (F : D4 → E) (v : D4) : E :=
  if c v then F v else 0

private lemma kept_sum {E : Type} [NormedAddCommGroup E] {ι : Type}
    {j : ι → D4} (hj : Function.Injective j) {c : Bits}
    (hc : ∀ v, c v = true ↔ v ∈ Set.range j) (F : D4 → E) (z : E) :
    HasSum (kept c F) z ↔ HasSum (fun i => F (j i)) z := by
  rw [← hj.hasSum_iff (fun v hv => by simp [kept, hc, hv])]
  simp only [Function.comp_def, kept, hc, Set.mem_range_self, ite_true]

private lemma kept_bound {E : Type} [NormedAddCommGroup E] (b : Bits) (F : D4 → E) (v : D4) :
    ‖kept b F v‖ ≤ ‖F v‖ := by
  unfold kept
  split <;> simp

private lemma kept_limit {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    {c : Bits} {b : ℕ → Bits} (h : Tendsto b atTop (𝓝 c)) (F : D4 → E)
    (hF : Summable fun v => ‖F v‖) :
    Tendsto (fun n => ∑' v, kept (b n) F v) atTop (𝓝 (∑' v, kept c F v)) := by
  refine tendsto_tsum_of_dominated_convergence hF (fun v => ?_)
    (Eventually.of_forall fun n => kept_bound (b n) F)
  have ht := (tendsto_pi_nhds.mp h v)
  have hev : ∀ᶠ n in atTop, b n v = c v :=
    ht.eventually (p := fun i => i = c v) (by rw [nhds_discrete]; simp)
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [hev] with n hn
  simp [kept, hn]

private lemma hull_seq {b c : Bits} (hc : c ∈ hull b) :
    ∃ u : ℕ → D4, Tendsto (fun n => shift (u n) b) atTop (𝓝 c) := by
  obtain ⟨a, ha, ht⟩ := mem_closure_iff_seq_limit.mp hc
  choose u hu using ha
  exact ⟨u, ht.congr fun n => (hu n).symm⟩

private lemma shift_hull {b c : Bits} (hc : c ∈ hull b) (u : D4) : shift u c ∈ hull b := by
  obtain ⟨w, hw⟩ := hull_seq hc
  refine mem_closure_iff_seq_limit.mpr ⟨_, ?_, (shift_cont u).continuousAt.tendsto.comp hw⟩
  intro n
  refine ⟨⟨u.val + (w n).val, addD u.property (w n).property⟩, ?_⟩
  funext v
  simp [shift, add_assoc]

private lemma kept_tsum {E : Type} [NormedAddCommGroup E] [CompleteSpace E] {ι : Type}
    {j : ι → D4} (hj : Function.Injective j) {c : Bits}
    (hc : ∀ v, c v = true ↔ v ∈ Set.range j) (F : D4 → E)
    (hF : Summable fun v => ‖F v‖) :
    (∑' i, F (j i)) = ∑' v, kept c F v :=
  ((kept_sum hj hc F _).mp (Summable.of_norm_bounded hF (kept_bound c F)).hasSum).tsum_eq

/-! Geometric realization of a binary array in the prescribed rigid grid. -/

private def place (s : ℝ) (g : E4 ≃ᵢ E4) (v : D4) := g (s • v.val)

private lemma finite_place {s : ℝ} (hs : 0 < s) (g : E4 ≃ᵢ E4) (r : ℝ) :
    {v : D4 | ‖place s g v‖ < r}.Finite := by
  have hfin : {v : D4 | ‖v.val‖ < (r + ‖g 0‖) / s}.Finite := checkerboard.finite _
  refine hfin.subset fun v hv => ?_
  change ‖place s g v‖ < r at hv
  change ‖v.val‖ < (r + ‖g 0‖) / s
  rw [lt_div_iff₀ hs, mul_comm]
  have he : s * ‖v.val‖ = dist (place s g v) (g 0) := by
    rw [place, g.dist_eq, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  rw [he, dist_eq_norm]
  exact (norm_sub_le _ _).trans_lt (by gcongr)

private def realization {s : ℝ} (hs : 0 < s) (g : E4 ≃ᵢ E4) (c : Bits) : Config where
  Site := Live c
  pos i := place s g i.val
  finite r := (finite_place hs g r).preimage
    (f := (Subtype.val : Live c → D4)) Subtype.val_injective.injOn

private def displacement (s : ℝ) (g : E4 ≃ᵢ E4) (u : D4) :=
  -g.toRealLinearIsometryEquiv (s • u.val)

private lemma place_moved {ι : Type} (s : ℝ) (g : E4 ≃ᵢ E4) (j : ι → D4) (u : D4) (i : ι) :
    place s g (moved j u i) = place s g (j i) + displacement s g u := by
  have h := map_sub g.toRealLinearIsometryEquiv (s • (j i).val) (s • u.val)
  simp only [IsometryEquiv.toRealLinearIsometryEquiv_apply, ← smul_sub] at h
  simp only [place, moved, displacement, IsometryEquiv.toRealLinearIsometryEquiv_apply]
  linear_combination (norm := abel) h

private lemma realization_vague {s : ℝ} (hs : 0 < s) (g : E4 ≃ᵢ E4) (X : Config)
    (j : X.Site → D4) (hj : Function.Injective j) (hpos : ∀ i, X.pos i = place s g (j i))
    {c : Bits} (hc : c ∈ hull (marks j)) :
    ∃ t : ℕ → E4, Config.Vague (fun n => X.translate (t n)) (realization hs g c) := by
  obtain ⟨u, hu⟩ := hull_seq hc
  refine ⟨fun n => displacement s g (u n), ?_⟩
  intro f _ hf
  let F : D4 → ℝ := fun v => f (place s g v)
  have hF : Summable fun v => ‖F v‖ := by
    obtain ⟨R, hR⟩ := hf.isCompact.exists_bound_of_continuousOn (f := id)
      continuous_id.continuousOn
    apply summable_of_hasFiniteSupport
    refine (finite_place hs g (R + 1)).subset fun v hv => ?_
    have hn : f (place s g v) ≠ 0 := norm_ne_zero_iff.mp hv
    exact (hR _ (subset_tsupport f hn)).trans_lt (lt_add_one _)
  change Tendsto (fun n => ∑' i : X.Site, f (X.pos i + displacement s g (u n))) atTop
    (𝓝 (∑' i : Live c, F i.val))
  rw [kept_tsum Subtype.val_injective (live_marks c) F hF]
  apply (kept_limit hu F hF).congr
  intro n
  rw [← kept_tsum (moved_inj hj (u n)) (moved_marks j (u n)) F hF]
  exact tsum_congr fun i => by rw [hpos i, ← place_moved]

private lemma live_equiv {a : E4 → ℝ} {c : Bits} (ha : ∀ v : D4, a v.val = readBits c v) :
    ∃ e : Live c ≃ {v : E4 // v ∈ D4 ∧ a v = 1}, ∀ i, (e i).val = i.val.val := by
  have he (v : D4) : a v.val = 1 ↔ c v = true := by
    rw [ha, readBits]
    split <;> simp_all
  let e : Live c ≃ {v : E4 // v ∈ D4 ∧ a v = 1} := {
    toFun i := ⟨i.val.val, i.val.property, (he i.val).mpr i.property⟩
    invFun v := ⟨⟨v.val, v.property.1⟩, (he ⟨v.val, v.property.1⟩).mp v.property.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  exact ⟨e, fun _ => rfl⟩

/-! Transport of the Fourier gap for indexed point families. The modulation
and orthogonal change of variables follow the companion proof on the density-32 grid. -/

private def GapAt {ι : Type} (p : ι → E4) : Prop :=
  ∀ f : 𝓢(E4, ℂ), HasCompactSupport f → tsupport f ⊆ Metric.ball (0 : E4) 1 →
    HasSum (fun i => (𝓕 f) (p i)) ((1/2 : ℂ) * f 0)

private lemma gap_translate {ι : Type} {p : ι → E4} (h : GapAt p) (t : E4) :
    GapAt (fun i => p i + t) := by
  intro f hc hs
  let m : E4 → ℂ := fun y =>
    Complex.exp (((-2 * π * ⟪t, y⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hm : ContDiff ℝ ∞ m := by
    have hi : ContDiff ℝ ∞ (fun y : E4 => ⟪t, y⟫_ℝ) := (innerSL ℝ t).contDiff
    have hp : ContDiff ℝ ∞ (fun y : E4 => -2 * π * ⟪t, y⟫_ℝ) := contDiff_const.mul hi
    have hz : ContDiff ℝ ∞ (fun y : E4 => ((-2 * π * ⟪t, y⟫_ℝ : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hp
    exact (hz.mul contDiff_const).cexp
  let g : E4 → ℂ := fun y => m y * f y
  have hg : tsupport g ⊆ tsupport f := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro y hy
    change m y * f y ≠ 0 at hy
    exact subset_tsupport f (right_ne_zero_of_mul hy)
  have hk : HasCompactSupport g :=
    IsCompact.of_isClosed_subset hc.isCompact (isClosed_tsupport g) hg
  let ψ : 𝓢(E4, ℂ) :=
    HasCompactSupport.toSchwartzMap (f := g) hk (hm.mul (f.smooth ⊤))
  have hψ (y : E4) : ψ y = m y * f y := rfl
  have hzero : ψ 0 = f 0 := by simp [hψ, m]
  have hshift (x : E4) : (𝓕 ψ) x = (𝓕 f) (x + t) := by
    rw [SchwartzMap.fourier_coe ψ, SchwartzMap.fourier_coe f, Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hty : ⟪t, y⟫_ℝ = ⟪y, t⟫_ℝ := real_inner_comm _ _
    simp only [hψ, m, smul_eq_mul, inner_add_right, hty]
    rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add,
      mul_assoc (Complex.exp _) (Complex.exp _)]
  have hsum := h ψ hk (hg.trans hs)
  change HasSum (fun i : ι => (𝓕 f) (p i + t)) ((1 / 2 : ℂ) * f 0)
  simpa only [hshift, hzero] using hsum

private lemma gap_linear {ι : Type} {p : ι → E4} (h : GapAt p) (O : E4 ≃ₗᵢ[ℝ] E4) :
    GapAt (fun i => O (p i)) := by
  intro f hc hs
  let g : E4 → ℂ := fun y => f (O y)
  have hg_cont : ContDiff ℝ ∞ g := (f.smooth ⊤).comp O.toContinuousLinearEquiv.contDiff
  have htsupp : tsupport g = O ⁻¹' tsupport f := by
    change closure (Function.support (f ∘ O)) = O ⁻¹' closure (Function.support f)
    rw [Function.support_comp_eq_preimage]
    exact (O.toHomeomorph.preimage_closure (Function.support f)).symm
  have hg_compact : HasCompactSupport g := by
    rw [HasCompactSupport, htsupp]
    exact O.toHomeomorph.isCompact_preimage.mpr hc.isCompact
  have hg_supp : tsupport g ⊆ Metric.ball (0 : E4) 1 := by
    rw [htsupp]
    intro y hy
    have h1 := hs hy
    simpa [Metric.mem_ball, dist_zero_right, O.norm_map] using h1
  let ψ : 𝓢(E4, ℂ) := HasCompactSupport.toSchwartzMap (f := g) hg_compact hg_cont
  have hψ0 : ψ 0 = f 0 := by simp [ψ, g]
  have hshift (x : E4) : (𝓕 ψ) x = (𝓕 f) (O x) := by
    rw [SchwartzMap.fourier_coe ψ, SchwartzMap.fourier_coe f, Real.fourier_eq', Real.fourier_eq']
    have hmp : MeasurePreserving O volume volume := O.measurePreserving
    rw [← hmp.integral_comp O.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z => Complex.exp (((-2 * π * ⟪z, O x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f z)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change Complex.exp (((-2 * π * ⟪y, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f (O y) =
      Complex.exp (((-2 * π * ⟪O y, O x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f (O y)
    rw [O.inner_map_map]
  have hsum := h ψ hg_compact hg_supp
  change HasSum (fun i : ι => (𝓕 f) (O (p i))) ((1 / 2 : ℂ) * f 0)
  simpa only [hshift, hψ0] using hsum

private lemma gap_iso {ι : Type} {p : ι → E4} (h : GapAt p) (g : E4 ≃ᵢ E4) :
    GapAt (fun i => g (p i)) := by
  simpa only [IsometryEquiv.toRealLinearIsometryEquiv_apply, sub_add_cancel] using
    gap_translate (gap_linear h g.toRealLinearIsometryEquiv) (g 0)

/-! A summable majorant on the full grid, independent of the occupations. -/

private lemma summable_int_weight :
    Summable (fun n : ℤ => 1 / (1 + |(n : ℝ)|)^2) := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
  simp [summable_int_iff_summable_nat_and_neg, abs_of_nonneg, add_comm (1 : ℝ)] at h ⊢
  exact h

private lemma summable_grid_weight :
    Summable (fun v : D4 => 1 / (1 + ‖v.val‖)^8) := by
  have hz (v : D4) : ∃ z : Fin 4 → ℤ, ∀ i, (z i : ℝ) = v.val i := by
    obtain ⟨z,hz,-⟩ := v.property
    exact ⟨z, fun i => (hz i).symm⟩
  choose z hz using hz
  let e : D4 → (ℤ × ℤ) × (ℤ × ℤ) := fun v => ((z v 0, z v 1), (z v 2, z v 3))
  have he : Function.Injective e := by
    intro v w h
    simp only [e, Prod.mk.injEq] at h
    apply Subtype.ext
    ext i
    rw [← hz, ← hz]
    congr 1
    fin_cases i
    exacts [h.1.1, h.1.2, h.2.1, h.2.2]
  let f : ℤ → ℝ := fun n => 1 / (1 + |(n : ℝ)|)^2
  have hf : Summable f := summable_int_weight
  have hf₀ : 0 ≤ f := fun n => by dsimp [f]; positivity
  have h₂ := hf.mul_of_nonneg hf hf₀ hf₀
  have h₂₀ : 0 ≤ (fun p : ℤ × ℤ => f p.1 * f p.2) := fun _ => mul_nonneg (hf₀ _) (hf₀ _)
  have h₄ := h₂.mul_of_nonneg h₂ h₂₀ h₂₀
  refine Summable.of_nonneg_of_le (fun v => by positivity) ?_ (h₄.comp_injective he)
  intro v
  have hb (i : Fin 4) : |v.val i| ≤ ‖v.val‖ := PiLp.norm_apply_le v.val i
  simp only [Function.comp_apply, e, f, hz, one_div, ← mul_inv]
  rw [show (1 + ‖v.val‖)^8 = ((1 + ‖v.val‖)^2 * (1 + ‖v.val‖)^2) *
    ((1 + ‖v.val‖)^2 * (1 + ‖v.val‖)^2) by ring]
  gcongr <;> apply hb

private lemma summable_scaled {s : ℝ} (hs : 0 < s) (F : 𝓢(E4, ℂ)) :
    Summable (fun v : D4 => ‖F (s • v.val)‖) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x : E4, (1 + ‖x‖)^8 * ‖F x‖ ≤ C := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (8,0))
      (le_refl 8) (le_refl 0) F
    simp only [norm_iteratedFDeriv_zero] at h
    exact ⟨_, h⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (summable_grid_weight.mul_left ((1 + s⁻¹)^8 * C))
  intro v
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), mul_comm]
  have hl : 1 + ‖v.val‖ ≤ (1 + s⁻¹) * (1 + ‖s • v.val‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, add_mul, one_mul, mul_add,
      mul_one, inv_mul_cancel_left₀ hs.ne']
    nlinarith [inv_pos.mpr hs, mul_nonneg hs.le (norm_nonneg v.val)]
  calc
    _ ≤ ((1 + s⁻¹) * (1 + ‖s • v.val‖))^8 * ‖F (s • v.val)‖ := by gcongr
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC _) (by positivity)

/-! The gap passes through the limit by domination on the unoccupied as well
as the occupied labels. This also works after any further lattice shift. -/

private lemma hull_gap {s : ℝ} (hs : 0 < s) {ι : Type} {j : ι → D4}
    (hj : Function.Injective j) (hgap : GapAt (fun i => s • (j i).val))
    {c : Bits} (hc : c ∈ hull (marks j)) (f : 𝓢(E4, ℂ)) (hf : HasCompactSupport f)
    (hball : tsupport f ⊆ Metric.ball (0 : E4) 1) :
    HasSum (kept c (fun v => (𝓕 f) (s • v.val))) ((1/2 : ℂ) * f 0) := by
  obtain ⟨u, hu⟩ := hull_seq hc
  let F : D4 → ℂ := fun v => (𝓕 f) (s • v.val)
  have hF : Summable fun v => ‖F v‖ := summable_scaled hs (𝓕 f)
  have hh (w : D4) : HasSum (kept (shift w (marks j)) F) ((1/2 : ℂ) * f 0) := by
    apply (kept_sum (moved_inj hj w) (moved_marks j w) F _).mpr
    simpa only [F, moved, sub_eq_add_neg, smul_add, smul_neg] using
      gap_translate hgap (-(s • w.val)) f hf hball
  have hlim : Tendsto (fun n => ∑' v, kept (shift (u n) (marks j)) F v) atTop
      (𝓝 ((1/2 : ℂ) * f 0)) :=
    tendsto_nhds_of_eventually_eq (Eventually.of_forall fun n => (hh (u n)).tsum_eq)
  have he := tendsto_nhds_unique hlim (kept_limit hu F hF)
  rw [he]
  exact (Summable.of_norm_bounded hF (kept_bound c F)).hasSum

private lemma realization_gap {s : ℝ} (hs : 0 < s) (g : E4 ≃ᵢ E4) {ι : Type} {j : ι → D4}
    (hj : Function.Injective j) (hgap : GapAt (fun i => s • (j i).val))
    {c : Bits} (hc : c ∈ hull (marks j)) : (realization hs g c).UnitGap := by
  have h : GapAt (fun i : Live c => s • i.val.val) := by
    intro f hf hball
    exact (kept_sum Subtype.val_injective (live_marks c) (fun v => (𝓕 f) (s • v.val)) _).mp
      (hull_gap hs hj hgap hc f hf hball)
  exact gap_iso h g

private lemma array_gap {s : ℝ} (hs : 0 < s) {ι : Type} {j : ι → D4}
    (hj : Function.Injective j) (hgap : GapAt (fun i => s • (j i).val))
    {c : Bits} (hc : c ∈ hull (marks j)) {a : E4 → ℝ} (ha : ∀ v : D4, a v.val = readBits c v) :
    ArrayGap s a := by
  intro u hu f hf hball
  have e : (fun v : D4 => (a (u + v.val) : ℂ) * (𝓕 f) (s • v.val)) =
      kept (shift ⟨u,hu⟩ c) (fun v => (𝓕 f) (s • v.val)) := by
    funext v
    rw [add_comm u, show a (v.val + u) = readBits c ⟨v.val + u, addD v.property hu⟩
      from ha ⟨_, addD v.property hu⟩]
    have hbit (d : Bool) (z : ℂ) : (((if d then 1 else 0) : ℝ) : ℂ) * z =
        (if d then z else 0) := by cases d <;> simp
    exact hbit (c ⟨_, addD v.property hu⟩) _
  rw [e]
  exact hull_gap hs hj hgap (shift_hull hc ⟨u,hu⟩) f hf hball

/-- A simple unit-gap configuration on any rigid copy of a positively scaled
checkerboard grid admits a stationary law of vague limits. Its arrays satisfy
the gap about every lattice label in grid coordinates almost surely. -/
theorem orbit_law {s : ℝ} (hs : 0 < s) (X : Config) (g : E4 ≃ᵢ E4)
    (hgrid : ∀ i : X.Site, ∃ v ∈ D4, X.pos i = g (s • v))
    (inj : Function.Injective X.pos) (tb : X.TranslationBounded) (gap : X.UnitGap) :
    ∃ L : OrbitLaw s X g, ∀ᵐ a ∂L.ρ, ArrayGap s a := by
  -- Simplicity on this grid already gives the uniform majorant for the gap.
  have _ := tb
  choose v hv hp using hgrid
  let j : X.Site → D4 := fun i => ⟨v i, hv i⟩
  have hpos (i) : X.pos i = place s g (j i) := hp i
  have hj : Function.Injective j := by
    intro i k h
    apply inj
    rw [hpos, hpos, h]
  have hgap : GapAt (fun i => s • (j i).val) := by
    have h : GapAt X.pos := gap
    simpa only [hpos, place, g.symm_apply_apply] using gap_iso h g.symm
  obtain ⟨ρ, hprob, hstat, hρ⟩ := real_law (marks j)
  refine ⟨⟨ρ, hprob, ?_, hstat, ?_⟩, ?_⟩
  · filter_upwards [hρ] with a ha
    obtain ⟨c, -, hc⟩ := ha
    intro x hx
    have h : a x = readBits c ⟨x,hx⟩ := hc ⟨x,hx⟩
    rw [h, readBits]
    split <;> simp
  · filter_upwards [hρ] with a ha
    obtain ⟨c, hc, he⟩ := ha
    obtain ⟨t, ht⟩ := realization_vague hs g X j hj hpos hc
    obtain ⟨e, he'⟩ := live_equiv he
    refine ⟨realization hs g c, t, ht, realization_gap hs g hj hgap hc, e, ?_⟩
    intro i
    exact congrArg (fun x : E4 => g (s • x)) (he' i).symm
  · change ∀ᵐ a ∂ρ, ArrayGap s a
    filter_upwards [hρ] with a ha
    obtain ⟨c, hc, he⟩ := ha
    exact array_gap hs hj hgap hc he

end OddGrids
