-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalSqDist.Defs
public import LocalSqDist.Witnesses
public import LocalSqDist.Proofs.Interfaces
public import LocalSqDist.Proofs.AJBoost
public import LocalSqDist.Proofs.SecondCovolume
public import LocalSqDist.Proofs.RootSystemExclusion
public import LocalSqDist.Proofs.DualGridOccupation
public import LocalSqDist.Proofs.CommonLattice
public import LocalSqDist.Proofs.LimitingLaw
public import LocalSqDist.Proofs.PeriodicAndDilation

@[expose] public section

/-!
# §5 Assembly of Main Theorem, Positive Mixtures, Infinite/Periodic Cases, and Corollaries

Assembles all remaining main statements of the paper:
- `theorem_gaussian_lower_bound_proof`
- `theorem_equality_density_and_vague_limit_proof`
- `theorem_positive_mixture_proof`
- `theorem_infinite_config_proof`
- `theorem_periodic_equality_proof`
- `corollary_bounded_energy_pair_count_proof`
- `corollary_sin_sq_suffices_proof`
- `corollary_global_near_integral_proof`
- `corollary_block_offsets_proof`
- `corollary_global_near_integral_infinite_and_periodic_proof`
- `corollary_block_offsets_infinite_and_periodic_proof`
(and re-exports `sec5_dilation_example_proof` from `LocalSqDist.Proofs.PeriodicAndDilation`).
-/

namespace LocalSqDist

open Filter MeasureTheory Topology
open scoped ENNReal RealInnerProductSpace

/-! ## Part A: Core Assembly Helpers and Main Single-Parameter Theorems -/

/-- Extract a strictly increasing subsequence realizing a `Filter.Frequently` predicate on `ℕ`. -/
private theorem extraction_of_frequently_atTop {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
  have hex : ∀ m : ℕ, ∃ k : ℕ, m < k ∧ P k := fun m => by
    obtain ⟨k, hkm, hk⟩ := (Filter.frequently_atTop.mp h) (m + 1)
    exact ⟨k, by omega, hk⟩
  choose next hnext_gt hnext_P using hex
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ acc => next acc)
  refine ⟨φ, strictMono_nat_of_lt_succ fun n => hnext_gt (φ n), fun k => ?_⟩
  cases k with
  | zero => exact hnext_P 0
  | succ m => exact hnext_P (φ m)

/-- `liminf` along any strictly increasing subsequence is at least `liminf` of the full sequence. -/
private theorem liminf_le_liminf_comp_strictMono {f : ℕ → ℝ≥0∞} {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Filter.liminf f atTop ≤ Filter.liminf (f ∘ φ) atTop := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat]
  refine iSup_le fun n => le_trans ?_ (le_iSup _ n)
  refine le_iInf fun m => le_iInf fun hm => ?_
  have hge : n ≤ φ m := le_trans hm (hφ.id_le m)
  exact iInf_le_of_le (φ m) (iInf_le _ hge)

/-- `limsup` along any strictly increasing subsequence is at most `limsup` of the full sequence. -/
private theorem limsup_comp_strictMono_le {f : ℕ → ℝ≥0∞} {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Filter.limsup (f ∘ φ) atTop ≤ Filter.limsup f atTop := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat, Filter.limsup_eq_iInf_iSup_of_nat]
  refine le_iInf fun n => le_trans (iInf_le _ n) ?_
  refine iSup_le fun m => iSup_le fun hm => ?_
  have hge : n ≤ φ m := le_trans hm (hφ.id_le m)
  exact le_iSup_of_le (φ m) (le_iSup_of_le hge le_rfl)

/-- `SatisfiesHyp1` passes to any strictly increasing subsequence. -/
private theorem satisfiesHyp1_comp_strictMono
    {Y : ℕ → List E4} {R : ℕ → ℝ} (h1 : SatisfiesHyp1 Y R)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    SatisfiesHyp1 (Y ∘ φ) (R ∘ φ) := by
  rcases h1 with ⟨hRpos, hRtop, hN, hball, hdens, hJL⟩
  refine ⟨fun k => hRpos (φ k), hRtop.comp hφ.tendsto_atTop,
    fun k => hN (φ k), fun k => hball (φ k), ?_, ?_⟩
  · exact le_trans hdens (liminf_le_liminf_comp_strictMono hφ)
  · intro L hL
    exact (hJL L hL).comp hφ.tendsto_atTop

/-- `finiteEnergy a Y` is always nonnegative. -/
private theorem finiteEnergy_nonneg (a : ℝ) (Y : List E4) : 0 ≤ finiteEnergy a Y := by
  unfold finiteEnergy
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- Orthogonal image of `P4Submodule` as a `ℤ`-submodule of `E4`. -/
private noncomputable def P4Rotated (U : E4 ≃ₗᵢ[ℝ] E4) : Submodule ℤ E4 :=
  P4Submodule.map (U.toLinearMap.restrictScalars ℤ)

private theorem mem_P4Rotated_iff (U : E4 ≃ₗᵢ[ℝ] E4) (x : E4) :
    x ∈ P4Rotated U ↔ U.symm x ∈ P4 := by
  simp only [P4Rotated, Submodule.mem_map, LinearMap.coe_restrictScalars, mem_P4Submodule_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨U.symm x, hx, U.apply_symm_apply x⟩

private theorem coe_P4Rotated (U : E4 ≃ₗᵢ[ℝ] E4) :
    (P4Rotated U : Set E4) = U '' P4 := by
  ext x
  simp only [SetLike.mem_coe, mem_P4Rotated_iff, Set.mem_image]
  constructor
  · intro hx
    exact ⟨U.symm x, hx, U.apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    simpa using hy

private local instance instDiscreteTopologyP4Rotated (U : E4 ≃ₗᵢ[ℝ] E4) :
    DiscreteTopology (P4Rotated U) := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have heq : ({(0 : P4Rotated U)} : Set (P4Rotated U)) = Metric.ball (0 : P4Rotated U) 1 := by
    ext ⟨x, hx⟩
    simp only [Set.mem_singleton_iff, Metric.mem_ball, dist_zero_right]
    constructor
    · intro h0; rw [h0]; simp
    · intro hlt
      by_contra hne
      have hxne : x ≠ 0 := fun h => hne (Subtype.ext h)
      have hsymm_ne : U.symm x ≠ 0 := by
        intro h
        exact hxne (by simpa using congrArg U h)
      have hge := norm_ge_one_of_mem_P4 ((mem_P4Rotated_iff U x).mp hx) hsymm_ne
      rw [U.symm.norm_map] at hge
      change ‖x‖ < 1 at hlt
      linarith
  rw [heq]
  exact Metric.isOpen_ball

private local instance instIsZLatticeP4Rotated (U : E4 ≃ₗᵢ[ℝ] E4) :
    IsZLattice ℝ (P4Rotated U) where
  span_top := by
    have hsp : Submodule.span ℝ (P4Rotated U : Set E4) =
        (Submodule.span ℝ (P4Submodule : Set E4)).map U.toLinearMap := by
      rw [coe_P4Rotated]
      exact (Submodule.map_span U.toLinearMap (P4Submodule : Set E4)).symm
    rw [hsp, IsZLattice.span_top (K := ℝ) (L := P4Submodule), Submodule.map_top]
    exact LinearMap.range_eq_top.mpr U.toLinearEquiv.surjective

private theorem covolume_P4Rotated (U : E4 ≃ₗᵢ[ℝ] E4) :
    ZLattice.covolume (P4Rotated U) = (1 / 2 : ℝ) := by
  let eL : P4Submodule ≃ₗ[ℤ] P4Rotated U :=
    { toFun := fun v => ⟨U v.1, (mem_P4Rotated_iff U (U v.1)).mpr (by rw [U.symm_apply_apply]; exact v.2)⟩
      invFun := fun v => ⟨U.symm v.1, (mem_P4Rotated_iff U v.1).mp v.2⟩
      map_add' := fun x y => Subtype.ext (U.map_add x.1 y.1)
      map_smul' := fun c x => Subtype.ext (by simp)
      left_inv := fun v => Subtype.ext (U.symm_apply_apply v.1)
      right_inv := fun v => Subtype.ext (U.apply_symm_apply v.1) }
  let bZ : Module.Basis (Fin 4) ℤ (P4Rotated U) := p4ZBasis.map eL
  let b0 : Module.Basis (Fin 4) ℝ E4 :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map U.toLinearEquiv
  rw [ZLattice.covolume_eq_det_mul_measureReal (P4Rotated U) volume bZ b0]
  have hdet : b0.det ((↑) ∘ bZ) = (1 / 2 : ℝ) := by
    rw [Module.Basis.det_apply]
    have hmat : b0.toMatrix ((↑) ∘ bZ) = p4BasisMatrix := by
      ext i j
      simp [b0, bZ, eL, p4ZBasis, p4BasisMatrix, Matrix.of_apply, Module.Basis.toMatrix_apply]
    rw [hmat, det_p4BasisMatrix]
  have hvol : volume.real (ZSpan.fundamentalDomain b0) = 1 := by
    have hpre : U.symm ⁻¹' (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis) =
        ZSpan.fundamentalDomain b0 := by
      ext x
      simp [ZSpan.fundamentalDomain, b0]
    have hmeas0 : MeasurableSet
        (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis) :=
      ZSpan.fundamentalDomain_measurableSet _
    have hmp : MeasurePreserving U.symm volume volume := U.symm.measurePreserving
    unfold Measure.real
    rw [← hpre, hmp.measure_preimage hmeas0.nullMeasurableSet]
    have hpre2 : (@WithLp.toLp 2 (Fin 4 → ℝ)) ⁻¹'
        (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis) =
        Set.univ.pi (fun _ : Fin 4 => Set.Ico (0 : ℝ) 1) := by
      ext t
      simp [ZSpan.fundamentalDomain]
    rw [← (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage hmeas0.nullMeasurableSet,
      hpre2, MeasureTheory.volume_pi_pi]
    simp
  rw [hdet, hvol]
  norm_num

/-- Pushforward of an a.e. property along a measurable bijection (no measurability needed on `P`). -/
private theorem ae_map_of_measurable_bijection
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} {g : β → α}
    (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ y, f (g y) = y) (hgf : ∀ x, g (f x) = x)
    {P : β → Prop} (hP : ∀ᵐ x ∂μ, P (f x)) :
    ∀ᵐ y ∂(μ.map f), P y := by
  rw [ae_iff] at hP ⊢
  obtain ⟨A, hAsub, hAmeas, hAnull⟩ := exists_measurable_superset_of_null hP
  have hBmeas : MeasurableSet (g ⁻¹' A) := hAmeas.preimage hg
  have hBsub : {y : β | ¬ P y} ⊆ g ⁻¹' A := fun y hy => hAsub (by simpa [hfg y] using hy)
  have hpre : f ⁻¹' (g ⁻¹' A) = A := by ext x; simp [hgf x]
  have hle : (μ.map f) {y : β | ¬ P y} ≤ (μ.map f) (g ⁻¹' A) := measure_mono hBsub
  rw [Measure.map_apply hf hBmeas, hpre, hAnull] at hle
  exact le_antisymm hle bot_le

/-- Rotate `StationaryLatticeData (P4Rotated U) μ` back to `StationaryLatticeData P4Submodule`. -/
private noncomputable def rotateStationaryData
    (U : E4 ≃ₗᵢ[ℝ] E4) {μ : Measure CountingConfig} {a q C U_val A_ka : ℝ}
    (d : StationaryLatticeData (P4Rotated U) μ a q C U_val A_ka) :
    StationaryLatticeData P4Submodule (μ.map (rotateConfig U.symm)) a q C U_val A_ka := by
  have hprob_μ : IsProbabilityMeasure μ := d.hprob
  have hmeas_rot : Measurable (rotateConfig U.symm) := (continuous_rotateConfig U.symm).measurable
  have hmeas_rot_inv : Measurable (rotateConfig U) := (continuous_rotateConfig U).measurable
  have hprob' : IsProbabilityMeasure (μ.map (rotateConfig U.symm)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_rot.aemeasurable).mpr hprob_μ
  have hrot_inv : ∀ X : CountingConfig, rotateConfig U (rotateConfig U.symm X) = X := fun X =>
    countingConfig_ext fun x => by simp [rotateConfig]
  have hrot_inv' : ∀ Y : CountingConfig, rotateConfig U.symm (rotateConfig U Y) = Y := fun Y =>
    countingConfig_ext fun x => by simp [rotateConfig]
  let shift' : CountingConfig → E4 := fun Y => U.symm (d.shift (rotateConfig U Y))
  have hmult_eq : ∀ (X : CountingConfig) (v : E4),
      (rotateConfig U.symm X).mult (shift' (rotateConfig U.symm X) + v) =
        X.mult (d.shift X + U v) := by
    intro X v
    simp only [rotateConfig, shift', LinearIsometryEquiv.symm_symm, map_add,
      LinearIsometryEquiv.apply_symm_apply]
  have hcov_eq : ZLattice.covolume (P4Rotated U) = ZLattice.covolume P4Submodule := by
    rw [covolume_P4Rotated U, covolume_P4Submodule]
  have hmeas_n' : ∀ v : E4,
      Measurable (fun Y : CountingConfig => (Y.mult (shift' Y + v) : ℝ)) := by
    intro v
    have heq : (fun Y : CountingConfig => (Y.mult (shift' Y + v) : ℝ)) =
        (fun X : CountingConfig => (X.mult (d.shift X + U v) : ℝ)) ∘ (rotateConfig U) := by
      funext Y
      simp only [Function.comp_apply, rotateConfig, shift']
      congr 2
      rw [map_add, LinearIsometryEquiv.symm_apply_apply]
    rw [heq]
    exact (d.measurable_n (U v)).comp hmeas_rot_inv
  have hmeas_n0 : Measurable (fun Y : CountingConfig => (Y.mult (shift' Y) : ℝ)) := by
    simpa [add_zero] using hmeas_n' 0
  refine
    { hprob := hprob'
      ha := d.ha
      hq := d.hq
      hC := d.hC
      hU := d.hU
      hA := d.hA
      hboost := d.hboost
      shift := shift'
      ae_supported := ?_
      measurable_n := hmeas_n'
      integrable_sq_n := ?_
      mean_eq := ?_
      pair_stationary := ?_
      eq_C := ?_
      eq_U := ?_
      eq_A := ?_ }
  · refine ae_map_of_measurable_bijection hmeas_rot hmeas_rot_inv hrot_inv' hrot_inv ?_
    filter_upwards [d.ae_supported] with X hX y hy
    have hy' : X.mult (U y) ≠ 0 := by simpa [rotateConfig] using hy
    have hmem := hX (U y) hy'
    have hsub : y - shift' (rotateConfig U.symm X) = U.symm (U y - d.shift X) := by
      simp [shift', hrot_inv, map_sub]
    rw [hsub]
    exact (mem_P4Rotated_iff U (U y - d.shift X)).mp hmem
  · intro v hv
    have hvU : U v ∈ P4Rotated U := (mem_P4Rotated_iff U (U v)).mpr (by rw [U.symm_apply_apply]; exact hv)
    rw [integrable_map_measure ((hmeas_n' v).pow_const 2).aestronglyMeasurable hmeas_rot.aemeasurable]
    simpa [Function.comp_def, hmult_eq] using d.integrable_sq_n (U v) hvU
  · intro v hv
    have hvU : U v ∈ P4Rotated U := (mem_P4Rotated_iff U (U v)).mpr (by rw [U.symm_apply_apply]; exact hv)
    rw [integral_map hmeas_rot.aemeasurable (hmeas_n' v).aestronglyMeasurable]
    simpa [hmult_eq, ← hcov_eq] using d.mean_eq (U v) hvU
  · intro u hu v hv
    have huU : U u ∈ P4Rotated U := (mem_P4Rotated_iff U (U u)).mpr (by rw [U.symm_apply_apply]; exact hu)
    have hvU : U v ∈ P4Rotated U := (mem_P4Rotated_iff U (U v)).mpr (by rw [U.symm_apply_apply]; exact hv)
    have hm1 : Measurable (fun X : CountingConfig => (X.mult (shift' X + (u + v)) : ℝ) * (X.mult (shift' X + u) : ℝ)) :=
      (hmeas_n' (u + v)).mul (hmeas_n' u)
    have hm2 : Measurable (fun X : CountingConfig => (X.mult (shift' X + v) : ℝ) * (X.mult (shift' X) : ℝ)) :=
      (hmeas_n' v).mul hmeas_n0
    rw [integral_map hmeas_rot.aemeasurable hm1.aestronglyMeasurable,
      integral_map hmeas_rot.aemeasurable hm2.aestronglyMeasurable]
    have h0eq : ∀ X : CountingConfig, (rotateConfig U.symm X).mult (shift' (rotateConfig U.symm X)) =
        X.mult (d.shift X) := fun X => by simpa [add_zero, map_zero] using hmult_eq X 0
    simpa [hmult_eq, h0eq, map_add] using d.pair_stationary (U u) huU (U v) hvU
  · have hmC : Measurable (fun X : CountingConfig => (X.mult (shift' X) : ℝ) * ((X.mult (shift' X) : ℝ) - 1)) :=
      hmeas_n0.mul (hmeas_n0.sub measurable_const)
    rw [integral_map hmeas_rot.aemeasurable hmC.aestronglyMeasurable]
    have h0eq : ∀ X : CountingConfig, (rotateConfig U.symm X).mult (shift' (rotateConfig U.symm X)) =
        X.mult (d.shift X) := fun X => by simpa [add_zero, map_zero] using hmult_eq X 0
    simpa [h0eq, ← hcov_eq] using d.eq_C
  · let eUnit : {v : E4 // v ∈ P4Submodule ∧ ‖v‖ = 1} ≃ {v : E4 // v ∈ P4Rotated U ∧ ‖v‖ = 1} :=
      { toFun := fun v => ⟨U v.1, (mem_P4Rotated_iff U (U v.1)).mpr (by rw [U.symm_apply_apply]; exact v.2.1),
          by rw [U.norm_map]; exact v.2.2⟩
        invFun := fun v => ⟨U.symm v.1, (mem_P4Rotated_iff U v.1).mp v.2.1,
          by rw [U.symm.norm_map]; exact v.2.2⟩
        left_inv := fun v => Subtype.ext (U.symm_apply_apply v.1)
        right_inv := fun v => Subtype.ext (U.apply_symm_apply v.1) }
    rw [← hcov_eq, ← d.eq_U, ← Equiv.tsum_eq eUnit]
    congr 1; funext v
    have hm : Measurable (fun X : CountingConfig => (X.mult (shift' X) : ℝ) * (X.mult (shift' X + v.1) : ℝ)) :=
      hmeas_n0.mul (hmeas_n' v.1)
    rw [integral_map hmeas_rot.aemeasurable hm.aestronglyMeasurable]
    have h0eq : ∀ X : CountingConfig, (rotateConfig U.symm X).mult (shift' (rotateConfig U.symm X)) =
        X.mult (d.shift X) := fun X => by simpa [add_zero, map_zero] using hmult_eq X 0
    simp [hmult_eq, h0eq, eUnit]
  · let eLat : P4Submodule ≃ P4Rotated U :=
      { toFun := fun v => ⟨U v.1, (mem_P4Rotated_iff U (U v.1)).mpr (by rw [U.symm_apply_apply]; exact v.2)⟩
        invFun := fun v => ⟨U.symm v.1, (mem_P4Rotated_iff U v.1).mp v.2⟩
        left_inv := fun v => Subtype.ext (U.symm_apply_apply v.1)
        right_inv := fun v => Subtype.ext (U.apply_symm_apply v.1) }
    rw [← hcov_eq, ← d.eq_A, ← Equiv.tsum_eq eLat]
    congr 1; funext v
    have hm : Measurable (fun X : CountingConfig => (X.mult (shift' X) : ℝ) * (X.mult (shift' X + v.1) : ℝ)) :=
      hmeas_n0.mul (hmeas_n' v.1)
    rw [integral_map hmeas_rot.aemeasurable hm.aestronglyMeasurable]
    have h0eq : ∀ X : CountingConfig, (rotateConfig U.symm X).mult (shift' (rotateConfig U.symm X)) =
        X.mult (d.shift X) := fun X => by simpa [add_zero, map_zero] using hmult_eq X 0
    simp [hmult_eq, h0eq, eLat, gaussianKernel, U.norm_map]

/-- Master assembly lemma combining §§2–4 for any competitive vague subsequential limit `μ`. -/
private theorem core_vague_limit_dichotomy
    (hAJ : InputAJ) (hAK : InputAK) (hG : InputG) (hAH : InputAH)
    {Y : ℕ → List E4} {R : ℕ → ℝ} {a E : ℝ} {φ : ℕ → ℕ} {μ : Measure CountingConfig}
    (ha : 0 < a) (h1 : SatisfiesHyp1 Y R) (hφ : StrictMono φ)
    (hE_le : E ≤ energyD4 a)
    (hE_lim : Filter.limsup (fun k => ENNReal.ofReal (finiteEnergy a (Y (φ k)))) atTop ≤
      ENNReal.ofReal E)
    (hweak : WeaklyConverges (fun k => recenteredLaw (Y (φ k)) (R (φ k))) μ) :
    energyD4 a ≤ E ∧
    ∃ φ' : ℕ → ℕ, StrictMono φ' ∧
      Tendsto (fun k => ((Y (φ (φ' k))).length : ℝ) / volume.real (Metric.ball (0 : E4) (R (φ (φ' k)))))
        atTop (nhds (1 / 2 : ℝ)) ∧
      SupportedOnTranslatesOfOneD4 μ := by
  obtain ⟨φ', q, A_ka, hφ', hlim, _, hA_le_E, hlat_data⟩ :=
    vague_limit_to_lattice_data hAJ ha h1 hφ hE_le hE_lim hweak
  obtain ⟨L, hdiscL, hlatL, hintL, haeL⟩ :=
    common_lattice_proof ha h1 (hφ.comp hφ') hlim
  obtain ⟨C, U_val, ⟨dL⟩⟩ := hlat_data L haeL
  obtain ⟨U_orth, hLU⟩ := root_system_exclusion_proof hG hAK L hintL dL
  have haeP : ∀ᵐ X ∂μ, ∀ x y : E4, X.mult x ≠ 0 → X.mult y ≠ 0 → x - y ∈ P4Rotated U_orth := by
    filter_upwards [haeL] with X hX x y hx hy
    have hmemU : x - y ∈ U_orth '' P4 := hLU (hX x y hx hy)
    rw [← coe_P4Rotated U_orth] at hmemU
    exact hmemU
  obtain ⟨C', U_val', ⟨dP⟩⟩ := hlat_data (P4Rotated U_orth) haeP
  let dP0 := rotateStationaryData U_orth dP
  obtain ⟨hED4_le_A, heq_class⟩ := dual_grid_occupation_proof hAH dP0
  have hED4_le_E : energyD4 a ≤ E := le_trans hED4_le_A hA_le_E
  obtain ⟨hq_half, hae_rot⟩ := heq_class (le_trans hA_le_E hE_le)
  have hsupp : SupportedOnTranslatesOfOneD4 μ := by
    refine ⟨U_orth, ?_⟩
    have hmeas_rot : Measurable (rotateConfig U_orth.symm) := (continuous_rotateConfig U_orth.symm).measurable
    have hmeas_rot_inv : Measurable (rotateConfig U_orth) := (continuous_rotateConfig U_orth).measurable
    have hrot_inv : ∀ X : CountingConfig, rotateConfig U_orth (rotateConfig U_orth.symm X) = X := fun X =>
      countingConfig_ext fun x => by simp [rotateConfig]
    have hrot_inv' : ∀ Y : CountingConfig, rotateConfig U_orth.symm (rotateConfig U_orth Y) = Y := fun Y =>
      countingConfig_ext fun x => by simp [rotateConfig]
    have hback : ∀ᵐ X ∂((μ.map (rotateConfig U_orth.symm)).map (rotateConfig U_orth)),
        X.IsTranslateOfOrientedD4 U_orth := by
      refine ae_map_of_measurable_bijection hmeas_rot_inv hmeas_rot hrot_inv hrot_inv' ?_
      filter_upwards [hae_rot] with Y hY
      obtain ⟨t, ht⟩ := hY
      refine ⟨U_orth t, fun x => ?_⟩
      change Y.mult (U_orth.symm x) = _
      rw [ht (U_orth.symm x)]
      classical
      have hiff : U_orth.symm x ∈ (fun v => t + LinearIsometryEquiv.refl ℝ E4 v) '' D4 ↔
          x ∈ (fun v => U_orth t + U_orth v) '' D4 := by
        constructor
        · rintro ⟨v, hv, hveq⟩
          refine ⟨v, hv, ?_⟩
          have := congrArg U_orth hveq
          simpa [map_add] using this
        · rintro ⟨v, hv, hveq⟩
          refine ⟨v, hv, ?_⟩
          have := congrArg U_orth.symm hveq
          simpa [map_add] using this
      rw [if_congr hiff rfl rfl]
    have hmap_id : (μ.map (rotateConfig U_orth.symm)).map (rotateConfig U_orth) = μ := by
      rw [Measure.map_map hmeas_rot_inv hmeas_rot]
      have hcomp : rotateConfig U_orth ∘ rotateConfig U_orth.symm = id := funext hrot_inv
      rw [hcomp, Measure.map_id]
    rwa [hmap_id] at hback
  refine ⟨hED4_le_E, φ', hφ', ?_, hsupp⟩
  simpa [hq_half] using hlim.hdens

theorem theorem_gaussian_lower_bound_proof
    (hAJ : InputAJ) (hAK : InputAK) (hG : InputG) (hAH : InputAH)
    (Y : ℕ → List E4) (R : ℕ → ℝ) (h1 : SatisfiesHyp1 Y R)
    (a : ℝ) (ha : 0 < a) :
    ENNReal.ofReal (energyD4 a) ≤
      Filter.liminf (fun j => ENNReal.ofReal (finiteEnergy a (Y j))) atTop := by
  by_contra hlt
  push Not at hlt
  have hED4_pos : 0 < energyD4 a := energyD4_pos ha
  obtain ⟨E_enn, hlim_lt, hE_lt⟩ := exists_between hlt
  have hE_ne_top : E_enn ≠ ⊤ := ne_top_of_lt hE_lt
  set E : ℝ := E_enn.toReal
  have hE_eq : ENNReal.ofReal E = E_enn := ENNReal.ofReal_toReal hE_ne_top
  have hE_lt_real : E < energyD4 a :=
    (ENNReal.ofReal_lt_ofReal_iff hED4_pos).mp (by rwa [hE_eq])
  have hfreq : ∃ᶠ j in atTop, ENNReal.ofReal (finiteEnergy a (Y j)) < E_enn :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlim_lt
  obtain ⟨φ, hφ, hφ_lt⟩ := extraction_of_frequently_atTop hfreq
  have h1_φ : SatisfiesHyp1 (Y ∘ φ) (R ∘ φ) := satisfiesHyp1_comp_strictMono h1 hφ
  have hlimsup_E : Filter.limsup (fun k => ENNReal.ofReal (finiteEnergy a ((Y ∘ φ) k))) atTop ≤
      ENNReal.ofReal E := by
    rw [hE_eq]
    exact Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun k => (hφ_lt k).le)
  have hlimsup_D : Filter.limsup (fun k => ENNReal.ofReal (finiteEnergy a ((Y ∘ φ) k))) atTop ≤
      ENNReal.ofReal (energyD4 a) :=
    le_trans hlimsup_E (ENNReal.ofReal_le_ofReal hE_lt_real.le)
  obtain ⟨ψ, μ, hψ, hweak⟩ := exists_vague_subseq_limit ha h1_φ hlimsup_D
  have hlimsup_ψ : Filter.limsup (fun k => ENNReal.ofReal (finiteEnergy a ((Y ∘ φ) (ψ k)))) atTop ≤
      ENNReal.ofReal E :=
    le_trans (limsup_comp_strictMono_le (f := fun k => ENNReal.ofReal (finiteEnergy a ((Y ∘ φ) k))) hψ) hlimsup_E
  have hdich := core_vague_limit_dichotomy hAJ hAK hG hAH ha h1_φ hψ hE_lt_real.le hlimsup_ψ hweak
  linarith [hdich.1]

theorem theorem_equality_density_and_vague_limit_proof
    (hAJ : InputAJ) (hAK : InputAK) (hG : InputG) (hAH : InputAH)
    (Y : ℕ → List E4) (R : ℕ → ℝ) (h1 : SatisfiesHyp1 Y R)
    (a : ℝ) (ha : 0 < a)
    (heq : Tendsto (fun j => finiteEnergy a (Y j)) atTop (nhds (energyD4 a))) :
    Tendsto
      (fun j => ((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)))
      atTop (nhds (1 / 2 : ℝ)) ∧
    ∀ (φ : ℕ → ℕ) (μ : Measure CountingConfig),
      StrictMono φ →
      WeaklyConverges (fun k => recenteredLaw (Y (φ k)) (R (φ k))) μ →
      SupportedOnTranslatesOfOneD4 μ := by
  have heq_enn : Tendsto (fun j => ENNReal.ofReal (finiteEnergy a (Y j))) atTop
      (nhds (ENNReal.ofReal (energyD4 a))) :=
    (ENNReal.continuous_ofReal.tendsto (energyD4 a)).comp heq
  constructor
  · by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hfreq' : ∃ᶠ j in atTop, ε ≤ dist (((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j))) (1 / 2 : ℝ) :=
      Filter.frequently_atTop.mpr hfreq
    obtain ⟨ψ, hψ, hψ_far⟩ := extraction_of_frequently_atTop hfreq'
    have h1_ψ : SatisfiesHyp1 (Y ∘ ψ) (R ∘ ψ) := satisfiesHyp1_comp_strictMono h1 hψ
    have hlim_ψ : Filter.limsup (fun k => ENNReal.ofReal (finiteEnergy a ((Y ∘ ψ) k))) atTop ≤
        ENNReal.ofReal (energyD4 a) := by
      have h1' : Tendsto (fun k => ENNReal.ofReal (finiteEnergy a ((Y ∘ ψ) k))) atTop
          (nhds (ENNReal.ofReal (energyD4 a))) := heq_enn.comp hψ.tendsto_atTop
      rw [h1'.limsup_eq]
    obtain ⟨φ, μ, hφ, hweak⟩ := exists_vague_subseq_limit ha h1_ψ hlim_ψ
    have hlim_φ : Filter.limsup (fun k => ENNReal.ofReal (finiteEnergy a ((Y ∘ ψ) (φ k)))) atTop ≤
        ENNReal.ofReal (energyD4 a) :=
      le_trans (limsup_comp_strictMono_le (f := fun k => ENNReal.ofReal (finiteEnergy a ((Y ∘ ψ) k))) hφ) hlim_ψ
    obtain ⟨_, φ', hφ', hdens_sub, _⟩ :=
      core_vague_limit_dichotomy hAJ hAK hG hAH ha h1_ψ hφ le_rfl hlim_φ hweak
    rw [Metric.tendsto_atTop] at hdens_sub
    obtain ⟨K, hK⟩ := hdens_sub ε hε
    have hlt : dist (((Y (ψ (φ (φ' K)))).length : ℝ) / volume.real (Metric.ball (0 : E4) (R (ψ (φ (φ' K)))))) (1 / 2 : ℝ) < ε :=
      hK K le_rfl
    linarith [hlt, hψ_far (φ (φ' K))]
  · intro φ μ hφ hweak
    have hlim_φ : Filter.limsup (fun k => ENNReal.ofReal (finiteEnergy a (Y (φ k)))) atTop ≤
        ENNReal.ofReal (energyD4 a) := by
      have h1' : Tendsto (fun k => ENNReal.ofReal (finiteEnergy a (Y (φ k)))) atTop
          (nhds (ENNReal.ofReal (energyD4 a))) := heq_enn.comp hφ.tendsto_atTop
      rw [h1'.limsup_eq]
    exact (core_vague_limit_dichotomy hAJ hAK hG hAH ha h1 hφ le_rfl hlim_φ hweak).2.choose_spec.2.2

/-! ## Part B: Positive Mixtures (Fatou + Almost-Everywhere Equality) -/

private theorem measurable_finiteEnergy_enn (Y : List E4) :
    Measurable (fun a : ℝ => ENNReal.ofReal (finiteEnergy a Y)) := by
  refine ENNReal.continuous_ofReal.measurable.comp ?_
  unfold finiteEnergy gaussianKernel
  have hcont : Continuous (fun a : ℝ =>
      (1 / (Y.length : ℝ)) *
        ∑ i : Fin Y.length, ∑ j : Fin Y.length,
          if i ≠ j then Real.exp (-a * ‖Y[i] - Y[j]‖ ^ 2) else 0) := by
    refine continuous_const.mul ?_
    refine continuous_finset_sum' _ _ fun i _ => continuous_finset_sum' _ _ fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simpa using continuous_const
    · simp only [ne_eq, hij, not_false_eq_true, ite_true]
      exact Real.continuous_exp.comp ((continuous_neg.comp continuous_id).mul continuous_const)
  exact hcont.measurable

private theorem countable_D4 : Countable D4 := by
  have hcoord : ∀ x : D4, ∃ k : Fin 4 → ℤ, ∀ i : Fin 4, x.1 i = (k i : ℝ) := fun x =>
    ⟨fun i => (x.2.1 i).choose, fun i => (x.2.1 i).choose_spec⟩
  choose φ hφ using hcoord
  have hinj : Function.Injective φ := fun x y hxy =>
    Subtype.ext (by ext i; rw [hφ x i, hφ y i, hxy])
  exact Function.Injective.countable hinj

private theorem aemeasurable_energyD4_enn {ν : Measure ℝ} :
    AEMeasurable (fun a : ℝ => ENNReal.ofReal (energyD4 a)) (ν.restrict (Set.Ioi (0 : ℝ))) := by
  have : Countable D4 := countable_D4
  let g : ℝ → ℝ≥0∞ := fun a => (⨆ s : Finset D4, ∑ v ∈ s, ENNReal.ofReal (gaussianKernel a v.1)) - 1
  have hg_meas : Measurable g := by
    refine Measurable.sub (Measurable.iSup fun s => ?_) measurable_const
    have hfin : ∀ s : Finset D4, Measurable (fun a : ℝ => ∑ v ∈ s, ENNReal.ofReal (gaussianKernel a v.1)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [measurable_const]
      | insert v s hv ih =>
        have heq : (fun a : ℝ => ∑ w ∈ insert v s, ENNReal.ofReal (gaussianKernel a w.1)) =
            fun a => ENNReal.ofReal (gaussianKernel a v.1) + ∑ w ∈ s, ENNReal.ofReal (gaussianKernel a w.1) := by
          funext a; exact Finset.sum_insert hv
        rw [heq]
        refine Measurable.add ?_ ih
        exact ENNReal.continuous_ofReal.measurable.comp
          (Real.continuous_exp.comp ((continuous_neg.comp continuous_id).mul continuous_const)).measurable
    exact hfin s
  refine hg_meas.aemeasurable.congr ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun a ha => ?_
  have hsum := summable_gaussian_D4 ha
  have htsum : ENNReal.ofReal (thetaD4 a) = ⨆ s : Finset D4, ∑ v ∈ s, ENNReal.ofReal (gaussianKernel a v.1) := by
    have h1 : ENNReal.ofReal (∑' v : D4, gaussianKernel a v.1) = ∑' v : D4, ENNReal.ofReal (gaussianKernel a v.1) :=
      ENNReal.ofReal_tsum_of_nonneg (f := fun v : D4 => gaussianKernel a v.1) (fun v => (Real.exp_pos _).le) hsum
    have h2 : (∑' v : D4, ENNReal.ofReal (gaussianKernel a v.1)) =
        ⨆ s : Finset D4, ∑ v ∈ s, ENNReal.ofReal (gaussianKernel a v.1) :=
      tsum_eq_iSup_sum
    exact h1.trans h2
  change (⨆ s : Finset D4, ∑ v ∈ s, ENNReal.ofReal (gaussianKernel a v.1)) - 1 = ENNReal.ofReal (thetaD4 a - 1)
  rw [← htsum, ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]

/-- Extract a single rate `a₀ > 0` and subsequence achieving benchmark equality from mixture equality
given the single-rate lower bound for every `a > 0`. -/
private theorem exists_rate_and_subseq_of_mixture_eq_gen
    {Y : ℕ → List E4}
    (hlb : ∀ a : ℝ, 0 < a →
      ENNReal.ofReal (energyD4 a) ≤
        Filter.liminf (fun j => ENNReal.ofReal (finiteEnergy a (Y j))) atTop)
    (hlb_sub : ∀ (a : ℝ), 0 < a → ∀ (ψ : ℕ → ℕ), StrictMono ψ →
      ENNReal.ofReal (energyD4 a) ≤
        Filter.liminf (fun k => ENNReal.ofReal (finiteEnergy a (Y (ψ k)))) atTop)
    {ν : Measure ℝ} (hν : IsFiniteBenchmarkMixture ν)
    (heq : Tendsto (fun j => mixtureEnergy ν (Y j)) atTop (nhds (mixtureEnergyD4 ν))) :
    ∃ (a₀ : ℝ) (ψ : ℕ → ℕ), 0 < a₀ ∧ StrictMono ψ ∧
      Tendsto (fun k => finiteEnergy a₀ (Y (ψ k))) atTop (nhds (energyD4 a₀)) := by
  let μ₀ : Measure ℝ := ν.restrict (Set.Ioi (0 : ℝ))
  let g : ℝ → ℝ≥0∞ := fun a => Filter.liminf (fun j => ENNReal.ofReal (finiteEnergy a (Y j))) atTop
  let f : ℝ → ℝ≥0∞ := fun a => ENNReal.ofReal (energyD4 a)
  have hf_le_g : ∀ᵐ a ∂μ₀, f a ≤ g a := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun a ha => hlb a ha
  have hfatou : ∫⁻ a, g a ∂μ₀ ≤ Filter.liminf (fun j => ∫⁻ a, ENNReal.ofReal (finiteEnergy a (Y j)) ∂μ₀) atTop :=
    MeasureTheory.lintegral_liminf_le (fun j => measurable_finiteEnergy_enn (Y j))
  have hg_le : ∫⁻ a, g a ∂μ₀ ≤ ∫⁻ a, f a ∂μ₀ := by
    have hlim_eq : Filter.liminf (fun j => ∫⁻ a, ENNReal.ofReal (finiteEnergy a (Y j)) ∂μ₀) atTop =
        mixtureEnergyD4 ν := heq.liminf_eq
    rw [hlim_eq] at hfatou
    exact hfatou
  have hf_lt_top : ∫⁻ a, f a ∂μ₀ ≠ ⊤ := hν.2.2.ne
  have hf_meas : AEMeasurable f μ₀ := aemeasurable_energyD4_enn
  have hg_meas : AEMeasurable g μ₀ :=
    (Measurable.liminf fun j => measurable_finiteEnergy_enn (Y j)).aemeasurable
  have hae_eq : f =ᵐ[μ₀] g := by
    have hadd : ∫⁻ a, f a ∂μ₀ + ∫⁻ a, (g a - f a) ∂μ₀ = ∫⁻ a, g a ∂μ₀ := by
      rw [← lintegral_add_left' hf_meas]
      exact lintegral_congr_ae (hf_le_g.mono fun a ha => add_tsub_cancel_of_le ha)
    have hdiff_zero : ∫⁻ a, (g a - f a) ∂μ₀ = 0 := by
      have hle' : ∫⁻ a, f a ∂μ₀ + ∫⁻ a, (g a - f a) ∂μ₀ ≤ ∫⁻ a, f a ∂μ₀ + 0 := by
        simpa [add_zero] using hadd.le.trans hg_le
      exact le_antisymm (ENNReal.le_of_add_le_add_left hf_lt_top hle') bot_le
    have hsub_ae : (fun a => g a - f a) =ᵐ[μ₀] 0 :=
      (lintegral_eq_zero_iff' (hg_meas.sub hf_meas)).mp hdiff_zero
    filter_upwards [hf_le_g, hsub_ae] with a hle hsub
    exact le_antisymm hle (tsub_eq_zero_iff_le.mp hsub)
  have hμ₀_ne : μ₀ Set.univ ≠ 0 := by simp [μ₀, hν.2.1]
  have hex : ∃ a₀ ∈ Set.Ioi (0 : ℝ), f a₀ = g a₀ := by
    by_contra hall
    push Not at hall
    have hzero : μ₀ Set.univ = 0 := by
      have hsub : Set.Ioi (0 : ℝ) ⊆ {a | ¬ f a = g a} := fun a ha => hall a ha
      have h1 : μ₀ (Set.Ioi (0 : ℝ)) ≤ μ₀ {a | ¬ f a = g a} := measure_mono hsub
      have h2 : μ₀ Set.univ = μ₀ (Set.Ioi (0 : ℝ)) := by simp [μ₀]
      have hnull : μ₀ {a | ¬ f a = g a} = 0 := ae_iff.mp hae_eq
      rw [h2]
      exact le_antisymm (le_trans h1 hnull.le) bot_le
    exact hμ₀_ne hzero
  obtain ⟨a₀, ha₀, hfg⟩ := hex
  have ha₀_pos : 0 < a₀ := ha₀
  have hED4_pos : 0 < energyD4 a₀ := energyD4_pos ha₀_pos
  have hfreq : ∀ n : ℕ, ∃ᶠ j in atTop,
      ENNReal.ofReal (finiteEnergy a₀ (Y j)) <
        ENNReal.ofReal (energyD4 a₀ + 1 / ((n : ℝ) + 1)) := by
    intro n
    have hlt : g a₀ < ENNReal.ofReal (energyD4 a₀ + 1 / ((n : ℝ) + 1)) := by
      rw [← hfg]
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    exact Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
  have hex_step : ∀ (n m : ℕ), ∃ k : ℕ, m < k ∧
      ENNReal.ofReal (finiteEnergy a₀ (Y k)) < ENNReal.ofReal (energyD4 a₀ + 1 / ((n : ℝ) + 1)) := by
    intro n m
    obtain ⟨k, hkm, hk⟩ := (Filter.frequently_atTop.mp (hfreq n)) (m + 1)
    exact ⟨k, by omega, hk⟩
  choose next hnext_gt hnext_lt using hex_step
  let ψ : ℕ → ℕ := Nat.rec (next 0 0) (fun n acc => next (n + 1) acc)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n => hnext_gt (n + 1) (ψ n)
  have hψ_ub : ∀ n : ℕ, finiteEnergy a₀ (Y (ψ n)) < energyD4 a₀ + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : ENNReal.ofReal (finiteEnergy a₀ (Y (ψ n))) <
        ENNReal.ofReal (energyD4 a₀ + 1 / ((n : ℝ) + 1)) := by
      cases n with
      | zero => exact hnext_lt 0 0
      | succ m => exact hnext_lt (m + 1) (ψ m)
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
  have hψ_lb := hlb_sub a₀ ha₀_pos ψ hψ_mono
  have hψ_tendsto : Tendsto (fun k => finiteEnergy a₀ (Y (ψ k))) atTop (nhds (energyD4 a₀)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hε
    have hev_lb : ∀ᶠ k in atTop, energyD4 a₀ - ε < finiteEnergy a₀ (Y (ψ k)) := by
      by_cases hneg : energyD4 a₀ - ε < 0
      · exact Eventually.of_forall fun k => lt_of_lt_of_le hneg (finiteEnergy_nonneg a₀ (Y (ψ k)))
      · push Not at hneg
        have hlt_enn : ENNReal.ofReal (energyD4 a₀ - ε) <
            Filter.liminf (fun k => ENNReal.ofReal (finiteEnergy a₀ (Y (ψ k)))) atTop :=
          lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hED4_pos).mpr (by linarith)) hψ_lb
        have hev := Filter.eventually_lt_of_lt_liminf hlt_enn (by isBoundedDefault)
        filter_upwards [hev] with k hk
        by_contra hle
        push Not at hle
        exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hk
    rw [Filter.eventually_atTop] at hev_lb
    obtain ⟨N₂, hN₂⟩ := hev_lb
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1' : energyD4 a₀ - ε < finiteEnergy a₀ (Y (ψ k)) := hN₂ k (le_trans (le_max_right _ _) hk)
    have h2' : finiteEnergy a₀ (Y (ψ k)) < energyD4 a₀ + 1 / ((k : ℝ) + 1) := hψ_ub k
    have h3' : 1 / ((k : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (N₁ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hk)
      linarith
    constructor <;> linarith
  exact ⟨a₀, ψ, ha₀_pos, hψ_mono, hψ_tendsto⟩

theorem theorem_positive_mixture_proof
    (hAJ : InputAJ) (hAK : InputAK) (hG : InputG) (hAH : InputAH)
    (Y : ℕ → List E4) (R : ℕ → ℝ) (h1 : SatisfiesHyp1 Y R)
    (ν : Measure ℝ) (hν : IsFiniteBenchmarkMixture ν) :
    mixtureEnergyD4 ν ≤ Filter.liminf (fun j => mixtureEnergy ν (Y j)) atTop ∧
    (Tendsto (fun j => mixtureEnergy ν (Y j)) atTop (nhds (mixtureEnergyD4 ν)) →
      Tendsto
        (fun j => ((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)))
        atTop (nhds (1 / 2 : ℝ)) ∧
      ∀ (φ : ℕ → ℕ) (μ : Measure CountingConfig),
        StrictMono φ →
        WeaklyConverges (fun k => recenteredLaw (Y (φ k)) (R (φ k))) μ →
        SupportedOnTranslatesOfOneD4 μ) := by
  constructor
  · unfold mixtureEnergyD4 mixtureEnergy
    have hle : ∀ᵐ a ∂(ν.restrict (Set.Ioi (0 : ℝ))),
        ENNReal.ofReal (energyD4 a) ≤
          Filter.liminf (fun j => ENNReal.ofReal (finiteEnergy a (Y j))) atTop := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun a ha =>
        theorem_gaussian_lower_bound_proof hAJ hAK hG hAH Y R h1 a ha
    exact le_trans (lintegral_mono_ae hle)
      (MeasureTheory.lintegral_liminf_le fun j => measurable_finiteEnergy_enn (Y j))
  · intro heq
    constructor
    · by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨ε, hε, hfreq⟩ := hnot
      have hfreq' : ∃ᶠ j in atTop, ε ≤ dist (((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j))) (1 / 2 : ℝ) :=
        Filter.frequently_atTop.mpr hfreq
      obtain ⟨φ, hφ, hφ_far⟩ := extraction_of_frequently_atTop hfreq'
      have h1_φ := satisfiesHyp1_comp_strictMono h1 hφ
      have heq_φ := heq.comp hφ.tendsto_atTop
      obtain ⟨a₀, ψ, ha₀, hψ, heq_a₀⟩ :=
        exists_rate_and_subseq_of_mixture_eq_gen
          (fun a ha => theorem_gaussian_lower_bound_proof hAJ hAK hG hAH (Y ∘ φ) (R ∘ φ) h1_φ a ha)
          (fun a ha ψ' hψ' => theorem_gaussian_lower_bound_proof hAJ hAK hG hAH ((Y ∘ φ) ∘ ψ') ((R ∘ φ) ∘ ψ')
            (satisfiesHyp1_comp_strictMono h1_φ hψ') a ha)
          hν heq_φ
      have hdens := (theorem_equality_density_and_vague_limit_proof hAJ hAK hG hAH
        ((Y ∘ φ) ∘ ψ) ((R ∘ φ) ∘ ψ) (satisfiesHyp1_comp_strictMono h1_φ hψ) a₀ ha₀ heq_a₀).1
      rw [Metric.tendsto_atTop] at hdens
      obtain ⟨K, hK⟩ := hdens ε hε
      have hlt : dist (((Y (φ (ψ K))).length : ℝ) / volume.real (Metric.ball (0 : E4) (R (φ (ψ K))))) (1 / 2 : ℝ) < ε :=
        hK K le_rfl
      linarith [hlt, hφ_far (ψ K)]
    · intro φ μ hφ hweak
      have h1_φ := satisfiesHyp1_comp_strictMono h1 hφ
      have heq_φ := heq.comp hφ.tendsto_atTop
      obtain ⟨a₀, ψ, ha₀, hψ, heq_a₀⟩ :=
        exists_rate_and_subseq_of_mixture_eq_gen
          (fun a ha => theorem_gaussian_lower_bound_proof hAJ hAK hG hAH (Y ∘ φ) (R ∘ φ) h1_φ a ha)
          (fun a ha ψ' hψ' => theorem_gaussian_lower_bound_proof hAJ hAK hG hAH ((Y ∘ φ) ∘ ψ') ((R ∘ φ) ∘ ψ')
            (satisfiesHyp1_comp_strictMono h1_φ hψ') a ha)
          hν heq_φ
      have hweak_ψ : WeaklyConverges
          (fun k => recenteredLaw ((Y ∘ φ) (ψ k)) ((R ∘ φ) (ψ k))) μ :=
        ⟨hweak.1, fun k => hweak.2.1 (ψ k), fun Φ => (hweak.2.2 Φ).comp hψ.tendsto_atTop⟩
      exact (theorem_equality_density_and_vague_limit_proof hAJ hAK hG hAH
        ((Y ∘ φ) ∘ ψ) ((R ∘ φ) ∘ ψ) (satisfiesHyp1_comp_strictMono h1_φ hψ) a₀ ha₀ heq_a₀).2
        id μ strictMono_id hweak_ψ

/-! ## Part C: Infinite Configurations and Periodic Equality -/

private theorem infinite_config_shift_hyp1
    (X : CountingConfig) (hdens : X.HasDensity (1 / 2 : ℝ))
    (R : ℕ → ℝ) (hRpos : ∀ j, 0 < R j) (hRtop : Tendsto R atTop atTop)
    (hJL : ∀ L : ℝ, 0 < L →
      Tendsto
        (fun j => (exceptionalPairCount (X.toListInBall (R j)) L : ℝ) /
          (((X.toListInBall (R j)).length : ℝ) ^ 2))
        atTop (nhds 0)) :
    ∃ j₀ : ℕ, SatisfiesHyp1 (fun k => X.toListInBall (R (k + j₀))) (fun k => R (k + j₀)) := by
  have hd : Tendsto
      (fun j => ((X.toListInBall (R j)).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)))
      atTop (nhds (1 / 2 : ℝ)) := by
    refine (hdens.comp hRtop).congr fun j => ?_
    simp [Function.comp_apply, toListInBall_length]
  have hev_pos : ∀ᶠ j in atTop, (0 : ℝ) <
      ((X.toListInBall (R j)).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)) :=
    hd.eventually (lt_mem_nhds (by norm_num))
  rw [Filter.eventually_atTop] at hev_pos
  obtain ⟨j₀, hj₀⟩ := hev_pos
  refine ⟨j₀, fun k => hRpos (k + j₀), hRtop.comp (tendsto_add_atTop_nat j₀), ?_, ?_, ?_, ?_⟩
  · intro k h0
    have hgt := hj₀ (k + j₀) (by omega)
    rw [h0] at hgt; norm_num at hgt
  · intro k i; exact (toListInBall_mem X (R (k + j₀)) i).1
  · have hd_shift : Tendsto
        (fun k => ENNReal.ofReal
          (((X.toListInBall (R (k + j₀))).length : ℝ) /
            volume.real (Metric.ball (0 : E4) (R (k + j₀)))))
        atTop (nhds (ENNReal.ofReal (1 / 2 : ℝ))) :=
      (ENNReal.continuous_ofReal.tendsto (1 / 2 : ℝ)).comp (hd.comp (tendsto_add_atTop_nat j₀))
    rw [hd_shift.liminf_eq]
  · intro L hL; exact (hJL L hL).comp (tendsto_add_atTop_nat j₀)

theorem theorem_infinite_config_proof
    (hAJ : InputAJ) (hAK : InputAK) (hG : InputG) (hAH : InputAH)
    (X : CountingConfig) (hdens : X.HasDensity (1 / 2 : ℝ)) :
    (∀ (a : ℝ), 0 < a →
      ∀ (R : ℕ → ℝ), (∀ j, 0 < R j) → Tendsto R atTop atTop →
        Tendsto (fun j => ENNReal.ofReal (finiteEnergy a (X.toListInBall (R j))))
          atTop (nhds (X.gaussianEnergy a)) →
        (∀ L : ℝ, 0 < L →
          Tendsto
            (fun j => (exceptionalPairCount (X.toListInBall (R j)) L : ℝ) /
              (((X.toListInBall (R j)).length : ℝ) ^ 2))
            atTop (nhds 0)) →
        ENNReal.ofReal (energyD4 a) ≤ X.gaussianEnergy a) ∧
    (∀ (ν : Measure ℝ), IsFiniteBenchmarkMixture ν →
      ∀ (R : ℕ → ℝ), (∀ j, 0 < R j) → Tendsto R atTop atTop →
        Tendsto (fun j => mixtureEnergy ν (X.toListInBall (R j)))
          atTop (nhds (configMixtureEnergy ν X)) →
        (∀ L : ℝ, 0 < L →
          Tendsto
            (fun j => (exceptionalPairCount (X.toListInBall (R j)) L : ℝ) /
              (((X.toListInBall (R j)).length : ℝ) ^ 2))
            atTop (nhds 0)) →
        mixtureEnergyD4 ν ≤ configMixtureEnergy ν X) := by
  constructor
  · intro a ha R hRpos hRtop hreal hJL
    obtain ⟨j₀, h1⟩ := infinite_config_shift_hyp1 X hdens R hRpos hRtop hJL
    have hlb := theorem_gaussian_lower_bound_proof hAJ hAK hG hAH _ _ h1 a ha
    have hlim : Filter.liminf (fun k => ENNReal.ofReal (finiteEnergy a (X.toListInBall (R (k + j₀)))))
        atTop = X.gaussianEnergy a :=
      (hreal.comp (tendsto_add_atTop_nat j₀)).liminf_eq
    rwa [hlim] at hlb
  · intro ν hν R hRpos hRtop hreal hJL
    obtain ⟨j₀, h1⟩ := infinite_config_shift_hyp1 X hdens R hRpos hRtop hJL
    have hlb := (theorem_positive_mixture_proof hAJ hAK hG hAH _ _ h1 ν hν).1
    have hlim : Filter.liminf (fun k => mixtureEnergy ν (X.toListInBall (R (k + j₀))))
        atTop = configMixtureEnergy ν X :=
      (hreal.comp (tendsto_add_atTop_nat j₀)).liminf_eq
    rwa [hlim] at hlb

private theorem isRigidCopyOfD4_of_translate_neg {X : CountingConfig} {U : E4 ≃ₗᵢ[ℝ] E4} {u : E4}
    (h : (X.translate (-u)).IsTranslateOfOrientedD4 U) : X.IsRigidCopyOfD4 := by
  obtain ⟨t, ht⟩ := h
  refine ⟨U, t + u, fun x => ?_⟩
  have htx := ht (x - u)
  have htr : (X.translate (-u)).mult (x - u) = X.mult x := by simp [CountingConfig.translate]
  rw [← htr, htx]
  classical
  have hiff : x - u ∈ (fun v => t + U v) '' D4 ↔ x ∈ (fun v => (t + u) + U v) '' D4 := by
    constructor
    · rintro ⟨v, hv, hveq⟩
      dsimp only at hveq
      refine ⟨v, hv, ?_⟩
      calc (t + u) + U v = (t + U v) + u := by abel
        _ = (x - u) + u := by rw [hveq]
        _ = x := by abel
    · rintro ⟨v, hv, hveq⟩
      dsimp only at hveq
      refine ⟨v, hv, ?_⟩
      calc t + U v = ((t + u) + U v) - u := by abel
        _ = x - u := by rw [hveq]
  simp [hiff]

theorem theorem_periodic_equality_proof
    (hAJ : InputAJ) (hAK : InputAK) (hG : InputG) (hAH : InputAH)
    (X : CountingConfig) (hper : X.IsPeriodic) (hdens : X.HasDensity (1 / 2 : ℝ))
    (R : ℕ → ℝ) (hRpos : ∀ j, 0 < R j) (hRtop : Tendsto R atTop atTop)
    (hJL : ∀ L : ℝ, 0 < L →
      Tendsto
        (fun j => (exceptionalPairCount (X.toListInBall (R j)) L : ℝ) /
          (((X.toListInBall (R j)).length : ℝ) ^ 2))
        atTop (nhds 0))
    (heq :
      (∃ a : ℝ, 0 < a ∧
        Tendsto (fun j => finiteEnergy a (X.toListInBall (R j))) atTop (nhds (energyD4 a))) ∨
      (∃ ν : Measure ℝ, IsFiniteBenchmarkMixture ν ∧
        Tendsto (fun j => mixtureEnergy ν (X.toListInBall (R j))) atTop (nhds (mixtureEnergyD4 ν)))) :
    X.IsRigidCopyOfD4 := by
  obtain ⟨j₀, h1⟩ := infinite_config_shift_hyp1 X hdens R hRpos hRtop hJL
  obtain ⟨μ, hweak, hwit⟩ :=
    periodic_recentered_weak_limit X hper (fun k => R (k + j₀))
      (fun k => hRpos (k + j₀)) (hRtop.comp (tendsto_add_atTop_nat j₀))
  have hsupp : SupportedOnTranslatesOfOneD4 μ := by
    rcases heq with ⟨a, ha, heqa⟩ | ⟨ν, hν, heqν⟩
    · exact (theorem_equality_density_and_vague_limit_proof hAJ hAK hG hAH _ _ h1 a ha
        (heqa.comp (tendsto_add_atTop_nat j₀))).2 id μ strictMono_id hweak
    · exact ((theorem_positive_mixture_proof hAJ hAK hG hAH _ _ h1 ν hν).2
        (heqν.comp (tendsto_add_atTop_nat j₀))).2 id μ strictMono_id hweak
  obtain ⟨U, haeU⟩ := hsupp
  obtain ⟨u, hu⟩ := hwit (fun Z => Z.IsTranslateOfOrientedD4 U) haeU
  exact isRigidCopyOfD4_of_translate_neg hu

/-! ## Part D: Corollaries (Bounded-Energy Pair Count, `sin²`, Global, and Block-Offsets) -/

theorem corollary_bounded_energy_pair_count_proof
    (Y : List E4) (a L : ℝ) (ha : 0 < a) (hL : 0 ≤ L) :
    let N := Y.length
    ((Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ ‖Y[p.1] - Y[p.2]‖ ≤ L).card : ℝ) ≤
      Real.exp (a * L ^ 2) * (N : ℝ) * finiteEnergy a Y ∧
    ((Finset.univ.filter fun p : Fin N × Fin N => ‖Y[p.1] - Y[p.2]‖ ≤ L).card : ℝ) ≤
      (N : ℝ) + Real.exp (a * L ^ 2) * (N : ℝ) * finiteEnergy a Y := by
  intro N
  have hoff :
      ((Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ ‖Y[p.1] - Y[p.2]‖ ≤ L).card : ℝ) ≤
        Real.exp (a * L ^ 2) * (N : ℝ) * finiteEnergy a Y := by
    by_cases hN0 : N = 0
    · simp [hN0]
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hNE : (N : ℝ) * finiteEnergy a Y =
          ∑ p : Fin N × Fin N, if p.1 ≠ p.2 then gaussianKernel a (Y[p.1] - Y[p.2]) else 0 := by
        unfold finiteEnergy
        rw [← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul, Fintype.sum_prod_type]
      rw [mul_assoc, hNE, Finset.mul_sum]
      calc ((Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ ‖Y[p.1] - Y[p.2]‖ ≤ L).card : ℝ)
          = ∑ _p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ ‖Y[p.1] - Y[p.2]‖ ≤ L), (1 : ℝ) := by
            simp
        _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ ‖Y[p.1] - Y[p.2]‖ ≤ L),
              Real.exp (a * L ^ 2) * (if p.1 ≠ p.2 then gaussianKernel a (Y[p.1] - Y[p.2]) else 0) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp' := (Finset.mem_filter.mp hp).2
            rw [ite_eq_left_iff.mpr fun h => absurd hp'.1 h]
            unfold gaussianKernel
            rw [← Real.exp_add]
            have hsq : ‖Y[p.1] - Y[p.2]‖ ^ 2 ≤ L ^ 2 := by
              nlinarith [norm_nonneg (Y[p.1] - Y[p.2]), hp'.2]
            exact Real.one_le_exp (by nlinarith)
        _ ≤ ∑ p : Fin N × Fin N,
              Real.exp (a * L ^ 2) * (if p.1 ≠ p.2 then gaussianKernel a (Y[p.1] - Y[p.2]) else 0) := by
            refine Finset.sum_le_univ_sum_of_nonneg fun p => ?_
            refine mul_nonneg (Real.exp_pos _).le ?_
            split_ifs
            · exact (Real.exp_pos _).le
            · exact le_rfl
  refine ⟨hoff, ?_⟩
  have hsub :
      (Finset.univ.filter fun p : Fin N × Fin N => ‖Y[p.1] - Y[p.2]‖ ≤ L) ⊆
      (Finset.univ.filter fun p : Fin N × Fin N => p.1 = p.2) ∪
      (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ ‖Y[p.1] - Y[p.2]‖ ≤ L) := by
    intro p hp
    rw [Finset.mem_union]
    by_cases h : p.1 = p.2
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h, (Finset.mem_filter.mp hp).2⟩)
  have hdiag : (Finset.univ.filter fun p : Fin N × Fin N => p.1 = p.2).card = N := by
    let e : Fin N ↪ Fin N × Fin N := ⟨fun i => (i, i), fun _ _ h => (Prod.mk.inj h).1⟩
    have heq : (Finset.univ.filter fun p : Fin N × Fin N => p.1 = p.2) = Finset.univ.map e := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      constructor
      · intro h; exact ⟨i, by subst h; rfl⟩
      · rintro ⟨k, hk⟩; have h1 := Prod.mk.inj hk; exact h1.1.symm.trans h1.2
    rw [heq, Finset.card_map, Finset.card_fin]
  have hcard :
      (Finset.univ.filter fun p : Fin N × Fin N => ‖Y[p.1] - Y[p.2]‖ ≤ L).card ≤
        N + (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ ‖Y[p.1] - Y[p.2]‖ ≤ L).card := by
    calc (Finset.univ.filter fun p : Fin N × Fin N => ‖Y[p.1] - Y[p.2]‖ ≤ L).card
        ≤ ((Finset.univ.filter fun p : Fin N × Fin N => p.1 = p.2) ∪
            (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ ‖Y[p.1] - Y[p.2]‖ ≤ L)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun p : Fin N × Fin N => p.1 = p.2).card +
            (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ ‖Y[p.1] - Y[p.2]‖ ≤ L).card :=
          Finset.card_union_le _ _
      _ = N + _ := by rw [hdiag]
  have hcardR : ((Finset.univ.filter fun p : Fin N × Fin N => ‖Y[p.1] - Y[p.2]‖ ≤ L).card : ℝ) ≤
      (N : ℝ) + ((Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ ‖Y[p.1] - Y[p.2]‖ ≤ L).card : ℝ) := by
    exact_mod_cast hcard
  linarith

theorem corollary_sin_sq_suffices_proof
    (Y : ℕ → List E4) (hN : ∀ j, (Y j).length ≠ 0)
    (hsin : Tendsto
      (fun j =>
        (1 / (((Y j).length : ℝ) ^ 2)) *
          ∑ i : Fin (Y j).length, ∑ k : Fin (Y j).length,
            (Real.sin (Real.pi * ‖(Y j)[i] - (Y j)[k]‖ ^ 2)) ^ 2)
      atTop (nhds 0)) :
    Tendsto
      (fun j => (globalNearIntFailCount (Y j) : ℝ) / (((Y j).length : ℝ) ^ 2))
      atTop (nhds 0) := by
  have hc_pos : 0 < (Real.sin (Real.pi * eta0)) ^ 2 := by
    have h1 : 0 < Real.pi * eta0 := mul_pos Real.pi_pos (by unfold eta0; positivity)
    have h2 : Real.pi * eta0 < Real.pi := by
      have : eta0 < 1 := by unfold eta0; norm_num
      nlinarith [Real.pi_pos]
    exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  have hsin_lb : ∀ t : ℝ, eta0 < distInt t →
      (Real.sin (Real.pi * eta0)) ^ 2 ≤ (Real.sin (Real.pi * t)) ^ 2 := by
    intro t ht
    set r : ℝ := t - (round t : ℝ)
    have hr_abs : |r| = distInt t := rfl
    have hr_le : |r| ≤ 1 / 2 := by rw [hr_abs]; unfold distInt; exact abs_sub_round t
    have hsin_eq : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |r|) := by
      have h1 : Real.pi * t = Real.pi * r + (round t : ℤ) * Real.pi := by simp only [r]; ring
      rw [h1, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      rcases le_total 0 r with hr0 | hr0
      · rw [abs_of_nonneg hr0, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hr0)
          (by nlinarith [Real.pi_pos, abs_of_nonneg hr0])
      · rw [abs_of_nonpos hr0, mul_neg, ← abs_neg (Real.sin (Real.pi * r)), ← Real.sin_neg, abs_of_nonneg]
        rw [← mul_neg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (neg_nonneg.mpr hr0))
          (by nlinarith [Real.pi_pos, abs_of_nonpos hr0])
    have hmono : Real.sin (Real.pi * eta0) ≤ Real.sin (Real.pi * |r|) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · have : (0 : ℝ) < eta0 := by unfold eta0; positivity
        nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    have hpos : 0 ≤ Real.sin (Real.pi * eta0) := by
      have : (0 : ℝ) < eta0 := by unfold eta0; positivity
      have : eta0 < 1 := by unfold eta0; norm_num
      exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])).le
    rw [← sq_abs (Real.sin (Real.pi * t)), hsin_eq]
    nlinarith
  have hupper : Tendsto
      (fun j => (1 / (Real.sin (Real.pi * eta0)) ^ 2) *
        ((1 / (((Y j).length : ℝ) ^ 2)) *
          ∑ i : Fin (Y j).length, ∑ k : Fin (Y j).length,
            (Real.sin (Real.pi * ‖(Y j)[i] - (Y j)[k]‖ ^ 2)) ^ 2))
      atTop (nhds 0) := by simpa using (tendsto_const_nhds.mul hsin)
  refine squeeze_zero (fun j => by positivity) (fun j => ?_) hupper
  have hNpos : (0 : ℝ) < ((Y j).length : ℝ) ^ 2 := by
    have : (0 : ℝ) < ((Y j).length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hN j))
    positivity
  rw [div_eq_mul_inv, ← mul_assoc]
  have hmarkov :
      (globalNearIntFailCount (Y j) : ℝ) * (Real.sin (Real.pi * eta0)) ^ 2 ≤
        ∑ i : Fin (Y j).length, ∑ k : Fin (Y j).length,
          (Real.sin (Real.pi * ‖(Y j)[i] - (Y j)[k]‖ ^ 2)) ^ 2 := by
    classical
    unfold globalNearIntFailCount
    have hprod_sum : (∑ i : Fin (Y j).length, ∑ k : Fin (Y j).length,
          (Real.sin (Real.pi * ‖(Y j)[i] - (Y j)[k]‖ ^ 2)) ^ 2) =
        ∑ p : Fin (Y j).length × Fin (Y j).length,
          (Real.sin (Real.pi * ‖(Y j)[p.1] - (Y j)[p.2]‖ ^ 2)) ^ 2 :=
      (Fintype.sum_prod_type (f := fun p : Fin (Y j).length × Fin (Y j).length =>
        (Real.sin (Real.pi * ‖(Y j)[p.1] - (Y j)[p.2]‖ ^ 2)) ^ 2)).symm
    rw [hprod_sum]
    calc ((Finset.univ.filter fun p : Fin (Y j).length × Fin (Y j).length =>
            eta0 < distInt (‖(Y j)[p.1] - (Y j)[p.2]‖ ^ 2)).card : ℝ) *
            (Real.sin (Real.pi * eta0)) ^ 2
        = ∑ _p ∈ Finset.univ.filter (fun p : Fin (Y j).length × Fin (Y j).length =>
            eta0 < distInt (‖(Y j)[p.1] - (Y j)[p.2]‖ ^ 2)), (Real.sin (Real.pi * eta0)) ^ 2 := by
          simp [nsmul_eq_mul]
      _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin (Y j).length × Fin (Y j).length =>
            eta0 < distInt (‖(Y j)[p.1] - (Y j)[p.2]‖ ^ 2)),
            (Real.sin (Real.pi * ‖(Y j)[p.1] - (Y j)[p.2]‖ ^ 2)) ^ 2 :=
          Finset.sum_le_sum fun p hp => hsin_lb _ (Finset.mem_filter.mp hp).2
      _ ≤ ∑ p : Fin (Y j).length × Fin (Y j).length,
            (Real.sin (Real.pi * ‖(Y j)[p.1] - (Y j)[p.2]‖ ^ 2)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hdiv1 : (globalNearIntFailCount (Y j) : ℝ) ≤
      (1 / (Real.sin (Real.pi * eta0)) ^ 2) *
        ∑ i : Fin (Y j).length, ∑ k : Fin (Y j).length,
          (Real.sin (Real.pi * ‖(Y j)[i] - (Y j)[k]‖ ^ 2)) ^ 2 := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc_pos]
    exact hmarkov
  have hmul := mul_le_mul_of_nonneg_right hdiv1 (inv_nonneg.mpr hNpos.le)
  have hrhs_eq :
      (1 / Real.sin (Real.pi * eta0) ^ 2) *
        (∑ i : Fin (Y j).length, ∑ k : Fin (Y j).length,
          Real.sin (Real.pi * ‖(Y j)[i] - (Y j)[k]‖ ^ 2) ^ 2) * (((Y j).length : ℝ) ^ 2)⁻¹ =
      (1 / Real.sin (Real.pi * eta0) ^ 2) * (1 / ((Y j).length : ℝ) ^ 2) *
        ∑ i : Fin (Y j).length, ∑ k : Fin (Y j).length,
          Real.sin (Real.pi * ‖(Y j)[i] - (Y j)[k]‖ ^ 2) ^ 2 := by ring
  linarith

/-- Core §5 bounded-energy truncation reduction: under the block-offset hypotheses, any
bounded-energy sequence at a fixed rate `a > 0` satisfies `J_L(Y_j) / N_j² → 0` for all `L > 0`. -/
private theorem block_offsets_bounded_energy_to_JL
    {Y : ℕ → List E4} (hN : ∀ j, (Y j).length ≠ 0)
    {a E₀ : ℝ} (ha : 0 < a) (hE₀ : 0 ≤ E₀)
    (hbdd : ∀ᶠ j in atTop, finiteEnergy a (Y j) ≤ E₀)
    {ι : ℕ → Type*} (b : ∀ j, Fin (Y j).length → ι j) (c : ∀ j, ι j → ι j → ℝ)
    (hbdy : ∀ L : ℝ, 0 < L →
      Tendsto (fun j => (blockBoundarySiteCount (Y j) (b j) L : ℝ) / ((Y j).length : ℝ))
        atTop (nhds 0))
    (hoff : Tendsto
      (fun j => (blockOffsetFailCount (Y j) (b j) (c j) : ℝ) / (((Y j).length : ℝ) ^ 2))
      atTop (nhds 0)) :
    ∀ L : ℝ, 0 < L →
      Tendsto
        (fun j => (exceptionalPairCount (Y j) L : ℝ) / (((Y j).length : ℝ) ^ 2))
        atTop (nhds 0) := by
  intro L hL
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C₀ : ℝ := 1 + Real.exp (a * (2 * L) ^ 2) * E₀
  have hC₀_pos : 0 < C₀ := by positivity
  obtain ⟨M, hM_pos, hM_bound⟩ : ∃ M : ℕ, 0 < M ∧ C₀ / (M : ℝ) < ε / 2 := by
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * C₀ / ε)
    refine ⟨M + 1, Nat.succ_pos M, ?_⟩
    have hM1 : 2 * C₀ / ε < ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h1 : 2 * C₀ < ((M + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp hM1
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hlim_err : Tendsto
      (fun j => (blockBoundarySiteCount (Y j) (b j) L : ℝ) / ((Y j).length : ℝ) +
        (1 + (M : ℝ)) * ((blockOffsetFailCount (Y j) (b j) (c j) : ℝ) / (((Y j).length : ℝ) ^ 2)))
      atTop (nhds 0) := by
    simpa using (hbdy L hL).add (tendsto_const_nhds.mul hoff)
  have hev_all := hbdd.and (hlim_err.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨J₀, hJ₀⟩ := hev_all
  refine ⟨J₀, fun j hj => ?_⟩
  obtain ⟨hEj, herr_j⟩ := hJ₀ j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  set N := (Y j).length
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hN j))
  let deg : Fin N → ℕ := fun p =>
    (Finset.univ.filter fun q : Fin N => ‖(Y j)[q] - (Y j)[p]‖ ≤ 2 * L).card
  let highDeg : Finset (Fin N) := Finset.univ.filter fun p => M < deg p
  let bdySites : Finset (Fin N) :=
    Finset.univ.filter fun p => ∃ m : Fin N, ‖(Y j)[m] - (Y j)[p]‖ ≤ L ∧ b j m ≠ b j p
  let failPairs : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun pair =>
      eta0 < distInt (‖(Y j)[pair.1] - (Y j)[pair.2]‖ ^ 2 - c j (b j pair.1) (b j pair.2))
  let goodEx : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun pair =>
      IsExceptionalPair (Y j) L pair.1 pair.2 ∧ pair.1 ∉ bdySites ∧ pair.1 ∉ highDeg
  have hcard_split :
      exceptionalPairCount (Y j) L ≤ bdySites.card * N + highDeg.card * N + goodEx.card := by
    unfold exceptionalPairCount
    have hsub : (Finset.univ.filter fun pair : Fin N × Fin N =>
          IsExceptionalPair (Y j) L pair.1 pair.2) ⊆
        (bdySites ×ˢ Finset.univ) ∪ (highDeg ×ˢ Finset.univ) ∪ goodEx := by
      intro pair hpair
      have hex := (Finset.mem_filter.mp hpair).2
      by_cases hb1 : pair.1 ∈ bdySites
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hb1, Finset.mem_univ _⟩))
      · by_cases hd1 : pair.1 ∈ highDeg
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hd1, Finset.mem_univ _⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex, hb1, hd1⟩)
    calc (Finset.univ.filter fun pair : Fin N × Fin N => IsExceptionalPair (Y j) L pair.1 pair.2).card
        ≤ ((bdySites ×ˢ Finset.univ) ∪ (highDeg ×ˢ Finset.univ) ∪ goodEx).card :=
          Finset.card_le_card hsub
      _ ≤ ((bdySites ×ˢ Finset.univ) ∪ (highDeg ×ˢ Finset.univ)).card + goodEx.card :=
          Finset.card_union_le _ _
      _ ≤ (bdySites ×ˢ Finset.univ).card + (highDeg ×ˢ Finset.univ).card + goodEx.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = bdySites.card * N + highDeg.card * N + goodEx.card := by simp [Finset.card_product, N]
  have hsum_deg : (∑ p : Fin N, deg p : ℝ) ≤ C₀ * (N : ℝ) := by
    have hpair_bd := (corollary_bounded_energy_pair_count_proof (Y j) a (2 * L) ha (by linarith)).2
    have hsum_eq : (∑ p : Fin N, deg p) =
        (Finset.univ.filter fun pair : Fin N × Fin N => ‖(Y j)[pair.1] - (Y j)[pair.2]‖ ≤ 2 * L).card := by
      have h1 : ∀ p : Fin N, deg p =
          ∑ q : Fin N, if ‖(Y j)[q] - (Y j)[p]‖ ≤ 2 * L then 1 else 0 := fun p => by
        unfold deg
        rw [Finset.card_filter]
      simp_rw [h1]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type
        (f := fun pair : Fin N × Fin N => if ‖(Y j)[pair.1] - (Y j)[pair.2]‖ ≤ 2 * L then 1 else 0),
        Finset.card_filter]
    have hcast : (∑ p : Fin N, deg p : ℝ) =
        ((Finset.univ.filter fun pair : Fin N × Fin N => ‖(Y j)[pair.1] - (Y j)[pair.2]‖ ≤ 2 * L).card : ℝ) := by
      exact_mod_cast hsum_eq
    rw [hcast]
    have hmul : Real.exp (a * (2 * L) ^ 2) * (N : ℝ) * finiteEnergy a (Y j) ≤
        Real.exp (a * (2 * L) ^ 2) * (N : ℝ) * E₀ :=
      mul_le_mul_of_nonneg_left hEj (by positivity)
    have hC0N : C₀ * (N : ℝ) = (N : ℝ) + Real.exp (a * (2 * L) ^ 2) * (N : ℝ) * E₀ := by
      simp only [C₀]; ring
    linarith
  have hhigh_bd : (highDeg.card : ℝ) * (M : ℝ) ≤ C₀ * (N : ℝ) := by
    have h1 : highDeg.card * M ≤ ∑ p : Fin N, deg p := by
      calc highDeg.card * M
          = ∑ _p ∈ highDeg, M := by simp
        _ ≤ ∑ p ∈ highDeg, deg p := Finset.sum_le_sum fun p hp => le_of_lt (Finset.mem_filter.mp hp).2
        _ ≤ ∑ p : Fin N, deg p := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have h1R : (highDeg.card : ℝ) * (M : ℝ) ≤ (∑ p : Fin N, deg p : ℝ) := by exact_mod_cast h1
    linarith
  have hgood_bd : goodEx.card ≤ (1 + M) * failPairs.card := by
    let fib : Fin N × Fin N → Finset (Fin N × Fin N) := fun zy =>
      (Finset.univ.filter fun p : Fin N => p ∉ highDeg ∧ ‖(Y j)[zy.1] - (Y j)[p]‖ ≤ L).image
        fun p => (p, zy.2)
    have hfib_card : ∀ zy : Fin N × Fin N, (fib zy).card ≤ M := by
      intro zy
      let S := Finset.univ.filter fun p : Fin N => p ∉ highDeg ∧ ‖(Y j)[zy.1] - (Y j)[p]‖ ≤ L
      by_cases hS : S.Nonempty
      · obtain ⟨p₀, hp₀⟩ := hS
        have hp₀_spec := (Finset.mem_filter.mp hp₀).2
        have hdeg_le : deg p₀ ≤ M := by
          by_contra hgt; push Not at hgt
          exact hp₀_spec.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
        have hS_sub : S ⊆ Finset.univ.filter (fun q : Fin N => ‖(Y j)[q] - (Y j)[p₀]‖ ≤ 2 * L) := by
          intro p hp
          have hp_spec := (Finset.mem_filter.mp hp).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have htri : ‖(Y j)[p] - (Y j)[p₀]‖ ≤
              ‖(Y j)[p] - (Y j)[zy.1]‖ + ‖(Y j)[zy.1] - (Y j)[p₀]‖ := by
            have heq : (Y j)[p] - (Y j)[p₀] = ((Y j)[p] - (Y j)[zy.1]) + ((Y j)[zy.1] - (Y j)[p₀]) := by abel
            rw [heq]; exact norm_add_le _ _
          rw [norm_sub_rev (Y j)[p] (Y j)[zy.1]] at htri
          linarith [hp_spec.2, hp₀_spec.2]
        calc (fib zy).card ≤ S.card := Finset.card_image_le
          _ ≤ deg p₀ := Finset.card_le_card hS_sub
          _ ≤ M := hdeg_le
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        change (S.image fun p => (p, zy.2)).card ≤ M
        rw [hS]; simp
    have hgood_sub : goodEx ⊆ failPairs ∪ failPairs.biUnion fib := by
      intro pair hpair
      rcases (Finset.mem_filter.mp hpair).2 with ⟨⟨m, hmL, hmgt⟩, hnbdy, hnhigh⟩
      by_cases hpf : pair ∈ failPairs
      · exact Finset.mem_union_left _ hpf
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(m, pair.2), ?_, ?_⟩)
        · have hbeq : b j m = b j pair.1 := by
            by_contra hne
            exact hnbdy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, m, hmL, hne⟩)
          have hnot_fail : distInt (‖(Y j)[pair.1] - (Y j)[pair.2]‖ ^ 2 - c j (b j pair.1) (b j pair.2)) ≤ eta0 := by
            by_contra hgt; push Not at hgt
            exact hpf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hdiff : sqDistChange (Y j)[pair.1] (Y j)[m] (Y j)[pair.2] =
              (‖(Y j)[m] - (Y j)[pair.2]‖ ^ 2 - c j (b j m) (b j pair.2)) -
              (‖(Y j)[pair.1] - (Y j)[pair.2]‖ ^ 2 - c j (b j pair.1) (b j pair.2)) := by
            unfold sqDistChange; rw [hbeq]; ring
          have htri := distInt_sub_le
            (‖(Y j)[m] - (Y j)[pair.2]‖ ^ 2 - c j (b j m) (b j pair.2))
            (‖(Y j)[pair.1] - (Y j)[pair.2]‖ ^ 2 - c j (b j pair.1) (b j pair.2))
          rw [← hdiff] at htri
          linarith
        · exact Finset.mem_image.mpr ⟨pair.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnhigh, hmL⟩, rfl⟩
    calc goodEx.card
        ≤ (failPairs ∪ failPairs.biUnion fib).card := Finset.card_le_card hgood_sub
      _ ≤ failPairs.card + (failPairs.biUnion fib).card := Finset.card_union_le _ _
      _ ≤ failPairs.card + ∑ zy ∈ failPairs, (fib zy).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ failPairs.card + ∑ _zy ∈ failPairs, M :=
          Nat.add_le_add_left (Finset.sum_le_sum fun zy _ => hfib_card zy) _
      _ = (1 + M) * failPairs.card := by simp [Nat.add_mul, mul_comm]
  have hcomb : (exceptionalPairCount (Y j) L : ℝ) ≤
      (blockBoundarySiteCount (Y j) (b j) L : ℝ) * (N : ℝ) +
      (C₀ / (M : ℝ)) * (N : ℝ) ^ 2 +
      (1 + (M : ℝ)) * (blockOffsetFailCount (Y j) (b j) (c j) : ℝ) := by
    have hsplitR : (exceptionalPairCount (Y j) L : ℝ) ≤
        (bdySites.card : ℝ) * (N : ℝ) + (highDeg.card : ℝ) * (N : ℝ) + (goodEx.card : ℝ) := by
      exact_mod_cast hcard_split
    have hgoodR : (goodEx.card : ℝ) ≤ (1 + (M : ℝ)) * (failPairs.card : ℝ) := by
      exact_mod_cast hgood_bd
    have hhigh_div : (highDeg.card : ℝ) ≤ (C₀ / (M : ℝ)) * (N : ℝ) := by
      have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      rw [div_mul_eq_mul_div, le_div_iff₀ hM_posR]
      exact hhigh_bd
    have hhigh_N : (highDeg.card : ℝ) * (N : ℝ) ≤ (C₀ / (M : ℝ)) * (N : ℝ) ^ 2 := by nlinarith
    have hbdy_eq : bdySites.card = blockBoundarySiteCount (Y j) (b j) L := rfl
    have hfail_eq : failPairs.card = blockOffsetFailCount (Y j) (b j) (c j) := rfl
    rw [hbdy_eq] at hsplitR
    rw [hfail_eq] at hgoodR
    linarith
  have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hNpos
  rw [div_lt_iff₀ hN2pos]
  have hdiv_err :
      (blockBoundarySiteCount (Y j) (b j) L : ℝ) * (N : ℝ) +
      (1 + (M : ℝ)) * (blockOffsetFailCount (Y j) (b j) (c j) : ℝ) < (ε / 2) * (N : ℝ) ^ 2 := by
    have h1 := mul_lt_mul_of_pos_right herr_j hN2pos
    have h2 : ((blockBoundarySiteCount (Y j) (b j) L : ℝ) / (N : ℝ) +
        (1 + (M : ℝ)) * ((blockOffsetFailCount (Y j) (b j) (c j) : ℝ) / (N : ℝ) ^ 2)) * (N : ℝ) ^ 2 =
        (blockBoundarySiteCount (Y j) (b j) L : ℝ) * (N : ℝ) +
        (1 + (M : ℝ)) * (blockOffsetFailCount (Y j) (b j) (c j) : ℝ) := by
      field_simp [hNpos.ne']
    linarith
  nlinarith

theorem corollary_block_offsets_proof
    (hAJ : InputAJ) (hAK : InputAK) (hG : InputG) (hAH : InputAH)
    (Y : ℕ → List E4) (R : ℕ → ℝ)
    (hRpos : ∀ j, 0 < R j) (hRtop : Tendsto R atTop atTop)
    (hN : ∀ j, (Y j).length ≠ 0) (hball : ∀ j, ListInBall (Y j) (R j))
    (hdens : ENNReal.ofReal (1 / 2 : ℝ) ≤
      Filter.liminf
        (fun j => ENNReal.ofReal (((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j))))
        atTop)
    (ι : ℕ → Type*) (b : ∀ j, Fin (Y j).length → ι j) (c : ∀ j, ι j → ι j → ℝ)
    (hbdy : ∀ L : ℝ, 0 < L →
      Tendsto
        (fun j => (blockBoundarySiteCount (Y j) (b j) L : ℝ) / ((Y j).length : ℝ))
        atTop (nhds 0))
    (hoff : Tendsto
      (fun j => (blockOffsetFailCount (Y j) (b j) (c j) : ℝ) / (((Y j).length : ℝ) ^ 2))
      atTop (nhds 0)) :
    (∀ a : ℝ, 0 < a →
      ENNReal.ofReal (energyD4 a) ≤
        Filter.liminf (fun j => ENNReal.ofReal (finiteEnergy a (Y j))) atTop) ∧
    (∀ a : ℝ, 0 < a →
      Tendsto (fun j => finiteEnergy a (Y j)) atTop (nhds (energyD4 a)) →
      Tendsto
        (fun j => ((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)))
        atTop (nhds (1 / 2 : ℝ)) ∧
      ∀ (φ : ℕ → ℕ) (μ : Measure CountingConfig),
        StrictMono φ →
        WeaklyConverges (fun k => recenteredLaw (Y (φ k)) (R (φ k))) μ →
        SupportedOnTranslatesOfOneD4 μ) ∧
    (∀ ν : Measure ℝ, IsFiniteBenchmarkMixture ν →
      mixtureEnergyD4 ν ≤ Filter.liminf (fun j => mixtureEnergy ν (Y j)) atTop ∧
      (Tendsto (fun j => mixtureEnergy ν (Y j)) atTop (nhds (mixtureEnergyD4 ν)) →
        Tendsto
          (fun j => ((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)))
          atTop (nhds (1 / 2 : ℝ)) ∧
        ∀ (φ : ℕ → ℕ) (μ : Measure CountingConfig),
          StrictMono φ →
          WeaklyConverges (fun k => recenteredLaw (Y (φ k)) (R (φ k))) μ →
          SupportedOnTranslatesOfOneD4 μ)) := by
  have hlb_single : ∀ a : ℝ, 0 < a →
      ENNReal.ofReal (energyD4 a) ≤
        Filter.liminf (fun j => ENNReal.ofReal (finiteEnergy a (Y j))) atTop := by
    intro a ha
    by_contra hlt
    push Not at hlt
    have hED4_pos : 0 < energyD4 a := energyD4_pos ha
    obtain ⟨E_enn, hlim_lt, hE_lt⟩ := exists_between hlt
    have hfreq : ∃ᶠ j in atTop, ENNReal.ofReal (finiteEnergy a (Y j)) < E_enn :=
      Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlim_lt
    obtain ⟨φ, hφ, hφ_lt⟩ := extraction_of_frequently_atTop hfreq
    have hbdd : ∀ᶠ k in atTop, finiteEnergy a (Y (φ k)) ≤ energyD4 a :=
      Eventually.of_forall fun k =>
        ((ENNReal.ofReal_lt_ofReal_iff hED4_pos).mp (lt_trans (hφ_lt k) hE_lt)).le
    have hJL_φ := block_offsets_bounded_energy_to_JL (fun k => hN (φ k)) ha hED4_pos.le hbdd
      (fun k => b (φ k)) (fun k => c (φ k))
      (fun L hL => (hbdy L hL).comp hφ.tendsto_atTop) (hoff.comp hφ.tendsto_atTop)
    have h1_φ : SatisfiesHyp1 (Y ∘ φ) (R ∘ φ) :=
      ⟨fun k => hRpos (φ k), hRtop.comp hφ.tendsto_atTop, fun k => hN (φ k),
       fun k => hball (φ k), le_trans hdens (liminf_le_liminf_comp_strictMono hφ), hJL_φ⟩
    have hlb_φ := theorem_gaussian_lower_bound_proof hAJ hAK hG hAH (Y ∘ φ) (R ∘ φ) h1_φ a ha
    have hub_φ : Filter.liminf (fun k => ENNReal.ofReal (finiteEnergy a ((Y ∘ φ) k))) atTop ≤ E_enn :=
      le_trans (Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault))
        (Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun k => (hφ_lt k).le))
    exact not_lt_of_ge (le_trans hlb_φ hub_φ) hE_lt
  have heq_single : ∀ a : ℝ, 0 < a →
      Tendsto (fun j => finiteEnergy a (Y j)) atTop (nhds (energyD4 a)) →
      Tendsto
        (fun j => ((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)))
        atTop (nhds (1 / 2 : ℝ)) ∧
      ∀ (φ : ℕ → ℕ) (μ : Measure CountingConfig),
        StrictMono φ →
        WeaklyConverges (fun k => recenteredLaw (Y (φ k)) (R (φ k))) μ →
        SupportedOnTranslatesOfOneD4 μ := by
    intro a ha heq
    have hED4_pos : 0 < energyD4 a := energyD4_pos ha
    have hbdd : ∀ᶠ j in atTop, finiteEnergy a (Y j) ≤ energyD4 a + 1 :=
      heq.eventually (ge_mem_nhds (by linarith : energyD4 a < energyD4 a + 1))
    have hJL := block_offsets_bounded_energy_to_JL hN ha (by linarith) hbdd b c hbdy hoff
    have h1 : SatisfiesHyp1 Y R := ⟨hRpos, hRtop, hN, hball, hdens, hJL⟩
    exact theorem_equality_density_and_vague_limit_proof hAJ hAK hG hAH Y R h1 a ha heq
  refine ⟨hlb_single, heq_single, fun ν hν => ?_⟩
  constructor
  · unfold mixtureEnergyD4 mixtureEnergy
    have hle : ∀ᵐ a ∂(ν.restrict (Set.Ioi (0 : ℝ))),
        ENNReal.ofReal (energyD4 a) ≤
          Filter.liminf (fun j => ENNReal.ofReal (finiteEnergy a (Y j))) atTop := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun a ha => hlb_single a ha
    exact le_trans (lintegral_mono_ae hle)
      (MeasureTheory.lintegral_liminf_le fun j => measurable_finiteEnergy_enn (Y j))
  · intro heq
    have hlb_sub_fn : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal (energyD4 a) ≤
          Filter.liminf (fun k => ENNReal.ofReal (finiteEnergy a (Y (φ k)))) atTop :=
      fun φ hφ a ha => le_trans (hlb_single a ha) (liminf_le_liminf_comp_strictMono hφ)
    constructor
    · by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨ε, hε, hfreq⟩ := hnot
      have hfreq' : ∃ᶠ j in atTop, ε ≤ dist (((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j))) (1 / 2 : ℝ) :=
        Filter.frequently_atTop.mpr hfreq
      obtain ⟨φ, hφ, hφ_far⟩ := extraction_of_frequently_atTop hfreq'
      have heq_φ := heq.comp hφ.tendsto_atTop
      obtain ⟨a₀, ψ, ha₀, hψ, heq_a₀⟩ :=
        exists_rate_and_subseq_of_mixture_eq_gen
          (fun a ha => hlb_sub_fn φ hφ a ha)
          (fun a ha ψ' hψ' => hlb_sub_fn (φ ∘ ψ') (hφ.comp hψ') a ha)
          hν heq_φ
      have hED4_pos : 0 < energyD4 a₀ := energyD4_pos ha₀
      have hbdd : ∀ᶠ k in atTop, finiteEnergy a₀ (Y (φ (ψ k))) ≤ energyD4 a₀ + 1 :=
        heq_a₀.eventually (ge_mem_nhds (by linarith : energyD4 a₀ < energyD4 a₀ + 1))
      have hJL_sub := block_offsets_bounded_energy_to_JL
        (fun k => hN (φ (ψ k))) ha₀ (by linarith) hbdd
        (fun k => b (φ (ψ k))) (fun k => c (φ (ψ k)))
        (fun L hL => (hbdy L hL).comp (hφ.comp hψ).tendsto_atTop)
        (hoff.comp (hφ.comp hψ).tendsto_atTop)
      have h1_sub : SatisfiesHyp1 (Y ∘ (φ ∘ ψ)) (R ∘ (φ ∘ ψ)) :=
        ⟨fun k => hRpos (φ (ψ k)), hRtop.comp (hφ.comp hψ).tendsto_atTop,
         fun k => hN (φ (ψ k)), fun k => hball (φ (ψ k)),
         le_trans hdens (liminf_le_liminf_comp_strictMono (hφ.comp hψ)), hJL_sub⟩
      have hdens_sub := (theorem_equality_density_and_vague_limit_proof hAJ hAK hG hAH
        (Y ∘ (φ ∘ ψ)) (R ∘ (φ ∘ ψ)) h1_sub a₀ ha₀ heq_a₀).1
      rw [Metric.tendsto_atTop] at hdens_sub
      obtain ⟨K, hK⟩ := hdens_sub ε hε
      have hlt : dist (((Y (φ (ψ K))).length : ℝ) / volume.real (Metric.ball (0 : E4) (R (φ (ψ K))))) (1 / 2 : ℝ) < ε :=
        hK K le_rfl
      linarith [hlt, hφ_far (ψ K)]
    · intro φ μ hφ hweak
      have heq_φ := heq.comp hφ.tendsto_atTop
      obtain ⟨a₀, ψ, ha₀, hψ, heq_a₀⟩ :=
        exists_rate_and_subseq_of_mixture_eq_gen
          (fun a ha => hlb_sub_fn φ hφ a ha)
          (fun a ha ψ' hψ' => hlb_sub_fn (φ ∘ ψ') (hφ.comp hψ') a ha)
          hν heq_φ
      have hED4_pos : 0 < energyD4 a₀ := energyD4_pos ha₀
      have hbdd : ∀ᶠ k in atTop, finiteEnergy a₀ (Y (φ (ψ k))) ≤ energyD4 a₀ + 1 :=
        heq_a₀.eventually (ge_mem_nhds (by linarith : energyD4 a₀ < energyD4 a₀ + 1))
      have hJL_sub := block_offsets_bounded_energy_to_JL
        (fun k => hN (φ (ψ k))) ha₀ (by linarith) hbdd
        (fun k => b (φ (ψ k))) (fun k => c (φ (ψ k)))
        (fun L hL => (hbdy L hL).comp (hφ.comp hψ).tendsto_atTop)
        (hoff.comp (hφ.comp hψ).tendsto_atTop)
      have h1_sub : SatisfiesHyp1 (Y ∘ (φ ∘ ψ)) (R ∘ (φ ∘ ψ)) :=
        ⟨fun k => hRpos (φ (ψ k)), hRtop.comp (hφ.comp hψ).tendsto_atTop,
         fun k => hN (φ (ψ k)), fun k => hball (φ (ψ k)),
         le_trans hdens (liminf_le_liminf_comp_strictMono (hφ.comp hψ)), hJL_sub⟩
      have hweak_ψ : WeaklyConverges
          (fun k => recenteredLaw (Y (φ (ψ k))) (R (φ (ψ k)))) μ :=
        ⟨hweak.1, fun k => hweak.2.1 (ψ k), fun Φ => (hweak.2.2 Φ).comp hψ.tendsto_atTop⟩
      exact (theorem_equality_density_and_vague_limit_proof hAJ hAK hG hAH
        (Y ∘ (φ ∘ ψ)) (R ∘ (φ ∘ ψ)) h1_sub a₀ ha₀ heq_a₀).2
        id μ strictMono_id hweak_ψ

theorem corollary_global_near_integral_proof
    (hAJ : InputAJ) (hAK : InputAK) (hG : InputG) (hAH : InputAH)
    (Y : ℕ → List E4) (R : ℕ → ℝ)
    (hRpos : ∀ j, 0 < R j) (hRtop : Tendsto R atTop atTop)
    (hN : ∀ j, (Y j).length ≠ 0) (hball : ∀ j, ListInBall (Y j) (R j))
    (hdens : ENNReal.ofReal (1 / 2 : ℝ) ≤
      Filter.liminf
        (fun j => ENNReal.ofReal (((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j))))
        atTop)
    (hglob : Tendsto
      (fun j => (globalNearIntFailCount (Y j) : ℝ) / (((Y j).length : ℝ) ^ 2))
      atTop (nhds 0)) :
    (∀ a : ℝ, 0 < a →
      ENNReal.ofReal (energyD4 a) ≤
        Filter.liminf (fun j => ENNReal.ofReal (finiteEnergy a (Y j))) atTop) ∧
    (∀ a : ℝ, 0 < a →
      Tendsto (fun j => finiteEnergy a (Y j)) atTop (nhds (energyD4 a)) →
      Tendsto
        (fun j => ((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)))
        atTop (nhds (1 / 2 : ℝ)) ∧
      ∀ (φ : ℕ → ℕ) (μ : Measure CountingConfig),
        StrictMono φ →
        WeaklyConverges (fun k => recenteredLaw (Y (φ k)) (R (φ k))) μ →
        SupportedOnTranslatesOfOneD4 μ) ∧
    (∀ ν : Measure ℝ, IsFiniteBenchmarkMixture ν →
      mixtureEnergyD4 ν ≤ Filter.liminf (fun j => mixtureEnergy ν (Y j)) atTop ∧
      (Tendsto (fun j => mixtureEnergy ν (Y j)) atTop (nhds (mixtureEnergyD4 ν)) →
        Tendsto
          (fun j => ((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)))
          atTop (nhds (1 / 2 : ℝ)) ∧
        ∀ (φ : ℕ → ℕ) (μ : Measure CountingConfig),
          StrictMono φ →
          WeaklyConverges (fun k => recenteredLaw (Y (φ k)) (R (φ k))) μ →
          SupportedOnTranslatesOfOneD4 μ)) := by
  refine corollary_block_offsets_proof hAJ hAK hG hAH Y R hRpos hRtop hN hball hdens
    (fun _ => Unit) (fun _ _ => ()) (fun _ _ _ => 0) ?_ ?_
  · intro L _
    have h0 : ∀ j, (blockBoundarySiteCount (Y j) (fun _ => ()) L : ℝ) / ((Y j).length : ℝ) = 0 := by
      intro j; unfold blockBoundarySiteCount; simp
    simp only [h0]
    exact tendsto_const_nhds
  · refine hglob.congr fun j => ?_
    unfold globalNearIntFailCount blockOffsetFailCount
    simp

theorem corollary_block_offsets_infinite_and_periodic_proof
    (hAJ : InputAJ) (hAK : InputAK) (hG : InputG) (hAH : InputAH)
    (X : CountingConfig) (hdens : X.HasDensity (1 / 2 : ℝ))
    (R : ℕ → ℝ) (hRpos : ∀ j, 0 < R j) (hRtop : Tendsto R atTop atTop)
    (ι : ℕ → Type*) (b : ∀ j, Fin (X.toListInBall (R j)).length → ι j) (c : ∀ j, ι j → ι j → ℝ)
    (hbdy : ∀ L : ℝ, 0 < L →
      Tendsto
        (fun j => (blockBoundarySiteCount (X.toListInBall (R j)) (b j) L : ℝ) /
          ((X.toListInBall (R j)).length : ℝ))
        atTop (nhds 0))
    (hoff : Tendsto
      (fun j => (blockOffsetFailCount (X.toListInBall (R j)) (b j) (c j) : ℝ) /
        (((X.toListInBall (R j)).length : ℝ) ^ 2))
      atTop (nhds 0)) :
    (∀ a : ℝ, 0 < a →
      Tendsto (fun j => ENNReal.ofReal (finiteEnergy a (X.toListInBall (R j))))
        atTop (nhds (X.gaussianEnergy a)) →
      ENNReal.ofReal (energyD4 a) ≤ X.gaussianEnergy a) ∧
    (∀ ν : Measure ℝ, IsFiniteBenchmarkMixture ν →
      Tendsto (fun j => mixtureEnergy ν (X.toListInBall (R j)))
        atTop (nhds (configMixtureEnergy ν X)) →
      mixtureEnergyD4 ν ≤ configMixtureEnergy ν X) ∧
    (X.IsPeriodic →
      ((∃ a : ℝ, 0 < a ∧
          Tendsto (fun j => finiteEnergy a (X.toListInBall (R j))) atTop (nhds (energyD4 a))) ∨
       (∃ ν : Measure ℝ, IsFiniteBenchmarkMixture ν ∧
          Tendsto (fun j => mixtureEnergy ν (X.toListInBall (R j))) atTop (nhds (mixtureEnergyD4 ν)))) →
      X.IsRigidCopyOfD4) := by
  have hd : Tendsto
      (fun j => ((X.toListInBall (R j)).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)))
      atTop (nhds (1 / 2 : ℝ)) := by
    refine (hdens.comp hRtop).congr fun j => ?_
    simp [Function.comp_apply, toListInBall_length]
  have hev_pos : ∀ᶠ j in atTop, (0 : ℝ) <
      ((X.toListInBall (R j)).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)) :=
    hd.eventually (lt_mem_nhds (by norm_num))
  rw [Filter.eventually_atTop] at hev_pos
  obtain ⟨j₀, hj₀⟩ := hev_pos
  let Y' : ℕ → List E4 := fun k => X.toListInBall (R (k + j₀))
  let R' : ℕ → ℝ := fun k => R (k + j₀)
  have hN' : ∀ k, (Y' k).length ≠ 0 := by
    intro k h0
    have hgt := hj₀ (k + j₀) (by omega)
    simp only [Y'] at h0; rw [h0] at hgt; norm_num at hgt
  have hdens' : ENNReal.ofReal (1 / 2 : ℝ) ≤
      Filter.liminf
        (fun k => ENNReal.ofReal (((Y' k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R' k))))
        atTop := by
    have hlim : Tendsto
        (fun k => ENNReal.ofReal (((Y' k).length : ℝ) / volume.real (Metric.ball (0 : E4) (R' k))))
        atTop (nhds (ENNReal.ofReal (1 / 2 : ℝ))) :=
      (ENNReal.continuous_ofReal.tendsto (1 / 2 : ℝ)).comp (hd.comp (tendsto_add_atTop_nat j₀))
    rw [hlim.liminf_eq]
  have hcor := corollary_block_offsets_proof hAJ hAK hG hAH Y' R'
    (fun k => hRpos (k + j₀)) (hRtop.comp (tendsto_add_atTop_nat j₀))
    hN' (fun k i => (toListInBall_mem X (R' k) i).1) hdens'
    (fun k => ι (k + j₀)) (fun k => b (k + j₀)) (fun k => c (k + j₀))
    (fun L hL => (hbdy L hL).comp (tendsto_add_atTop_nat j₀))
    (hoff.comp (tendsto_add_atTop_nat j₀))
  refine ⟨?_, ?_, ?_⟩
  · intro a ha hreal
    have hlb := hcor.1 a ha
    have hlim : Filter.liminf (fun k => ENNReal.ofReal (finiteEnergy a (Y' k))) atTop =
        X.gaussianEnergy a := (hreal.comp (tendsto_add_atTop_nat j₀)).liminf_eq
    rwa [hlim] at hlb
  · intro ν hν hreal
    have hlb := (hcor.2.2 ν hν).1
    have hlim : Filter.liminf (fun k => mixtureEnergy ν (Y' k)) atTop =
        configMixtureEnergy ν X := (hreal.comp (tendsto_add_atTop_nat j₀)).liminf_eq
    rwa [hlim] at hlb
  · intro hper heq
    obtain ⟨μ, hweak, hwit⟩ :=
      periodic_recentered_weak_limit X hper R' (fun k => hRpos (k + j₀))
        (hRtop.comp (tendsto_add_atTop_nat j₀))
    have hsupp : SupportedOnTranslatesOfOneD4 μ := by
      rcases heq with ⟨a, ha, heqa⟩ | ⟨ν, hν, heqν⟩
      · exact (hcor.2.1 a ha (heqa.comp (tendsto_add_atTop_nat j₀))).2 id μ strictMono_id hweak
      · exact ((hcor.2.2 ν hν).2 (heqν.comp (tendsto_add_atTop_nat j₀))).2 id μ strictMono_id hweak
    obtain ⟨U, haeU⟩ := hsupp
    obtain ⟨u, hu⟩ := hwit (fun Z => Z.IsTranslateOfOrientedD4 U) haeU
    exact isRigidCopyOfD4_of_translate_neg hu

theorem corollary_global_near_integral_infinite_and_periodic_proof
    (hAJ : InputAJ) (hAK : InputAK) (hG : InputG) (hAH : InputAH)
    (X : CountingConfig) (hdens : X.HasDensity (1 / 2 : ℝ))
    (R : ℕ → ℝ) (hRpos : ∀ j, 0 < R j) (hRtop : Tendsto R atTop atTop)
    (hglob : Tendsto
      (fun j => (globalNearIntFailCount (X.toListInBall (R j)) : ℝ) /
        (((X.toListInBall (R j)).length : ℝ) ^ 2))
      atTop (nhds 0)) :
    (∀ a : ℝ, 0 < a →
      Tendsto (fun j => ENNReal.ofReal (finiteEnergy a (X.toListInBall (R j))))
        atTop (nhds (X.gaussianEnergy a)) →
      ENNReal.ofReal (energyD4 a) ≤ X.gaussianEnergy a) ∧
    (∀ ν : Measure ℝ, IsFiniteBenchmarkMixture ν →
      Tendsto (fun j => mixtureEnergy ν (X.toListInBall (R j)))
        atTop (nhds (configMixtureEnergy ν X)) →
      mixtureEnergyD4 ν ≤ configMixtureEnergy ν X) ∧
    (X.IsPeriodic →
      ((∃ a : ℝ, 0 < a ∧
          Tendsto (fun j => finiteEnergy a (X.toListInBall (R j))) atTop (nhds (energyD4 a))) ∨
       (∃ ν : Measure ℝ, IsFiniteBenchmarkMixture ν ∧
          Tendsto (fun j => mixtureEnergy ν (X.toListInBall (R j))) atTop (nhds (mixtureEnergyD4 ν)))) →
      X.IsRigidCopyOfD4) := by
  refine corollary_block_offsets_infinite_and_periodic_proof hAJ hAK hG hAH X hdens R hRpos hRtop
    (fun _ => Unit) (fun _ _ => ()) (fun _ _ _ => 0) ?_ ?_
  · intro L _
    have h0 : ∀ j, (blockBoundarySiteCount (X.toListInBall (R j)) (fun _ => ()) L : ℝ) /
        ((X.toListInBall (R j)).length : ℝ) = 0 := by
      intro j; unfold blockBoundarySiteCount; simp
    simp only [h0]
    exact tendsto_const_nhds
  · refine hglob.congr fun j => ?_
    unfold globalNearIntFailCount blockOffsetFailCount
    simp

end LocalSqDist
