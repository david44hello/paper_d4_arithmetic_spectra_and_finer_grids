-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IntegralSquaredDist.Sec2Integrality
public import IntegralSquaredDist.Sec3Roots
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# Section 3 (Part B): Clique Counting, Grid Alternative, and Proof of Theorem 1

Combines Section 2 (`exact_integrality_proof`) and Section 3 Part A
(`lattice_P4_or_unit_simplices`) with lattice span/covolume bounds, simplex double-counting,
deformed dual checkerboard density/neighbor bounds, `InputAH`, and `InputAJ` to prove:
- `grid_or_many_unit_pairs_proof`
- `theorem_1_homeomorphism_proof`
-/

namespace IntegralSquaredDist

open Filter MeasureTheory Topology
open scoped ENNReal RealInnerProductSpace

/-! ## Basic helpers on `CountingConfig`, `ofSet`, and ball volumes -/

private lemma CountingConfig_ext {X₁ X₂ : CountingConfig} (h : ∀ x, X₁.mult x = X₂.mult x) :
    X₁ = X₂ := by
  rcases X₁ with ⟨m₁, lf₁⟩
  rcases X₂ with ⟨m₂, lf₂⟩
  have hm : m₁ = m₂ := funext h
  subst hm
  rfl

private lemma ofSet_mult_of_mem {Y : Set E4} {hY : IsLocallyFiniteSet Y} {x : E4} (hx : x ∈ Y) :
    (CountingConfig.ofSet Y hY).mult x = 1 := by
  simp [CountingConfig.ofSet, hx]

private lemma ofSet_mult_of_notMem {Y : Set E4} {hY : IsLocallyFiniteSet Y} {x : E4} (hx : x ∉ Y) :
    (CountingConfig.ofSet Y hY).mult x = 0 := by
  simp [CountingConfig.ofSet, hx]

private lemma ofSet_mult_ne_zero_iff {Y : Set E4} {hY : IsLocallyFiniteSet Y} {x : E4} :
    (CountingConfig.ofSet Y hY).mult x ≠ 0 ↔ x ∈ Y := by
  by_cases hx : x ∈ Y
  · simp [ofSet_mult_of_mem hx, hx]
  · simp [ofSet_mult_of_notMem hx, hx]

private lemma ofSet_countInBall (Y : Set E4) (hY : IsLocallyFiniteSet Y) (R : ℝ) :
    (CountingConfig.ofSet Y hY).countInBall R =
      ((CountingConfig.ofSet Y hY).locallyFinite R).toFinset.card := by
  unfold CountingConfig.countInBall
  have h1 : ∀ x ∈ ((CountingConfig.ofSet Y hY).locallyFinite R).toFinset,
      (CountingConfig.ofSet Y hY).mult x = 1 := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    exact ofSet_mult_of_mem (ofSet_mult_ne_zero_iff.mp hx.2)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

private lemma ofSet_countInClosedBall (Y : Set E4) (hY : IsLocallyFiniteSet Y) (c : E4) (r : ℝ) :
    (CountingConfig.ofSet Y hY).countInClosedBall c r =
      ((CountingConfig.ofSet Y hY).finite_closedBall c r).toFinset.card := by
  unfold CountingConfig.countInClosedBall
  have h1 : ∀ x ∈ ((CountingConfig.ofSet Y hY).finite_closedBall c r).toFinset,
      (CountingConfig.ofSet Y hY).mult x = 1 := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    exact ofSet_mult_of_mem (ofSet_mult_ne_zero_iff.mp hx.2)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

private lemma nonempty_of_hasDensity_pos {Y : Set E4} {hY : IsLocallyFiniteSet Y} {ρ : ℝ}
    (hρ : 0 < ρ) (hdens : (CountingConfig.ofSet Y hY).HasDensity ρ) : Y.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hzero : ∀ R : ℝ, ((CountingConfig.ofSet Y hY).countInBall R : ℝ) /
      volume.real (Metric.ball (0 : E4) R) = 0 := by
    intro R
    have hcard : (CountingConfig.ofSet Y hY).countInBall R = 0 := by
      rw [ofSet_countInBall, Finset.card_eq_zero]
      ext x
      simp [ofSet_mult_ne_zero_iff, hempty]
    simp [hcard]
  have ht0 : Tendsto (fun R : ℝ => ((CountingConfig.ofSet Y hY).countInBall R : ℝ) /
      volume.real (Metric.ball (0 : E4) R)) atTop (nhds (0 : ℝ)) := by
    simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (nhds 0))
  have heq : ρ = 0 := tendsto_nhds_unique hdens ht0
  linarith

private lemma volume_ball_E4_pos {R : ℝ} (hR : 0 < R) :
    0 < volume.real (Metric.ball (0 : E4) R) := by
  rw [volume_ball_E4 R hR.le]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma tendsto_volume_ball_add_div (c : ℝ) :
    Tendsto (fun R : ℝ => volume.real (Metric.ball (0 : E4) (R + c)) /
      volume.real (Metric.ball (0 : E4) R)) atTop (nhds 1) := by
  have h1 : Tendsto (fun R : ℝ => (1 + c * R⁻¹) ^ 4) atTop (nhds ((1 + c * 0) ^ 4)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).pow 4
  have h1' : Tendsto (fun R : ℝ => (1 + c * R⁻¹) ^ 4) atTop (nhds 1) := by
    simpa using h1
  refine h1'.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-c))] with R hR
  have hR_pos : 0 < R := lt_of_le_of_lt (le_max_left 0 (-c)) hR
  have hRc_pos : 0 < R + c := by
    have : -c < R := lt_of_le_of_lt (le_max_right 0 (-c)) hR
    linarith
  rw [volume_ball_E4 (R + c) hRc_pos.le, volume_ball_E4 R hR_pos.le]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hR0 : R ≠ 0 := hR_pos.ne'
  field_simp

private lemma tendsto_preimage_ball_add_div_ball (F : E4 ≃ₜ E4)
    (hFvol : Tendsto (fun R : ℝ => volume.real (F ⁻¹' Metric.ball (0 : E4) R) /
      volume.real (Metric.ball (0 : E4) R)) atTop (nhds 1)) (c : ℝ) :
    Tendsto (fun R : ℝ => volume.real (F ⁻¹' Metric.ball (0 : E4) (R + c)) /
      volume.real (Metric.ball (0 : E4) R)) atTop (nhds 1) := by
  have hcomp : Tendsto (fun R : ℝ => volume.real (F ⁻¹' Metric.ball (0 : E4) (R + c)) /
      volume.real (Metric.ball (0 : E4) (R + c))) atTop (nhds 1) :=
    hFvol.comp (tendsto_atTop_add_const_right atTop c tendsto_id)
  have hprod : Tendsto (fun R : ℝ =>
      (volume.real (F ⁻¹' Metric.ball (0 : E4) (R + c)) /
        volume.real (Metric.ball (0 : E4) (R + c))) *
      (volume.real (Metric.ball (0 : E4) (R + c)) /
        volume.real (Metric.ball (0 : E4) R))) atTop (nhds (1 * 1)) :=
    hcomp.mul (tendsto_volume_ball_add_div c)
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-c))] with R hR
  have hR_pos : 0 < R := lt_of_le_of_lt (le_max_left 0 (-c)) hR
  have hRc_pos : 0 < R + c := by
    have : -c < R := lt_of_le_of_lt (le_max_right 0 (-c)) hR
    linarith
  have hvolRc : volume.real (Metric.ball (0 : E4) (R + c)) ≠ 0 :=
    (volume_ball_E4_pos hRc_pos).ne'
  have hvolR : volume.real (Metric.ball (0 : E4) R) ≠ 0 :=
    (volume_ball_E4_pos hR_pos).ne'
  field_simp

private lemma preimage_ball_subset_closedBall (F : E4 ≃ₜ E4) {ε : ℝ} (hε : ε < 1)
    (hFlip_lo : ∀ p q : E4, (1 - ε) * ‖p - q‖ ≤ ‖F p - F q‖) (R : ℝ) :
    F ⁻¹' Metric.ball (0 : E4) R ⊆
      Metric.closedBall (0 : E4) ((max R 0 + ‖F 0‖) / (1 - ε)) := by
  have h1e : 0 < 1 - ε := by linarith
  intro x hx
  rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hx
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ h1e, mul_comm]
  have hlip := hFlip_lo x 0
  rw [sub_zero] at hlip
  have htri : ‖F x - F 0‖ ≤ ‖F x‖ + ‖F 0‖ := norm_sub_le (F x) (F 0)
  have hR : ‖F x‖ ≤ max R 0 := le_trans hx.le (le_max_left R 0)
  linarith

private lemma volume_preimage_ball_ne_top (F : E4 ≃ₜ E4) {ε : ℝ} (hε : ε < 1)
    (hFlip_lo : ∀ p q : E4, (1 - ε) * ‖p - q‖ ≤ ‖F p - F q‖) (R : ℝ) :
    volume (F ⁻¹' Metric.ball (0 : E4) R) ≠ ⊤ :=
  (Metric.isBounded_closedBall.subset
    (preimage_ball_subset_closedBall F hε hFlip_lo R)).measure_lt_top.ne

/-! ## `ZSpan` fundamental domain volume inequalities -/

private lemma zspan_norm_le {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E4)
    {z : E4} (hz : z ∈ ZSpan.fundamentalDomain b) :
    ‖z‖ ≤ ∑ i : ι, ‖b i‖ := by
  rw [← ZSpan.fract_eq_self.mpr hz]
  exact ZSpan.norm_fract_le b z

private lemma zspan_card_mul_vol_le {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E4)
    (p₀ : E4) (T : Finset E4) (hT : ∀ x ∈ T, x ∈ Submodule.span ℤ (Set.range b))
    (U_set : Set E4) (hU_fin : volume U_set ≠ ⊤)
    (hsub : ∀ x ∈ T, ∀ z ∈ ZSpan.fundamentalDomain b, x + p₀ + z ∈ U_set) :
    (T.card : ℝ) * volume.real (ZSpan.fundamentalDomain b) ≤ volume.real U_set := by
  let D : Set E4 := ZSpan.fundamentalDomain b
  let cell : E4 → Set E4 := fun x => (fun w : E4 => -(x + p₀) + w) ⁻¹' D
  have hcell_vol : ∀ x : E4, volume.real (cell x) = volume.real D := by
    intro x
    simp only [cell, measureReal_def, measure_preimage_add]
  have hcell_fin : ∀ x ∈ T, volume (cell x) ≠ ⊤ := by
    intro x _
    dsimp only [cell]
    rw [measure_preimage_add]
    exact (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  have hcell_meas : ∀ x ∈ T, MeasurableSet (cell x) := by
    intro x _
    exact (ZSpan.fundamentalDomain_measurableSet b).preimage
      (continuous_const.add continuous_id).measurable
  have hdisj : Set.PairwiseDisjoint (↑T : Set E4) cell := by
    intro x₁ hx₁ x₂ hx₂ hne
    refine Set.disjoint_left.mpr fun w hw₁ hw₂ => ?_
    have hz₁ : -(x₁ + p₀) + w ∈ D := hw₁
    have hz₂ : -(x₂ + p₀) + w ∈ D := hw₂
    have heq₁ : x₁ + (-(x₁ + p₀) + w) = w - p₀ := by abel
    have heq₂ : x₂ + (-(x₂ + p₀) + w) = w - p₀ := by abel
    have hfr₁ : ZSpan.fract b (w - p₀) = -(x₁ + p₀) + w := by
      rw [← heq₁, ZSpan.fract_zSpan_add b _ (hT x₁ (Finset.mem_coe.mp hx₁)),
        ZSpan.fract_eq_self.mpr hz₁]
    have hfr₂ : ZSpan.fract b (w - p₀) = -(x₂ + p₀) + w := by
      rw [← heq₂, ZSpan.fract_zSpan_add b _ (hT x₂ (Finset.mem_coe.mp hx₂)),
        ZSpan.fract_eq_self.mpr hz₂]
    have hzeq : -(x₁ + p₀) + w = -(x₂ + p₀) + w := hfr₁.symm.trans hfr₂
    have hxeq : x₁ = x₂ := by
      have h1 : -(x₁ + p₀) = -(x₂ + p₀) := add_right_cancel hzeq
      have h2 : x₁ + p₀ = x₂ + p₀ := neg_inj.mp h1
      exact add_right_cancel h2
    exact hne hxeq
  have hunion_sub : (⋃ x ∈ T, cell x) ⊆ U_set := by
    intro w hw
    rcases Set.mem_iUnion₂.mp hw with ⟨x, hxT, hwx⟩
    have hz : -(x + p₀) + w ∈ D := hwx
    have hw_eq : x + p₀ + (-(x + p₀) + w) = w := by abel
    rw [← hw_eq]
    exact hsub x hxT _ hz
  calc
    (T.card : ℝ) * volume.real D
        = ∑ x ∈ T, volume.real (cell x) := by
          simp_rw [hcell_vol, Finset.sum_const, nsmul_eq_mul]
    _ = volume.real (⋃ x ∈ T, cell x) :=
          (measureReal_biUnion_finset hdisj hcell_meas hcell_fin).symm
    _ ≤ volume.real U_set := measureReal_mono hunion_sub hU_fin

private lemma zspan_vol_le_card_mul_vol {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E4)
    (p₀ : E4) (T : Finset E4) (W_set : Set E4)
    (hcov : ∀ w ∈ W_set, (ZSpan.floor b (w - p₀) : E4) ∈ T) :
    volume.real W_set ≤ (T.card : ℝ) * volume.real (ZSpan.fundamentalDomain b) := by
  let D : Set E4 := ZSpan.fundamentalDomain b
  let cell : E4 → Set E4 := fun x => (fun w : E4 => -(x + p₀) + w) ⁻¹' D
  have hsub : W_set ⊆ ⋃ x ∈ T, cell x := by
    intro w hw
    refine Set.mem_iUnion₂.mpr ⟨(ZSpan.floor b (w - p₀) : E4), hcov w hw, ?_⟩
    show -((ZSpan.floor b (w - p₀) : E4) + p₀) + w ∈ D
    have heq : -((ZSpan.floor b (w - p₀) : E4) + p₀) + w = ZSpan.fract b (w - p₀) := by
      rw [ZSpan.fract_apply]
      abel
    rw [heq]
    exact ZSpan.fract_mem_fundamentalDomain b (w - p₀)
  have hD_fin : volume D ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  have hcell_eq : ∀ x : E4, volume (cell x) = volume D := fun x =>
    measure_preimage_add volume (-(x + p₀)) D
  have hle : volume W_set ≤ ∑ x ∈ T, volume (cell x) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le T cell)
  have hsum_eq : (∑ x ∈ T, volume (cell x)) = (T.card : ℝ≥0∞) * volume D := by
    simp_rw [hcell_eq, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq] at hle
  have hprod_ne_top : (T.card : ℝ≥0∞) * volume D ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top T.card) hD_fin
  have hreal := ENNReal.toReal_mono hprod_ne_top hle
  simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast] using hreal

/-! ## Part 1: Full discrete lattice construction and covolume bound `≤ 2` -/

private lemma span_R_eq_top_of_density_half
    (Y' : Set E4) (hY' : IsLocallyFiniteSet Y')
    (hdens' : (CountingConfig.ofSet Y' hY').HasDensity (1 / 2))
    (hsep : ∀ x ∈ Y', ∀ y ∈ Y', x ≠ y → 1 ≤ ‖x - y‖) :
    Submodule.span ℝ Y' = ⊤ := by
  by_contra hne_top
  let W : Submodule ℝ E4 := Submodule.span ℝ Y'
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have hW_orth : Wᗮ ≠ ⊥ := fun h => hne_top (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_orth
  let e : E4 := (‖v₀‖⁻¹ : ℝ) • v₀
  have he_orth : e ∈ Wᗮ := Wᗮ.smul_mem _ hv₀_mem
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
  have horth_s : Orthonormal ℝ (({0} : Set (Fin 4)).domRestrict (fun _ : Fin 4 => e)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.mem_singleton_iff] at hi hj
    subst hi; subst hj
    simp [real_inner_self_eq_norm_sq, he_norm]
  obtain ⟨b, hb⟩ := horth_s.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ E4 = Fintype.card (Fin 4))
  have hb0 : b 0 = e := hb 0 (Set.mem_singleton 0)
  let g : E4 → (Fin 4 → ℝ) := (@WithLp.ofLp 2 (Fin 4 → ℝ)) ∘ b.repr
  have hg_mp : MeasurePreserving g volume volume :=
    (PiLp.volume_preserving_ofLp (Fin 4)).comp b.measurePreserving_repr
  let c₀ : ℝ := Real.pi ^ 2 * (1 / 2 : ℝ) ^ 4 / 2
  have hc₀_pos : 0 < c₀ := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hbound : ∀ R : ℝ, 0 < R →
      (((CountingConfig.ofSet Y' hY').countInBall R : ℝ) /
        volume.real (Metric.ball (0 : E4) R)) * c₀ ≤
      (8 * (R + 1) ^ 3) / volume.real (Metric.ball (0 : E4) R) := by
    intro R hR
    let S : Finset E4 := ((CountingConfig.ofSet Y' hY').locallyFinite R).toFinset
    let lo : Fin 4 → ℝ := fun i => if i = 0 then -(1 / 2) else -(R + 1)
    let hi : Fin 4 → ℝ := fun i => if i = 0 then 1 / 2 else R + 1
    have hlohi : lo ≤ hi := by
      intro i
      by_cases h : i = 0 <;> simp [lo, hi, h] <;> linarith
    have hbox_vol : volume.real (g ⁻¹' Set.Icc lo hi) = 8 * (R + 1) ^ 3 := by
      rw [hg_mp.measureReal_preimage measurableSet_Icc.nullMeasurableSet,
        measureReal_def, Real.volume_Icc_pi_toReal hlohi, Fin.prod_univ_four]
      simp [lo, hi]
      ring
    have hbox_fin : volume (g ⁻¹' Set.Icc lo hi) ≠ ⊤ := by
      rw [hg_mp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
      exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
    have hdisj : Set.PairwiseDisjoint (↑S : Set E4) (fun x => Metric.ball x (1 / 2)) := by
      intro x₁ hx₁ x₂ hx₂ hne
      refine Set.disjoint_left.mpr fun z hz₁ hz₂ => ?_
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hx₁ hx₂
      have hx₁Y : x₁ ∈ Y' := ofSet_mult_ne_zero_iff.mp hx₁.2
      have hx₂Y : x₂ ∈ Y' := ofSet_mult_ne_zero_iff.mp hx₂.2
      have h1 : 1 ≤ ‖x₁ - x₂‖ := hsep x₁ hx₁Y x₂ hx₂Y hne
      rw [Metric.mem_ball, dist_eq_norm] at hz₁ hz₂
      have htri : ‖x₁ - x₂‖ ≤ ‖z - x₁‖ + ‖z - x₂‖ := by
        have heq : x₁ - x₂ = -(z - x₁) + (z - x₂) := by abel
        rw [heq]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      linarith
    have hsub : (⋃ x ∈ S, Metric.ball x (1 / 2)) ⊆ g ⁻¹' Set.Icc lo hi := by
      intro z hz
      rcases Set.mem_iUnion₂.mp hz with ⟨x, hxS, hzx⟩
      rw [Set.Finite.mem_toFinset] at hxS
      have hxB : ‖x‖ < R := by
        have h1 := Metric.mem_ball.mp hxS.1
        rwa [dist_zero_right] at h1
      have hxY : x ∈ Y' := ofSet_mult_ne_zero_iff.mp hxS.2
      rw [Metric.mem_ball, dist_eq_norm] at hzx
      have hcoord : ∀ i : Fin 4, lo i ≤ b.repr z i ∧ b.repr z i ≤ hi i := by
        intro i
        by_cases hi0 : i = 0
        · subst hi0
          rw [b.repr_apply_apply, hb0]
          have hex0 : ⟪e, x⟫ = 0 :=
            Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span hxY) he_orth
          have hez : ⟪e, z⟫ = ⟪e, z - x⟫ := by
            have hz_eq : z = (z - x) + x := (sub_add_cancel z x).symm
            nth_rw 1 [hz_eq]
            rw [inner_add_right, hex0, add_zero]
          have habs0 : |⟪e, z⟫| ≤ 1 / 2 := by
            rw [hez]
            calc
              |⟪e, z - x⟫| ≤ ‖e‖ * ‖z - x‖ := abs_real_inner_le_norm e (z - x)
              _ = ‖z - x‖ := by rw [he_norm, one_mul]
              _ ≤ 1 / 2 := hzx.le
          simp only [lo, hi, ↓reduceIte]
          exact abs_le.mp habs0
        · have habsi : |b.repr z i| ≤ R + 1 := by
            have h1 : |b.repr z i| ≤ ‖b.repr z‖ := by
              simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (b.repr z) i
            rw [b.repr.norm_map] at h1
            have h2 : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
              have hz_eq : z = (z - x) + x := (sub_add_cancel z x).symm
              nth_rw 1 [hz_eq]
              exact norm_add_le (z - x) x
            linarith [hzx.le, hxB.le]
          simp only [lo, hi, hi0, ↓reduceIte]
          exact abs_le.mp habsi
      show lo ≤ g z ∧ g z ≤ hi
      exact ⟨fun i => (hcoord i).1, fun i => (hcoord i).2⟩
    have hball_vol : ∀ x : E4, volume.real (Metric.ball x (1 / 2)) = c₀ := by
      intro x
      rw [measureReal_def, Measure.addHaar_ball_center volume x (1 / 2), ← measureReal_def,
        volume_ball_E4 (1 / 2) (by norm_num)]
    have hvol_le : (S.card : ℝ) * c₀ ≤ 8 * (R + 1) ^ 3 := by
      calc
        (S.card : ℝ) * c₀ = ∑ x ∈ S, volume.real (Metric.ball x (1 / 2)) := by
          simp_rw [hball_vol, Finset.sum_const, nsmul_eq_mul]
        _ = volume.real (⋃ x ∈ S, Metric.ball x (1 / 2)) :=
          (measureReal_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)
            (fun _ _ => Metric.isBounded_ball.measure_lt_top.ne)).symm
        _ ≤ volume.real (g ⁻¹' Set.Icc lo hi) := measureReal_mono hsub hbox_fin
        _ = 8 * (R + 1) ^ 3 := hbox_vol
    have hdiv := div_le_div_of_nonneg_right hvol_le (volume_ball_E4_pos hR).le
    rwa [← ofSet_countInBall Y' hY' R, mul_div_right_comm] at hdiv
  have hrhs : Tendsto (fun R : ℝ => (8 * (R + 1) ^ 3) / volume.real (Metric.ball (0 : E4) R))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun R : ℝ => (16 / Real.pi ^ 2) * ((1 + R⁻¹) ^ 3 * R⁻¹))
        atTop (nhds ((16 / Real.pi ^ 2) * ((1 + (0 : ℝ)) ^ 3 * 0))) :=
      tendsto_const_nhds.mul
        (((tendsto_const_nhds.add tendsto_inv_atTop_zero).pow 3).mul tendsto_inv_atTop_zero)
    have h0' : Tendsto (fun R : ℝ => (16 / Real.pi ^ 2) * ((1 + R⁻¹) ^ 3 * R⁻¹))
        atTop (nhds 0) := by
      simpa using h0
    refine h0'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [volume_ball_E4 R hR.le]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hR0 : R ≠ 0 := hR.ne'
    field_simp
    ring
  have hle_lim : (1 / 2 : ℝ) * c₀ ≤ 0 :=
    le_of_tendsto_of_tendsto (hdens'.mul_const c₀) hrhs
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR using hbound R hR)
  linarith

private theorem construct_lattice_of_cond1
    (Y : Set E4) (hY : IsLocallyFiniteSet Y)
    (hdens : (CountingConfig.ofSet Y hY).HasDensity (1 / 2))
    (hcond : SatisfiesCond1Set Y) :
    ∃ (p₀ : E4), p₀ ∈ Y ∧
      ∃ (Λ : Submodule ℤ E4) (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ),
        (fun y => y - p₀) '' Y ⊆ (Λ : Set E4) ∧
        ZLattice.covolume Λ ≤ 2 ∧
        (∀ v ∈ Λ, ∃ n : ℕ, ‖v‖ ^ 2 = (n : ℝ)) ∧
        (∀ u ∈ Λ, ∀ v ∈ Λ, ∃ z : ℤ, 2 * ⟪u, v⟫ = (z : ℝ)) := by
  obtain ⟨p₀, hp₀⟩ := nonempty_of_hasDensity_pos (by norm_num : (0 : ℝ) < 1 / 2) hdens
  let Y' : Set E4 := (fun y => y - p₀) '' Y
  have hY' : IsLocallyFiniteSet Y' := by
    intro R
    refine ((hY (R + ‖p₀‖)).image (fun y => y - p₀)).subset ?_
    rintro x ⟨⟨p, hpY, rfl⟩, hxB⟩
    refine ⟨p, ⟨hpY, ?_⟩, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hxB ⊢
    have htri : ‖p‖ ≤ ‖p - p₀‖ + ‖p₀‖ := by
      have hp_eq : p = (p - p₀) + p₀ := (sub_add_cancel p p₀).symm
      nth_rw 1 [hp_eq]
      exact norm_add_le (p - p₀) p₀
    linarith
  have hcfg_eq : CountingConfig.ofSet Y' hY' = (CountingConfig.ofSet Y hY).translate (-p₀) := by
    refine CountingConfig_ext fun x => ?_
    have hmem_iff : x ∈ Y' ↔ x - (-p₀) ∈ Y := by
      simp only [Y', Set.mem_image, sub_neg_eq_add]
      exact ⟨fun ⟨p, hp, hpx⟩ => by rwa [← hpx, sub_add_cancel],
        fun h => ⟨x + p₀, h, add_sub_cancel_right x p₀⟩⟩
    change (CountingConfig.ofSet Y' hY').mult x = (CountingConfig.ofSet Y hY).mult (x - (-p₀))
    by_cases hx : x ∈ Y'
    · rw [ofSet_mult_of_mem hx, ofSet_mult_of_mem (hmem_iff.mp hx)]
    · rw [ofSet_mult_of_notMem hx, ofSet_mult_of_notMem (fun h => hx (hmem_iff.mpr h))]
  have hdens' : (CountingConfig.ofSet Y' hY').HasDensity (1 / 2) := by
    rw [hcfg_eq]
    exact density_translate (CountingConfig.ofSet Y hY) (-p₀) (1 / 2) hdens
  have hY'_sep : ∀ x ∈ Y', ∀ y ∈ Y', x ≠ y → 1 ≤ ‖x - y‖ := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    have hpq : p ≠ q := fun h => hne (by rw [h])
    obtain ⟨n, hn1, hsq⟩ := exact_integrality_proof Y hY hdens hcond p hp q hq hpq
    have hsub : (p - p₀) - (q - p₀) = p - q := by abel
    rw [hsub]
    have h1 : (1 : ℝ) ≤ ‖p - q‖ ^ 2 := by
      rw [hsq]
      exact_mod_cast hn1
    nlinarith [norm_nonneg (p - q)]
  have hY'_inner : ∀ x ∈ Y', ∀ y ∈ Y', ∃ z : ℤ, 2 * ⟪x, y⟫ = (z : ℝ) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact doubled_inner_int_of_cond1 Y hY hdens hcond hp₀ p hp q hq
  have hY'_norm : ∀ x ∈ Y', ∃ n : ℕ, ‖x‖ ^ 2 = (n : ℝ) := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hpp₀ : p = p₀
    · subst hpp₀
      exact ⟨0, by simp⟩
    · obtain ⟨n, _, hsq⟩ := exact_integrality_proof Y hY hdens hcond p hp p₀ hp₀ hpp₀
      exact ⟨n, hsq⟩
  have hY'_span : Submodule.span ℝ Y' = ⊤ :=
    span_R_eq_top_of_density_half Y' hY' hdens' hY'_sep
  let Λ : Submodule ℤ E4 := Submodule.span ℤ Y'
  have hinner_int : ∀ u ∈ Λ, ∀ v ∈ Λ, ∃ z : ℤ, 2 * ⟪u, v⟫ = (z : ℝ) := by
    intro u hu v hv
    induction hv using Submodule.span_induction with
    | mem y hy =>
      induction hu using Submodule.span_induction with
      | mem x hx => exact hY'_inner x hx y hy
      | zero => exact ⟨0, by simp⟩
      | add x₁ x₂ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨z₁, hz₁⟩
        rcases ih₂ with ⟨z₂, hz₂⟩
        refine ⟨z₁ + z₂, ?_⟩
        rw [inner_add_left, mul_add, hz₁, hz₂, Int.cast_add]
      | smul n x _ ih =>
        rcases ih with ⟨z, hz⟩
        refine ⟨n * z, ?_⟩
        rw [← Int.cast_smul_eq_zsmul ℝ n x, real_inner_smul_left,
          show 2 * ((n : ℝ) * ⟪x, y⟫) = (n : ℝ) * (2 * ⟪x, y⟫) by ring, hz, Int.cast_mul]
    | zero => exact ⟨0, by simp⟩
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨z₁, hz₁⟩
      rcases ih₂ with ⟨z₂, hz₂⟩
      refine ⟨z₁ + z₂, ?_⟩
      rw [inner_add_right, mul_add, hz₁, hz₂, Int.cast_add]
    | smul n y _ ih =>
      rcases ih with ⟨z, hz⟩
      refine ⟨n * z, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℝ n y, real_inner_smul_right,
        show 2 * ((n : ℝ) * ⟪u, y⟫) = (n : ℝ) * (2 * ⟪u, y⟫) by ring, hz, Int.cast_mul]
  have hnorm_z : ∀ v ∈ Λ, ∃ z : ℤ, ‖v‖ ^ 2 = (z : ℝ) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hY'_norm x hx with ⟨n, hn⟩
      exact ⟨(n : ℤ), by simpa using hn⟩
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy ihx ihy =>
      rcases ihx with ⟨zx, hzx⟩
      rcases ihy with ⟨zy, hzy⟩
      rcases hinner_int x hx y hy with ⟨zxy, hzxy⟩
      refine ⟨zx + zxy + zy, ?_⟩
      rw [norm_add_sq_real, hzx, hzxy, hzy]
      push_cast
      ring
    | smul n x _ ih =>
      rcases ih with ⟨zx, hzx⟩
      refine ⟨n ^ 2 * zx, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℝ n x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hzx]
      push_cast
      ring
  have hnorm_int : ∀ v ∈ Λ, ∃ n : ℕ, ‖v‖ ^ 2 = (n : ℝ) := by
    intro v hv
    rcases hnorm_z v hv with ⟨z, hz⟩
    have hz0 : (0 : ℝ) ≤ (z : ℝ) := by
      rw [← hz]
      exact sq_nonneg ‖v‖
    have hz_nonneg : 0 ≤ z := by exact_mod_cast hz0
    refine ⟨z.toNat, ?_⟩
    rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg hz_nonneg]
  obtain ⟨s, hs_sub, hs_span, hs_lin⟩ := exists_linearIndependent ℝ Y'
  have hs_top : Submodule.span ℝ s = ⊤ := by rw [hs_span, hY'_span]
  haveI : Fintype s := hs_lin.setFinite.fintype
  let φ : E4 →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun u i => 2 * ⟪u, (i : E4)⟫
      map_add' := fun u v => by ext i; simp [inner_add_left, mul_add]
      map_smul' := fun r u => by ext i; simp [real_inner_smul_left]; ring }
  have hφ_inj : Function.Injective φ := by
    intro u₁ u₂ hφ
    have h0 : φ (u₁ - u₂) = 0 := by rw [map_sub, hφ, sub_self]
    have horth : ∀ w ∈ Submodule.span ℝ s, ⟪w, u₁ - u₂⟫ = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        have hx0 : 2 * ⟪u₁ - u₂, x⟫ = 0 := congrFun h0 ⟨x, hx⟩
        rw [real_inner_comm]
        linarith
      | zero => exact inner_zero_left _
      | add x y _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
      | smul r x _ ih => rw [real_inner_smul_left, ih, mul_zero]
    have hself : ⟪u₁ - u₂, u₁ - u₂⟫ = 0 := horth (u₁ - u₂) (hs_top.symm ▸ Submodule.mem_top)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
  let L_std : Submodule ℤ (s → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ s))
  have hφ_maps : ∀ x : Λ, φ x.1 ∈ L_std := by
    intro x
    rw [(Pi.basisFun ℝ s).mem_span_iff_repr_mem ℤ (φ x.1)]
    intro i
    rw [Pi.basisFun_repr]
    obtain ⟨z, hz⟩ := hinner_int x.1 x.2 i.1 (Submodule.subset_span (hs_sub i.2))
    exact ⟨z, by rw [eq_intCast]; exact hz.symm⟩
  let f_emb : Λ → L_std := fun x => ⟨φ x.1, hφ_maps x⟩
  have hf_cont : Continuous f_emb :=
    Continuous.subtype_mk (φ.continuous_of_finiteDimensional.comp continuous_subtype_val) _
  have hf_inj : Function.Injective f_emb := fun x₁ x₂ hf =>
    Subtype.ext (hφ_inj (congrArg Subtype.val hf))
  haveI hdisc : DiscreteTopology Λ := DiscreteTopology.of_continuous_injective hf_cont hf_inj
  haveI hlat : IsZLattice ℝ Λ :=
    ⟨eq_top_iff.mpr (by rw [← hY'_span]; exact Submodule.span_mono Submodule.subset_span)⟩
  haveI : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  haveI : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  let bℤ := Module.Free.chooseBasis ℤ Λ
  let bℝ := bℤ.ofZLatticeBasis ℝ Λ
  have hspan_b : Submodule.span ℤ (Set.range bℝ) = Λ := bℤ.ofZLatticeBasis_span ℝ
  have hcov_eq : ZLattice.covolume Λ = volume.real (ZSpan.fundamentalDomain bℝ) :=
    ZLattice.covolume_eq_measure_fundamentalDomain Λ volume
      (ZLattice.isAddFundamentalDomain bℤ volume)
  let C_b : ℝ := ∑ i, ‖bℝ i‖
  have hcov_bound : ∀ R : ℝ, 0 < R →
      (((CountingConfig.ofSet Y' hY').countInBall R : ℝ) /
        volume.real (Metric.ball (0 : E4) R)) * ZLattice.covolume Λ ≤
      volume.real (Metric.ball (0 : E4) (R + C_b)) /
        volume.real (Metric.ball (0 : E4) R) := by
    intro R hR
    let S_R : Finset E4 := ((CountingConfig.ofSet Y' hY').locallyFinite R).toFinset
    have hSR_mem : ∀ x ∈ S_R, x ∈ Submodule.span ℤ (Set.range bℝ) := by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      rw [hspan_b]
      exact Submodule.subset_span (ofSet_mult_ne_zero_iff.mp hx.2)
    have hSR_sub : ∀ x ∈ S_R, ∀ z ∈ ZSpan.fundamentalDomain bℝ,
        x + 0 + z ∈ Metric.ball (0 : E4) (R + C_b) := by
      intro x hx z hz
      rw [Set.Finite.mem_toFinset] at hx
      have hxB : ‖x‖ < R := by
        have h1 := Metric.mem_ball.mp hx.1
        rwa [dist_zero_right] at h1
      have hz_le : ‖z‖ ≤ C_b := zspan_norm_le bℝ hz
      rw [Metric.mem_ball, dist_zero_right, add_zero]
      have htri : ‖x + z‖ ≤ ‖x‖ + ‖z‖ := norm_add_le x z
      linarith
    have hvol_le := zspan_card_mul_vol_le bℝ 0 S_R hSR_mem (Metric.ball (0 : E4) (R + C_b))
      Metric.isBounded_ball.measure_lt_top.ne hSR_sub
    rw [← hcov_eq, ← ofSet_countInBall Y' hY' R] at hvol_le
    have hdiv := div_le_div_of_nonneg_right hvol_le (volume_ball_E4_pos hR).le
    rwa [mul_div_right_comm] at hdiv
  have hcov_half : (1 / 2 : ℝ) * ZLattice.covolume Λ ≤ 1 :=
    le_of_tendsto_of_tendsto (hdens'.mul_const (ZLattice.covolume Λ))
      (tendsto_volume_ball_add_div C_b)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR using hcov_bound R hR)
  have hcov : ZLattice.covolume Λ ≤ 2 := by linarith
  exact ⟨p₀, hp₀, Λ, hdisc, hlat, Submodule.subset_span, hcov, hnorm_int, hinner_int⟩

/-! ## Part 2: Simplex double-counting and deformed pair density -/

private lemma simplex_double_counting
    {Λ : Submodule ℤ E4} (fam : UnitSimplexFamily Λ) (L : Finset E4) :
    ∃ (T : Fin fam.m → Finset E4) (U_pairs : Finset (E4 × E4)),
      (∀ c lam, lam ∈ T c ↔ ∃ x ∈ L, ∃ a : Fin fam.k, x - fam.Q c a = lam) ∧
      (∀ xy, xy ∈ U_pairs ↔ xy.1 ∈ L ∧ xy.2 ∈ L ∧ ‖xy.1 - xy.2‖ = 1) ∧
      (∑ c : Fin fam.m, (2 : ℝ) * ((fam.k : ℝ) * (L.card : ℝ) - ((T c).card : ℝ))) ≤
        (U_pairs.card : ℝ) := by
  classical
  let T : Fin fam.m → Finset E4 := fun c =>
    (L ×ˢ (Finset.univ : Finset (Fin fam.k))).image (fun xa => xa.1 - fam.Q c xa.2)
  let U_pairs : Finset (E4 × E4) := (L ×ˢ L).filter (fun xy => ‖xy.1 - xy.2‖ = 1)
  have hmem_T : ∀ c lam, lam ∈ T c ↔ ∃ x ∈ L, ∃ a : Fin fam.k, x - fam.Q c a = lam := by
    intro c lam
    simp only [T, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
    exact ⟨fun ⟨x, a, hxL, hxa⟩ => ⟨x, hxL, a, hxa⟩,
      fun ⟨x, hxL, a, hxa⟩ => ⟨x, a, hxL, hxa⟩⟩
  have hmem_U : ∀ xy, xy ∈ U_pairs ↔ xy.1 ∈ L ∧ xy.2 ∈ L ∧ ‖xy.1 - xy.2‖ = 1 := by
    intro xy
    simp only [U_pairs, Finset.mem_filter, Finset.mem_product, and_assoc]
  let A : Fin fam.m → E4 → Finset (Fin fam.k) := fun c lam =>
    Finset.univ.filter (fun a => lam + fam.Q c a ∈ L)
  have hsum_A : ∀ c : Fin fam.m, ∑ lam ∈ T c, (A c lam).card = fam.k * L.card := by
    intro c
    have h1 : (∑ lam ∈ T c, (A c lam).card) =
        ∑ lam ∈ T c, ∑ a : Fin fam.k, (if lam + fam.Q c a ∈ L then (1 : ℕ) else 0) := by
      refine Finset.sum_congr rfl fun lam _ => ?_
      simp [A, Finset.sum_ite]
    rw [h1, Finset.sum_comm]
    have h2 : ∀ a : Fin fam.k,
        (∑ lam ∈ T c, (if lam + fam.Q c a ∈ L then (1 : ℕ) else 0)) = L.card := by
      intro a
      have hfilt : (∑ lam ∈ T c, (if lam + fam.Q c a ∈ L then (1 : ℕ) else 0)) =
          ((T c).filter (fun lam => lam + fam.Q c a ∈ L)).card := by
        simp [Finset.sum_ite]
      rw [hfilt]
      have himg : ((T c).filter (fun lam => lam + fam.Q c a ∈ L)).image
          (fun lam => lam + fam.Q c a) = L := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter]
        refine ⟨fun ⟨_, ⟨_, hxL⟩, hxeq⟩ => hxeq ▸ hxL, fun hxL => ?_⟩
        refine ⟨x - fam.Q c a, ⟨?_, by simpa using hxL⟩, sub_add_cancel x (fam.Q c a)⟩
        rw [hmem_T]
        exact ⟨x, hxL, a, rfl⟩
      have h1_card : ((T c).filter (fun lam => lam + fam.Q c a ∈ L)).card = L.card := by
        calc ((T c).filter (fun lam => lam + fam.Q c a ∈ L)).card
            = (((T c).filter (fun lam => lam + fam.Q c a ∈ L)).image
                (fun lam => lam + fam.Q c a)).card :=
              (Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)).symm
          _ = L.card := congrArg Finset.card himg
      exact h1_card
    simp_rw [h2]
    simp [Finset.sum_const, smul_eq_mul]
  let W_lam : Fin fam.m → E4 → Finset (Fin fam.m × E4 × Fin fam.k × Fin fam.k) := fun c lam =>
    ((A c lam).offDiag).image (fun ab => (c, lam, ab.1, ab.2))
  let W_c : Fin fam.m → Finset (Fin fam.m × E4 × Fin fam.k × Fin fam.k) := fun c =>
    (T c).biUnion (W_lam c)
  let W : Finset (Fin fam.m × E4 × Fin fam.k × Fin fam.k) :=
    (Finset.univ : Finset (Fin fam.m)).biUnion W_c
  have hW_lam_card : ∀ c lam, (W_lam c lam).card = (A c lam).offDiag.card := by
    intro c lam
    exact Finset.card_image_of_injective _ (fun ab₁ ab₂ h => by
      cases ab₁; cases ab₂; cases h; rfl)
  have hW_c_card : ∀ c, (W_c c).card = ∑ lam ∈ T c, (A c lam).offDiag.card := by
    intro c
    have hdisj : (↑(T c) : Set E4).PairwiseDisjoint (W_lam c) := by
      intro lam₁ _ lam₂ _ hne
      refine Finset.disjoint_left.mpr fun q hq₁ hq₂ => ?_
      rcases Finset.mem_image.mp hq₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨_, _, hqeq⟩
      exact hne (Prod.mk.inj (Prod.mk.inj hqeq).2).1.symm
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl (fun lam _ => hW_lam_card c lam)
  have hW_card : W.card = ∑ c : Fin fam.m, ∑ lam ∈ T c, (A c lam).offDiag.card := by
    have hdisj : (↑(Finset.univ : Finset (Fin fam.m)) : Set (Fin fam.m)).PairwiseDisjoint W_c := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun q hq₁ hq₂ => ?_
      rcases Finset.mem_biUnion.mp hq₁ with ⟨lam₁, _, hq₁'⟩
      rcases Finset.mem_biUnion.mp hq₂ with ⟨lam₂, _, hq₂'⟩
      rcases Finset.mem_image.mp hq₁' with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hq₂' with ⟨_, _, hqeq⟩
      exact hne (Prod.mk.inj hqeq).1.symm
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl (fun c _ => hW_c_card c)
  let Φ : Fin fam.m × E4 × Fin fam.k × Fin fam.k → E4 × E4 := fun q =>
    (q.2.1 + fam.Q q.1 q.2.2.1, q.2.1 + fam.Q q.1 q.2.2.2)
  have hΦ_maps : Set.MapsTo Φ (↑W) (↑U_pairs) := by
    intro q hq
    rw [Finset.mem_coe] at hq ⊢
    rcases Finset.mem_biUnion.mp hq with ⟨c, _, hqc⟩
    rcases Finset.mem_biUnion.mp hqc with ⟨lam, _, hqlam⟩
    rcases Finset.mem_image.mp hqlam with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_offDiag] at hab
    have haL : lam + fam.Q c a ∈ L := (Finset.mem_filter.mp hab.1).2
    have hbL : lam + fam.Q c b ∈ L := (Finset.mem_filter.mp hab.2.1).2
    rw [hmem_U]
    refine ⟨haL, hbL, ?_⟩
    have hdiff : (lam + fam.Q c a) - (lam + fam.Q c b) = fam.Q c a - fam.Q c b := by abel
    rw [hdiff]
    exact fam.hQ_unit c a b hab.2.2
  have hΦ_inj : Set.InjOn Φ (↑W) := by
    intro q₁ hq₁ q₂ hq₂ hΦeq
    rw [Finset.mem_coe] at hq₁ hq₂
    rcases Finset.mem_biUnion.mp hq₁ with ⟨c₁, _, hqc₁⟩
    rcases Finset.mem_biUnion.mp hqc₁ with ⟨lam₁, _, hqlam₁⟩
    rcases Finset.mem_image.mp hqlam₁ with ⟨⟨a₁, b₁⟩, hab₁, rfl⟩
    rcases Finset.mem_biUnion.mp hq₂ with ⟨c₂, _, hqc₂⟩
    rcases Finset.mem_biUnion.mp hqc₂ with ⟨lam₂, _, hqlam₂⟩
    rcases Finset.mem_image.mp hqlam₂ with ⟨⟨a₂, b₂⟩, hab₂, rfl⟩
    rw [Finset.mem_offDiag] at hab₁ hab₂
    have heq₁ : lam₁ + fam.Q c₁ a₁ = lam₂ + fam.Q c₂ a₂ := (Prod.mk.inj hΦeq).1
    have heq₂ : lam₁ + fam.Q c₁ b₁ = lam₂ + fam.Q c₂ b₂ := (Prod.mk.inj hΦeq).2
    have hdiff : fam.Q c₁ a₁ - fam.Q c₁ b₁ = fam.Q c₂ a₂ - fam.Q c₂ b₂ := by
      calc
        fam.Q c₁ a₁ - fam.Q c₁ b₁ = (lam₁ + fam.Q c₁ a₁) - (lam₁ + fam.Q c₁ b₁) := by abel
        _ = (lam₂ + fam.Q c₂ a₂) - (lam₂ + fam.Q c₂ b₂) := by rw [heq₁, heq₂]
        _ = fam.Q c₂ a₂ - fam.Q c₂ b₂ := by abel
    obtain ⟨hc, ha, hb⟩ := fam.hQ_diff_inj c₁ c₂ a₁ b₁ a₂ b₂ hab₁.2.2 hab₂.2.2 hdiff
    subst hc; subst ha; subst hb
    have hlam : lam₁ = lam₂ := add_right_cancel heq₁
    subst hlam
    rfl
  have hcard_WU : (W.card : ℝ) ≤ (U_pairs.card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn Φ hΦ_maps hΦ_inj
  have hsum_le : (∑ c : Fin fam.m, (2 : ℝ) * ((fam.k : ℝ) * (L.card : ℝ) - ((T c).card : ℝ))) ≤
      (W.card : ℝ) := by
    rw [hW_card]
    push_cast
    refine Finset.sum_le_sum fun c _ => ?_
    have hterm_le : ∀ lam ∈ T c,
        (2 : ℝ) * (((A c lam).card : ℝ) - 1) ≤ ((A c lam).offDiag.card : ℝ) := by
      intro lam hlam
      rcases (hmem_T c lam).mp hlam with ⟨x, hxL, a, hxa⟩
      have haA : a ∈ A c lam := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
        have hxeq : lam + fam.Q c a = x := by
          rw [← hxa, sub_add_cancel]
        rwa [hxeq]
      have hpos : 1 ≤ (A c lam).card := Finset.card_pos.mpr ⟨a, haA⟩
      rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self (A c lam).card), Nat.cast_mul]
      set n : ℕ := (A c lam).card
      by_cases hn1 : n = 1
      · rw [hn1]
        norm_num
      · have hn2_nat : 2 ≤ n := by omega
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2_nat
        nlinarith
    calc
      (2 : ℝ) * ((fam.k : ℝ) * (L.card : ℝ) - ((T c).card : ℝ))
          = (2 : ℝ) * ((∑ lam ∈ T c, ((A c lam).card : ℝ)) - (∑ _lam ∈ T c, (1 : ℝ))) := by
            rw [← Nat.cast_sum, hsum_A c, Nat.cast_mul]
            simp
      _ = ∑ lam ∈ T c, (2 : ℝ) * (((A c lam).card : ℝ) - 1) := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      _ ≤ ∑ lam ∈ T c, ((A c lam).offDiag.card : ℝ) := Finset.sum_le_sum hterm_le
  exact ⟨T, U_pairs, hmem_T, hmem_U, hsum_le.trans hcard_WU⟩

private lemma movedFrom_injective_props
    {Y : Set E4} (hY_sep : ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → 1 ≤ ‖p - q‖)
    {F : E4 ≃ₜ E4} {ε : ℝ} (_hε0 : 0 ≤ ε) (hε_small : ε ≤ 1 / 40)
    (hFlip : ∀ p q : E4, (1 - ε) * ‖p - q‖ ≤ ‖F p - F q‖ ∧ ‖F p - F q‖ ≤ (1 + ε) * ‖p - q‖)
    {X : CountingConfig} {disp : E4 → E4}
    (hdisp : ∀ p ∈ Y, ‖disp p‖ ≤ ε)
    (hmult : ∀ z : E4, {p ∈ Y | F p + disp p = z}.Finite ∧
      X.mult z = ({p ∈ Y | F p + disp p = z}).ncard) :
    Set.InjOn (fun p => F p + disp p) Y ∧
      (∀ p ∈ Y, X.mult (F p + disp p) = 1) ∧
      (∀ z : E4, X.mult z ≠ 0 ↔ ∃ p ∈ Y, F p + disp p = z) ∧
      (∀ R : ℝ, X.countInBall R = ((X.locallyFinite R).toFinset).card) := by
  let g : E4 → E4 := fun p => F p + disp p
  have hinj : Set.InjOn g Y := by
    intro p hp q hq hg
    by_contra hne
    have h1 : 1 ≤ ‖p - q‖ := hY_sep p hp q hq hne
    have hlo : 1 - ε ≤ ‖F p - F q‖ := by
      have hlip := (hFlip p q).1
      have hmul : (1 - ε) * 1 ≤ (1 - ε) * ‖p - q‖ :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith
    have hdiff_eq : F p - F q = disp q - disp p := by
      have hg' : F p + disp p = F q + disp q := hg
      calc
        F p - F q = (F p + disp p) - F q - disp p := by abel
        _ = (F q + disp q) - F q - disp p := by rw [hg']
        _ = disp q - disp p := by abel
    have hhi : ‖F p - F q‖ ≤ 2 * ε := by
      rw [hdiff_eq]
      have htri := norm_sub_le (disp q) (disp p)
      linarith [hdisp p hp, hdisp q hq]
    linarith
  have hmult_g : ∀ p ∈ Y, X.mult (g p) = 1 := by
    intro p hp
    rw [(hmult (g p)).2]
    have hset : {q ∈ Y | g q = g p} = {p} := by
      ext q
      simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hq, hqq⟩ => hinj hq hp hqq, fun h => by subst h; exact ⟨hp, rfl⟩⟩
    change ({q ∈ Y | g q = g p}).ncard = 1
    rw [hset, Set.ncard_singleton]
  have hmult_ne : ∀ z : E4, X.mult z ≠ 0 ↔ ∃ p ∈ Y, g p = z := by
    intro z
    refine ⟨fun hne => ?_, fun ⟨p, hp, hgp⟩ => ?_⟩
    · rw [(hmult z).2] at hne
      obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero hne
      exact ⟨p, hp.1, hp.2⟩
    · rw [← hgp, hmult_g p hp]
      exact one_ne_zero
  have hcount : ∀ R : ℝ, X.countInBall R = ((X.locallyFinite R).toFinset).card := by
    intro R
    unfold CountingConfig.countInBall
    have h1 : ∀ z ∈ (X.locallyFinite R).toFinset, X.mult z = 1 := by
      intro z hz
      rw [Set.Finite.mem_toFinset] at hz
      rcases (hmult_ne z).mp hz.2 with ⟨p, hp, rfl⟩
      exact hmult_g p hp
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  exact ⟨hinj, hmult_g, hmult_ne, hcount⟩

private theorem deformed_simplex_pair_density
    (Λ : Submodule ℤ E4) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (fam : UnitSimplexFamily Λ)
    (Y : Set E4) (p₀ : E4)
    (hY'_sub : (fun y => y - p₀) '' Y ⊆ (Λ : Set E4))
    (hY_sep : ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → 1 ≤ ‖p - q‖)
    (F : E4 ≃ₜ E4) {ε : ℝ} (hε0 : 0 ≤ ε) (hε_small : ε ≤ 1 / 40)
    (hFlip : ∀ p q : E4, (1 - ε) * ‖p - q‖ ≤ ‖F p - F q‖ ∧ ‖F p - F q‖ ≤ (1 + ε) * ‖p - q‖)
    (hFvol : Tendsto (fun R : ℝ => volume.real (F ⁻¹' Metric.ball (0 : E4) R) /
      volume.real (Metric.ball (0 : E4) R)) atTop (nhds 1))
    (X : CountingConfig) (hXdens : X.HasDensity (1 / 2))
    (hmoved : MovedFrom X Y F ε) :
    ENNReal.ofReal (5 / 4 : ℝ) < X.lowerPairDensityLe (1 + 3 * ε) := by
  classical
  rcases hmoved with ⟨disp, hdisp, hmult⟩
  obtain ⟨hinj_g, hmult_g, hmult_ne, hX_count⟩ :=
    movedFrom_injective_props hY_sep hε0 hε_small hFlip hdisp hmult
  let Y' : Set E4 := (fun y => y - p₀) '' Y
  have hmem_Y' : ∀ x : E4, x ∈ Y' ↔ x + p₀ ∈ Y := by
    intro x
    simp only [Y', Set.mem_image]
    exact ⟨fun ⟨p, hp, hpx⟩ => by rwa [← hpx, sub_add_cancel],
      fun h => ⟨x + p₀, h, add_sub_cancel_right x p₀⟩⟩
  let ψ : E4 → E4 := fun x => F (x + p₀) + disp (x + p₀)
  have hψ_inj : Set.InjOn ψ Y' := by
    intro x₁ hx₁ x₂ hx₂ hψ
    have heq := hinj_g ((hmem_Y' x₁).mp hx₁) ((hmem_Y' x₂).mp hx₂) hψ
    exact add_right_cancel heq
  haveI : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  haveI : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  let bℤ := Module.Free.chooseBasis ℤ Λ
  let bℝ := bℤ.ofZLatticeBasis ℝ Λ
  have hspan_b : Submodule.span ℤ (Set.range bℝ) = Λ := bℤ.ofZLatticeBasis_span ℝ
  have hcov_eq : ZLattice.covolume Λ = volume.real (ZSpan.fundamentalDomain bℝ) :=
    ZLattice.covolume_eq_measure_fundamentalDomain Λ volume
      (ZLattice.isAddFundamentalDomain bℤ volume)
  let C_b : ℝ := ∑ i, ‖bℝ i‖
  let M_Q : ℝ := ∑ c : Fin fam.m, ∑ a : Fin fam.k, ‖fam.Q c a‖
  have hMQ_bound : ∀ (c : Fin fam.m) (a : Fin fam.k), ‖fam.Q c a‖ ≤ M_Q := by
    intro c a
    have h1 : ‖fam.Q c a‖ ≤ ∑ a' : Fin fam.k, ‖fam.Q c a'‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    have h2 : (∑ a' : Fin fam.k, ‖fam.Q c a'‖) ≤ M_Q :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
        (Finset.mem_univ c)
    exact h1.trans h2
  let C_tot : ℝ := ε + (1 + ε) * (C_b + M_Q)
  let φ : ℝ → ℝ := fun R =>
    2 * (fam.m : ℝ) * ((fam.k : ℝ) -
      (volume.real (F ⁻¹' Metric.ball (0 : E4) (R + C_tot)) /
        volume.real (Metric.ball (0 : E4) R)) /
      (fam.Vstar * ((X.countInBall R : ℝ) / volume.real (Metric.ball (0 : E4) R))))
  let L_lim : ℝ := 2 * (fam.m : ℝ) * ((fam.k : ℝ) - 2 / fam.Vstar)
  have hφ_tendsto : Tendsto φ atTop (nhds L_lim) := by
    have hnum := tendsto_preimage_ball_add_div_ball F hFvol C_tot
    have hden : Tendsto (fun R : ℝ =>
        fam.Vstar * ((X.countInBall R : ℝ) / volume.real (Metric.ball (0 : E4) R)))
        atTop (nhds (fam.Vstar * (1 / 2))) :=
      tendsto_const_nhds.mul hXdens
    have hden_ne : fam.Vstar * (1 / 2 : ℝ) ≠ 0 := by
      have hpos := fam.hVstar_pos
      linarith
    have hquot := hnum.div hden hden_ne
    have hfull : Tendsto φ atTop
        (nhds (2 * (fam.m : ℝ) * ((fam.k : ℝ) - 1 / (fam.Vstar * (1 / 2))))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hquot)
    have hL_eq : 2 * (fam.m : ℝ) * ((fam.k : ℝ) - 1 / (fam.Vstar * (1 / 2))) = L_lim := by
      dsimp only [L_lim]
      have hVs : fam.Vstar ≠ 0 := fam.hVstar_pos.ne'
      field_simp
    rwa [hL_eq] at hfull
  let μ₀ : ℝ := ((5 / 4 : ℝ) + L_lim) / 2
  have hbound_L : (5 / 4 : ℝ) < L_lim := fam.hbound
  have hμ₀_gt : (5 / 4 : ℝ) < μ₀ := by dsimp only [μ₀]; linarith
  have hμ₀_lt : μ₀ < L_lim := by dsimp only [μ₀]; linarith
  have hμ₀_pos : 0 < μ₀ := by linarith
  have hev_φ : ∀ᶠ R in atTop, μ₀ < φ R := (tendsto_order.1 hφ_tendsto).1 μ₀ hμ₀_lt
  have hev_dens : ∀ᶠ R in atTop,
      (1 / 4 : ℝ) < (X.countInBall R : ℝ) / volume.real (Metric.ball (0 : E4) R) :=
    (tendsto_order.1 hXdens).1 (1 / 4) (by norm_num)
  have hev_bound : ∀ᶠ R in atTop,
      ENNReal.ofReal μ₀ ≤
        ENNReal.ofReal ((X.orderedPairCountLe R (1 + 3 * ε) : ℝ) / (X.countInBall R : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_dens, hev_φ] with R hR_pos hX_q hφ_R
    let S_R : Finset E4 := (X.locallyFinite R).toFinset
    have hLR_fin : {x ∈ Y' | ψ x ∈ Metric.ball (0 : E4) R}.Finite := by
      refine Set.Finite.of_finite_image (f := ψ) ?_ ?_
      · refine (X.locallyFinite R).subset ?_
        rintro _ ⟨x, ⟨hxY', hxB⟩, rfl⟩
        exact ⟨hxB, by rw [hmult_g (x + p₀) ((hmem_Y' x).mp hxY')]; exact one_ne_zero⟩
      · intro x₁ hx₁ x₂ hx₂ hψeq
        exact hψ_inj hx₁.1 hx₂.1 hψeq
    let L_R : Finset E4 := hLR_fin.toFinset
    have hLR_img : L_R.image ψ = S_R := by
      ext z
      simp only [L_R, S_R, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_sep_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, ⟨hxY', hxB⟩, rfl⟩
        exact ⟨hxB, by rw [hmult_g (x + p₀) ((hmem_Y' x).mp hxY')]; exact one_ne_zero⟩
      · rintro ⟨hzB, hzM⟩
        obtain ⟨p, hpY, hgp⟩ := (hmult_ne z).mp hzM
        have hp_eq : (p - p₀) + p₀ = p := sub_add_cancel p p₀
        refine ⟨p - p₀, ⟨⟨p, hpY, rfl⟩, ?_⟩, ?_⟩
        · simpa only [ψ, hp_eq, hgp] using hzB
        · simpa only [ψ, hp_eq] using hgp
    have hψ_inj_LR : Set.InjOn ψ (↑L_R) := by
      intro x₁ hx₁ x₂ hx₂ hψeq
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hx₁ hx₂
      exact hψ_inj hx₁.1 hx₂.1 hψeq
    have hLR_card : L_R.card = X.countInBall R := by
      rw [hX_count R]
      change L_R.card = S_R.card
      rw [← hLR_img, Finset.card_image_of_injOn hψ_inj_LR]
    obtain ⟨T_R, U_pairs, hmem_T, hmem_U, hdouble⟩ := simplex_double_counting fam L_R
    have hUP_le : U_pairs.card ≤ X.orderedPairCountLe R (1 + 3 * ε) := by
      have hSR_mult : ∀ z ∈ S_R, X.mult z = 1 := by
        intro z hz
        rw [Set.Finite.mem_toFinset] at hz
        rcases (hmult_ne z).mp hz.2 with ⟨p, hp, rfl⟩
        exact hmult_g p hp
      have hOP_eq : X.orderedPairCountLe R (1 + 3 * ε) =
          ((S_R ×ˢ S_R).filter (fun zz => ‖zz.1 - zz.2‖ ≤ 1 + 3 * ε ∧ zz.1 ≠ zz.2)).card := by
        unfold CountingConfig.orderedPairCountLe
        dsimp only
        have hsum1 : (∑ z₁ ∈ S_R, ∑ z₂ ∈ S_R,
            if ‖z₁ - z₂‖ ≤ 1 + 3 * ε then
              (if z₁ = z₂ then X.mult z₁ * (X.mult z₁ - 1) else X.mult z₁ * X.mult z₂)
            else 0) =
            ∑ z₁ ∈ S_R, ∑ z₂ ∈ S_R,
              if (‖z₁ - z₂‖ ≤ 1 + 3 * ε ∧ z₁ ≠ z₂) then 1 else 0 := by
          refine Finset.sum_congr rfl fun z₁ hz₁ => Finset.sum_congr rfl fun z₂ hz₂ => ?_
          rw [hSR_mult z₁ hz₁, hSR_mult z₂ hz₂]
          by_cases hle : ‖z₁ - z₂‖ ≤ 1 + 3 * ε <;> by_cases heq : z₁ = z₂ <;> simp [hle, heq]
        rw [hsum1, ← Finset.sum_product']
        simp [Finset.sum_ite]
      rw [hOP_eq]
      refine Finset.card_le_card_of_injOn (fun xy : E4 × E4 => (ψ xy.1, ψ xy.2)) ?_ ?_
      · intro xy hxy
        rw [Finset.mem_coe] at hxy ⊢
        obtain ⟨hxL, hyL, hnorm1⟩ := (hmem_U xy).mp hxy
        have hψxS : ψ xy.1 ∈ S_R := by
          rw [← hLR_img]
          exact Finset.mem_image_of_mem ψ hxL
        have hψyS : ψ xy.2 ∈ S_R := by
          rw [← hLR_img]
          exact Finset.mem_image_of_mem ψ hyL
        have hxy_ne : xy.1 ≠ xy.2 := by
          intro h
          rw [h, sub_self, norm_zero] at hnorm1
          norm_num at hnorm1
        have hψ_ne : ψ xy.1 ≠ ψ xy.2 := fun h => hxy_ne (hψ_inj_LR hxL hyL h)
        have hxY : xy.1 + p₀ ∈ Y := (hmem_Y' xy.1).mp ((Set.Finite.mem_toFinset hLR_fin).mp hxL).1
        have hyY : xy.2 + p₀ ∈ Y := (hmem_Y' xy.2).mp ((Set.Finite.mem_toFinset hLR_fin).mp hyL).1
        have hdist_le : ‖ψ xy.1 - ψ xy.2‖ ≤ 1 + 3 * ε := by
          have hdecomp : ψ xy.1 - ψ xy.2 =
              (F (xy.1 + p₀) - F (xy.2 + p₀)) + (disp (xy.1 + p₀) - disp (xy.2 + p₀)) := by
            dsimp only [ψ]
            abel
          rw [hdecomp]
          have h1 := norm_add_le (F (xy.1 + p₀) - F (xy.2 + p₀))
            (disp (xy.1 + p₀) - disp (xy.2 + p₀))
          have h2 := (hFlip (xy.1 + p₀) (xy.2 + p₀)).2
          have hsub_eq : (xy.1 + p₀) - (xy.2 + p₀) = xy.1 - xy.2 := by abel
          rw [hsub_eq, hnorm1, mul_one] at h2
          have h3 := norm_sub_le (disp (xy.1 + p₀)) (disp (xy.2 + p₀))
          linarith [hdisp _ hxY, hdisp _ hyY]
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hψxS, hψyS⟩, hdist_le, hψ_ne⟩
      · intro xy₁ hxy₁ xy₂ hxy₂ hpeq
        rw [Finset.mem_coe] at hxy₁ hxy₂
        obtain ⟨hx₁L, hy₁L, _⟩ := (hmem_U xy₁).mp hxy₁
        obtain ⟨hx₂L, hy₂L, _⟩ := (hmem_U xy₂).mp hxy₂
        exact Prod.ext (hψ_inj_LR hx₁L hx₂L (Prod.mk.inj hpeq).1)
          (hψ_inj_LR hy₁L hy₂L (Prod.mk.inj hpeq).2)
    have hTR_bound : ∀ c : Fin fam.m,
        ((T_R c).card : ℝ) ≤
          volume.real (F ⁻¹' Metric.ball (0 : E4) (R + C_tot)) / fam.Vstar := by
      intro c
      have hT_mem : ∀ lam ∈ T_R c, lam ∈ Submodule.span ℤ (Set.range bℝ) := by
        intro lam hlam
        rcases (hmem_T c lam).mp hlam with ⟨x, hxL, a, rfl⟩
        have hxY' : x ∈ Y' := ((Set.Finite.mem_toFinset hLR_fin).mp hxL).1
        rw [hspan_b]
        exact Λ.sub_mem (hY'_sub hxY') (fam.hQ_mem c a)
      have hT_sub : ∀ lam ∈ T_R c, ∀ z ∈ ZSpan.fundamentalDomain bℝ,
          lam + p₀ + z ∈ F ⁻¹' Metric.ball (0 : E4) (R + C_tot) := by
        intro lam hlam z hz
        rcases (hmem_T c lam).mp hlam with ⟨x, hxL, a, rfl⟩
        obtain ⟨hxY', hxB⟩ := (Set.Finite.mem_toFinset hLR_fin).mp hxL
        have hxY : x + p₀ ∈ Y := (hmem_Y' x).mp hxY'
        rw [Metric.mem_ball, dist_zero_right] at hxB
        have hFx_lt : ‖F (x + p₀)‖ < R + ε := by
          have h1 : F (x + p₀) = ψ x - disp (x + p₀) := by
            dsimp only [ψ]
            abel
          rw [h1]
          have h2 := norm_sub_le (ψ x) (disp (x + p₀))
          linarith [hdisp _ hxY]
        have hdiff_le : ‖(x - fam.Q c a + p₀ + z) - (x + p₀)‖ ≤ C_b + M_Q := by
          have heq : (x - fam.Q c a + p₀ + z) - (x + p₀) = z - fam.Q c a := by abel
          rw [heq]
          have h1 := norm_sub_le z (fam.Q c a)
          linarith [zspan_norm_le bℝ hz, hMQ_bound c a]
        have hFlip_le : ‖F (x - fam.Q c a + p₀ + z) - F (x + p₀)‖ ≤
            (1 + ε) * (C_b + M_Q) := by
          refine ((hFlip (x - fam.Q c a + p₀ + z) (x + p₀)).2).trans ?_
          exact mul_le_mul_of_nonneg_left hdiff_le (by linarith)
        rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
        have htri : ‖F (x - fam.Q c a + p₀ + z)‖ ≤
            ‖F (x + p₀)‖ + ‖F (x - fam.Q c a + p₀ + z) - F (x + p₀)‖ := by
          have heq : F (x - fam.Q c a + p₀ + z) =
              F (x + p₀) + (F (x - fam.Q c a + p₀ + z) - F (x + p₀)) := by abel
          nth_rw 1 [heq]
          exact norm_add_le _ _
        dsimp only [C_tot]
        linarith
      have hvol_le := zspan_card_mul_vol_le bℝ p₀ (T_R c) hT_mem
        (F ⁻¹' Metric.ball (0 : E4) (R + C_tot))
        (volume_preimage_ball_ne_top F (by linarith) (fun p q => (hFlip p q).1) (R + C_tot))
        hT_sub
      rw [← hcov_eq] at hvol_le
      have hVs_le : ((T_R c).card : ℝ) * fam.Vstar ≤
          ((T_R c).card : ℝ) * ZLattice.covolume Λ :=
        mul_le_mul_of_nonneg_left fam.hVstar_le (Nat.cast_nonneg _)
      exact (le_div_iff₀ fam.hVstar_pos).mpr (hVs_le.trans hvol_le)
    have hvolR_pos : 0 < volume.real (Metric.ball (0 : E4) R) := volume_ball_E4_pos hR_pos
    have hX_pos : 0 < (X.countInBall R : ℝ) := by
      have h1 := mul_lt_mul_of_pos_right hX_q hvolR_pos
      rw [div_mul_cancel₀ _ hvolR_pos.ne'] at h1
      linarith
    have hnum_le :
        2 * (fam.m : ℝ) * ((fam.k : ℝ) * (X.countInBall R : ℝ) -
          volume.real (F ⁻¹' Metric.ball (0 : E4) (R + C_tot)) / fam.Vstar) ≤
        (X.orderedPairCountLe R (1 + 3 * ε) : ℝ) := by
      have hsum_TR :
          2 * (fam.m : ℝ) * ((fam.k : ℝ) * (X.countInBall R : ℝ) -
            volume.real (F ⁻¹' Metric.ball (0 : E4) (R + C_tot)) / fam.Vstar) ≤
          ∑ c : Fin fam.m, (2 : ℝ) * ((fam.k : ℝ) * (L_R.card : ℝ) - ((T_R c).card : ℝ)) := by
        rw [hLR_card]
        calc
          2 * (fam.m : ℝ) * ((fam.k : ℝ) * (X.countInBall R : ℝ) -
              volume.real (F ⁻¹' Metric.ball (0 : E4) (R + C_tot)) / fam.Vstar)
              = ∑ _c : Fin fam.m, (2 : ℝ) * ((fam.k : ℝ) * (X.countInBall R : ℝ) -
                  volume.real (F ⁻¹' Metric.ball (0 : E4) (R + C_tot)) / fam.Vstar) := by
                simp [Finset.sum_const, nsmul_eq_mul]
                ring
          _ ≤ ∑ c : Fin fam.m, (2 : ℝ) *
                ((fam.k : ℝ) * (X.countInBall R : ℝ) - ((T_R c).card : ℝ)) := by
                refine Finset.sum_le_sum fun c _ => ?_
                have hc := hTR_bound c
                linarith
      exact hsum_TR.trans (hdouble.trans (by exact_mod_cast hUP_le))
    have hφ_eq : φ R =
        (2 * (fam.m : ℝ) * ((fam.k : ℝ) * (X.countInBall R : ℝ) -
          volume.real (F ⁻¹' Metric.ball (0 : E4) (R + C_tot)) / fam.Vstar)) /
        (X.countInBall R : ℝ) := by
      dsimp only [φ]
      have hvR : volume.real (Metric.ball (0 : E4) R) ≠ 0 := hvolR_pos.ne'
      have hXR : (X.countInBall R : ℝ) ≠ 0 := hX_pos.ne'
      have hVs : fam.Vstar ≠ 0 := fam.hVstar_pos.ne'
      field_simp
    have hdiv_le : φ R ≤ (X.orderedPairCountLe R (1 + 3 * ε) : ℝ) / (X.countInBall R : ℝ) := by
      rw [hφ_eq]
      exact div_le_div_of_nonneg_right hnum_le hX_pos.le
    exact ENNReal.ofReal_le_ofReal (hφ_R.le.trans hdiv_le)
  have hle_liminf : ENNReal.ofReal μ₀ ≤ X.lowerPairDensityLe (1 + 3 * ε) := by
    unfold CountingConfig.lowerPairDensityLe
    rw [Filter.liminf_eq]
    exact le_sSup hev_bound
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hμ₀_pos).mpr hμ₀_gt) hle_liminf

private lemma orderedPairCountLe_mono (X : CountingConfig) (R : ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    X.orderedPairCountLe R r₁ ≤ X.orderedPairCountLe R r₂ := by
  unfold CountingConfig.orderedPairCountLe
  dsimp only
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases h1 : ‖x - y‖ ≤ r₁
  · have h2 : ‖x - y‖ ≤ r₂ := h1.trans hr
    simp [h1, h2]
  · simp [h1]

private lemma lowerPairDensityLe_mono (X : CountingConfig) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    X.lowerPairDensityLe r₁ ≤ X.lowerPairDensityLe r₂ := by
  unfold CountingConfig.lowerPairDensityLe
  rw [Filter.liminf_eq, Filter.liminf_eq]
  refine sSup_le_sSup fun a ha => ?_
  filter_upwards [ha] with R hR
  refine hR.trans (ENNReal.ofReal_le_ofReal ?_)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast orderedPairCountLe_mono X R hr

/-! ## Part 3: Density under bounded shifts, `P4` basis/neighbors, and deformed grid `V = F '' P'` -/

private lemma density_moved_of_sep
    (Y : Set E4) (hY_sep : ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → 1 ≤ ‖p - q‖)
    (F : E4 ≃ₜ E4) (hFY : IsLocallyFiniteSet (F '' Y))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_small : ε ≤ 1 / 40)
    (hFlip : ∀ p q : E4, (1 - ε) * ‖p - q‖ ≤ ‖F p - F q‖ ∧ ‖F p - F q‖ ≤ (1 + ε) * ‖p - q‖)
    (hdensFY : (CountingConfig.ofSet (F '' Y) hFY).HasDensity (1 / 2))
    (X : CountingConfig) (hmoved : MovedFrom X Y F ε) :
    X.HasDensity (1 / 2) := by
  rcases hmoved with ⟨disp, hdisp, hmult⟩
  obtain ⟨hinj_g, hmult_g, hmult_ne, hX_count⟩ :=
    movedFrom_injective_props hY_sep hε0 hε_small hFlip hdisp hmult
  let g : E4 → E4 := fun p => F p + disp p
  have hcount_bounds : ∀ R : ℝ,
      (CountingConfig.ofSet (F '' Y) hFY).countInBall (R - ε) ≤ X.countInBall R ∧
      X.countInBall R ≤ (CountingConfig.ofSet (F '' Y) hFY).countInBall (R + ε) := by
    intro R
    rw [ofSet_countInBall (F '' Y) hFY (R - ε), ofSet_countInBall (F '' Y) hFY (R + ε),
      hX_count R]
    let SX : Finset E4 := (X.locallyFinite R).toFinset
    let SF_lo : Finset E4 := ((CountingConfig.ofSet (F '' Y) hFY).locallyFinite (R - ε)).toFinset
    let SF_hi : Finset E4 := ((CountingConfig.ofSet (F '' Y) hFY).locallyFinite (R + ε)).toFinset
    refine ⟨?_, ?_⟩
    · refine Finset.card_le_card_of_injOn (fun w : E4 => g (F.symm w)) ?_ ?_
      · intro w hw
        rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hw ⊢
        have hwB : ‖w‖ < R - ε := by
          have h1 := Metric.mem_ball.mp hw.1
          rwa [dist_zero_right] at h1
        have hwFY : w ∈ F '' Y := ofSet_mult_ne_zero_iff.mp hw.2
        have hsymmY : F.symm w ∈ Y := by
          rcases hwFY with ⟨p, hp, rfl⟩
          simpa using hp
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right]
          dsimp only [g]
          rw [F.apply_symm_apply]
          have htri := norm_add_le w (disp (F.symm w))
          linarith [hdisp _ hsymmY]
        · rw [hmult_g (F.symm w) hsymmY]
          exact one_ne_zero
      · intro w₁ hw₁ w₂ hw₂ hgeq
        rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hw₁ hw₂
        have h₁Y : F.symm w₁ ∈ Y := by
          rcases ofSet_mult_ne_zero_iff.mp hw₁.2 with ⟨p, hp, rfl⟩
          simpa using hp
        have h₂Y : F.symm w₂ ∈ Y := by
          rcases ofSet_mult_ne_zero_iff.mp hw₂.2 with ⟨p, hp, rfl⟩
          simpa using hp
        exact F.symm.injective (hinj_g h₁Y h₂Y hgeq)
    · classical
      let β : E4 → E4 := fun z => if h : ∃ p ∈ Y, g p = z then F (Classical.choose h) else 0
      refine Finset.card_le_card_of_injOn β ?_ ?_
      · intro z hz
        rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hz ⊢
        have hzB : ‖z‖ < R := by
          have h1 := Metric.mem_ball.mp hz.1
          rwa [dist_zero_right] at h1
        have hex : ∃ p ∈ Y, g p = z := (hmult_ne z).mp hz.2
        have hβ : β z = F (Classical.choose hex) := dif_pos hex
        obtain ⟨hpY, hgp⟩ := Classical.choose_spec hex
        rw [hβ]
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right]
          have hFp : F (Classical.choose hex) = z - disp (Classical.choose hex) :=
            eq_sub_of_add_eq hgp
          rw [hFp]
          have htri := norm_sub_le z (disp (Classical.choose hex))
          linarith [hdisp _ hpY]
        · rw [ofSet_mult_ne_zero_iff]
          exact ⟨Classical.choose hex, hpY, rfl⟩
      · intro z₁ hz₁ z₂ hz₂ hβeq
        rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hz₁ hz₂
        have hex₁ : ∃ p ∈ Y, g p = z₁ := (hmult_ne z₁).mp hz₁.2
        have hex₂ : ∃ p ∈ Y, g p = z₂ := (hmult_ne z₂).mp hz₂.2
        have hβ₁ : β z₁ = F (Classical.choose hex₁) := dif_pos hex₁
        have hβ₂ : β z₂ = F (Classical.choose hex₂) := dif_pos hex₂
        rw [hβ₁, hβ₂] at hβeq
        have hpeq : Classical.choose hex₁ = Classical.choose hex₂ := F.injective hβeq
        rw [← (Classical.choose_spec hex₁).2, ← (Classical.choose_spec hex₂).2, hpeq]
  have hlo_lim : Tendsto (fun R : ℝ =>
      (((CountingConfig.ofSet (F '' Y) hFY).countInBall (R + (-ε)) : ℝ) /
        volume.real (Metric.ball (0 : E4) (R + (-ε)))) *
      (volume.real (Metric.ball (0 : E4) (R + (-ε))) /
        volume.real (Metric.ball (0 : E4) R))) atTop (nhds ((1 / 2) * 1)) :=
    (hdensFY.comp (tendsto_atTop_add_const_right atTop (-ε) tendsto_id)).mul
      (tendsto_volume_ball_add_div (-ε))
  have hhi_lim : Tendsto (fun R : ℝ =>
      (((CountingConfig.ofSet (F '' Y) hFY).countInBall (R + ε) : ℝ) /
        volume.real (Metric.ball (0 : E4) (R + ε))) *
      (volume.real (Metric.ball (0 : E4) (R + ε)) /
        volume.real (Metric.ball (0 : E4) R))) atTop (nhds ((1 / 2) * 1)) :=
    (hdensFY.comp (tendsto_atTop_add_const_right atTop ε tendsto_id)).mul
      (tendsto_volume_ball_add_div ε)
  rw [mul_one] at hlo_lim hhi_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop ε] with R hR
    have hR_pos : 0 < R := lt_of_le_of_lt hε0 hR
    have hRe_pos : 0 < R + (-ε) := by linarith
    have hv1 : volume.real (Metric.ball (0 : E4) (R + (-ε))) ≠ 0 :=
      (volume_ball_E4_pos hRe_pos).ne'
    have heq : (((CountingConfig.ofSet (F '' Y) hFY).countInBall (R + (-ε)) : ℝ) /
        volume.real (Metric.ball (0 : E4) (R + (-ε)))) *
        (volume.real (Metric.ball (0 : E4) (R + (-ε))) /
          volume.real (Metric.ball (0 : E4) R)) =
        ((CountingConfig.ofSet (F '' Y) hFY).countInBall (R - ε) : ℝ) /
          volume.real (Metric.ball (0 : E4) R) := by
      have hsub_eq : R + (-ε) = R - ε := by ring
      rw [hsub_eq] at hv1 ⊢
      have hvR : volume.real (Metric.ball (0 : E4) R) ≠ 0 := (volume_ball_E4_pos hR_pos).ne'
      field_simp
    rw [heq]
    refine div_le_div_of_nonneg_right ?_ (volume_ball_E4_pos hR_pos).le
    exact_mod_cast (hcount_bounds R).1
  · filter_upwards [eventually_gt_atTop ε] with R hR
    have hR_pos : 0 < R := lt_of_le_of_lt hε0 hR
    have hRe_pos : 0 < R + ε := by linarith
    have hv1 : volume.real (Metric.ball (0 : E4) (R + ε)) ≠ 0 :=
      (volume_ball_E4_pos hRe_pos).ne'
    have hvR : volume.real (Metric.ball (0 : E4) R) ≠ 0 := (volume_ball_E4_pos hR_pos).ne'
    have heq : (((CountingConfig.ofSet (F '' Y) hFY).countInBall (R + ε) : ℝ) /
        volume.real (Metric.ball (0 : E4) (R + ε))) *
        (volume.real (Metric.ball (0 : E4) (R + ε)) /
          volume.real (Metric.ball (0 : E4) R)) =
        ((CountingConfig.ofSet (F '' Y) hFY).countInBall (R + ε) : ℝ) /
          volume.real (Metric.ball (0 : E4) R) := by
      field_simp
    rw [heq]
    refine div_le_div_of_nonneg_right ?_ (volume_ball_E4_pos hR_pos).le
    exact_mod_cast (hcount_bounds R).2

private noncomputable def eP_pi : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![2 * x 0, x 1 - x 0, x 2 - x 0, x 3 - x 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r x := by
    ext i
    fin_cases i <;> simp <;> ring
  invFun u := ![u 0 / 2, u 0 / 2 + u 1, u 0 / 2 + u 2, u 0 / 2 + u 3]
  left_inv x := by
    ext i
    fin_cases i <;> simp <;> ring
  right_inv u := by
    ext i
    fin_cases i <;> simp <;> ring

private lemma eP_pi_apply (x : Fin 4 → ℝ) :
    eP_pi x = ![2 * x 0, x 1 - x 0, x 2 - x 0, x 3 - x 0] := rfl

private lemma eP_pi_symm_apply (u : Fin 4 → ℝ) :
    eP_pi.symm u = ![u 0 / 2, u 0 / 2 + u 1, u 0 / 2 + u 2, u 0 / 2 + u 3] := rfl

private noncomputable def bP_pi : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
  (Pi.basisFun ℝ (Fin 4)).map eP_pi.symm

private noncomputable def bP : Module.Basis (Fin 4) ℝ E4 :=
  bP_pi.map (EuclideanSpace.equiv (Fin 4) ℝ).symm.toLinearEquiv

private lemma bP_repr_apply (x : E4) :
    bP.repr x 0 = 2 * x 0 ∧
    bP.repr x 1 = x 1 - x 0 ∧
    bP.repr x 2 = x 2 - x 0 ∧
    bP.repr x 3 = x 3 - x 0 := by
  have h : ∀ i : Fin 4, bP.repr x i = eP_pi (WithLp.ofLp x) i := by
    intro i
    rw [bP, Module.Basis.map_repr, LinearEquiv.trans_apply,
      bP_pi, Module.Basis.map_repr, LinearEquiv.trans_apply, Pi.basisFun_repr]
    rfl
  rw [h 0, h 1, h 2, h 3, eP_pi_apply]
  exact ⟨rfl, rfl, rfl, rfl⟩

private lemma bP_span : (Submodule.span ℤ (Set.range bP) : Set E4) = P4 := by
  ext x
  rw [SetLike.mem_coe, bP.mem_span_iff_repr_mem ℤ x]
  obtain ⟨hr0, hr1, hr2, hr3⟩ := bP_repr_apply x
  constructor
  · intro hrepr
    obtain ⟨z₀, hz₀⟩ := hrepr 0
    obtain ⟨z₁, hz₁⟩ := hrepr 1
    obtain ⟨z₂, hz₂⟩ := hrepr 2
    obtain ⟨z₃, hz₃⟩ := hrepr 3
    rw [eq_intCast, hr0] at hz₀
    rw [eq_intCast, hr1] at hz₁
    rw [eq_intCast, hr2] at hz₂
    rw [eq_intCast, hr3] at hz₃
    let k : ℤ := z₀ / 2
    have hpar : z₀ = 2 * k ∨ z₀ = 2 * k + 1 := by omega
    rcases hpar with heven | hodd
    · refine Or.inl fun j => ?_
      have hk0 : (2 * k : ℤ) = z₀ := heven.symm
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · refine ⟨k, ?_⟩
        rw [← hk0] at hz₀
        push_cast at hz₀
        linarith
      · refine ⟨k + z₁, ?_⟩
        rw [← hk0] at hz₀
        push_cast at hz₀ ⊢
        linarith
      · refine ⟨k + z₂, ?_⟩
        rw [← hk0] at hz₀
        push_cast at hz₀ ⊢
        linarith
      · refine ⟨k + z₃, ?_⟩
        rw [← hk0] at hz₀
        push_cast at hz₀ ⊢
        linarith
    · refine Or.inr fun j => ?_
      have hk0 : (2 * k + 1 : ℤ) = z₀ := hodd.symm
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · refine ⟨k, ?_⟩
        rw [← hk0] at hz₀
        push_cast at hz₀
        linarith
      · refine ⟨k + z₁, ?_⟩
        rw [← hk0] at hz₀
        push_cast at hz₀ ⊢
        linarith
      · refine ⟨k + z₂, ?_⟩
        rw [← hk0] at hz₀
        push_cast at hz₀ ⊢
        linarith
      · refine ⟨k + z₃, ?_⟩
        rw [← hk0] at hz₀
        push_cast at hz₀ ⊢
        linarith
  · rintro (h_int | h_half)
    · obtain ⟨k₀, hk₀⟩ := h_int 0
      intro i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · refine ⟨2 * k₀, ?_⟩
        rw [eq_intCast, hr0, hk₀]
        push_cast
        ring
      · obtain ⟨k₁, hk₁⟩ := h_int 1
        refine ⟨k₁ - k₀, ?_⟩
        rw [eq_intCast, hr1, hk₀, hk₁]
        push_cast
        ring
      · obtain ⟨k₂, hk₂⟩ := h_int 2
        refine ⟨k₂ - k₀, ?_⟩
        rw [eq_intCast, hr2, hk₀, hk₂]
        push_cast
        ring
      · obtain ⟨k₃, hk₃⟩ := h_int 3
        refine ⟨k₃ - k₀, ?_⟩
        rw [eq_intCast, hr3, hk₀, hk₃]
        push_cast
        ring
    · obtain ⟨k₀, hk₀⟩ := h_half 0
      intro i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · refine ⟨2 * k₀ + 1, ?_⟩
        rw [eq_intCast, hr0, hk₀]
        push_cast
        ring
      · obtain ⟨k₁, hk₁⟩ := h_half 1
        refine ⟨k₁ - k₀, ?_⟩
        rw [eq_intCast, hr1, hk₀, hk₁]
        push_cast
        ring
      · obtain ⟨k₂, hk₂⟩ := h_half 2
        refine ⟨k₂ - k₀, ?_⟩
        rw [eq_intCast, hr2, hk₀, hk₂]
        push_cast
        ring
      · obtain ⟨k₃, hk₃⟩ := h_half 3
        refine ⟨k₃ - k₀, ?_⟩
        rw [eq_intCast, hr3, hk₀, hk₃]
        push_cast
        ring

private lemma bP_fundamentalDomain_vol :
    volume.real (ZSpan.fundamentalDomain bP) = 1 / 2 := by
  have hb0 : bP_pi 0 = ![1 / 2, 1 / 2, 1 / 2, 1 / 2] := by
    ext j; fin_cases j <;> simp [bP_pi, Module.Basis.map_apply, Pi.basisFun_apply, eP_pi_symm_apply]
  have hb1 : bP_pi 1 = ![0, 1, 0, 0] := by
    ext j; fin_cases j <;> simp [bP_pi, Module.Basis.map_apply, Pi.basisFun_apply, eP_pi_symm_apply]
  have hb2 : bP_pi 2 = ![0, 0, 1, 0] := by
    ext j; fin_cases j <;> simp [bP_pi, Module.Basis.map_apply, Pi.basisFun_apply, eP_pi_symm_apply]
  have hb3 : bP_pi 3 = ![0, 0, 0, 1] := by
    ext j; fin_cases j <;> simp [bP_pi, Module.Basis.map_apply, Pi.basisFun_apply, eP_pi_symm_apply]
  have htri : (Matrix.of bP_pi).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply, hb0, hb1, hb2, hb3] at hij ⊢
  have hvol_pi : volume.real (ZSpan.fundamentalDomain bP_pi) = 1 / 2 := by
    rw [ZSpan.volume_real_fundamentalDomain, Matrix.det_of_isUpperTriangular htri,
      Fin.prod_univ_four]
    simp [Matrix.of_apply, hb0, hb1, hb2, hb3]
  have hfd : ZSpan.fundamentalDomain bP =
      (@WithLp.ofLp 2 (Fin 4 → ℝ)) ⁻¹' ZSpan.fundamentalDomain bP_pi := by
    rw [bP, ← ZSpan.map_fundamentalDomain bP_pi (EuclideanSpace.equiv (Fin 4) ℝ).symm.toLinearEquiv]
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨u, hu, hux⟩ => hux ▸ hu, fun hx => ⟨WithLp.ofLp x, hx, rfl⟩⟩
  rw [hfd, (PiLp.volume_preserving_ofLp (Fin 4)).measureReal_preimage
    (ZSpan.fundamentalDomain_measurableSet bP_pi).nullMeasurableSet, hvol_pi]

private noncomputable def bP' (U : E4 ≃ₗᵢ[ℝ] E4) : Module.Basis (Fin 4) ℝ E4 :=
  bP.map U.toLinearEquiv

private lemma bP'_span (U : E4 ≃ₗᵢ[ℝ] E4) :
    (Submodule.span ℤ (Set.range (bP' U)) : Set E4) = U '' P4 := by
  have hmap := ZSpan.map bP U.toLinearEquiv
  have hcoe := congrArg (SetLike.coe : Submodule ℤ E4 → Set E4) hmap
  rw [Submodule.map_coe] at hcoe
  ext y
  simp [bP', ← hcoe, bP_span]

private lemma bP'_fundamentalDomain_vol (U : E4 ≃ₗᵢ[ℝ] E4) :
    volume.real (ZSpan.fundamentalDomain (bP' U)) = 1 / 2 := by
  have hfd : ZSpan.fundamentalDomain (bP' U) = U.symm ⁻¹' ZSpan.fundamentalDomain bP := by
    rw [bP', ← ZSpan.map_fundamentalDomain bP U.toLinearEquiv]
    ext x
    simp only [Set.mem_image, Set.mem_preimage, LinearIsometryEquiv.coe_toLinearEquiv]
    exact ⟨fun ⟨y, hy, hxy⟩ => by simpa [← hxy] using hy,
      fun hx => ⟨U.symm x, hx, U.apply_symm_apply x⟩⟩
  rw [hfd, U.symm.measurePreserving.measureReal_preimage
    (ZSpan.fundamentalDomain_measurableSet bP).nullMeasurableSet, bP_fundamentalDomain_vol]

private lemma exists_P4_unit_ball_25 :
    ∃ S25 : Finset E4, S25.card = 25 ∧ ∀ u ∈ S25, u ∈ P4 ∧ ‖u‖ ≤ 1 := by
  classical
  let fA : Fin 4 × Fin 2 → E4 := fun p =>
    let s : ℝ := if p.2 = 0 then 1 else -1
    mkE4 (if p.1 = 0 then s else 0) (if p.1 = 1 then s else 0)
      (if p.1 = 2 then s else 0) (if p.1 = 3 then s else 0)
  have hfA_apply : ∀ (i j : Fin 4) (b : Fin 2),
      fA (i, b) j = if j = i then (if b = 0 then (1 : ℝ) else -1) else 0 := by
    intro i j b
    fin_cases i <;> fin_cases j <;> fin_cases b <;> simp [fA]
  have hfA_inj : Function.Injective fA := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    have h1 := congrArg (fun v : E4 => v i₁) h
    simp only [hfA_apply, ↓reduceIte] at h1
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [↓reduceIte] at h1
      fin_cases b₁ <;> fin_cases b₂ <;> norm_num at h1 <;> rfl
    · simp only [hi, ↓reduceIte] at h1
      fin_cases b₁ <;> norm_num at h1
  have hfA_norm : ∀ p : Fin 4 × Fin 2, ‖fA p‖ = 1 := by
    rintro ⟨i, b⟩
    have hsq : ‖fA (i, b)‖ ^ 2 = 1 := by
      fin_cases i <;> fin_cases b <;> rw [norm_sq_E4] <;> simp [fA]
    nlinarith [norm_nonneg (fA (i, b))]
  have hfA_mem : ∀ p : Fin 4 × Fin 2, fA p ∈ P4 := by
    rintro ⟨i, b⟩
    refine Or.inl fun j => ?_
    rw [hfA_apply]
    by_cases hj : j = i
    · simp only [hj, ↓reduceIte]
      fin_cases b
      · exact ⟨1, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
    · simp only [hj, ↓reduceIte]
      exact ⟨0, by norm_num⟩
  let fB : Fin 2 × Fin 2 × Fin 2 × Fin 2 → E4 := fun q =>
    mkE4 (if q.1 = 0 then 1 / 2 else -(1 / 2))
      (if q.2.1 = 0 then 1 / 2 else -(1 / 2))
      (if q.2.2.1 = 0 then 1 / 2 else -(1 / 2))
      (if q.2.2.2 = 0 then 1 / 2 else -(1 / 2))
  have hfB_inj : Function.Injective fB := by
    rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ h
    have h0 := congrArg (fun v : E4 => v 0) h
    have h1 := congrArg (fun v : E4 => v 1) h
    have h2 := congrArg (fun v : E4 => v 2) h
    have h3 := congrArg (fun v : E4 => v 3) h
    simp only [fB, mkE4_0, mkE4_1, mkE4_2, mkE4_3] at h0 h1 h2 h3
    have ha : a₁ = a₂ := by fin_cases a₁ <;> fin_cases a₂ <;> norm_num at h0 <;> rfl
    have hb : b₁ = b₂ := by fin_cases b₁ <;> fin_cases b₂ <;> norm_num at h1 <;> rfl
    have hc : c₁ = c₂ := by fin_cases c₁ <;> fin_cases c₂ <;> norm_num at h2 <;> rfl
    have hd : d₁ = d₂ := by fin_cases d₁ <;> fin_cases d₂ <;> norm_num at h3 <;> rfl
    subst ha; subst hb; subst hc; subst hd
    rfl
  have hfB_norm : ∀ q : Fin 2 × Fin 2 × Fin 2 × Fin 2, ‖fB q‖ = 1 := by
    rintro ⟨a, b, c, d⟩
    have hsq : ‖fB (a, b, c, d)‖ ^ 2 = 1 := by
      rw [norm_sq_E4]
      simp only [fB, mkE4_0, mkE4_1, mkE4_2, mkE4_3]
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num
    nlinarith [norm_nonneg (fB (a, b, c, d))]
  have hfB_mem : ∀ q : Fin 2 × Fin 2 × Fin 2 × Fin 2, fB q ∈ P4 := by
    rintro ⟨a, b, c, d⟩
    refine Or.inr fun j => ?_
    fin_cases j
    · simp only [fB, mkE4_0]; fin_cases a; exacts [⟨0, by norm_num⟩, ⟨-1, by norm_num⟩]
    · simp only [fB, mkE4_1]; fin_cases b; exacts [⟨0, by norm_num⟩, ⟨-1, by norm_num⟩]
    · simp only [fB, mkE4_2]; fin_cases c; exacts [⟨0, by norm_num⟩, ⟨-1, by norm_num⟩]
    · simp only [fB, mkE4_3]; fin_cases d; exacts [⟨0, by norm_num⟩, ⟨-1, by norm_num⟩]
  let idxA : Finset (Fin 4 × Fin 2) :=
    (Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin 2))
  let idxB : Finset (Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
    (Finset.univ : Finset (Fin 2)) ×ˢ ((Finset.univ : Finset (Fin 2)) ×ˢ
      ((Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin 2))))
  let SA : Finset E4 := idxA.image fA
  let SB : Finset E4 := idxB.image fB
  have hSA_card : SA.card = 8 := by
    rw [Finset.card_image_of_injective idxA hfA_inj]
    simp [idxA]
  have hSB_card : SB.card = 16 := by
    rw [Finset.card_image_of_injective idxB hfB_inj]
    simp [idxB]
  have hdisj_AB : Disjoint SA SB := by
    refine Finset.disjoint_left.mpr fun u huA huB => ?_
    rcases Finset.mem_image.mp huA with ⟨⟨i, b⟩, _, rfl⟩
    rcases Finset.mem_image.mp huB with ⟨⟨a, _, _, _⟩, _, hBeq⟩
    have h0 := congrArg (fun v : E4 => v 0) hBeq
    rw [hfA_apply] at h0
    simp only [fB, mkE4_0] at h0
    by_cases hi : (0 : Fin 4) = i
    · simp only [hi, ↓reduceIte] at h0
      fin_cases a <;> fin_cases b <;> norm_num at h0
    · simp only [hi, ↓reduceIte] at h0
      fin_cases a <;> norm_num at h0
  have h0_not_AB : (0 : E4) ∉ SA ∪ SB := by
    intro h0
    rcases Finset.mem_union.mp h0 with h0A | h0B
    · rcases Finset.mem_image.mp h0A with ⟨p, _, hp⟩
      have hn := hfA_norm p
      rw [hp, norm_zero] at hn
      norm_num at hn
    · rcases Finset.mem_image.mp h0B with ⟨q, _, hq⟩
      have hn := hfB_norm q
      rw [hq, norm_zero] at hn
      norm_num at hn
  let S25 : Finset E4 := insert (0 : E4) (SA ∪ SB)
  refine ⟨S25, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem h0_not_AB, Finset.card_union_of_disjoint hdisj_AB,
      hSA_card, hSB_card]
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huAB
    · exact ⟨D4_subset_P4 zero_mem_D4, by simp⟩
    · rcases Finset.mem_union.mp huAB with huA | huB
      · rcases Finset.mem_image.mp huA with ⟨p, _, rfl⟩
        exact ⟨hfA_mem p, (hfA_norm p).le⟩
      · rcases Finset.mem_image.mp huB with ⟨q, _, rfl⟩
        exact ⟨hfB_mem q, (hfB_norm q).le⟩

private lemma deformed_P4_locallyFinite (p₀ : E4) (U : E4 ≃ₗᵢ[ℝ] E4) (F : E4 ≃ₜ E4)
    {ε : ℝ} (hε : ε < 1) (hFlip_lo : ∀ p q : E4, (1 - ε) * ‖p - q‖ ≤ ‖F p - F q‖) :
    IsLocallyFiniteSet (F '' ((fun v => p₀ + U v) '' P4)) := by
  intro R
  let r₀ : ℝ := (max R 0 + ‖F 0‖) / (1 - ε)
  have hr₀ := preimage_ball_subset_closedBall F hε hFlip_lo R
  have hfin_lat : (Metric.closedBall (0 : E4) (r₀ + ‖p₀‖) ∩
      (Submodule.span ℤ (Set.range (bP' U)) : Set E4)).Finite :=
    ZSpan.setFinite_inter (bP' U) Metric.isBounded_closedBall
  refine (hfin_lat.image (fun u => F (p₀ + u))).subset ?_
  rintro v ⟨⟨p, ⟨w, hwP4, rfl⟩, rfl⟩, hvB⟩
  have hp_ball : p₀ + U w ∈ Metric.closedBall (0 : E4) r₀ := hr₀ hvB
  rw [Metric.mem_closedBall, dist_zero_right] at hp_ball
  refine ⟨U w, ⟨?_, ?_⟩, rfl⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖U w‖ = ‖(p₀ + U w) - p₀‖ := by rw [add_sub_cancel_left]
    have h2 : ‖(p₀ + U w) - p₀‖ ≤ ‖p₀ + U w‖ + ‖p₀‖ := norm_sub_le _ _
    linarith
  · change U w ∈ (Submodule.span ℤ (Set.range (bP' U)) : Set E4)
    rw [bP'_span U]
    exact ⟨w, hwP4, rfl⟩

private lemma deformed_P4_hasDensity_two
    (p₀ : E4) (U : E4 ≃ₗᵢ[ℝ] E4) (F : E4 ≃ₜ E4)
    (hV : IsLocallyFiniteSet (F '' ((fun v => p₀ + U v) '' P4)))
    {ε : ℝ} (_hε0 : 0 ≤ ε) (hε_small : ε ≤ 1 / 40)
    (hFlip : ∀ p q : E4, (1 - ε) * ‖p - q‖ ≤ ‖F p - F q‖ ∧ ‖F p - F q‖ ≤ (1 + ε) * ‖p - q‖)
    (hFvol : Tendsto (fun R : ℝ => volume.real (F ⁻¹' Metric.ball (0 : E4) R) /
      volume.real (Metric.ball (0 : E4) R)) atTop (nhds 1)) :
    (CountingConfig.ofSet (F '' ((fun v => p₀ + U v) '' P4)) hV).HasDensity 2 := by
  classical
  let P' : Set E4 := (fun v => p₀ + U v) '' P4
  let V : Set E4 := F '' P'
  let b := bP' U
  let C_b : ℝ := ∑ i : Fin 4, ‖b i‖
  let C' : ℝ := (1 + ε) * C_b
  have hcount_bounds : ∀ R : ℝ,
      2 * volume.real (F ⁻¹' Metric.ball (0 : E4) (R - C')) ≤
        ((CountingConfig.ofSet V hV).countInBall R : ℝ) ∧
      ((CountingConfig.ofSet V hV).countInBall R : ℝ) ≤
        2 * volume.real (F ⁻¹' Metric.ball (0 : E4) (R + C')) := by
    intro R
    let S_R : Finset E4 := ((CountingConfig.ofSet V hV).locallyFinite R).toFinset
    let T_R : Finset E4 := S_R.image (fun v => F.symm v - p₀)
    have hTR_card : T_R.card = (CountingConfig.ofSet V hV).countInBall R := by
      rw [ofSet_countInBall V hV R]
      exact Finset.card_image_of_injective S_R
        (fun v₁ v₂ h => F.symm.injective (sub_left_inj.mp h))
    have hx_iff : ∀ x : E4, x ∈ T_R ↔
        x ∈ Submodule.span ℤ (Set.range b) ∧ F (x + p₀) ∈ Metric.ball (0 : E4) R := by
      intro x
      simp only [T_R, S_R, Finset.mem_image, Set.Finite.mem_toFinset]
      refine ⟨?_, ?_⟩
      · rintro ⟨v, ⟨hvB, hvM⟩, rfl⟩
        have hvV : v ∈ V := ofSet_mult_ne_zero_iff.mp hvM
        rcases hvV with ⟨_, ⟨w, hwP4, rfl⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · change F.symm (F (p₀ + U w)) - p₀ ∈ (Submodule.span ℤ (Set.range b) : Set E4)
          rw [F.symm_apply_apply, add_sub_cancel_left, bP'_span U]
          exact ⟨w, hwP4, rfl⟩
        · simpa [add_comm] using hvB
      · rintro ⟨hx_span, hxB⟩
        have hxU : x ∈ U '' P4 := by
          rw [← bP'_span U]
          exact hx_span
        rcases hxU with ⟨w, hwP4, rfl⟩
        have hvV : F (U w + p₀) ∈ V := by
          refine ⟨p₀ + U w, ⟨w, hwP4, rfl⟩, ?_⟩
          rw [add_comm]
        refine ⟨F (U w + p₀), ⟨hxB, ofSet_mult_ne_zero_iff.mpr hvV⟩, ?_⟩
        rw [F.symm_apply_apply, add_sub_cancel_right]
    have hupper : ((T_R.card : ℝ) * (1 / 2)) ≤
        volume.real (F ⁻¹' Metric.ball (0 : E4) (R + C')) := by
      have h1 := zspan_card_mul_vol_le b p₀ T_R (fun x hx => ((hx_iff x).mp hx).1)
        (F ⁻¹' Metric.ball (0 : E4) (R + C'))
        (volume_preimage_ball_ne_top F (by linarith) (fun p q => (hFlip p q).1) (R + C')) ?_
      · rwa [bP'_fundamentalDomain_vol U] at h1
      · intro x hx z hz
        have hxB : ‖F (x + p₀)‖ < R := by
          have h2 := Metric.mem_ball.mp ((hx_iff x).mp hx).2
          rwa [dist_zero_right] at h2
        have hz_le : ‖z‖ ≤ C_b := zspan_norm_le b hz
        have hlip : ‖F (x + p₀ + z) - F (x + p₀)‖ ≤ C' := by
          have h2 := (hFlip (x + p₀ + z) (x + p₀)).2
          rw [add_sub_cancel_left] at h2
          refine h2.trans ?_
          dsimp only [C']
          exact mul_le_mul_of_nonneg_left hz_le (by linarith)
        rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
        have htri : ‖F (x + p₀ + z)‖ ≤ ‖F (x + p₀)‖ + ‖F (x + p₀ + z) - F (x + p₀)‖ := by
          have heq : F (x + p₀ + z) = F (x + p₀) + (F (x + p₀ + z) - F (x + p₀)) := by abel
          nth_rw 1 [heq]
          exact norm_add_le _ _
        linarith
    have hlower : volume.real (F ⁻¹' Metric.ball (0 : E4) (R - C')) ≤
        (T_R.card : ℝ) * (1 / 2) := by
      have h1 := zspan_vol_le_card_mul_vol b p₀ T_R
        (F ⁻¹' Metric.ball (0 : E4) (R - C')) ?_
      · rwa [bP'_fundamentalDomain_vol U] at h1
      · intro w hw
        rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hw
        rw [hx_iff]
        refine ⟨(ZSpan.floor b (w - p₀)).2, ?_⟩
        have hdiff : ((ZSpan.floor b (w - p₀) : E4) + p₀) - w = -ZSpan.fract b (w - p₀) := by
          rw [ZSpan.fract_apply]
          abel
        have hnorm_le : ‖((ZSpan.floor b (w - p₀) : E4) + p₀) - w‖ ≤ C_b := by
          rw [hdiff, norm_neg]
          exact ZSpan.norm_fract_le b (w - p₀)
        have hlip : ‖F ((ZSpan.floor b (w - p₀) : E4) + p₀) - F w‖ ≤ C' := by
          refine ((hFlip ((ZSpan.floor b (w - p₀) : E4) + p₀) w).2).trans ?_
          dsimp only [C']
          exact mul_le_mul_of_nonneg_left hnorm_le (by linarith)
        rw [Metric.mem_ball, dist_zero_right]
        have htri : ‖F ((ZSpan.floor b (w - p₀) : E4) + p₀)‖ ≤
            ‖F w‖ + ‖F ((ZSpan.floor b (w - p₀) : E4) + p₀) - F w‖ := by
          have heq : F ((ZSpan.floor b (w - p₀) : E4) + p₀) =
              F w + (F ((ZSpan.floor b (w - p₀) : E4) + p₀) - F w) := by abel
          nth_rw 1 [heq]
          exact norm_add_le _ _
        linarith
    rw [hTR_card] at hupper hlower
    exact ⟨by linarith, by linarith⟩
  have hlo_lim : Tendsto (fun R : ℝ =>
      2 * (volume.real (F ⁻¹' Metric.ball (0 : E4) (R + (-C'))) /
        volume.real (Metric.ball (0 : E4) R))) atTop (nhds (2 * 1)) :=
    tendsto_const_nhds.mul (tendsto_preimage_ball_add_div_ball F hFvol (-C'))
  have hhi_lim : Tendsto (fun R : ℝ =>
      2 * (volume.real (F ⁻¹' Metric.ball (0 : E4) (R + C')) /
        volume.real (Metric.ball (0 : E4) R))) atTop (nhds (2 * 1)) :=
    tendsto_const_nhds.mul (tendsto_preimage_ball_add_div_ball F hFvol C')
  rw [mul_one] at hlo_lim hhi_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hsub_eq : R + (-C') = R - C' := by ring
    rw [hsub_eq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hcount_bounds R).1 (volume_ball_E4_pos hR).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hcount_bounds R).2 (volume_ball_E4_pos hR).le

private lemma deformed_P4_neighborDistBounds
    (p₀ : E4) (U : E4 ≃ₗᵢ[ℝ] E4) (F : E4 ≃ₜ E4)
    (hV : IsLocallyFiniteSet (F '' ((fun v => p₀ + U v) '' P4)))
    {ε ε₀ : ℝ} (_hε0 : 0 ≤ ε) (hε_small : ε ≤ 1 / 40) (hε_le : ε ≤ ε₀)
    (hFlip : ∀ p q : E4, (1 - ε) * ‖p - q‖ ≤ ‖F p - F q‖ ∧ ‖F p - F q‖ ≤ (1 + ε) * ‖p - q‖) :
    ∀ v ∈ F '' ((fun y => p₀ + U y) '' P4),
      (CountingConfig.ofSet (F '' ((fun y => p₀ + U y) '' P4)) hV).NeighborDistBounds
        v (1 - ε₀) (1 + ε₀) := by
  let P' : Set E4 := (fun y => p₀ + U y) '' P4
  let V : Set E4 := F '' P'
  have hP4_add : ∀ {a b : E4}, a ∈ P4 → b ∈ P4 → a + b ∈ P4 := by
    intro a b ha hb
    rw [← bP_span] at ha hb ⊢
    exact Submodule.add_mem _ ha hb
  have hP4_sub : ∀ {a b : E4}, a ∈ P4 → b ∈ P4 → a - b ∈ P4 := by
    intro a b ha hb
    rw [← bP_span] at ha hb ⊢
    exact Submodule.sub_mem _ ha hb
  intro v hv
  rcases hv with ⟨_, ⟨w, hwP4, rfl⟩, rfl⟩
  have hvV : F (p₀ + U w) ∈ V := ⟨p₀ + U w, ⟨w, hwP4, rfl⟩, rfl⟩
  refine ⟨ofSet_mult_of_mem hvV, ?_, ?_⟩
  · intro q hq_mult hq_ne
    have hqV : q ∈ V := ofSet_mult_ne_zero_iff.mp hq_mult
    rcases hqV with ⟨_, ⟨w', hw'P4, rfl⟩, rfl⟩
    have hw_ne : w' - w ≠ 0 := by
      intro h0
      have hw_eq : w' = w := sub_eq_zero.mp h0
      exact hq_ne (by rw [hw_eq])
    have hsq : 1 ≤ ‖w' - w‖ ^ 2 := P4_min_sq_norm (hP4_sub hw'P4 hwP4) hw_ne
    have hnorm1 : 1 ≤ ‖w' - w‖ := by nlinarith [norm_nonneg (w' - w)]
    have hdiff_U : ‖(p₀ + U w') - (p₀ + U w)‖ = ‖w' - w‖ := by
      rw [add_sub_add_left_eq_sub, ← map_sub, U.norm_map]
    have hlip := (hFlip (p₀ + U w') (p₀ + U w)).1
    rw [hdiff_U] at hlip
    have hmul : (1 - ε) * 1 ≤ (1 - ε) * ‖w' - w‖ :=
      mul_le_mul_of_nonneg_left hnorm1 (by linarith)
    linarith
  · obtain ⟨S25, hS25_card, hS25_spec⟩ := exists_P4_unit_ball_25
    rw [ofSet_countInClosedBall V hV (F (p₀ + U w)) (1 + ε₀), ← hS25_card]
    refine Finset.card_le_card_of_injOn (fun u : E4 => F (p₀ + U (w + u))) ?_ ?_
    · intro u hu
      rw [Finset.mem_coe] at hu ⊢
      obtain ⟨huP4, hu_norm⟩ := hS25_spec u hu
      rw [Set.Finite.mem_toFinset]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hlip := (hFlip (p₀ + U (w + u)) (p₀ + U w)).2
        have hdiff_U : ‖(p₀ + U (w + u)) - (p₀ + U w)‖ = ‖u‖ := by
          rw [add_sub_add_left_eq_sub, ← map_sub, add_sub_cancel_left, U.norm_map]
        rw [hdiff_U] at hlip
        have hmul : (1 + ε) * ‖u‖ ≤ (1 + ε) * 1 :=
          mul_le_mul_of_nonneg_left hu_norm (by linarith)
        linarith
      · rw [ofSet_mult_ne_zero_iff]
        exact ⟨p₀ + U (w + u), ⟨w + u, hP4_add hwP4 huP4, rfl⟩, rfl⟩
    · intro u₁ _ u₂ _ hFeq
      exact add_left_cancel (U.injective (add_left_cancel (F.injective hFeq)))

private lemma displacedFromGrid_of_movedFrom
    {X : CountingConfig} {Y P' : Set E4} {F : E4 ≃ₜ E4} {ε ε₀ : ℝ}
    (hYP' : Y ⊆ P') (hε : ε ≤ ε₀) (hmoved : MovedFrom X Y F ε) :
    DisplacedFromGrid X (F '' P') ε₀ := by
  rcases hmoved with ⟨disp, hdisp, hmult⟩
  have hex : ∀ (x : E4), Fin (X.mult x) → ∃ p ∈ Y, F p + disp p = x := by
    intro x i
    have hne : X.mult x ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_le_of_lt (Nat.zero_le i.1) i.2)
    rw [(hmult x).2] at hne
    obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero hne
    exact ⟨p, hp.1, hp.2⟩
  refine ⟨fun x i => F (Classical.choose (hex x i)), fun x i => ?_⟩
  have hspec := Classical.choose_spec (hex x i)
  refine ⟨⟨Classical.choose (hex x i), hYP' hspec.1, rfl⟩, ?_⟩
  have hsub : x - F (Classical.choose (hex x i)) = disp (Classical.choose (hex x i)) :=
    sub_eq_of_eq_add' hspec.2.symm
  rw [hsub]
  exact (hdisp _ hspec.1).trans hε

/-! ## Main exported theorems -/

/-- **Section 3 (Grid or many short pairs alternative).** -/
theorem grid_or_many_unit_pairs_proof
    (hG : InputG)
    (Y : Set E4) (hY : IsLocallyFiniteSet Y)
    (hdens : (CountingConfig.ofSet Y hY).HasDensity (1 / 2))
    (hcond : SatisfiesCond1Set Y) :
    LiesOnRigidCopy Y P4 ∨
      ENNReal.ofReal (5 / 4 : ℝ) < (CountingConfig.ofSet Y hY).lowerUnitPairDensity := by
  have hY_sep : ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → 1 ≤ ‖p - q‖ := by
    intro p hp q hq hne
    obtain ⟨n, hn1, hsq⟩ := exact_integrality_proof Y hY hdens hcond p hp q hq hne
    have h1 : (1 : ℝ) ≤ ‖p - q‖ ^ 2 := by
      rw [hsq]
      exact_mod_cast hn1
    nlinarith [norm_nonneg (p - q)]
  obtain ⟨p₀, _hp₀, Λ, hdisc, hlat, hY'_sub, hcov, hnorm_int, hinner_int⟩ :=
    construct_lattice_of_cond1 Y hY hdens hcond
  haveI : DiscreteTopology Λ := hdisc
  haveI : IsZLattice ℝ Λ := hlat
  rcases lattice_P4_or_unit_simplices hG Λ hcov hnorm_int hinner_int with ⟨U, hU⟩ | hfam
  · refine Or.inl ⟨p₀, U, ?_⟩
    intro p hp
    have hp' : p - p₀ ∈ (Λ : Set E4) := hY'_sub ⟨p, hp, rfl⟩
    rcases hU hp' with ⟨w, hwP4, hUw⟩
    exact ⟨w, hwP4, by dsimp only; rw [hUw, add_sub_cancel]⟩
  · rcases hfam with ⟨fam⟩
    refine Or.inr ?_
    have hvol_id : Tendsto (fun R : ℝ =>
        volume.real ((Homeomorph.refl E4) ⁻¹' Metric.ball (0 : E4) R) /
          volume.real (Metric.ball (0 : E4) R)) atTop (nhds 1) := by
      refine (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (nhds 1)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      simp only [Homeomorph.refl_apply, Set.preimage_id']
      exact (div_self (volume_ball_E4_pos hR).ne').symm
    have hmoved_id : MovedFrom (CountingConfig.ofSet Y hY) Y (Homeomorph.refl E4) 0 := by
      refine ⟨fun _ => 0, fun _ _ => by simp, fun x => ?_⟩
      by_cases hx : x ∈ Y
      · have hset : {p ∈ Y | (Homeomorph.refl E4) p + 0 = x} = {x} := by
          ext p
          simp only [Set.mem_sep_iff, Homeomorph.refl_apply, add_zero, Set.mem_singleton_iff]
          exact ⟨fun h => h.2, fun h => by subst h; exact ⟨hx, rfl⟩⟩
        rw [hset, ofSet_mult_of_mem hx, Set.ncard_singleton]
        exact ⟨Set.finite_singleton x, rfl⟩
      · have hset : {p ∈ Y | (Homeomorph.refl E4) p + 0 = x} = ∅ := by
          ext p
          simp only [Set.mem_sep_iff, Homeomorph.refl_apply, add_zero, Set.mem_empty_iff_false,
            iff_false, not_and]
          rintro hp rfl
          exact hx hp
        rw [hset, ofSet_mult_of_notMem hx, Set.ncard_empty]
        exact ⟨Set.finite_empty, rfl⟩
    have hpair := deformed_simplex_pair_density Λ fam Y p₀ hY'_sub hY_sep
      (Homeomorph.refl E4) le_rfl (by norm_num) (fun p q => by simp) hvol_id
      (CountingConfig.ofSet Y hY) hdens hmoved_id
    have hr_eq : (1 : ℝ) + 3 * 0 = 1 := by norm_num
    rw [hr_eq] at hpair
    have hcount_eq : ∀ R : ℝ,
        (CountingConfig.ofSet Y hY).orderedPairCountLe R 1 =
          (CountingConfig.ofSet Y hY).orderedUnitPairCount R := by
      intro R
      unfold CountingConfig.orderedPairCountLe CountingConfig.orderedUnitPairCount
      dsimp only
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      rw [Set.Finite.mem_toFinset] at hx hy
      have hxY : x ∈ Y := ofSet_mult_ne_zero_iff.mp hx.2
      have hyY : y ∈ Y := ofSet_mult_ne_zero_iff.mp hy.2
      rw [ofSet_mult_of_mem hxY, ofSet_mult_of_mem hyY]
      by_cases hxy : x = y
      · subst hxy
        simp
      · have hge1 : 1 ≤ ‖x - y‖ := hY_sep x hxY y hyY hxy
        by_cases hle1 : ‖x - y‖ ≤ 1
        · have heq1 : ‖x - y‖ = 1 := le_antisymm hle1 hge1
          simp [hle1, heq1, hxy]
        · have hne1 : ‖x - y‖ ≠ 1 := fun h => hle1 h.le
          simp [hle1, hne1]
    have hdens_eq : (CountingConfig.ofSet Y hY).lowerPairDensityLe 1 =
        (CountingConfig.ofSet Y hY).lowerUnitPairDensity := by
      unfold CountingConfig.lowerPairDensityLe CountingConfig.lowerUnitPairDensity
      simp_rw [hcount_eq]
    rwa [hdens_eq] at hpair

/-- **Theorem 1 (Deformed version with bi-Lipschitz homeomorphism `F` and bounded shifts).** -/
theorem theorem_1_homeomorphism_proof
    (hG : InputG) (hAH : InputAH) (hAJ : InputAJ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (Y : Set E4) (hY : IsLocallyFiniteSet Y)
        (F : E4 ≃ₜ E4) (hFY : IsLocallyFiniteSet (F '' Y))
        (X : CountingConfig),
        (CountingConfig.ofSet Y hY).HasDensity (1 / 2) →
        SatisfiesCond1Set Y →
        (∀ p q : E4, (1 - ε) * ‖p - q‖ ≤ ‖F p - F q‖ ∧ ‖F p - F q‖ ≤ (1 + ε) * ‖p - q‖) →
        Tendsto (fun R : ℝ => volume.real (F ⁻¹' Metric.ball (0 : E4) R) /
            volume.real (Metric.ball (0 : E4) R)) atTop (nhds 1) →
        (CountingConfig.ofSet (F '' Y) hFY).HasDensity (1 / 2) →
        MovedFrom X Y F ε →
        (∀ a : ℝ, 0 < a → D4Config.gaussianEnergy a ≤ X.gaussianEnergy a) ∧
        (X.IsPeriodic → (∃ a : ℝ, 0 < a ∧ X.gaussianEnergy a = D4Config.gaussianEnergy a) →
          X.IsRigidCopyOfD4) := by
  obtain ⟨ε₀, hε₀_pos, hAH_spec⟩ := hAH.exists_eps
  let ε : ℝ := min ε₀ (1 / 40)
  have hε_pos : 0 < ε := lt_min hε₀_pos (by norm_num)
  have hε_le_AH : ε ≤ ε₀ := min_le_left ε₀ (1 / 40)
  have hε_small : ε ≤ 1 / 40 := min_le_right ε₀ (1 / 40)
  refine ⟨ε, hε_pos, ?_⟩
  intro Y hY F hFY X hdensY hcondY hFlip hFvol hdensFY hmoved
  have hY_sep : ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → 1 ≤ ‖p - q‖ := by
    intro p hp q hq hne
    obtain ⟨n, hn1, hsq⟩ := exact_integrality_proof Y hY hdensY hcondY p hp q hq hne
    have h1 : (1 : ℝ) ≤ ‖p - q‖ ^ 2 := by
      rw [hsq]
      exact_mod_cast hn1
    nlinarith [norm_nonneg (p - q)]
  have hXdens : X.HasDensity (1 / 2) :=
    density_moved_of_sep Y hY_sep F hFY hε_pos.le hε_small hFlip hdensFY X hmoved
  obtain ⟨p₀, _hp₀, Λ, hdisc, hlat, hY'_sub, hcov, hnorm_int, hinner_int⟩ :=
    construct_lattice_of_cond1 Y hY hdensY hcondY
  haveI : DiscreteTopology Λ := hdisc
  haveI : IsZLattice ℝ Λ := hlat
  rcases lattice_P4_or_unit_simplices hG Λ hcov hnorm_int hinner_int with ⟨U, hU⟩ | hfam
  · let P' : Set E4 := (fun v => p₀ + U v) '' P4
    let V : Set E4 := F '' P'
    have hY_sub_P' : Y ⊆ P' := by
      intro p hp
      have hp' : p - p₀ ∈ (Λ : Set E4) := hY'_sub ⟨p, hp, rfl⟩
      rcases hU hp' with ⟨w, hwP4, hUw⟩
      exact ⟨w, hwP4, by dsimp only; rw [hUw, add_sub_cancel]⟩
    have hV : IsLocallyFiniteSet V :=
      deformed_P4_locallyFinite p₀ U F (by linarith : ε < 1) (fun p q => (hFlip p q).1)
    have hV_dens : (CountingConfig.ofSet V hV).HasDensity 2 :=
      deformed_P4_hasDensity_two p₀ U F hV hε_pos.le hε_small hFlip hFvol
    have hV_nb : ∀ v ∈ V,
        (CountingConfig.ofSet V hV).NeighborDistBounds v (1 - ε₀) (1 + ε₀) :=
      deformed_P4_neighborDistBounds p₀ U F hV hε_pos.le hε_small hε_le_AH hFlip
    have hX_disp : DisplacedFromGrid X V ε₀ :=
      displacedFromGrid_of_movedFrom hY_sub_P' hε_le_AH hmoved
    exact hAH_spec V hV X hV_dens hV_nb hX_disp hXdens
  · rcases hfam with ⟨fam⟩
    have hpair1 := deformed_simplex_pair_density Λ fam Y p₀ hY'_sub hY_sep F
      hε_pos.le hε_small hFlip hFvol X hXdens hmoved
    have hpair2 : X.lowerPairDensityLe (1 + 3 * ε) ≤ X.lowerPairDensityLe (110 / 100) :=
      lowerPairDensityLe_mono X (by linarith)
    have hclose : ENNReal.ofReal (90 / 100 : ℝ) < X.lowerPairDensityLe (110 / 100) :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by norm_num)) (lt_of_lt_of_le hpair1 hpair2)
    have hstrict := hAJ.strict_excess_of_close_pairs X hXdens hclose
    exact ⟨fun a ha => (hstrict a ha).le,
      fun _ ⟨a, ha, heq⟩ => False.elim ((hstrict a ha).ne' heq)⟩

end IntegralSquaredDist
