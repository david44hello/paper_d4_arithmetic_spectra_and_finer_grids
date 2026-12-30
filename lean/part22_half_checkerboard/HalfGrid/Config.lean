-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
public import HalfGrid.Geometry
@[expose] public section

namespace HalfGrid
noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace Config

@[simp] theorem mem_window {X : Config} {r : ℝ} {i : X.Site} :
    i ∈ X.window r ↔ ‖X.pos i‖ < r := Set.Finite.mem_toFinset _

end Config

theorem eligible_mono {ε δ : ℝ} {X : Config} (h : ε ≤ δ) (hX : Eligible ε X) :
    Eligible δ X := by
  obtain ⟨hd, V, hV, hr, f, hf, hb⟩ := hX
  refine ⟨hd, V, hV, ?_, f, hf, fun i => (hb i).trans h⟩
  intro x hx
  obtain ⟨hx', hl, S, hS, hu⟩ := hr x hx
  refine ⟨hx', fun y hy hne => (sub_le_sub_left h _).trans (hl y hy hne), S, hS, ?_⟩
  intro y hy
  obtain ⟨hy', hne, hd'⟩ := hu y hy
  exact ⟨hy', hne, hd'.trans (by gcongr)⟩

theorem SetHasDensity.nonempty {V : Set E} {q : ℝ} (hV : SetHasDensity V q)
    (hq : q ≠ 0) : V.Nonempty := by
  by_contra h
  have ht := hV.2
  simp only [Set.not_nonempty_iff_eq_empty.mp h, Set.empty_inter, Set.ncard_empty,
    Nat.cast_zero, zero_div] at ht
  exact hq (tendsto_nhds_unique ht tendsto_const_nhds)

private theorem double_dist (x y : E) :
    dist ((2 : ℝ) • x) ((2 : ℝ) • y) = 2 * dist x y := by
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    dist_eq_norm]

private theorem double_spacing : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
  rw [← mul_div_assoc, mul_one, div_eq_iff (by positivity : Real.sqrt 2 ≠ 0),
    ← pow_two, Real.sq_sqrt (by norm_num)]

private theorem double_regular {V : Set E} {ε δ : ℝ} (h : 2 * ε ≤ δ)
    (hr : ∀ x ∈ V, IsGridRegularSet (1 / Real.sqrt 2) ε V x) :
    ∀ x ∈ (fun y => (2 : ℝ) • y) '' V,
      IsGridRegularSet (Real.sqrt 2) δ ((fun y => (2 : ℝ) • y) '' V) x := by
  rintro _ ⟨x, hx, rfl⟩
  have hi : Function.Injective (fun y : E => (2 : ℝ) • y) :=
    (Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)).injective
  obtain ⟨_, hl, S, hc, hu⟩ := hr x hx
  refine ⟨Set.mem_image_of_mem _ hx, ?_, S.image (fun y => (2 : ℝ) • y),
    (Finset.card_image_of_injective _ hi).trans hc, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩ hne
    rw [double_dist]
    have hy' := hl y hy (fun hxy => hne (by rw [hxy]))
    linarith [double_spacing]
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hy', hne, hd⟩ := hu y hy
    refine ⟨Set.mem_image_of_mem _ hy', hi.ne hne, ?_⟩
    rw [double_dist]
    linarith [double_spacing]

private theorem double_finite {V : Set E} (hf : LocallyFiniteSet V) :
    LocallyFiniteSet ((fun x => (2 : ℝ) • x) '' V) := by
  intro r
  refine ((hf (r / 2)).image (fun x => (2 : ℝ) • x)).subset ?_
  rintro _ ⟨⟨x, hx, rfl⟩, hb⟩
  refine ⟨x, ⟨hx, ?_⟩, rfl⟩
  rw [Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hb
  rw [Metric.mem_ball, dist_zero_right]
  linarith

/-- Conjugating the ambient chart by dilation preserves its distortion. -/
private theorem rescale_chart {τ : ℝ} {V : Set E} {T : E ≃ₜ E} (ht : Distortion τ T)
    (hV : Set.range (fun v : G => T (embed v)) = (fun x => (2 : ℝ) • x) '' V) :
    ∃ F : E ≃ₜ E, Distortion τ F ∧
      Set.range (fun v : G => F ((1 / 2 : ℝ) • embed v)) = V := by
  let D : E ≃ₜ E := Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)
  have hd (x : E) : D ((1 / 2 : ℝ) • x) = x := by
    change (2 : ℝ) • ((1 / 2 : ℝ) • x) = x
    rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  refine ⟨D.trans (T.trans D.symm), ?_, ?_⟩
  · intro x y
    have hn (x y : E) : ‖D x - D y‖ = 2 * ‖x - y‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact double_dist x y
    obtain ⟨hl, hu⟩ := ht (D x) (D y)
    rw [hn] at hl hu
    have he := hn (D.symm (T (D x))) (D.symm (T (D y)))
    rw [D.apply_symm_apply, D.apply_symm_apply] at he
    change (1 - τ) * ‖x - y‖ ≤ ‖D.symm (T (D x)) - D.symm (T (D y))‖ ∧
      ‖D.symm (T (D x)) - D.symm (T (D y))‖ ≤ (1 + τ) * ‖x - y‖
    constructor <;> linarith
  · change Set.range (fun v : G => D.symm (T (D ((1 / 2 : ℝ) • embed v)))) = V
    change Set.range (fun v : G => T (embed v)) = D '' V at hV
    simp only [hd]
    change Set.range (D.symm ∘ fun v : G => T (embed v)) = V
    rw [Set.range_comp, hV, Set.image_image]
    simp

/-- The chart retains the whole grid, including all unoccupied points. -/
theorem eligible_grid_chart (hB : ChartB) (τ : ℝ) (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ τ ∧ ∀ X : Config, Eligible ε X →
      ∃ F : E ≃ₜ E, Distortion τ F ∧
        SetHasDensity (Set.range fun v : G => F ((1 / 2 : ℝ) • embed v)) 8 ∧
        ∃ assign : X.Site → G, ∀ i, ‖X.pos i - F ((1 / 2 : ℝ) • embed (assign i))‖ ≤ ε := by
  obtain ⟨δ, hδ, hchart⟩ := hB τ hτ
  refine ⟨min τ (δ / 2), by positivity, min_le_left _ _, ?_⟩
  rintro X ⟨_, V, hV, hr, f, hf, hb⟩
  have h : 2 * min τ (δ / 2) ≤ δ := by linarith [min_le_right τ (δ / 2)]
  obtain ⟨T, ht, he⟩ := hchart _ ((hV.nonempty (by norm_num)).image _)
    (double_finite hV.1) (double_regular h hr)
  obtain ⟨F, hF, hFV⟩ := rescale_chart ht he
  refine ⟨F, hF, hFV.symm ▸ hV, ?_⟩
  have hm (i : X.Site) : ∃ v : G, F ((1 / 2 : ℝ) • embed v) = f i := by
    exact Set.mem_range.mp (hFV.symm ▸ hf i)
  choose assign ha using hm
  exact ⟨assign, fun i => by rw [ha]; exact hb i⟩

theorem eligible_chart (hB : ChartB) (τ : ℝ) (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ τ ∧ ∀ X : Config, Eligible ε X →
      ∃ F : E ≃ₜ E, Distortion τ F ∧
        SetHasDensity (Set.range fun v : G => F ((1 / 2 : ℝ) • embed v)) 8 ∧
        ∃ assign : X.Site → G, ∀ i, ‖X.pos i - F ((1 / 2 : ℝ) • embed (assign i))‖ ≤ τ := by
  obtain ⟨ε, hε, hle, hc⟩ := eligible_grid_chart hB τ hτ
  refine ⟨ε, hε, hle, fun X hX => ?_⟩
  obtain ⟨F, hF, hd, assign, ha⟩ := hc X hX
  exact ⟨F, hF, hd, assign, fun i => (ha i).trans hle⟩

/-- Local finiteness pulls back along a deformation with bounded displacements,
even when many occurrences start at the same site. -/
theorem Config.finite_before_motion {X : Config} {τ : ℝ} (hτ : 0 < τ)
    {F : E → E} (hF : Distortion τ F) (y : X.Site → E)
    (hm : ∀ i, ‖X.pos i - F (y i)‖ ≤ τ) (r : ℝ) : {i | ‖y i‖ < r}.Finite := by
  refine (X.finite (τ + ((1 + τ) * r + ‖F 0‖))).subset ?_
  intro i hi
  change ‖y i‖ < r at hi
  have hu := (hF (y i) 0).2
  rw [sub_zero] at hu
  calc
    ‖X.pos i‖ ≤ ‖X.pos i - F (y i)‖ + ‖F (y i)‖ := norm_le_norm_sub_add _ _
    _ ≤ τ + (‖F (y i) - F 0‖ + ‖F 0‖) := add_le_add (hm i) (norm_le_norm_sub_add _ _)
    _ < τ + ((1 + τ) * r + ‖F 0‖) := by
      gcongr
      exact hu.trans_lt (mul_lt_mul_of_pos_left hi (by positivity))

theorem small_rates : ChartB → SmallAW →
    ∃ ε a₀ : ℝ, 0 < ε ∧ 0 < a₀ ∧
      ∀ X : Config, Eligible ε X → ∀ a : ℝ, 0 < a → a ≤ a₀ → Conclusion X a := by
  rintro hB ⟨τ, a₀, hτ, ha₀, haw⟩
  obtain ⟨ε, hε, _, hc⟩ := eligible_chart hB τ hτ
  refine ⟨ε, a₀, hε, ha₀, fun X hX => ?_⟩
  obtain ⟨F, hF, _, assign, hm⟩ := hc X hX
  let y (i : X.Site) := (1 / 2 : ℝ) • embed (assign i)
  let Y : Config := ⟨X.Site, y, Config.finite_before_motion hτ hF y hm⟩
  exact haw Y (fun i j => half_embed_dist_sq (assign i) (assign j)) F hF X hX.1
    (Equiv.refl X.Site) hm

/-! ### The undeformed example -/

open scoped Pointwise
open Metric

private abbrev RootSpace := Fin 4 → ℝ

private def rootMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; -1, 1, 0, 0; 0, -1, 1, 1; 0, 0, -1, 1]

private theorem rootMatrix_det : rootMatrix.det = 2 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, rootMatrix, Matrix.det_fin_three, Matrix.submatrix_apply]

private theorem rootMatrix_apply (v : G) :
    WithLp.toLp 2 (rootMatrix.mulVecLin (fun i => (v i : ℝ))) = embed v := by
  ext i
  fin_cases i <;>
    norm_num [rootMatrix, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      embed_apply, d4Coords] <;> ring

private abbrev integerPoints : Set RootSpace :=
  ↑(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 4))))

private theorem integerPoints_eq :
    integerPoints = Set.range (fun v : G => fun i => (v i : ℝ)) := by
  ext x
  change x ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 4))) ↔ _
  simp only [Module.Basis.mem_span_iff_repr_mem, Pi.basisFun_repr, Set.mem_range, eq_intCast]
  exact ⟨fun h => by choose v hv using h; exact ⟨v, funext hv⟩,
    fun ⟨v, hv⟩ i => ⟨v i, congrFun hv i⟩⟩

private theorem pullback_ball_bounded (f : RootSpace ≃L[ℝ] E) (r : ℝ) :
    Bornology.IsBounded (f ⁻¹' ball 0 r) := by
  change Bornology.IsBounded (f.symm.symm ⁻¹' ball 0 r)
  rw [← f.symm.image_eq_preimage_symm]
  exact f.symm.toContinuousLinearMap.lipschitzWith.isBounded_image isBounded_ball

private theorem pullback_ball_smul (f : RootSpace ≃L[ℝ] E) {r : ℝ} (hr : 0 < r) :
    r • (f ⁻¹' ball 0 1) = f ⁻¹' ball 0 r := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', Set.mem_preimage, Set.mem_preimage,
    mem_ball, mem_ball, dist_zero_right, dist_zero_right, map_smul, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹), inv_mul_lt_iff₀ hr, mul_one]

private theorem scaled_count_eq (f : RootSpace ≃L[ℝ] E) {r : ℝ} (hr : 0 < r) :
    Nat.card ↥((f ⁻¹' ball 0 1) ∩ r⁻¹ • integerPoints) =
      (f '' integerPoints ∩ ball 0 r).ncard := by
  rw [Set.inter_comm (f '' integerPoints), ← Set.image_preimage_inter,
    Set.ncard_image_of_injective _ f.injective, ← pullback_ball_smul f hr]
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.smulRight hr.ne') ?_
  intro x
  simp only [Set.mem_inter_iff, Equiv.smulRight_apply, Set.smul_mem_smul_set_iff₀ hr.ne',
    Set.mem_inv_smul_set_iff₀ hr.ne']

/-- Lattice counting in the pullback of the Euclidean unit ball, in root coordinates. -/
private theorem linear_image_density (f : RootSpace ≃L[ℝ] E) {q : ℝ} (hq : 0 ≤ q)
    (hv : ∀ s : Set E, MeasurableSet s →
      volume (f ⁻¹' s) = ENNReal.ofReal q * volume s) :
    SetHasDensity (f '' integerPoints) q := by
  constructor
  · intro r
    rw [Set.inter_comm, ← Set.image_preimage_inter]
    exact (ZSpan.setFinite_inter _ (pullback_ball_bounded f r)).image _
  have hfront : volume (frontier (f ⁻¹' ball 0 1)) = 0 := by
    apply measure_mono_null (f.continuous.frontier_preimage_subset _)
    rw [hv _ isClosed_frontier.measurableSet, frontier_ball _ one_ne_zero,
      volume.addHaar_sphere_of_ne_zero _ one_ne_zero, mul_zero]
  have hnest : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y →
      x • (f ⁻¹' ball 0 1) ⊆ y • (f ⁻¹' ball 0 1) := by
    intro x y hx hxy
    rw [pullback_ball_smul f hx, pullback_ball_smul f (hx.trans_le hxy)]
    exact Set.preimage_mono (ball_subset_ball hxy)
  have ht := (tendsto_card_div_pow_atTop_volume' _ (pullback_ball_bounded f 1)
    (measurableSet_ball.preimage f.continuous.measurable) hfront hnest).div_const
      (volume.real (ball (0 : E) 1))
  have hne : volume.real (ball (0 : E) 1) ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top).ne'
  have he : volume.real (f ⁻¹' ball 0 1) = q * volume.real (ball (0 : E) 1) := by
    rw [measureReal_def, hv _ measurableSet_ball, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq]
    rfl
  rw [he, mul_div_cancel_right₀ _ hne] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [scaled_count_eq f hr, Fintype.card_fin, div_div]
  simp only [measureReal_def, volume.addHaar_ball_of_pos _ hr, ENNReal.toReal_mul,
    finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (by positivity : 0 ≤ r ^ 4)]

/-- The density of any positive dilation of the checkerboard. -/
theorem scaled_embed_density (c : ℝ) (hc : 0 < c) :
    SetHasDensity (Set.range fun v : G => c • embed v) (c ^ 4 * 2)⁻¹ := by
  let A := (c • rootMatrix).mulVecLin
  have hd : LinearMap.det A = c ^ 4 * 2 := by
    simp only [A, Matrix.det_mulVecLin, Matrix.det_smul, rootMatrix_det, Fintype.card_fin]
  have hn : LinearMap.det A ≠ 0 := by rw [hd]; positivity
  let f : RootSpace ≃L[ℝ] E := (A.equivOfDetNeZero hn).toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin 4) ℝ).symm
  have hf : f '' integerPoints = Set.range (fun v : G => c • embed v) := by
    rw [integerPoints_eq, ← Set.range_comp]
    congr 1
    funext v
    change WithLp.toLp 2 ((c • rootMatrix).toLin' (fun i => (v i : ℝ))) = _
    rw [map_smul, LinearMap.smul_apply, ← rootMatrix_apply]
    rfl
  rw [← hf]
  apply linear_image_density f (by positivity)
  intro s hs
  change volume (A ⁻¹' (WithLp.toLp 2 ⁻¹' s)) = _
  rw [volume.addHaar_preimage_linearMap hn, hd, abs_of_pos (by positivity),
    (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage hs.nullMeasurableSet]

theorem embed_density : SetHasDensity (Set.range embed) (1 / 2) := by
  simpa [one_div] using scaled_embed_density 1 zero_lt_one

theorem half_grid_density :
    SetHasDensity (Set.range fun v : G => (1 / 2 : ℝ) • embed v) 8 := by
  convert scaled_embed_density (1 / 2) (by norm_num) using 1
  norm_num

/-- One particle per site of the undivided checkerboard. -/
def checkerboard : Config where
  Site := G
  pos := embed
  finite r := by
    refine ((embed_density.1 r).preimage embed_injective.injOn).subset ?_
    intro v hv
    exact ⟨Set.mem_range_self v, mem_ball.mpr (by rw [dist_zero_right]; exact hv)⟩

theorem checkerboard_density : checkerboard.HasDensity (1 / 2) := by
  apply embed_density.2.congr
  intro r
  have hw : Set.range embed ∩ ball 0 r = embed '' {v : G | ‖embed v‖ < r} := by
    ext x
    constructor
    · rintro ⟨⟨v, rfl⟩, hv⟩
      exact ⟨v, by simpa only [Set.mem_ofPred_eq, mem_ball, dist_zero_right] using hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨Set.mem_range_self v, mem_ball.mpr (by rw [dist_zero_right]; exact hv)⟩
  have hf : {v : G | ‖embed v‖ < r}.Finite := checkerboard.finite r
  rw [hw, Set.ncard_image_of_injective _ embed_injective, Set.ncard_eq_toFinset_card _ hf]
  rfl

theorem half_grid_regular :
    ∀ x ∈ Set.range (fun v : G => (1 / 2 : ℝ) • embed v),
      IsGridRegularSet (1 / Real.sqrt 2) 0
        (Set.range fun v : G => (1 / 2 : ℝ) • embed v) x := by
  let g (v : G) := (1 / 2 : ℝ) • embed v
  have hi : Function.Injective g :=
    (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).injective.comp embed_injective
  have hd (v w : G) : dist (g v) (g w) = (1 / 2 : ℝ) * ‖embed (v - w)‖ := by
    dsimp [g]
    rw [dist_eq_norm, ← smul_sub, ← embed_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hs : 1 / Real.sqrt 2 = 1 / 2 * Real.sqrt 2 := by linarith [double_spacing]
  change ∀ x ∈ Set.range g, IsGridRegularSet _ _ (Set.range g) x
  rintro _ ⟨v, rfl⟩
  refine ⟨Set.mem_range_self _, ?_, roots.image (fun w => g (v + w)), ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩ hne
    have hvw : v ≠ w := fun h => hne (by rw [h])
    rw [hd, sub_zero, hs]
    exact mul_le_mul_of_nonneg_left (sqrt_two_le_embed_norm (sub_ne_zero.mpr hvw)) (by norm_num)
  · exact (Finset.card_image_of_injective roots (hi.comp (add_right_injective v))).trans roots_card
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    have he : dist (g v) (g (v + w)) = 1 / Real.sqrt 2 := by
      rw [hd, show v - (v + w) = -w by abel, embed_neg, norm_neg, root_norm hw, hs]
    refine ⟨Set.mem_range_self _, ?_, by rw [he, add_zero]⟩
    exact (dist_pos.mp (he.symm ▸ (by positivity : 0 < 1 / Real.sqrt 2))).symm

theorem checkerboard_eligible {ε : ℝ} (hε : 0 ≤ ε) : Eligible ε checkerboard := by
  apply eligible_mono hε
  refine ⟨checkerboard_density, _, half_grid_density, half_grid_regular, embed, ?_, ?_⟩
  · intro v
    change G at v
    refine ⟨v + v, ?_⟩
    change (1 / 2 : ℝ) • embed (v + v) = embed v
    rw [embed_add, ← two_smul ℝ, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  · intro i
    change ‖embed i - embed i‖ ≤ 0
    simp

theorem exists_eligible {ε : ℝ} (hε : 0 ≤ ε) : ∃ X : Config, Eligible ε X :=
  ⟨checkerboard, checkerboard_eligible hε⟩

theorem checkerboard_rigid : checkerboard.Rigid :=
  ⟨IsometryEquiv.refl E, Equiv.refl G, fun _ => rfl⟩

theorem checkerboard_periodic : checkerboard.Periodic := by
  have hd : LinearMap.det rootMatrix.mulVecLin ≠ 0 := by
    rw [Matrix.det_mulVecLin, rootMatrix_det]
    norm_num
  let f : RootSpace ≃ₗ[ℝ] E :=
    (rootMatrix.mulVecLin.equivOfDetNeZero hd).trans
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toLinearEquiv
  let b := (Pi.basisFun ℝ (Fin 4)).map f
  refine ⟨b, 1, fun _ => 0, Equiv.uniqueProd G (Fin 1), b.linearIndependent, ?_⟩
  intro j n
  change embed n = 0 + latticeShift b n
  rw [zero_add]
  have he := (Pi.basisFun ℝ (Fin 4)).sum_repr (fun i => (n i : ℝ))
  have h := congrArg f he
  simp only [Pi.basisFun_repr, map_sum, map_smul] at h
  exact (rootMatrix_apply n).symm.trans h.symm

end
end HalfGrid
