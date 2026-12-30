-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
public import HalfGrid.Config
public import HalfGrid.Bounds
@[expose] public section

namespace HalfGrid
noncomputable section
open Filter MeasureTheory
open scoped Topology Classical

/-- A bounded ball meets only finitely many lattice sites in any ambient chart. -/
theorem finite_embed_ball (F : E ≃ₜ E) (r : ℝ) : {d : G | ‖F (embed d)‖ < r}.Finite := by
  have he : Topology.IsClosedEmbedding embed := by
    apply Metric.isClosedEmbedding_of_pairwise_le_dist (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
    intro x y h
    rw [dist_eq_norm, ← embed_sub]
    exact sqrt_two_le_embed_norm (sub_ne_zero.mpr h)
  have hc := (F.isClosedEmbedding.comp he).isCompact_preimage (isCompact_closedBall (0 : E) r)
  apply hc.finite_of_discrete.subset
  intro d hd
  exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact le_of_lt hd)

/-- Complete cells selected by their deformed centers. -/
def Ω (F : E ≃ₜ E) (r : ℝ) : Finset G := (finite_embed_ball F (r - 5)).toFinset

@[simp] theorem mem_Ω {F : E ≃ₜ E} {r : ℝ} {d : G} :
    d ∈ Ω F r ↔ ‖F (embed d)‖ < r - 5 := Set.Finite.mem_toFinset _

/-- All sixteen sites of each selected cell, in half-grid coordinates. -/
def W (F : E ≃ₜ E) (r : ℝ) : Finset G := window (Ω F r) labels

/-- Occurrences retained from the ball. -/
def kept (X : Config) (F : E ≃ₜ E) (assign : X.Site → G) (r : ℝ) : Finset X.Site :=
  (X.window r).filter fun i => assign i ∈ W F r

/-- Grid indices counted directly in the deformed ball. -/
def gridBall (F : E ≃ₜ E) (r : ℝ) : Finset G :=
  (finite_embed_ball ((Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).trans F) r).toFinset

@[simp] theorem mem_gridBall {F : E ≃ₜ E} {r : ℝ} {x : G} :
    x ∈ gridBall F r ↔ ‖F ((1 / 2 : ℝ) • embed x)‖ < r := Set.Finite.mem_toFinset _

theorem W_card (F : E ≃ₜ E) (r : ℝ) : (W F r).card = (Ω F r).card * 16 := by
  unfold W window
  rw [Finset.card_image_of_injOn, Finset.card_product, labels_card]
  rintro ⟨d, h⟩ h₁ ⟨e, k⟩ h₂ he
  change d + d + h = e + e + k at he
  have hh : h = k := (reps_labels (d + d + h)).unique
    ⟨(Finset.mem_product.mp h₁).2, d, add_comm _ _⟩
    ⟨(Finset.mem_product.mp h₂).2, e, he.trans (add_comm _ _)⟩
  subst k
  have hd := add_right_cancel he
  have : d = e := by
    funext j
    have hj : d j + d j = e j + e j := congrFun hd j
    omega
  rw [this]

theorem volume_ball_pos {r : ℝ} (hr : 0 < r) :
    0 < volume.real (Metric.ball (0 : E) r) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne

private theorem volume_ball_scale {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball (0 : E) r) =
      r ^ Module.finrank ℝ E * volume.real (Metric.ball (0 : E) 1) := by
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
    Measure.addHaar_real_closedBall volume _ hr.le]

/-- A fixed shift of the radius has asymptotically no effect on ball volume. -/
theorem volume_ratio_shift (c : ℝ) :
    Tendsto (fun r : ℝ => volume.real (Metric.ball (0 : E) (r - c)) /
      volume.real (Metric.ball (0 : E) r)) atTop (𝓝 1) := by
  have h : Tendsto (fun r : ℝ => 1 - c / r) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := c) |>.div_atTop
      (tendsto_id (x := (atTop : Filter ℝ)))).const_sub 1
  have hp := h.pow (Module.finrank ℝ E)
  rw [one_pow] at hp
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop c, eventually_gt_atTop (0 : ℝ)] with r hc hr
  rw [volume_ball_scale (sub_pos.mpr hc), volume_ball_scale hr,
    mul_div_mul_right _ _ (volume_ball_pos zero_lt_one).ne', ← div_pow,
    sub_div, div_self hr.ne']

/-- Shift the counting radius while retaining the original normalizing volume. -/
theorem density_shift {f : ℝ → ℝ} {q : ℝ}
    (h : Tendsto (fun r => f r / volume.real (Metric.ball (0 : E) r)) atTop (𝓝 q))
    (c : ℝ) :
    Tendsto (fun r => f (r - c) / volume.real (Metric.ball (0 : E) r)) atTop (𝓝 q) := by
  have hs : Tendsto (fun r : ℝ => r - c) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b + c)] with r hr using le_sub_iff_add_le.mpr hr
  have ht := (h.comp hs).mul (volume_ratio_shift c)
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop c] with r hr
  exact div_mul_div_cancel₀ (volume_ball_pos (sub_pos.mpr hr)).ne'

/-- The quotient of two counts with the same normalizing volume. -/
theorem density_div {f g : ℝ → ℝ} {p q : ℝ}
    (hf : Tendsto (fun r => f r / volume.real (Metric.ball (0 : E) r)) atTop (𝓝 p))
    (hg : Tendsto (fun r => g r / volume.real (Metric.ball (0 : E) r)) atTop (𝓝 q))
    (hq : q ≠ 0) :
    Tendsto (fun r => f r / g r) atTop (𝓝 (p / q)) := by
  refine (hf.div hg hq).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact div_div_div_cancel_right₀ (volume_ball_pos hr).ne' _ _

variable {F : E ≃ₜ E} {τ : ℝ} {X : Config} {assign : X.Site → G}

theorem gridBall_density
    (hV : SetHasDensity (Set.range fun x : G => F ((1 / 2 : ℝ) • embed x)) 8) :
    Tendsto (fun r => ((gridBall F r).card : ℝ) / volume.real (Metric.ball (0 : E) r))
      atTop (𝓝 8) := by
  let g := fun x : G => F ((1 / 2 : ℝ) • embed x)
  have hg : Function.Injective g :=
    F.injective.comp ((Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).injective.comp
      embed_injective)
  refine hV.2.congr fun r => ?_
  have he : Set.range g ∩ Metric.ball (0 : E) r = g '' (gridBall F r : Set G) := by
    ext p
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, mem_gridBall.mpr (by simpa only [Metric.mem_ball, dist_zero_right] using hx), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, Metric.mem_ball.mpr (by rw [dist_zero_right]; exact mem_gridBall.mp hx)⟩
  change ((Set.range g ∩ Metric.ball (0 : E) r).ncard : ℝ) / _ = _
  rw [he, Set.ncard_image_of_injective _ hg, Set.ncard_coe_finset]

section Geometry

variable (hτ : τ ≤ 1 / 100) (hF : Distortion τ F)
include hτ hF

private theorem chart_upper (u w : E) :
    ‖F u - F w‖ ≤ 2 * ‖u - w‖ :=
  (hF u w).2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- Every site of a cell stays within two of its deformed center. -/
theorem cell_site_dist_le (d : G) {h : G} (hh : h ∈ labels) :
    ‖F ((1 / 2 : ℝ) • embed (d + d + h)) - F (embed d)‖ ≤ 2 := by
  refine (chart_upper hτ hF _ _).trans ?_
  rw [embed_add, embed_add, ← two_smul ℝ, smul_add, smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith [label_norm_le hh]

theorem gridBall_subset_W (r : ℝ) : gridBall F (r - 8) ⊆ W F r := by
  intro x hx
  obtain ⟨h, ⟨hh, d, hd⟩, _⟩ := reps_labels x
  rw [add_comm] at hd
  subst x
  refine Finset.mem_image.mpr ⟨(d, h), Finset.mem_product.mpr ⟨mem_Ω.mpr ?_, hh⟩, rfl⟩
  have hl := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans (cell_site_dist_le hτ hF d hh))).1
  linarith [mem_gridBall.mp hx]

theorem W_subset_gridBall_inner (r : ℝ) : W F r ⊆ gridBall F (r - 3) := by
  intro x hx
  obtain ⟨⟨d, h⟩, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hd, hh⟩ := Finset.mem_product.mp hp
  have hu := (norm_sub_norm_le _ _).trans (cell_site_dist_le hτ hF d hh)
  apply mem_gridBall.mpr
  change ‖F ((1 / 2 : ℝ) • embed (d + d + h))‖ < r - 3
  linarith [mem_Ω.mp hd]

theorem W_subset_gridBall (r : ℝ) : W F r ⊆ gridBall F r := by
  intro x hx
  exact mem_gridBall.mpr ((mem_gridBall.mp (W_subset_gridBall_inner hτ hF r hx)).trans
    (by linarith))

variable (ha : ∀ i, ‖X.pos i - F ((1 / 2 : ℝ) • embed (assign i))‖ ≤ τ)
include ha

theorem mem_window_of_assign_mem_W {r : ℝ} {i : X.Site} (hi : assign i ∈ W F r) :
    i ∈ X.window r := by
  apply Config.mem_window.mpr
  linarith [mem_gridBall.mp (W_subset_gridBall_inner hτ hF r hi),
    (norm_sub_norm_le _ _).trans (ha i)]

theorem mem_kept {r : ℝ} {i : X.Site} : i ∈ kept X F assign r ↔ assign i ∈ W F r :=
  ⟨fun hi => (Finset.mem_filter.mp hi).2,
    fun hi => Finset.mem_filter.mpr ⟨mem_window_of_assign_mem_W hτ hF ha hi, hi⟩⟩

theorem window_subset_kept (r : ℝ) : X.window (r - 9) ⊆ kept X F assign r := by
  intro i hi
  apply (mem_kept hτ hF ha).mpr
  apply gridBall_subset_W hτ hF r
  apply mem_gridBall.mpr
  linarith [Config.mem_window.mp hi, (abs_le.mp ((abs_norm_sub_norm_le _ _).trans (ha i))).1]

end Geometry

theorem density_squeeze {α : Type*} {A B : ℝ → Finset α} {q c : ℝ}
    (h : Tendsto (fun r => ((A r).card : ℝ) / volume.real (Metric.ball (0 : E) r))
      atTop (𝓝 q))
    (hl : ∀ r, A (r - c) ⊆ B r) (hu : ∀ r, B r ⊆ A r) :
    Tendsto (fun r => ((B r).card : ℝ) / volume.real (Metric.ball (0 : E) r))
      atTop (𝓝 q) := by
  refine (density_shift h c).squeeze h (fun r => ?_) (fun r => ?_)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (hl r)))
      measureReal_nonneg
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (hu r)))
      measureReal_nonneg

theorem kept_subset_window (X : Config) (F : E ≃ₜ E) (assign : X.Site → G) (r : ℝ) :
    kept X F assign r ⊆ X.window r := Finset.filter_subset _ _

theorem kept_density (hτ : τ ≤ 1 / 100) (hF : Distortion τ F)
    (ha : ∀ i, ‖X.pos i - F ((1 / 2 : ℝ) • embed (assign i))‖ ≤ τ)
    (hX : X.HasDensity (1 / 2)) :
    Tendsto (fun r => ((kept X F assign r).card : ℝ) / volume.real (Metric.ball (0 : E) r))
      atTop (𝓝 (1 / 2)) :=
  density_squeeze hX (window_subset_kept hτ hF ha) (kept_subset_window X F assign)

theorem W_density (hτ : τ ≤ 1 / 100) (hF : Distortion τ F)
    (hV : SetHasDensity (Set.range fun x : G => F ((1 / 2 : ℝ) • embed x)) 8) :
    Tendsto (fun r => ((W F r).card : ℝ) / volume.real (Metric.ball (0 : E) r))
      atTop (𝓝 8) :=
  density_squeeze (gridBall_density hV) (gridBall_subset_W hτ hF) (W_subset_gridBall hτ hF)

/-- There is one center for each sixteen sites of the complete-cell window. -/
theorem Ω_density (hτ : τ ≤ 1 / 100) (hF : Distortion τ F)
    (hV : SetHasDensity (Set.range fun x : G => F ((1 / 2 : ℝ) • embed x)) 8) :
    Tendsto (fun r => ((Ω F r).card : ℝ) / volume.real (Metric.ball (0 : E) r))
      atTop (𝓝 (1 / 2)) := by
  have ht := (W_density hτ hF hV).div_const 16
  rw [show (8 : ℝ) / 16 = 1 / 2 by norm_num] at ht
  refine ht.congr fun r => ?_
  rw [W_card, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- A fixed-width strip of a nested family of finite sets has zero density. -/
theorem density_strip {α : Type*} [DecidableEq α] {A : ℝ → Finset α} {q c : ℝ}
    (h : Tendsto (fun r => ((A r).card : ℝ) / volume.real (Metric.ball (0 : E) r))
      atTop (𝓝 q))
    (hm : Monotone A) (hc : 0 ≤ c) :
    Tendsto (fun r => ((A r \ A (r - c)).card : ℝ) / volume.real (Metric.ball (0 : E) r))
      atTop (𝓝 0) := by
  have ht := h.sub (density_shift h c)
  rw [sub_self] at ht
  refine ht.congr fun r => ?_
  have hs : A (r - c) ⊆ A r := hm (sub_le_self r hc)
  rw [Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs), sub_div]

/-- Strip estimates relative to any count of nonzero limiting density. -/
theorem strip_subset_div_tendsto {α : Type*} [DecidableEq α] {A B : ℝ → Finset α}
    {g : ℝ → ℝ} {p q c : ℝ}
    (h : Tendsto (fun r => ((A r).card : ℝ) / volume.real (Metric.ball (0 : E) r))
      atTop (𝓝 p))
    (hm : Monotone A) (hc : 0 ≤ c) (hb : ∀ r, B r ⊆ A r \ A (r - c))
    (hg : Tendsto (fun r => g r / volume.real (Metric.ball (0 : E) r)) atTop (𝓝 q))
    (hq : q ≠ 0) :
    Tendsto (fun r => ((B r).card : ℝ) / g r) atTop (𝓝 0) := by
  have hB : Tendsto (fun r => ((B r).card : ℝ) / volume.real (Metric.ball (0 : E) r))
      atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze (density_strip h hm hc)
      (fun _ => div_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
      (fun r => div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (hb r)))
        measureReal_nonneg)
  simpa only [zero_div] using density_div hB hg hq

theorem Ω_mono (F : E ≃ₜ E) : Monotone (Ω F) := by
  intro r s hrs d hd
  exact mem_Ω.mpr ((mem_Ω.mp hd).trans_le (by gcongr))

/-- The center windows exhaust the lattice, independently of the density hypothesis. -/
theorem Ω_tendsto_atTop (F : E ≃ₜ E) : Tendsto (Ω F) atTop atTop := by
  apply (Ω_mono F).tendsto_atTop_finset
  intro d
  exact ⟨‖F (embed d)‖ + 6, mem_Ω.mpr (by linarith)⟩

theorem Ω_card_tendsto_atTop (F : E ≃ₜ E) :
    Tendsto (fun r => (Ω F r).card) atTop atTop :=
  tendsto_card_atTop_atTop.comp (Ω_tendsto_atTop F)

theorem gridBall_mono (F : E ≃ₜ E) : Monotone (gridBall F) := by
  intro r s hrs x hx
  exact mem_gridBall.mpr ((mem_gridBall.mp hx).trans_le hrs)

theorem Config.window_mono (X : Config) : Monotone X.window := by
  intro r s hrs i hi
  exact Config.mem_window.mpr ((Config.mem_window.mp hi).trans_le hrs)

section Boundary

variable (hτ : τ ≤ 1 / 100) (hF : Distortion τ F)
include hτ hF

private theorem chart_add_le (u w : E) : ‖F (u + w)‖ ≤ ‖F u‖ + 2 * ‖w‖ := by
  have h := (norm_sub_norm_le _ _).trans (chart_upper hτ hF (u + w) u)
  rw [add_sub_cancel_left] at h
  linarith

/-- A center can exit under translation only in the outer strip of the center window. -/
theorem Ω_boundary_subset (v : G) (r : ℝ) :
    ((Ω F r).filter fun d => d + v ∉ Ω F r) ⊆ Ω F r \ Ω F (r - 2 * ‖embed v‖) := by
  intro d hd
  obtain ⟨hd, hv⟩ := Finset.mem_filter.mp hd
  refine Finset.mem_sdiff.mpr ⟨hd, fun hi => hv (mem_Ω.mpr ?_)⟩
  rw [embed_add]
  linarith [mem_Ω.mp hi, chart_add_le hτ hF (embed d) (embed v)]

private theorem add_mem_W_of_inner {x v : G} {r : ℝ}
    (hx : x ∈ gridBall F (r - (8 + ‖embed v‖))) : x + v ∈ W F r := by
  apply gridBall_subset_W hτ hF r
  apply mem_gridBall.mpr
  rw [embed_add, smul_add]
  have h := chart_add_le hτ hF ((1 / 2 : ℝ) • embed x) ((1 / 2 : ℝ) • embed v)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
  linarith [mem_gridBall.mp hx]

/-- Site exits lie in a radial strip of the deformed grid. -/
theorem W_boundary_subset (v : G) (r : ℝ) :
    ((W F r).filter fun x => x + v ∉ W F r) ⊆
      gridBall F r \ gridBall F (r - (8 + ‖embed v‖)) := by
  intro x hx
  obtain ⟨hx, hv⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_sdiff.mpr ⟨W_subset_gridBall hτ hF r hx,
    fun hi => hv (add_mem_W_of_inner hτ hF hi)⟩

/-- The extra unit in the particle strip covers the displacement from the assigned site. -/
theorem kept_boundary_subset
    (ha : ∀ i, ‖X.pos i - F ((1 / 2 : ℝ) • embed (assign i))‖ ≤ τ) (v : G) (r : ℝ) :
    ((kept X F assign r).filter fun i => assign i + v ∉ W F r) ⊆
      X.window r \ X.window (r - (9 + ‖embed v‖)) := by
  intro i hi
  obtain ⟨hi, hv⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_sdiff.mpr ⟨kept_subset_window X F assign r hi,
    fun hin => hv (add_mem_W_of_inner hτ hF (mem_gridBall.mpr ?_))⟩
  linarith [Config.mem_window.mp hin, (abs_le.mp ((abs_norm_sub_norm_le _ _).trans (ha i))).1]

variable (hV : SetHasDensity (Set.range fun x : G => F ((1 / 2 : ℝ) • embed x)) 8)
include hV

theorem Ω_boundary_tendsto (v : G) :
    Tendsto (fun r => (((Ω F r).filter fun d => d + v ∉ Ω F r).card : ℝ) / (Ω F r).card)
      atTop (𝓝 0) :=
  strip_subset_div_tendsto (Ω_density hτ hF hV) (Ω_mono F) (by positivity)
    (Ω_boundary_subset hτ hF v) (Ω_density hτ hF hV) (by norm_num)

theorem W_boundary_tendsto (v : G) :
    Tendsto (fun r => (((W F r).filter fun x => x + v ∉ W F r).card : ℝ) / (Ω F r).card)
      atTop (𝓝 0) :=
  strip_subset_div_tendsto (gridBall_density hV) (gridBall_mono F) (by positivity)
    (W_boundary_subset hτ hF v) (Ω_density hτ hF hV) (by norm_num)

theorem kept_boundary_tendsto
    (ha : ∀ i, ‖X.pos i - F ((1 / 2 : ℝ) • embed (assign i))‖ ≤ τ)
    (hX : X.HasDensity (1 / 2)) (v : G) :
    Tendsto (fun r => (((kept X F assign r).filter fun i => assign i + v ∉ W F r).card : ℝ) /
      (Ω F r).card) atTop (𝓝 0) :=
  strip_subset_div_tendsto hX X.window_mono (by positivity)
    (kept_boundary_subset hτ hF ha v) (Ω_density hτ hF hV) (by norm_num)

theorem kept_card_div_Ω
    (ha : ∀ i, ‖X.pos i - F ((1 / 2 : ℝ) • embed (assign i))‖ ≤ τ)
    (hX : X.HasDensity (1 / 2)) :
    Tendsto (fun r => ((kept X F assign r).card : ℝ) / (Ω F r).card) atTop (𝓝 1) := by
  have ht := density_div (kept_density hτ hF ha hX) (Ω_density hτ hF hV) (by norm_num)
  rwa [div_self (by norm_num : (1 / 2 : ℝ) ≠ 0)] at ht

theorem discarded_card_div_Ω
    (ha : ∀ i, ‖X.pos i - F ((1 / 2 : ℝ) • embed (assign i))‖ ≤ τ)
    (hX : X.HasDensity (1 / 2)) :
    Tendsto (fun r => ((X.window r \ kept X F assign r).card : ℝ) / (Ω F r).card)
      atTop (𝓝 0) := by
  refine strip_subset_div_tendsto hX X.window_mono (c := 9) (by norm_num) ?_
    (Ω_density hτ hF hV) (by norm_num)
  intro r i hi
  obtain ⟨hi, hnot⟩ := Finset.mem_sdiff.mp hi
  exact Finset.mem_sdiff.mpr ⟨hi, fun h => hnot (window_subset_kept hτ hF ha r h)⟩

end Boundary

end
end HalfGrid
