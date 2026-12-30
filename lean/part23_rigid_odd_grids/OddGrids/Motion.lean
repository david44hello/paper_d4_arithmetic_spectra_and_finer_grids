-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Base

/-! # Section 4. Vanishing metric distortion and individual motion -/

@[expose] public section
noncomputable section
namespace OddGrids
open Filter
open scoped InnerProductSpace Topology Classical

private def originLabel : D4 :=
  ⟨0, 0, by simp, by simp⟩

private lemma site_origin (k : ℕ) : site k originLabel = 0 := by
  simp [originLabel, site]

private lemma labels_countable : Countable D4 := by
  apply Set.Countable.to_subtype
  refine (Set.countable_range intVec).mono ?_
  rintro x ⟨z, hz, _⟩
  exact ⟨z, by ext i; exact (hz i).symm⟩

private lemma labels_finite {k : ℕ} (hk : 0 < Real.sqrt k) (R : ℝ) :
    {v : D4 | ‖site k v‖ < R}.Finite := by
  have hfinite : {v : D4 | ‖(v : E4)‖ < R * Real.sqrt k}.Finite :=
    checkerboard.finite _
  refine hfinite.subset ?_
  intro v hv
  change ‖(v : E4)‖ < R * Real.sqrt k
  change ‖site k v‖ < R at hv
  rwa [site, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk),
    ← div_eq_inv_mul, div_lt_iff₀ hk] at hv

private def shiftLabel (u v : D4) : D4 :=
  ⟨(v : E4) + u, by
    obtain ⟨a, ha, hea⟩ := v.property
    obtain ⟨b, hb, heb⟩ := u.property
    refine ⟨a + b, fun i => by simp [ha, hb], ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact hea.add heb⟩

private lemma shift_surjective (u : D4) : Function.Surjective (shiftLabel u) := by
  intro v
  have h : (v : E4) - u ∈ D4 := by
    obtain ⟨a, ha, hea⟩ := v.property
    obtain ⟨b, hb, heb⟩ := u.property
    refine ⟨a - b, fun i => by simp [ha, hb], ?_⟩
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    exact hea.sub heb
  exact ⟨⟨_, h⟩, Subtype.ext (sub_add_cancel _ _)⟩

private lemma site_shift_dist (k : ℕ) (u v w : D4) :
    dist (site k (shiftLabel u v)) (site k (shiftLabel u w)) =
      dist (site k v) (site k w) := by
  simp only [site, shiftLabel, smul_add, dist_add_right]

/-- Twice each coordinate vector is an even-sum label. -/
private def axisLabel (i : Fin 4) : D4 :=
  ⟨EuclideanSpace.single i 2, fun j => if j = i then 2 else 0,
    by intro j; simp [PiLp.single_apply, eq_comm],
    by simp⟩

/-- Polarize the limiting distances based at zero. Normalizing the four axis
images gives a basis in which every limiting label has its original coordinates. -/
private lemma extend_motion {k : ℕ} (hk : 0 < Real.sqrt k) (F : D4 → E4)
    (hd : ∀ v w : D4, dist (F v) (F w) = dist (site k v) (site k w)) :
    ∃ g : E4 ≃ᵢ E4, ∀ v : D4, F v = g (site k v) := by
  let U (v : D4) := F v - F originLabel
  have hnorm (v : D4) : ‖U v‖ = ‖site k v‖ := by
    dsimp only [U]
    rw [← dist_eq_norm, hd, site_origin, dist_zero_right]
  have hinner (v w : D4) : ⟪U v, U w⟫_ℝ = ⟪site k v, site k w⟫_ℝ := by
    have h : ‖U v - U w‖ ^ 2 = ‖site k v - site k w‖ ^ 2 := by
      simp only [U, sub_sub_sub_cancel_right, ← dist_eq_norm, hd]
    rw [norm_sub_sq_real (U v) (U w), norm_sub_sq_real (site k v) (site k w),
      hnorm, hnorm] at h
    linarith
  let c : ℝ := (Real.sqrt k)⁻¹ * 2
  have hc : c ≠ 0 := (mul_pos (inv_pos.mpr hk) (by norm_num : (0 : ℝ) < 2)).ne'
  have haxis (i : Fin 4) : site k (axisLabel i) = EuclideanSpace.single i c := by
    ext j
    simp [site, axisLabel, c, PiLp.single_apply]
  let b (i : Fin 4) := c⁻¹ • U (axisLabel i)
  have hcoord (i : Fin 4) (v : D4) : ⟪b i, U v⟫_ℝ = (site k v) i := by
    dsimp only [b]
    rw [real_inner_smul_left, hinner, haxis, EuclideanSpace.inner_single_left,
      RCLike.conj_to_real, inv_mul_cancel_left₀ hc]
  have hon : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪b i, c⁻¹ • U (axisLabel j)⟫_ℝ = _
    rw [real_inner_smul_right, hcoord, haxis, PiLp.single_apply]
    simp [hc]
  let B : OrthonormalBasis (Fin 4) ℝ E4 :=
    OrthonormalBasis.mk hon (le_of_eq (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin])).symm)
  refine ⟨B.repr.symm.toIsometryEquiv.trans (IsometryEquiv.addRight (F originLabel)), ?_⟩
  intro v
  have hrepr : B.repr (U v) = site k v := by
    ext i
    rw [B.repr_apply_apply]
    simpa only [B, OrthonormalBasis.coe_mk] using hcoord i v
  change F v = B.repr.symm (site k v) + F originLabel
  rw [← hrepr, B.repr.symm_apply_apply]
  exact (sub_add_cancel _ _).symm

/-- A compactly supported tent about a surviving occurrence detects an
occurrence nearby. Only local finiteness of the limit is used to sum the tent. -/
private lemma vague_near {X : ℕ → Config} {Z : Config} (hv : Config.Vague X Z)
    (j : Z.Site) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∃ i : (X n).Site, dist ((X n).pos i) (Z.pos j) < r := by
  let y := Z.pos j
  let f (x : E4) := max 0 (r - dist x y)
  have hc : Continuous f :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hz (x : E4) (hx : r ≤ dist x y) : f x = 0 :=
    max_eq_left (sub_nonpos.mpr hx)
  have hs : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall y r) ?_
    intro x hx
    exact hz x (le_of_not_ge (mt Metric.mem_closedBall.mpr hx))
  have hsum : Summable (fun i : Z.Site => f (Z.pos i)) := by
    apply summable_of_hasFiniteSupport
    refine (Z.finite (r + ‖y‖)).subset fun i hi => ?_
    have hlt : dist (Z.pos i) y < r := lt_of_not_ge fun h => hi (hz _ h)
    have htri := dist_triangle (Z.pos i) y 0
    rw [dist_zero_right, dist_zero_right] at htri
    exact htri.trans_lt (add_lt_add_left hlt _)
  have hpos : 0 < ∑' i : Z.Site, f (Z.pos i) := by
    refine lt_of_lt_of_le ?_ (hsum.le_tsum j (fun _ _ => le_max_left _ _))
    simpa [f, y] using hr
  filter_upwards [(hv f hc hs).eventually (lt_mem_nhds hpos)] with n hn
  by_contra! h
  have hall (i : (X n).Site) : f ((X n).pos i) = 0 := hz _ (h i)
  simp only [hall, tsum_zero, lt_self_iff_false] at hn

private def MotionBounds (k : ℕ) (ε : ℕ → ℝ) (f : ℕ → D4 → E4) : Prop :=
  ∀ n (v w : D4),
    (1 - ε n) * dist (site k v) (site k w) ≤ dist (f n v) (f n w) ∧
    dist (f n v) (f n w) ≤ (1 + ε n) * dist (site k v) (site k w)

private def NearLabels (Z : Config) (f : ℕ → D4 → E4) : Prop :=
  ∀ j : Z.Site, ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, ∃ v, dist (f n v) (Z.pos j) < r

/-- Translate the entire deformed grid. The labels witnessing proximity may
depend on the occurrence, and distinct occurrences may use the same label. -/
private lemma translated_labels {k : ℕ} {ε : ℕ → ℝ} {X : ℕ → Config}
    {t : ℕ → E4} {Z : Config} (hε : Tendsto ε atTop (𝓝 0))
    (hp : ∀ n, Perturbed k (ε n) (X n))
    (hv : Config.Vague (fun n => (X n).translate (t n)) Z) :
    ∃ f, MotionBounds k ε f ∧ NearLabels Z f := by
  choose f hd hmove using hp
  refine ⟨fun n v => f n v + t n, ?_, ?_⟩
  · intro n v w
    rw [dist_add_right]
    exact hd n v v.property w w.property
  · intro j r hr
    filter_upwards [vague_near hv j (half_pos hr),
      hε.eventually (gt_mem_nhds (half_pos hr))] with n hn he
    obtain ⟨i, hi⟩ := hn
    obtain ⟨v, hvD, hm⟩ := hmove n i
    refine ⟨⟨v, hvD⟩, ?_⟩
    change dist ((X n).pos i + t n) (Z.pos j) < r / 2 at hi
    refine lt_of_le_of_lt (dist_triangle _ ((X n).pos i + t n) _) ?_
    rw [dist_add_right, dist_comm (f n v)]
    exact (add_lt_add (hm.trans_lt he) hi).trans_eq (add_halves r)

/-- Reindex each grid by differences from a label near one fixed limit site. -/
private lemma recenter_labels {k : ℕ} {ε : ℕ → ℝ} {f : ℕ → D4 → E4} {Z : Config}
    (hd : MotionBounds k ε f) (hn : NearLabels Z f) (j₀ : Z.Site) :
    ∃ F, MotionBounds k ε F ∧ NearLabels Z F ∧
      ∀ᶠ n in atTop, dist (F n originLabel) (Z.pos j₀) < 1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hn j₀ 1 zero_lt_one)
  let : Nonempty D4 := ⟨originLabel⟩
  choose! u hu using hN
  refine ⟨fun n v => f n (shiftLabel (u n) v), ?_, ?_, ?_⟩
  · intro n v w
    simpa only [site_shift_dist] using hd n (shiftLabel (u n) v) (shiftLabel (u n) w)
  · intro j r hr
    filter_upwards [hn j r hr] with n h
    obtain ⟨v, hv⟩ := h
    obtain ⟨w, rfl⟩ := shift_surjective (u n) v
    exact ⟨w, hv⟩
  · filter_upwards [eventually_ge_atTop N] with n h
    have heq : shiftLabel (u n) originLabel = u n := Subtype.ext (zero_add _)
    rw [heq]
    exact hu n h

/-- Countability of the label set makes the compact product sequentially compact.
The single extracted subsequence works simultaneously on every window. -/
private lemma compact_labels {k : ℕ} {ε : ℕ → ℝ} {f : ℕ → D4 → E4} {y : E4}
    (hε : Tendsto ε atTop (𝓝 0)) (hd : MotionBounds k ε f)
    (hy : ∀ᶠ n in atTop, dist (f n originLabel) y < 1) :
    ∃ (F : D4 → E4) (s : ℕ → ℕ), StrictMono s ∧
      ∀ v, Tendsto (fun n => f (s n) v) atTop (𝓝 (F v)) := by
  let : Countable D4 := labels_countable
  let K (v : D4) := Metric.closedBall y (2 * ‖site k v‖ + 1)
  have hc : IsCompact (Set.pi Set.univ K) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hmem : ∀ᶠ n in atTop, f n ∈ Set.pi Set.univ K := by
    filter_upwards [hy, hε.eventually (gt_mem_nhds zero_lt_one)] with n hn he v _
    apply Metric.mem_closedBall.mpr
    have hu := (hd n v originLabel).2
    rw [site_origin, dist_zero_right] at hu
    have hmul := mul_le_mul_of_nonneg_right (show 1 + ε n ≤ 2 by linarith) (norm_nonneg (site k v))
    exact (dist_triangle _ (f n originLabel) _).trans (add_le_add (hu.trans hmul) hn.le)
  obtain ⟨F, _, s, hs, hF⟩ := hc.tendsto_subseq' hmem.frequently
  exact ⟨F, s, hs, tendsto_pi_nhds.mp hF⟩

private lemma limit_dist {k : ℕ} {ε : ℕ → ℝ} {f : ℕ → D4 → E4} {F : D4 → E4}
    (hε : Tendsto ε atTop (𝓝 0)) (hd : MotionBounds k ε f)
    (hF : ∀ v, Tendsto (fun n => f n v) atTop (𝓝 (F v))) (v w : D4) :
    dist (F v) (F w) = dist (site k v) (site k w) := by
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub hε
  have hu := (tendsto_const_nhds (x := (1 : ℝ))).add hε
  let d := dist (site k v) (site k w)
  have hdist := (hF v).dist (hF w)
  have lower := le_of_tendsto_of_tendsto' (hl.mul_const d) hdist (fun n => (hd n v w).1)
  have upper := le_of_tendsto_of_tendsto' hdist (hu.mul_const d) (fun n => (hd n v w).2)
  exact le_antisymm (by simpa [d] using upper) (by simpa [d] using lower)

/-- Eventually the lower distance bound traps all labels near a given occurrence in
one finite set. The finite set of their limiting images is closed. -/
private lemma limit_site {k : ℕ} {ε : ℕ → ℝ} {f : ℕ → D4 → E4} {F : D4 → E4}
    {Z : Config} {y : E4} (hk : 0 < Real.sqrt k)
    (hε : Tendsto ε atTop (𝓝 0)) (hd : MotionBounds k ε f)
    (hn : NearLabels Z f) (hy : ∀ᶠ n in atTop, dist (f n originLabel) y < 1)
    (hF : ∀ v, Tendsto (fun n => f n v) atTop (𝓝 (F v))) (j : Z.Site) :
    ∃ v, F v = Z.pos j := by
  let R := 2 * (dist (Z.pos j) y + 2)
  let S := {v : D4 | ‖site k v‖ < R}
  have hS : S.Finite := labels_finite hk R
  have hclose : Z.pos j ∈ closure (F '' S) := by
    rw [Metric.mem_closure_iff]
    intro r hr
    have hall : ∀ᶠ n in atTop, ∀ v ∈ S, dist (f n v) (F v) < r / 2 :=
      hS.eventually_all.mpr fun v _ => Metric.tendsto_nhds.mp (hF v) _ (half_pos hr)
    have hnear := hn j (min 1 (r / 2)) (lt_min zero_lt_one (half_pos hr))
    have hsmall := hε.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨n, ⟨v, hv⟩, hb, he, hu⟩ := (hnear.and (hy.and (hsmall.and hall))).exists
    obtain ⟨hv1, hvr⟩ := lt_min_iff.mp hv
    have hvS : v ∈ S := by
      change ‖site k v‖ < 2 * (dist (Z.pos j) y + 2)
      have hl := (hd n v originLabel).1
      rw [site_origin, dist_zero_right] at hl
      have hm := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - ε n by linarith)
        (norm_nonneg (site k v))
      have h₁ := dist_triangle (f n v) (Z.pos j) y
      have h₂ := dist_triangle (f n v) y (f n originLabel)
      rw [dist_comm y (f n originLabel)] at h₂
      linarith only [hm, hl, hv1, h₁, h₂, hb]
    refine ⟨F v, ⟨v, hvS, rfl⟩, ?_⟩
    refine lt_of_le_of_lt (dist_triangle _ (f n v) _) ?_
    rw [dist_comm (Z.pos j)]
    exact (add_lt_add hvr (hu v hvS)).trans_eq (add_halves r)
  rw [(hS.image F).isClosed.closure_eq] at hclose
  obtain ⟨v, _, hv⟩ := hclose
  exact ⟨v, hv⟩

private lemma onGrid_of_motion {k : ℕ} {ε : ℕ → ℝ} {X : ℕ → Config}
    {t : ℕ → E4} {Z : Config} (hk : 0 < Real.sqrt k) (hε : Tendsto ε atTop (𝓝 0))
    (hp : ∀ n, Perturbed k (ε n) (X n))
    (hv : Config.Vague (fun n => (X n).translate (t n)) Z) :
    OnGrid k Z := by
  rcases isEmpty_or_nonempty Z.Site with h | hj
  · exact ⟨IsometryEquiv.refl E4, fun i => isEmptyElim i⟩
  obtain ⟨j₀⟩ := hj
  obtain ⟨f, hd, hn⟩ := translated_labels hε hp hv
  obtain ⟨q, hq, hnear, hb⟩ := recenter_labels hd hn j₀
  obtain ⟨F, s, hs, hF⟩ := compact_labels hε hq hb
  have hsub := hs.tendsto_atTop
  have hd' : MotionBounds k (ε ∘ s) (q ∘ s) := fun n => hq (s n)
  have hn' : NearLabels Z (q ∘ s) := fun j r hr => hsub.eventually (hnear j r hr)
  obtain ⟨g, hg⟩ := extend_motion hk F (limit_dist (hε.comp hsub) hd' hF)
  refine ⟨g, fun j => ?_⟩
  obtain ⟨v, hv⟩ := limit_site hk (hε.comp hsub) hd' hn' (hsub.eventually hb) hF j
  exact ⟨v, v.property, hv.symm.trans (hg v)⟩

/-- Section 4, broad rates. Apply the high-density transfer to the classes
with both errors at most 1 / (n + 1), using exact gap rigidity on the limit grid. -/
theorem broad_of_gap {k : ℕ} (hk : Allowed k) (G : GapReduction) (gap : GapClaim k) :
    BroadClaim k := by
  have hroot : 0 < Real.sqrt k := by
    rcases hk with rfl | rfl <;> positivity
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let C (n : ℕ) := {X : Config | X.HalfDensity ∧ Perturbed k (ε n) X}
  have hlim : GapLimits C := by
    intro n X t Z hn hX hv htb hgap
    have he : Tendsto (ε ∘ n) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hn
    exact gap Z (onGrid_of_motion hroot he (fun i => (hX i).2) hv) htb hgap
  obtain ⟨n, a₀, ha₀, hcomp⟩ := G C (fun _ _ h => h.1) hlim
  exact ⟨ε n, a₀, by unfold ε; positivity, ha₀,
    fun X hp hd => hcomp n le_rfl X ⟨hd, hp⟩⟩

end OddGrids
