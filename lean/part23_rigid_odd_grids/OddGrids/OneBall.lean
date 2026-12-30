-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Base

/-!
# Rigidity from a translated checkerboard limit

In §4, a rigid vague limit supplies one regular ball in the original configuration.
We match occurrences in a larger ball so that every neighbor relevant to the
regularity test is accounted for. The final step uses Theorem 2 of H,
*One regular ball forces global rigidity at a Fourier gap in four dimensions*.
-/

@[expose] public section
noncomputable section
namespace OddGrids

open Filter
open scoped Topology Classical

/-! ## The minimum distance and the first shell of the checkerboard -/

private lemma d4_separation (u v : D4) (hne : u ≠ v) :
    Real.sqrt 2 ≤ dist (u : E4) (v : E4) := by
  obtain ⟨z, hz, he⟩ := u.2
  obtain ⟨w, hw, hw'⟩ := v.2
  let d (i : Fin 4) := z i - w i
  have hpos : 0 < ∑ i, d i ^ 2 := by
    have hdiff : ∃ i, z i ≠ w i := by
      by_contra! h
      apply hne
      ext i
      rw [hz, hw, h]
    obtain ⟨i, hi⟩ := hdiff
    exact (sq_pos_of_ne_zero (sub_ne_zero.mpr hi)).trans_le
      (Finset.single_le_sum (f := fun j => d j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  -- A square and its base have the same parity.
  have hpar : 2 ∣ ∑ i, d i ^ 2 := by
    have heven : Even (∑ i, d i) := by
      simp only [d, Finset.sum_sub_distrib]
      exact he.sub hw'
    have hsub : 2 ∣ ∑ i, (d i ^ 2 - d i) := by
      apply Finset.dvd_sum
      intro i _
      simpa [sq, mul_sub] using even_iff_two_dvd.mp (Int.even_mul_pred_self (d i))
    rw [Finset.sum_sub_distrib] at hsub
    simpa using dvd_add hsub (even_iff_two_dvd.mp heven)
  have hmin : 2 ≤ ∑ i, d i ^ 2 := by omega
  refine Real.sqrt_le_iff.mpr ⟨dist_nonneg, ?_⟩
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hz, hw]
  unfold d at hmin
  exact_mod_cast hmin

private lemma d4_neighbors (u : D4) :
    ∃ F : Finset D4, F.card = 24 ∧ ∀ v ∈ F, dist (u : E4) (v : E4) = Real.sqrt 2 := by
  obtain ⟨zu, hzu, huev⟩ := u.2
  -- The six choices of two nonzero coordinates each give four sign patterns.
  let roots : Finset (Fin 4 → ℤ) :=
    { ![1, 1, 0, 0], ![1, -1, 0, 0], ![-1, 1, 0, 0], ![-1, -1, 0, 0],
      ![1, 0, 1, 0], ![1, 0, -1, 0], ![-1, 0, 1, 0], ![-1, 0, -1, 0],
      ![1, 0, 0, 1], ![1, 0, 0, -1], ![-1, 0, 0, 1], ![-1, 0, 0, -1],
      ![0, 1, 1, 0], ![0, 1, -1, 0], ![0, -1, 1, 0], ![0, -1, -1, 0],
      ![0, 1, 0, 1], ![0, 1, 0, -1], ![0, -1, 0, 1], ![0, -1, 0, -1],
      ![0, 0, 1, 1], ![0, 0, 1, -1], ![0, 0, -1, 1], ![0, 0, -1, -1] }
  have hcard24 : roots.card = 24 := by decide
  have hroot_props : ∀ r ∈ roots, Even (∑ i : Fin 4, r i) ∧ (∑ i : Fin 4, r i ^ 2) = 2 := by
    intro r hr
    have h1 : (∑ i : Fin 4, r i) % 2 = 0 ∧ (∑ i : Fin 4, r i ^ 2) = 2 := by
      revert r hr; decide
    exact ⟨Int.even_iff.mpr h1.1, h1.2⟩
  let mkV (r : Fin 4 → ℤ) (hr : r ∈ roots) : D4 :=
    ⟨(u : E4) + intVec r, ⟨fun i => zu i + r i, fun i => by simp [hzu i, intVec], by
      simp only [Finset.sum_add_distrib]
      exact huev.add (hroot_props r hr).1⟩⟩
  let F : Finset D4 := roots.attach.image fun r => mkV r.1 r.2
  have hinj : Function.Injective fun r : {r // r ∈ roots} => mkV r.1 r.2 := by
    intro r₁ r₂ h
    ext i
    have h1 := congr_arg (fun x : D4 => (x : E4) i) h
    simp only [mkV, PiLp.add_apply, intVec] at h1
    have h2 : (r₁.1 i : ℝ) = (r₂.1 i : ℝ) := by linarith
    exact_mod_cast h2
  refine ⟨F, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hcard24]
  intro v hv
  obtain ⟨⟨r, hr⟩, _, rfl⟩ := Finset.mem_image.mp hv
  symm
  refine (Real.sqrt_eq_iff_eq_sq (by norm_num) dist_nonneg).mpr ?_
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  have heq : ∑ i : Fin 4, ‖((u : E4) - ((u : E4) + intVec r)) i‖ ^ 2 =
      ((∑ i : Fin 4, r i ^ 2 : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [intVec, Real.norm_eq_abs]
  rw [heq, (hroot_props r hr).2]
  norm_num

/-! ## Matching occurrences under vague convergence -/

private lemma mem_window {X : Config} {r : ℝ} {i : X.Site} :
    i ∈ X.window r ↔ ‖X.pos i‖ < r := by
  simp [Config.window]

private lemma sqrt_two_gt_one : 1 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- A test function supported near an isolated site detects a nearby occurrence. -/
private lemma eventually_near {Z : ℕ → Config} {Y : Config} (hv : Config.Vague Z Y)
    (hsep : ∀ j k : Y.Site, j ≠ k → Real.sqrt 2 ≤ dist (Y.pos j) (Y.pos k))
    (j : Y.Site) {δ : ℝ} (hδ : 0 < δ) (hsmall : δ < 1) :
    ∀ᶠ n in atTop, ∃ i : (Z n).Site, dist ((Z n).pos i) (Y.pos j) < δ := by
  obtain ⟨f, hf₁, hf₀, hfc, _⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := Y.pos j)) (Metric.isOpen_ball (x := Y.pos j) (ε := δ)).isClosed_compl
    (Set.disjoint_left.mpr fun _ hx hx' => hx' (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hδ) hx))
  have hsum : ∑' k : Y.Site, f (Y.pos k) = 1 := by
    rw [tsum_eq_sum (s := {j}), Finset.sum_singleton]
    · exact hf₁ (Set.mem_singleton _)
    intro k hk
    have hkj : k ≠ j := by simpa using hk
    exact hf₀ (show Y.pos k ∉ Metric.ball (Y.pos j) δ from
      not_lt.mpr ((hsmall.trans sqrt_two_gt_one).le.trans (hsep k j hkj)))
  have hlim := hv f f.continuous hfc
  rw [hsum] at hlim
  filter_upwards [hlim.eventually (lt_mem_nhds zero_lt_one)] with n hn
  by_contra! hnone
  have hall : ∀ i : (Z n).Site, f ((Z n).pos i) = 0 :=
    fun i => hf₀ (show (Z n).pos i ∉ Metric.ball (Y.pos j) δ from not_lt.mpr (hnone i))
  simp only [hall, tsum_zero, lt_self_iff_false] at hn

/-- A cutoff equal to one on the smaller ball bounds its eventual count by the
limit count in the larger open ball, even when the outer sphere contains sites. -/
private lemma eventually_card_le {Z : ℕ → Config} {Y : Config} (hv : Config.Vague Z Y)
    {s R : ℝ} (hs : s < R) :
    ∀ᶠ n in atTop, ((Z n).window s).card ≤ (Y.window R).card := by
  obtain ⟨f, hf₁, hf₀, hfc, hf⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_closedBall (0 : E4) s) (Metric.isOpen_ball (x := (0 : E4)) (ε := R)).isClosed_compl
    (Set.disjoint_left.mpr fun _ hx hx' => hx' (Metric.closedBall_subset_ball hs hx))
  have hsum (W : Config) : ∑' i : W.Site, f (W.pos i) = ∑ i ∈ W.window R, f (W.pos i) := by
    refine tsum_eq_sum fun i hi => hf₀ ?_
    simpa [Metric.mem_ball, mem_window] using hi
  have hlim := hv f f.continuous hfc
  have hlt : ∑' j : Y.Site, f (Y.pos j) < ((Y.window R).card : ℝ) + 1 := by
    rw [hsum]
    calc
      _ ≤ ∑ _j ∈ Y.window R, (1 : ℝ) := Finset.sum_le_sum fun _ _ => (hf _).2
      _ < _ := by simp
  filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with n hn
  have hsub : (Z n).window s ⊆ (Z n).window R := fun _ hi =>
    mem_window.mpr ((mem_window.mp hi).trans hs)
  have hle : (((Z n).window s).card : ℝ) ≤ ∑' i : (Z n).Site, f ((Z n).pos i) := by
    rw [hsum]
    calc
      _ = ∑ _i ∈ (Z n).window s, (1 : ℝ) := by simp
      _ = ∑ i ∈ (Z n).window s, f ((Z n).pos i) := by
        refine Finset.sum_congr rfl fun i hi => (hf₁ ?_).symm
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (mem_window.mp hi).le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (hf _).1
  exact Nat.le_of_lt_succ (by exact_mod_cast hle.trans_lt hn)

/-- Match every limit site inside radius R injectively. The image contains all
occurrences inside radius R - 1, including any with coincident positions. -/
private lemma eventually_match {Z : ℕ → Config} {Y : Config} (hv : Config.Vague Z Y)
    (hsep : ∀ j k : Y.Site, j ≠ k → Real.sqrt 2 ≤ dist (Y.pos j) (Y.pos k))
    (R : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hsmall : ρ < 1 / 4) :
    ∀ᶠ n in atTop, ∃ f : ↥(Y.window R) ↪ (Z n).Site,
      (∀ j, dist ((Z n).pos (f j)) (Y.pos j.1) < ρ) ∧
      ∀ i : (Z n).Site, ‖(Z n).pos i‖ < R - 1 → ∃ j, f j = i := by
  let F := Y.window R
  -- Choose a common margin for the finitely many sites strictly inside R.
  have hmargin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j : F, δ < (R - ‖Y.pos j.1‖) / 2 := by
    refine eventually_all.mpr fun j => ?_
    exact nhdsWithin_le_nhds (gt_mem_nhds (half_pos (sub_pos.mpr (mem_window.mp j.2))))
  have hint : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioo 0 ρ := Ioo_mem_nhdsGT hρ
  obtain ⟨δ, ⟨hδ, hδρ⟩, hbuf⟩ := (hint.and hmargin).exists
  have hall : ∀ᶠ n in atTop, ∀ j : F,
      ∃ i : (Z n).Site, dist ((Z n).pos i) (Y.pos j.1) < δ :=
    eventually_all.mpr fun j => eventually_near hv hsep j.1 hδ (by linarith)
  filter_upwards [hall, eventually_card_le hv (sub_lt_self R hδ)] with n hnear hcard
  choose f hf using hnear
  have hinj : Function.Injective f := by
    intro j k heq
    by_contra hne
    have hsep' := hsep j.1 k.1 (fun h => hne (Subtype.ext h))
    have hj := hf j
    rw [heq] at hj
    have htri := dist_triangle_left (Y.pos j.1) (Y.pos k.1) ((Z n).pos (f k))
    linarith [hf k, sqrt_two_gt_one]
  refine ⟨⟨f, hinj⟩, fun j => (hf j).trans hδρ, ?_⟩
  -- All partners fit inside the smaller ball. Its count leaves no room for extras.
  have hsub : Finset.univ.image f ⊆ (Z n).window (R - δ) := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    rw [mem_window]
    have htri := dist_triangle ((Z n).pos (f j)) (Y.pos j.1) 0
    simp only [dist_zero_right] at htri
    linarith [hf j, hbuf j]
  have heq : Finset.univ.image f = (Z n).window (R - δ) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
    exact hcard
  intro i hi
  have hi' : i ∈ (Z n).window (R - δ) := mem_window.mpr (by linarith)
  rw [← heq] at hi'
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi'
  exact ⟨j, hj⟩

/-! ## Transfer of the neighbor bounds -/

private lemma rigid_geometry {Y : Config} (hy : Y.Rigid) :
    (∀ j k : Y.Site, j ≠ k → Real.sqrt 2 ≤ dist (Y.pos j) (Y.pos k)) ∧
    ∀ j : Y.Site, ∃ F : Finset Y.Site, F.card = 24 ∧
      ∀ k ∈ F, dist (Y.pos j) (Y.pos k) = Real.sqrt 2 := by
  obtain ⟨g, q, hq⟩ := hy
  constructor
  · intro j k hjk
    rw [hq, hq, g.dist_eq]
    exact d4_separation _ _ (q.injective.ne hjk)
  intro j
  obtain ⟨F, hcard, hdist⟩ := d4_neighbors (q j)
  refine ⟨F.map q.symm.toEmbedding, by rw [Finset.card_map, hcard], ?_⟩
  intro k hk
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hk
  rw [hq, hq, g.dist_eq, Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
  exact hdist v hv

/-- Moving both endpoints by at most ρ preserves the two squared-distance
bounds with tolerance e. -/
private lemma choose_radius {e : ℝ} (he : 0 < e) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧
      2 - e ≤ (Real.sqrt 2 - 2 * ρ) ^ 2 ∧ (Real.sqrt 2 + 2 * ρ) ^ 2 ≤ 2 + e := by
  let ρ : ℝ := min (1 / 16) (e / 16)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hsmall : ρ ≤ 1 / 16 := min_le_left _ _
  have hρe : ρ ≤ e / 16 := min_le_right _ _
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨ρ, hρ, by linarith, ?_, ?_⟩ <;> nlinarith [sqrt_two_lt_two]

private lemma window_of_match {Y Z : Config} (hy : Y.Rigid) {e r ρ : ℝ}
    (hρ : 0 < ρ) (hsmall : ρ < 1 / 4)
    (hlo : 2 - e ≤ (Real.sqrt 2 - 2 * ρ) ^ 2)
    (hhi : (Real.sqrt 2 + 2 * ρ) ^ 2 ≤ 2 + e)
    (f : ↥(Y.window (r + 4)) ↪ Z.Site)
    (hf : ∀ j, dist (Z.pos (f j)) (Y.pos j.1) < ρ)
    (hcover : ∀ i : Z.Site, ‖Z.pos i‖ < r + 4 - 1 → ∃ j, f j = i) :
    Window Z e r 0 := by
  obtain ⟨hsep, hshell⟩ := rigid_geometry hy
  intro i hi
  rw [dist_zero_right] at hi
  obtain ⟨j, rfl⟩ := hcover i (by linarith)
  constructor
  · intro k hne
    refine hlo.trans (pow_le_pow_left₀ (by linarith [sqrt_two_gt_one]) ?_ 2)
    by_cases hk : ‖Z.pos k‖ < r + 4 - 1
    · obtain ⟨l, rfl⟩ := hcover k hk
      have hjl : j.1 ≠ l.1 := fun h => hne (congrArg f (Subtype.ext h.symm))
      have htri := dist_triangle4_left (Z.pos (f j)) (Z.pos (f l)) (Y.pos j.1) (Y.pos l.1)
      linarith only [htri, hsep _ _ hjl, hf j, hf l]
    · -- A site outside the matched region cannot violate the lower bound.
      have htri := dist_triangle (Z.pos k) (Z.pos (f j)) 0
      rw [dist_comm (Z.pos k) (Z.pos (f j)), dist_zero_right, dist_zero_right] at htri
      linarith [sqrt_two_lt_two]
  · -- All 24 neighbors of the limit site lie inside the larger window.
    obtain ⟨F, hcard, hdist⟩ := hshell j.1
    have hmem (k : Y.Site) (hk : k ∈ F) : k ∈ Y.window (r + 4) := by
      rw [mem_window]
      have htri := dist_triangle (Y.pos k) (Y.pos j.1) 0
      have htri' := dist_triangle (Y.pos j.1) (Z.pos (f j)) 0
      simp only [dist_zero_right] at htri htri'
      rw [dist_comm (Y.pos k)] at htri
      rw [dist_comm (Y.pos j.1)] at htri'
      linarith [hf j, hdist k hk, sqrt_two_lt_two]
    let neighbors : ↥F ↪ Z.Site :=
      ⟨fun k => f ⟨k.1, hmem k.1 k.2⟩,
       fun _ _ h => Subtype.ext (congrArg (fun l : ↥(Y.window (r + 4)) => l.1) (f.injective h))⟩
    refine ⟨F.attach.map neighbors, by rw [Finset.card_map, Finset.card_attach, hcard], ?_, ?_⟩
    · intro h
      obtain ⟨k, _, heq⟩ := Finset.mem_map.mp h
      have hkj : k.1 = j.1 := congrArg Subtype.val (f.injective heq)
      have hd := hdist k.1 k.2
      rw [hkj, dist_self] at hd
      linarith [sqrt_two_gt_one]
    · intro i hi'
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi'
      let l : ↥(Y.window (r + 4)) := ⟨k.1, hmem k.1 k.2⟩
      have hd : dist (Y.pos j.1) (Y.pos l.1) = Real.sqrt 2 := hdist k.1 k.2
      have htri := dist_triangle4_right (Z.pos (f j)) (Z.pos (f l)) (Y.pos j.1) (Y.pos l.1)
      have hle : dist (Z.pos (f j)) (Z.pos (f l)) ≤ Real.sqrt 2 + 2 * ρ := by
        linarith only [htri, hd, hf j, hf l]
      exact (pow_le_pow_left₀ dist_nonneg hle 2).trans hhi

/-- A translation-bounded configuration with the unit Fourier gap is rigid if
some sequence of its translates converges vaguely to a rigid checkerboard.
The only companion input is the one-ball theorem of H. -/
theorem rigid_from_limit (h : H_OneBallRigidity) (X Y : Config) (t : ℕ → E4)
    (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hv : Config.Vague (fun n => X.translate (t n)) Y) (hy : Y.Rigid) : X.Rigid := by
  obtain ⟨e, r, he, _, hone⟩ := h
  obtain ⟨ρ, hρ, hsmall, hlo, hhi⟩ := choose_radius he
  obtain ⟨n, f, hf, hcover⟩ :=
    (eventually_match hv (rigid_geometry hy).1 (r + 4) hρ hsmall).exists
  have hw : Window (X.translate (t n)) e r 0 :=
    window_of_match hy hρ hsmall hlo hhi f hf hcover
  refine hone X ht hg ⟨-t n, fun i hi => ?_⟩
  have hi' : dist ((X.translate (t n)).pos i) 0 < r := by
    rw [dist_zero_right]
    rw [dist_eq_norm, sub_neg_eq_add] at hi
    exact hi
  obtain ⟨hl, F, hc, hn, hu⟩ := hw i hi'
  refine ⟨fun j hj => ?_, F, hc, hn, fun j hj => ?_⟩
  · simpa only [Config.translate, dist_add_right] using hl j hj
  · simpa only [Config.translate, dist_add_right] using hu j hj

end OddGrids
