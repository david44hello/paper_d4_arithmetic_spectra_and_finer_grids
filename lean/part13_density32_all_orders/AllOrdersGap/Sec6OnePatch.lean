-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Statements
public import AllOrdersGap.VagueInfra
public import AllOrdersGap.Sec6Theorem2

/-!
# Section 6a (Part 2): One-Patch Rigidity (`OnePatchStmt`)

Proves `one_patch_of_theorem1_and_H` (§6, “One patch”):
From `Theorem1Stmt` and `H_OneBallRigidity` (`H` Theorem 2), proves that there exist
absolute `R, δ > 0` such that every translation-bounded unit-gap configuration whose sites
in one radius-`R` ball all lie within `δ` of some rigid copy of `Λ = D/√8` is congruent
to `D₄`.
-/

@[expose] public section
noncomputable section

namespace AllOrdersGap.Sec6OnePatch

open Real Filter AllOrdersGap.VagueInfra AllOrdersGap.Sec6Chart AllOrdersGap.Sec6Theorem2
open scoped InnerProductSpace Topology Classical

/-! ## 1. Helper Lemmas: Rigid Invariance and Simple `D₄` Neighbor Geometry -/

lemma rigid_iff_translate {X : Config} (t : E4) : (X.translate t).Rigid ↔ X.Rigid := by
  constructor
  · rintro ⟨g, e, he⟩
    refine ⟨g.trans (IsometryEquiv.addRight (-t)), e, fun i => ?_⟩
    exact (add_neg_cancel_right (X.pos i) t).symm.trans
      (congrArg (fun x : E4 => x + -t) (he i))
  · rintro ⟨g, e, he⟩
    refine ⟨g.trans (IsometryEquiv.addRight t), e, fun i => ?_⟩
    exact congrArg (fun x : E4 => x + t) (he i)

lemma rigid_iff_mapIso {X : Config} (g₀ : E4 ≃ᵢ E4) : (X.mapIso g₀).Rigid ↔ X.Rigid := by
  constructor
  · rintro ⟨g, e, he⟩
    refine ⟨g.trans g₀.symm, e, fun i => ?_⟩
    exact (g₀.symm_apply_apply (X.pos i)).symm.trans (congrArg g₀.symm (he i))
  · rintro ⟨g, e, he⟩
    refine ⟨g.trans g₀, e, fun i => ?_⟩
    exact congrArg g₀ (he i)

lemma translationBounded_mapIso {X : Config} (h : X.TranslationBounded) (g₀ : E4 ≃ᵢ E4) :
    (X.mapIso g₀).TranslationBounded := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun t => ?_⟩
  let t' : E4 := -g₀.symm (-t)
  have hsub : ((X.mapIso g₀).translate t).window 1 ⊆ (X.translate t').window 1 := by
    intro i hi
    rw [mem_window] at hi
    apply (mem_window (X := X.translate t') (i := i)).mpr
    change ‖g₀ (X.pos i) + t‖ < 1 at hi
    change ‖X.pos i + -g₀.symm (-t)‖ < 1
    have h1 : ‖X.pos i + -g₀.symm (-t)‖ = dist (X.pos i) (g₀.symm (-t)) := by
      rw [dist_eq_norm, sub_eq_add_neg]
    rw [h1, ← g₀.dist_eq, IsometryEquiv.apply_symm_apply, dist_eq_norm, sub_neg_eq_add]
    exact hi
  exact (Finset.card_le_card hsub).trans (hN t')

/-- Every point of `D₄` has minimum nonzero squared distance `2`. Exhibit `24`
distinct neighbors attaining it. -/
lemma D4_neighbor_geometry (u : D4) :
    (∀ v : D4, v ≠ u → (2 : ℝ) ≤ dist (u : E4) (v : E4) ^ 2) ∧
    ∃ F : Finset D4, F.card = 24 ∧ u ∉ F ∧ ∀ v ∈ F, dist (u : E4) (v : E4) ^ 2 = 2 := by
  obtain ⟨zu, hzu, huev⟩ := u.2
  constructor
  · intro v hne
    obtain ⟨zv, hzv, hvev⟩ := v.2
    have hdiff_ne : ∃ i : Fin 4, zu i ≠ zv i := by
      by_contra hall; push Not at hall
      apply hne; ext i; rw [hzv i, hzu i, hall i]
    have hdiff_ev : Even (∑ i : Fin 4, (zu i - zv i)) := by
      simp only [Finset.sum_sub_distrib]
      exact huev.sub hvev
    have hsum_sq_ge2 : (2 : ℤ) ≤ ∑ i : Fin 4, (zu i - zv i) ^ 2 := by
      obtain ⟨i₀, hi₀⟩ := hdiff_ne
      have hsq_pos : 1 ≤ (zu i₀ - zv i₀) ^ 2 := by
        have := sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)
        omega
      have hsq_ge1 : 1 ≤ ∑ i : Fin 4, (zu i - zv i) ^ 2 :=
        hsq_pos.trans (Finset.single_le_sum (fun i _ => sq_nonneg (zu i - zv i))
          (Finset.mem_univ i₀))
      -- Sum of squares has same parity as sum of differences, which is even!
      have hpar : (∑ i : Fin 4, (zu i - zv i) ^ 2) % 2 = 0 := by
        have h1 : ∀ a : ℤ, (a ^ 2) % 2 = a % 2 := fun a => by
          rcases Int.emod_two_eq_zero_or_one a with h | h <;> simp [sq, Int.mul_emod, h]
        have h2 : (∑ i : Fin 4, (zu i - zv i) ^ 2) % 2 = (∑ i : Fin 4, (zu i - zv i)) % 2 := by
          simp only [Fin.sum_univ_four]
          have a0 := h1 (zu 0 - zv 0); have a1 := h1 (zu 1 - zv 1)
          have a2 := h1 (zu 2 - zv 2); have a3 := h1 (zu 3 - zv 3)
          omega
        rw [h2, Int.even_iff.mp hdiff_ev]
      omega
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    have heq : ∑ i : Fin 4, ‖((u : E4) - (v : E4)) i‖ ^ 2 =
        ((∑ i : Fin 4, (zu i - zv i) ^ 2 : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hzu i, hzv i]
    rw [heq]; exact_mod_cast hsum_sq_ge2
  · -- Translate the 24 signed roots by u.
    let posRoots : Finset (Fin 4 → ℤ) :=
      { ![1, 1, 0, 0], ![1, -1, 0, 0], ![-1, 1, 0, 0], ![-1, -1, 0, 0],
        ![1, 0, 1, 0], ![1, 0, -1, 0], ![-1, 0, 1, 0], ![-1, 0, -1, 0],
        ![1, 0, 0, 1], ![1, 0, 0, -1], ![-1, 0, 0, 1], ![-1, 0, 0, -1],
        ![0, 1, 1, 0], ![0, 1, -1, 0], ![0, -1, 1, 0], ![0, -1, -1, 0],
        ![0, 1, 0, 1], ![0, 1, 0, -1], ![0, -1, 0, 1], ![0, -1, 0, -1],
        ![0, 0, 1, 1], ![0, 0, 1, -1], ![0, 0, -1, 1], ![0, 0, -1, -1] }
    have hcard24 : posRoots.card = 24 := by decide
    have hroot_props : ∀ r ∈ posRoots, Even (∑ i : Fin 4, r i) ∧ (∑ i : Fin 4, r i ^ 2) = 2 := by
      intro r hr
      have h1 : (∑ i : Fin 4, r i) % 2 = 0 ∧ (∑ i : Fin 4, r i ^ 2) = 2 := by
        revert r hr; decide
      exact ⟨Int.even_iff.mpr h1.1, h1.2⟩
    let mkV (r : Fin 4 → ℤ) (hr : r ∈ posRoots) : D4 :=
      ⟨(u : E4) + intVec r, ⟨fun i => zu i + r i, fun i => by simp [hzu i, intVec], by
        simp only [Finset.sum_add_distrib]
        exact huev.add (hroot_props r hr).1⟩⟩
    let F : Finset D4 := posRoots.attach.image fun r => mkV r.1 r.2
    have hinj : Function.Injective fun r : {r // r ∈ posRoots} => mkV r.1 r.2 := by
      intro r₁ r₂ h
      ext i
      have h1 := congr_arg (fun x : D4 => (x : E4) i) h
      simp only [mkV, PiLp.add_apply, intVec] at h1
      have h2 : (r₁.1 i : ℝ) = (r₂.1 i : ℝ) := by linarith
      exact_mod_cast h2
    refine ⟨F, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hcard24]
    · intro huF
      obtain ⟨⟨r, hr⟩, _, hreq⟩ := Finset.mem_image.mp huF
      have h0 : intVec r = 0 := by
        have h1 := congr_arg Subtype.val hreq
        simp only [mkV] at h1
        exact add_left_cancel (h1.trans (add_zero (u : E4)).symm)
      have hsq0 : ∑ i : Fin 4, r i ^ 2 = 0 := by
        have hzero : ∀ i : Fin 4, r i = 0 := fun i => by
          have := congr_arg (fun x : E4 => x i) h0
          simp only [intVec, PiLp.zero_apply] at this
          exact_mod_cast this
        simp [hzero]
      linarith [(hroot_props r hr).2]
    · intro v hvF
      obtain ⟨⟨r, hr⟩, _, rfl⟩ := Finset.mem_image.mp hvF
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
      have heq : ∑ i : Fin 4, ‖((u : E4) - ((u : E4) + intVec r)) i‖ ^ 2 =
          ((∑ i : Fin 4, r i ^ 2 : ℤ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [intVec, Real.norm_eq_abs]
      rw [heq, (hroot_props r hr).2]; norm_num

/-- **Vague convergence to a simple rigid `D₄` limit implies eventual `Window e₀ r₀ 0`.** -/
lemma vague_to_rigid_implies_eventually_window {X : ℕ → Config} {Y : Config}
    (hv : Config.Vague X Y) (hY : Y.Rigid) {e₀ r₀ : ℝ} (he₀ : 0 < e₀) (hr₀ : 0 < r₀) :
    ∀ᶠ (n : ℕ) in atTop, Window (X n) e₀ r₀ 0 := by
  obtain ⟨gY, eY, heY⟩ := hY
  -- Use a cutoff vanishing at Rbuf. Its inner radius will be free of limiting sites
  -- by the positive margin below, even when there are sites on the outer sphere.
  let Rbuf := 2 * r₀ + 3
  have hR_lo : r₀ + 3 < Rbuf := by dsimp [Rbuf]; linarith only [hr₀]
  let FY : Finset Y.Site := Y.window Rbuf
  have hY_sep : ∀ j₁ j₂ : Y.Site, j₁ ≠ j₂ → Real.sqrt 2 ≤ dist (Y.pos j₁) (Y.pos j₂) := by
    intro j₁ j₂ hne
    have h2 := (D4_neighbor_geometry (eY j₁)).1 (eY j₂) (fun h => hne (eY.injective h.symm))
    rw [heY j₁, heY j₂, gY.dist_eq]
    exact Real.sqrt_le_iff.mpr ⟨dist_nonneg, h2⟩
  -- The interior sites have a common positive margin to the outer sphere.
  let margin : ℝ :=
    if hne : FY.Nonempty then
      (FY.image fun j => Rbuf - ‖Y.pos j‖).min' (hne.image _)
    else 1
  have hmargin_pos : 0 < margin := by
    dsimp only [margin]
    split_ifs with hne
    · rw [Finset.lt_min'_iff]
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      linarith [mem_window.mp hj]
    · norm_num
  have hmargin_le (j : Y.Site) (hj : j ∈ FY) : margin ≤ Rbuf - ‖Y.pos j‖ := by
    have hne : FY.Nonempty := ⟨j, hj⟩
    dsimp only [margin]
    rw [dite_eq_left hne]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  -- Control the error in squared distances when both sites move by less than ρ.
  have hρ_exists : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧ ρ < margin / 2 ∧
      2 - e₀ ≤ (Real.sqrt 2 - 2 * ρ) ^ 2 ∧
      (Real.sqrt 2 + 2 * ρ) ^ 2 ≤ 2 + e₀ := by
    let ρ : ℝ := min (1 / 16) (min (margin / 4) (e₀ / 16))
    have hρ : 0 < ρ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hρ16 : ρ ≤ 1 / 16 := min_le_left _ _
    have hρm : ρ ≤ margin / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hρe : ρ ≤ e₀ / 16 := (min_le_right _ _).trans (min_le_right _ _)
    have hsq2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine ⟨ρ, hρ, by linarith, by linarith, ?_, ?_⟩
    · nlinarith [hsq2, hsq2_sq, Real.sqrt_nonneg 2]
    · nlinarith [hsq2, hsq2_sq, Real.sqrt_nonneg 2]
  obtain ⟨ρ, hρ_pos, hρ_lt, hρ_marg, hρ_lo, hρ_hi⟩ := hρ_exists
  -- Vague convergence supplies a nearby site for each of the finitely many sites in FY.
  have hall_FY : ∀ᶠ (n : ℕ) in atTop, ∀ j : FY,
      ∃ i : (X n).Site, dist ((X n).pos i) (Y.pos j.1) < ρ :=
    eventually_all.mpr fun j => vague_eventually_near_site hv j.1 hρ_pos
  -- A radial cutoff bounds the total number of occurrences in the inner ball.
  -- This rules out extra sites once we have matched distinct partners to all of FY.
  have htotal_le : ∀ᶠ (n : ℕ) in atTop,
      ((X n).window (Rbuf - ρ / 2)).card ≤ FY.card := by
    let g : E4 → ℝ := fun x => max 0 (min 1 ((Rbuf - ‖x‖) / (ρ / 2)))
    have hg_cont : Continuous g :=
      continuous_const.max (continuous_const.min ((continuous_const.sub continuous_norm).div_const _))
    have hg_zero : ∀ x, Rbuf ≤ ‖x‖ → g x = 0 := fun x hx =>
      max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
    have hg_one : ∀ x, ‖x‖ ≤ Rbuf - ρ / 2 → g x = 1 := fun x hx => by
      have : 1 ≤ (Rbuf - ‖x‖) / (ρ / 2) := (one_le_div (by positivity)).mpr (by linarith)
      dsimp only [g]; rw [min_eq_left this, max_eq_right zero_le_one]
    have hg_supp : HasCompactSupport g :=
      HasCompactSupport.intro (isCompact_closedBall (0 : E4) Rbuf) fun x hx => by
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        exact hg_zero x (le_of_not_ge hx)
    have hg_Y : (∑' j : Y.Site, g (Y.pos j)) = (FY.card : ℝ) := by
      rw [tsum_eq_sum (s := FY)]
      · calc ∑ j ∈ FY, g (Y.pos j) = ∑ _j ∈ FY, (1 : ℝ) := Finset.sum_congr rfl fun j hj => by
              apply hg_one
              linarith [hmargin_le j hj]
          _ = (FY.card : ℝ) := by simp
      · intro j hj
        apply hg_zero
        exact le_of_not_gt fun hlt => hj (mem_window.mpr hlt)
    have hlim := hv g hg_cont hg_supp
    rw [hg_Y] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_one (FY.card : ℝ)))] with n hn
    have hcard_le : (((X n).window (Rbuf - ρ / 2)).card : ℝ) ≤ ∑' i : (X n).Site, g ((X n).pos i) := by
      have hsub : (X n).window (Rbuf - ρ / 2) ⊆ (X n).window Rbuf := fun i hi =>
        mem_window.mpr (lt_of_lt_of_le (mem_window.mp hi) (sub_le_self _ (by positivity)))
      calc (((X n).window (Rbuf - ρ / 2)).card : ℝ)
          = ∑ _i ∈ (X n).window (Rbuf - ρ / 2), (1 : ℝ) := by simp
        _ = ∑ i ∈ (X n).window (Rbuf - ρ / 2), g ((X n).pos i) :=
          Finset.sum_congr rfl fun i hi => (hg_one _ (mem_window.mp hi).le).symm
        _ ≤ ∑ i ∈ (X n).window Rbuf, g ((X n).pos i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => le_max_left _ _
        _ = ∑' i : (X n).Site, g ((X n).pos i) :=
          (tsum_eq_sum fun i hi => hg_zero _ (le_of_not_gt fun h => hi (mem_window.mpr h))).symm
    have hlt : (((X n).window (Rbuf - ρ / 2)).card : ℝ) < (FY.card : ℝ) + 1 :=
      lt_of_le_of_lt hcard_le hn
    exact Nat.le_of_lt_succ (by exact_mod_cast hlt)
  filter_upwards [hall_FY, htotal_le] with n hmatch hcard_le
  choose partner hpartner_dist using hmatch
  have hpartner_in (j : FY) : partner j ∈ (X n).window (Rbuf - ρ / 2) := by
    rw [mem_window]
    have hle := hmargin_le j.1 j.2
    have htri := dist_triangle ((X n).pos (partner j)) (Y.pos j.1) 0
    simp only [dist_zero_right] at htri
    linarith [hpartner_dist j]
  have hpartner_inj : Function.Injective partner := by
    intro j₁ j₂ heq
    by_contra hne
    have hsep := hY_sep j₁.1 j₂.1 (fun h => hne (Subtype.ext h))
    have h1 := hpartner_dist j₁
    have h2 := hpartner_dist j₂
    rw [heq] at h1
    have htri := dist_triangle_left (Y.pos j₁.1) (Y.pos j₂.1) ((X n).pos (partner j₂))
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hpartner_surj : ∀ i ∈ (X n).window (Rbuf - ρ / 2), ∃ j : FY, partner j = i := by
    let img : Finset (X n).Site := Finset.univ.image partner
    have himg_sub : img ⊆ (X n).window (Rbuf - ρ / 2) := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact hpartner_in j
    have himg_card : img.card = FY.card := by
      rw [Finset.card_image_of_injective _ hpartner_inj, Finset.card_univ, Fintype.card_coe]
    have heq_set : img = (X n).window (Rbuf - ρ / 2) :=
      Finset.eq_of_subset_of_card_le himg_sub (by omega)
    intro i hi
    rw [← heq_set] at hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨j, rfl⟩
  -- Transfer the two neighbor bounds to every site of the original ball.
  intro i hi
  rw [dist_zero_right] at hi
  have hi_win : i ∈ (X n).window (Rbuf - ρ / 2) := mem_window.mpr (by linarith)
  obtain ⟨j, rfl⟩ := hpartner_surj i hi_win
  constructor
  · -- Lower bound on dist ((X n).pos (partner j)) ((X n).pos k) ^ 2 for all k ≠ partner j
    intro k hne
    by_cases hk : k ∈ (X n).window (Rbuf - ρ / 2)
    · obtain ⟨j', rfl⟩ := hpartner_surj k hk
      have hjj' : j.1 ≠ j'.1 := fun h => hne (by rw [Subtype.ext h])
      have hsep := hY_sep j.1 j'.1 hjj'
      have htri := dist_triangle4_left ((X n).pos (partner j)) ((X n).pos (partner j'))
        (Y.pos j.1) (Y.pos j'.1)
      have hdist_ge : Real.sqrt 2 - 2 * ρ ≤ dist ((X n).pos (partner j)) ((X n).pos (partner j')) := by
        linarith [hpartner_dist j, hpartner_dist j']
      have hnn : 0 ≤ Real.sqrt 2 - 2 * ρ := by
        have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      exact hρ_lo.trans (pow_le_pow_left₀ hnn hdist_ge 2)
    · -- Any site outside the matching ball is at distance at least 2.
      have hk_out : Rbuf - ρ / 2 ≤ ‖(X n).pos k‖ := le_of_not_gt fun h => hk (mem_window.mpr h)
      have htri := dist_triangle ((X n).pos k) ((X n).pos (partner j)) 0
      simp only [dist_zero_right] at htri
      rw [dist_comm] at htri
      have hdist_ge2 : (2 : ℝ) ≤ dist ((X n).pos (partner j)) ((X n).pos k) := by linarith
      have hsq : (2 : ℝ) ≤ dist ((X n).pos (partner j)) ((X n).pos k) ^ 2 := by nlinarith
      linarith
  · -- All 24 chosen neighbors of j lie in FY and have distinct partners.
    obtain ⟨FD, hFD_card, hj_not, hFD_dist⟩ := (D4_neighbor_geometry (eY j.1)).2
    have hdY (u : D4) (hu : u ∈ FD) : dist (Y.pos j.1) (Y.pos (eY.symm u)) = Real.sqrt 2 := by
      rw [heY j.1, heY (eY.symm u), Equiv.apply_symm_apply, gY.dist_eq]
      exact ((Real.sqrt_eq_iff_eq_sq (by norm_num) dist_nonneg).mpr (hFD_dist u hu).symm).symm
    have hnb_in_FY : ∀ u ∈ FD, eY.symm u ∈ FY := by
      intro u hu
      rw [mem_window]
      have hsq2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have htri1 := dist_triangle (Y.pos (eY.symm u)) (Y.pos j.1) 0
      have htri2 := dist_triangle (Y.pos j.1) ((X n).pos (partner j)) 0
      simp only [dist_zero_right] at htri1 htri2
      rw [dist_comm (Y.pos (eY.symm u))] at htri1
      rw [dist_comm (Y.pos j.1)] at htri2
      linarith [hpartner_dist j, hdY u hu]
    let FX : Finset (X n).Site := FD.attach.image fun u => partner ⟨eY.symm u.1, hnb_in_FY u.1 u.2⟩
    have hFX_inj : Function.Injective fun u : {u // u ∈ FD} => partner ⟨eY.symm u.1, hnb_in_FY u.1 u.2⟩ := by
      intro u₁ u₂ h
      have h1 := congr_arg Subtype.val (hpartner_inj h)
      exact Subtype.ext (eY.symm.injective h1)
    refine ⟨FX, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hFX_inj, Finset.card_attach, hFD_card]
    · intro hmem
      obtain ⟨⟨u, hu⟩, _, heq⟩ := Finset.mem_image.mp hmem
      have h1 := congr_arg Subtype.val (hpartner_inj heq)
      have : u = eY j.1 := by rw [← h1, Equiv.apply_symm_apply]
      exact hj_not (this ▸ hu)
    · intro k hk
      obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp hk
      let j' : FY := ⟨eY.symm u, hnb_in_FY u hu⟩
      have htri := dist_triangle4_right ((X n).pos (partner j)) ((X n).pos (partner j'))
        (Y.pos j.1) (Y.pos (eY.symm u))
      have hd_le : dist ((X n).pos (partner j)) ((X n).pos (partner j')) ≤
          Real.sqrt 2 + 2 * ρ := by
        have hj' : dist ((X n).pos (partner j')) (Y.pos (eY.symm u)) < ρ := hpartner_dist j'
        linarith only [htri, hpartner_dist j, hj', hdY u hu]
      exact (pow_le_pow_left₀ dist_nonneg hd_le 2).trans hρ_hi

/-! ## 2. Main §6 One-Patch Rigidity Theorem -/

/-- **§6 One patch (§6):** From `Theorem1Stmt` and `H_OneBallRigidity`,
proves `OnePatchStmt`. -/
theorem one_patch_of_theorem1_and_H
    (hThm1 : Theorem1Stmt) (hH : H_OneBallRigidity) : OnePatchStmt := by
  obtain ⟨e₀, r₀, he₀, hr₀, honeBall⟩ := hH
  unfold OnePatchStmt
  by_contra hno
  push Not at hno
  have hbad : ∀ j : ℕ, ∃ (X : Config) (c : E4) (g : E4 ≃ᵢ E4),
      X.TranslationBounded ∧ X.UnitGap ∧ ¬ X.Rigid ∧
      ∀ i : X.Site, dist (X.pos i) c < (j : ℝ) + 1 →
        ∃ v ∈ Lambda, dist (X.pos i) (g v) < 1 / ((j : ℝ) + 1) := by
    intro j
    obtain ⟨X, htb, hgap, ⟨c, g, hg⟩, hnr⟩ := hno ((j : ℝ) + 1) (1 / ((j : ℝ) + 1)) (by positivity) (by positivity)
    exact ⟨X, c, g, htb, hgap, hnr, hg⟩
  choose X c g htb hgap hnr hprox using hbad
  -- Recenter each X j at c j and rotate by (O j).symm so the grid is b j + Lambda with ‖b j‖ ≤ 1
  have hnorm : ∀ j : ℕ, ∃ (X' : Config) (b : E4),
      X'.TranslationBounded ∧ X'.UnitGap ∧ ¬ X'.Rigid ∧ ‖b‖ ≤ 1 ∧
      ∀ i : X'.Site, ‖X'.pos i‖ < (j : ℝ) + 1 →
        ∃ v ∈ Lambda, dist (X'.pos i) (b + v) < 1 / ((j : ℝ) + 1) := by
    intro j
    let g_shift : E4 ≃ᵢ E4 := (g j).trans (IsometryEquiv.addRight (-c j))
    obtain ⟨O, b₀, hb₀, hmap, _⟩ := rigid_copy_normalized g_shift
    let X' : Config := ((X j).translate (-c j)).mapIso O.symm.toIsometryEquiv
    let b : E4 := O.symm b₀
    refine ⟨X', b, ?_, ?_, ?_, ?_, fun i hi => ?_⟩
    · have htb_tr : ((X j).translate (-c j)).TranslationBounded := by
        obtain ⟨N, hN⟩ := htb j
        refine ⟨N, fun t => ?_⟩
        have heq : ((X j).translate (-c j)).translate t = (X j).translate (-c j + t) := by
          cases X j; simp [Config.translate, add_assoc]
        rw [heq]; exact hN _
      exact translationBounded_mapIso htb_tr O.symm.toIsometryEquiv
    · exact unitGap_mapLinearIso (unitGap_translate (hgap j) (-c j)) O.symm
    · intro hR
      exact hnr j ((rigid_iff_translate (-c j)).mp ((rigid_iff_mapIso O.symm.toIsometryEquiv).mp hR))
    · simp only [b, O.symm.norm_map]; exact hb₀
    · have hi' : dist ((X j).pos i) (c j) < (j : ℝ) + 1 := by
        change ‖O.symm ((X j).pos i + -c j)‖ < (j : ℝ) + 1 at hi
        rw [O.symm.norm_map, ← sub_eq_add_neg, ← dist_eq_norm] at hi
        exact hi
      obtain ⟨v, hvL, hvdist⟩ := hprox j i hi'
      obtain ⟨w, hwL, hw_eq⟩ := hmap v hvL
      refine ⟨w, hwL, ?_⟩
      change dist (O.symm ((X j).pos i + -c j)) (O.symm b₀ + w) < 1 / ((j : ℝ) + 1)
      have h1 : O.symm b₀ + w = O.symm (O w + b₀) := by simp [add_comm]
      rw [h1, O.symm.dist_map, hw_eq]
      simpa [g_shift, dist_add_right] using hvdist
  choose X' b htb' hgap' hnr' hb' hprox' using hnorm
  -- Pass to vaguely convergent subsequence of X' and convergent subsequence of b
  obtain ⟨s₁, Y, hs₁, hv₁, hY_tb, hY_gap⟩ := unitGap_vague_compact hgap'
  obtain ⟨blim, _, s₂, hs₂, hblim⟩ :=
    (isCompact_closedBall (0 : E4) 1).tendsto_subseq (x := fun k => b (s₁ k))
      (fun k => by rw [Metric.mem_closedBall, dist_zero_right]; exact hb' (s₁ k))
  let s : ℕ → ℕ := s₁ ∘ s₂
  have hs_mono : StrictMono s := hs₁.comp hs₂
  have hv : Config.Vague (X' ∘ s) Y := fun f hf hfc => (hv₁ f hf hfc).comp hs₂.tendsto_atTop
  -- Prove Y.OnLambdaTranslate with offset blim
  have hY_onLambda : Y.OnLambdaTranslate := by
    refine ⟨blim, fun j₀ => ?_⟩
    -- Approximate the offset-corrected site to arbitrary accuracy in a fixed finite set.
    let y := Y.pos j₀ - blim
    let M := ‖y‖ + 1
    have hclosed := (lambda_closedBall_finite M).isClosed
    suffices hy : y ∈ closure (Lambda ∩ Metric.closedBall (0 : E4) M) by
      rw [hclosed.closure_eq] at hy
      exact hy.1
    rw [Metric.mem_closure_iff]
    intro ε hε
    let η : ℝ := min 1 ε / 3
    have hη : 0 < η := by unfold η; positivity
    have hη1 : 3 * η ≤ 1 := by unfold η; linarith [min_le_left (1 : ℝ) ε]
    have hηε : 3 * η ≤ ε := by unfold η; linarith [min_le_right (1 : ℝ) ε]
    have hnear := vague_eventually_near_site hv j₀ hη
    have hb_ev : ∀ᶠ k in atTop, dist (b (s k)) blim < η :=
      Metric.tendsto_nhds.mp hblim η hη
    have htop : Tendsto (fun k => (s k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun k => (lt_add_one (s k : ℝ)).le)
        (tendsto_natCast_atTop_atTop.comp hs_mono.tendsto_atTop)
    have hlarge := htop.eventually (eventually_gt_atTop (‖Y.pos j₀‖ + 1))
    have hsmall : ∀ᶠ k in atTop, 1 / ((s k : ℝ) + 1) < η := by
      filter_upwards [htop.inv_tendsto_atTop.eventually (gt_mem_nhds hη)] with k hk
      rw [one_div]
      exact hk
    obtain ⟨k, ⟨i, hi⟩, hbk, hR, hδ⟩ := (hnear.and (hb_ev.and (hlarge.and hsmall))).exists
    change dist ((X' (s k)).pos i) (Y.pos j₀) < η at hi
    have hi_norm : ‖(X' (s k)).pos i‖ < (s k : ℝ) + 1 := by
      have htri := dist_triangle ((X' (s k)).pos i) (Y.pos j₀) 0
      simp only [dist_zero_right] at htri
      linarith only [htri, hi, hη1, hR]
    obtain ⟨v, hvL, hvdist⟩ := hprox' (s k) i hi_norm
    have hd : dist y v < 3 * η := by
      have heq : dist y v = dist (Y.pos j₀) (blim + v) := by
        rw [dist_eq_norm, dist_eq_norm]; unfold y; congr 1; abel
      rw [heq]
      have htri := dist_triangle4_left ((X' (s k)).pos i) (b (s k) + v) (Y.pos j₀) (blim + v)
      rw [dist_add_right] at htri
      linarith only [htri, hvdist, hδ, hi, hbk]
    refine ⟨v, ⟨hvL, ?_⟩, hd.trans_le hηε⟩
    rw [Metric.mem_closedBall]
    have htri := dist_triangle_left v 0 y
    simp only [dist_zero_right] at htri ⊢
    unfold M
    linarith only [hd, hη1, htri]
  -- Theorem 1 identifies the limit. Transfer a regular ball back along the
  -- subsequence and apply H to contradict the choice of counterexamples.
  have hY_rigid : Y.Rigid := (hThm1.2 Y hY_tb hY_gap hY_onLambda).2
  obtain ⟨k, hk⟩ := (vague_to_rigid_implies_eventually_window hv hY_rigid he₀ hr₀).exists
  exact hnr' (s k) (honeBall (X' (s k)) (htb' (s k)) (hgap' (s k)) ⟨0, hk⟩)

end AllOrdersGap.Sec6OnePatch
