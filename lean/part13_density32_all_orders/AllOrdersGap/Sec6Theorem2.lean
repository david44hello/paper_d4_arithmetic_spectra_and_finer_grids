-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Statements
public import AllOrdersGap.Sec6Chart

/-!
# Section 6b: Recurrent Patches & Theorem 2

Proves:
1. **`recurrent_patches_of_one_patch` (§6):** From `OnePatchStmt` and
   `G_GapReduction` (`G` Theorem 2), proves `RecurrentPatchesStmt` for every `L > 0`.
2. **`theorem2_of_recurrent_patches` (§1 & §6):** From `RecurrentPatchesStmt`
   and `B_LocalChart` (`B` §2), proves `Theorem2Stmt` (`L = 1`).
-/

@[expose] public section
noncomputable section

namespace AllOrdersGap.Sec6Theorem2

open Real Filter AllOrdersGap.Sec6Chart
open scoped InnerProductSpace Topology Classical

/-! ## 1. Auxiliary Vague-Convergence & Compactness Lemmas for Recurrent Patches -/

/-- If `Config.Vague X Y` and `Y` has a site `y₀ = Y.pos j` with `‖y₀ - c‖ < R`, then for
every `η > 0`, eventually `X n` has a site within `η` of `y₀` (using a continuous cutoff bump
supported on `B(y₀, η)`). -/
lemma vague_eventually_near_site {X : ℕ → Config} {Y : Config}
    (hv : Config.Vague X Y) (j : Y.Site) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ (n : ℕ) in atTop, ∃ i : (X n).Site, dist ((X n).pos i) (Y.pos j) < η := by
  let y₀ : E4 := Y.pos j
  let f : E4 → ℝ := fun x => max 0 (1 - dist x y₀ / η)
  have hf_cont : Continuous f :=
    continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const η))
  have hf_nn : ∀ x : E4, 0 ≤ f x := fun x => le_max_left _ _
  have hf_zero : ∀ x : E4, η ≤ dist x y₀ → f x = 0 := by
    intro x hx
    have h1 : 1 ≤ dist x y₀ / η := (one_le_div hη).mpr hx
    exact max_eq_left (by linarith)
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall y₀ η) ?_
    intro x hx
    rw [Metric.mem_closedBall] at hx
    exact hf_zero x (le_of_not_ge hx)
  have hf_y0 : f y₀ = 1 := by simp [f]
  -- Evaluate tsum on Y: ≥ f(y₀) = 1 > 0
  have hY_ge1 : (1 : ℝ) ≤ ∑' k : Y.Site, f (Y.pos k) := by
    have hfin : (Function.support fun k : Y.Site => f (Y.pos k)).Finite := by
      refine (Y.finite (‖y₀‖ + η + 1)).subset fun k hk => ?_
      change ‖Y.pos k‖ < ‖y₀‖ + η + 1
      have hlt : dist (Y.pos k) y₀ < η := by
        by_contra hge
        exact hk (hf_zero (Y.pos k) (le_of_not_gt hge))
      have htri := dist_triangle (Y.pos k) y₀ 0
      simp only [dist_zero_right] at htri
      linarith
    have hsum : Summable (fun k : Y.Site => f (Y.pos k)) := summable_of_ne_finset_zero (s := hfin.toFinset)
      (fun k hk => by
        by_contra hne
        exact hk (hfin.mem_toFinset.mpr hne))
    have hle := hsum.le_tsum j (fun k _ => hf_nn (Y.pos k))
    linarith [hf_y0]
  have hev : ∀ᶠ (n : ℕ) in atTop, (0 : ℝ) < ∑' i : (X n).Site, f ((X n).pos i) :=
    (hv f hf_cont hf_supp).eventually (lt_mem_nhds (lt_of_lt_of_le zero_lt_one hY_ge1))
  filter_upwards [hev] with n hn
  by_contra hnone
  push Not at hnone
  have hall0 : ∀ i : (X n).Site, f ((X n).pos i) = 0 := fun i => hf_zero _ (hnone i)
  simp only [hall0, tsum_zero] at hn
  exact lt_irrefl 0 hn

/-- Every point of `ℝ⁴` has a vector of `Λ = D₄ / √8` within distance `1`
(since the covering radius of `D₄` is `1`, so `Λ = D₄ / √8` has covering radius `1/√8 < 1`). -/
lemma exists_lambda_near (x : E4) : ∃ v ∈ Lambda, dist x v ≤ 1 := by
  -- Scale by √8, round each coordinate to nearest integer, adjust one coordinate if sum is odd!
  let y : E4 := Real.sqrt 8 • x
  let z0 : Fin 4 → ℤ := fun i => round (y i)
  have hhalf : ∀ i : Fin 4, |y i - (z0 i : ℝ)| ≤ 1 / 2 := fun i => by
    simpa [z0, abs_sub_comm] using abs_sub_round (y i)
  -- Either z0 has even sum, or flip coord 0 by ±1 to keep |y 0 - z 0| ≤ 1
  have hex_D4 : ∃ z : Fin 4 → ℤ, Even (∑ i : Fin 4, z i) ∧
      ∀ i : Fin 4, |y i - (z i : ℝ)| ≤ 1 := by
    by_cases hev : Even (∑ i : Fin 4, z0 i)
    · exact ⟨z0, hev, fun i => (hhalf i).trans (by norm_num)⟩
    · let z1 : Fin 4 → ℤ :=
        ![if (z0 0 : ℝ) ≤ y 0 then z0 0 + 1 else z0 0 - 1, z0 1, z0 2, z0 3]
      refine ⟨z1, ?_, fun i => ?_⟩
      · have hodd : Odd (∑ i : Fin 4, z0 i) := Int.not_even_iff_odd.mp hev
        obtain ⟨k, hk⟩ := hodd
        simp only [Fin.sum_univ_four, z1, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hk ⊢
        split_ifs
        · exact ⟨k + 1, by omega⟩
        · exact ⟨k, by omega⟩
      · fin_cases i
        · simp only [z1]
          have h0 := hhalf 0
          split_ifs with hle
          · push_cast; rw [abs_le] at h0 ⊢; constructor <;> linarith
          · push_cast; rw [abs_le] at h0 ⊢; constructor <;> linarith
        · exact (hhalf 1).trans (by norm_num)
        · exact (hhalf 2).trans (by norm_num)
        · exact (hhalf 3).trans (by norm_num)
  obtain ⟨z, hzev, hzbd⟩ := hex_D4
  refine ⟨(1 / Real.sqrt 8 : ℝ) • intVec z, ⟨intVec z, ⟨z, fun _ => rfl, hzev⟩, rfl⟩, ?_⟩
  have hsq8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hs8pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hdist_sq : dist x ((1 / Real.sqrt 8 : ℝ) • intVec z) ^ 2 ≤ 1 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin 4, ‖(x - (1 / Real.sqrt 8 : ℝ) • intVec z) i‖ ^ 2 ≤ 1 / 8 := by
      intro i
      rw [Real.norm_eq_abs, sq_abs]
      have hcoord : (x - (1 / Real.sqrt 8 : ℝ) • intVec z) i = (y i - (z i : ℝ)) / Real.sqrt 8 := by
        simp only [PiLp.sub_apply, PiLp.smul_apply, intVec, smul_eq_mul, y]
        field_simp
      rw [hcoord, div_pow, Real.sq_sqrt (by norm_num)]
      have h1 : (y i - (z i : ℝ)) ^ 2 ≤ 1 := by
        have := hzbd i
        nlinarith [sq_abs (y i - (z i : ℝ)), abs_nonneg (y i - (z i : ℝ))]
      linarith
    calc ∑ i : Fin 4, ‖(x - (1 / Real.sqrt 8 : ℝ) • intVec z) i‖ ^ 2
        ≤ ∑ _i : Fin 4, (1 / 8 : ℝ) := Finset.sum_le_sum fun i _ => hterm i
      _ = 4 / 8 := by simp; norm_num
      _ ≤ 1 := by norm_num
  nlinarith [dist_nonneg (x := x) (y := (1 / Real.sqrt 8 : ℝ) • intVec z)]

/-- Every grid image `g '' Lambda` has a representative `x ↦ O x + b` with `O ∈ O(4)`
and `‖b‖ ≤ 1`, obtained by reducing the offset modulo `O Λ`. -/
lemma rigid_copy_normalized (g : E4 ≃ᵢ E4) :
    ∃ (O : E4 ≃ₗᵢ[ℝ] E4) (b : E4), ‖b‖ ≤ 1 ∧
      (∀ v ∈ Lambda, ∃ w ∈ Lambda, O w + b = g v) ∧
      (∀ w ∈ Lambda, ∃ v ∈ Lambda, g v = O w + b) := by
  -- Use Sec6Chart.eq_linearIsometry_of_dist_preserving on S = Set.univ to get O ∈ O(4)
  have hO_ex := eq_linearIsometry_of_dist_preserving (S := Set.univ) (Set.mem_univ 0)
    (fun _ => Set.mem_univ _) (ψ := fun x => g x - g 0) (sub_self _)
    (fun u _ v _ => by simpa [dist_eq_norm] using g.dist_eq u v)
  obtain ⟨O, hO⟩ := hO_ex
  have hg_eq : ∀ x : E4, g x = O x + g 0 := fun x => by
    have h1 : g x - g 0 = O x := hO x (Set.mem_univ x)
    rw [← h1]; abel
  -- Reduce O.symm (g 0) modulo Lambda to get u ∈ Lambda with dist (O.symm (g 0)) u ≤ 1
  obtain ⟨u, huL, hudist⟩ := exists_lambda_near (O.symm (g 0))
  let b : E4 := g 0 - O u
  have hb_norm : ‖b‖ ≤ 1 := by
    have h1 : b = O (O.symm (g 0) - u) := by simp [b]
    rw [h1, O.norm_map, ← dist_eq_norm]
    exact hudist
  have hLambda_add : ∀ x ∈ Lambda, ∀ y ∈ Lambda, x + y ∈ Lambda := by
    rintro x ⟨dx, ⟨zx, hzx, hex⟩, rfl⟩ y ⟨dy, ⟨zy, hzy, hey⟩, rfl⟩
    refine ⟨dx + dy, ⟨zx + zy, fun k => by simp [hzx, hzy], ?_⟩, by rw [smul_add]⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact hex.add hey
  have hLambda_sub : ∀ x ∈ Lambda, ∀ y ∈ Lambda, x - y ∈ Lambda := by
    rintro x ⟨dx, ⟨zx, hzx, hex⟩, rfl⟩ y ⟨dy, ⟨zy, hzy, hey⟩, rfl⟩
    refine ⟨dx - dy, ⟨zx - zy, fun k => by simp [hzx, hzy], ?_⟩, by rw [smul_sub]⟩
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    exact hex.sub hey
  refine ⟨O, b, hb_norm, ?_, ?_⟩
  · intro v hv
    refine ⟨v + u, hLambda_add v hv u huL, ?_⟩
    rw [map_add, hg_eq]; dsimp only [b]; abel
  · intro w hw
    refine ⟨w - u, hLambda_sub w hw u huL, ?_⟩
    rw [hg_eq, map_sub]; dsimp only [b]; abel

/-- **§6 Recurrent patches:** From `OnePatchStmt` and `G_GapReduction`, proves
`RecurrentPatchesStmt`. -/
theorem recurrent_patches_of_one_patch
    (hOne : OnePatchStmt) (hG : G_GapReduction) : RecurrentPatchesStmt := by
  obtain ⟨R, δ, hR, hδ, hone⟩ := hOne
  -- Use δ/2 in PatchNearLambda (or use same δ with strict inequality — notice δ/2 is strictly
  -- tighter and avoids boundary-of-δ issues under limits! Wait: RecurrentPatchesStmt quantifies
  -- existentially over R, δ > 0, so we pick (R, δ/2)!)
  refine ⟨R, δ / 2, hR, half_pos hδ, fun L hL => ?_⟩
  -- Define constant sequence of classes C _ := {X | X.HalfDensity ∧ L-recurrent (R+1, δ/2)-patches}
  let C : ℕ → Set Config := fun _ =>
    {X | X.HalfDensity ∧ ∀ z : E4, ∃ c : E4, dist z c ≤ L ∧ PatchNearLambda X (R + 1) (δ / 2) c}
  have hd : ∀ k, ∀ X ∈ C k, X.HalfDensity := fun _ _ hX => hX.1
  have hGL : GapLimits C := by
    intro n X t Z _ hX hv hZ_tb hZ_gap
    -- In each translated config (X k).translate (t k), pick patch center c_k within L of 0
    have hpatch : ∀ k : ℕ, ∃ (c : E4) (O : E4 ≃ₗᵢ[ℝ] E4) (b : E4),
        ‖c‖ ≤ L ∧ ‖b‖ ≤ 1 ∧
        ∀ i : (X k).Site, dist ((X k).pos i + t k) c < R + 1 →
          ∃ v ∈ Lambda, dist ((X k).pos i + t k) (O v + b) < δ / 2 := by
      intro k
      obtain ⟨c₀, hc₀, g₀, hg₀⟩ := (hX k).2 (-t k)
      let c : E4 := c₀ + t k
      let g : E4 ≃ᵢ E4 := g₀.trans (IsometryEquiv.addRight (t k))
      obtain ⟨O, b, hb, hmap, _⟩ := rigid_copy_normalized g
      refine ⟨c, O, b, ?_, hb, fun i hi => ?_⟩
      · rw [dist_comm, dist_eq_norm, sub_neg_eq_add] at hc₀
        exact hc₀
      · have hi' : dist ((X k).pos i) c₀ < R + 1 := by
          simpa [c, dist_add_right] using hi
        obtain ⟨v, hvL, hvdist⟩ := hg₀ i hi'
        obtain ⟨w, hwL, hw_eq⟩ := hmap v hvL
        refine ⟨w, hwL, ?_⟩
        rw [hw_eq]
        simpa [g, dist_add_right] using hvdist
    choose c O b hc hb hprox using hpatch
    -- Compactness of closedBall 0 L × closedBall 0 1 × O(4) (represented via standard orthonormal basis)
    let bstd := EuclideanSpace.basisFun (Fin 4) ℝ
    let M : ℕ → (E4 × E4 × (Fin 4 → E4)) := fun k => (c k, b k, fun i => O k (bstd i))
    let Kset : Set (E4 × E4 × (Fin 4 → E4)) :=
      Metric.closedBall (0 : E4) L ×ˢ Metric.closedBall (0 : E4) 1 ×ˢ
        Set.pi Set.univ (fun _ : Fin 4 => Metric.closedBall (0 : E4) 1)
    have hK_compact : IsCompact Kset :=
      (isCompact_closedBall 0 L).prod ((isCompact_closedBall 0 1).prod
        (isCompact_univ_pi fun _ => isCompact_closedBall 0 1))
    have hM_mem : ∀ k : ℕ, M k ∈ Kset := fun k => by
      refine ⟨?_, ?_, fun i _ => ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]; exact hc k
      · rw [Metric.mem_closedBall, dist_zero_right]; exact hb k
      · rw [Metric.mem_closedBall, dist_zero_right, (O k).norm_map, bstd.orthonormal.1 i]
    obtain ⟨⟨clim, blim, flim⟩, _, s, hs_mono, hlim⟩ := hK_compact.tendsto_subseq hM_mem
    have hclim : Tendsto (fun k => c (s k)) atTop (𝓝 clim) :=
      continuous_fst.continuousAt.tendsto.comp hlim
    have hblim : Tendsto (fun k => b (s k)) atTop (𝓝 blim) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim
    have hflim : ∀ i : Fin 4, Tendsto (fun k => O (s k) (bstd i)) atTop (𝓝 (flim i)) := by
      intro i
      exact ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hlim
    -- Limit orthonormal basis flim gives a limiting orthogonal map Olim : E4 ≃ₗᵢ[ℝ] E4
    have hflim_on : Orthonormal ℝ flim := by
      rw [orthonormal_iff_ite]
      intro i j
      have h1 : Tendsto (fun k => ⟪O (s k) (bstd i), O (s k) (bstd j)⟫_ℝ) atTop (𝓝 ⟪flim i, flim j⟫_ℝ) :=
        (hflim i).inner (hflim j)
      have hconst : ∀ k, ⟪O (s k) (bstd i), O (s k) (bstd j)⟫_ℝ = if i = j then 1 else 0 := by
        intro k
        rw [(O (s k)).inner_map_map]
        exact (orthonormal_iff_ite.mp bstd.orthonormal) i j
      simp_rw [hconst] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    let bflim : OrthonormalBasis (Fin 4) ℝ E4 :=
      OrthonormalBasis.mk hflim_on (le_of_eq (Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hflim_on.linearIndependent, Fintype.card_fin,
          finrank_euclideanSpace_fin])).symm)
    let Olim : E4 ≃ₗᵢ[ℝ] E4 := bstd.repr.trans bflim.repr.symm
    have hOlim_pt : ∀ v : E4, Tendsto (fun k => O (s k) v) atTop (𝓝 (Olim v)) := by
      intro v
      let coeff : Fin 4 → ℝ := fun i => ⟪bstd i, v⟫_ℝ
      have hv_exp : v = ∑ i : Fin 4, coeff i • bstd i := (bstd.sum_repr' v).symm
      have hO_eq : ∀ k, O (s k) v =
          coeff 0 • O (s k) (bstd 0) + coeff 1 • O (s k) (bstd 1) +
          coeff 2 • O (s k) (bstd 2) + coeff 3 • O (s k) (bstd 3) := fun k => by
        conv_lhs => rw [hv_exp]
        rw [map_sum, Fin.sum_univ_four]
        simp only [map_smul]
      have hOlim_bstd : ∀ i : Fin 4, Olim (bstd i) = flim i := fun i => by
        have hbf : bflim i = flim i := by simp [bflim]
        rw [← hbf]
        apply bflim.repr.injective
        simp only [Olim, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
        ext j
        rw [bstd.repr_apply_apply, bflim.repr_apply_apply]
        rw [(orthonormal_iff_ite.mp bstd.orthonormal) j i, (orthonormal_iff_ite.mp bflim.orthonormal) j i]
      have hOlim_eq : Olim v =
          coeff 0 • flim 0 + coeff 1 • flim 1 + coeff 2 • flim 2 + coeff 3 • flim 3 := by
        conv_lhs => rw [hv_exp]
        rw [map_sum, Fin.sum_univ_four]
        simp only [map_smul, hOlim_bstd]
      simp_rw [hO_eq]; rw [hOlim_eq]
      exact ((((hflim 0).const_smul (coeff 0)).add ((hflim 1).const_smul (coeff 1))).add
        ((hflim 2).const_smul (coeff 2))).add ((hflim 3).const_smul (coeff 3))
    -- Now prove Z satisfies PatchNearLambda Z R δ clim with rigid motion glim(v) = Olim v + blim!
    let glim : E4 ≃ᵢ E4 := Olim.toIsometryEquiv.trans (IsometryEquiv.addLeft blim)
    have hZ_patch : PatchNearLambda Z R δ clim := by
      refine ⟨glim, fun j hj => ?_⟩
      -- Subsequence vague convergence along s
      have hv_sub : Config.Vague (fun k => (X (s k)).translate (t (s k))) Z := by
        intro f hf hfc
        exact (hv f hf hfc).comp hs_mono.tendsto_atTop
      -- Choose small tolerance η > 0 so that site approximation stays inside B(c_{s k}, R+1)
      let η : ℝ := min (1 / 4) (δ / 8)
      have hη : 0 < η := lt_min (by norm_num) (by positivity)
      have hnear := vague_eventually_near_site hv_sub j hη
      have hc_ev : ∀ᶠ (k : ℕ) in atTop, dist (c (s k)) clim < 1 / 4 :=
        Metric.tendsto_nhds.mp hclim (1 / 4) (by norm_num)
      have hb_ev : ∀ᶠ (k : ℕ) in atTop, dist (b (s k)) blim < δ / 8 :=
        Metric.tendsto_nhds.mp hblim (δ / 8) (by positivity)
      -- Bounded region of Λ containing all possible grid partners: ‖v‖ ≤ R + L + 5 + δ
      let Mv : ℝ := R + L + 5 + δ
      have hFfin : (Lambda ∩ Metric.closedBall (0 : E4) Mv).Finite := lambda_closedBall_finite Mv
      let F : Finset E4 := hFfin.toFinset
      have hO_ev : ∀ᶠ (k : ℕ) in atTop, ∀ v ∈ F, dist (O (s k) v) (Olim v) < δ / 8 := by
        induction F using Finset.induction_on with
        | empty => exact Eventually.of_forall fun _ _ hv => (Finset.notMem_empty _ hv).elim
        | @insert v F' _ ih =>
          have hv_ev : ∀ᶠ (k : ℕ) in atTop, dist (O (s k) v) (Olim v) < δ / 8 :=
            Metric.tendsto_nhds.mp (hOlim_pt v) (δ / 8) (by positivity)
          filter_upwards [hv_ev, ih] with k hkv hkF' w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact hkv
          · exact hkF' w hw'
      obtain ⟨k, ⟨i, hi_near⟩, hck, hbk, hOk⟩ :=
        (hnear.and (hc_ev.and (hb_ev.and hO_ev))).exists
      -- Check dist ((X (s k)).pos i + t (s k)) (c (s k)) < R + 1
      have hi_in : dist ((X (s k)).pos i + t (s k)) (c (s k)) < R + 1 := by
        have h1 : dist ((X (s k)).pos i + t (s k)) (Z.pos j) < 1 / 4 :=
          lt_of_lt_of_le hi_near (min_le_left _ _)
        have htri1 := dist_triangle ((X (s k)).pos i + t (s k)) (Z.pos j) clim
        have htri2 := dist_triangle ((X (s k)).pos i + t (s k)) clim (c (s k))
        rw [dist_comm clim (c (s k))] at htri2
        linarith
      obtain ⟨v, hvL, hvdist⟩ := hprox (s k) i hi_in
      -- Show v ∈ F (i.e. ‖v‖ ≤ Mv)
      have hv_norm : ‖v‖ ≤ Mv := by
        have h1 : ‖O (s k) v‖ = ‖v‖ := (O (s k)).norm_map v
        have h2 : ‖O (s k) v‖ ≤ dist ((X (s k)).pos i + t (s k)) (O (s k) v + b (s k)) +
            dist ((X (s k)).pos i + t (s k)) (c (s k)) + ‖c (s k)‖ + ‖b (s k)‖ := by
          let u1 : E4 := (O (s k) v + b (s k)) - ((X (s k)).pos i + t (s k))
          let u2 : E4 := ((X (s k)).pos i + t (s k)) - c (s k)
          have ha : O (s k) v = u1 + u2 + c (s k) - b (s k) := by dsimp only [u1, u2]; abel
          calc ‖O (s k) v‖
              ≤ ‖u1‖ + ‖u2‖ + ‖c (s k)‖ + ‖b (s k)‖ := by
                  rw [ha]
                  have t1 := norm_sub_le (u1 + u2 + c (s k)) (b (s k))
                  have t2 := norm_add_le (u1 + u2) (c (s k))
                  have t3 := norm_add_le u1 u2
                  linarith
            _ = dist ((X (s k)).pos i + t (s k)) (O (s k) v + b (s k)) +
                dist ((X (s k)).pos i + t (s k)) (c (s k)) + ‖c (s k)‖ + ‖b (s k)‖ := by
                  dsimp only [u1, u2]
                  rw [dist_comm ((X (s k)).pos i + t (s k)), dist_eq_norm, dist_eq_norm]
        have h5 : dist ((X (s k)).pos i + t (s k)) (O (s k) v + b (s k)) < δ / 2 := hvdist
        have h6 : dist ((X (s k)).pos i + t (s k)) (c (s k)) < R + 1 := hi_in
        calc ‖v‖ = ‖O (s k) v‖ := h1.symm
          _ ≤ dist ((X (s k)).pos i + t (s k)) (O (s k) v + b (s k)) +
              dist ((X (s k)).pos i + t (s k)) (c (s k)) + ‖c (s k)‖ + ‖b (s k)‖ := h2
          _ ≤ δ / 2 + (R + 1) + L + 1 := by linarith [h5, h6, hc (s k), hb (s k)]
          _ ≤ Mv := by dsimp only [Mv]; linarith [hδ]
      have hvF : v ∈ F := hFfin.mem_toFinset.mpr
        ⟨hvL, by rw [Metric.mem_closedBall, dist_zero_right]; exact hv_norm⟩
      refine ⟨v, hvL, ?_⟩
      have hglim_v : glim v = Olim v + blim := by
        simp [glim, add_comm]
      rw [hglim_v]
      have hd1 : dist (Z.pos j) ((X (s k)).pos i + t (s k)) < δ / 8 := by
        rw [dist_comm]; exact lt_of_lt_of_le hi_near (min_le_right _ _)
      have hd2 : dist (O (s k) v + b (s k)) (Olim v + blim) < δ / 4 := by
        have htri := dist_triangle (O (s k) v + b (s k)) (Olim v + b (s k)) (Olim v + blim)
        rw [dist_add_right, dist_add_left] at htri
        linarith [hOk v hvF, hbk]
      have htri1 := dist_triangle (Z.pos j) ((X (s k)).pos i + t (s k)) (Olim v + blim)
      have htri2 := dist_triangle ((X (s k)).pos i + t (s k)) (O (s k) v + b (s k)) (Olim v + blim)
      linarith
    exact hone Z hZ_tb hZ_gap ⟨clim, hZ_patch⟩
  obtain ⟨k₀, a₀, ha₀, hcomp⟩ := hG C hd hGL
  exact ⟨a₀, ha₀, fun X hXd hXp a ha ha0 => hcomp k₀ le_rfl X ⟨hXd, hXp⟩ a ha ha0⟩

/-- **Theorem 2 (§1 & §6):** From `RecurrentPatchesStmt` and `B_LocalChart`,
proves `Theorem2Stmt` (`L = 1`). -/
theorem theorem2_of_recurrent_patches
    (hRec : RecurrentPatchesStmt) (hB : B_LocalChart) : Theorem2Stmt := by
  obtain ⟨R, δ, hR, hδ, hrec⟩ := hRec
  obtain ⟨a₀, ha₀, hcomp⟩ := hrec 1 zero_lt_one
  obtain ⟨ε, hε, hpatch⟩ := uniform_patch_of_local_chart hB hR hδ
  refine ⟨ε, a₀, hε, ha₀, fun V hV X hX hXd a ha ha0 => ?_⟩
  apply hcomp X hXd ?_ a ha ha0
  intro z
  exact ⟨z, by simp, hpatch V hV X hX z⟩

end AllOrdersGap.Sec6Theorem2
