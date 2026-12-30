-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Statements

/-!
# Section 6a: Global Distance Distortion by Subdivision & Uniform Rigid-Copy Approximation

Proves the two geometric lemmas of §6 from `B_LocalChart`:
1. **Subdivision (`chart_distortion_of_local`):** If `Y : E4 ≃ E4` maps `Λ` onto `V` and
   both `Y` and `Y.symm` are `(1 + η)`-Lipschitz on unit steps (`dist p q ≤ 1`), then
   `Y` is globally `(1 + η)`-Lipschitz and `Y.symm` is globally `(1 + η)`-Lipschitz,
   giving `(1 - η) dist u v ≤ dist (Y u) (Y v) ≤ (1 + η) dist u v` for all `u, v ∈ Λ`.
2. **Polarization & compactness (`uniform_patch_of_local_chart`):** For every `R > 0`
   and `δ > 0`, there exists `ε > 0` such that for any grid `V` with `GridRegular V ε`
   and any `X` with `FromGridWithMotion V ε X`, every center `c : E4` satisfies
   `PatchNearLambda X (R + 1) δ c` (giving `Recurrent patches` with `L = 1` → `Theorem 2`).
-/

@[expose] public section
noncomputable section

namespace AllOrdersGap.Sec6Chart

open Real Filter
open scoped InnerProductSpace Topology Classical

/-! ## 1. Straight-Segment Subdivision (`B_LocalChart → B_ChartDistortion`) -/

/-- A map `f : E4 → E4` that is `L`-Lipschitz on steps of length `≤ 1` is globally
`L`-Lipschitz by subdividing straight segments into `N` equal steps. -/
lemma lipschitz_of_unit_step {f : E4 → E4} {L : ℝ} (_hL : 0 ≤ L)
    (hstep : ∀ p q : E4, dist p q ≤ 1 → dist (f p) (f q) ≤ L * dist p q) :
    ∀ p q : E4, dist (f p) (f q) ≤ L * dist p q := by
  intro p q
  by_cases hpq : p = q
  · subst hpq; simp
  obtain ⟨N, hN⟩ := exists_nat_gt (dist p q)
  have hNpos : 0 < N := by
    have hpos : 0 < dist p q := dist_pos.mpr hpq
    exact_mod_cast (lt_trans hpos hN)
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  let x : ℕ → E4 := fun k => p + ((k : ℝ) / (N : ℝ)) • (q - p)
  have hx0 : x 0 = p := by simp [x]
  have hxN : x N = q := by
    simp only [x, div_self hNR.ne', one_smul, add_sub_cancel]
  have hstep_dist : ∀ k : ℕ, dist (x k) (x (k + 1)) = dist p q / (N : ℝ) := by
    intro k
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : x k - x (k + 1) = (-(1 : ℝ) / (N : ℝ)) • (q - p) := by
      simp only [x]
      have h1 : ((k : ℝ) / (N : ℝ) - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) = -(1 : ℝ) / (N : ℝ) := by
        push_cast; field_simp; ring
      calc p + ((k : ℝ) / (N : ℝ)) • (q - p) - (p + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • (q - p))
          = ((k : ℝ) / (N : ℝ) - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) • (q - p) := by
            rw [sub_smul]; abel
        _ = (-(1 : ℝ) / (N : ℝ)) • (q - p) := by rw [h1]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos hNR,
      norm_sub_rev]
    ring
  -- Telescope by induction on m ≤ N
  have hind : ∀ m : ℕ, dist (f (x 0)) (f (x m)) ≤ (m : ℝ) * (L * (dist p q / (N : ℝ))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hd1 : dist (x m) (x (m + 1)) ≤ 1 := by
        rw [hstep_dist m, div_le_one hNR]
        exact hN.le
      have hsm := hstep (x m) (x (m + 1)) hd1
      rw [hstep_dist m] at hsm
      calc dist (f (x 0)) (f (x (m + 1)))
          ≤ dist (f (x 0)) (f (x m)) + dist (f (x m)) (f (x (m + 1))) := dist_triangle _ _ _
        _ ≤ (m : ℝ) * (L * (dist p q / (N : ℝ))) + L * (dist p q / (N : ℝ)) := add_le_add ih hsm
        _ = ((m + 1 : ℕ) : ℝ) * (L * (dist p q / (N : ℝ))) := by push_cast; ring
  have hfinal := hind N
  rw [hx0, hxN] at hfinal
  have hsimp : (N : ℝ) * (L * (dist p q / (N : ℝ))) = L * dist p q := by
    field_simp [hNR.ne']
  linarith

/-- Derivation of global `(1 ± η)` distance distortion on `Λ` from `B_LocalChart`
(§6). -/
theorem chart_distortion_of_local (hB : B_LocalChart) :
    ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧
      ∀ V : Set E4, GridRegular V ε →
        ∃ φ : Lambda ≃ V,
          ∀ u v : Lambda,
            (1 - η) * dist (u : E4) (v : E4) ≤ dist (φ u : E4) (φ v : E4) ∧
            dist (φ u : E4) (φ v : E4) ≤ (1 + η) * dist (u : E4) (v : E4) := by
  intro η hη
  obtain ⟨ε, hε, hchart⟩ := hB η hη
  refine ⟨ε, hε, fun V hV => ?_⟩
  obtain ⟨Y, hY_img, hY_lip, hY_inv⟩ := hchart V hV
  have hL : 0 ≤ 1 + η := by linarith
  have hY_glob := lipschitz_of_unit_step hL hY_lip
  have hY_inv_glob := lipschitz_of_unit_step hL hY_inv
  let φ : Lambda ≃ V :=
    { toFun := fun u => ⟨Y u.1, (hY_img u.1).mpr u.2⟩
      invFun := fun v => ⟨Y.symm v.1, (hY_img (Y.symm v.1)).mp (by simp)⟩
      left_inv := fun u => by ext; simp
      right_inv := fun v => by ext; simp }
  refine ⟨φ, fun u v => ?_⟩
  constructor
  · have h1 := hY_inv_glob (Y u.1) (Y v.1)
    simp only [Equiv.symm_apply_apply] at h1
    -- (1 - η)(1 + η) = 1 - η² ≤ 1, so (1 - η) * dist u v ≤ (1 - η)(1 + η) * dist (Y u) (Y v) ≤ dist (Y u) (Y v)
    by_cases hη1 : 1 ≤ η
    · have : (1 - η) * dist (u : E4) (v : E4) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) dist_nonneg
      exact this.trans dist_nonneg
    · have hprod : (1 - η) * (1 + η) ≤ 1 := by nlinarith
      have hpos : 0 ≤ 1 - η := by linarith
      calc (1 - η) * dist (u : E4) (v : E4)
          ≤ (1 - η) * ((1 + η) * dist (Y u.1) (Y v.1)) :=
            mul_le_mul_of_nonneg_left h1 hpos
        _ = ((1 - η) * (1 + η)) * dist (Y u.1) (Y v.1) := by ring
        _ ≤ 1 * dist (Y u.1) (Y v.1) := mul_le_mul_of_nonneg_right hprod dist_nonneg
        _ = dist (φ u : E4) (φ v : E4) := by simp [φ]
  · exact hY_glob u.1 v.1

/-! ## 2. Polarization & Compactness: Uniform Approximation by One Rigid Copy on Every Ball -/

/-- Real orthogonal basis of `ℝ⁴` lying in `Λ = D₄ / √8`: `(e_1+e_2, e_1-e_2, e_3+e_4, e_3-e_4) / √8`. -/
def lambdaBasis (i : Fin 4) : E4 :=
  (1 / Real.sqrt 8 : ℝ) •
    match i with
    | 0 => intVec ![1, 1, 0, 0]
    | 1 => intVec ![1, -1, 0, 0]
    | 2 => intVec ![0, 0, 1, 1]
    | 3 => intVec ![0, 0, 1, -1]

lemma lambdaBasis_mem (i : Fin 4) : lambdaBasis i ∈ Lambda := by
  fin_cases i
  all_goals
    refine ⟨_, ⟨_, fun k => by fin_cases k <;> rfl, by decide⟩, rfl⟩

lemma lambdaBasis_orth : ∀ i j : Fin 4,
    ⟪lambdaBasis i, lambdaBasis j⟫_ℝ = if i = j then (1 / 4 : ℝ) else 0 := by
  intro i j
  have hsq8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hs8ne : Real.sqrt 8 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hinv : (1 / Real.sqrt 8 : ℝ) * (1 / Real.sqrt 8) = 1 / 8 := by
    field_simp [hs8ne]; linarith
  have hdot : ∀ u v : Fin 4 → ℤ,
      ⟪(1 / Real.sqrt 8 : ℝ) • intVec u, (1 / Real.sqrt 8 : ℝ) • intVec v⟫_ℝ =
      (1 / 8 : ℝ) * ((u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 : ℤ) : ℝ) := by
    intro u v
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc, hinv]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, intVec, Fin.sum_univ_four]
    push_cast; ring
  fin_cases i <;> fin_cases j <;> simp only [lambdaBasis, hdot] <;> norm_num

/-- Any map `ψ : S → E4` on a set `S` containing `0` and `lambdaBasis 0..3` that preserves
all pairwise distances (`dist (ψ u) (ψ v) = dist u v` and `ψ 0 = 0`) agrees on `S` with a
single linear isometry `O : E4 ≃ₗᵢ[ℝ] E4` (§6 polarization test). -/
lemma eq_linearIsometry_of_dist_preserving {S : Set E4}
    (h0 : (0 : E4) ∈ S) (hb : ∀ i : Fin 4, lambdaBasis i ∈ S)
    {ψ : E4 → E4} (hψ0 : ψ 0 = 0)
    (hdist : ∀ u ∈ S, ∀ v ∈ S, dist (ψ u) (ψ v) = dist u v) :
    ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ u ∈ S, ψ u = O u := by
  -- Polarization: ψ preserves all inner products on S
  have hnorm : ∀ u ∈ S, ‖ψ u‖ = ‖u‖ := by
    intro u hu
    have h := hdist u hu 0 h0
    simpa [hψ0, dist_zero_right] using h
  have hinner : ∀ u ∈ S, ∀ v ∈ S, ⟪ψ u, ψ v⟫_ℝ = ⟪u, v⟫_ℝ := by
    intro u hu v hv
    have h1 := hdist u hu v hv
    rw [dist_eq_norm, dist_eq_norm] at h1
    have hsq : ‖ψ u - ψ v‖ ^ 2 = ‖u - v‖ ^ 2 := by rw [h1]
    rw [norm_sub_sq_real, norm_sub_sq_real, hnorm u hu, hnorm v hv] at hsq
    linarith
  -- Construct orthonormal basis e_i = 2 • lambdaBasis i and image f_i = 2 • ψ (lambdaBasis i)
  let e : Fin 4 → E4 := fun i => (2 : ℝ) • lambdaBasis i
  let f : Fin 4 → E4 := fun i => (2 : ℝ) • ψ (lambdaBasis i)
  have he_on : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [e, inner_smul_left, inner_smul_right, RCLike.conj_to_real, lambdaBasis_orth]
    split_ifs <;> ring
  have hf_on : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [f, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      hinner _ (hb i) _ (hb j), lambdaBasis_orth]
    split_ifs <;> ring
  let be : OrthonormalBasis (Fin 4) ℝ E4 :=
    OrthonormalBasis.mk he_on (le_of_eq (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card he_on.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin])).symm)
  let bf : OrthonormalBasis (Fin 4) ℝ E4 :=
    OrthonormalBasis.mk hf_on (le_of_eq (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hf_on.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin])).symm)
  let O : E4 ≃ₗᵢ[ℝ] E4 := be.repr.trans bf.repr.symm
  refine ⟨O, fun u hu => ?_⟩
  have hO_inner : ∀ i : Fin 4, ⟪ψ u - O u, f i⟫_ℝ = 0 := by
    intro i
    rw [inner_sub_left]
    have h1 : ⟪ψ u, f i⟫_ℝ = ⟪u, e i⟫_ℝ := by
      simp only [f, e, inner_smul_right, hinner u hu _ (hb i)]
    have h2 : ⟪O u, f i⟫_ℝ = ⟪u, e i⟫_ℝ := by
      have hbf : bf i = f i := by simp [bf]
      have hbe : be i = e i := by simp [be]
      rw [← hbf, ← hbe]
      simp only [O, LinearIsometryEquiv.trans_apply]
      have hrep := bf.repr_apply_apply (bf.repr.symm (be.repr u)) i
      simp only [LinearIsometryEquiv.apply_symm_apply, OrthonormalBasis.repr_apply_apply] at hrep
      rw [real_inner_comm (bf i), real_inner_comm (be i)]
      exact hrep.symm
    linarith
  have hzero : ψ u - O u = 0 := by
    apply bf.repr.injective
    ext i
    rw [map_zero, PiLp.zero_apply, bf.repr_apply_apply]
    have hbf : bf i = f i := by simp [bf]
    rw [hbf, real_inner_comm]
    exact hO_inner i
  exact sub_eq_zero.mp hzero

/-- Finite ball of `Λ = D₄ / √8` is finite. -/
lemma lambda_closedBall_finite (M : ℝ) : (Lambda ∩ Metric.closedBall (0 : E4) M).Finite := by
  have hD : (D4 ∩ Metric.closedBall (0 : E4) (Real.sqrt 8 * M + 1)).Finite := by
    have hcb := checkerboard.finite (Real.sqrt 8 * M + 2)
    refine (hcb.image (Subtype.val : D4 → E4)).subset ?_
    rintro v ⟨hvD, hvB⟩
    refine ⟨⟨v, hvD⟩, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hvB
    show ‖v‖ < Real.sqrt 8 * M + 2
    linarith
  refine (hD.image (fun v : E4 => (1 / Real.sqrt 8 : ℝ) • v)).subset ?_
  rintro x ⟨⟨v, hvD, rfl⟩, hxB⟩
  refine ⟨v, ⟨hvD, ?_⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hxB ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hxB
  have hsq : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hle : ‖v‖ ≤ Real.sqrt 8 * M := by
    have : ‖v‖ / Real.sqrt 8 ≤ M := by rwa [one_div, inv_mul_eq_div] at hxB
    linarith [(div_le_iff₀ hsq).mp this]
  linarith

/-- **Key §6 finite-ball rigidity lemma:** For any `M ≥ 1` and `δ > 0`, there exists `η > 0`
such that any map `ψ : Lambda → E4` with `ψ 0 = 0` and `(1 - η) dist u v ≤ dist (ψ u) (ψ v) ≤ (1 + η) dist u v`
agrees within `δ` with a single linear isometry `O : E4 ≃ₗᵢ[ℝ] E4` on `Lambda ∩ closedBall 0 M`. -/
lemma rigid_approx_on_ball {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ ψ : E4 → E4, ψ 0 = 0 →
        (∀ u ∈ Lambda, ∀ v ∈ Lambda,
          (1 - η) * dist u v ≤ dist (ψ u) (ψ v) ∧ dist (ψ u) (ψ v) ≤ (1 + η) * dist u v) →
        ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ u ∈ Lambda, ‖u‖ ≤ M → dist (ψ u) (O u) < δ := by
  by_contra hno
  push Not at hno
  have hbad : ∀ n : ℕ, ∃ ψ : E4 → E4, ψ 0 = 0 ∧
      (∀ u ∈ Lambda, ∀ v ∈ Lambda,
        (1 - 1 / ((n : ℝ) + 3)) * dist u v ≤ dist (ψ u) (ψ v) ∧
        dist (ψ u) (ψ v) ≤ (1 + 1 / ((n : ℝ) + 3)) * dist u v) ∧
      ∀ O : E4 ≃ₗᵢ[ℝ] E4, ∃ u ∈ Lambda, ‖u‖ ≤ M ∧ δ ≤ dist (ψ u) (O u) := by
    intro n
    have hηpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
    have hηhalf : (1 / ((n : ℝ) + 3) : ℝ) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact hno (1 / ((n : ℝ) + 3)) hηpos hηhalf
  choose ψ hψ0 hψdist hψfail using hbad
  -- Work on the finite set F = (Lambda ∩ closedBall 0 M) ∪ {0} ∪ {lambdaBasis 0..3}
  let Fset : Set E4 := (Lambda ∩ Metric.closedBall (0 : E4) M) ∪ {0} ∪ Set.range lambdaBasis
  have hFfin : Fset.Finite :=
    ((lambda_closedBall_finite M).union (Set.finite_singleton 0)).union (Set.finite_range _)
  let F : Finset E4 := hFfin.toFinset
  have hF_sub : ∀ u ∈ F, u ∈ Lambda := by
    intro u hu
    have hm := hFfin.mem_toFinset.mp hu
    rcases hm with (⟨huL, _⟩ | rfl) | ⟨i, rfl⟩
    · exact huL
    · exact ⟨0, ⟨0, fun _ => by simp, by simp⟩, by simp⟩
    · exact lambdaBasis_mem i
  have h0F : (0 : E4) ∈ F := hFfin.mem_toFinset.mpr (Or.inl (Or.inr rfl))
  have hbF : ∀ i : Fin 4, lambdaBasis i ∈ F := fun i =>
    hFfin.mem_toFinset.mpr (Or.inr ⟨i, rfl⟩)
  -- Sequence of restrictions f_n : F → E4 stays in a compact product of closed balls
  let Rbound : ℝ := 2 * (M + 2)
  have hball : ∀ n : ℕ, ∀ u : F, ψ n u.1 ∈ Metric.closedBall (0 : E4) Rbound := by
    intro n u
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := (hψdist n u.1 (hF_sub u.1 u.2) 0 (hF_sub 0 h0F)).2
    rw [hψ0 n, dist_zero_right, dist_zero_right] at h1
    have hu_le : ‖u.1‖ ≤ M + 2 := by
      have hm := hFfin.mem_toFinset.mp u.2
      rcases hm with (⟨_, huB⟩ | h0) | ⟨i, hi⟩
      · rw [Metric.mem_closedBall, dist_zero_right] at huB; linarith
      · rw [Set.mem_singleton_iff.mp h0]; simp; linarith
      · rw [← hi]
        have hnsq : ‖lambdaBasis i‖ ^ 2 = 1 / 4 := by
          rw [← real_inner_self_eq_norm_sq, lambdaBasis_orth]; simp
        have : ‖lambdaBasis i‖ ≤ 1 := by nlinarith [norm_nonneg (lambdaBasis i)]
        linarith
    have hfac : (1 + 1 / ((n : ℝ) + 3)) ≤ 2 := by
      have : (1 / ((n : ℝ) + 3) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    nlinarith [norm_nonneg u.1]
  have hK : IsCompact (Set.pi Set.univ fun _ : F => Metric.closedBall (0 : E4) Rbound) :=
    isCompact_univ_pi fun _ => isCompact_closedBall 0 Rbound
  obtain ⟨φlim, _, s, hs_mono, hlim⟩ :=
    hK.tendsto_subseq (x := fun n (u : F) => ψ n u.1) (fun n u _ => hball n u)
  -- Extend φlim to E4 → E4
  let ψlim : E4 → E4 := fun x => if hx : x ∈ F then φlim ⟨x, hx⟩ else 0
  have hlim_pt : ∀ u ∈ F, Tendsto (fun k => ψ (s k) u) atTop (𝓝 (ψlim u)) := by
    intro u hu
    have h1 := (tendsto_pi_nhds.mp hlim) ⟨u, hu⟩
    simpa [ψlim, hu] using h1
  have hψlim0 : ψlim 0 = 0 := by
    have h1 := hlim_pt 0 h0F
    have h2 : Tendsto (fun k => ψ (s k) 0) atTop (𝓝 (0 : E4)) := by
      simp only [hψ0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hψlim_dist : ∀ u ∈ (F : Set E4), ∀ v ∈ (F : Set E4), dist (ψlim u) (ψlim v) = dist u v := by
    intro u hu v hv
    have hd_lim : Tendsto (fun k => dist (ψ (s k) u) (ψ (s k) v)) atTop (𝓝 (dist (ψlim u) (ψlim v))) :=
      (hlim_pt u hu).dist (hlim_pt v hv)
    have hη0 : Tendsto (fun k => (1 : ℝ) / ((s k : ℝ) + 3)) atTop (𝓝 0) := by
      have htop : Tendsto (fun k => (s k : ℝ) + 3) atTop atTop :=
        tendsto_atTop_mono (fun k : ℕ => show (s k : ℝ) ≤ (s k : ℝ) + 3 by linarith)
          (tendsto_natCast_atTop_atTop.comp hs_mono.tendsto_atTop)
      exact (tendsto_inv_atTop_zero.comp htop).congr fun k => (one_div _).symm
    have hlo : Tendsto (fun k => (1 - 1 / ((s k : ℝ) + 3)) * dist u v) atTop (𝓝 (dist u v)) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hη0
      have h2 := h1.mul (tendsto_const_nhds (x := dist u v))
      simpa using h2
    have hhi : Tendsto (fun k => (1 + 1 / ((s k : ℝ) + 3)) * dist u v) atTop (𝓝 (dist u v)) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hη0
      have h2 := h1.mul (tendsto_const_nhds (x := dist u v))
      simpa using h2
    have hsq := tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
      (fun k => (hψdist (s k) u (hF_sub u hu) v (hF_sub v hv)).1)
      (fun k => (hψdist (s k) u (hF_sub u hu) v (hF_sub v hv)).2)
    exact tendsto_nhds_unique hd_lim hsq
  obtain ⟨O, hO⟩ := eq_linearIsometry_of_dist_preserving h0F hbF hψlim0 hψlim_dist
  -- Since F is finite and ψ (s k) → ψlim = O on F, for large k dist (ψ (s k) u) (O u) < δ on all u ∈ F!
  have hev : ∀ u : F, ∀ᶠ (k : ℕ) in atTop, dist (ψ (s k) u.1) (O u.1) < δ := by
    intro u
    rw [← hO u.1 u.2]
    exact Metric.tendsto_nhds.mp (hlim_pt u.1 u.2) δ hδ
  have hall_ev : ∀ᶠ (k : ℕ) in atTop, ∀ u : F, dist (ψ (s k) u.1) (O u.1) < δ :=
    eventually_all.mpr hev
  obtain ⟨k, hk⟩ := hall_ev.exists
  obtain ⟨u, huL, huM, hfail⟩ := hψfail (s k) O
  have huF : u ∈ F := hFfin.mem_toFinset.mpr
    (Or.inl (Or.inl ⟨huL, by rw [Metric.mem_closedBall, dist_zero_right]; exact huM⟩))
  exact not_lt_of_ge hfail (hk ⟨u, huF⟩)

/-- **§6 Uniform patch property from `B_LocalChart`:** For every `R > 0` and `δ > 0`,
there exists `ε > 0` such that any `GridRegular V ε` and `FromGridWithMotion V ε X`
satisfy `PatchNearLambda X (R + 1) δ c` at EVERY center `c : E4` (`L = 1` in Recurrent patches). -/
theorem uniform_patch_of_local_chart (hB : B_LocalChart) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ V : Set E4, GridRegular V ε →
        ∀ X : Config, FromGridWithMotion V ε X →
          ∀ c : E4, PatchNearLambda X (R + 1) δ c := by
  let M : ℝ := 4 * (R + 2)
  have hM : 1 ≤ M := by dsimp [M]; linarith
  obtain ⟨η, hη_pos, hη_half, happrox⟩ := rigid_approx_on_ball hM (half_pos hδ)
  obtain ⟨ε₀, hε₀, hdist⟩ := chart_distortion_of_local hB η hη_pos
  refine ⟨min ε₀ (min (δ / 2) (1 / 2)), lt_min hε₀ (lt_min (half_pos hδ) (by norm_num)),
    fun V hV X hX c => ?_⟩
  have hε_le0 : min ε₀ (min (δ / 2) (1 / 2)) ≤ ε₀ := min_le_left _ _
  have hε_δ : min ε₀ (min (δ / 2) (1 / 2)) ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_half : min ε₀ (min (δ / 2) (1 / 2)) ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- Monotonicity of GridRegular in ε
  have hV0 : GridRegular V ε₀ := by
    refine ⟨hV.1, hV.2.1, fun v hv => ?_⟩
    obtain ⟨hsep, F, hFc, hvF, hFV, hFdist⟩ := hV.2.2 v hv
    exact ⟨fun w hw hne => le_trans (by linarith) (hsep w hw hne),
      F, hFc, hvF, hFV, fun w hw => le_trans (hFdist w hw) (by linarith)⟩
  obtain ⟨φ, hφ⟩ := hdist V hV0
  obtain ⟨origin, horig⟩ := hX
  -- If no site of X lies in B(c, R + 1), any rigid copy works vacuously!
  by_cases hne : ∃ i₀ : X.Site, dist (X.pos i₀) c < R + 1
  · obtain ⟨i₀, hi₀⟩ := hne
    -- Recenter at the original grid site v₀ = origin i₀ ∈ V with preimage u₀ = φ.symm v₀ ∈ Λ
    let v₀ : V := ⟨origin i₀, (horig i₀).1⟩
    let u₀ : Lambda := φ.symm v₀
    have hv₀_eq : (φ u₀ : E4) = origin i₀ := by simp [u₀, v₀]
    -- Define recentered map ψ(u) = φ(u + u₀) - φ(u₀) for u ∈ Λ
    have hLambda_add : ∀ u ∈ Lambda, ∀ w ∈ Lambda, u + w ∈ Lambda := by
      rintro u ⟨du, ⟨zu, hzu, heu⟩, rfl⟩ w ⟨dw, ⟨zw, hzw, hew⟩, rfl⟩
      refine ⟨du + dw, ⟨zu + zw, fun k => by simp [hzu, hzw], ?_⟩, by rw [smul_add]⟩
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      exact heu.add hew
    have hLambda_sub : ∀ u ∈ Lambda, ∀ w ∈ Lambda, u - w ∈ Lambda := by
      rintro u ⟨du, ⟨zu, hzu, heu⟩, rfl⟩ w ⟨dw, ⟨zw, hzw, hew⟩, rfl⟩
      refine ⟨du - dw, ⟨zu - zw, fun k => by simp [hzu, hzw], ?_⟩, by rw [smul_sub]⟩
      simp only [Pi.sub_apply, Finset.sum_sub_distrib]
      exact heu.sub hew
    let ψ : E4 → E4 := fun u =>
      if hu : u ∈ Lambda then (φ ⟨u + u₀.1, hLambda_add u hu u₀.1 u₀.2⟩ : E4) - origin i₀ else 0
    have hψ0 : ψ 0 = 0 := by
      have h0L : (0 : E4) ∈ Lambda := ⟨0, ⟨0, fun _ => by simp, by simp⟩, by simp⟩
      simp only [ψ, h0L, ↓reduceDIte, zero_add, Subtype.coe_eta, hv₀_eq, sub_self]
    have hψ_dist : ∀ u ∈ Lambda, ∀ w ∈ Lambda,
        (1 - η) * dist u w ≤ dist (ψ u) (ψ w) ∧ dist (ψ u) (ψ w) ≤ (1 + η) * dist u w := by
      intro u hu w hw
      simp only [ψ, hu, hw, ↓reduceDIte, dist_sub_right]
      have h1 := hφ ⟨u + u₀.1, hLambda_add u hu u₀.1 u₀.2⟩ ⟨w + u₀.1, hLambda_add w hw u₀.1 u₀.2⟩
      simpa [dist_add_right] using h1
    obtain ⟨O, hO⟩ := happrox ψ hψ0 hψ_dist
    -- Rigid motion g(z) = O(z - u₀) + origin i₀ = O z + (origin i₀ - O u₀)
    let g : E4 ≃ᵢ E4 :=
      O.toIsometryEquiv.trans (IsometryEquiv.addLeft (origin i₀ - O u₀.1))
    refine ⟨g, fun i hi => ?_⟩
    -- Take label w = φ.symm (origin i) ∈ Λ; set u = w - u₀ ∈ Λ
    let w : Lambda := φ.symm ⟨origin i, (horig i).1⟩
    have hw_eq : (φ w : E4) = origin i := by simp [w]
    let u : E4 := w.1 - u₀.1
    have huL : u ∈ Lambda := hLambda_sub w.1 w.2 u₀.1 u₀.2
    -- Bound ‖u‖ = dist w u₀ ≤ 2 * dist (origin i) (origin i₀) ≤ 2 * (2*(R+1) + 2ε) ≤ 4(R+2) = M
    have hdist_orig : dist (origin i) (origin i₀) ≤ 2 * (R + 1) + 1 := by
      calc dist (origin i) (origin i₀)
          ≤ dist (origin i) (X.pos i) + dist (X.pos i) c + dist c (X.pos i₀) +
            dist (X.pos i₀) (origin i₀) := by
              have h1 := dist_triangle (origin i) (X.pos i) (origin i₀)
              have h2 := dist_triangle (X.pos i) c (origin i₀)
              have h3 := dist_triangle c (X.pos i₀) (origin i₀)
              linarith
        _ ≤ min ε₀ (min (δ / 2) (1 / 2)) + (R + 1) + (R + 1) + min ε₀ (min (δ / 2) (1 / 2)) := by
              rw [dist_comm (origin i), dist_comm c]
              linarith [(horig i).2, (horig i₀).2, hi, hi₀]
        _ ≤ 2 * (R + 1) + 1 := by linarith
    have huM : ‖u‖ ≤ M := by
      have h1 := (hφ w u₀).1
      rw [hw_eq, hv₀_eq] at h1
      have hdist_u : dist (w : E4) (u₀ : E4) = ‖u‖ := dist_eq_norm w.1 u₀.1
      rw [hdist_u] at h1
      dsimp only [M]
      nlinarith
    have hψu : ψ u = origin i - origin i₀ := by
      have heq : (⟨u + u₀.1, hLambda_add u huL u₀.1 u₀.2⟩ : Lambda) = w := by
        ext; simp [u]
      simp only [ψ, huL, ↓reduceDIte, heq, hw_eq]
    have hgw : g w.1 = O u + origin i₀ := by
      simp only [g, IsometryEquiv.trans_apply, LinearIsometryEquiv.coe_toIsometryEquiv,
        IsometryEquiv.addLeft_apply, u, map_sub]
      abel
    refine ⟨w.1, w.2, ?_⟩
    have h1 : dist (origin i) (g w.1) < δ / 2 := by
      have h2 := hO u huL huM
      rw [hψu] at h2
      have h3 : dist (origin i - origin i₀) (O u) = dist (origin i) (O u + origin i₀) := by
        rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
      rw [hgw, ← h3]
      exact h2
    calc dist (X.pos i) (g w.1)
        ≤ dist (X.pos i) (origin i) + dist (origin i) (g w.1) := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt ((horig i).2.trans hε_δ) h1
      _ = δ := add_halves δ
  · push Not at hne
    refine ⟨IsometryEquiv.refl E4, fun i hi => absurd hi (not_lt_of_ge (hne i))⟩

end AllOrdersGap.Sec6Chart
