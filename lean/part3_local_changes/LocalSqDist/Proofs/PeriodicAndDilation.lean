-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalSqDist.Defs
public import LocalSqDist.Witnesses
public import LocalSqDist.Proofs.Interfaces

@[expose] public section

/-!
# Periodic Recentering Weak Limit and §5 Dilation Example

Split into a dedicated module to keep elaboration fast and modular:
1. `periodic_recentered_weak_limit`: uniform ball recentering of a periodic `CountingConfig`
   converges weakly in the vague topology to uniform fundamental-domain translation.
2. `sec5_dilation_example_proof`: `(1 + R_j⁻²) D₄ ∩ B_{R_j}` satisfies `SatisfiesHyp1` with
   eventual `J_L = 0` for every fixed `L > 0` while having strictly positive lower limiting
   global zero-offset failure fraction.
-/

namespace LocalSqDist

open Filter MeasureTheory Topology
open scoped ENNReal RealInnerProductSpace

/-- Extensionality for `CountingConfig`. -/
theorem countingConfig_ext {X Y : CountingConfig} (h : ∀ x : E4, X.mult x = Y.mult x) : X = Y := by
  cases X
  cases Y
  congr
  funext x
  exact h x

/-- Continuity of finite sums of continuous real-valued functions. -/
theorem continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Nearest-integer property of `round`: `|x - round x| ≤ |x - k|` for every integer `k`. -/
theorem abs_sub_round_le_abs_sub_int (x : ℝ) (k : ℤ) :
    |x - (round x : ℝ)| ≤ |x - (k : ℝ)| := by
  have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  by_cases hkx : k = round x
  · rw [hkx]
  · have hround_lo : (round x : ℝ) - 1 / 2 ≤ x := by
      have := abs_le.mp hhalf
      linarith
    have hround_hi : x ≤ (round x : ℝ) + 1 / 2 := by
      have := abs_le.mp hhalf
      linarith
    rcases lt_or_gt_of_ne hkx with hlt | hgt
    · have hle : k + 1 ≤ round x := by omega
      have hleR : (k : ℝ) + 1 ≤ (round x : ℝ) := by exact_mod_cast hle
      have hx_ge : (1 / 2 : ℝ) ≤ x - (k : ℝ) := by linarith
      exact le_trans hhalf (by rw [abs_of_nonneg (by linarith)]; linarith)
    · have hge : round x + 1 ≤ k := by omega
      have hgeR : (round x : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hge
      have hx_le : (1 / 2 : ℝ) ≤ (k : ℝ) - x := by linarith
      exact le_trans hhalf (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)

/-- Triangle inequality for `distInt`. -/
theorem distInt_sub_le (x y : ℝ) : distInt (x - y) ≤ distInt x + distInt y := by
  unfold distInt
  have hround : |x - y - ((round x - round y : ℤ) : ℝ)| ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := by
    have h1 : x - y - ((round x - round y : ℤ) : ℝ) = (x - (round x : ℝ)) - (y - (round y : ℝ)) := by
      push_cast; ring
    rw [h1]
    exact abs_sub _ _
  have hmin := abs_sub_round_le_abs_sub_int (x - y) (round x - round y)
  linarith

/-! ## Part 1: Periodic Recentering Weak Limit -/

/-- Continuity of `u ↦ X.translate (-u)` into the vague topology on `CountingConfig`. -/
private theorem continuous_translate_neg (X : CountingConfig) :
    Continuous (fun u : E4 => X.translate (-u)) := by
  rw [continuous_induced_rng]
  refine continuous_pi fun f => ?_
  rw [continuous_iff_continuousAt]
  intro u₀
  obtain ⟨Rf, hRf_pos, hRf⟩ : ∃ Rf : ℝ, 0 < Rf ∧ ∀ z : E4, f.1 z ≠ 0 → ‖z‖ < Rf := by
    obtain ⟨C, hC⟩ := f.2.2.isCompact.isBounded.subset_closedBall (0 : E4)
    refine ⟨max C 1 + 1, by positivity, fun z hz => ?_⟩
    have hmem : z ∈ tsupport f.1 := subset_tsupport _ (Function.mem_support.mpr hz)
    have h1 : ‖z‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC hmem
    linarith [le_max_left C 1]
  let S : Finset E4 := (X.locallyFinite (Rf + 1 + ‖u₀‖)).toFinset
  have hloc_eq : ∀ u ∈ Metric.ball u₀ 1,
      (X.translate (-u)).pairTest f.1 = ∑ x ∈ S, (X.mult x : ℝ) * f.1 (x - u) := by
    intro u hu
    unfold CountingConfig.pairTest CountingConfig.translate
    dsimp only
    have hshift_sum : (∑' x : E4, (X.mult (x - -u) : ℝ) * f.1 x) =
        ∑' y : E4, (X.mult y : ℝ) * f.1 (y - u) := by
      let e : E4 ≃ E4 := Equiv.subRight u
      rw [← Equiv.tsum_eq e]
      congr 1; funext y; simp [e]
    rw [hshift_sum]
    refine tsum_eq_sum fun y hy => ?_
    by_cases hf0 : f.1 (y - u) = 0
    · simp [hf0]
    · by_cases hm0 : X.mult y = 0
      · simp [hm0]
      · exfalso
        apply hy
        rw [Set.Finite.mem_toFinset]
        refine ⟨?_, hm0⟩
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖y - u‖ < Rf := hRf _ hf0
        have h2 : ‖u - u₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
        have htri : ‖y‖ ≤ ‖y - u‖ + ‖u - u₀‖ + ‖u₀‖ := by
          have heq : y = (y - u) + (u - u₀) + u₀ := by abel
          calc ‖y‖ = ‖(y - u) + (u - u₀) + u₀‖ := congrArg norm heq
            _ ≤ ‖(y - u) + (u - u₀)‖ + ‖u₀‖ := norm_add_le _ _
            _ ≤ ‖y - u‖ + ‖u - u₀‖ + ‖u₀‖ := add_le_add_left (norm_add_le _ _) _
        linarith
  have hcont_fin : Continuous (fun u : E4 => ∑ x ∈ S, (X.mult x : ℝ) * f.1 (x - u)) :=
    continuous_finset_sum' S _ fun x _ =>
      continuous_const.mul (f.2.1.comp (continuous_const.sub continuous_id))
  exact hcont_fin.continuousAt.congr
    (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds u₀ zero_lt_one) fun u hu => (hloc_eq u hu).symm)

/-- Agreement of `pairTest f` between `shiftListToConfig (X.toListInBall r) u` and `X.translate (-u)`
when `tsupport f ⊂ B_M` and `‖u‖ < r - M`. -/
private theorem shiftList_toListInBall_pairTest_eq
    (X : CountingConfig) (f : CcE4) {M r : ℝ} (u : E4)
    (hfM : ∀ z : E4, f.1 z ≠ 0 → ‖z‖ < M) (hur : ‖u‖ < r - M) :
    (shiftListToConfig (X.toListInBall r) u).pairTest f.1 = (X.translate (-u)).pairTest f.1 := by
  rw [shiftListToConfig_pairTest]
  have hlist_sum : (∑ i : Fin (X.toListInBall r).length, f.1 ((X.toListInBall r)[i] - u)) =
      ∑ x ∈ (X.locallyFinite r).toFinset, (X.mult x : ℝ) * f.1 (x - u) := by
    rw [← List.sum_ofFn]
    have hmap : List.ofFn (fun i : Fin (X.toListInBall r).length => f.1 ((X.toListInBall r)[i] - u)) =
        (X.toListInBall r).map (fun x => f.1 (x - u)) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp
    rw [hmap]
    have hflat : ∀ l : List E4,
        ((l.flatMap fun x => List.replicate (X.mult x) x).map (fun y => f.1 (y - u))).sum =
        (l.map fun x => (X.mult x : ℝ) * f.1 (x - u)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_replicate,
          List.sum_replicate, nsmul_eq_mul, List.map_cons, List.sum_cons]
    unfold CountingConfig.toListInBall
    rw [hflat]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hlist_sum]
  unfold CountingConfig.pairTest CountingConfig.translate
  dsimp only
  have hshift_sum : (∑' x : E4, (X.mult (x - -u) : ℝ) * f.1 x) =
      ∑' y : E4, (X.mult y : ℝ) * f.1 (y - u) := by
    let e : E4 ≃ E4 := Equiv.subRight u
    rw [← Equiv.tsum_eq e]
    congr 1; funext y; simp [e]
  rw [hshift_sum]
  symm
  refine tsum_eq_sum fun y hy => ?_
  by_cases hf0 : f.1 (y - u) = 0
  · simp [hf0]
  · by_cases hm0 : X.mult y = 0
    · simp [hm0]
    · exfalso
      apply hy
      rw [Set.Finite.mem_toFinset]
      refine ⟨?_, hm0⟩
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ‖y - u‖ < M := hfM _ hf0
      have htri : ‖y‖ ≤ ‖y - u‖ + ‖u‖ := by
        have heq : y = (y - u) + u := by abel
        exact (congrArg norm heq).le.trans (norm_add_le _ _)
      linarith

/-- Uniform approximation of `Φ (shiftListToConfig (X.toListInBall r) u)` by `Φ (X.translate (-u))`
for a periodic configuration `X` on the interior ball `B_{r - M}`. -/
private theorem periodic_uniform_interior_approx
    (X : CountingConfig) (L : Submodule ℤ E4) [DiscreteTopology L] [IsZLattice ℝ L]
    (hX_per : ∀ (u : E4) (v : L), X.translate (-(u + v.1)) = X.translate (-u))
    (Φ : BoundedContinuousFunction CountingConfig ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (r : ℝ) (u : E4), M < r → ‖u‖ < r - M →
      |Φ (shiftListToConfig (X.toListInBall r) u) - Φ (X.translate (-u))| < ε := by
  classical
  let bZ := Module.Free.chooseBasis ℤ L
  let bℝ := bZ.ofZLatticeBasis ℝ L
  let F : Set E4 := ZSpan.fundamentalDomain bℝ
  have hcompF : IsCompact (closure F) := (ZSpan.fundamentalDomain_isBounded bℝ).isCompact_closure
  have hcont_tr := continuous_translate_neg X
  have hnbhd : ∀ t ∈ closure F,
      ∃ (S : Finset CcE4) (δ : ℝ), 0 < δ ∧
        ∀ Z : CountingConfig,
          (∀ f ∈ S, |Z.pairTest f.1 - (X.translate (-t)).pairTest f.1| < δ) →
          |Φ Z - Φ (X.translate (-t))| < ε / 2 := by
    intro t _
    have hmem_nhds : Φ ⁻¹' Metric.ball (Φ (X.translate (-t))) (ε / 2) ∈ nhds (X.translate (-t)) :=
      Φ.continuous.continuousAt (Metric.ball_mem_nhds _ (by linarith))
    rw [nhds_induced, Filter.mem_comap] at hmem_nhds
    obtain ⟨V, hV_nhds, hV_sub⟩ := hmem_nhds
    rw [nhds_pi, Filter.mem_pi] at hV_nhds
    obtain ⟨I, hIfin, tSet, htSet, hpi_sub⟩ := hV_nhds
    have hδ_each : ∀ f : CcE4, f ∈ I →
        ∃ δ : ℝ, 0 < δ ∧ Metric.ball ((X.translate (-t)).pairTest f.1) δ ⊆ tSet f := fun f _ =>
      Metric.mem_nhds_iff.mp (htSet f)
    choose δf hδf_pos hδf_sub using hδ_each
    let S : Finset CcE4 := hIfin.toFinset
    let gδ : CcE4 → ℝ := fun f => if h : f ∈ I then δf f h else 1
    let δ : ℝ := S.fold min 1 gδ
    have hδ_pos : 0 < δ := by
      have hfold_pos : ∀ s : Finset CcE4, (∀ f ∈ s, 0 < gδ f) → 0 < s.fold min 1 gδ := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hpos; rw [Finset.fold_insert ha]
          exact lt_min (hpos a (Finset.mem_insert_self a s))
            (ih fun f hf => hpos f (Finset.mem_insert_of_mem hf))
      exact hfold_pos S fun f hf => by
        have hfI : f ∈ I := hIfin.mem_toFinset.mp hf
        simp [gδ, hfI, hδf_pos f hfI]
    have hδ_le : ∀ f (hf : f ∈ I), δ ≤ δf f hf := by
      intro f hf
      have hfS : f ∈ S := hIfin.mem_toFinset.mpr hf
      have hfold_le : ∀ s : Finset CcE4, ∀ a ∈ s, s.fold min 1 gδ ≤ gδ a := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro a ha; simp at ha
        | insert b s hb ih =>
          intro a ha; rw [Finset.fold_insert hb]
          rcases Finset.mem_insert.mp ha with rfl | has
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (ih a has)
      simpa [gδ, hf] using hfold_le S f hfS
    refine ⟨S, δ, hδ_pos, fun Z hZ => ?_⟩
    have hZ_pi : (fun f : CcE4 => Z.pairTest f.1) ∈ Set.pi I tSet := by
      intro f hf
      apply hδf_sub f hf
      rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_lt_of_le (hZ f (hIfin.mem_toFinset.mpr hf)) (hδ_le f hf)
    simpa [Metric.mem_ball, Real.dist_eq] using hV_sub (hpi_sub hZ_pi)
  let U : E4 → Set E4 := fun t =>
    if h : t ∈ closure F then
      let S := (hnbhd t h).choose
      let δ := (hnbhd t h).choose_spec.choose
      {u : E4 | ∀ f ∈ S, |(X.translate (-u)).pairTest f.1 - (X.translate (-t)).pairTest f.1| < δ}
    else ∅
  have hU_open : ∀ t : E4, IsOpen (U t) := by
    intro t
    by_cases ht : t ∈ closure F
    · simp only [U, ht, dite_true]
      set S := (hnbhd t ht).choose
      set δ := (hnbhd t ht).choose_spec.choose
      have heq : {u : E4 | ∀ f ∈ S, |(X.translate (-u)).pairTest f.1 - (X.translate (-t)).pairTest f.1| < δ} =
          ⋂ f ∈ S, {u : E4 | |(X.translate (-u)).pairTest f.1 - (X.translate (-t)).pairTest f.1| < δ} := by
        ext u; simp
      rw [heq]
      refine isOpen_biInter_finset fun f _ => ?_
      have hcf : Continuous (fun u : E4 => (X.translate (-u)).pairTest f.1) :=
        ((continuous_apply f).comp
          (continuous_induced_dom (f := fun Z : CountingConfig => fun g : CcE4 => Z.pairTest g.1))).comp hcont_tr
      exact isOpen_lt (hcf.sub continuous_const).abs continuous_const
    · simp [U, ht]
  have hU_cov : closure F ⊆ ⋃ t ∈ closure F, U t := by
    intro t ht
    rw [Set.mem_iUnion₂]
    refine ⟨t, ht, ?_⟩
    simp only [U, ht, dite_true, Set.mem_ofPred_eq]
    intro f _
    rw [sub_self, abs_zero]
    exact (hnbhd t ht).choose_spec.choose_spec.1
  obtain ⟨Tfin, hTsub, hTfin, hTcov⟩ := hcompF.elim_finite_subcover_image (fun t _ => hU_open t) hU_cov
  let Tfinset : Finset E4 := hTfin.toFinset
  let allF : Finset CcE4 := Tfinset.biUnion fun t =>
    if h : t ∈ closure F then (hnbhd t h).choose else ∅
  have hM_each : ∀ f : CcE4, ∃ Rf : ℝ, 0 < Rf ∧ ∀ z : E4, f.1 z ≠ 0 → ‖z‖ < Rf := by
    intro f
    obtain ⟨C, hC⟩ := f.2.2.isCompact.isBounded.subset_closedBall (0 : E4)
    refine ⟨max C 1 + 1, by positivity, fun z hz => ?_⟩
    have hmem : z ∈ tsupport f.1 := subset_tsupport _ (Function.mem_support.mpr hz)
    have h1 : ‖z‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC hmem
    linarith [le_max_left C 1]
  choose Rf hRf_pos hRf_bd using hM_each
  let M : ℝ := allF.fold max 1 Rf
  have hM_pos : 0 < M := by
    have hge1 : ∀ s : Finset CcE4, (1 : ℝ) ≤ s.fold max 1 Rf := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_trans ih (le_max_right _ _)
    linarith [hge1 allF]
  have hM_ge : ∀ f ∈ allF, Rf f ≤ M := by
    intro f hf
    have hle : ∀ s : Finset CcE4, ∀ a ∈ s, Rf a ≤ s.fold max 1 Rf := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro a ha; simp at ha
      | insert b s hb ih =>
        intro a ha; rw [Finset.fold_insert hb]
        rcases Finset.mem_insert.mp ha with rfl | has
        · exact le_max_left _ _
        · exact le_trans (ih a has) (le_max_right _ _)
    exact hle allF f hf
  refine ⟨M, hM_pos, fun r u hMr hur => ?_⟩
  let t' : E4 := ZSpan.fract bℝ u
  have ht'_F : t' ∈ F := ZSpan.fract_mem_fundamentalDomain bℝ u
  have hu_eq_add : ∃ v : L, u = t' + v.1 := by
    have hsp : Submodule.span ℤ (Set.range bℝ) = L := by simpa [bℝ] using bZ.ofZLatticeBasis_span ℝ L
    let fl : E4 := (ZSpan.floor bℝ u : E4)
    have hfl : fl ∈ L := by
      have hm : fl ∈ Submodule.span ℤ (Set.range bℝ) := (ZSpan.floor bℝ u).2
      rw [hsp] at hm
      exact hm
    refine ⟨⟨fl, hfl⟩, ?_⟩
    simp [fl, t', ZSpan.fract]
  obtain ⟨v, huv⟩ := hu_eq_add
  have htr_eq : X.translate (-u) = X.translate (-t') := by rw [huv]; exact hX_per t' v
  have ht'_cov := hTcov (subset_closure ht'_F)
  rw [Set.mem_iUnion₂] at ht'_cov
  obtain ⟨t, htT, ht'_in⟩ := ht'_cov
  have htCl : t ∈ closure F := hTsub htT
  simp only [U, htCl, dite_true, Set.mem_ofPred_eq] at ht'_in
  have h1 : |Φ (X.translate (-u)) - Φ (X.translate (-t))| < ε / 2 := by
    rw [htr_eq]
    exact (hnbhd t htCl).choose_spec.choose_spec.2 (X.translate (-t')) ht'_in
  have h2 : |Φ (shiftListToConfig (X.toListInBall r) u) - Φ (X.translate (-t))| < ε / 2 := by
    refine (hnbhd t htCl).choose_spec.choose_spec.2 _ fun f hf => ?_
    have hf_all : f ∈ allF :=
      Finset.mem_biUnion.mpr ⟨t, hTfin.mem_toFinset.mpr htT,
        by simp only [htCl, dite_true]; exact hf⟩
    have hfM : ∀ z : E4, f.1 z ≠ 0 → ‖z‖ < M := fun z hz =>
      lt_of_lt_of_le (hRf_bd f z hz) (hM_ge f hf_all)
    rw [shiftList_toListInBall_pairTest_eq X f u hfM hur, htr_eq]
    exact ht'_in f hf
  have htri := abs_sub_le (Φ (shiftListToConfig (X.toListInBall r) u))
    (Φ (X.translate (-t))) (Φ (X.translate (-u)))
  rw [abs_sub_comm (Φ (X.translate (-t))) (Φ (X.translate (-u)))] at htri
  linarith

/-- Ball-average comparison between two bounded continuous functions agreeing within `δ` on `B_{r - M}`. -/
private theorem ball_avg_sub_bound {h g : E4 → ℝ} {r M C δ : ℝ}
    (hM_pos : 0 < M) (hrM : M < r) (_hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hh_cont : Continuous h) (hg_cont : Continuous g)
    (hh_bd : ∀ u, |h u| ≤ C) (hg_bd : ∀ u, |g u| ≤ C)
    (hclose : ∀ u : E4, ‖u‖ < r - M → |h u - g u| ≤ δ) :
    |((volume.real (Metric.ball (0 : E4) r))⁻¹ * ∫ u in Metric.ball (0 : E4) r, h u) -
      ((volume.real (Metric.ball (0 : E4) r))⁻¹ * ∫ u in Metric.ball (0 : E4) r, g u)| ≤
      δ + (2 * C) * (1 - (1 - M / r) ^ 4) := by
  have hr_pos : 0 < r := lt_trans hM_pos hrM
  have hvolR_pos : 0 < volume.real (Metric.ball (0 : E4) r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr_pos).ne' measure_ball_lt_top.ne
  have hint_h : IntegrableOn h (Metric.ball (0 : E4) r) volume :=
    IntegrableOn.of_bound measure_ball_lt_top hh_cont.aestronglyMeasurable C
      (ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using hh_bd u)
  have hint_g : IntegrableOn g (Metric.ball (0 : E4) r) volume :=
    IntegrableOn.of_bound measure_ball_lt_top hg_cont.aestronglyMeasurable C
      (ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using hg_bd u)
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hvolR_pos.le), ← integral_sub hint_h hint_g]
  have hsplit : Metric.ball (0 : E4) r =
      Metric.ball (0 : E4) (r - M) ∪ (Metric.ball (0 : E4) r \ Metric.ball (0 : E4) (r - M)) :=
    (Set.union_sdiff_cancel (Metric.ball_subset_ball (by linarith))).symm
  have hdisj : Disjoint (Metric.ball (0 : E4) (r - M))
      (Metric.ball (0 : E4) r \ Metric.ball (0 : E4) (r - M)) := disjoint_sdiff_self_right
  have hint_sub : IntegrableOn (fun u => h u - g u) (Metric.ball (0 : E4) r) volume :=
    hint_h.sub hint_g
  have h1 : ∫ u in Metric.ball (0 : E4) r, (h u - g u) =
      (∫ u in Metric.ball (0 : E4) (r - M), (h u - g u)) +
      (∫ u in Metric.ball (0 : E4) r \ Metric.ball (0 : E4) (r - M), (h u - g u)) := by
    conv_lhs => rw [hsplit]
    exact setIntegral_union hdisj (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
      (hint_sub.mono_set (Metric.ball_subset_ball (by linarith))) (hint_sub.mono_set Set.sdiff_subset)
  have hb1 : |∫ u in Metric.ball (0 : E4) (r - M), (h u - g u)| ≤
      δ * volume.real (Metric.ball (0 : E4) (r - M)) := by
    have ha1 : |∫ u in Metric.ball (0 : E4) (r - M), (h u - g u)| ≤
        ∫ u in Metric.ball (0 : E4) (r - M), |h u - g u| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict (Metric.ball (0 : E4) (r - M))) (fun u => h u - g u)
    have ha2 : ∫ u in Metric.ball (0 : E4) (r - M), |h u - g u| ≤ ∫ _u in Metric.ball (0 : E4) (r - M), δ :=
      setIntegral_mono_on (hint_sub.mono_set (Metric.ball_subset_ball (by linarith))).abs
        (integrableOn_const measure_ball_lt_top.ne) Metric.isOpen_ball.measurableSet
        fun u hu => hclose u (by simpa [Metric.mem_ball, dist_zero_right] using hu)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at ha2
    exact le_trans ha1 ha2
  have hb2 : |∫ u in Metric.ball (0 : E4) r \ Metric.ball (0 : E4) (r - M), (h u - g u)| ≤
      (2 * C) * volume.real (Metric.ball (0 : E4) r \ Metric.ball (0 : E4) (r - M)) := by
    have hfin : volume (Metric.ball (0 : E4) r \ Metric.ball (0 : E4) (r - M)) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top).ne
    have ha1 : |∫ u in Metric.ball (0 : E4) r \ Metric.ball (0 : E4) (r - M), (h u - g u)| ≤
        ∫ u in Metric.ball (0 : E4) r \ Metric.ball (0 : E4) (r - M), |h u - g u| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := volume.restrict (Metric.ball (0 : E4) r \ Metric.ball (0 : E4) (r - M))) (fun u => h u - g u)
    have ha2 : ∫ u in Metric.ball (0 : E4) r \ Metric.ball (0 : E4) (r - M), |h u - g u| ≤
        ∫ _u in Metric.ball (0 : E4) r \ Metric.ball (0 : E4) (r - M), (2 * C) :=
      setIntegral_mono_on (hint_sub.mono_set Set.sdiff_subset).abs (integrableOn_const hfin)
        (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
        fun u _ => by linarith [abs_sub (h u) (g u), hh_bd u, hg_bd u]
    rw [setIntegral_const, smul_eq_mul, mul_comm] at ha2
    exact le_trans ha1 ha2
  have hvol_diff : volume.real (Metric.ball (0 : E4) r \ Metric.ball (0 : E4) (r - M)) =
      volume.real (Metric.ball (0 : E4) r) - volume.real (Metric.ball (0 : E4) (r - M)) :=
    measureReal_sdiff (Metric.ball_subset_ball (by linarith)) Metric.isOpen_ball.measurableSet
      measure_ball_lt_top.ne
  have hvol_sub_le : volume.real (Metric.ball (0 : E4) (r - M)) ≤ volume.real (Metric.ball (0 : E4) r) :=
    measureReal_mono (Metric.ball_subset_ball (by linarith)) measure_ball_lt_top.ne
  have hvol_ratio : (volume.real (Metric.ball (0 : E4) r) - volume.real (Metric.ball (0 : E4) (r - M))) /
      volume.real (Metric.ball (0 : E4) r) = 1 - (1 - M / r) ^ 4 := by
    rw [volume_real_ball_E4 (by linarith : 0 ≤ r - M), volume_real_ball_E4 hr_pos.le]
    have hvol1_ne : volume.real (Metric.ball (0 : E4) 1) ≠ 0 :=
      (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne).ne'
    have hRne : r ≠ 0 := hr_pos.ne'
    field_simp
  have htri : |∫ u in Metric.ball (0 : E4) r, (h u - g u)| ≤
      δ * volume.real (Metric.ball (0 : E4) r) +
      (2 * C) * (volume.real (Metric.ball (0 : E4) r) - volume.real (Metric.ball (0 : E4) (r - M))) := by
    rw [h1]
    have := abs_add_le (∫ u in Metric.ball (0 : E4) (r - M), (h u - g u))
      (∫ u in Metric.ball (0 : E4) r \ Metric.ball (0 : E4) (r - M), (h u - g u))
    rw [hvol_diff] at hb2
    nlinarith
  calc (volume.real (Metric.ball (0 : E4) r))⁻¹ * |∫ u in Metric.ball (0 : E4) r, (h u - g u)|
      ≤ (volume.real (Metric.ball (0 : E4) r))⁻¹ *
          (δ * volume.real (Metric.ball (0 : E4) r) +
          (2 * C) * (volume.real (Metric.ball (0 : E4) r) - volume.real (Metric.ball (0 : E4) (r - M)))) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hvolR_pos.le)
    _ = δ + (2 * C) * (1 - (1 - M / r) ^ 4) := by
        rw [← hvol_ratio, mul_add]
        field_simp [hvolR_pos.ne']

/-- A discrete `ℤ`-submodule of `E4` meets every open ball in finitely many points. -/
private theorem lattice_ball_finite (L : Submodule ℤ E4) [DiscreteTopology L] (r : ℝ) :
    ({v : L | v.1 ∈ Metric.ball (0 : E4) r}).Finite := by
  have hcl : IsClosed (L : Set E4) := L.toAddSubgroup.isClosed_of_discreteTopology
  have hemb : Topology.IsClosedEmbedding (Subtype.val : L → E4) := hcl.isClosedEmbedding_subtypeVal
  have hcomp : IsCompact ((Subtype.val : L → E4) ⁻¹' Metric.closedBall (0 : E4) r) :=
    hemb.isCompact_preimage (isCompact_closedBall (0 : E4) r)
  have hpre : ((Subtype.val : L → E4) ⁻¹' Metric.closedBall (0 : E4) r).Finite :=
    hcomp.finite_of_discrete
  refine hpre.subset fun v hv => ?_
  exact Metric.ball_subset_closedBall (x := (0 : E4)) (ε := r) hv

/-- Periodic ball-average bound: for an `L`-periodic bounded continuous function `g`,
its average over `B_r` approaches its fundamental-domain average with error `2 C (1 - (1 - 2D/r)⁴)`. -/
private theorem periodic_ball_avg_bound
    (L : Submodule ℤ E4) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bZ : Module.Basis ι ℤ L)
    {g : E4 → ℝ} {r D C μval : ℝ}
    (hD_pos : 0 < D) (hrD : 2 * D < r) (hC : 0 ≤ C)
    (hg_cont : Continuous g) (hg_bd : ∀ u, |g u| ≤ C)
    (hg_per : ∀ (u : E4) (v : L), g (u + v.1) = g u)
    (hD_bound : ∀ z ∈ ZSpan.fundamentalDomain (bZ.ofZLatticeBasis ℝ L), ‖z‖ ≤ D)
    (hF_pos : 0 < volume.real (ZSpan.fundamentalDomain (bZ.ofZLatticeBasis ℝ L)))
    (hμval : μval = (volume.real (ZSpan.fundamentalDomain (bZ.ofZLatticeBasis ℝ L)))⁻¹ *
      ∫ u in ZSpan.fundamentalDomain (bZ.ofZLatticeBasis ℝ L), g u)
    (hμ_bd : |μval| ≤ C) :
    |((volume.real (Metric.ball (0 : E4) r))⁻¹ * ∫ u in Metric.ball (0 : E4) r, g u) - μval| ≤
      (2 * C) * (1 - (1 - 2 * D / r) ^ 4) := by
  classical
  let bℝ := bZ.ofZLatticeBasis ℝ L
  let F : Set E4 := ZSpan.fundamentalDomain bℝ
  have hF_meas : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet bℝ
  have hr_pos : 0 < r := by linarith
  have hvolR_pos : 0 < volume.real (Metric.ball (0 : E4) r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr_pos).ne' measure_ball_lt_top.ne
  have hL_fin_ball : ({v : L | v.1 ∈ Metric.ball (0 : E4) (r - D)}).Finite :=
    lattice_ball_finite L (r - D)
  let Vin : Finset L := hL_fin_ball.toFinset
  let Uin : Set E4 := ⋃ v ∈ Vin, (fun t => v.1 + t) '' F
  have hUin_sub : Uin ⊆ Metric.ball (0 : E4) r := by
    intro z hz
    rw [Set.mem_iUnion₂] at hz
    obtain ⟨v, hv, t, htF, rfl⟩ := hz
    rw [Set.Finite.mem_toFinset] at hv
    change v.1 ∈ Metric.ball (0 : E4) (r - D) at hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    change v.1 + t ∈ Metric.ball (0 : E4) r
    rw [Metric.mem_ball, dist_zero_right]
    linarith [norm_add_le v.1 t, hD_bound t htF]
  have hBsmall_sub : Metric.ball (0 : E4) (r - 2 * D) ⊆ Uin := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    let t' : E4 := ZSpan.fract bℝ z
    have ht'_F : t' ∈ F := ZSpan.fract_mem_fundamentalDomain bℝ z
    let fl : E4 := (ZSpan.floor bℝ z : E4)
    have hfl : fl ∈ L := by
      have hm : fl ∈ Submodule.span ℤ (Set.range bℝ) := (ZSpan.floor bℝ z).2
      have hsp : Submodule.span ℤ (Set.range bℝ) = L := by simpa [bℝ] using bZ.ofZLatticeBasis_span ℝ L
      rw [hsp] at hm
      exact hm
    let v : L := ⟨fl, hfl⟩
    have hz_eq : v.1 + t' = z := by simp [v, fl, t', ZSpan.fract]
    rw [Set.mem_iUnion₂]
    refine ⟨v, ?_, t', ht'_F, hz_eq⟩
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    have htri : ‖v.1‖ ≤ ‖z‖ + ‖t'‖ := by
      have : v.1 = z - t' := by rw [← hz_eq]; abel
      rw [this]; exact norm_sub_le z t'
    linarith [hD_bound t' ht'_F]
  have hdisj_Vin : Set.PairwiseDisjoint (Vin : Set L) (fun v => (fun t => v.1 + t) '' F) := by
    intro v₁ _ v₂ _ hne
    change Disjoint ((fun t => v₁.1 + t) '' F) ((fun t => v₂.1 + t) '' F)
    rw [Set.disjoint_left]
    rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    apply hne; apply Subtype.ext
    have hdiff_mem : v₁.1 - v₂.1 ∈ Submodule.span ℤ (Set.range bℝ) := by
      have hsp : Submodule.span ℤ (Set.range bℝ) = L := by simpa [bℝ] using bZ.ofZLatticeBasis_span ℝ L
      rw [hsp]; exact L.sub_mem v₁.2 v₂.2
    have hdiff_eq : v₁.1 - v₂.1 = t₂ - t₁ := by
      have h1 : v₁.1 + t₁ = v₂.1 + t₂ := heq.symm
      calc v₁.1 - v₂.1 = (v₁.1 + t₁) - t₁ - v₂.1 := by abel
        _ = (v₂.1 + t₂) - t₁ - v₂.1 := by rw [h1]
        _ = t₂ - t₁ := by abel
    have hzero : bℝ.repr (v₁.1 - v₂.1) = 0 := by
      ext i
      rw [zero_apply]
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hdiff_mem
      obtain ⟨c, hc⟩ := hdiff_mem
      have hci : bℝ.repr (v₁.1 - v₂.1) i = (c i : ℝ) := by
        rw [← hc]; simp [Finsupp.sum, map_sum, Finsupp.single_apply]; intro h; simp [h]
      have ht1i := ht₁ i; have ht2i := ht₂ i
      have hsub_i : bℝ.repr (v₁.1 - v₂.1) i = bℝ.repr t₂ i - bℝ.repr t₁ i := by
        rw [hdiff_eq, map_sub, FunLike.coe_sub, Pi.sub_apply]
      rw [hci] at hsub_i ⊢
      have hc1 : c i < 1 := by exact_mod_cast (by linarith [ht1i.1, ht2i.2] : (c i : ℝ) < 1)
      have hc2 : -1 < c i := by exact_mod_cast (by linarith [ht1i.2, ht2i.1] : (-1 : ℝ) < (c i : ℝ))
      have hc0 : c i = 0 := by omega
      simp [hc0]
    exact sub_eq_zero.mp (bℝ.repr.injective (by simpa using hzero))
  have hmeas_shift : ∀ v : L, MeasurableSet ((fun t => v.1 + t) '' F) := fun v => by
    simpa [Set.image_add_left] using hF_meas.preimage (measurable_const_add _)
  have hUin_meas : MeasurableSet Uin := Finset.measurableSet_biUnion Vin fun v _ => hmeas_shift v
  have hvol_Uin : volume.real Uin = (Vin.card : ℝ) * volume.real F := by
    unfold Measure.real Uin
    rw [measure_biUnion_finset hdisj_Vin (fun v _ => hmeas_shift v)]
    have hvol_each : ∀ v : L, volume ((fun t => v.1 + t) '' F) = volume F := fun v => by
      simp [Set.image_add_left]
    simp_rw [hvol_each, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hint_g : IntegrableOn g (Metric.ball (0 : E4) r) volume :=
    IntegrableOn.of_bound measure_ball_lt_top hg_cont.aestronglyMeasurable C
      (ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using hg_bd u)
  have hint_Uin : ∫ u in Uin, g u = volume.real Uin * μval := by
    have hsum_int : ∫ u in Uin, g u = ∑ v ∈ Vin, ∫ u in (fun t => v.1 + t) '' F, g u :=
      integral_biUnion_finset Vin (fun v _ => hmeas_shift v) hdisj_Vin
        (fun v hv => hint_g.mono_set (Set.Subset.trans
          (Set.subset_biUnion_of_mem (u := fun w : L => (fun t => w.1 + t) '' F) hv) hUin_sub))
    have heach_int : ∀ v ∈ Vin, ∫ u in (fun t => v.1 + t) '' F, g u = ∫ t in F, g t := by
      intro v _
      have hmp : MeasurePreserving (fun t : E4 => v.1 + t) volume volume :=
        measurePreserving_add_left volume v.1
      have h1 := hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft v.1) g
        ((fun t => v.1 + t) '' F)
      rw [Set.preimage_image_eq F (add_right_injective v.1)] at h1
      rw [← h1]
      refine setIntegral_congr_fun hF_meas fun t _ => ?_
      rw [add_comm, hg_per t v]
    have hμval' : μval = (volume.real F)⁻¹ * ∫ t in F, g t := hμval
    have hF_pos' : 0 < volume.real F := hF_pos
    rw [hsum_int, Finset.sum_congr rfl heach_int, Finset.sum_const, nsmul_eq_mul,
      hvol_Uin, hμval', mul_assoc]
    field_simp [hF_pos'.ne']
  have hsplit2 : Metric.ball (0 : E4) r = Uin ∪ (Metric.ball (0 : E4) r \ Uin) :=
    (Set.union_sdiff_cancel hUin_sub).symm
  have hint_split : ∫ u in Metric.ball (0 : E4) r, g u =
      (∫ u in Uin, g u) + ∫ u in Metric.ball (0 : E4) r \ Uin, g u := by
    conv_lhs => rw [hsplit2]
    exact setIntegral_union disjoint_sdiff_self_right (Metric.isOpen_ball.measurableSet.diff hUin_meas)
      (hint_g.mono_set hUin_sub) (hint_g.mono_set Set.sdiff_subset)
  have hvol_diff2 : volume.real (Metric.ball (0 : E4) r \ Uin) =
      volume.real (Metric.ball (0 : E4) r) - volume.real Uin :=
    measureReal_sdiff hUin_sub hUin_meas measure_ball_lt_top.ne
  have hvol_Uin_ge : volume.real (Metric.ball (0 : E4) (r - 2 * D)) ≤ volume.real Uin :=
    measureReal_mono hBsmall_sub (lt_of_le_of_lt (measure_mono hUin_sub) measure_ball_lt_top).ne
  have hrem_bd : |∫ u in Metric.ball (0 : E4) r \ Uin, g u| ≤
      C * volume.real (Metric.ball (0 : E4) r \ Uin) := by
    have hfin : volume (Metric.ball (0 : E4) r \ Uin) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top).ne
    have ha1 : |∫ u in Metric.ball (0 : E4) r \ Uin, g u| ≤ ∫ u in Metric.ball (0 : E4) r \ Uin, |g u| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := volume.restrict (Metric.ball (0 : E4) r \ Uin)) g
    have ha2 : ∫ u in Metric.ball (0 : E4) r \ Uin, |g u| ≤ ∫ _u in Metric.ball (0 : E4) r \ Uin, C :=
      setIntegral_mono_on (hint_g.mono_set Set.sdiff_subset).abs (integrableOn_const hfin)
        (Metric.isOpen_ball.measurableSet.diff hUin_meas) fun u _ => hg_bd u
    rw [setIntegral_const, smul_eq_mul, mul_comm] at ha2
    exact le_trans ha1 ha2
  have hvol_ratio2 : (volume.real (Metric.ball (0 : E4) r) - volume.real (Metric.ball (0 : E4) (r - 2 * D))) /
      volume.real (Metric.ball (0 : E4) r) = 1 - (1 - 2 * D / r) ^ 4 := by
    rw [volume_real_ball_E4 (by linarith : 0 ≤ r - 2 * D), volume_real_ball_E4 hr_pos.le]
    have hvol1_ne : volume.real (Metric.ball (0 : E4) 1) ≠ 0 :=
      (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne).ne'
    have hRne : r ≠ 0 := hr_pos.ne'
    field_simp
  have hrew : ((volume.real (Metric.ball (0 : E4) r))⁻¹ * ∫ u in Metric.ball (0 : E4) r, g u) - μval =
      (volume.real (Metric.ball (0 : E4) r))⁻¹ *
        ((∫ u in Metric.ball (0 : E4) r \ Uin, g u) -
         volume.real (Metric.ball (0 : E4) r \ Uin) * μval) := by
    rw [hint_split, hint_Uin, hvol_diff2]
    field_simp [hvolR_pos.ne']
    ring
  rw [hrew, abs_mul, abs_of_nonneg (inv_nonneg.mpr hvolR_pos.le)]
  have htri2 : |(∫ u in Metric.ball (0 : E4) r \ Uin, g u) -
      volume.real (Metric.ball (0 : E4) r \ Uin) * μval| ≤
      (2 * C) * (volume.real (Metric.ball (0 : E4) r) - volume.real (Metric.ball (0 : E4) (r - 2 * D))) := by
    have h1 := abs_sub (∫ u in Metric.ball (0 : E4) r \ Uin, g u)
      (volume.real (Metric.ball (0 : E4) r \ Uin) * μval)
    rw [abs_mul, abs_of_nonneg measureReal_nonneg] at h1
    have h2 : volume.real (Metric.ball (0 : E4) r \ Uin) ≤
        volume.real (Metric.ball (0 : E4) r) - volume.real (Metric.ball (0 : E4) (r - 2 * D)) := by linarith
    nlinarith [measureReal_nonneg (μ := volume) (s := Metric.ball (0 : E4) r \ Uin)]
  calc (volume.real (Metric.ball (0 : E4) r))⁻¹ *
        |(∫ u in Metric.ball (0 : E4) r \ Uin, g u) -
          volume.real (Metric.ball (0 : E4) r \ Uin) * μval|
      ≤ (volume.real (Metric.ball (0 : E4) r))⁻¹ *
          ((2 * C) * (volume.real (Metric.ball (0 : E4) r) - volume.real (Metric.ball (0 : E4) (r - 2 * D)))) :=
        mul_le_mul_of_nonneg_left htri2 (inv_nonneg.mpr hvolR_pos.le)
    _ = (2 * C) * (1 - (1 - 2 * D / r) ^ 4) := by
        rw [← hvol_ratio2]; field_simp [hvolR_pos.ne']

/-- For a periodic `CountingConfig`, uniform ball recentering converges weakly to uniform
fundamental-domain translation. -/
theorem periodic_recentered_weak_limit
    (X : CountingConfig) (hper : X.IsPeriodic)
    (R : ℕ → ℝ) (hRpos : ∀ j, 0 < R j) (hRtop : Tendsto R atTop atTop) :
    ∃ μ : Measure CountingConfig,
      WeaklyConverges (fun j => recenteredLaw (X.toListInBall (R j)) (R j)) μ ∧
      (∀ P : CountingConfig → Prop, (∀ᵐ Z ∂μ, P Z) → ∃ u : E4, P (X.translate (-u))) := by
  classical
  rcases hper with ⟨L, hdiscL, hlatL, shifts, hXper⟩
  let bZ := Module.Free.chooseBasis ℤ L
  let bℝ := bZ.ofZLatticeBasis ℝ L
  let F : Set E4 := ZSpan.fundamentalDomain bℝ
  have hF_bdd : Bornology.IsBounded F := ZSpan.fundamentalDomain_isBounded bℝ
  have hF_cov : volume.real F = ZLattice.covolume L :=
    (ZLattice.covolume_eq_measure_fundamentalDomain L volume (ZLattice.isAddFundamentalDomain bZ volume)).symm
  have hF_pos : 0 < volume F := by
    have hcov_pos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
    rw [← hF_cov] at hcov_pos
    exact (ENNReal.toReal_pos_iff.mp hcov_pos).1
  have hF_lt_top : volume F < ⊤ := hF_bdd.measure_lt_top
  obtain ⟨D, hD_pos, hD_bound⟩ : ∃ D : ℝ, 0 < D ∧ ∀ z ∈ F, ‖z‖ ≤ D := by
    obtain ⟨C, hC⟩ := hF_bdd.subset_closedBall (0 : E4)
    refine ⟨max C 1, by positivity, fun z hz => ?_⟩
    exact le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hC hz) (le_max_left _ _)
  have hX_per : ∀ (u : E4) (v : L), X.translate (-(u + v.1)) = X.translate (-u) := by
    intro u v
    apply countingConfig_ext
    intro x
    simp only [CountingConfig.translate, sub_neg_eq_add]
    rw [hXper (x + (u + v.1)), hXper (x + u)]
    congr 1
    refine List.filter_congr fun s _ => ?_
    have hiff : x + (u + v.1) - s ∈ L ↔ x + u - s ∈ L := by
      have heq : x + (u + v.1) - s = (x + u - s) + v.1 := by abel
      rw [heq]
      exact ⟨fun h => by simpa using L.sub_mem h v.2, fun h => L.add_mem h v.2⟩
    simp [hiff]
  have hcont_tr := continuous_translate_neg X
  let uniformF : Measure E4 := (volume F)⁻¹ • volume.restrict F
  have hprobF : IsProbabilityMeasure uniformF := by
    constructor
    simp only [uniformF, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hF_pos.ne' hF_lt_top.ne
  let μ : Measure CountingConfig := uniformF.map (fun u => X.translate (-u))
  have hprobμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hcont_tr.measurable.aemeasurable).mpr hprobF
  refine ⟨μ, ⟨hprobμ, fun j => isProbabilityMeasure_recenteredLaw _ (hRpos j), ?_⟩, ?_⟩
  · intro Φ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM_pos, hM_approx⟩ := periodic_uniform_interior_approx X L hX_per Φ (by linarith : 0 < ε / 2)
    let g : E4 → ℝ := fun u => Φ (X.translate (-u))
    have hg_cont : Continuous g := Φ.continuous.comp hcont_tr
    have hg_bd : ∀ u : E4, |g u| ≤ ‖Φ‖ := fun u => by
      simpa [Real.norm_eq_abs] using Φ.norm_coe_le_norm (X.translate (-u))
    have hΦ_nonneg : 0 ≤ ‖Φ‖ := norm_nonneg Φ
    have hg_per : ∀ (u : E4) (v : L), g (u + v.1) = g u := fun u v => by
      change Φ (X.translate (-(u + v.1))) = Φ (X.translate (-u))
      rw [hX_per u v]
    have hint_μ : ∫ Z, Φ Z ∂μ = (volume.real F)⁻¹ * ∫ u in F, g u := by
      rw [integral_map hcont_tr.measurable.aemeasurable Φ.continuous.aestronglyMeasurable]
      simp only [uniformF, g]
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]; rfl
    have hμ_bd : |∫ Z, Φ Z ∂μ| ≤ ‖Φ‖ := by
      have h1 := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ fun Z => Φ.norm_coe_le_norm Z)
      simpa [Real.norm_eq_abs, hprobμ.measure_univ] using h1
    have hlim_bdy : Tendsto (fun j =>
        (2 * ‖Φ‖ + 1) * (1 - (1 - M / R j) ^ 4) +
        (2 * ‖Φ‖ + 1) * (1 - (1 - 2 * D / R j) ^ 4)) atTop (nhds 0) := by
      have h1 : Tendsto (fun j => M / R j) atTop (nhds 0) := tendsto_const_nhds.div_atTop hRtop
      have h2 : Tendsto (fun j => 2 * D / R j) atTop (nhds 0) := tendsto_const_nhds.div_atTop hRtop
      have ht1 : Tendsto (fun j => (2 * ‖Φ‖ + 1) * (1 - (1 - M / R j) ^ 4)) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := 2 * ‖Φ‖ + 1)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).pow 4))
      have ht2 : Tendsto (fun j => (2 * ‖Φ‖ + 1) * (1 - (1 - 2 * D / R j) ^ 4)) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := 2 * ‖Φ‖ + 1)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub (((tendsto_const_nhds (x := (1 : ℝ))).sub h2).pow 4))
      simpa using ht1.add ht2
    have hev1 : ∀ᶠ j in atTop, max M (2 * D) + 1 < R j := hRtop.eventually (eventually_gt_atTop _)
    have hev2 := hlim_bdy.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
    rw [Filter.eventually_atTop] at hev1 hev2
    obtain ⟨J₁, hJ₁⟩ := hev1
    obtain ⟨J₂, hJ₂⟩ := hev2
    refine ⟨max J₁ J₂, fun j hj => ?_⟩
    have hRj_big : max M (2 * D) + 1 < R j := hJ₁ j (le_trans (le_max_left _ _) hj)
    have hRj_err := hJ₂ j (le_trans (le_max_right _ _) hj)
    have hRj_pos : 0 < R j := hRpos j
    let h_j : E4 → ℝ := fun u => Φ (shiftListToConfig (X.toListInBall (R j)) u)
    have hint_rec : ∫ Z, Φ Z ∂(recenteredLaw (X.toListInBall (R j)) (R j)) =
        (volume.real (Metric.ball (0 : E4) (R j)))⁻¹ * ∫ u in Metric.ball (0 : E4) (R j), h_j u := by
      unfold recenteredLaw uniformBallMeasure
      rw [integral_map (continuous_shiftListToConfig _).measurable.aemeasurable
        Φ.continuous.aestronglyMeasurable, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]; rfl
    have hdiff_hg :
        |((volume.real (Metric.ball (0 : E4) (R j)))⁻¹ * ∫ u in Metric.ball (0 : E4) (R j), h_j u) -
          ((volume.real (Metric.ball (0 : E4) (R j)))⁻¹ * ∫ u in Metric.ball (0 : E4) (R j), g u)| ≤
          ε / 2 + (2 * ‖Φ‖) * (1 - (1 - M / R j) ^ 4) :=
      ball_avg_sub_bound hM_pos (by linarith [le_max_left M (2 * D)]) hΦ_nonneg (by linarith)
        (Φ.continuous.comp (continuous_shiftListToConfig _)) hg_cont
        (fun u => by simpa [Real.norm_eq_abs] using Φ.norm_coe_le_norm _) hg_bd
        (fun u hu => (hM_approx (R j) u (by linarith [le_max_left M (2 * D)]) hu).le)
    have hF_real_pos : 0 < volume.real F := by rw [hF_cov]; exact ZLattice.covolume_pos L volume
    have hdiff_gμ := periodic_ball_avg_bound L bZ (r := R j) hD_pos (by linarith [le_max_right M (2 * D)]) hΦ_nonneg
      hg_cont hg_bd hg_per hD_bound hF_real_pos hint_μ hμ_bd
    rw [Real.dist_eq, hint_rec]
    have htri := abs_sub_le
      ((volume.real (Metric.ball (0 : E4) (R j)))⁻¹ * ∫ u in Metric.ball (0 : E4) (R j), h_j u)
      ((volume.real (Metric.ball (0 : E4) (R j)))⁻¹ * ∫ u in Metric.ball (0 : E4) (R j), g u)
      (∫ Z, Φ Z ∂μ)
    have hpow1_le : (1 - M / R j) ^ 4 ≤ 1 := by
      have h1 : M / R j < 1 := (div_lt_one hRj_pos).mpr (by linarith [le_max_left M (2 * D)])
      have h2 : 0 < M / R j := div_pos hM_pos hRj_pos
      exact pow_le_one₀ (by linarith) (by linarith)
    have hpow2_le : (1 - 2 * D / R j) ^ 4 ≤ 1 := by
      have h1 : 2 * D / R j < 1 := (div_lt_one hRj_pos).mpr (by linarith [le_max_right M (2 * D)])
      have h2 : 0 < 2 * D / R j := div_pos (by linarith) hRj_pos
      exact pow_le_one₀ (by linarith) (by linarith)
    nlinarith
  · intro P hP
    by_contra hall
    push Not at hall
    rw [ae_iff] at hP
    obtain ⟨A, hAsub, hAmeas, hAnull⟩ := exists_measurable_superset_of_null hP
    have huniv : Set.univ ⊆ (fun u : E4 => X.translate (-u)) ⁻¹' A := fun u _ => hAsub (hall u)
    have h1 : uniformF Set.univ ≤ uniformF ((fun u : E4 => X.translate (-u)) ⁻¹' A) := measure_mono huniv
    have h2 : uniformF ((fun u : E4 => X.translate (-u)) ⁻¹' A) = μ A :=
      (Measure.map_apply hcont_tr.measurable hAmeas).symm
    rw [h2, hAnull, hprobF.measure_univ] at h1
    exact absurd h1 (by simp)

/-! ## Part 2: §5 Dilation Example -/

private theorem D4_sq_dist_int {x y : E4} (hx : x ∈ D4) (hy : y ∈ D4) :
    ∃ n : ℤ, ‖x - y‖ ^ 2 = (n : ℝ) := by
  choose kx hkx using hx.1
  choose ky hky using hy.1
  refine ⟨∑ t : Fin 4, (kx t - ky t) ^ 2, ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  push_cast
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [hkx t, hky t, sq_abs]

private theorem D4Dilated_length_eq (r : ℝ) :
    ((D4DilatedConfig r).toListInBall r).length = D4Config.countInBall (r / (1 + r⁻¹ ^ 2)) := by
  set s : ℝ := 1 + r⁻¹ ^ 2
  have hs_pos : 0 < s := by have : 0 ≤ r⁻¹ ^ 2 := sq_nonneg _; linarith
  rw [toListInBall_length]
  unfold CountingConfig.countInBall
  let S1 : Finset E4 := ((D4DilatedConfig r).locallyFinite r).toFinset
  let S2 : Finset E4 := (D4Config.locallyFinite (r / s)).toFinset
  have hsum1 : ∑ x ∈ S1, (D4DilatedConfig r).mult x = S1.card := by
    calc ∑ x ∈ S1, (D4DilatedConfig r).mult x
        = ∑ _x ∈ S1, 1 := Finset.sum_congr rfl fun x hx => by
            have hne := (Set.Finite.mem_toFinset _ |>.mp hx).2
            classical
            change (if x ∈ D4DilatedSet r then 1 else 0) = 1
            split_ifs with h
            · rfl
            · exact absurd (by change (if x ∈ D4DilatedSet r then 1 else 0) = 0; simp [h]) hne
      _ = S1.card := by simp
  have hsum2 : ∑ x ∈ S2, D4Config.mult x = S2.card := by
    calc ∑ x ∈ S2, D4Config.mult x
        = ∑ _x ∈ S2, 1 := Finset.sum_congr rfl fun x hx => by
            have hne := (Set.Finite.mem_toFinset _ |>.mp hx).2
            classical
            change (if x ∈ D4 then 1 else 0) = 1
            split_ifs with h
            · rfl
            · exact absurd (by change (if x ∈ D4 then 1 else 0) = 0; simp [h]) hne
      _ = S2.card := by simp
  rw [hsum1, hsum2]
  refine Finset.card_bij (fun x _ => s⁻¹ • x) ?_ ?_ ?_
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx ⊢
    have hin : x ∈ D4DilatedSet r := by
      by_contra hnot
      exact hx.2 (by classical change (if x ∈ D4DilatedSet r then 1 else 0) = 0; simp [hnot])
    rcases hin with ⟨u, huD, rfl⟩
    have hinv_smul : s⁻¹ • (s • u) = u := inv_smul_smul₀ hs_pos.ne' u
    rw [hinv_smul]
    refine ⟨?_, by classical change (if u ∈ D4 then 1 else 0) ≠ 0; simp [huD]⟩
    have hx1 : (s • u) ∈ Metric.ball (0 : E4) r := hx.1
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le] at hx1
    rw [Metric.mem_ball, dist_zero_right]
    exact (lt_div_iff₀' hs_pos).mpr hx1
  · intro x₁ _ x₂ _ heq
    have := congrArg (fun v : E4 => s • v) heq
    simpa [smul_inv_smul₀ hs_pos.ne'] using this
  · intro u hu
    rw [Set.Finite.mem_toFinset] at hu
    have huD : u ∈ D4 := by
      by_contra hnot
      exact hu.2 (by classical change (if u ∈ D4 then 1 else 0) = 0; simp [hnot])
    refine ⟨s • u, ?_, inv_smul_smul₀ hs_pos.ne' u⟩
    rw [Set.Finite.mem_toFinset]
    have hmemD : s • u ∈ D4DilatedSet r := ⟨u, huD, rfl⟩
    refine ⟨?_, by classical change (if s • u ∈ D4DilatedSet r then 1 else 0) ≠ 0; rw [ite_eq_left_iff.mpr fun h => absurd hmemD h]; exact one_ne_zero⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le]
    exact (lt_div_iff₀' hs_pos).mp (by simpa [Metric.mem_ball, dist_zero_right] using hu.1)

private theorem D4Dilated_mem (r : ℝ) (i : Fin ((D4DilatedConfig r).toListInBall r).length) :
    ∃ u ∈ D4, ((D4DilatedConfig r).toListInBall r)[i] = (1 + r⁻¹ ^ 2) • u ∧
      ‖u‖ < r / (1 + r⁻¹ ^ 2) := by
  set s : ℝ := 1 + r⁻¹ ^ 2
  have hs_pos : 0 < s := by have : 0 ≤ r⁻¹ ^ 2 := sq_nonneg _; linarith
  obtain ⟨hball, hne⟩ := toListInBall_mem (D4DilatedConfig r) r i
  have hin : ((D4DilatedConfig r).toListInBall r)[i] ∈ D4DilatedSet r := by
    by_contra hnot
    have h0 : (D4DilatedConfig r).mult ((D4DilatedConfig r).toListInBall r)[i] = 0 := by
      classical
      change (if ((D4DilatedConfig r).toListInBall r)[i] ∈ D4DilatedSet r then 1 else 0) = 0
      exact ite_eq_right_iff.mpr fun h => absurd h hnot
    exact hne h0
  rcases hin with ⟨u, huD, hueq⟩
  refine ⟨u, huD, hueq.symm, ?_⟩
  rw [Metric.mem_ball, dist_zero_right, ← hueq, norm_smul, Real.norm_of_nonneg hs_pos.le] at hball
  exact (lt_div_iff₀' hs_pos).mpr hball

private theorem D4Dilated_pair_fails_global (r : ℝ) (hr : 500 ≤ r)
    {p y : E4} {u v : E4} (huD : u ∈ D4) (hvD : v ∈ D4)
    (hp : p = (1 + r⁻¹ ^ 2) • u) (hy : y = (1 + r⁻¹ ^ 2) • v)
    (hd_lo : 30 / 100 * r ≤ ‖p - y‖) (hd_hi : ‖p - y‖ ≤ 40 / 100 * r) :
    eta0 < distInt (‖p - y‖ ^ 2) := by
  set s : ℝ := 1 + r⁻¹ ^ 2
  have hs_ge1 : 1 ≤ s := by have : 0 ≤ r⁻¹ ^ 2 := sq_nonneg _; linarith
  have hs_pos : 0 < s := by linarith
  have hs_le : s ≤ 101 / 100 := by
    have hinv : r⁻¹ ≤ 1 / 10 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have : r⁻¹ ^ 2 ≤ 1 / 100 := by have h0 : 0 ≤ r⁻¹ := inv_nonneg.mpr (by linarith); nlinarith
    linarith
  obtain ⟨n, hn⟩ := D4_sq_dist_int huD hvD
  have hsq_rel : ‖p - y‖ ^ 2 = s ^ 2 * ‖u - v‖ ^ 2 := by
    rw [hp, hy, ← smul_sub, norm_smul, Real.norm_of_nonneg hs_pos.le]; ring
  set exc : ℝ := ‖p - y‖ ^ 2 - (n : ℝ)
  have hexc_eq : exc = (s ^ 2 - 1) * ‖u - v‖ ^ 2 := by simp only [exc, hsq_rel, ← hn]; ring
  have hu_v_lo : (30 / 100 * r) ^ 2 / s ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hs_pos)]
    have hsq_ge : (30 / 100 * r) ^ 2 ≤ ‖p - y‖ ^ 2 := by nlinarith [norm_nonneg (p - y)]
    linarith [hsq_rel]
  have hu_v_hi : ‖u - v‖ ^ 2 ≤ (40 / 100 * r) ^ 2 := by
    have : ‖p - y‖ ^ 2 ≤ (40 / 100 * r) ^ 2 := by nlinarith [norm_nonneg (p - y)]
    have : (1 : ℝ) ≤ s ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖u - v‖]
  have hs2_eq : s ^ 2 - 1 = 2 / r ^ 2 + 1 / r ^ 4 := by
    have hrne : r ≠ 0 := by linarith
    simp only [s]; field_simp; ring
  have hs2_lo : 2 / r ^ 2 ≤ s ^ 2 - 1 := by
    rw [hs2_eq]; linarith [show (0 : ℝ) ≤ 1 / r ^ 4 by positivity]
  have hs2_hi : s ^ 2 - 1 ≤ 201 / 100 / r ^ 2 := by
    rw [hs2_eq]
    have h4 : 1 / r ^ 4 ≤ (1 / 100) / r ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hr4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
      have hr2 : 100 ≤ r ^ 2 := by nlinarith
      nlinarith [sq_nonneg r]
    have hsum : 2 / r ^ 2 + (1 / 100) / r ^ 2 = 201 / 100 / r ^ 2 := by ring
    linarith
  have hexc_lo : (17 / 100 : ℝ) ≤ exc := by
    rw [hexc_eq]
    have h1 : (2 / r ^ 2) * ((30 / 100 * r) ^ 2 / s ^ 2) ≤ (s ^ 2 - 1) * ‖u - v‖ ^ 2 :=
      mul_le_mul hs2_lo hu_v_lo (by positivity) (by nlinarith)
    have h2 : (2 / r ^ 2) * ((30 / 100 * r) ^ 2 / s ^ 2) = 18 / 100 / s ^ 2 := by
      have hrne : r ≠ 0 := by linarith
      field_simp; ring
    have hs2_ub : s ^ 2 ≤ (101 / 100 : ℝ) ^ 2 := by nlinarith
    have h3 : (17 / 100 : ℝ) ≤ 18 / 100 / s ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hs_pos)]; nlinarith
    linarith
  have hexc_hi : exc ≤ (35 / 100 : ℝ) := by
    rw [hexc_eq]
    have h1 : (s ^ 2 - 1) * ‖u - v‖ ^ 2 ≤ (201 / 100 / r ^ 2) * (40 / 100 * r) ^ 2 :=
      mul_le_mul hs2_hi hu_v_hi (sq_nonneg _) (by positivity)
    have h2 : (201 / 100 / r ^ 2) * (40 / 100 * r) ^ 2 = 3216 / 10000 := by
      have hrne : r ≠ 0 := by linarith
      field_simp; ring
    linarith
  have hround_eq : round (‖p - y‖ ^ 2) = n := by
    rw [show ‖p - y‖ ^ 2 = (n : ℝ) + exc by simp [exc], round_eq]
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  unfold distInt
  rw [hround_eq, show ‖p - y‖ ^ 2 - (n : ℝ) = exc from rfl, abs_of_nonneg (by linarith)]
  unfold eta0
  norm_num at hexc_lo ⊢
  linarith

private theorem D4Dilated_subball_count (r : ℝ) (hr : 500 ≤ r) (w : E4) (hwD : w ∈ D4)
    (hwnorm : ‖(1 + r⁻¹ ^ 2) • w‖ ≤ 36 / 100 * r) :
    let Y := (D4DilatedConfig r).toListInBall r
    D4Config.countInBall (2 / 100 * r / (1 + r⁻¹ ^ 2)) ≤
      (Finset.univ.filter fun i : Fin Y.length => ‖Y[i] - (1 + r⁻¹ ^ 2) • w‖ < 2 / 100 * r).card := by
  classical
  intro Y
  set s : ℝ := 1 + r⁻¹ ^ 2
  have hs_pos : 0 < s := by have : 0 ≤ r⁻¹ ^ 2 := sq_nonneg _; linarith
  have hs_le : s ≤ 101 / 100 := by
    have hinv : r⁻¹ ≤ 1 / 10 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have : r⁻¹ ^ 2 ≤ 1 / 100 := by have h0 : 0 ≤ r⁻¹ := inv_nonneg.mpr (by linarith); nlinarith
    linarith
  set rSmall : ℝ := 2 / 100 * r / s
  let Ssmall : Finset E4 := (D4Config.locallyFinite rSmall).toFinset
  have hcount_eq : D4Config.countInBall rSmall = Ssmall.card := by
    unfold CountingConfig.countInBall
    calc ∑ x ∈ Ssmall, D4Config.mult x
        = ∑ _x ∈ Ssmall, 1 := Finset.sum_congr rfl fun x hx => by
            have hne := (Set.Finite.mem_toFinset _ |>.mp hx).2
            change (if x ∈ D4 then 1 else 0) = 1
            split_ifs with h
            · rfl
            · exact absurd (by change (if x ∈ D4 then 1 else 0) = 0; simp [h]) hne
      _ = Ssmall.card := by simp
  rw [hcount_eq]
  have hY_ne0 : Y.length ≠ 0 := by
    rw [D4Dilated_length_eq r]
    have hRdiv : 3 < r / s := by
      have : 500 / (101 / 100 : ℝ) ≤ r / s := div_le_div₀ (by linarith) hr hs_pos hs_le
      linarith
    have hbd := (D4_countInBall_volume_bounds hRdiv).1
    have hpos : 0 < volume.real (Metric.ball (0 : E4) (r / s - 3)) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by linarith)).ne' measure_ball_lt_top.ne
    intro h0; rw [h0] at hbd; norm_num at hbd; linarith
  have hmem_list : ∀ u ∈ Ssmall, ∃ i : Fin Y.length, Y[i] = s • (u + w) := by
    intro u hu
    rw [Set.Finite.mem_toFinset] at hu
    have huD : u ∈ D4 := by
      by_contra hnot
      exact hu.2 (by change (if u ∈ D4 then 1 else 0) = 0; simp [hnot])
    have huwD : u + w ∈ D4 := by
      refine ⟨fun t => ?_, ?_⟩
      · obtain ⟨ku, hku⟩ := huD.1 t
        obtain ⟨kw, hkw⟩ := hwD.1 t
        exact ⟨ku + kw, by push_cast; simp [hku, hkw]⟩
      · obtain ⟨mu, hmu⟩ := huD.2
        obtain ⟨mw, hmw⟩ := hwD.2
        exact ⟨mu + mw, by push_cast; simp only [PiLp.add_apply, Finset.sum_add_distrib, hmu, hmw]; ring⟩
    have hball_pt : s • (u + w) ∈ Metric.ball (0 : E4) r := by
      rw [Metric.mem_ball, dist_zero_right, smul_add]
      have hu_lt : ‖s • u‖ < 2 / 100 * r := by
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
        exact (lt_div_iff₀' hs_pos).mp (by simpa [Metric.mem_ball, dist_zero_right, rSmall] using hu.1)
      have htri := norm_add_le (s • u) (s • w)
      linarith
    have hmult_one : (D4DilatedConfig r).mult (s • (u + w)) = 1 := by
      change (if s • (u + w) ∈ D4DilatedSet r then 1 else 0) = 1
      have hmemD : s • (u + w) ∈ D4DilatedSet r := ⟨u + w, huwD, rfl⟩
      exact ite_eq_left_iff.mpr fun h => absurd hmemD h
    have hinY : s • (u + w) ∈ Y := by
      change s • (u + w) ∈ (D4DilatedConfig r).toListInBall r
      unfold CountingConfig.toListInBall
      rw [List.mem_flatMap]
      refine ⟨s • (u + w), ?_, ?_⟩
      · rw [Finset.mem_toList, Set.Finite.mem_toFinset]
        exact ⟨hball_pt, by rw [hmult_one]; omega⟩
      · rw [hmult_one]; simp
    obtain ⟨i, hi⟩ := List.mem_iff_getElem.mp hinY
    exact ⟨⟨i, hi.1⟩, hi.2⟩
  choose idx hidx using hmem_list
  refine Finset.card_le_card_of_injOn (fun u => if h : u ∈ Ssmall then idx u h else ⟨0, Nat.pos_of_ne_zero hY_ne0⟩) ?_ ?_
  · intro u hu
    have hu' : u ∈ Ssmall := hu
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    simp only [hu', dite_true]
    rw [hidx u hu', smul_add, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hs_pos.le]
    rw [Set.Finite.mem_toFinset] at hu'
    exact (lt_div_iff₀' hs_pos).mp (by simpa [Metric.mem_ball, dist_zero_right, rSmall] using hu'.1)
  · intro u₁ hu₁ u₂ hu₂ heq
    have hu₁' : u₁ ∈ Ssmall := hu₁
    have hu₂' : u₂ ∈ Ssmall := hu₂
    dsimp only at heq
    simp only [hu₁', hu₂', dite_true] at heq
    have hval : s • (u₁ + w) = s • (u₂ + w) := by rw [← hidx u₁ hu₁', ← hidx u₂ hu₂', heq]
    exact add_right_cancel (smul_right_injective E4 hs_pos.ne' hval)

private theorem D4Dilated_JL_zero_of_large {r L : ℝ} (hr : 10 ≤ r) (hL : 0 < L)
    (hsmall : 3 * (L ^ 2 + 4 * L * r) / r ^ 2 < 2 * eta0) :
    exceptionalPairCount ((D4DilatedConfig r).toListInBall r) L = 0 := by
  set Y := (D4DilatedConfig r).toListInBall r
  set s : ℝ := 1 + r⁻¹ ^ 2
  have hs_ge1 : 1 ≤ s := by have : 0 ≤ r⁻¹ ^ 2 := sq_nonneg _; linarith
  have hs_pos : 0 < s := by linarith
  unfold exceptionalPairCount
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨i, k⟩ _ ⟨m, hmL, hmgt⟩
  obtain ⟨u, huD, hui, huR⟩ := D4Dilated_mem r i
  obtain ⟨v, hvD, hvk, hvR⟩ := D4Dilated_mem r k
  obtain ⟨w, hwD, hwm, hwR⟩ := D4Dilated_mem r m
  obtain ⟨n1, hn1⟩ := D4_sq_dist_int hwD hvD
  obtain ⟨n2, hn2⟩ := D4_sq_dist_int huD hvD
  have hn : ‖w - v‖ ^ 2 - ‖u - v‖ ^ 2 = ((n1 - n2 : ℤ) : ℝ) := by push_cast; linarith
  have hwu_le : ‖w - u‖ ≤ L := by
    rw [hwm, hui, ← smul_sub, norm_smul, Real.norm_of_nonneg hs_pos.le] at hmL
    nlinarith [norm_nonneg (w - u)]
  have huv_le : ‖u - v‖ ≤ 2 * r := by
    have h1 : ‖u‖ < r := lt_of_lt_of_le huR (div_le_self (by linarith) hs_ge1)
    have h2 : ‖v‖ < r := lt_of_lt_of_le hvR (div_le_self (by linarith) hs_ge1)
    linarith [norm_sub_le u v]
  have hdiff_abs : |‖w - v‖ ^ 2 - ‖u - v‖ ^ 2| ≤ L ^ 2 + 4 * L * r := by
    have hid : ‖w - v‖ ^ 2 - ‖u - v‖ ^ 2 = ‖w - u‖ ^ 2 + 2 * inner ℝ (w - u) (u - v) := by
      have hsum : w - v = (w - u) + (u - v) := by abel
      rw [hsum, norm_add_sq_real]; ring
    rw [hid]
    have hcs : |inner ℝ (w - u) (u - v)| ≤ ‖w - u‖ * ‖u - v‖ := abs_real_inner_le_norm _ _
    have htri := abs_add_le (‖w - u‖ ^ 2) (2 * inner ℝ (w - u) (u - v))
    rw [abs_of_nonneg (sq_nonneg ‖w - u‖), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
    have hmul : ‖w - u‖ * ‖u - v‖ ≤ L * (2 * r) := by nlinarith [norm_nonneg (w - u), norm_nonneg (u - v)]
    have hsq : ‖w - u‖ ^ 2 ≤ L ^ 2 := by nlinarith [norm_nonneg (w - u)]
    linarith
  have hchg : sqDistChange Y[i] Y[m] Y[k] = s ^ 2 * (‖w - v‖ ^ 2 - ‖u - v‖ ^ 2) := by
    unfold sqDistChange
    rw [hui, hwm, hvk, ← smul_sub, ← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg hs_pos.le]
    ring
  have hexcess : distInt (sqDistChange Y[i] Y[m] Y[k]) ≤ (s ^ 2 - 1) * |‖w - v‖ ^ 2 - ‖u - v‖ ^ 2| := by
    unfold distInt
    have hmin := abs_sub_round_le_abs_sub_int (sqDistChange Y[i] Y[m] Y[k]) (n1 - n2)
    have hsub : sqDistChange Y[i] Y[m] Y[k] - ((n1 - n2 : ℤ) : ℝ) =
        (s ^ 2 - 1) * (‖w - v‖ ^ 2 - ‖u - v‖ ^ 2) := by rw [hchg, ← hn]; ring
    rw [hsub, abs_mul, abs_of_nonneg (show 0 ≤ s ^ 2 - 1 by nlinarith)] at hmin
    exact hmin
  have hs2_sub : s ^ 2 - 1 ≤ 3 / r ^ 2 := by
    have hrpos : 0 < r := by linarith
    have h1 : s ^ 2 - 1 = 2 / r ^ 2 + 1 / r ^ 4 := by simp only [s]; field_simp; ring
    have h4 : 1 / r ^ 4 ≤ 1 / r ^ 2 := by
      apply one_div_le_one_div_of_le (sq_pos_of_pos hrpos)
      have hr4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
      have hr2 : 1 ≤ r ^ 2 := by nlinarith
      nlinarith [sq_nonneg r]
    have hsum : 2 / r ^ 2 + 1 / r ^ 2 = 3 / r ^ 2 := by ring
    linarith
  have hbound : distInt (sqDistChange Y[i] Y[m] Y[k]) ≤ 3 * (L ^ 2 + 4 * L * r) / r ^ 2 := by
    have h1 := mul_le_mul hs2_sub hdiff_abs (abs_nonneg _) (by positivity)
    linarith [hexcess, h1, show (3 / r ^ 2) * (L ^ 2 + 4 * L * r) = 3 * (L ^ 2 + 4 * L * r) / r ^ 2 by ring]
  linarith

private theorem D4Dilated_global_fail_lb {r : ℝ} (hr : 500 ≤ r)
    (hNj_ub : (((D4DilatedConfig r).toListInBall r).length : ℝ) ≤
      (6 / 10 : ℝ) * volume.real (Metric.ball (0 : E4) r)) :
    (1 / 100 : ℝ) ^ 8 / 4 ≤
      (globalNearIntFailCount ((D4DilatedConfig r).toListInBall r) : ℝ) /
        ((((D4DilatedConfig r).toListInBall r).length : ℝ) ^ 2) := by
  classical
  set Y := (D4DilatedConfig r).toListInBall r
  set s : ℝ := 1 + r⁻¹ ^ 2
  have hs_ge1 : 1 ≤ s := by have : 0 ≤ r⁻¹ ^ 2 := sq_nonneg _; linarith
  have hs_pos : 0 < s := by linarith
  have hs_le : s ≤ 101 / 100 := by
    have hinv : r⁻¹ ≤ 1 / 10 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have : r⁻¹ ^ 2 ≤ 1 / 100 := by have h0 : 0 ≤ r⁻¹ := inv_nonneg.mpr (by linarith); nlinarith
    linarith
  let m : ℤ := Int.floor (175 / 1000 * (r / s))
  let v₀ : E4 := ((2 * m : ℤ) : ℝ) • stdBasis4 0
  have hv₀_D4 : v₀ ∈ D4 := by
    refine ⟨fun i => ?_, ⟨m, ?_⟩⟩
    · fin_cases i
      · exact ⟨2 * m, by simp [v₀, stdBasis4]⟩
      · exact ⟨0, by simp [v₀, stdBasis4]⟩
      · exact ⟨0, by simp [v₀, stdBasis4]⟩
      · exact ⟨0, by simp [v₀, stdBasis4]⟩
    · simp [v₀, stdBasis4]
  let c₀ : E4 := s • v₀
  have hc₀_norm : ‖c₀‖ = |((2 * m : ℤ) : ℝ)| * s := by
    simp [c₀, v₀, norm_smul, stdBasis4, Real.norm_of_nonneg hs_pos.le, mul_comm]
  have hm_lo : 175 / 1000 * (r / s) - 1 < (m : ℝ) := Int.sub_one_lt_floor _
  have hm_hi : (m : ℝ) ≤ 175 / 1000 * (r / s) := Int.floor_le _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 10 < r / s := by have := div_le_div₀ (by linarith) hr hs_pos hs_le; linarith
    linarith
  have hc₀_lo : 34 / 100 * r ≤ ‖c₀‖ := by
    rw [hc₀_norm, abs_of_nonneg (by push_cast; linarith)]
    push_cast
    have h1 : (2 * (175 / 1000 * (r / s) - 1)) * s ≤ 2 * (m : ℝ) * s := by nlinarith
    have h2 : (2 * (175 / 1000 * (r / s) - 1)) * s = 35 / 100 * r - 2 * s := by
      field_simp [hs_pos.ne']; ring
    nlinarith
  have hc₀_hi : ‖c₀‖ ≤ 36 / 100 * r := by
    rw [hc₀_norm, abs_of_nonneg (by push_cast; linarith)]
    push_cast
    have h1 : 2 * (m : ℝ) * s ≤ (2 * (175 / 1000 * (r / s))) * s := by nlinarith
    have h2 : (2 * (175 / 1000 * (r / s))) * s = 35 / 100 * r := by
      field_simp [hs_pos.ne']; ring
    linarith
  let I₁ : Finset (Fin Y.length) := Finset.univ.filter fun i => ‖Y[i]‖ < 2 / 100 * r
  let I₂ : Finset (Fin Y.length) := Finset.univ.filter fun i => ‖Y[i] - c₀‖ < 2 / 100 * r
  have hfail_prod : I₁ ×ˢ I₂ ⊆
      Finset.univ.filter fun p : Fin Y.length × Fin Y.length =>
        eta0 < distInt (‖Y[p.1] - Y[p.2]‖ ^ 2) := by
    intro p hp
    rw [Finset.mem_product] at hp
    have hi1 : ‖Y[p.1]‖ < 2 / 100 * r := (Finset.mem_filter.mp hp.1).2
    have hk2 : ‖Y[p.2] - c₀‖ < 2 / 100 * r := (Finset.mem_filter.mp hp.2).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hd_lo : 30 / 100 * r ≤ ‖Y[p.1] - Y[p.2]‖ := by
      have heq : c₀ = ((Y[p.2] - Y[p.1]) + Y[p.1]) - (Y[p.2] - c₀) := by abel
      have h1 : ‖c₀‖ ≤ ‖(Y[p.2] - Y[p.1]) + Y[p.1]‖ + ‖Y[p.2] - c₀‖ :=
        (congrArg norm heq).le.trans (norm_sub_le _ _)
      have h2 : ‖(Y[p.2] - Y[p.1]) + Y[p.1]‖ ≤ ‖Y[p.2] - Y[p.1]‖ + ‖Y[p.1]‖ := norm_add_le _ _
      rw [norm_sub_rev] at h2
      linarith
    have hd_hi : ‖Y[p.1] - Y[p.2]‖ ≤ 40 / 100 * r := by
      have heq : Y[p.1] - Y[p.2] = (Y[p.1] - c₀) - (Y[p.2] - c₀) := by abel
      have h1 : ‖Y[p.1] - Y[p.2]‖ ≤ ‖Y[p.1] - c₀‖ + ‖Y[p.2] - c₀‖ :=
        (congrArg norm heq).le.trans (norm_sub_le _ _)
      have h2 : ‖Y[p.1] - c₀‖ ≤ ‖Y[p.1]‖ + ‖c₀‖ := norm_sub_le _ _
      linarith
    obtain ⟨u, huD, hui, _⟩ := D4Dilated_mem r p.1
    obtain ⟨v, hvD, hvk, _⟩ := D4Dilated_mem r p.2
    exact D4Dilated_pair_fails_global r hr huD hvD hui hvk hd_lo hd_hi
  let rSmall : ℝ := 2 / 100 * r / s
  have hrSmall_gt : 3 < rSmall := by
    have : 2 / 100 * 500 / (101 / 100 : ℝ) ≤ rSmall :=
      div_le_div₀ (by positivity) (by linarith) hs_pos hs_le
    linarith
  have hI1_ge : D4Config.countInBall rSmall ≤ I₁.card := by
    simpa [I₁, Y, rSmall, s] using D4Dilated_subball_count r hr 0 zero_mem_D4 (by simp; linarith)
  have hI2_ge : D4Config.countInBall rSmall ≤ I₂.card := by
    simpa [I₂, Y, c₀, rSmall, s] using D4Dilated_subball_count r hr v₀ hv₀_D4 hc₀_hi
  have hsmall_vol : (1 / 2 : ℝ) * (1 / 100 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) r) ≤
      (D4Config.countInBall rSmall : ℝ) := by
    have hbd := (D4_countInBall_volume_bounds hrSmall_gt).1
    rw [volume_real_ball_E4 (by linarith : 0 ≤ rSmall - 3)] at hbd
    rw [volume_real_ball_E4 (by linarith : 0 ≤ r)]
    have hr_ge : (1 / 100 : ℝ) * r ≤ rSmall - 3 := by
      have h1 : (2 / 100 * r) / (101 / 100) ≤ rSmall :=
        div_le_div_of_nonneg_left (by linarith) hs_pos hs_le
      linarith
    have hpow : ((1 / 100 : ℝ) * r) ^ 4 ≤ (rSmall - 3) ^ 4 := pow_le_pow_left₀ (by positivity) hr_ge 4
    have hvol1_pos : 0 < volume.real (Metric.ball (0 : E4) 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
    have hpow_eq : ((1 / 100 : ℝ) * r) ^ 4 = (1 / 100 : ℝ) ^ 4 * r ^ 4 := mul_pow _ _ _
    nlinarith
  have hfail_card : (I₁.card : ℝ) * (I₂.card : ℝ) ≤ (globalNearIntFailCount Y : ℝ) := by
    have hnat : I₁.card * I₂.card ≤ globalNearIntFailCount Y := by
      rw [← Finset.card_product]
      exact Finset.card_le_card hfail_prod
    exact_mod_cast hnat
  have hI1_R : (D4Config.countInBall rSmall : ℝ) ≤ (I₁.card : ℝ) := by exact_mod_cast hI1_ge
  have hI2_R : (D4Config.countInBall rSmall : ℝ) ≤ (I₂.card : ℝ) := by exact_mod_cast hI2_ge
  have hNpos : (0 : ℝ) < (Y.length : ℝ) := by
    have hvol_pos : 0 < volume.real (Metric.ball (0 : E4) r) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by linarith)).ne' measure_ball_lt_top.ne
    have h1 : (0 : ℝ) < (D4Config.countInBall rSmall : ℝ) :=
      lt_of_lt_of_le (by positivity) hsmall_vol
    have h2 : I₁.card ≤ Y.length := by
      calc I₁.card ≤ (Finset.univ : Finset (Fin Y.length)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = Y.length := Finset.card_fin _
    have h2R : (I₁.card : ℝ) ≤ (Y.length : ℝ) := by exact_mod_cast h2
    linarith
  rw [le_div_iff₀ (sq_pos_of_pos hNpos)]
  have hfail_ge : ((1 / 2 : ℝ) * (1 / 100 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) r)) ^ 2 ≤
      (globalNearIntFailCount Y : ℝ) := by
    have h1 : (D4Config.countInBall rSmall : ℝ) ^ 2 ≤ (I₁.card : ℝ) * (I₂.card : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (D4Config.countInBall rSmall)]
    have h2 : ((1 / 2 : ℝ) * (1 / 100 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) r)) ^ 2 ≤
        (D4Config.countInBall rSmall : ℝ) ^ 2 := by
      nlinarith [show 0 ≤ (1 / 2 : ℝ) * (1 / 100 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) r) by positivity]
    linarith
  have hN2_le : (Y.length : ℝ) ^ 2 ≤ (6 / 10 : ℝ) ^ 2 * volume.real (Metric.ball (0 : E4) r) ^ 2 := by nlinarith
  have hcoeff : ((1 / 100 : ℝ) ^ 8 / 4) * (6 / 10 : ℝ) ^ 2 ≤ ((1 / 2 : ℝ) * (1 / 100 : ℝ) ^ 4) ^ 2 := by norm_num
  nlinarith [sq_nonneg (volume.real (Metric.ball (0 : E4) r))]

theorem sec5_dilation_example_proof
    (R : ℕ → ℝ) (hRpos : ∀ j, 0 < R j) (hRtop : Tendsto R atTop atTop) :
    let Y : ℕ → List E4 := fun j => (D4DilatedConfig (R j)).toListInBall (R j)
    SatisfiesHyp1 Y R ∧
    (∀ L : ℝ, 0 < L → ∀ᶠ j in atTop, exceptionalPairCount (Y j) L = 0) ∧
    (0 : ℝ≥0∞) <
      Filter.liminf
        (fun j => ENNReal.ofReal
          ((globalNearIntFailCount (Y j) : ℝ) / (((Y j).length : ℝ) ^ 2)))
        atTop := by
  intro Y
  let s : ℕ → ℝ := fun j => 1 + (R j)⁻¹ ^ 2
  have hs_ge1 : ∀ j, 1 ≤ s j := fun j => by have : 0 ≤ (R j)⁻¹ ^ 2 := sq_nonneg _; linarith
  have hs_pos : ∀ j, 0 < s j := fun j => lt_of_lt_of_le zero_lt_one (hs_ge1 j)
  have hs_tendsto : Tendsto s atTop (nhds (1 : ℝ)) := by
    have hinv : Tendsto (fun j => (R j)⁻¹) atTop (nhds (0 : ℝ)) := tendsto_inv_atTop_zero.comp hRtop
    simpa [s] using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.pow 2)
  have hRdiv_top : Tendsto (fun j => R j / s j) atTop atTop := by
    have hev_s : ∀ᶠ j in atTop, s j ≤ 2 :=
      hs_tendsto.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))
    refine tendsto_atTop_mono' atTop ?_ (hRtop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [hev_s] with j hj
    exact div_le_div_of_nonneg_left (hRpos j).le (hs_pos j) hj
  have hdens_tendsto : Tendsto
      (fun j => ((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)))
      atTop (nhds (1 / 2 : ℝ)) := by
    have h1 := D4Config_hasDensity_half.comp hRdiv_top
    have h2 : Tendsto (fun j => (1 / s j) ^ 4) atTop (nhds (1 : ℝ)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div hs_tendsto one_ne_zero).pow 4
    have hprod := h1.mul h2
    simp only [mul_one] at hprod
    refine hprod.congr fun j => ?_
    simp only [Function.comp_apply, Y, D4Dilated_length_eq (R j)]
    set cnt : ℝ := (D4Config.countInBall (R j / s j) : ℝ)
    have hRdiv_nonneg : 0 ≤ R j / s j := div_nonneg (hRpos j).le (hs_pos j).le
    rw [volume_real_ball_E4 hRdiv_nonneg, volume_real_ball_E4 (hRpos j).le]
    have hvol1_ne : volume.real (Metric.ball (0 : E4) 1) ≠ 0 :=
      (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne).ne'
    have hRne : R j ≠ 0 := (hRpos j).ne'
    have hsne : s j ≠ 0 := (hs_pos j).ne'
    field_simp
  have hJL_zero : ∀ L : ℝ, 0 < L → ∀ᶠ j in atTop, exceptionalPairCount (Y j) L = 0 := by
    intro L hL
    have hevR10 : ∀ᶠ j in atTop, (10 : ℝ) ≤ R j := hRtop.eventually (eventually_ge_atTop 10)
    have hev : ∀ᶠ j in atTop, (3 : ℝ) * (L ^ 2 + 4 * L * R j) / (R j) ^ 2 < 2 * eta0 := by
      have hlim : Tendsto (fun j => (3 : ℝ) * (L ^ 2 + 4 * L * R j) / (R j) ^ 2) atTop (nhds 0) := by
        have h1 : Tendsto (fun j => 3 * L ^ 2 / (R j) ^ 2) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop ((hRtop.atTop_mul_atTop₀ hRtop).congr fun j => (sq _).symm)
        have h2 : Tendsto (fun j => 12 * L / R j) atTop (nhds 0) := tendsto_const_nhds.div_atTop hRtop
        simpa using (h1.add h2).congr fun j => by
          have hRne : R j ≠ 0 := (hRpos j).ne'
          field_simp; ring
      exact hlim.eventually (gt_mem_nhds (by unfold eta0; positivity))
    filter_upwards [hevR10, hev] with j hR10 hj
    exact D4Dilated_JL_zero_of_large hR10 hL hj
  have hHyp1 : SatisfiesHyp1 Y R := by
    refine ⟨hRpos, hRtop, ?_, fun j i => (toListInBall_mem _ _ i).1, ?_, ?_⟩
    · intro j
      have h0_mem : (0 : E4) ∈ Y j := by
        change (0 : E4) ∈ (D4DilatedConfig (R j)).toListInBall (R j)
        unfold CountingConfig.toListInBall
        rw [List.mem_flatMap]
        have h0_dil : (0 : E4) ∈ D4DilatedSet (R j) := ⟨0, zero_mem_D4, by simp⟩
        have h0_mult : (D4DilatedConfig (R j)).mult 0 = 1 := by
          classical
          change (if (0 : E4) ∈ D4DilatedSet (R j) then 1 else 0) = 1
          exact ite_eq_left_iff.mpr fun h => absurd h0_dil h
        refine ⟨0, ?_, ?_⟩
        · rw [Finset.mem_toList, Set.Finite.mem_toFinset]
          exact ⟨by simpa [Metric.mem_ball] using hRpos j, by rw [h0_mult]; omega⟩
        · rw [h0_mult]; simp
      exact List.ne_nil_iff_length_pos.mp (List.ne_nil_of_mem h0_mem) |>.ne'
    · have hdens_enn : Tendsto
          (fun j => ENNReal.ofReal (((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j))))
          atTop (nhds (ENNReal.ofReal (1 / 2 : ℝ))) :=
        (ENNReal.continuous_ofReal.tendsto (1 / 2 : ℝ)).comp hdens_tendsto
      rw [hdens_enn.liminf_eq]
    · intro L hL
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hJL_zero L hL] with j hj
      simp [hj]
  refine ⟨hHyp1, hJL_zero, ?_⟩
  have hfail_lb : ∀ᶠ j in atTop,
      ((1 / 100 : ℝ) ^ 8 / 4) ≤
        (globalNearIntFailCount (Y j) : ℝ) / (((Y j).length : ℝ) ^ 2) := by
    have hevR : ∀ᶠ j in atTop, (500 : ℝ) ≤ R j := hRtop.eventually (eventually_ge_atTop 500)
    have hevDens : ∀ᶠ j in atTop, ((Y j).length : ℝ) ≤ (6 / 10 : ℝ) * volume.real (Metric.ball (0 : E4) (R j)) := by
      have hlt := hdens_tendsto.eventually (gt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 6 / 10))
      filter_upwards [hlt] with j hj
      have hvol_pos : 0 < volume.real (Metric.ball (0 : E4) (R j)) :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (hRpos j)).ne' measure_ball_lt_top.ne
      exact ((div_lt_iff₀ hvol_pos).mp hj).le
    filter_upwards [hevR, hevDens] with j hRj hNj_ub
    exact D4Dilated_global_fail_lb hRj hNj_ub
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < (1 / 100 : ℝ) ^ 8 / 4)) ?_
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hfail_lb] with j hj
  exact ENNReal.ofReal_le_ofReal hj

end LocalSqDist
