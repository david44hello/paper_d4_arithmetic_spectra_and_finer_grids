-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
public import HalfGrid.Periodic
public import HalfGrid.Occupations
public import HalfGrid.PairBound
public import HalfGrid.Windows
@[expose] public section

namespace HalfGrid
noncomputable section
open Filter
open scoped Classical Topology

private def nearSteps : Finset G := (embed_ball_finite 20).toFinset.erase 0

private theorem mem_nearSteps {v : G} :
    v ∈ nearSteps ↔ v ≠ 0 ∧ ‖embed v‖ ≤ 20 := by
  rw [nearSteps, Finset.mem_erase, Set.Finite.mem_toFinset]
  rfl

private theorem root_near {v : G} (hv : v ∈ roots) : v ∈ nearSteps := by
  apply mem_nearSteps.mpr
  have h := root_norm_sq hv
  constructor
  · rintro rfl
    simp at h
  · nlinarith

section Fibers
variable {I : Type} {Y : Finset I} {b : I → G} {d e : G} {i j : I}

private theorem single_fiber_eq (hm : mass labels (occ Y b) d = 1)
    (hi : i ∈ fiber Y b d) (hj : j ∈ fiber Y b d) : i = j := by
  have hc : (fiber Y b d).card = 1 := by
    exact_mod_cast (fiber_card Y b d).trans hm
  exact Finset.card_le_one_iff.mp hc.le hi hj

/-- A common occupied label determines the exact ideal displacement and
a unique occurrence in the other cell. -/
private theorem matching_neighbor (hi : i ∈ fiber Y b d)
    (hm : Matching labels (occ Y b) d e) :
    ∃ j ∈ fiber Y b e, (∀ k ∈ fiber Y b e, k = j) ∧
      (1 / 2 : ℝ) • embed (b j) - (1 / 2 : ℝ) • embed (b i) = embed (e - d) := by
  obtain ⟨hd, he, h, h₁, h₂⟩ := hm
  obtain ⟨k, hk, hk'⟩ := occ_ne_zero_iff.mp (h₁.trans_ne one_ne_zero)
  obtain ⟨j, hj, hj'⟩ := occ_ne_zero_iff.mp (h₂.trans_ne one_ne_zero)
  have hkf := mem_fiber.mpr ⟨hk, (eq_site_iff h.property |>.mp hk').1⟩
  have hjf := mem_fiber.mpr ⟨hj, (eq_site_iff h.property |>.mp hj').1⟩
  have hik := single_fiber_eq hd hi hkf
  refine ⟨j, hjf, fun _ hx => single_fiber_eq he hx hjf, ?_⟩
  rw [hik, hk', hj', ← smul_sub, ← embed_sub,
    show e + e + h - (d + d + h) = (e - d) + (e - d) by abel,
    embed_add, ← two_smul ℝ, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

end Fibers

variable {X : Config} {F : E ≃ₜ E} {assign : X.Site → G} {ε τ : ℝ}

/-- Distance bounds when both endpoints have moved by at most a fixed amount. -/
private theorem moved_dist (hF : Distortion τ F) {x y u w : E} {a : ℝ}
    (hx : ‖x - F u‖ ≤ a) (hy : ‖y - F w‖ ≤ a) :
    (1 - τ) * ‖w - u‖ - 2 * a ≤ dist x y ∧ dist x y ≤ (1 + τ) * ‖w - u‖ + 2 * a := by
  have h := (dist_dist_dist_le x y (F u) (F w)).trans
    (add_le_add ((dist_eq_norm _ _).trans_le hx) ((dist_eq_norm _ _).trans_le hy))
  rw [Real.dist_eq, dist_comm (F u), dist_eq_norm (F w)] at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  obtain ⟨hl', hu'⟩ := hF w u
  constructor <;> linarith

section Geometry

variable (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 100) (hF : Distortion τ F)
    (ha : ∀ i, ‖X.pos i - F ((1 / 2 : ℝ) • embed (assign i))‖ ≤ τ)

include hτ1 hF ha in
/-- This bound also applies to occurrences outside the window. -/
private theorem dist_to_cell (i : X.Site) :
    ‖X.pos i - F (embed (cellOf (assign i)))‖ ≤ 3 := by
  have hs := cell_site_dist_le hτ1 hF (cellOf (assign i)) (labelOf (assign i)).property
  rw [← cellOf_add_labelOf] at hs
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (ha i) hs).trans (by linarith))

include hτ hF ha in
private theorem near_neighbor {r : ℝ} {d v : G} {i : X.Site} (hτε : 22 * τ ≤ ε)
    (hi : i ∈ fiber (kept X F assign r) assign d) (hv : v ∈ nearSteps)
    (hm : Matching labels (occ (kept X F assign r) assign) d (d + v)) :
    ∃ j ∈ fiber (kept X F assign r) assign (d + v),
      (∀ k ∈ fiber (kept X F assign r) assign (d + v), k = j) ∧
      j ≠ i ∧ ‖embed v‖ - ε ≤ dist (X.pos i) (X.pos j) ∧
      dist (X.pos i) (X.pos j) ≤ ‖embed v‖ + ε := by
  obtain ⟨j, hj, hu, he⟩ := matching_neighbor hi hm
  rw [add_sub_cancel_left] at he
  refine ⟨j, hj, hu, ?_, ?_⟩
  · rintro rfl
    have heq := (mem_fiber.mp hi).2.symm.trans (mem_fiber.mp hj).2
    exact (mem_nearSteps.mp hv).1 (add_left_cancel ((add_zero d).trans heq).symm)
  · have hd := moved_dist hF (ha i) (ha j)
    rw [he] at hd
    have hle := mul_le_mul_of_nonneg_left (mem_nearSteps.mp hv).2 hτ.le
    constructor <;> linarith only [hd.1, hd.2, hle, hτε]

include hτ1 hF ha in
private theorem far_neighbor {i j : X.Site} (hε1 : ε < 1)
    (hfar : 20 < ‖embed (cellOf (assign j) - cellOf (assign i))‖) :
    Real.sqrt 2 + ε < dist (X.pos i) (X.pos j) := by
  have hd := (moved_dist hF (dist_to_cell hτ1 hF ha i) (dist_to_cell hτ1 hF ha j)).1
  rw [← embed_sub] at hd
  have hb := mul_le_mul_of_nonneg_right (show (99 : ℝ) / 100 ≤ 1 - τ by linarith)
    (norm_nonneg (embed (cellOf (assign j) - cellOf (assign i))))
  have hs : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  linarith only [hs, hε1, hfar, hd, hb]

include hτ hτ1 hF ha in
/-- Agreement throughout the radius-twenty neighborhood gives the two
neighbor tests against the entire configuration. -/
private theorem regular_at_cell {r : ℝ} {d : G} {i : X.Site}
    (hε : 0 < ε) (hε1 : ε < 1) (hτε : 22 * τ ≤ ε)
    (hi : i ∈ fiber (kept X F assign r) assign d)
    (hall : ∀ v ∈ nearSteps, d + v ∈ Ω F r ∧
      Matching labels (occ (kept X F assign r) assign) d (d + v)) :
    Regular ε X i := by
  have hnear (v : G) (hv : v ∈ nearSteps) :=
    near_neighbor hτ hF ha hτε hi hv (hall v hv).2
  have hfull (j : X.Site) {e : G} (hj : cellOf (assign j) = e) (he : e ∈ Ω F r) :
      j ∈ fiber (kept X F assign r) assign e :=
    mem_fiber.mpr ⟨(mem_kept hτ1 hF ha).mpr
      (mem_window_labels.mpr (hj.symm ▸ he)), hj⟩
  obtain ⟨hkeep, hi'⟩ := mem_fiber.mp hi
  constructor
  · intro j hji
    have hne : cellOf (assign j) ≠ d := by
      intro he
      have hd : d ∈ Ω F r := hi' ▸ mem_window_labels.mp (Finset.mem_filter.mp hkeep).2
      have hm := (hall _ (root_near (basisRoots_roots 0))).2.1
      exact hji (single_fiber_eq hm (hfull j he hd) hi)
    by_cases hclose : ‖embed (cellOf (assign j) - d)‖ ≤ 20
    · have hv := mem_nearSteps.mpr ⟨sub_ne_zero.mpr hne, hclose⟩
      obtain ⟨k, _, hu, _, hl, _⟩ := hnear _ hv
      have hj := hfull j (add_sub_cancel d (cellOf (assign j))).symm (hall _ hv).1
      rw [hu j hj]
      exact (sub_le_sub (sqrt_two_le_embed_norm (sub_ne_zero.mpr hne)) le_rfl).trans hl
    · have hf := far_neighbor hτ1 hF ha (i := i) (j := j) hε1
        (by rw [hi']; exact lt_of_not_ge hclose)
      linarith only [hf, hε]
  · choose j hj _hu hne _hl hu using fun v : ↥roots => hnear v.val (root_near v.property)
    have hinj : Function.Injective j := by
      intro v w he
      have hv := (mem_fiber.mp (hj v)).2
      rw [he, (mem_fiber.mp (hj w)).2] at hv
      exact Subtype.ext (add_left_cancel hv.symm)
    refine ⟨roots.attach.image j, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, roots_card]
    · intro k hk
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hk
      exact ⟨hne v, by simpa only [root_norm v.property] using hu v⟩

end Geometry

/-- Cells for which some required neighbor is absent or fails to match. -/
private def failedCenters (D : Finset G) (n : G → ℕ) : Finset G :=
  D.filter fun d => ¬ ∀ v ∈ nearSteps, d + v ∈ D ∧ Matching labels n d (d + v)

private def stepCost : ℝ := ∑ v ∈ nearSteps, 6 * (1 + coordLength v)

private def exits (D : Finset G) : ℝ :=
  ∑ v ∈ nearSteps, ((D.filter fun d => d + v ∉ D).card : ℝ)

/-- Count one per failed center. Each failure is witnessed by an internal
nonmatching pair or by a step out of the window. -/
private theorem failedCenters_bound (D : Finset G) {n : G → ℕ} (hn : FS (countR n)) :
    ((failedCenters D n).card : ℝ) ≤ stepCost * defect D roots labels n + exits D := by
  let A (v : G) := badPairs D labels n v ∪ (D.filter fun d => d + v ∉ D)
  have hcover : failedCenters D n ⊆ nearSteps.biUnion A := by
    intro d hd
    obtain ⟨hd, hbad⟩ := Finset.mem_filter.mp hd
    by_contra h
    apply hbad
    intro v hv
    have hm : d ∉ A v := fun hmem => h (Finset.mem_biUnion.mpr ⟨v, hv, hmem⟩)
    have he : d + v ∈ D := by
      by_contra he
      exact hm (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd, he⟩))
    exact ⟨he, by
      by_contra hmatch
      exact hm (Finset.mem_union_left _ (mem_badPairs.mpr ⟨hd, he, hmatch⟩))⟩
  have hsum := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  refine (Nat.cast_le (α := ℝ) |>.mpr hsum).trans ?_
  rw [Nat.cast_sum, stepCost, Finset.sum_mul, exits, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  refine (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  refine add_le_add ?_ le_rfl
  refine le_trans ?_ (pair_bound D basisRoots_roots reps_labels hn v)
  calc
    _ = ∑ _d ∈ badPairs D labels n v, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun d _ => by
      apply le_add_of_nonneg_right
      rw [PairBound.mass_cast, PairBound.mass_cast]
      positivity

/-- A single cell contributes at most one occurrence. For nonsingle cells
the quadratic mass bound controls the whole fiber, with multiplicity. -/
private theorem count_over_cells {I : Type} {B Y : Finset I} {b : I → G} {D A : Finset G}
    (hB : B ⊆ Y) (hA : A ⊆ D) (hmap : ∀ i ∈ B, cellOf (b i) ∈ A) :
    (B.card : ℝ) ≤ A.card + 5 * defect D roots labels (occ Y b) := by
  have hmaps : Set.MapsTo (fun i => cellOf (b i)) (↑B : Set I) A := hmap
  let n := occ Y b
  have hc : (B.card : ℝ) ≤ ∑ d ∈ A, mass labels n d := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro d _
    rw [← fiber_card]
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hB))
  refine hc.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not A (fun d => mass labels n d = 1)]
  apply add_le_add
  · calc
      _ = ∑ _d ∈ A with mass labels n _d = 1, (1 : ℝ) :=
        Finset.sum_congr rfl fun _ hd => (Finset.mem_filter.mp hd).2
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  · refine le_trans ?_ (nonsingle_bound D roots labels n)
    refine le_trans (Finset.sum_le_sum (g := fun d => 1 + (mass labels n d)^2)
      (fun d _ => by nlinarith [sq_nonneg (mass labels n d - 1)])) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hA)
      fun _ _ _ => by positivity

/-- Finite-window estimate before using either density. The two additive
errors count boundary exits and occurrences omitted from the complete cells. -/
private theorem irregular_window_bound
    (hε : 0 < ε) (hε1 : ε < 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 100) (hτε : 22 * τ ≤ ε)
    (hF : Distortion τ F) (ha : ∀ i, ‖X.pos i - F ((1 / 2 : ℝ) • embed (assign i))‖ ≤ τ)
    (r : ℝ) :
    (((X.window r).filter fun i => ¬ Regular ε X i).card : ℝ) ≤
      (stepCost + 5) * defect (Ω F r) roots labels (occ (kept X F assign r) assign) +
      (exits (Ω F r) + ((X.window r \ kept X F assign r).card : ℝ)) := by
  let Y := kept X F assign r
  let B := Y.filter fun i => ¬ Regular ε X i
  let n := occ Y assign
  have hmap (i : X.Site) (hi : i ∈ B) : cellOf (assign i) ∈ failedCenters (Ω F r) n := by
    obtain ⟨hy, hbad⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨mem_window_labels.mp (Finset.mem_filter.mp hy).2, ?_⟩
    intro hall
    exact hbad (regular_at_cell hτ hτ1 hF ha hε hε1 hτε (mem_fiber.mpr ⟨hy, rfl⟩) hall)
  have hc : (B.card : ℝ) ≤ (stepCost + 5) * defect (Ω F r) roots labels n + exits (Ω F r) := by
    have hB : B ⊆ Y := Finset.filter_subset _ _
    have hA : failedCenters (Ω F r) n ⊆ Ω F r := Finset.filter_subset _ _
    have h := count_over_cells hB hA hmap
    have hf := failedCenters_bound (Ω F r) (occ_fs Y assign)
    unfold n at *
    linarith only [h, hf]
  have hs : ((X.window r).filter fun i => ¬ Regular ε X i) ⊆ B ∪ (X.window r \ Y) := by
    intro i hi
    obtain ⟨hi, hir⟩ := Finset.mem_filter.mp hi
    by_cases hy : i ∈ Y
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, hir⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, hy⟩)
  have hcard := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  refine (Nat.cast_le (α := ℝ) |>.mpr hcard).trans ?_
  rw [Nat.cast_add, ← add_assoc]
  exact add_le_add hc le_rfl

private theorem normalize_count {b N M K J e δ : ℝ}
    (hb : 0 ≤ b) (hN : 0 < N) (hM : N / M ≤ 2)
    (h : b ≤ K * J + e) (he : e / N < δ / 2) :
    b / M ≤ 2 * K * (J / N) + δ := by
  calc
    b / M = b / N * (N / M) := (div_mul_div_cancel₀ hN.ne').symm
    _ ≤ b / N * 2 := mul_le_mul_of_nonneg_left hM (div_nonneg hb hN.le)
    _ ≤ (K * J + e) / N * 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h hN.le) (by norm_num)
    _ ≤ _ := by rw [add_div, mul_div_assoc]; linarith only [he]

/-- The proportion of irregular occurrences is controlled by the defect per
complete cell, up to an arbitrarily small error in sufficiently large balls. -/
theorem irregular_count_bound (X : Config) (F : E ≃ₜ E) (assign : X.Site → G) {ε τ : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 100) (hτε : 22 * τ ≤ ε)
    (hF : Distortion τ F) (ha : ∀ i, ‖X.pos i - F ((1 / 2 : ℝ) • embed (assign i))‖ ≤ τ)
    (hX : X.HasDensity (1 / 2))
    (hgrid : SetHasDensity (Set.range fun x : G => F ((1 / 2 : ℝ) • embed x)) 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ r in atTop,
      (((X.window r).filter fun i => ¬ Regular ε X i).card : ℝ) / (X.window r).card ≤
        C * (defect (Ω F r) roots labels (occ (kept X F assign r) assign) /
          ((Ω F r).card : ℝ)) + δ := by
  have hcost : 0 ≤ stepCost := by
    apply Finset.sum_nonneg
    intro v _
    have := coordLength_nonneg v
    positivity
  refine ⟨2 * (stepCost + 5), by positivity, ?_⟩
  intro δ hδ
  have hx : Tendsto (fun r => exits (Ω F r) / (Ω F r).card) atTop (𝓝 0) := by
    simp only [exits, Finset.sum_div]
    simpa using tendsto_finsetSum nearSteps (fun v _ => Ω_boundary_tendsto hτ1 hF hgrid v)
  have herr := hx.add (discarded_card_div_Ω hτ1 hF hgrid ha hX)
  rw [add_zero] at herr
  have hratio := density_div (Ω_density hτ1 hF hgrid) hX (by norm_num)
  rw [div_self (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hratio
  filter_upwards [(Ω_card_tendsto_atTop F).eventually (eventually_gt_atTop 0),
    hratio.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    herr.eventually (gt_mem_nhds (half_pos hδ))] with r hN hM he
  refine normalize_count (Nat.cast_nonneg _) (Nat.cast_pos.mpr hN) hM.le
    (irregular_window_bound hε hε1 hτ hτ1 hτε hF ha r) ?_
  rw [add_div]
  exact he

end
end HalfGrid
