-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Sec6OnePatch

/-! # Non-vacuity of the order and grid hypotheses -/

@[expose] public section
noncomputable section

namespace AllOrdersGap.Examples

open scoped Classical

/-- One third of a checkerboard root. -/
def thirdRoot : E4 := WithLp.toLp 2 ![1 / 3, 1 / 3, 0, 0]

private lemma int_sq_ge_one {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
  have h : 1 ≤ z ^ 2 := by
    have := sq_pos_of_ne_zero hz
    omega
  exact_mod_cast h

/-- For integer lattice points the first two coordinates each contribute at least
1/9. For half-integer points the last coordinate alone contributes at least 1/4. -/
lemma thirdRoot_separation {k : ℕ} (hk : ¬ 3 ∣ k) (w : E4) (hw : w ∈ P4) :
    (2 / 9 : ℝ) ≤ ‖(k : ℝ) • thirdRoot - w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  rcases hw with ⟨z, hz⟩ | ⟨z, hz⟩
  · have h (a : ℤ) : (1 / 9 : ℝ) ≤ ((k : ℝ) * (1 / 3) - a) ^ 2 := by
      have hne : (k : ℤ) - 3 * a ≠ 0 := by omega
      have hs := int_sq_ge_one hne
      push_cast at hs
      linarith
    simp [thirdRoot, hz]
    linarith [h (z 0), h (z 1), sq_nonneg (z 2 : ℝ), sq_nonneg (z 3 : ℝ)]
  · have hs := int_sq_ge_one (show 2 * z 3 + 1 ≠ 0 by omega)
    push_cast at hs
    have hlast : (1 / 4 : ℝ) ≤ ((k : ℝ) * thirdRoot 3 - w 3) ^ 2 := by
      rw [hz 3]
      change (1 / 4 : ℝ) ≤ ((k : ℝ) * 0 - (z 3 + 1 / 2 : ℝ)) ^ 2
      linarith
    linarith [sq_nonneg ((k : ℝ) * thirdRoot 0 - w 0),
      sq_nonneg ((k : ℝ) * thirdRoot 1 - w 1), sq_nonneg ((k : ℝ) * thirdRoot 2 - w 2)]

private lemma thirdRoot_multiple_not_mem {k : ℕ} (hk : ¬ 3 ∣ k) :
    (k : ℝ) • thirdRoot ∉ P4 := by
  intro hw
  have h := thirdRoot_separation hk _ hw
  norm_num at h

theorem thirdRoot_admissible : Admissible thirdRoot 3 := by
  refine ⟨by decide, ⟨by decide, Or.inl ⟨![1, 1, 0, 0], ?_⟩, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> norm_num [thirdRoot]
  · intro k hk hlt
    exact thirdRoot_multiple_not_mem (by omega)
  · intro k hk w hw
    have hnd : ¬ 3 ∣ k := Nat.prime_three.coprime_iff_not_dvd.mp hk.symm
    exact le_trans (by norm_num : (1 / 8 : ℝ) ≤ 2 / 9) (thirdRoot_separation hnd w hw)

theorem thirdRoot_not_inU : ¬ InU thirdRoot := by
  rintro ⟨z, hz, _⟩
  apply thirdRoot_multiple_not_mem (k := 4) (by decide)
  norm_num
  exact Or.inl ⟨z, hz⟩

theorem exists_admissible_not_inU : ∃ x : E4, Admissible x 3 ∧ ¬ InU x :=
  ⟨thirdRoot, thirdRoot_admissible, thirdRoot_not_inU⟩

/-! ## The exact grid -/

/-- The natural embedding of D₄ onto the grid. -/
def scale : D4 ↪ E4 where
  toFun u := (1 / Real.sqrt 8 : ℝ) • (u : E4)
  inj' := by
    intro u v h
    exact Subtype.ext (smul_right_injective E4 (by positivity : (1 / Real.sqrt 8 : ℝ) ≠ 0) h)

private lemma scale_dist_sq (u v : D4) :
    dist (scale u) (scale v) ^ 2 = dist (u : E4) (v : E4) ^ 2 / 8 := by
  change dist ((1 / Real.sqrt 8 : ℝ) • (u : E4)) ((1 / Real.sqrt 8 : ℝ) • (v : E4)) ^ 2 = _
  rw [dist_eq_norm, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), dist_eq_norm]
  ring

/-- The 24 neighbors of each checkerboard point scale to distance exactly 1/2. -/
theorem gridRegular_lambda {e : ℝ} (he : 0 ≤ e) : GridRegular Lambda e := by
  refine ⟨⟨0, 0, ⟨0, fun _ => by simp, by simp⟩, by simp⟩, ?_, ?_⟩
  · intro r
    exact (Sec6Chart.lambda_closedBall_finite r).subset
      (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall)
  · rintro _ ⟨u, hu, rfl⟩
    let a : D4 := ⟨u, hu⟩
    obtain ⟨hmin, F, hcard, ha, hdist⟩ := Sec6OnePatch.D4_neighbor_geometry a
    constructor
    · rintro _ ⟨v, hv, rfl⟩ hne
      let b : D4 := ⟨v, hv⟩
      have h := hmin b (fun h => hne (congrArg scale h))
      change 1 / 2 - e ≤ dist (scale a) (scale b)
      refine (sub_le_self _ he).trans (le_of_sq_le_sq ?_ dist_nonneg)
      rw [scale_dist_sq]
      linarith
    · refine ⟨F.map scale, by rw [Finset.card_map, hcard], ?_, ?_, ?_⟩
      · change scale a ∉ F.map scale
        simpa using ha
      · intro w hw
        obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hw
        exact ⟨b, b.property, rfl⟩
      · intro w hw
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hw
        change dist (scale a) (scale b) ≤ 1 / 2 + e
        refine le_trans (le_of_sq_le_sq ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2))
          (le_add_of_nonneg_right he)
        rw [scale_dist_sq, hdist b hb]
        norm_num

lemma finite_on_grid {ι : Type} {p : ι → E4} (hinj : Function.Injective p)
    (hgrid : ∀ i, p i ∈ Lambda) (r : ℝ) : {i | ‖p i‖ < r}.Finite := by
  refine (((gridRegular_lambda le_rfl).2.1 r).preimage (f := p) hinj.injOn).subset ?_
  intro i hi
  exact ⟨hgrid i, by rw [Metric.mem_ball, dist_zero_right]; exact hi⟩

/-- Simple occupation of every grid site. -/
def lambdaConfig : Config where
  Site := Lambda
  pos := Subtype.val
  finite := finite_on_grid Subtype.val_injective (fun i => i.property)

theorem lambdaConfig_zero_motion {e : ℝ} (he : 0 ≤ e) :
    GridRegular Lambda e ∧ Nonempty lambdaConfig.Site ∧ FromGridWithMotion Lambda e lambdaConfig := by
  have hg := gridRegular_lambda he
  exact ⟨hg, hg.1.to_subtype, lambdaConfig.pos, fun i => ⟨i.property, by simpa using he⟩⟩

/-! ## Zero motion with regular occupied sites

The grid has spacing 1/2, whereas `RegularAt` uses squared spacing 2. Occupy
an isometric copy of D₄ inside the grid by taking sums and differences in
each coordinate pair and doubling before scaling by 1/√8.
-/

def doublePairs {R : Type} [Ring R] (x : Fin 4 → R) : Fin 4 → R :=
  ![2 * (x 0 + x 1), 2 * (x 0 - x 1), 2 * (x 2 + x 3), 2 * (x 2 - x 3)]

def paired (u : D4) : D4 :=
  ⟨WithLp.toLp 2 (doublePairs (u : E4)), by
    obtain ⟨z, hz, _⟩ := u.property
    refine ⟨doublePairs z, ?_, ⟨2 * (z 0 + z 2), ?_⟩⟩
    · intro i
      fin_cases i <;> simp [doublePairs, hz]
    · simp [doublePairs, Fin.sum_univ_four]
      ring⟩

lemma paired_dist_sq (u v : D4) :
    dist (scale (paired u)) (scale (paired v)) ^ 2 = dist (u : E4) (v : E4) ^ 2 := by
  rw [scale_dist_sq]
  simp [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Real.norm_eq_abs,
    sq_abs, paired, doublePairs]
  ring

/-- A rotated checkerboard occupying a subset of the grid. -/
def rotatedConfig : Config where
  Site := D4
  pos u := scale (paired u)
  finite := by
    refine finite_on_grid ?_ (fun u => ⟨paired u, (paired u).property, rfl⟩)
    intro u v huv
    apply Subtype.ext
    simpa [huv] using (paired_dist_sq u v).symm

lemma rotatedConfig_dist_sq (u v : D4) :
    dist (rotatedConfig.pos u) (rotatedConfig.pos v) ^ 2 = dist (u : E4) (v : E4) ^ 2 :=
  paired_dist_sq u v

theorem rotatedConfig_zero_motion {e : ℝ} (he : 0 ≤ e) :
    GridRegular Lambda e ∧ Nonempty rotatedConfig.Site ∧
      FromGridWithMotion Lambda e rotatedConfig ∧ ∀ i, RegularAt rotatedConfig e i := by
  refine ⟨gridRegular_lambda he, ⟨⟨0, 0, fun _ => by simp, by simp⟩⟩,
    ⟨rotatedConfig.pos, fun u => ⟨⟨paired u, (paired u).property, rfl⟩, by simpa using he⟩⟩, ?_⟩
  intro u
  obtain ⟨hmin, F, hcard, hu, hdist⟩ := Sec6OnePatch.D4_neighbor_geometry u
  refine ⟨?_, F, hcard, hu, ?_⟩
  · intro v hne
    rw [rotatedConfig_dist_sq u v]
    exact (sub_le_self _ he).trans (hmin v hne)
  · intro v hv
    rw [rotatedConfig_dist_sq u v, hdist v hv]
    exact le_add_of_nonneg_right he

end AllOrdersGap.Examples
