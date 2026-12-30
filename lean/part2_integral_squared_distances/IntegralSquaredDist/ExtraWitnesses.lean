-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IntegralSquaredDist.BasicGeom

@[expose] public section

/-!
# Extended Non-Vacuous Witnesses

Establishes concrete witnesses for core definitions in `Defs.lean`:
- `P4_locallyFinite`, `P4Config`
- `D4Config_displacedFromP4` (`DisplacedFromGrid D4Config P4 0`)
- `movedFrom_refl` (`MovedFrom (CountingConfig.ofSet Y hY) Y (Homeomorph.refl E4) 0`)
- `P4_add_mem`, `P4_neg_mem`, `P4_sub_mem`
- `D4Lat`, `D4Basis`, `D4Lat_isDiscrete`, `D4Lat_isZLattice`, `D4Config_isPeriodic`
- `D4_neighborSqDistErr`: every `v ∈ D4` satisfies `D4Config.NeighborSqDistErr v 0` (24 roots)
- `P4_neighborDistBounds`: every `v ∈ P4` satisfies `P4Config.NeighborDistBounds v 1 1` (24 unit neighbors)

(Translation-bounded Schwartz summability is established internally in `Sec4GlobalGap.lean`.)
-/

namespace IntegralSquaredDist

open Filter MeasureTheory Topology
open scoped ENNReal FourierTransform RealInnerProductSpace

/-- `P4` is locally finite. -/
theorem P4_locallyFinite : IsLocallyFiniteSet P4 := by
  intro R
  let bound : ℤ := Int.ceil (2 * max R 0) + 2
  let box : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-bound) bound
  let embed : (Fin 4 → ℤ) → E4 :=
    fun k => (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i => (k i : ℝ) / 2)
  refine (box.image embed).finite_toSet.subset fun x hx => ?_
  rcases hx with ⟨hxP4, hball⟩
  rw [Metric.mem_ball, dist_zero_right] at hball
  have h2x : ∀ i : Fin 4, ∃ m : ℤ, x i = (m : ℝ) / 2 := by
    rcases hxP4 with hZ | hH
    · intro i; rcases hZ i with ⟨k, hk⟩; exact ⟨2 * k, by rw [hk]; push_cast; ring⟩
    · intro i; rcases hH i with ⟨k, hk⟩; exact ⟨2 * k + 1, by rw [hk]; push_cast; ring⟩
  choose m hm using h2x
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨m, ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hxi : |(m i : ℝ) / 2| ≤ ‖x‖ := by
      rw [← hm i]
      exact PiLp.norm_apply_le x i
    have hlt : |(m i : ℝ)| < 2 * max R 0 := by
      have h1 : |(m i : ℝ) / 2| = |(m i : ℝ)| / 2 := by rw [abs_div, abs_two]
      rw [h1] at hxi
      linarith [lt_of_lt_of_le hball (le_max_left R 0)]
    have hceil : 2 * max R 0 ≤ (Int.ceil (2 * max R 0) : ℝ) := Int.le_ceil _
    have hle : (m i : ℝ) ≤ (bound : ℝ) := by
      push_cast [bound]; linarith [le_abs_self (m i : ℝ)]
    have hge : (-bound : ℝ) ≤ (m i : ℝ) := by
      push_cast [bound]; linarith [neg_abs_le (m i : ℝ)]
    exact ⟨by exact_mod_cast hge, by exact_mod_cast hle⟩
  · ext i
    exact (hm i).symm

/-- Canonical counting configuration of the dual checkerboard `P₄ = D₄*`. -/
noncomputable def P4Config : CountingConfig :=
  CountingConfig.ofSet P4 P4_locallyFinite

/-- `D4Config` is obtained from `P4` with zero displacement (`DisplacedFromGrid D4Config P4 0`). -/
theorem D4Config_displacedFromP4 : DisplacedFromGrid D4Config P4 0 := by
  refine ⟨fun x _ => x, fun x i => ?_⟩
  have hne : D4Config.mult x ≠ 0 := Nat.ne_of_gt (Nat.pos_of_ne_zero (by
    intro h0; exact Fin.elim0 (h0 ▸ i)))
  have hxD4 : x ∈ D4 := by
    classical
    by_contra hnot
    exact hne (by simp [D4Config, CountingConfig.ofSet, hnot])
  exact ⟨D4_subset_P4 hxD4, by simp⟩

/-- Identity transport witness for `MovedFrom`. -/
theorem movedFrom_refl (Y : Set E4) (hY : IsLocallyFiniteSet Y) :
    MovedFrom (CountingConfig.ofSet Y hY) Y (Homeomorph.refl E4) 0 := by
  refine ⟨fun _ => 0, fun _ _ => by simp, fun x => ?_⟩
  classical
  by_cases hx : x ∈ Y
  · have hset : {p ∈ Y | (Homeomorph.refl E4) p + 0 = x} = {x} := by
      ext p; simp only [Set.mem_ofPred_eq, Homeomorph.refl_apply, add_zero, Set.mem_singleton_iff]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩
    rw [hset]
    simp [CountingConfig.ofSet, hx]
  · have hset : {p ∈ Y | (Homeomorph.refl E4) p + 0 = x} = ∅ := by
      ext p; simp only [Set.mem_ofPred_eq, Homeomorph.refl_apply, add_zero, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hp hpx; exact hx (hpx ▸ hp)
    rw [hset]
    simp [CountingConfig.ofSet, hx]

/-- `P4` is closed under addition. -/
theorem P4_add_mem {x y : E4} (hx : x ∈ P4) (hy : y ∈ P4) : x + y ∈ P4 := by
  rcases hx with hxZ | hxH <;> rcases hy with hyZ | hyH
  · left; intro i
    rcases hxZ i with ⟨a, ha⟩; rcases hyZ i with ⟨b, hb⟩
    exact ⟨a + b, by simp [ha, hb]⟩
  · right; intro i
    rcases hxZ i with ⟨a, ha⟩; rcases hyH i with ⟨b, hb⟩
    exact ⟨a + b, by simp [ha, hb]; ring⟩
  · right; intro i
    rcases hxH i with ⟨a, ha⟩; rcases hyZ i with ⟨b, hb⟩
    exact ⟨a + b, by simp [ha, hb]; ring⟩
  · left; intro i
    rcases hxH i with ⟨a, ha⟩; rcases hyH i with ⟨b, hb⟩
    exact ⟨a + b + 1, by simp [ha, hb]; ring⟩

/-- `P4` is closed under negation. -/
theorem P4_neg_mem {x : E4} (hx : x ∈ P4) : -x ∈ P4 := by
  rcases hx with hxZ | hxH
  · left; intro i; rcases hxZ i with ⟨a, ha⟩; exact ⟨-a, by simp [ha]⟩
  · right; intro i; rcases hxH i with ⟨a, ha⟩; exact ⟨-a - 1, by simp [ha]; ring⟩

/-- `P4` is closed under subtraction. -/
theorem P4_sub_mem {x y : E4} (hx : x ∈ P4) (hy : y ∈ P4) : x - y ∈ P4 := by
  rw [sub_eq_add_neg]; exact P4_add_mem hx (P4_neg_mem hy)

/-- `D4` as a `ℤ`-submodule of `E4`. -/
def D4Lat : Submodule ℤ E4 where
  carrier := D4
  add_mem' := D4_add_mem
  zero_mem' := zero_mem_D4
  smul_mem' c x hx := by
    rcases hx with ⟨hxint, m, hm⟩
    refine ⟨fun i => ?_, ⟨c * m, ?_⟩⟩
    · rcases hxint i with ⟨k, hk⟩
      exact ⟨c * k, by simp [hk]⟩
    · have hsum : (∑ i : Fin 4, (c • x) i) = (c : ℝ) * ∑ i : Fin 4, x i := by
        simp [Finset.mul_sum]
      rw [hsum, hm]; push_cast; ring

/-- The 25 integer quadruples corresponding to `0` and the 24 roots of `D₄`. -/
def D4RootCoords : List (ℤ × ℤ × ℤ × ℤ) :=
  [ (0, 0, 0, 0),
    (1, 1, 0, 0), (1, -1, 0, 0), (-1, 1, 0, 0), (-1, -1, 0, 0),
    (1, 0, 1, 0), (1, 0, -1, 0), (-1, 0, 1, 0), (-1, 0, -1, 0),
    (1, 0, 0, 1), (1, 0, 0, -1), (-1, 0, 0, 1), (-1, 0, 0, -1),
    (0, 1, 1, 0), (0, 1, -1, 0), (0, -1, 1, 0), (0, -1, -1, 0),
    (0, 1, 0, 1), (0, 1, 0, -1), (0, -1, 0, 1), (0, -1, 0, -1),
    (0, 0, 1, 1), (0, 0, 1, -1), (0, 0, -1, 1), (0, 0, -1, -1) ]

/-- Embedding `ℤ⁴ → E4`. -/
noncomputable def embedZ4 (t : ℤ × ℤ × ℤ × ℤ) : E4 :=
  mkE4 (t.1 : ℝ) (t.2.1 : ℝ) (t.2.2.1 : ℝ) (t.2.2.2 : ℝ)

lemma embedZ4_injective : Function.Injective embedZ4 := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  have h0 : (a : ℝ) = (a' : ℝ) := by simpa [embedZ4] using congrArg (fun x : E4 => x 0) h
  have h1 : (b : ℝ) = (b' : ℝ) := by simpa [embedZ4] using congrArg (fun x : E4 => x 1) h
  have h2 : (c : ℝ) = (c' : ℝ) := by simpa [embedZ4] using congrArg (fun x : E4 => x 2) h
  have h3 : (d : ℝ) = (d' : ℝ) := by simpa [embedZ4] using congrArg (fun x : E4 => x 3) h
  have ha : a = a' := by exact_mod_cast h0
  have hb : b = b' := by exact_mod_cast h1
  have hc : c = c' := by exact_mod_cast h2
  have hd : d = d' := by exact_mod_cast h3
  subst ha hb hc hd; rfl

/-- The finset of 25 points in `D4`: `0` and its 24 roots. -/
noncomputable def D4RootsAndZero : Finset E4 :=
  D4RootCoords.toFinset.image embedZ4

lemma D4RootsAndZero_card : D4RootsAndZero.card = 25 := by
  unfold D4RootsAndZero
  rw [Finset.card_image_of_injective _ embedZ4_injective, List.toFinset_card_of_nodup]
  · decide
  · decide

lemma D4RootsAndZero_spec (r : E4) (hr : r ∈ D4RootsAndZero) :
    r ∈ D4 ∧ ‖r‖ ≤ Real.sqrt 2 := by
  unfold D4RootsAndZero at hr
  rw [Finset.mem_image] at hr
  rcases hr with ⟨⟨a, b, c, d⟩, ht, rfl⟩
  rw [List.mem_toFinset] at ht
  have hall : ∀ t ∈ D4RootCoords,
      (t.1 + t.2.1 + t.2.2.1 + t.2.2.2) % 2 = 0 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 ≤ 2 := by decide
  rcases hall (a, b, c, d) ht with ⟨hpar, hsq⟩
  dsimp only at hpar hsq
  refine ⟨⟨fun i => ?_, ⟨(a + b + c + d) / 2, ?_⟩⟩, ?_⟩
  · fin_cases i
    · exact ⟨a, rfl⟩
    · exact ⟨b, rfl⟩
    · exact ⟨c, rfl⟩
    · exact ⟨d, rfl⟩
  · rw [Fin.sum_univ_four, embedZ4, mkE4_0, mkE4_1, mkE4_2, mkE4_3]
    have hdiv : a + b + c + d = 2 * ((a + b + c + d) / 2) := by omega
    exact_mod_cast hdiv
  · have hnsq : ‖embedZ4 (a, b, c, d)‖ ^ 2 ≤ 2 := by
      rw [norm_sq_E4, embedZ4, mkE4_0, mkE4_1, mkE4_2, mkE4_3]
      have : ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℤ) : ℝ) ≤ (2 : ℝ) := by exact_mod_cast hsq
      push_cast at this; linarith
    exact Real.le_sqrt_of_sq_le hnsq

/-- Every `v ∈ D4` has `25` points of `D4` in `closedBall v √2` (`D4Config.NeighborSqDistErr v 0`). -/
theorem D4_neighborSqDistErr (v : E4) (hv : v ∈ D4) :
    D4Config.NeighborSqDistErr v 0 := by
  refine ⟨?_, ?_, ?_⟩
  · classical simp [D4Config, CountingConfig.ofSet, hv]
  · intro q hq hqp
    have hqD4 : q ∈ D4 := by
      classical
      by_contra hnot
      exact hq (by simp [D4Config, CountingConfig.ofSet, hnot])
    have h2 := D4_min_sq_norm (D4_sub_mem hqD4 hv) (sub_ne_zero.mpr hqp)
    linarith
  · let S := (D4Config.finite_closedBall v (Real.sqrt (2 + 0))).toFinset
    have hsub : D4RootsAndZero.image (fun r => v + r) ⊆ S := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨r, hr, rfl⟩
      rcases D4RootsAndZero_spec r hr with ⟨hrD4, hrle⟩
      rw [Set.Finite.mem_toFinset]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, add_zero]
        exact hrle
      · classical
        have hvD4 : v + r ∈ D4 := D4_add_mem hv hrD4
        simp [D4Config, CountingConfig.ofSet, hvD4]
    have hcard_img : (D4RootsAndZero.image (fun r => v + r)).card = 25 := by
      rw [Finset.card_image_of_injective _ (fun a b h => add_left_cancel h), D4RootsAndZero_card]
    unfold CountingConfig.countInClosedBall
    calc 25 = (D4RootsAndZero.image (fun r => v + r)).card := hcard_img.symm
      _ = ∑ _x ∈ D4RootsAndZero.image (fun r => v + r), 1 := by simp
      _ ≤ ∑ x ∈ D4RootsAndZero.image (fun r => v + r), D4Config.mult x := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxS := hsub hx
          rw [Set.Finite.mem_toFinset] at hxS
          exact Nat.one_le_iff_ne_zero.mpr hxS.2
      _ ≤ ∑ x ∈ S, D4Config.mult x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

/-- Every `v ∈ P4` has `24` unit neighbors in `P4` and minimum separation `1`
(`P4Config.NeighborDistBounds v 1 1`), obtained from `D4RootsAndZero` via `hadamardIso`. -/
theorem P4_neighborDistBounds (v : E4) (hv : v ∈ P4) :
    P4Config.NeighborDistBounds v 1 1 := by
  refine ⟨?_, ?_, ?_⟩
  · classical simp [P4Config, CountingConfig.ofSet, hv]
  · intro q hq hqv
    have hqP4 : q ∈ P4 := by
      classical
      by_contra hnot
      exact hq (by simp [P4Config, CountingConfig.ofSet, hnot])
    have h1 := P4_min_sq_norm (P4_sub_mem hqP4 hv) (sub_ne_zero.mpr hqv)
    nlinarith [norm_nonneg (q - v)]
  · let f : E4 → E4 := fun r => v + hadamardIso ((1 / Real.sqrt 2 : ℝ) • r)
    let S := (P4Config.finite_closedBall v 1).toFinset
    have hsub : D4RootsAndZero.image f ⊆ S := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨r, hr, rfl⟩
      rcases D4RootsAndZero_spec r hr with ⟨hrD4, hrle⟩
      have huP4 : hadamardIso ((1 / Real.sqrt 2 : ℝ) • r) ∈ P4 := by
        rw [← hadamardIso_image_D4_div_sqrt2]
        exact ⟨r, hrD4, rfl⟩
      rw [Set.Finite.mem_toFinset]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        simp only [f, add_sub_cancel_left, hadamardIso.norm_map, norm_smul, Real.norm_eq_abs]
        have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        rw [abs_of_pos (one_div_pos.mpr hs), one_div_mul_eq_div, div_le_one hs]
        exact hrle
      · classical
        have hvP4 : f r ∈ P4 := P4_add_mem hv huP4
        simp [P4Config, CountingConfig.ofSet, hvP4]
    have hfinj : Function.Injective f := by
      intro a b hab
      have h1 : hadamardIso ((1 / Real.sqrt 2 : ℝ) • a) = hadamardIso ((1 / Real.sqrt 2 : ℝ) • b) :=
        add_left_cancel hab
      have h2 := hadamardIso.injective h1
      have hs : (1 / Real.sqrt 2 : ℝ) ≠ 0 :=
        ne_of_gt (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
      exact smul_right_injective E4 hs h2
    unfold CountingConfig.countInClosedBall
    calc 25 = (D4RootsAndZero.image f).card := by
            rw [Finset.card_image_of_injective _ hfinj, D4RootsAndZero_card]
      _ = ∑ _x ∈ D4RootsAndZero.image f, 1 := by simp
      _ ≤ ∑ x ∈ D4RootsAndZero.image f, P4Config.mult x := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxS := hsub hx
          rw [Set.Finite.mem_toFinset] at hxS
          exact Nat.one_le_iff_ne_zero.mpr hxS.2
      _ ≤ ∑ x ∈ S, P4Config.mult x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

/-- Explicit `ℝ`-basis of `E4` that is also a `ℤ`-basis of `D4Lat`:
`b₀ = (2,0,0,0), b₁ = (1,1,0,0), b₂ = (1,0,1,0), b₃ = (1,0,0,1)`. -/
noncomputable def D4BasisVec : Fin 4 → E4 :=
  ![mkE4 2 0 0 0, mkE4 1 1 0 0, mkE4 1 0 1 0, mkE4 1 0 0 1]

lemma D4BasisVec_mem (i : Fin 4) : D4BasisVec i ∈ D4Lat := by
  fin_cases i
  · exact ⟨fun j => by fin_cases j <;> simp [D4BasisVec, mkE4] <;> [exact ⟨2, by norm_num⟩; exact ⟨0, by norm_num⟩; exact ⟨0, by norm_num⟩; exact ⟨0, by norm_num⟩],
      ⟨1, by simp [D4BasisVec, Fin.sum_univ_four]⟩⟩
  · exact ⟨fun j => by fin_cases j <;> simp [D4BasisVec, mkE4] <;> [exact ⟨1, by norm_num⟩; exact ⟨1, by norm_num⟩; exact ⟨0, by norm_num⟩; exact ⟨0, by norm_num⟩],
      ⟨1, by simp [D4BasisVec, Fin.sum_univ_four]; norm_num⟩⟩
  · exact ⟨fun j => by fin_cases j <;> simp [D4BasisVec, mkE4] <;> [exact ⟨1, by norm_num⟩; exact ⟨0, by norm_num⟩; exact ⟨1, by norm_num⟩; exact ⟨0, by norm_num⟩],
      ⟨1, by simp [D4BasisVec, Fin.sum_univ_four]; norm_num⟩⟩
  · exact ⟨fun j => by fin_cases j <;> simp [D4BasisVec, mkE4] <;> [exact ⟨1, by norm_num⟩; exact ⟨0, by norm_num⟩; exact ⟨0, by norm_num⟩; exact ⟨1, by norm_num⟩],
      ⟨1, by simp [D4BasisVec, Fin.sum_univ_four]; norm_num⟩⟩

lemma D4Lat_eq_span_D4BasisVec :
    D4Lat = Submodule.span ℤ (Set.range D4BasisVec) := by
  apply le_antisymm
  · intro x hx
    rcases hx with ⟨hxint, m, hm⟩
    choose k hk using hxint
    have hsum : k 0 + k 1 + k 2 + k 3 = 2 * m := by
      have : ((k 0 + k 1 + k 2 + k 3 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
        push_cast
        have h1 : (∑ i : Fin 4, x i) = x 0 + x 1 + x 2 + x 3 := Fin.sum_univ_four _
        rw [← hk 0, ← hk 1, ← hk 2, ← hk 3, ← h1]
        exact hm
      exact_mod_cast this
    let c0 : ℤ := m - k 1 - k 2 - k 3
    have hx_eq : x = c0 • D4BasisVec 0 + k 1 • D4BasisVec 1 + k 2 • D4BasisVec 2 + k 3 • D4BasisVec 3 := by
      ext i
      fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, zsmul_eq_mul, D4BasisVec, mkE4]
        change x 0 = (c0 : ℝ) * 2 + (k 1 : ℝ) * 1 + (k 2 : ℝ) * 1 + (k 3 : ℝ) * 1
        rw [hk 0]
        have hc0 : k 0 = 2 * c0 + k 1 + k 2 + k 3 := by omega
        rw [hc0]; push_cast; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, zsmul_eq_mul, D4BasisVec, mkE4]
        change x 1 = (c0 : ℝ) * 0 + (k 1 : ℝ) * 1 + (k 2 : ℝ) * 0 + (k 3 : ℝ) * 0
        rw [hk 1]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, zsmul_eq_mul, D4BasisVec, mkE4]
        change x 2 = (c0 : ℝ) * 0 + (k 1 : ℝ) * 0 + (k 2 : ℝ) * 1 + (k 3 : ℝ) * 0
        rw [hk 2]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, zsmul_eq_mul, D4BasisVec, mkE4]
        change x 3 = (c0 : ℝ) * 0 + (k 1 : ℝ) * 0 + (k 2 : ℝ) * 0 + (k 3 : ℝ) * 1
        rw [hk 3]; ring
    rw [hx_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact D4BasisVec_mem i

lemma D4BasisVec_linearIndependent : LinearIndependent ℝ D4BasisVec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h3 : g 3 = 0 := by
    have := congrArg (fun x : E4 => x 3) hg
    simp [Fin.sum_univ_four, D4BasisVec, mkE4] at this
    exact this
  have h2 : g 2 = 0 := by
    have := congrArg (fun x : E4 => x 2) hg
    simp [Fin.sum_univ_four, D4BasisVec, mkE4] at this
    exact this
  have h1 : g 1 = 0 := by
    have := congrArg (fun x : E4 => x 1) hg
    simp [Fin.sum_univ_four, D4BasisVec, mkE4] at this
    exact this
  have h0 : g 0 = 0 := by
    have := congrArg (fun x : E4 => x 0) hg
    simp [Fin.sum_univ_four, D4BasisVec, mkE4, h1, h2, h3] at this
    linarith
  fin_cases i <;> assumption

/-- `D4Basis` as an `ℝ`-basis of `E4`. -/
noncomputable def D4Basis : Module.Basis (Fin 4) ℝ E4 :=
  Module.Basis.mk D4BasisVec_linearIndependent (by
    have hcard : Fintype.card (Fin 4) = Module.finrank ℝ E4 := by simp
    exact le_of_eq (LinearIndependent.span_eq_top_of_card_eq_finrank D4BasisVec_linearIndependent hcard).symm)

instance D4Lat_isDiscrete : DiscreteTopology D4Lat := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have hball : ({(0 : D4Lat)} : Set D4Lat) = ((↑) : D4Lat → E4) ⁻¹' Metric.ball (0 : E4) 1 := by
    ext ⟨x, hx⟩
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    constructor
    · intro h
      have hx0 : x = 0 := congrArg Subtype.val h
      rw [hx0, norm_zero]; norm_num
    · intro hlt
      apply Subtype.ext
      by_contra hne
      have h2 := D4_min_sq_norm hx hne
      nlinarith [norm_nonneg x]
  rw [hball]
  exact Metric.isOpen_ball.preimage continuous_subtypeVal

instance D4Lat_isZLattice : IsZLattice ℝ D4Lat where
  span_top := by
    rw [D4Lat_eq_span_D4BasisVec, Submodule.span_span_of_tower]
    have hcard : Fintype.card (Fin 4) = Module.finrank ℝ E4 := by simp
    exact LinearIndependent.span_eq_top_of_card_eq_finrank D4BasisVec_linearIndependent hcard

/-- `D4Config` is a periodic configuration (with lattice `D4Lat` and single shift `[0]`). -/
theorem D4Config_isPeriodic : D4Config.IsPeriodic := by
  refine ⟨D4Lat, D4Lat_isDiscrete, D4Lat_isZLattice, [0], fun x => ?_⟩
  classical
  by_cases hx : x ∈ D4
  · have hx' : x ∈ D4Lat := hx
    simp [D4Config, CountingConfig.ofSet, hx, hx']
  · have hx' : x ∉ D4Lat := hx
    simp [D4Config, CountingConfig.ofSet, hx, hx']

end IntegralSquaredDist
