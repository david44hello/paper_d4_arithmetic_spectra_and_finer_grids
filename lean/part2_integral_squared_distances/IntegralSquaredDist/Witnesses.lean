-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IntegralSquaredDist.Defs

@[expose] public section

/-!
# Concrete Non-Vacuous Witnesses for Core Definitions

Establishes that the checkerboard lattice `D4` and dual checkerboard `P4 = D4*` satisfy the
core predicates of `Defs.lean` non-vacuously:
- `zero_mem_D4`, `D4_subset_P4`, `root_mem_D4` (showing `D4 ≠ ∅` and `D4` has nonzero roots of
  squared norm `2`)
- `D4_satisfiesCond1`: `D4` satisfies condition `(1)` (`SatisfiesCond1Set D4`)
- `D4Config_isRigidCopyOfD4`: `D4Config.IsRigidCopyOfD4`
- `D4Config_isTranslationBounded`: `D4Config.IsTranslationBounded`
- `volume_ball_E4`: `volume.real (Metric.ball (0 : E4) R) = Real.pi ^ 2 * R ^ 4 / 2` for `0 ≤ R`
- `unit_mem_P4_sdiff_D4`: `P4` strictly contains `D4` (`e₀ ∈ P4 \ D4`, `‖e₀‖ = 1`)
-/

namespace IntegralSquaredDist

open MeasureTheory

/-- `0 ∈ D4`. -/
theorem zero_mem_D4 : (0 : E4) ∈ D4 := by
  refine ⟨fun _ => ⟨0, by simp⟩, ⟨0, by simp⟩⟩

/-- `D4 ⊆ P4`. -/
theorem D4_subset_P4 : D4 ⊆ P4 :=
  fun _ hx => Or.inl hx.1

/-- The vector `e₀ + e₁ = (1, 1, 0, 0)` belongs to `D4` and has squared norm `2`. -/
theorem root_mem_D4 :
    let r : E4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm ![1, 1, 0, 0]
    r ∈ D4 ∧ r ≠ 0 ∧ ‖r‖ ^ 2 = 2 := by
  intro r
  refine ⟨⟨fun i => ?_, ⟨1, ?_⟩⟩, ?_, ?_⟩
  · fin_cases i
    · exact ⟨1, by simp [r]⟩
    · exact ⟨1, by simp [r]⟩
    · exact ⟨0, by simp [r]⟩
    · exact ⟨0, by simp [r]⟩
  · simp [r, Fin.sum_univ_four]
    norm_num
  · intro h
    have h0 : r 0 = 0 := by rw [h]; rfl
    have h1 : r 0 = 1 := rfl
    linarith
  · rw [EuclideanSpace.norm_sq_eq]
    simp [r, Fin.sum_univ_four]
    norm_num

/-- The unit vector `e₀ = (1, 0, 0, 0)` belongs to `P4 \ D4` and has norm `1`. -/
theorem unit_mem_P4_sdiff_D4 :
    let e0 : E4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm ![1, 0, 0, 0]
    e0 ∈ P4 ∧ e0 ∉ D4 ∧ ‖e0‖ = 1 := by
  intro e0
  refine ⟨Or.inl fun i => ?_, ?_, ?_⟩
  · fin_cases i
    · exact ⟨1, by simp [e0]⟩
    · exact ⟨0, by simp [e0]⟩
    · exact ⟨0, by simp [e0]⟩
    · exact ⟨0, by simp [e0]⟩
  · rintro ⟨_, m, hm⟩
    have hsum : (∑ i : Fin 4, e0 i) = 1 := by simp [e0, Fin.sum_univ_four]
    rw [hsum] at hm
    have hm' : (2 : ℤ) * m = 1 := by exact_mod_cast hm.symm
    omega
  · have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e0, Fin.sum_univ_four]
    nlinarith [norm_nonneg e0]

/-- Every distinct pair in `D4` has positive even integer squared distance, hence satisfies `(1)`. -/
theorem D4_satisfiesCond1 : SatisfiesCond1Set D4 := by
  intro p hp q hq hpq
  rcases hp with ⟨hpint, mp, hmp⟩
  rcases hq with ⟨hqint, mq, hmq⟩
  choose kp hkp using hpint
  choose kq hkq using hqint
  have hsq : ‖p - q‖ ^ 2 = ((∑ i : Fin 4, (kp i - kq i) ^ 2 : ℤ) : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.sub_apply, hkp i, hkq i, Real.norm_eq_abs, sq_abs]
  have hpos : (0 : ℝ) < ‖p - q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))
  have hint_pos : (0 : ℤ) < ∑ i : Fin 4, (kp i - kq i) ^ 2 := by
    have : ((0 : ℤ) : ℝ) < ((∑ i : Fin 4, (kp i - kq i) ^ 2 : ℤ) : ℝ) := by
      simpa [← hsq] using hpos
    exact_mod_cast this
  refine ⟨(∑ i : Fin 4, (kp i - kq i) ^ 2).toNat, ?_, ?_⟩
  · omega
  · have hcast : (((∑ i : Fin 4, (kp i - kq i) ^ 2).toNat : ℕ) : ℝ) =
        ((∑ i : Fin 4, (kp i - kq i) ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (le_of_lt hint_pos)
    rw [hcast, ← hsq, sub_self, abs_zero]
    positivity

/-- `D4Config` is a rigid copy of `D4`. -/
theorem D4Config_isRigidCopyOfD4 : D4Config.IsRigidCopyOfD4 := by
  refine ⟨0, LinearIsometryEquiv.refl ℝ E4, fun x => ?_⟩
  classical
  simp [D4Config, CountingConfig.ofSet]

/-- `D4Config` is translation bounded (at most `3⁴ = 81` integer points in any closed unit ball). -/
theorem D4Config_isTranslationBounded : D4Config.IsTranslationBounded := by
  refine ⟨81, fun c => ?_⟩
  let box : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset fun i => Finset.Icc (Int.floor (c i) - 1) (Int.floor (c i) + 1)
  let embed : (Fin 4 → ℤ) → E4 := fun k => (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i => (k i : ℝ))
  have hsub : (D4Config.finite_closedBall c 1).toFinset ⊆ box.image embed := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    rcases hx with ⟨hball, hne⟩
    have hxD4 : x ∈ D4 := by
      classical
      by_contra hnot
      exact hne (by simp [D4Config, CountingConfig.ofSet, hnot])
    choose k hk using hxD4.1
    rw [Finset.mem_image]
    refine ⟨k, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hdist : |x i - c i| ≤ 1 := by
        have h1 : ‖x - c‖ ≤ 1 := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hball
          exact hball
        have h2 : |x i - c i| = ‖(x - c) i‖ := by simp [Real.norm_eq_abs]
        rw [h2]
        exact le_trans (PiLp.norm_apply_le (x - c) i) h1
      rw [hk i] at hdist
      have hfl1 : (Int.floor (c i) : ℝ) ≤ c i := Int.floor_le (c i)
      have hfl2 : c i < (Int.floor (c i) : ℝ) + 1 := Int.lt_floor_add_one (c i)
      have habs := abs_le.mp hdist
      have hlo : ((Int.floor (c i) - 1 : ℤ) : ℝ) ≤ (k i : ℝ) := by
        push_cast; linarith
      have hhi_lt : (k i : ℝ) < ((Int.floor (c i) + 2 : ℤ) : ℝ) := by
        push_cast; linarith
      have hhi_int : k i < Int.floor (c i) + 2 := by exact_mod_cast hhi_lt
      exact ⟨by exact_mod_cast hlo, by omega⟩
    · ext i
      exact (hk i).symm
  have hsum_le : D4Config.countInClosedBall c 1 ≤ (D4Config.finite_closedBall c 1).toFinset.card := by
    unfold CountingConfig.countInClosedBall
    calc ∑ x ∈ (D4Config.finite_closedBall c 1).toFinset, D4Config.mult x
        ≤ ∑ _x ∈ (D4Config.finite_closedBall c 1).toFinset, 1 := by
          refine Finset.sum_le_sum fun x _ => ?_
          classical
          simp only [D4Config, CountingConfig.ofSet]
          split_ifs <;> omega
      _ = (D4Config.finite_closedBall c 1).toFinset.card := by simp
  have hbox_card : box.card = 81 := by
    simp only [box, Fintype.card_piFinset, Int.card_Icc]
    have h3 : ∀ i : Fin 4, (Int.floor (c i) + 1 + 1 - (Int.floor (c i) - 1)).toNat = 3 := by
      intro i; omega
    simp [h3]
  calc D4Config.countInClosedBall c 1
      ≤ (D4Config.finite_closedBall c 1).toFinset.card := hsum_le
    _ ≤ (box.image embed).card := Finset.card_le_card hsub
    _ ≤ box.card := Finset.card_image_le
    _ = 81 := hbox_card

/-- Volume of the 4-dimensional Euclidean ball of radius `R ≥ 0`: `|B_R| = π² R⁴ / 2`. -/
theorem volume_ball_E4 (R : ℝ) (hR : 0 ≤ R) :
    volume.real (Metric.ball (0 : E4) R) = Real.pi ^ 2 * R ^ 4 / 2 := by
  rw [Measure.real, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin]
  have hgamma : Real.Gamma ((4 : ℝ) / 2 + 1) = 2 := by
    have : (4 : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR]
  have hcast4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  rw [hcast4, hgamma]
  have hsqrt4 : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
    calc Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 := by ring
      _ = Real.pi ^ 2 := by rw [Real.sq_sqrt (le_of_lt Real.pi_pos)]
  rw [hsqrt4, ENNReal.toReal_ofReal (by positivity)]
  ring

end IntegralSquaredDist
