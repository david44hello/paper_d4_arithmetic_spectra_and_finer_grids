-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IntegralSquaredDist.Defs
import IntegralSquaredDist.Sec2Integrality
import IntegralSquaredDist.Sec3Cliques
import IntegralSquaredDist.Sec4GlobalGap
import IntegralSquaredDist.Sec4OneBall

@[expose] public section

/-!
# Main Statements

Formalizes all headline claims of *Integer squared distances and the four-dimensional Gaussian
comparison* (`v1.00`):
- `exact_integrality` (§2): density-`1/2` locally finite sets satisfying `(1)` have exact integral
  squared distances.
- `grid_or_many_unit_pairs` (§3): under `(1)` and `InputG`, either `Y` lies on a rigid copy of
  `P = D*` or `Y` has lower limiting ordered unit-pair density strictly greater than `1.25`.
- `theorem_1_homeomorphism` (§1, general form of Theorem 1): uniform `ε > 0` for bi-Lipschitz
  volume-ratio-1 homeomorphism `F` with density-`1/2` image `F(Y)` followed by `≤ ε` moves gives
  `E_a(X) ≥ E_a(D)` for all `a > 0`, and periodic equality forces congruence to `D`.
- `theorem_1` (§1, Theorem 1 without homeomorphism `F = id`): specialization of
  `theorem_1_homeomorphism`.
- `theorem_2_global_integral` (§4): exact unit Fourier gap plus `(1)` everywhere forces congruence
  to `D`.
- `theorem_2` (§1, Theorem 2): existential finite `R > 0` such that exact unit Fourier gap plus
  `(1)` in a single radius-`R` ball forces congruence to `D`.
-/

namespace IntegralSquaredDist

open Filter MeasureTheory Topology
open scoped ENNReal

/-- **Section 2 (Exact integrality).** If `Y ⊆ ℝ⁴` is locally finite of density `1/2` and satisfies
`dist(|p - q|², ℤ_{>0}) ≤ 10⁻¹⁰` for all distinct `p, q ∈ Y`, then every squared distance `‖p - q‖²`
between distinct points of `Y` is a positive integer. -/
theorem exact_integrality
    (Y : Set E4) (hY : IsLocallyFiniteSet Y)
    (hdens : (CountingConfig.ofSet Y hY).HasDensity (1 / 2))
    (hcond : SatisfiesCond1Set Y) :
    ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → ∃ n : ℕ, 1 ≤ n ∧ ‖p - q‖ ^ 2 = (n : ℝ) :=
  exact_integrality_proof Y hY hdens hcond

/-- **Section 3 (Grid or many short pairs alternative).** Under the hypotheses of Section 2 and
`InputG` (`G §6.3`), either `Y` lies on a rigid copy of `P = D*`, or the lower limiting ordered
number of unit pairs per site in `Y` strictly exceeds `1.25`. -/
theorem grid_or_many_unit_pairs
    (hG : InputG)
    (Y : Set E4) (hY : IsLocallyFiniteSet Y)
    (hdens : (CountingConfig.ofSet Y hY).HasDensity (1 / 2))
    (hcond : SatisfiesCond1Set Y) :
    LiesOnRigidCopy Y P4 ∨
      ENNReal.ofReal (5 / 4 : ℝ) < (CountingConfig.ofSet Y hY).lowerUnitPairDensity :=
  grid_or_many_unit_pairs_proof hG Y hY hdens hcond

/-- **Theorem 1 (Deformed version with bi-Lipschitz homeomorphism `F` and bounded particle shifts).**
Given companion inputs `InputG` (`G §6.3`), `InputAH` (`AH Theorem 1`), and `InputAJ`
(`AJ §1`), there exists an absolute `ε > 0` such that for every locally finite `Y ⊆ ℝ⁴` of
density `1/2` satisfying `(1)`, every homeomorphism `F : ℝ⁴ ≃ₜ ℝ⁴` with
`(1 - ε)‖p - q‖ ≤ ‖F p - F q‖ ≤ (1 + ε)‖p - q‖`, `|F⁻¹(B_R)| / |B_R| → 1`, and `F(Y)` of density
`1/2`, and every configuration `X` obtained by moving each point of `F(Y)` by at most `ε`:
1. `E_a(X) ≥ E_a(D)` for every `a > 0`;
2. if `X` is periodic and `E_a(X) = E_a(D)` for some `a > 0`, then `X` is a rigid copy of `D`. -/
theorem theorem_1_homeomorphism
    (hG : InputG) (hAH : InputAH) (hAJ : InputAJ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (Y : Set E4) (hY : IsLocallyFiniteSet Y)
        (F : E4 ≃ₜ E4) (hFY : IsLocallyFiniteSet (F '' Y))
        (X : CountingConfig),
        (CountingConfig.ofSet Y hY).HasDensity (1 / 2) →
        SatisfiesCond1Set Y →
        (∀ p q : E4, (1 - ε) * ‖p - q‖ ≤ ‖F p - F q‖ ∧ ‖F p - F q‖ ≤ (1 + ε) * ‖p - q‖) →
        Tendsto (fun R : ℝ => volume.real (F ⁻¹' Metric.ball (0 : E4) R) /
            volume.real (Metric.ball (0 : E4) R)) atTop (nhds 1) →
        (CountingConfig.ofSet (F '' Y) hFY).HasDensity (1 / 2) →
        MovedFrom X Y F ε →
        (∀ a : ℝ, 0 < a → D4Config.gaussianEnergy a ≤ X.gaussianEnergy a) ∧
        (X.IsPeriodic → (∃ a : ℝ, 0 < a ∧ X.gaussianEnergy a = D4Config.gaussianEnergy a) →
          X.IsRigidCopyOfD4) :=
  theorem_1_homeomorphism_proof hG hAH hAJ

/-- **Theorem 1 (Direct shift version, `F = id`).** Given `InputG`, `InputAH`, and `InputAJ`,
there exists an absolute `ε > 0` such that for every locally finite `Y ⊆ ℝ⁴` of density `1/2`
satisfying `(1)`, moving each point of `Y` by at most `ε` produces `X` satisfying
`E_a(X) ≥ E_a(D)` for all `a > 0`, with periodic equality forcing congruence to `D`. -/
theorem theorem_1
    (hG : InputG) (hAH : InputAH) (hAJ : InputAJ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (Y : Set E4) (hY : IsLocallyFiniteSet Y) (X : CountingConfig),
        (CountingConfig.ofSet Y hY).HasDensity (1 / 2) →
        SatisfiesCond1Set Y →
        MovedFrom X Y (Homeomorph.refl E4) ε →
        (∀ a : ℝ, 0 < a → D4Config.gaussianEnergy a ≤ X.gaussianEnergy a) ∧
        (X.IsPeriodic → (∃ a : ℝ, 0 < a ∧ X.gaussianEnergy a = D4Config.gaussianEnergy a) →
          X.IsRigidCopyOfD4) := by
  rcases theorem_1_homeomorphism hG hAH hAJ with ⟨ε, hε, hmain⟩
  refine ⟨ε, hε, fun Y hY X hdens hcond hmov => ?_⟩
  have hFY : IsLocallyFiniteSet ((Homeomorph.refl E4) '' Y) := by
    simpa [Set.image_id'] using hY
  have hdensF : (CountingConfig.ofSet ((Homeomorph.refl E4) '' Y) hFY).HasDensity (1 / 2) := by
    convert hdens using 2
    simp [Set.image_id']
  have hlip : ∀ p q : E4,
      (1 - ε) * ‖p - q‖ ≤ ‖(Homeomorph.refl E4) p - (Homeomorph.refl E4) q‖ ∧
      ‖(Homeomorph.refl E4) p - (Homeomorph.refl E4) q‖ ≤ (1 + ε) * ‖p - q‖ := by
    intro p q
    simp only [Homeomorph.refl_apply, id_eq]
    have hn : 0 ≤ ‖p - q‖ := norm_nonneg _
    constructor <;> nlinarith
  have hvol : Tendsto
      (fun R : ℝ => volume.real ((Homeomorph.refl E4) ⁻¹' Metric.ball (0 : E4) R) /
        volume.real (Metric.ball (0 : E4) R)) atTop (nhds 1) := by
    have hev : ∀ᶠ R : ℝ in atTop,
        volume.real ((Homeomorph.refl E4) ⁻¹' Metric.ball (0 : E4) R) /
          volume.real (Metric.ball (0 : E4) R) = 1 := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      simp only [Homeomorph.refl_apply]
      have hpos : 0 < volume.real (Metric.ball (0 : E4) R) := by
        rw [Measure.real, ENNReal.toReal_pos_iff]
        exact ⟨Metric.measure_ball_pos volume (0 : E4) hR, measure_ball_lt_top⟩
      exact div_self (ne_of_gt hpos)
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  exact hmain Y hY (Homeomorph.refl E4) hFY X hdens hcond hlip hvol hdensF hmov

/-- **Section 4 (Global exact-gap rigidity).** Given `InputG` and `InputAC` (`AC Theorem 2`),
every translation-bounded counting configuration with the exact unit Fourier gap satisfying `(1)`
between all distinct occurrences in `ℝ⁴` is a rigid copy of `D₄`. -/
theorem theorem_2_global_integral
    (hG : InputG) (hAC : InputAC)
    (X : CountingConfig)
    (htb : X.IsTranslationBounded)
    (hgap : X.HasUnitFourierGap)
    (hcond : SatisfiesCond1On X Set.univ) :
    X.IsRigidCopyOfD4 :=
  theorem_2_global_integral_proof hG hAC X htb hgap hcond

/-- **Theorem 2 (One-ball local rigidity test).** Given `InputG` (`G §6.3`), `InputAC`
(`AC Theorem 2`), and `InputH` (`H Theorem 2`), there exists an absolute finite `R > 0`
such that every translation-bounded counting configuration with the exact unit Fourier gap whose
distinct occurrences in some radius-`R` ball satisfy `(1)` is a rigid copy of `D₄`. -/
theorem theorem_2
    (hG : InputG) (hAC : InputAC) (hH : InputH) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (X : CountingConfig),
        X.IsTranslationBounded →
        X.HasUnitFourierGap →
        (∃ c : E4, SatisfiesCond1On X (Metric.closedBall c R)) →
        X.IsRigidCopyOfD4 :=
  theorem_2_proof hG hAC hH

end IntegralSquaredDist
