-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalSqDist.Defs
import LocalSqDist.Proofs.AJBoost
import LocalSqDist.Proofs.SecondCovolume
import LocalSqDist.Proofs.CorollaryAndMixtures

@[expose] public section

/-!
# Main Statements of the paper

Contains the formal statements of all main results of the paper (
*Local changes of squared distances and Gaussian energy in dimension four*):
1. `sec2_aj_extra_charge_certificate`: the 18-piece rational check (`V / P(0) ≤ 1.197640 < 6/5`)
   and steep-range check (`(1/5) S(2 a_*) > 24.2`) in §2.
2. `sec4_second_covolume_lemma`: §4 Sharp Second Covolume Lemma (full 4D lattice of integral
   squared norms, minimum `≥ √2`, covolume `≤ √5` is a rigid copy of `D₄` at `V = 2` or of
   sum-zero `A₄ ⊂ ℝ⁵` at `V = √5`).
3. `theorem_gaussian_lower_bound`: §1 Theorem, all-rate Gaussian energy lower bound `liminf E_a(Y_j) ≥ E_a(D)`.
4. `theorem_equality_density_and_vague_limit`: §1 Theorem, equality case — density converges to `1/2`
   and every vague subsequential weak limit under uniform volume recentering consists of translates
   of a fixed orthogonal image of `D₄`.
5. `theorem_positive_mixture`: §1 Theorem, extension of lower bound, density convergence, and
   vague subsequential weak limit classification to any nonzero positive mixture of finite
   checkerboard benchmark energy.
6. `theorem_infinite_config`: §1 Theorem, infinite configurations of centered density `1/2`
   (single parameter and positive mixtures).
7. `theorem_periodic_equality`: §1 Theorem, periodic configurations at equality require congruence to `D₄`.
8. `corollary_global_near_integral` & `corollary_sin_sq_suffices`: §1 Corollary, global near-integral
   squared distance fraction `→ 0` (including mean `sin²(π |p-y|²) → 0`).
9. `corollary_block_offsets`: §1 Corollary, block-partition offset generalization.
10. `sec5_dilation_example`: §5 Example showing `(1 + R_j⁻²) D₄ ∩ B_{R_j}` satisfies `(1)` while
    failing the zero-offset condition on a positive lower fraction of pairs.
-/

namespace LocalSqDist

open Filter MeasureTheory Topology
open scoped ENNReal

/-- §2 Extra charge rational certificate: in the steep range `(1/5) S(2 a_*) > 24.2`, and on all
18 rational pieces of `companion paper AJ §6` (splitting `[4.35, 5]` at `4.675`), `P(0) > 0` and
`V / P(0) ≤ 1.197640 < 6/5`. -/
theorem sec2_aj_extra_charge_certificate :
    AJExtraRowRationalCertificate (1 / 5 : ℚ) ∧
    ∀ piece ∈ ajExtraCheckPieces,
      match ajDataRows[piece.1]? with
      | some row => 0 < row.P0 ∧ pieceV row piece.2.1 piece.2.2 / row.P0 ≤ 1197640 / 1000000
      | none => False :=
  sec2_aj_extra_charge_certificate_proof

/-- §2 Extra charge analytic upgrade (proved by this paper from `InputAJ` and
`sec2_aj_extra_charge_certificate`): continuity on the compact moving rows and finitely many
fixed profiles, plus steep-range monotonicity, yields a uniform radius `r₀ ∈ (0, 0.85)` such
that every competitive sequence at any rate `a > 0` has upper limiting boosted weight `≤ 1.8`. -/
theorem sec2_uniform_boosted_weight_bound (hAJ : InputAJ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 85 / 100 ∧
      ∀ (Y : ℕ → List E4) (R : ℕ → ℝ) (a : ℝ),
        0 < a →
        (∀ j, 0 < R j) → Tendsto R atTop atTop →
        (∀ j, (Y j).length ≠ 0) → (∀ j, ListInBall (Y j) (R j)) →
        ENNReal.ofReal (1 / 2 : ℝ) ≤
          Filter.liminf
            (fun j => ENNReal.ofReal (((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j))))
            atTop →
        Filter.limsup (fun j => ENNReal.ofReal (finiteEnergy a (Y j))) atTop ≤
          ENNReal.ofReal (energyD4 a) →
        Filter.limsup (fun j => ENNReal.ofReal (finiteWeightedSum (ajBoostedWeight r₀) (Y j)))
          atTop ≤ ENNReal.ofReal (18 / 10 : ℝ) :=
  sec2_uniform_boosted_weight_bound_proof hAJ

/-- §4 Lemma (Sharp second covolume): every full discrete lattice `L ⊂ ℝ⁴` of integral squared
norms, minimum length at least `√2`, and covolume `V ≤ √5` is either an orthogonal copy of `D₄`
at `V = 2` or an isometric copy of the sum-zero integer lattice `A₄ ⊂ ℝ⁵` at `V = √5`. -/
theorem sec4_second_covolume_lemma
    (hG : InputG)
    (L : Submodule ℤ E4) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : HasIntegralSqNorms L)
    (hmin : ∀ v ∈ L, v ≠ 0 → Real.sqrt 2 ≤ ‖v‖)
    (hcov : ZLattice.covolume L ≤ Real.sqrt 5) :
    (IsOrthogonalCopyOfD4 L ∧ ZLattice.covolume L = 2) ∨
    (IsIsometricCopyOfA4 L ∧ ZLattice.covolume L = Real.sqrt 5) :=
  sec4_second_covolume_lemma_proof hG L hint hmin hcov

/-- §1 Theorem (all-rate Gaussian energy comparison): under hypothesis `(1)`,
`liminf_j E_a(Y_j) ≥ E_a(D)` for every `a > 0`. -/
theorem theorem_gaussian_lower_bound
    (hAJ : InputAJ) (hAK : InputAK) (hG : InputG) (hAH : InputAH)
    (Y : ℕ → List E4) (R : ℕ → ℝ) (h1 : SatisfiesHyp1 Y R)
    (a : ℝ) (ha : 0 < a) :
    ENNReal.ofReal (energyD4 a) ≤
      Filter.liminf (fun j => ENNReal.ofReal (finiteEnergy a (Y j))) atTop :=
  theorem_gaussian_lower_bound_proof hAJ hAK hG hAH Y R h1 a ha

/-- §1 Theorem (equality case — density convergence and vague subsequential weak limits):
under hypothesis `(1)`, if `E_a(Y_j) → E_a(D)` at some `a > 0`, then densities converge to `1/2`
and every subsequential weak limit of the uniformly recentered counting-measure laws in the vague
topology consists of translates of a fixed orthogonal image of `D₄`. -/
theorem theorem_equality_density_and_vague_limit
    (hAJ : InputAJ) (hAK : InputAK) (hG : InputG) (hAH : InputAH)
    (Y : ℕ → List E4) (R : ℕ → ℝ) (h1 : SatisfiesHyp1 Y R)
    (a : ℝ) (ha : 0 < a)
    (heq : Tendsto (fun j => finiteEnergy a (Y j)) atTop (nhds (energyD4 a))) :
    Tendsto
      (fun j => ((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)))
      atTop (nhds (1 / 2 : ℝ)) ∧
    ∀ (φ : ℕ → ℕ) (μ : Measure CountingConfig),
      StrictMono φ →
      WeaklyConverges (fun k => recenteredLaw (Y (φ k)) (R (φ k))) μ →
      SupportedOnTranslatesOfOneD4 μ :=
  theorem_equality_density_and_vague_limit_proof hAJ hAK hG hAH Y R h1 a ha heq

/-- §1 Theorem (positive mixtures): for any nonzero positive measure `ν` on `(0, ∞)` of finite
checkerboard benchmark energy, the energy lower bound, density convergence at equality, and
vague subsequential weak limit classification hold under hypothesis `(1)`. -/
theorem theorem_positive_mixture
    (hAJ : InputAJ) (hAK : InputAK) (hG : InputG) (hAH : InputAH)
    (Y : ℕ → List E4) (R : ℕ → ℝ) (h1 : SatisfiesHyp1 Y R)
    (ν : Measure ℝ) (hν : IsFiniteBenchmarkMixture ν) :
    mixtureEnergyD4 ν ≤ Filter.liminf (fun j => mixtureEnergy ν (Y j)) atTop ∧
    (Tendsto (fun j => mixtureEnergy ν (Y j)) atTop (nhds (mixtureEnergyD4 ν)) →
      Tendsto
        (fun j => ((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)))
        atTop (nhds (1 / 2 : ℝ)) ∧
      ∀ (φ : ℕ → ℕ) (μ : Measure CountingConfig),
        StrictMono φ →
        WeaklyConverges (fun k => recenteredLaw (Y (φ k)) (R (φ k))) μ →
        SupportedOnTranslatesOfOneD4 μ) :=
  theorem_positive_mixture_proof hAJ hAK hG hAH Y R h1 ν hν

/-- §1 Theorem (infinite configurations of centered density `1/2`): if `(1)` holds along a
sequence of centered balls `B_{R_j}` (`R_j → ∞`) realizing the lower limiting Gaussian energy
(at a rate `a > 0`, or for a finite-benchmark positive mixture `ν`), then the energy comparison
with `D₄` holds. -/
theorem theorem_infinite_config
    (hAJ : InputAJ) (hAK : InputAK) (hG : InputG) (hAH : InputAH)
    (X : CountingConfig) (hdens : X.HasDensity (1 / 2 : ℝ)) :
    (∀ (a : ℝ), 0 < a →
      ∀ (R : ℕ → ℝ), (∀ j, 0 < R j) → Tendsto R atTop atTop →
        Tendsto (fun j => ENNReal.ofReal (finiteEnergy a (X.toListInBall (R j))))
          atTop (nhds (X.gaussianEnergy a)) →
        (∀ L : ℝ, 0 < L →
          Tendsto
            (fun j => (exceptionalPairCount (X.toListInBall (R j)) L : ℝ) /
              (((X.toListInBall (R j)).length : ℝ) ^ 2))
            atTop (nhds 0)) →
        ENNReal.ofReal (energyD4 a) ≤ X.gaussianEnergy a) ∧
    (∀ (ν : Measure ℝ), IsFiniteBenchmarkMixture ν →
      ∀ (R : ℕ → ℝ), (∀ j, 0 < R j) → Tendsto R atTop atTop →
        Tendsto (fun j => mixtureEnergy ν (X.toListInBall (R j)))
          atTop (nhds (configMixtureEnergy ν X)) →
        (∀ L : ℝ, 0 < L →
          Tendsto
            (fun j => (exceptionalPairCount (X.toListInBall (R j)) L : ℝ) /
              (((X.toListInBall (R j)).length : ℝ) ^ 2))
            atTop (nhds 0)) →
        mixtureEnergyD4 ν ≤ configMixtureEnergy ν X) :=
  theorem_infinite_config_proof hAJ hAK hG hAH X hdens

/-- §1 Theorem (periodic equality): a periodic configuration of centered density `1/2` achieving
benchmark equality (at some `a > 0` or finite-benchmark mixture `ν`) along a sequence of centered
balls satisfying `(1)` must be congruent to `D₄`. -/
theorem theorem_periodic_equality
    (hAJ : InputAJ) (hAK : InputAK) (hG : InputG) (hAH : InputAH)
    (X : CountingConfig) (hper : X.IsPeriodic) (hdens : X.HasDensity (1 / 2 : ℝ))
    (R : ℕ → ℝ) (hRpos : ∀ j, 0 < R j) (hRtop : Tendsto R atTop atTop)
    (hJL : ∀ L : ℝ, 0 < L →
      Tendsto
        (fun j => (exceptionalPairCount (X.toListInBall (R j)) L : ℝ) /
          (((X.toListInBall (R j)).length : ℝ) ^ 2))
        atTop (nhds 0))
    (heq :
      (∃ a : ℝ, 0 < a ∧
        Tendsto (fun j => finiteEnergy a (X.toListInBall (R j))) atTop (nhds (energyD4 a))) ∨
      (∃ ν : Measure ℝ, IsFiniteBenchmarkMixture ν ∧
        Tendsto (fun j => mixtureEnergy ν (X.toListInBall (R j))) atTop (nhds (mixtureEnergyD4 ν)))) :
    X.IsRigidCopyOfD4 :=
  theorem_periodic_equality_proof hAJ hAK hG hAH X hper hdens R hRpos hRtop hJL heq

/-- §1 Corollary (bounded-energy bounded-distance pair count): at any fixed `a > 0` and `L ≥ 0`,
the number of ordered pairs of occurrences within distance `L` in a finite list `Y` is at most
`exp(a L²) N E_a(Y)` (off-diagonal) and at most `N + exp(a L²) N E_a(Y)` (including diagonal). -/
theorem corollary_bounded_energy_pair_count
    (Y : List E4) (a L : ℝ) (ha : 0 < a) (hL : 0 ≤ L) :
    let N := Y.length
    ((Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ ‖Y[p.1] - Y[p.2]‖ ≤ L).card : ℝ) ≤
      Real.exp (a * L ^ 2) * (N : ℝ) * finiteEnergy a Y ∧
    ((Finset.univ.filter fun p : Fin N × Fin N => ‖Y[p.1] - Y[p.2]‖ ≤ L).card : ℝ) ≤
      (N : ℝ) + Real.exp (a * L ^ 2) * (N : ℝ) * finiteEnergy a Y :=
  corollary_bounded_energy_pair_count_proof Y a L ha hL

/-- §1 Corollary (sin² sufficiency): if the mean of `sin²(π ‖p - y‖²)` over all ordered pairs
in `Y_j` tends to `0`, then the global near-integral failure fraction `N_j⁻² #{‖‖p-y‖²‖ > η}`
tends to `0`. -/
theorem corollary_sin_sq_suffices
    (Y : ℕ → List E4) (hN : ∀ j, (Y j).length ≠ 0)
    (hsin : Tendsto
      (fun j =>
        (1 / (((Y j).length : ℝ) ^ 2)) *
          ∑ i : Fin (Y j).length, ∑ k : Fin (Y j).length,
            (Real.sin (Real.pi * ‖(Y j)[i] - (Y j)[k]‖ ^ 2)) ^ 2)
      atTop (nhds 0)) :
    Tendsto
      (fun j => (globalNearIntFailCount (Y j) : ℝ) / (((Y j).length : ℝ) ^ 2))
      atTop (nhds 0) :=
  corollary_sin_sq_suffices_proof Y hN hsin

/-- §1 Corollary (global near-integral squared distances): replacing the second condition of `(1)`
by `N_j⁻² #{(p, y) ∈ Y_j² : ‖‖p - y‖²‖ > η} → 0` yields all assertions of the Theorem (all-rate
lower bound, equality density and vague weak limit classification, and positive mixtures). -/
theorem corollary_global_near_integral
    (hAJ : InputAJ) (hAK : InputAK) (hG : InputG) (hAH : InputAH)
    (Y : ℕ → List E4) (R : ℕ → ℝ)
    (hRpos : ∀ j, 0 < R j) (hRtop : Tendsto R atTop atTop)
    (hN : ∀ j, (Y j).length ≠ 0) (hball : ∀ j, ListInBall (Y j) (R j))
    (hdens : ENNReal.ofReal (1 / 2 : ℝ) ≤
      Filter.liminf
        (fun j => ENNReal.ofReal (((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j))))
        atTop)
    (hglob : Tendsto
      (fun j => (globalNearIntFailCount (Y j) : ℝ) / (((Y j).length : ℝ) ^ 2))
      atTop (nhds 0)) :
    (∀ a : ℝ, 0 < a →
      ENNReal.ofReal (energyD4 a) ≤
        Filter.liminf (fun j => ENNReal.ofReal (finiteEnergy a (Y j))) atTop) ∧
    (∀ a : ℝ, 0 < a →
      Tendsto (fun j => finiteEnergy a (Y j)) atTop (nhds (energyD4 a)) →
      Tendsto
        (fun j => ((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)))
        atTop (nhds (1 / 2 : ℝ)) ∧
      ∀ (φ : ℕ → ℕ) (μ : Measure CountingConfig),
        StrictMono φ →
        WeaklyConverges (fun k => recenteredLaw (Y (φ k)) (R (φ k))) μ →
        SupportedOnTranslatesOfOneD4 μ) ∧
    (∀ ν : Measure ℝ, IsFiniteBenchmarkMixture ν →
      mixtureEnergyD4 ν ≤ Filter.liminf (fun j => mixtureEnergy ν (Y j)) atTop ∧
      (Tendsto (fun j => mixtureEnergy ν (Y j)) atTop (nhds (mixtureEnergyD4 ν)) →
        Tendsto
          (fun j => ((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)))
          atTop (nhds (1 / 2 : ℝ)) ∧
        ∀ (φ : ℕ → ℕ) (μ : Measure CountingConfig),
          StrictMono φ →
          WeaklyConverges (fun k => recenteredLaw (Y (φ k)) (R (φ k))) μ →
          SupportedOnTranslatesOfOneD4 μ)) :=
  corollary_global_near_integral_proof hAJ hAK hG hAH Y R hRpos hRtop hN hball hdens hglob

/-- §1 Corollary (block-partition offset generalization): partitioning each `Y_j` into blocks
`b_j(p)` where `o(N_j)` sites see another block within radius `L` for each fixed `L > 0`, and
assuming `N_j⁻² #{‖‖p-y‖² - c_j(b_j(p), b_j(y))‖ > η} → 0` for arbitrary real block-pair offsets
`c_j`, yields all assertions of the Theorem. -/
theorem corollary_block_offsets
    (hAJ : InputAJ) (hAK : InputAK) (hG : InputG) (hAH : InputAH)
    (Y : ℕ → List E4) (R : ℕ → ℝ)
    (hRpos : ∀ j, 0 < R j) (hRtop : Tendsto R atTop atTop)
    (hN : ∀ j, (Y j).length ≠ 0) (hball : ∀ j, ListInBall (Y j) (R j))
    (hdens : ENNReal.ofReal (1 / 2 : ℝ) ≤
      Filter.liminf
        (fun j => ENNReal.ofReal (((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j))))
        atTop)
    (ι : ℕ → Type*) (b : ∀ j, Fin (Y j).length → ι j) (c : ∀ j, ι j → ι j → ℝ)
    (hbdy : ∀ L : ℝ, 0 < L →
      Tendsto
        (fun j => (blockBoundarySiteCount (Y j) (b j) L : ℝ) / ((Y j).length : ℝ))
        atTop (nhds 0))
    (hoff : Tendsto
      (fun j => (blockOffsetFailCount (Y j) (b j) (c j) : ℝ) / (((Y j).length : ℝ) ^ 2))
      atTop (nhds 0)) :
    (∀ a : ℝ, 0 < a →
      ENNReal.ofReal (energyD4 a) ≤
        Filter.liminf (fun j => ENNReal.ofReal (finiteEnergy a (Y j))) atTop) ∧
    (∀ a : ℝ, 0 < a →
      Tendsto (fun j => finiteEnergy a (Y j)) atTop (nhds (energyD4 a)) →
      Tendsto
        (fun j => ((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)))
        atTop (nhds (1 / 2 : ℝ)) ∧
      ∀ (φ : ℕ → ℕ) (μ : Measure CountingConfig),
        StrictMono φ →
        WeaklyConverges (fun k => recenteredLaw (Y (φ k)) (R (φ k))) μ →
        SupportedOnTranslatesOfOneD4 μ) ∧
    (∀ ν : Measure ℝ, IsFiniteBenchmarkMixture ν →
      mixtureEnergyD4 ν ≤ Filter.liminf (fun j => mixtureEnergy ν (Y j)) atTop ∧
      (Tendsto (fun j => mixtureEnergy ν (Y j)) atTop (nhds (mixtureEnergyD4 ν)) →
        Tendsto
          (fun j => ((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j)))
          atTop (nhds (1 / 2 : ℝ)) ∧
        ∀ (φ : ℕ → ℕ) (μ : Measure CountingConfig),
          StrictMono φ →
          WeaklyConverges (fun k => recenteredLaw (Y (φ k)) (R (φ k))) μ →
          SupportedOnTranslatesOfOneD4 μ)) :=
  corollary_block_offsets_proof hAJ hAK hG hAH Y R hRpos hRtop hN hball hdens ι b c hbdy hoff

/-- §1 Corollary (global near-integral squared distances — infinite & periodic endpoints):
replacing `(1)`'s second condition by `N_j⁻² #{‖‖p-y‖²‖ > η} → 0` also yields the infinite
centered-density energy comparison and periodic equality congruence to `D₄`. -/
theorem corollary_global_near_integral_infinite_and_periodic
    (hAJ : InputAJ) (hAK : InputAK) (hG : InputG) (hAH : InputAH)
    (X : CountingConfig) (hdens : X.HasDensity (1 / 2 : ℝ))
    (R : ℕ → ℝ) (hRpos : ∀ j, 0 < R j) (hRtop : Tendsto R atTop atTop)
    (hglob : Tendsto
      (fun j => (globalNearIntFailCount (X.toListInBall (R j)) : ℝ) /
        (((X.toListInBall (R j)).length : ℝ) ^ 2))
      atTop (nhds 0)) :
    (∀ a : ℝ, 0 < a →
      Tendsto (fun j => ENNReal.ofReal (finiteEnergy a (X.toListInBall (R j))))
        atTop (nhds (X.gaussianEnergy a)) →
      ENNReal.ofReal (energyD4 a) ≤ X.gaussianEnergy a) ∧
    (∀ ν : Measure ℝ, IsFiniteBenchmarkMixture ν →
      Tendsto (fun j => mixtureEnergy ν (X.toListInBall (R j)))
        atTop (nhds (configMixtureEnergy ν X)) →
      mixtureEnergyD4 ν ≤ configMixtureEnergy ν X) ∧
    (X.IsPeriodic →
      ((∃ a : ℝ, 0 < a ∧
          Tendsto (fun j => finiteEnergy a (X.toListInBall (R j))) atTop (nhds (energyD4 a))) ∨
       (∃ ν : Measure ℝ, IsFiniteBenchmarkMixture ν ∧
          Tendsto (fun j => mixtureEnergy ν (X.toListInBall (R j))) atTop (nhds (mixtureEnergyD4 ν)))) →
      X.IsRigidCopyOfD4) :=
  corollary_global_near_integral_infinite_and_periodic_proof hAJ hAK hG hAH X hdens R hRpos hRtop hglob

/-- §1 Corollary (block-partition offset generalization — infinite & periodic endpoints):
the block-partition offset hypothesis also yields the infinite centered-density energy comparison
and periodic equality congruence to `D₄`. -/
theorem corollary_block_offsets_infinite_and_periodic
    (hAJ : InputAJ) (hAK : InputAK) (hG : InputG) (hAH : InputAH)
    (X : CountingConfig) (hdens : X.HasDensity (1 / 2 : ℝ))
    (R : ℕ → ℝ) (hRpos : ∀ j, 0 < R j) (hRtop : Tendsto R atTop atTop)
    (ι : ℕ → Type*) (b : ∀ j, Fin (X.toListInBall (R j)).length → ι j) (c : ∀ j, ι j → ι j → ℝ)
    (hbdy : ∀ L : ℝ, 0 < L →
      Tendsto
        (fun j => (blockBoundarySiteCount (X.toListInBall (R j)) (b j) L : ℝ) /
          ((X.toListInBall (R j)).length : ℝ))
        atTop (nhds 0))
    (hoff : Tendsto
      (fun j => (blockOffsetFailCount (X.toListInBall (R j)) (b j) (c j) : ℝ) /
        (((X.toListInBall (R j)).length : ℝ) ^ 2))
      atTop (nhds 0)) :
    (∀ a : ℝ, 0 < a →
      Tendsto (fun j => ENNReal.ofReal (finiteEnergy a (X.toListInBall (R j))))
        atTop (nhds (X.gaussianEnergy a)) →
      ENNReal.ofReal (energyD4 a) ≤ X.gaussianEnergy a) ∧
    (∀ ν : Measure ℝ, IsFiniteBenchmarkMixture ν →
      Tendsto (fun j => mixtureEnergy ν (X.toListInBall (R j)))
        atTop (nhds (configMixtureEnergy ν X)) →
      mixtureEnergyD4 ν ≤ configMixtureEnergy ν X) ∧
    (X.IsPeriodic →
      ((∃ a : ℝ, 0 < a ∧
          Tendsto (fun j => finiteEnergy a (X.toListInBall (R j))) atTop (nhds (energyD4 a))) ∨
       (∃ ν : Measure ℝ, IsFiniteBenchmarkMixture ν ∧
          Tendsto (fun j => mixtureEnergy ν (X.toListInBall (R j))) atTop (nhds (mixtureEnergyD4 ν)))) →
      X.IsRigidCopyOfD4) :=
  corollary_block_offsets_infinite_and_periodic_proof hAJ hAK hG hAH X hdens R hRpos hRtop ι b c hbdy hoff

/-- §5 Example (strict distinction from zero-offset): for any `R_j → ∞` (`R_j > 0`), the explicit
dilated checkerboard truncations `Y_j = (1 + R_j⁻²) D₄ ∩ B_{R_j}` (multiplicity `1`) satisfy
hypothesis `(1)` with `J_L(Y_j) = 0` eventually for every fixed `L > 0`, while the global
zero-offset failure fraction `N_j⁻² #{‖‖p - y‖²‖ > η}` has strictly positive lower limit. -/
theorem sec5_dilation_example
    (R : ℕ → ℝ) (hRpos : ∀ j, 0 < R j) (hRtop : Tendsto R atTop atTop) :
    let Y : ℕ → List E4 := fun j => (D4DilatedConfig (R j)).toListInBall (R j)
    SatisfiesHyp1 Y R ∧
    (∀ L : ℝ, 0 < L → ∀ᶠ j in atTop, exceptionalPairCount (Y j) L = 0) ∧
    (0 : ℝ≥0∞) <
      Filter.liminf
        (fun j => ENNReal.ofReal
          ((globalNearIntFailCount (Y j) : ℝ) / (((Y j).length : ℝ) ^ 2)))
        atTop :=
  sec5_dilation_example_proof R hRpos hRtop

end LocalSqDist
