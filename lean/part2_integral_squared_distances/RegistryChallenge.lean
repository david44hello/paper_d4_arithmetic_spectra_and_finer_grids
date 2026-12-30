-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

/-!
# Independent Comparator Challenge

Self-contained comparison statements (six open theorem bodies) matching
`IntegralSquaredDist.Paper.Statements` verbatim. `RegistrySolution` imports the proved library.

## Core Definitions and Companion Inputs

Defines the four-dimensional checkerboard lattice `D4`, its dual `P4 = D4^*`,
locally finite point sets and counting configurations, centered-ball density,
ordered pair counts and Gaussian energy `E_a(X)`, periodic configurations,
rigid copies, near-integral squared distance condition `(1)`, exact unit
Fourier gap in cycle frequencies, neighbor-distance conditions, and the five
typed named companion inputs (`InputG`, `InputAH`, `InputAJ`, `InputAC`, `InputH`).
-/

namespace IntegralSquaredDist

open Filter MeasureTheory Topology
open scoped ENNReal FourierTransform RealInnerProductSpace

/-- Four-dimensional Euclidean space `ℝ⁴`. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The four-dimensional checkerboard lattice `D = D₄ = {x ∈ ℤ⁴ : ∑ xᵢ ∈ 2ℤ}`. -/
def D4 : Set E4 :=
  {x : E4 | (∀ i : Fin 4, ∃ k : ℤ, x i = (k : ℝ)) ∧ ∃ m : ℤ, (∑ i : Fin 4, x i) = 2 * (m : ℝ)}

/-- The dual checkerboard lattice `P = D* = ℤ⁴ ∪ (ℤ + 1/2)⁴`. -/
def P4 : Set E4 :=
  {x : E4 | (∀ i : Fin 4, ∃ k : ℤ, x i = (k : ℝ)) ∨
    (∀ i : Fin 4, ∃ k : ℤ, x i = (k : ℝ) + (1 / 2 : ℝ))}

/-- Rigid congruence of sets in `ℝ⁴` (translation plus orthogonal transformation). -/
def IsRigidCopy (A B : Set E4) : Prop :=
  ∃ (t : E4) (U : E4 ≃ₗᵢ[ℝ] E4), A = (fun x => t + U x) '' B

/-- Containment of a set `Y` in a rigid copy of `B`. -/
def LiesOnRigidCopy (Y B : Set E4) : Prop :=
  ∃ (t : E4) (U : E4 ≃ₗᵢ[ℝ] E4), Y ⊆ (fun x => t + U x) '' B

/-- A locally finite subset of `ℝ⁴`: every centered open ball contains finitely many points. -/
def IsLocallyFiniteSet (Y : Set E4) : Prop :=
  ∀ R : ℝ, (Y ∩ Metric.ball (0 : E4) R).Finite

/-- A locally finite counting configuration (atomic counting measure with nonnegative integer
multiplicities) in `ℝ⁴`. -/
structure CountingConfig where
  /-- Multiplicity of occurrences at each point `x ∈ ℝ⁴`. -/
  mult : E4 → ℕ
  /-- Every centered open ball contains finitely many support points. -/
  locallyFinite : ∀ R : ℝ, ({x : E4 | x ∈ Metric.ball (0 : E4) R ∧ mult x ≠ 0}).Finite

namespace CountingConfig

/-- Support set of a counting configuration. -/
def support (X : CountingConfig) : Set E4 :=
  {x : E4 | X.mult x ≠ 0}

/-- Support points inside any open ball `Metric.ball c R` are finite. -/
theorem finite_ball (X : CountingConfig) (c : E4) (R : ℝ) :
    ({x : E4 | x ∈ Metric.ball c R ∧ X.mult x ≠ 0}).Finite :=
  (X.locallyFinite (‖c‖ + R)).subset fun x hx =>
    ⟨by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : dist x c < R := Metric.mem_ball.mp hx.1
      have h2 : ‖x‖ ≤ ‖c‖ + ‖x - c‖ := by
        calc ‖x‖ = ‖c + (x - c)‖ := by rw [add_sub_cancel]
          _ ≤ ‖c‖ + ‖x - c‖ := norm_add_le c (x - c)
      rw [dist_eq_norm] at h1
      linarith, hx.2⟩

/-- Support points inside any closed ball `Metric.closedBall c R` are finite. -/
theorem finite_closedBall (X : CountingConfig) (c : E4) (R : ℝ) :
    ({x : E4 | x ∈ Metric.closedBall c R ∧ X.mult x ≠ 0}).Finite :=
  (X.finite_ball c (R + 1)).subset fun _ hx =>
    ⟨Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx.1) (lt_add_one R)), hx.2⟩

/-- Simple counting configuration associated to a locally finite subset `Y ⊆ ℝ⁴`. -/
noncomputable def ofSet (Y : Set E4) (hY : IsLocallyFiniteSet Y) : CountingConfig where
  mult x := by classical exact if x ∈ Y then 1 else 0
  locallyFinite R := (hY R).subset fun _ hx => by
    classical
    refine ⟨?_, hx.1⟩
    by_contra hnot
    exact hx.2 (ite_eq_right_iff.mpr fun h => absurd h hnot)

/-- Total number of occurrences (counted with multiplicity) in the centered ball `B_R`. -/
noncomputable def countInBall (X : CountingConfig) (R : ℝ) : ℕ :=
  ∑ x ∈ (X.locallyFinite R).toFinset, X.mult x

/-- Total number of occurrences in the open ball `Metric.ball c R`. -/
noncomputable def countInOpenBall (X : CountingConfig) (c : E4) (R : ℝ) : ℕ :=
  ∑ x ∈ (X.finite_ball c R).toFinset, X.mult x

/-- Total number of occurrences in the closed ball `Metric.closedBall c R`. -/
noncomputable def countInClosedBall (X : CountingConfig) (c : E4) (R : ℝ) : ℕ :=
  ∑ x ∈ (X.finite_closedBall c R).toFinset, X.mult x

/-- Centered-ball density `lim_{R → ∞} #(X ∩ B_R) / |B_R| = ρ`. -/
def HasDensity (X : CountingConfig) (ρ : ℝ) : Prop :=
  Tendsto (fun R : ℝ => (X.countInBall R : ℝ) / volume.real (Metric.ball (0 : E4) R))
    atTop (nhds ρ)

/-- Ordered sum of `g(x, y)` over pairs of distinct occurrences in `B_R`. -/
noncomputable def orderedPairSum (X : CountingConfig) (R : ℝ) (g : E4 → E4 → ℝ) : ℝ :=
  let S := (X.locallyFinite R).toFinset
  ∑ x ∈ S, ∑ y ∈ S,
    by classical
    exact if x = y then ((X.mult x * (X.mult x - 1) : ℕ) : ℝ) * g x x
      else ((X.mult x * X.mult y : ℕ) : ℝ) * g x y

/-- Ordered count of pairs of distinct occurrences in `B_R` at distance at most `r`. -/
noncomputable def orderedPairCountLe (X : CountingConfig) (R r : ℝ) : ℕ :=
  let S := (X.locallyFinite R).toFinset
  ∑ x ∈ S, ∑ y ∈ S,
    by classical
    exact if ‖x - y‖ ≤ r then
      (if x = y then X.mult x * (X.mult x - 1) else X.mult x * X.mult y)
    else 0

/-- Ordered count of pairs of distinct occurrences in `B_R` at exact unit distance `‖x - y‖ = 1`. -/
noncomputable def orderedUnitPairCount (X : CountingConfig) (R : ℝ) : ℕ :=
  let S := (X.locallyFinite R).toFinset
  ∑ x ∈ S, ∑ y ∈ S,
    by classical
    exact if ‖x - y‖ = 1 then X.mult x * X.mult y else 0

/-- Lower limiting Gaussian energy `E_a(X)` in `ℝ≥0∞` (avoiding real `liminf` defaults). -/
noncomputable def gaussianEnergy (a : ℝ) (X : CountingConfig) : ℝ≥0∞ :=
  Filter.liminf
    (fun R : ℝ => ENNReal.ofReal
      (X.orderedPairSum R (fun x y => Real.exp (-a * ‖x - y‖ ^ 2)) / (X.countInBall R : ℝ)))
    atTop

/-- Lower limiting ordered count of pairs per site in `B_R` through distance `r`. -/
noncomputable def lowerPairDensityLe (X : CountingConfig) (r : ℝ) : ℝ≥0∞ :=
  Filter.liminf
    (fun R : ℝ => ENNReal.ofReal ((X.orderedPairCountLe R r : ℝ) / (X.countInBall R : ℝ)))
    atTop

/-- Upper limiting ordered count of pairs per site in `B_R` through distance `r`. -/
noncomputable def upperPairDensityLe (X : CountingConfig) (r : ℝ) : ℝ≥0∞ :=
  Filter.limsup
    (fun R : ℝ => ENNReal.ofReal ((X.orderedPairCountLe R r : ℝ) / (X.countInBall R : ℝ)))
    atTop

/-- Lower limiting ordered count of unit pairs (`‖x - y‖ = 1`) per site in `B_R`. -/
noncomputable def lowerUnitPairDensity (X : CountingConfig) : ℝ≥0∞ :=
  Filter.liminf
    (fun R : ℝ => ENNReal.ofReal ((X.orderedUnitPairCount R : ℝ) / (X.countInBall R : ℝ)))
    atTop

/-- A counting configuration is a rigid copy of `D₄` (simple multiplicity `1` on a rigid copy). -/
def IsRigidCopyOfD4 (X : CountingConfig) : Prop :=
  ∃ (t : E4) (U : E4 ≃ₗᵢ[ℝ] E4),
    ∀ x : E4, X.mult x = by classical exact if x ∈ (fun v => t + U v) '' D4 then 1 else 0

/-- A periodic configuration: a finite sum of translates of one full-rank lattice in `ℝ⁴`,
represented as a finite list of shifts (repeated or equivalent shifts contribute multiplicity). -/
def IsPeriodic (X : CountingConfig) : Prop :=
  ∃ (L : Submodule ℤ E4) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L) (shifts : List E4),
    ∀ x : E4, X.mult x = by classical exact (shifts.filter (fun s => x - s ∈ L)).length

/-- Translation boundedness: uniformly bounded occurrence counts on all unit balls. -/
def IsTranslationBounded (X : CountingConfig) : Prop :=
  ∃ M : ℕ, ∀ c : E4, X.countInClosedBall c 1 ≤ M

/-- Exact unit Fourier gap in cycle frequencies: `𝓕 X = (1/2) δ₀` on the open unit ball `{|ξ| < 1}`,
expressed by pairing every Schwartz function `ψ` supported in `Metric.ball 0 1` with `X`. -/
def HasUnitFourierGap (X : CountingConfig) : Prop :=
  ∀ ψ : SchwartzMap E4 ℂ,
    tsupport (ψ : E4 → ℂ) ⊆ Metric.ball (0 : E4) 1 →
      (∑' x : E4, (X.mult x : ℂ) * (𝓕 (ψ : E4 → ℂ) x)) = ((1 / 2 : ℝ) : ℂ) * ψ 0

/-- At site `p` of `X`, requires a simple central site (`X.mult p = 1`), all other occurrences
at distance `≥ lo`, and at least `25` occurrences (including `p`) in `closedBall p hi`.
For `lo > 0`, this is equivalent to `lo ≤ d₁(p) ≤ d₂₄(p) ≤ hi`. -/
def NeighborDistBounds (X : CountingConfig) (p : E4) (lo hi : ℝ) : Prop :=
  X.mult p = 1 ∧
  (∀ q : E4, X.mult q ≠ 0 → q ≠ p → lo ≤ ‖q - p‖) ∧
  25 ≤ X.countInClosedBall p hi

/-- At site `p` of `X`, requires a simple central site (`X.mult p = 1`), all other occurrences
at squared distance `≥ 2 - e₀`, and at least `25` occurrences (including `p`) in
`closedBall p (Real.sqrt (2 + e₀))`. For `0 ≤ e₀ < 2`, this is equivalent to
`max(|d₁(p)² - 2|, |d₂₄(p)² - 2|) ≤ e₀`, i.e., `2 - e₀ ≤ d₁(p)² ≤ d₂₄(p)² ≤ 2 + e₀`. -/
def NeighborSqDistErr (X : CountingConfig) (p : E4) (e₀ : ℝ) : Prop :=
  X.mult p = 1 ∧
  (∀ q : E4, X.mult q ≠ 0 → q ≠ p → 2 - e₀ ≤ ‖q - p‖ ^ 2) ∧
  25 ≤ X.countInClosedBall p (Real.sqrt (2 + e₀))

/-- Translate a counting configuration by `t`: `(translate t X).mult x = X.mult (x - t)`. -/
def translate (t : E4) (X : CountingConfig) : CountingConfig where
  mult x := X.mult (x - t)
  locallyFinite R := by
    have hfin := X.finite_ball (-t) R
    have himg := hfin.image (fun y => y + t)
    refine himg.subset fun x hx => ?_
    refine ⟨x - t, ⟨?_, hx.2⟩, sub_add_cancel x t⟩
    rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]
    have hx' : ‖x‖ < R := by
      have h1 := Metric.mem_ball.mp hx.1
      rw [dist_zero_right] at h1
      exact h1
    simpa [sub_add_cancel] using hx'

end CountingConfig

/-- Condition `(1)` for a pair `(x, y)`: `dist(|x - y|², ℤ_{>0}) ≤ 10⁻¹⁰`. -/
def NearPosIntSqDist (x y : E4) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ |‖x - y‖ ^ 2 - (n : ℝ)| ≤ (10 : ℝ) ^ (-10 : ℤ)

/-- Condition `(1)` holds for all distinct points of a set `Y ⊆ ℝ⁴`. -/
def SatisfiesCond1Set (Y : Set E4) : Prop :=
  ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → NearPosIntSqDist p q

/-- Condition `(1)` holds between all distinct occurrences of a counting configuration `X`
inside a region `S ⊆ ℝ⁴`. -/
def SatisfiesCond1On (X : CountingConfig) (S : Set E4) : Prop :=
  (∀ x ∈ S, X.mult x ≤ 1) ∧
  (∀ x ∈ S, ∀ y ∈ S, X.mult x ≠ 0 → X.mult y ≠ 0 → x ≠ y → NearPosIntSqDist x y)

/-- `X` is obtained from `F(Y)` by moving each point `F(p)` (`p ∈ Y`) by a vector of norm `≤ ε`. -/
def MovedFrom (X : CountingConfig) (Y : Set E4) (F : E4 ≃ₜ E4) (ε : ℝ) : Prop :=
  ∃ disp : E4 → E4,
    (∀ p ∈ Y, ‖disp p‖ ≤ ε) ∧
    (∀ x : E4, {p ∈ Y | F p + disp p = x}.Finite ∧
      X.mult x = ({p ∈ Y | F p + disp p = x}).ncard)

/-- `X` is obtained by placing nonnegative integer multiplicities at sites of a grid `V` and moving
each occurrence by at most `ε`. -/
def DisplacedFromGrid (X : CountingConfig) (V : Set E4) (ε : ℝ) : Prop :=
  ∃ assign : (x : E4) → Fin (X.mult x) → E4,
    ∀ (x : E4) (i : Fin (X.mult x)), assign x i ∈ V ∧ ‖x - assign x i‖ ≤ ε

/-- `D4` is locally finite. -/
theorem D4_locallyFinite : IsLocallyFiniteSet D4 := by
  intro R
  let bound : ℤ := Int.ceil (max R 0) + 1
  let box : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-bound) bound
  let embed : (Fin 4 → ℤ) → E4 := fun k => (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i => (k i : ℝ))
  refine (box.image embed).finite_toSet.subset fun x hx => ?_
  rcases hx with ⟨⟨hint, _⟩, hball⟩
  rw [Metric.mem_ball, dist_zero_right] at hball
  choose k hk using hint
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨k, ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hxi : |(k i : ℝ)| ≤ ‖x‖ := by
      rw [← hk i]
      exact PiLp.norm_apply_le x i
    have hlt : |(k i : ℝ)| < max R 0 := lt_of_le_of_lt hxi (lt_of_lt_of_le hball (le_max_left R 0))
    have hle : (k i : ℝ) ≤ (bound : ℝ) := by
      have h1 : (k i : ℝ) ≤ max R 0 := le_of_lt (lt_of_le_of_lt (le_abs_self _) hlt)
      have h2 : max R 0 ≤ (Int.ceil (max R 0) : ℝ) := Int.le_ceil _
      push_cast [bound]
      linarith
    have hge : (-bound : ℝ) ≤ (k i : ℝ) := by
      have h1 : -(max R 0) ≤ (k i : ℝ) := by
        have := neg_abs_le (k i : ℝ)
        linarith [lt_of_le_of_lt (abs_nonneg _) hlt]
      have h2 : max R 0 ≤ (Int.ceil (max R 0) : ℝ) := Int.le_ceil _
      push_cast [bound]
      linarith
    constructor
    · exact_mod_cast hge
    · exact_mod_cast hle
  · ext i
    exact (hk i).symm

/-- Canonical counting configuration of the checkerboard lattice `D₄`. -/
noncomputable def D4Config : CountingConfig :=
  CountingConfig.ofSet D4 D4_locallyFinite

/-- Checkerboard Gaussian energy `E_a(D₄) = ∑_{0 ≠ v ∈ D₄} e^{-a‖v‖²}` as a lattice sum. -/
noncomputable def checkerboardEnergySum (a : ℝ) : ℝ≥0∞ :=
  ∑' v : {v : E4 // v ∈ D4 ∧ v ≠ 0}, ENNReal.ofReal (Real.exp (-a * ‖v.1‖ ^ 2))

/-!
## Typed Named Companion Inputs (packaged as explicit `Prop` structures)

Each structure packages the exact mathematical statement of one companion result cited in
the paper (`G §6.3`, `AH Theorem 1`, `AJ §1`, `AC Theorem 2`, `H Theorem 2`).
-/

/-- Companion input `G §6.3`: Hermite lattice minimum/covolume bounds in dimensions 2 and 3
(`c₂ = √3/2`, `c₃ = 1/√2`) and 4D `D₄` uniqueness at minimum `√2` and covolume `≤ 2`. -/
structure InputG : Prop where
  /-- 2D Hermite bound: a full lattice in `ℝ²` of minimum `≥ m > 0` has covolume `≥ (√3/2) m²`. -/
  hermite_dim2 :
    ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) [DiscreteTopology L] [IsZLattice ℝ L]
      (m : ℝ), 0 < m → (∀ v ∈ L, v ≠ 0 → m ≤ ‖v‖) →
      (Real.sqrt 3 / 2) * m ^ 2 ≤ ZLattice.covolume L
  /-- 3D Hermite bound: a full lattice in `ℝ³` of minimum `≥ m > 0` has covolume `≥ (1/√2) m³`. -/
  hermite_dim3 :
    ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))) [DiscreteTopology L] [IsZLattice ℝ L]
      (m : ℝ), 0 < m → (∀ v ∈ L, v ≠ 0 → m ≤ ‖v‖) →
      (1 / Real.sqrt 2) * m ^ 3 ≤ ZLattice.covolume L
  /-- 4D Hermite uniqueness: a full lattice in `ℝ⁴` of minimum `≥ √2` and covolume `≤ 2` is an
  orthogonal copy of `D₄`. -/
  hermite_dim4_eq :
    ∀ (L : Submodule ℤ E4) [DiscreteTopology L] [IsZLattice ℝ L],
      (∀ v ∈ L, v ≠ 0 → Real.sqrt 2 ≤ ‖v‖) →
      ZLattice.covolume L ≤ 2 →
      ∃ U : E4 ≃ₗᵢ[ℝ] E4, (L : Set E4) = U '' D4

/-- Companion input `AH Theorem 1`: all-rate Gaussian comparison and periodic congruence for
arbitrary occupations of a density-two grid whose 1st and 24th neighbor distances lie in
`[1 - ε₀, 1 + ε₀]`, with individual particle displacements of norm `≤ ε₀`. -/
structure InputAH : Prop where
  /-- Uniform tolerance `ε₀ > 0` and the all-rate Gaussian comparison + periodic congruence. -/
  exists_eps :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (V : Set E4) (hV : IsLocallyFiniteSet V) (X : CountingConfig),
        (CountingConfig.ofSet V hV).HasDensity 2 →
        (∀ v ∈ V, (CountingConfig.ofSet V hV).NeighborDistBounds v (1 - ε₀) (1 + ε₀)) →
        DisplacedFromGrid X V ε₀ →
        X.HasDensity (1 / 2) →
        (∀ a : ℝ, 0 < a → D4Config.gaussianEnergy a ≤ X.gaussianEnergy a) ∧
        (X.IsPeriodic → (∃ a : ℝ, 0 < a ∧ X.gaussianEnergy a = D4Config.gaussianEnergy a) →
          X.IsRigidCopyOfD4)

/-- Companion input `AJ §1` (without AJ's spherical upgrade): strict Gaussian energy excess
at every `a > 0` whenever the lower limiting ordered count of pairs per site through distance
`1.10` exceeds `0.90`. -/
structure InputAJ : Prop where
  strict_excess_of_close_pairs :
    ∀ (X : CountingConfig),
      X.HasDensity (1 / 2) →
      ENNReal.ofReal (90 / 100 : ℝ) < X.lowerPairDensityLe (110 / 100 : ℝ) →
      ∀ a : ℝ, 0 < a → D4Config.gaussianEnergy a < X.gaussianEnergy a

/-- Companion input `AC Theorem 2`: at an exact unit Fourier gap, the upper limiting ordered
count of pairs per site through distance `1` is at most `0.422410`. -/
structure InputAC : Prop where
  unit_pair_bound :
    ∀ (X : CountingConfig),
      X.IsTranslationBounded →
      X.HasUnitFourierGap →
      X.upperPairDensityLe 1 ≤ ENNReal.ofReal (422410 / 1000000 : ℝ)

/-- Companion input `H Theorem 2`: one regular ball forces global `D₄` congruence at an exact
unit Fourier gap. -/
structure InputH : Prop where
  one_ball_rigidity :
    ∃ e₀ r₀ : ℝ, 0 < e₀ ∧ 0 < r₀ ∧
      ∀ (X : CountingConfig),
        X.IsTranslationBounded →
        X.HasUnitFourierGap →
        (∃ c : E4, ∀ p ∈ Metric.closedBall c r₀, X.mult p ≠ 0 → X.NeighborSqDistErr p e₀) →
        X.IsRigidCopyOfD4

/-!
## Six Headline Theorems (intentionally open comparison bodies)
-/

/-- **Section 2 (Exact integrality).** If `Y ⊆ ℝ⁴` is locally finite of density `1/2` and satisfies
`dist(|p - q|², ℤ_{>0}) ≤ 10⁻¹⁰` for all distinct `p, q ∈ Y`, then every squared distance `‖p - q‖²`
between distinct points of `Y` is a positive integer. -/
theorem exact_integrality
    (Y : Set E4) (hY : IsLocallyFiniteSet Y)
    (hdens : (CountingConfig.ofSet Y hY).HasDensity (1 / 2))
    (hcond : SatisfiesCond1Set Y) :
    ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → ∃ n : ℕ, 1 ≤ n ∧ ‖p - q‖ ^ 2 = (n : ℝ) := by sorry

/-- **Section 3 (Grid or many short pairs alternative).** Under the hypotheses of Section 2 and
`InputG` (`G §6.3`), either `Y` lies on a rigid copy of `P = D*`, or the lower limiting ordered
number of unit pairs per site in `Y` strictly exceeds `1.25`. -/
theorem grid_or_many_unit_pairs
    (hG : InputG)
    (Y : Set E4) (hY : IsLocallyFiniteSet Y)
    (hdens : (CountingConfig.ofSet Y hY).HasDensity (1 / 2))
    (hcond : SatisfiesCond1Set Y) :
    LiesOnRigidCopy Y P4 ∨
      ENNReal.ofReal (5 / 4 : ℝ) < (CountingConfig.ofSet Y hY).lowerUnitPairDensity := by sorry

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
          X.IsRigidCopyOfD4) := by sorry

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
          X.IsRigidCopyOfD4) := by sorry

/-- **Section 4 (Global exact-gap rigidity).** Given `InputG` and `InputAC` (`AC Theorem 2`),
every translation-bounded counting configuration with the exact unit Fourier gap satisfying `(1)`
between all distinct occurrences in `ℝ⁴` is a rigid copy of `D₄`. -/
theorem theorem_2_global_integral
    (hG : InputG) (hAC : InputAC)
    (X : CountingConfig)
    (htb : X.IsTranslationBounded)
    (hgap : X.HasUnitFourierGap)
    (hcond : SatisfiesCond1On X Set.univ) :
    X.IsRigidCopyOfD4 := by sorry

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
        X.IsRigidCopyOfD4 := by sorry

end IntegralSquaredDist
