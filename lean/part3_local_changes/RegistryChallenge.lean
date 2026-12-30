-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

/-!
# Local changes of squared distances and Gaussian energy in dimension four: registry challenge

Self-contained definitions and formal statements of the ten main registry-compared results:
the Section 4 Sharp Second Covolume Lemma, the five parts of the Main Theorem (all-rate Gaussian
energy comparison, equality density convergence and vague weak limit classification, positive
mixtures, infinite configurations of centered density `1/2`, and periodic configurations at
equality), and the four parts of the Corollary (global near-integral squared distances and
block-partition offset generalizations, for finite lists as well as infinite and periodic
configurations).

Only Mathlib is imported. The four cited companion results (`InputG`, `InputAK`, `InputAH`,
`InputAJ`) are passed as explicit `Prop`-valued structure hypotheses with zero custom axioms;
the unrestricted four-dimensional comparison without the arithmetic hypothesis remains open.
-/

namespace LocalSqDist

open Filter MeasureTheory Topology
open scoped ENNReal RealInnerProductSpace

/-! ## Euclidean Spaces and Lattices -/

/-- Four-dimensional Euclidean space `ℝ⁴`. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Five-dimensional Euclidean space `ℝ⁵`. -/
abbrev E5 : Type := EuclideanSpace ℝ (Fin 5)

/-- The four-dimensional checkerboard lattice `D = D₄ = {x ∈ ℤ⁴ : ∑ xᵢ ∈ 2ℤ}`. -/
def D4 : Set E4 :=
  {x : E4 | (∀ i : Fin 4, ∃ k : ℤ, x i = (k : ℝ)) ∧ ∃ m : ℤ, (∑ i : Fin 4, x i) = 2 * (m : ℝ)}

/-- The dual checkerboard lattice `P = D* = ℤ⁴ ∪ (ℤ + 1/2)⁴`. -/
def P4 : Set E4 :=
  {x : E4 | (∀ i : Fin 4, ∃ k : ℤ, x i = (k : ℝ)) ∨
    (∀ i : Fin 4, ∃ k : ℤ, x i = (k : ℝ) + (1 / 2 : ℝ))}

/-- The sum-zero integer lattice `A₄ = {x ∈ ℤ⁵ : ∑ xᵢ = 0}` in five coordinates. -/
def A4Set : Set E5 :=
  {x : E5 | (∀ i : Fin 5, ∃ k : ℤ, x i = (k : ℝ)) ∧ (∑ i : Fin 5, x i) = 0}

/-- A lattice `L ⊆ ℝ⁴` has integral squared norms if `‖v‖² ∈ ℤ` for every `v ∈ L`. -/
def HasIntegralSqNorms (L : Submodule ℤ E4) : Prop :=
  ∀ v ∈ L, ∃ n : ℤ, ‖v‖ ^ 2 = (n : ℝ)

/-- A lattice `L ⊆ ℝ⁴` is an orthogonal (rigid) copy of `D₄`. -/
def IsOrthogonalCopyOfD4 (L : Submodule ℤ E4) : Prop :=
  ∃ U : E4 ≃ₗᵢ[ℝ] E4, (L : Set E4) = U '' D4

/-- A lattice `L ⊆ ℝ⁴` is an isometric (rigid) copy of the sum-zero integer lattice `A₄ ⊂ ℝ⁵`. -/
def IsIsometricCopyOfA4 (L : Submodule ℤ E4) : Prop :=
  ∃ f : E4 →ₗᵢ[ℝ] E5, f '' (L : Set E4) = A4Set

/-! ## Gaussian Kernel, Checkerboard Energy, and Finite Lists -/

/-- The Gaussian kernel `k_a(x) = exp(-a ‖x‖²)`. -/
noncomputable def gaussianKernel (a : ℝ) (x : E4) : ℝ :=
  Real.exp (-a * ‖x‖ ^ 2)

/-- Lattice theta sum `Θ_L(a) = ∑_{v ∈ L} k_a(v)`. -/
noncomputable def thetaLattice (L : Set E4) (a : ℝ) : ℝ :=
  ∑' v : L, gaussianKernel a v.1

/-- Checkerboard theta sum `Θ_D(a)`. -/
noncomputable def thetaD4 (a : ℝ) : ℝ :=
  thetaLattice D4 a

/-- Checkerboard benchmark Gaussian energy `E_a(D) = Θ_D(a) - 1`. -/
noncomputable def energyD4 (a : ℝ) : ℝ :=
  thetaD4 a - 1

/-- Gaussian energy of a finite list `Y` of points in `ℝ⁴`, counting ordered pairs of distinct
occurrences (allowing coincidences): `E_a(Y) = (1 / N) ∑_{i ≠ j} k_a(Y_i - Y_j)`. -/
noncomputable def finiteEnergy (a : ℝ) (Y : List E4) : ℝ :=
  (1 / (Y.length : ℝ)) *
    ∑ i : Fin Y.length, ∑ j : Fin Y.length,
      if i ≠ j then gaussianKernel a (Y[i]'i.isLt - Y[j]'j.isLt) else 0

/-- All entries of the finite list `Y` lie in the centered open ball `B_R`. -/
def ListInBall (Y : List E4) (R : ℝ) : Prop :=
  ∀ i : Fin Y.length, Y[i]'i.isLt ∈ Metric.ball (0 : E4) R

/-- Distance from a real number `t` to the nearest integer: `‖t‖ = |t - round t|`. -/
noncomputable def distInt (t : ℝ) : ℝ :=
  |t - (round t : ℝ)|

/-- Fixed tolerance `η = 10⁻¹⁴` in hypothesis `(1)` and the Corollary. -/
noncomputable def eta0 : ℝ := (10 : ℝ) ^ (-14 : ℤ)

/-- Local change of squared distance `L_{p,z}(y) = ‖z - y‖² - ‖p - y‖²`. -/
noncomputable def sqDistChange (p z y : E4) : ℝ :=
  ‖z - y‖ ^ 2 - ‖p - y‖ ^ 2

/-- At step bound `L`, the ordered pair `(i, k)` of occurrences in `Y` is exceptional if some
occurrence `m` within distance `L` of `Y[i]` satisfies `‖L_{Y[i], Y[m]}(Y[k])‖ > 2η`. -/
def IsExceptionalPair (Y : List E4) (L : ℝ) (i k : Fin Y.length) : Prop :=
  ∃ m : Fin Y.length, ‖Y[m]'m.isLt - Y[i]'i.isLt‖ ≤ L ∧ 2 * eta0 < distInt (sqDistChange (Y[i]'i.isLt) (Y[m]'m.isLt) (Y[k]'k.isLt))

/-- Number `J_L(Y)` of exceptional ordered pairs in `Y` at step bound `L`. -/
noncomputable def exceptionalPairCount (Y : List E4) (L : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Fin Y.length × Fin Y.length =>
    IsExceptionalPair Y L p.1 p.2).card

/-- Hypothesis `(1)` of the paper on a sequence of finite nonempty lists `Y j ⊂ B_{R j}` with
`R j → ∞`, lower limiting density `≥ 1/2`, and `J_L(Y j) / N_j² → 0` for every fixed `L > 0`. -/
def SatisfiesHyp1 (Y : ℕ → List E4) (R : ℕ → ℝ) : Prop :=
  (∀ j, 0 < R j) ∧
  Tendsto R atTop atTop ∧
  (∀ j, (Y j).length ≠ 0) ∧
  (∀ j, ListInBall (Y j) (R j)) ∧
  ENNReal.ofReal (1 / 2 : ℝ) ≤
    Filter.liminf
      (fun j => ENNReal.ofReal (((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j))))
      atTop ∧
  ∀ L : ℝ, 0 < L →
    Tendsto
      (fun j => (exceptionalPairCount (Y j) L : ℝ) / (((Y j).length : ℝ) ^ 2))
      atTop (nhds 0)

/-- Number of ordered pairs `(i, k)` in `Y` whose squared distance fails `‖‖Y[i]-Y[k]‖²‖ ≤ η`. -/
noncomputable def globalNearIntFailCount (Y : List E4) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Fin Y.length × Fin Y.length =>
    eta0 < distInt (‖Y[p.1]'p.1.isLt - Y[p.2]'p.2.isLt‖ ^ 2)).card

/-- Number of ordered pairs `(i, k)` in `Y` failing the block-offset test
`‖‖Y[i]-Y[k]‖² - c(b i, b k)‖ ≤ η`. -/
noncomputable def blockOffsetFailCount {ι : Type*} (Y : List E4)
    (b : Fin Y.length → ι) (c : ι → ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Fin Y.length × Fin Y.length =>
    eta0 < distInt (‖Y[p.1]'p.1.isLt - Y[p.2]'p.2.isLt‖ ^ 2 - c (b p.1) (b p.2))).card

/-- Number of occurrences `i` in `Y` that see an occurrence of another block within distance `L`. -/
noncomputable def blockBoundarySiteCount {ι : Type*} (Y : List E4)
    (b : Fin Y.length → ι) (L : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin Y.length =>
    ∃ m : Fin Y.length, ‖Y[m]'m.isLt - Y[i]'i.isLt‖ ≤ L ∧ b m ≠ b i).card

/-! ## Locally Finite Counting Measures and the Vague Topology -/

/-- Locally finite counting measure (atomic measure with nonnegative integer multiplicities)
on `ℝ⁴`. -/
structure CountingConfig where
  /-- Multiplicity of occurrences at each point `x ∈ ℝ⁴`. -/
  mult : E4 → ℕ
  /-- Every centered open ball contains finitely many support points. -/
  locallyFinite : ∀ R : ℝ, ({x : E4 | x ∈ Metric.ball (0 : E4) R ∧ mult x ≠ 0}).Finite

namespace CountingConfig

/-- Pairing a counting measure `X` with a test function `f : E4 → ℝ`: `∫ f dX = ∑' x, mult(x) f(x)`. -/
noncomputable def pairTest (X : CountingConfig) (f : E4 → ℝ) : ℝ :=
  ∑' x : E4, (X.mult x : ℝ) * f x

/-- Total count (with multiplicity) in the centered open ball `B_R`. -/
noncomputable def countInBall (X : CountingConfig) (R : ℝ) : ℕ :=
  ∑ x ∈ (X.locallyFinite R).toFinset, X.mult x

/-- Extract the occurrences of `X` in `B_R` as a finite list (with multiplicities). -/
noncomputable def toListInBall (X : CountingConfig) (R : ℝ) : List E4 :=
  (X.locallyFinite R).toFinset.toList.flatMap fun x => List.replicate (X.mult x) x

/-- Centered-ball density `lim_{R → ∞} #(X ∩ B_R) / |B_R| = ρ`. -/
def HasDensity (X : CountingConfig) (ρ : ℝ) : Prop :=
  Tendsto (fun R : ℝ => (X.countInBall R : ℝ) / volume.real (Metric.ball (0 : E4) R))
    atTop (nhds ρ)

/-- Lower limiting Gaussian energy `E_a(X)` of an infinite counting configuration in `ℝ≥0∞`. -/
noncomputable def gaussianEnergy (a : ℝ) (X : CountingConfig) : ℝ≥0∞ :=
  Filter.liminf
    (fun R : ℝ => ENNReal.ofReal (finiteEnergy a (X.toListInBall R)))
    atTop

/-- `X` is a translate of the simple counting measure on `U '' D₄` (multiplicity `1`, no coincidences). -/
def IsTranslateOfOrientedD4 (U : E4 ≃ₗᵢ[ℝ] E4) (X : CountingConfig) : Prop :=
  ∃ t : E4, ∀ x : E4, X.mult x = by classical exact if x ∈ (fun v => t + U v) '' D4 then 1 else 0

/-- `X` is a rigid copy (congruent to) `D₄` with multiplicity `1`. -/
def IsRigidCopyOfD4 (X : CountingConfig) : Prop :=
  ∃ U : E4 ≃ₗᵢ[ℝ] E4, X.IsTranslateOfOrientedD4 U

/-- A periodic configuration: a finite list of translates of a full-rank lattice in `ℝ⁴`. -/
def IsPeriodic (X : CountingConfig) : Prop :=
  ∃ (L : Submodule ℤ E4) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L) (shifts : List E4),
    ∀ x : E4, X.mult x = by classical exact (shifts.filter (fun s => x - s ∈ L)).length

end CountingConfig

/-- Continuous compactly supported real-valued test functions on `ℝ⁴`. -/
abbrev CcE4 : Type := { f : E4 → ℝ // Continuous f ∧ HasCompactSupport f }

/-- The vague topology on locally finite counting measures: the coarsest topology making
`X ↦ ∫ f dX` continuous for every `f ∈ C_c(ℝ⁴)`. -/
noncomputable instance instTopologicalSpaceCountingConfig : TopologicalSpace CountingConfig :=
  TopologicalSpace.induced (fun X : CountingConfig => fun f : CcE4 => X.pairTest f.1)
    Pi.topologicalSpace

/-- Borel measurable space on `CountingConfig` generated by the vague topology. -/
noncomputable instance instMeasurableSpaceCountingConfig : MeasurableSpace CountingConfig :=
  borel CountingConfig

instance instBorelSpaceCountingConfig : BorelSpace CountingConfig := ⟨rfl⟩

/-- Convert a finite list `Y` translated by `-u` into a locally finite counting measure. -/
noncomputable def shiftListToConfig (Y : List E4) (u : E4) : CountingConfig where
  mult x := by classical exact (Y.filter (fun y => decide (y - u = x))).length
  locallyFinite R := by
    classical
    refine (Y.map (fun y => y - u)).toFinset.finite_toSet.subset fun x hx => ?_
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    have hne : (Y.filter (fun y => decide (y - u = x))) ≠ [] := by
      intro hemp
      exact hx.2 (by simp [hemp])
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filter, decide_eq_true_eq] at hy
    exact ⟨y, hy.1, hy.2⟩

/-- Uniform probability measure on the centered open ball `B_R ⊂ ℝ⁴`. -/
noncomputable def uniformBallMeasure (R : ℝ) : Measure E4 :=
  (volume (Metric.ball (0 : E4) R))⁻¹ • volume.restrict (Metric.ball (0 : E4) R)

/-- Law of the finite list `Y` translated by `-U`, where `U` is uniform on `B_R`. -/
noncomputable def recenteredLaw (Y : List E4) (R : ℝ) : Measure CountingConfig :=
  (uniformBallMeasure R).map (shiftListToConfig Y)

/-- Weak convergence of probability measures `μ_k ⇒ μ` in the vague topology of counting measures. -/
def WeaklyConverges (μs : ℕ → Measure CountingConfig) (μ : Measure CountingConfig) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ k, IsProbabilityMeasure (μs k)) ∧
  ∀ Φ : BoundedContinuousFunction CountingConfig ℝ,
    Tendsto (fun k => ∫ X, Φ X ∂(μs k)) atTop (nhds (∫ X, Φ X ∂μ))

/-- A probability law `μ` on counting measures consists of translates of a fixed orthogonal image
of `D₄`. -/
def SupportedOnTranslatesOfOneD4 (μ : Measure CountingConfig) : Prop :=
  ∃ U : E4 ≃ₗᵢ[ℝ] E4, ∀ᵐ X ∂μ, X.IsTranslateOfOrientedD4 U

/-! ## Positive Mixtures Over Gaussian Parameters -/

/-- A nonzero positive measure `ν` on `(0, ∞)` of finite checkerboard benchmark energy. -/
def IsFiniteBenchmarkMixture (ν : Measure ℝ) : Prop :=
  ν (Set.Iic 0) = 0 ∧
  ν (Set.Ioi 0) ≠ 0 ∧
  (∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (energyD4 a) ∂ν) < ⊤

/-- Mixture Gaussian energy `∫_{(0,∞)} E_a(Y) dν(a)` of a finite list `Y`. -/
noncomputable def mixtureEnergy (ν : Measure ℝ) (Y : List E4) : ℝ≥0∞ :=
  ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (finiteEnergy a Y) ∂ν

/-- Benchmark mixture Gaussian energy `∫_{(0,∞)} E_a(D) dν(a)`. -/
noncomputable def mixtureEnergyD4 (ν : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (energyD4 a) ∂ν

/-- Lower limiting mixture energy of an infinite counting configuration `X`. -/
noncomputable def configMixtureEnergy (ν : Measure ℝ) (X : CountingConfig) : ℝ≥0∞ :=
  Filter.liminf (fun R : ℝ => mixtureEnergy ν (X.toListInBall R)) atTop

/-! ## Reproducible Rational Data from companion paper AJ §§4,6 -/

/-- Rational lower endpoint `p = 3.14159 < π` used in `companion paper AJ §4`. -/
def ajPiLo : ℚ := 314159 / 100000

/-- Rational upper endpoint `p' = 3.14160 > π` used in `companion paper AJ §4`. -/
def ajPiHi : ℚ := 314160 / 100000

/-- Degree-35 exponential lower Taylor sum `S(x) = ∑_{k=0}^{35} x^k / k!` from `companion paper AJ §4`. -/
def ajS (x : ℚ) : ℚ :=
  ∑ k ∈ Finset.range 36, x ^ k / (Nat.factorial k : ℚ)

/-- Shell counts `(c₁, …, c₈) = (24, 24, 96, 24, 144, 96, 192, 24)` of `D*` from `companion paper AJ §4`. -/
def ajShellCounts : List ℕ := [24, 24, 96, 24, 144, 96, 192, 24]

/-- Rational upper bound `C_+(t)` for `e^t H(t)` from `companion paper AJ §4`. -/
def ajCPlus (t : ℚ) : ℚ :=
  let q := (1 : ℚ) / ajS t
  (∑ j ∈ Finset.range 8, (ajShellCounts.getD j 0 : ℚ) * q ^ j) +
    (2 * 625 * 81 : ℚ) * q ^ 8

/-- One data row from `companion paper AJ §6`: interval `[l, h]` (`h = 0` denotes `∞`), scale flag
(`true` for moving scale `B = T`, `false` for fixed scale `B = 4`), Laguerre coefficients `p_i`,
and integer `A`. -/
structure AJDataRow where
  l : ℚ
  h : ℚ
  isMoving : Bool
  coeffs : List ℤ
  A : ℤ

/-- Dual value `P*(0) = ∑ (-1)^i (i + 1) p_i` at zero (`§2`). -/
def AJDataRow.PStar0 (row : AJDataRow) : ℚ :=
  ((List.range row.coeffs.length).foldl
    (fun acc i =>
      let sgn : ℤ := if i % 2 = 0 then 1 else -1
      acc + sgn * ((i + 1 : ℕ) : ℤ) * row.coeffs.getD i 0) (0 : ℤ) : ℚ)

/-- Upper bound `V` in `companion paper AJ §4 (9)` for a moving-scale subinterval `[α, β]`. -/
def AJDataRow.movingV (row : AJDataRow) (α β : ℚ) : ℚ :=
  let t := 2 * ajPiLo ^ 2 / β
  (row.A : ℚ) * (1 + ajCPlus t / ajS t) +
    (row.PStar0 - (row.A : ℚ)) * α ^ 2 / (2 * ajPiHi ^ 2)

/-- Upper bound `V` in `companion paper AJ §4 (9)` for a fixed-scale row (`B = 4`). -/
def AJDataRow.fixedV (row : AJDataRow) : ℚ :=
  (1 / 2 : ℚ) * (4 / ajPiLo) ^ 2 * (row.PStar0 + (242 / 10 : ℚ) * (row.A : ℚ) / ajS 4)

/-- The 17 rows of rational certificate data from `companion paper AJ §6`. -/
def ajDataRows : List AJDataRow :=
  [ { l := 23/10, h := 265/100, isMoving := true,
      coeffs := [640463623691962752, 7287593357028610, -2876363439928822, 805982252752124,
        -7529100567230, -175625901821671, 131554227042083, -55237933398598, 8486125403330,
        5815584090083, -4994736385873, 806500539853, 1016895153336, -864727497105],
      A := 657529149424905600 },
    { l := 265/100, h := 31/10, isMoving := true,
      coeffs := [359454034683881216, 9853874994507078, -3062252470196142, 417013295727439,
        271080994270502, -242822800864573, 90760730173432, -4282179378337, -15041339499390,
        7052224728523, 1258485460625, -3423574515067, 1984893365250, -497083171531],
      A := 386412797538489536 },
    { l := 31/10, h := 37/10, isMoving := true,
      coeffs := [238310205509668128, 14801201415273982, -3004055642077514, -365150595434513,
        524786261660180, -138620536187769, -39345725042433, 34735953785586, -752033417183,
        -9166275367082, 2907432808051, 1143608216345, -1118603823585, -445958926644],
      A := 289923538543010048 },
    { l := 37/10, h := 435/100, isMoving := true,
      coeffs := [147411912085678368, 16412656815728752, -1485663686467225, -1038942308202519,
        336767018556603, 85159876431691, -65809834615043, -10327239659356, 16948565955856,
        -720088207961, -4187356506338, 522535419095, 1364315579212, -699631022216],
      A := 224330919341504736 },
    { l := 435/100, h := 5, isMoving := true,
      coeffs := [97083548964262976, 15898352132004160, 105438454248811, -1152823030917831,
        -46805059009097, 148462245576294, 10823970009245, -31574242906946, -4101080076503,
        6495756362510, 1260095427343, -1937208707344, -560701360227, -43717417710],
      A := 199749227794159808 },
    { l := 5, h := 58/10, isMoving := false,
      coeffs := [65922706886151264, 4078292646039222, -1880137331927720, -630917041178056,
        279448778163735, 62134542592960, -51752682830574, -9429235391141, 13086794857285,
        554108366652, -3646930246701, 28052539289, 1308260602035, -269374267801, -411460798068,
        127111694919, 131201793190, -80342829709],
      A := 66532658144689464 },
    { l := 58/10, h := 69/10, isMoving := false,
      coeffs := [58964414969319176, 2471328725288846, -2033908132569556, -574187795296736,
        319786519581750, 53192544643647, -59448957426294, -7547226173321, 14878923927792,
        -121393482322, -4111598734941, 246972222234, 1457133409753, -373311088862, -453303844467,
        164399806824, 141525913048, -93798029207],
      A := 47557645317610792 },
    { l := 69/10, h := 84/10, isMoving := false,
      coeffs := [54096538549298360, 1344879425119438, -2142209441853460, -535401235814230,
        349284807801033, 46644574481511, -65074735048847, -6122952878197, 16185207725597,
        -640954516554, -4449005361998, 416198337385, 1564925827557, -453259952139, -483400639546,
        192908899318, 148926159743, -104070028449],
      A := 34208343978024040 },
    { l := 84/10, h := 105/10, isMoving := false,
      coeffs := [50606814762957880, 537352195565600, -2219855299841156, -507611253563773,
        370352213497580, 41983083187922, -69105810163981, -5129147543443, 17131014982408,
        -1006450313204, -4694670041062, 535413520828, 1643633160543, -510182999669, -505520438758,
        213205475623, 154531261295, -111548085358],
      A := 24649616305715224 },
    { l := 105/10, h := 14, isMoving := false,
      coeffs := [48304322656235800, -57453218584831, -2307059212921829, -501894033394280,
        390829568240986, 41100171767928, -73107918824340, -4972434111045, 18113605306625,
        -1143001863428, -4969636894586, 575458512467, 1748259935314, -543722870315, -538913958433,
        227200154539, 164759088058, -118798356173],
      A := 17553222527984562 },
    { l := 14, h := 20, isMoving := false,
      coeffs := [46870627938165432, -507519696248246, -2407300904394220, -514862852125926,
        412396674406779, 43239555703757, -77354332789667, -5444159377069, 19174418962362,
        -1120177737696, -5280226359393, 559394479567, 1878530445346, -561727889327, -582948194170,
        237296199163, 179248065104, -126461232839],
      A := 12000390616299588 },
    { l := 20, h := 34, isMoving := false,
      coeffs := [45665786228467024, -886667534738653, -2492147823893750, -526030144896722,
        430213096695827, 45230290914832, -80862269176282, -5900922752666, 20051730635656,
        -1078029141052, -5537923754360, 535587868883, 1989298768258, -573666908607, -620691327054,
        244948549996, 191622178878, -132671822201],
      A := 7404366099882177 },
    { l := 34, h := 70, isMoving := false,
      coeffs := [44676321704580104, -1175741443162908, -2548932991444722, -530623433989259,
        442414546033762, 46100800744337, -83249836909747, -6108288760752, 20644982701356,
        -1078988452456, -5710327137566, 530231631302, 2061164684864, -584699035235, -644923407721,
        250828647176, 199571077140, -136971101889],
      A := 3848251941339719 },
    { l := 70, h := 120, isMoving := false,
      coeffs := [44318689523678720, -1311409299950476, -2587498038385747, -538802995206752,
        449946092899014, 47596841958223, -84728449125530, -6451087206698, 21025201664446,
        -1025346191296, -5825965141221, 510131035185, 2110599124275, -585349444098, -662315669858,
        252399057346, 205916301280, -139698411394],
      A := 1955601211900708 },
    { l := 120, h := 200, isMoving := false,
      coeffs := [44117036295426024, -1375140399663442, -2601895568519055, -540733655870936,
        452819764838118, 47991393759447, -85292982418064, -6548064532851, 21168816346441,
        -1011891478312, -5868624525967, 504328156436, 2128703041764, -586339856622, -668586533596,
        253269101628, 208117160353, -140718445992],
      A := 1140577051652154 },
    { l := 200, h := 600, isMoving := false,
      coeffs := [43807825488692864, -1432037664274518, -2600390264703637, -535128183985660,
        453068616712827, 47077064042998, -85335275898385, -6356965391959, 21173005880860,
        -1062352318038, -5865786252921, 521587988311, 2124582285760, -592041292322, -666503612802,
        254977056182, 207073205680, -140785138488],
      A := 544145395012897 },
    { l := 600, h := 0, isMoving := false,
      coeffs := [43581211864382856, -1473919442774338, -2599388467939384, -531065171280649,
        453272858705330, 46411829862630, -85369215375822, -6216980062099, 21176062267768,
        -1099458493148, -5863786971266, 534167783407, 2121675429728, -596160756115, -665044060597,
        256199291975, 206348514709, -140841955684],
      A := 103777173375946 } ]

/-- The 18 rational pieces of `§2`: each moving row on its full interval except `[4.35, 5]`
split at `4.675`, plus all 12 fixed-scale rows. Each entry pairs the row index in `ajDataRows`
with `(α, β)` (for moving rows; ignored for fixed rows). -/
def ajExtraCheckPieces : List (ℕ × ℚ × ℚ) :=
  [ (0, 23/10, 265/100),
    (1, 265/100, 31/10),
    (2, 31/10, 37/10),
    (3, 37/10, 435/100),
    (4, 435/100, 4675/1000),
    (4, 4675/1000, 5),
    (5, 5, 58/10), (6, 58/10, 69/10), (7, 69/10, 84/10), (8, 84/10, 105/10),
    (9, 105/10, 14), (10, 14, 20), (11, 20, 34), (12, 34, 70),
    (13, 70, 120), (14, 120, 200), (15, 200, 600), (16, 600, 0) ]

/-- Rational upper bound `V` evaluated on one piece of `ajExtraCheckPieces`. -/
def pieceV (row : AJDataRow) (α β : ℚ) : ℚ :=
  if row.isMoving then row.movingV α β else row.fixedV

/-- Pair weight from `companion paper AJ §1` (weight `8` through `0.85`, weight `2` on `(0.85, 1.10]`). -/
noncomputable def ajBaseWeight (r : ℝ) : ℝ :=
  if r ≤ 85 / 100 then 8 else if r ≤ 110 / 100 then 2 else 0

/-- Generalized Laguerre polynomial `L_j^1(x) = ∑_{k=0}^j (-1)^k C(j+1, k+1) x^k / k!`
from `companion paper AJ §3`. -/
noncomputable def laguerreL1 (j : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (j + 1),
    ((-1 : ℝ) ^ k) * ((Nat.choose (j + 1) (k + 1) : ℕ) : ℝ) * x ^ k / (Nat.factorial k : ℝ)

/-- Laguerre polynomial combination `P(x) = ∑_j p_j L_j^1(x)` from `companion paper AJ §3`. -/
noncomputable def ajLaguerrePoly (coeffs : List ℤ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range coeffs.length, (coeffs.getD j 0 : ℝ) * laguerreL1 j x

/-- Radial Schwartz profile `f(r) = exp(-π² r² / B) P(2 π² r² / B)` from `companion paper AJ §3`. -/
noncomputable def ajProfile (row : AJDataRow) (B r : ℝ) : ℝ :=
  Real.exp (-Real.pi ^ 2 * r ^ 2 / B) * ajLaguerrePoly row.coeffs (2 * Real.pi ^ 2 * r ^ 2 / B)

/-- Two-cutoff open-interval weight `w(r) = w₀` for `r < r₀`, `w₁` for `r₀ ≤ r < r₁`, else `0`. -/
noncomputable def twoStepOpenWeight (w₀ r₀ w₁ r₁ r : ℝ) : ℝ :=
  if r < r₀ then w₀ else if r < r₁ then w₁ else 0

/-- Mean pair weight of a finite list `Y` under weight function `w : ℝ → ℝ`. -/
noncomputable def finiteWeightedSum (w : ℝ → ℝ) (Y : List E4) : ℝ :=
  (1 / (Y.length : ℝ)) *
    ∑ i : Fin Y.length, ∑ j : Fin Y.length,
      if i ≠ j then w ‖Y[i]'i.isLt - Y[j]'j.isLt‖ else 0

/-! ## Root-System Table (`companion paper AK §3`) and Dual-Grid Tetrahedra (`companion paper AH §§2–3`) -/

/-- One row `(k, m, V_*)` of the ten-row covolume lower-bound table in `companion paper AK §3`. -/
structure AKTableRow where
  k : ℕ
  m : ℕ
  Vstar : ℝ

/-- The ten-row root-system table of `companion paper AK §3` (`A_1`, `A_1^2`, `A_2`, `A_1^3`, `A_2 A_1`,
`A_3`, `A_2 A_1^2`, `A_2^2`, `A_3 A_1`, `A_4`). -/
noncomputable def akTable : List AKTableRow :=
  [ ⟨2, 1, (7 / 4 : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt 2⟩,
    ⟨2, 2, 3 * Real.sqrt 3 / 4⟩,
    ⟨3, 1, 9 / 8⟩,
    ⟨2, 3, Real.sqrt 5 / 2⟩,
    ⟨3, 1, Real.sqrt 15 / 4⟩,
    ⟨4, 1, Real.sqrt 10 / 4⟩,
    ⟨3, 1, Real.sqrt 3 / 2⟩,
    ⟨3, 2, 3 / 4⟩,
    ⟨4, 1, 1 / Real.sqrt 2⟩,
    ⟨5, 1, Real.sqrt 5 / 4⟩ ]

/-- Signed coordinate permutation on `ℝ⁴` (`4! · 2⁴ = 384` elements). -/
abbrev SignedPerm4 : Type := Equiv.Perm (Fin 4) × (Fin 4 → Bool)

/-- Action of a signed coordinate permutation on `E4`. -/
noncomputable def applySignedPerm4 (g : SignedPerm4) (x : E4) : E4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm fun i =>
    (if g.2 i then (1 : ℝ) else -1) * x (g.1 i)

/-- The half-vector `h = (1/2, 1/2, 1/2, 1/2)` in `P₄ = D₄*`. -/
noncomputable def halfVec : E4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm fun _ => (1 / 2 : ℝ)

/-- Standard basis vector `eᵢ` in `E4`. -/
noncomputable def stdBasis4 (i : Fin 4) : E4 :=
  EuclideanSpace.single i (1 : ℝ)

/-- The four coset representatives `H = {0, e₀, h, h - e₁}` of `P₄ / D₄` from `companion paper AH §3`,
forming a regular unit tetrahedron. -/
noncomputable def tetraH : Fin 4 → E4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => stdBasis4 0
  | ⟨2, _⟩ => halfVec
  | ⟨3, _⟩ => halfVec - stdBasis4 1

/-- Translated dual theta function `Q_a(ξ) = ∑_{x ∈ P₄} exp(-a‖x‖²) exp(2π i ⟨x, ξ⟩)`
from `companion paper AH §2`. -/
noncomputable def thetaDualQ (a : ℝ) (ξ : E4) : ℂ :=
  ∑' x : P4, ((gaussianKernel a x.1 : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ((inner ℝ x.1 ξ : ℝ) : ℂ))

/-! ## Four Typed Named Companion Inputs (Zero Custom Axioms) -/

/-- Companion input `companion paper G §6.3`: lattice minimum/covolume bounds in dimensions 2, 3, 4
(`√3/2`, `1/√2`, `1/2`) and dimension-4 equality classification (`D₄`). -/
structure InputG : Prop where
  hermite_dim2 :
    ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) [DiscreteTopology L] [IsZLattice ℝ L]
      (m : ℝ), 0 < m → (∀ v ∈ L, v ≠ 0 → m ≤ ‖v‖) →
      (Real.sqrt 3 / 2) * m ^ 2 ≤ ZLattice.covolume L
  hermite_dim3 :
    ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))) [DiscreteTopology L] [IsZLattice ℝ L]
      (m : ℝ), 0 < m → (∀ v ∈ L, v ≠ 0 → m ≤ ‖v‖) →
      (1 / Real.sqrt 2) * m ^ 3 ≤ ZLattice.covolume L
  hermite_dim4 :
    ∀ (L : Submodule ℤ E4) [DiscreteTopology L] [IsZLattice ℝ L]
      (m : ℝ), 0 < m → (∀ v ∈ L, v ≠ 0 → m ≤ ‖v‖) →
      (1 / 2 : ℝ) * m ^ 4 ≤ ZLattice.covolume L
  hermite_dim4_eq :
    ∀ (L : Submodule ℤ E4) [DiscreteTopology L] [IsZLattice ℝ L],
      (∀ v ∈ L, v ≠ 0 → Real.sqrt 2 ≤ ‖v‖) →
      ZLattice.covolume L ≤ 2 →
      IsOrthogonalCopyOfD4 L

/-- Companion input `companion paper AK §3`: classification of full 4D lattices with integral squared norms
containing a unit vector — either contained in an orthogonal copy of `P₄`, or matching one of
the ten rows `(k, m, V_*)` of `akTable` with `m` unit simplices of size `k` whose directed
nonzero differences are pairwise distinct unit vectors of `L`. -/
structure InputAK : Prop where
  unit_vector_classification :
    ∀ (L : Submodule ℤ E4) [DiscreteTopology L] [IsZLattice ℝ L],
      HasIntegralSqNorms L →
      (∃ u ∈ L, ‖u‖ = 1) →
      (∃ U : E4 ≃ₗᵢ[ℝ] E4, (L : Set E4) ⊆ U '' P4) ∨
      (∃ row ∈ akTable,
        row.Vstar ≤ ZLattice.covolume L ∧
        ∃ s : Fin row.m → Fin row.k → E4,
          (∀ r i, s r i ∈ L) ∧
          (∀ r i j, i ≠ j → ‖s r i - s r j‖ = 1) ∧
          (∀ r₁ i₁ j₁ r₂ i₂ j₂, i₁ ≠ j₁ → i₂ ≠ j₂ →
            s r₁ i₁ - s r₁ j₁ = s r₂ i₂ - s r₂ j₂ →
            r₁ = r₂ ∧ i₁ = i₂ ∧ j₁ = j₂))

/-- Companion input `companion paper AH §§2–3`: quadratic translated theta estimate `(1)` and the four
representatives `tetraH` (and signed coordinate permutations). -/
structure InputAH : Prop where
  quadratic_theta_bound :
    ∀ a : ℝ, 0 < a →
      ∃ m₀ δ : ℝ, 0 < m₀ ∧ 0 < δ ∧
        m₀ < (thetaDualQ a 0).re ∧
        (1 / 4 : ℝ) * (thetaDualQ a 0).re + (3 / 4 : ℝ) * m₀ = thetaD4 a ∧
        ∀ ξ : E4,
          m₀ + δ * ∑ g : SignedPerm4,
              ‖∑ i : Fin 4, Complex.exp (2 * Real.pi * Complex.I *
                ((inner ℝ (applySignedPerm4 g (tetraH i)) ξ : ℝ) : ℂ))‖ ^ 2
            ≤ (thetaDualQ a ξ).re

/-- Companion input `companion paper AJ §§1–4 & data`: simultaneous close-pair bound and quadratic-form
test criteria from companion paper AJ. -/
structure InputAJ : Prop where
  /-- `AJ §1 Theorem (2)`: six-distance upper limiting weight bound `≤ 1.8` (weight `8` through
  `0.85`, `2` through `1.10`). -/
  base_weight_bound :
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
      Filter.limsup (fun j => ENNReal.ofReal (finiteWeightedSum ajBaseWeight (Y j))) atTop ≤
        ENNReal.ofReal (18 / 10 : ℝ)
  /-- `AJ §§2–3 (3)–(5)`: in the steep range (`T = π²/a ≤ 2.3`), any two-cutoff open weight
  passing the Gaussian strict test gives upper limiting mean weight `≤ 1.8` along every
  competitive sequence at rate `a`. -/
  steep_test_criterion :
    ∀ (a w₀ r₀ w₁ r₁ : ℝ),
      0 < a → Real.pi ^ 2 / a ≤ 23 / 10 →
      0 < r₀ → r₀ < r₁ → r₁ ≤ 125 / 100 →
      0 < w₁ → w₁ ≤ w₀ →
      1 + (242 / 10 : ℝ) * Real.exp (-2 * a) <
        1 + (18 / 10 : ℝ) * min (Real.exp (-a * r₀ ^ 2) / w₀) (Real.exp (-a * r₁ ^ 2) / w₁) →
      ∀ (Y : ℕ → List E4) (R : ℕ → ℝ),
        (∀ j, 0 < R j) → Tendsto R atTop atTop →
        (∀ j, (Y j).length ≠ 0) → (∀ j, ListInBall (Y j) (R j)) →
        ENNReal.ofReal (1 / 2 : ℝ) ≤
          Filter.liminf
            (fun j => ENNReal.ofReal (((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j))))
            atTop →
        Filter.limsup (fun j => ENNReal.ofReal (finiteEnergy a (Y j))) atTop ≤
          ENNReal.ofReal (energyD4 a) →
        Filter.limsup
          (fun j => ENNReal.ofReal (finiteWeightedSum (twoStepOpenWeight w₀ r₀ w₁ r₁) (Y j)))
          atTop ≤ ENNReal.ofReal (18 / 10 : ℝ)
  /-- `AJ §3 (5)`: steep-range Gaussian profile satisfies AJ's 4th row (`w = 2, r = 1.10`). -/
  steep_row4_passes :
    ∀ a : ℝ, 0 < a → Real.pi ^ 2 / a ≤ 23 / 10 →
      1 + (242 / 10 : ℝ) * Real.exp (-2 * a) <
        1 + (9 / 10 : ℝ) * Real.exp (-a * (110 / 100 : ℝ) ^ 2)
  /-- `AJ §§2–4 (3)–(4), (6)–(9)`: AJ's actual-parameter right-hand side `rhs row a` satisfies
  the interval upper bound `rhs row a ≤ pieceV row α β`, AJ's verified 4th row, and AJ's
  quadratic-form weight criterion. -/
  poly_profile_rhs :
    ∃ rhs : AJDataRow → ℝ → ℝ,
      (∀ (a : ℝ) (piece : ℕ × ℚ × ℚ),
        0 < a → piece ∈ ajExtraCheckPieces →
        (piece.2.1 : ℝ) ≤ Real.pi ^ 2 / a →
        (piece.2.2 = 0 ∨ Real.pi ^ 2 / a ≤ (piece.2.2 : ℝ)) →
        match ajDataRows[piece.1]? with
        | some row =>
          let B : ℝ := if row.isMoving then Real.pi ^ 2 / a else 4
          rhs row a ≤ (pieceV row piece.2.1 piece.2.2 : ℝ) ∧
          0 < ajProfile row B (110 / 100) ∧
          rhs row a < ajProfile row B 0 + (9 / 10 : ℝ) * ajProfile row B (110 / 100)
        | none => False) ∧
      (∀ (a : ℝ) (piece : ℕ × ℚ × ℚ) (w₀ r₀ w₁ r₁ : ℝ),
        0 < a → piece ∈ ajExtraCheckPieces →
        (piece.2.1 : ℝ) ≤ Real.pi ^ 2 / a →
        (piece.2.2 = 0 ∨ Real.pi ^ 2 / a ≤ (piece.2.2 : ℝ)) →
        0 < r₀ → r₀ < r₁ → r₁ ≤ 125 / 100 →
        0 < w₁ → w₁ ≤ w₀ →
        match ajDataRows[piece.1]? with
        | some row =>
          let B : ℝ := if row.isMoving then Real.pi ^ 2 / a else 4
          0 < ajProfile row B r₀ → 0 < ajProfile row B r₁ →
          rhs row a <
            ajProfile row B 0 + (18 / 10 : ℝ) *
              min (ajProfile row B r₀ / w₀) (ajProfile row B r₁ / w₁) →
          ∀ (Y : ℕ → List E4) (R : ℕ → ℝ),
            (∀ j, 0 < R j) → Tendsto R atTop atTop →
            (∀ j, (Y j).length ≠ 0) → (∀ j, ListInBall (Y j) (R j)) →
            ENNReal.ofReal (1 / 2 : ℝ) ≤
              Filter.liminf
                (fun j => ENNReal.ofReal (((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j))))
                atTop →
            Filter.limsup (fun j => ENNReal.ofReal (finiteEnergy a (Y j))) atTop ≤
              ENNReal.ofReal (energyD4 a) →
            Filter.limsup
              (fun j => ENNReal.ofReal (finiteWeightedSum (twoStepOpenWeight w₀ r₀ w₁ r₁) (Y j)))
              atTop ≤ ENNReal.ofReal (18 / 10 : ℝ)
        | none => False)

/-! ## Ten Main Registry-Compared Theorems -/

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
    (IsIsometricCopyOfA4 L ∧ ZLattice.covolume L = Real.sqrt 5) := by
  sorry

/-- §1 Theorem (all-rate Gaussian energy comparison): under hypothesis `(1)`,
`liminf_j E_a(Y_j) ≥ E_a(D)` for every `a > 0`. -/
theorem theorem_gaussian_lower_bound
    (hAJ : InputAJ) (hAK : InputAK) (hG : InputG) (hAH : InputAH)
    (Y : ℕ → List E4) (R : ℕ → ℝ) (h1 : SatisfiesHyp1 Y R)
    (a : ℝ) (ha : 0 < a) :
    ENNReal.ofReal (energyD4 a) ≤
      Filter.liminf (fun j => ENNReal.ofReal (finiteEnergy a (Y j))) atTop := by
  sorry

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
      SupportedOnTranslatesOfOneD4 μ := by
  sorry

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
        SupportedOnTranslatesOfOneD4 μ) := by
  sorry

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
        mixtureEnergyD4 ν ≤ configMixtureEnergy ν X) := by
  sorry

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
    X.IsRigidCopyOfD4 := by
  sorry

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
          SupportedOnTranslatesOfOneD4 μ)) := by
  sorry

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
          SupportedOnTranslatesOfOneD4 μ)) := by
  sorry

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
      X.IsRigidCopyOfD4) := by
  sorry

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
      X.IsRigidCopyOfD4) := by
  sorry

end LocalSqDist
