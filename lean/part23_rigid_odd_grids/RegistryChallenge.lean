-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic
/-! # Gaussian optimality on two grids with nine and twenty-five times the checkerboard density
Version 1.00. Configurations, torus representatives and physical normalizations. -/
@[expose] public section
noncomputable section
namespace OddGrids
open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical
/-- Four-dimensional Euclidean space `ℝ⁴`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Embed an integer vector `Fin 4 → ℤ` into `ℝ⁴`. -/
def intVec (z : Fin 4 → ℤ) : E4 := WithLp.toLp 2 (fun i => (z i : ℝ))

/-- The four-dimensional checkerboard lattice `D = D₄ = {x ∈ ℤ⁴ : ∑ i, x_i ∈ 2ℤ}`. -/
def D4 : Set E4 :=
  {x | ∃ z : Fin 4 → ℤ, (∀ i, x i = (z i : ℝ)) ∧ Even (∑ i : Fin 4, z i)}

/-- The nonzero vectors of `D₄`. -/
def D4Nonzero : Set E4 := {v | v ∈ D4 ∧ v ≠ 0}

/-- The dual lattice `P = D* = ℤ⁴ ∪ (ℤ + 1/2)⁴`. -/
def P4 : Set E4 :=
  {x | (∃ z : Fin 4 → ℤ, ∀ i, x i = (z i : ℝ)) ∨
       (∃ z : Fin 4 → ℤ, ∀ i, x i = (z i : ℝ) + 1 / 2)}

/-- Integer linear combination of four vectors in `ℝ⁴`. -/
def latticeShift (b : Fin 4 → E4) (n : Fin 4 → ℤ) : E4 :=
  ∑ i : Fin 4, (n i : ℝ) • b i

/-- For a > 0 the ordered Gaussian energy per site of `D₄` is `E_D(a) = ∑_{0 ≠ v ∈ D₄} e^{-a |v|²}`. -/
def energyD4 (a : ℝ) : ℝ :=
  ∑' v : D4Nonzero, Real.exp (-a * ‖(v : E4)‖ ^ 2)

/-! ## 2. Configurations, Fourier Gap, Vague Convergence, and Energy Comparison -/

/-- A locally finite point configuration in `ℝ⁴` allowing multiplicities (occurrences). -/
structure Config where
  Site : Type
  pos : Site → E4
  finite : ∀ r : ℝ, {i | ‖pos i‖ < r}.Finite

/-- The reference checkerboard configuration `D₄` with simple occupation. -/
def checkerboard : Config where
  Site := D4
  pos v := v
  finite r := by
    obtain ⟨N, hN⟩ := exists_nat_gt r
    let B : Finset (Fin 4 → ℤ) :=
      Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(N : ℤ)) (N : ℤ)
    refine ((B.finite_toSet.image intVec).preimage (f := (Subtype.val : D4 → E4))
      Subtype.val_injective.injOn).subset ?_
    intro v hv
    obtain ⟨z, hz, _⟩ := v.property
    refine ⟨z, ?_, by ext i; exact (hz i).symm⟩
    change z ∈ B
    refine Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr ?_)
    have hi : |(z i : ℝ)| ≤ (N : ℝ) := by
      rw [← hz i, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (v : E4) i).trans (lt_trans hv hN).le
    constructor
    · apply (Int.cast_le (R := ℝ)).mp
      rw [Int.cast_neg, Int.cast_natCast]
      exact (abs_le.mp hi).1
    · apply (Int.cast_le (R := ℝ)).mp
      rw [Int.cast_natCast]
      exact (abs_le.mp hi).2

namespace Config

def window (X : Config) (r : ℝ) : Finset X.Site := (X.finite r).toFinset

def translate (X : Config) (t : E4) : Config where
  Site := X.Site
  pos i := X.pos i + t
  finite r := by
    refine (X.finite (r + ‖t‖)).subset fun i hi => ?_
    change ‖X.pos i + t‖ < r at hi
    change ‖X.pos i‖ < r + ‖t‖
    calc
      ‖X.pos i‖ = ‖X.pos i + t - t‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖X.pos i + t‖ + ‖t‖ := norm_sub_le _ _
      _ < _ := by linarith

/-- Centered-ball asymptotic density `1/2`. -/
def HalfDensity (X : Config) : Prop :=
  Tendsto (fun r : ℝ => ((X.window r).card : ℝ) / volume.real (Metric.ball (0 : E4) r))
    atTop (𝓝 (1 / 2))

/-- Finite-ball ordered energy per occurrence, omitting the diagonal and taking zero for an empty window. -/
def finiteEnergy (X : Config) (a r : ℝ) : ℝ :=
  ((X.window r).card : ℝ)⁻¹ *
    ∑ i ∈ X.window r, ∑ j ∈ (X.window r).erase i,
      Real.exp (-a * ‖X.pos j - X.pos i‖ ^ 2)

/-- Lower limiting Gaussian energy `E_a(X)` in `ℝ≥0∞`. -/
def energy (X : Config) (a : ℝ) : ℝ≥0∞ :=
  liminf (fun r : ℝ => ENNReal.ofReal (X.finiteEnergy a r)) atTop

/-- `X` is congruent (rigidly isometric, with simple occupation) to `D₄`. -/
def Rigid (X : Config) : Prop :=
  ∃ (g : E4 ≃ᵢ E4) (e : X.Site ≃ D4), ∀ i, X.pos i = g (e i : E4)

/-- `X` is periodic: a finite list of translates of one full-rank lattice. -/
def Periodic (X : Config) : Prop :=
  ∃ (b : Fin 4 → E4) (m : ℕ) (p : Fin m → E4) (e : Fin m × (Fin 4 → ℤ) ≃ X.Site),
    LinearIndependent ℝ b ∧ ∀ j n, X.pos (e (j, n)) = p j + latticeShift b n

/-- Uniform bound on site counts in all unit balls. -/
def TranslationBounded (X : Config) : Prop :=
  ∃ N : ℕ, ∀ t : E4, ((X.translate t).window 1).card ≤ N

/-- The unit Fourier gap in cycle frequencies: `X̂ = (1/2) δ₀` on the open unit ball. -/
def UnitGap (X : Config) : Prop :=
  ∀ f : 𝓢(E4, ℂ), HasCompactSupport f → tsupport f ⊆ Metric.ball (0 : E4) 1 →
    HasSum (fun i : X.Site => (𝓕 f) (X.pos i)) ((1 / 2 : ℂ) * f 0)

/-- Vague convergence of counting measures on `ℝ⁴`. -/
def Vague (X : ℕ → Config) (Y : Config) : Prop :=
  ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n : ℕ => ∑' i : (X n).Site, f ((X n).pos i)) atTop
      (𝓝 (∑' j : Y.Site, f (Y.pos j)))

end Config
/-- Reference energy `E_D(a)` in `ℝ≥0∞` for a > 0. -/
def reference (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (energyD4 a)

/-- Energy comparison `E_a(X) ≥ E_a(D₄)` with periodic equality forcing congruence to `D₄`. -/
def Comparison (X : Config) (a : ℝ) : Prop :=
  checkerboard.energy a = reference a ∧ reference a ≤ X.energy a ∧
    (X.Periodic → X.energy a = reference a → X.Rigid)

/-- For indices tending to infinity, every translation-bounded vague limit of translates from `C (n_j)` with `UnitGap` is rigid. -/
def GapLimits (C : ℕ → Set Config) : Prop :=
  ∀ (n : ℕ → ℕ) (X : ℕ → Config) (t : ℕ → E4) (Z : Config),
    Tendsto n atTop atTop → (∀ k, X k ∈ C (n k)) →
    Config.Vague (fun k => (X k).translate (t k)) Z →
    Z.TranslationBounded → Z.UnitGap → Z.Rigid

/-- High-density Gaussian transfer (`G` Theorem 2). -/
def GapReduction : Prop :=
  ∀ C : ℕ → Set Config, (∀ k, ∀ X ∈ C k, X.HalfDensity) → GapLimits C →
    ∃ (k₀ : ℕ) (a₀ : ℝ), 0 < a₀ ∧ ∀ k ≥ k₀, ∀ X ∈ C k,
      ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a

def Allowed (k : ℕ) : Prop := k = 3 ∨ k = 5
def m (k : ℕ) : ℝ := (k : ℝ)^2
def p (k : ℕ) : ℝ := 1 / m k
def site (k : ℕ) (v : E4) : E4 := (Real.sqrt (k : ℝ))⁻¹ • v

def OnGrid (k : ℕ) (X : Config) : Prop :=
  ∃ g : E4 ≃ᵢ E4, ∀ i : X.Site, ∃ v ∈ D4, X.pos i = g (site k v)

def Perturbed (k : ℕ) (ε : ℝ) (X : Config) : Prop :=
  ∃ f : E4 → E4, (∀ v ∈ D4, ∀ w ∈ D4,
    (1 - ε) * dist (site k v) (site k w) ≤ dist (f v) (f w) ∧
    dist (f v) (f w) ≤ (1 + ε) * dist (site k v) (site k w)) ∧
    ∀ i : X.Site, ∃ v ∈ D4, dist (X.pos i) (f v) ≤ ε

def GapClaim (k : ℕ) : Prop := ∀ X : Config,
  OnGrid k X → X.TranslationBounded → X.UnitGap → X.Rigid

/-- Use Euclidean representatives of points modulo P. All representatives of the
zero class are collected at the origin. -/
def Reduced (μ : Measure E4) : Prop := ∀ᵐ t ∂μ, t ∈ P4 → t = 0

def V (b : ℝ) (t : E4) : ℝ := ∑' w : P4, Real.exp (-b * ‖t + (w : E4)‖^2)
def J (k : ℕ) (b : ℝ) : ℝ := p k * (1 + energyD4 (b / (2 * k)))
def Torsion (k : ℕ) (t : E4) : Prop := (k : ℝ) • t ∈ P4
def coeff (μ : Measure E4) (v : E4) : ℝ :=
  ∫ t, Real.cos (2 * π * ⟪v, t⟫_ℝ) ∂μ
def PositiveCoeffs (μ : Measure E4) : Prop :=
  ∀ v ∈ D4, 0 ≤ coeff μ v ∧ (∫ t, Real.sin (2 * π * ⟪v, t⟫_ℝ) ∂μ) = 0

def ProbBound (k : ℕ) (b : ℝ) : Prop :=
  ∀ μ : Measure E4, IsProbabilityMeasure μ → Reduced μ → PositiveCoeffs μ →
    p k ≤ μ.real {0} → J k b ≤ (∫ t, V b t ∂μ) ∧
      ((∫ t, V b t ∂μ) = J k b → μ.real {0} = p k ∧ ∀ᵐ t ∂μ, Torsion k t)

def target : E4 := WithLp.toLp 2 ![0, 1/3, 1/3, 1/3]

/-- The list is written in grid coordinates, allowing a different isometry
for each ball. The center is the pullback of the physical center. -/
structure Sample (k : ℕ) where
  N : ℕ
  pos : 0 < N
  x : Fin N → E4
  mem : ∀ i, x i ∈ D4
  radius : ℝ
  center : E4
  inside : ∀ i, dist (site k (x i)) center < radius

namespace Sample
variable {k : ℕ}

def density (s : Sample k) : ℝ :=
  (s.N : ℝ) / volume.real (Metric.ball (0 : E4) s.radius)

def energy (s : Sample k) (a : ℝ) : ℝ :=
  (s.N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.univ.erase i,
    exp (-a * ‖site k (s.x j) - site k (s.x i)‖^2)

def collisions (s : Sample k) : ℝ :=
  (s.N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.univ.erase i,
    if s.x j = s.x i then (1 : ℝ) else 0

end Sample

/-- Eventual lower bounds are used for density to include divergent densities. -/
def Dense {k : ℕ} (s : ℕ → Sample k) : Prop :=
  ∀ u : ℝ, u < 1/2 → ∀ᶠ n in atTop, u ≤ (s n).density

def ListClaim (k : ℕ) : Prop :=
  ∀ s : ℕ → Sample k, Tendsto (fun n => (s n).radius) atTop atTop → Dense s →
  ∀ a : ℝ, 0 < a →
    reference a ≤ liminf (fun n => ENNReal.ofReal ((s n).energy a)) atTop ∧
    (Tendsto (fun n => (s n).energy a) atTop (𝓝 (energyD4 a)) →
      Tendsto (fun n => (s n).density) atTop (𝓝 (1/2)) ∧
      Tendsto (fun n => (s n).collisions) atTop (𝓝 0))

def GridClaim (k : ℕ) : Prop :=
  ∀ X : Config, OnGrid k X → X.HalfDensity → ∀ a : ℝ, 0 < a →
    reference a ≤ X.energy a ∧ (X.Periodic → X.energy a = reference a → X.Rigid)

/-- O, Part II. One fourth of the root shell sum. -/
def shell3 (t : E4) : ℝ :=
  ∑ i : Fin 4, ∑ j ∈ Finset.Ioi i, cos (2 * π * t i) * cos (2 * π * t j)

namespace Three

def q (b : ℝ) : ℝ := exp (-(π ^ 2) / b)

/-- Index n here corresponds to n+1 in O. -/
def r (b : ℝ) (n : ℕ) : ℝ :=
  2 * q b ^ (2 * n + 1) / (1 + (q b ^ (2 * n + 1)) ^ 2)

def prod (b x : ℝ) : ℝ := ∏' n : ℕ, (1 + r b n * x)
def P (b : ℝ) : ℝ := prod b 1 * prod b (-1/2) ^ 3
def Q (b : ℝ) : ℝ := prod b (-1) * prod b (1/2) ^ 3
def aTerm (b : ℝ) (n : ℕ) : ℝ := r b n / (1 - r b n / 2)
def bTerm (b : ℝ) (n : ℕ) : ℝ := r b n / (1 + r b n / 2)

/-- O IV.1 in V units, with common normalization c from O II. -/
def Products (b B : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ V b target = c * (P b + Q b) ∧
    P b * (∑' n, aTerm b n) = Q b * (∑' n, bTerm b n) ∧
    B = c * (14 / 3) * (Q b * (∑' n, bTerm b n))

end Three

/-- Inputs from O V.5, IV.1 and VI.1. B is in V units. -/
structure ThreeO : Prop where
  mean : ∀ b : ℝ, 0 < b → J 3 b = (1/9) * V b 0 + (8/9) * V b target
  slope : ∃ B : ℝ → ℝ, ∀ b : ℝ, 0 < b →
    0 < B b ∧
    (∀ t, V b target + B b * (shell3 t + 3/4) ≤ V b t) ∧
    V b target + B b * (shell3 0 + 3/4) < V b 0 ∧
    (∀ t, V b target + B b * (shell3 t + 3/4) = V b t → Torsion 3 t) ∧
    (17/20 ≤ Three.q b → Three.Products b (B b))

/-- Inputs from R for the twenty-five-point problem. In Part III (1), take `d` to be
the squared flat torus distance to the union of the twelve plane subgroups
with the zero class removed (R, Part I), and set `d` to zero on the zero class.
This bounded Borel function vanishes only on five-torsion since each plane
has representatives with coordinates in fifths. With matching origin mass,
R's defect is exactly the integral of this single rate-independent function. -/
structure FiveR : Prop where
  bound : ∀ b, 0 < b → ProbBound 5 b
  stability : ∃ d : E4 → ℝ, (∀ t, 0 ≤ d t) ∧
    (∀ μ : Measure E4, IsProbabilityMeasure μ → Integrable d μ) ∧
    (∀ t, d t = 0 → Torsion 5 t) ∧
    ∀ b : ℝ, 44 ≤ b → ∀ μ : Measure E4, IsProbabilityMeasure μ → Reduced μ →
      PositiveCoeffs μ → μ.real {0} = p 5 →
      1 / 5000 * b * exp (-b / 5) * (∫ t, d t ∂μ) ≤ (∫ t, V b t ∂μ) - J 5 b

/-- Cycle-frequency phase with the Fourier transform sign. -/
def combPhase (v x : E4) : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (⟪v,x⟫_ℝ : ℂ))

/-- Equal-weight quadrature classification and identification of its lift
(O Theorem 2 and VI §1, or Four §3 and R IV–V). -/
def QuadratureLift (k : ℕ) : Prop :=
  ∀ (n : ℕ), n = k^2 → ∀ q : Fin n → E4,
    (∀ v ∈ D4, v ≠ 0 → ‖v‖^2 < 2 * (k : ℝ) → ∑ j, combPhase v (q j) = 0) →
    ∃ (g : E4 ≃ᵢ E4) (e : Fin n × P4 ≃ D4),
      ∀ j (w : P4), √(2 * (k : ℝ)) • (q j + (w : E4)) = g (e (j,w)).val

/-- Periodic equality in O or R, on the exact period shape and with zero displacements. -/
def MotifRigidity (k : ℕ) : Prop :=
  ∀ X : Config, ∀ (n : ℕ), n = k^2 →
    ∀ (g : E4 ≃ᵢ E4) (q : Fin n → E4) (e : Fin n × P4 ≃ X.Site),
      (∀ j w, X.pos (e (j,w)) = g (Real.sqrt (2 * (k : ℝ)) • (q j + (w : E4)))) →
      ∀ a : ℝ, 0 < a → X.energy a = reference a → X.Rigid

/-- Regularity at a site `i` of `X` with tolerance `e` around `D₄` squared neighbor distance `2`. -/
def RegularAt (X : Config) (e : ℝ) (i : X.Site) : Prop :=
  (∀ j : X.Site, j ≠ i → 2 - e ≤ dist (X.pos i) (X.pos j) ^ 2) ∧
  ∃ F : Finset X.Site, F.card = 24 ∧ i ∉ F ∧
    ∀ j ∈ F, dist (X.pos i) (X.pos j) ^ 2 ≤ 2 + e

/-- Every site in the open ball `B(x, r)` is `e`-regular. -/
def Window (X : Config) (e r : ℝ) (x : E4) : Prop :=
  ∀ i : X.Site, dist (X.pos i) x < r → RegularAt X e i

/-- For a translation-bounded unit-gap configuration, one `e`-regular radius-`r` ball forces rigidity. -/
def OneBall (e r : ℝ) : Prop :=
  ∀ X : Config, X.TranslationBounded → X.UnitGap → (∃ x, Window X e r x) → X.Rigid

/-- **H, Theorem 2.** Rigidity from a large regular ball under translation boundedness and the unit gap. -/
def H_OneBallRigidity : Prop := ∃ e₀ r₀ : ℝ, 0 < e₀ ∧ 0 < r₀ ∧ OneBall e₀ r₀

/-- AA §2, with the half-radius ball of volume π²/32 in dimension four. -/
def MultiplicityBound : Prop :=
  ∀ X : Config, X.TranslationBounded → X.UnitGap → ∀ x : E4, ∀ F : Finset X.Site,
    (∀ i ∈ F, X.pos i = x) → (F.card : ℝ) * (π^2 / 32) ≤ 1/2

/-- One tolerance for distance distortion and individual motion,
and one positive upper bound for the rate, on both grids. -/
def UniformBroad : Prop :=
  ∃ ε a₀ : ℝ, 0 < ε ∧ 0 < a₀ ∧ ∀ k : ℕ, Allowed k →
    ∀ X : Config, Perturbed k ε X → X.HalfDensity →
    ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a

/-- Theorem, first paragraph, given the torus estimates in O and R and
their periodic rigidity theorems for the exact period shape. At every
positive rate the rigid grids satisfy the comparison at half density, with
periodic rigidity. For finite lists in balls with radii tending to infinity
and lower limiting density at least one half, convergence to the bound at a fixed rate forces density convergence
to one half and vanishing ordered collisions per occurrence. -/
theorem rigid_grid (O : ThreeO) (R : FiveR)
    (motif : ∀ k : ℕ, Allowed k → MotifRigidity k) :
    ∀ k : ℕ, Allowed k → ListClaim k ∧ GridClaim k := by sorry

/-- Theorem, second paragraph, given the torus estimates in O and R,
the multiplicity estimate of AA, the quadrature and lift results in O,
Four and R, one-ball rigidity in H, and Gaussian transfer in G. The
translation-bounded unit-gap configuration is rigid on either grid.
For the perturbed grids one tolerance and one positive rate threshold
work on both grids, at final density one half with periodic rigidity. -/
theorem gap_and_motion (O : ThreeO) (R : FiveR) (AA : MultiplicityBound)
    (quad : ∀ k : ℕ, Allowed k → QuadratureLift k)
    (H : H_OneBallRigidity) (G : GapReduction) :
    (∀ k : ℕ, Allowed k → GapClaim k) ∧ UniformBroad := by sorry

end OddGrids
