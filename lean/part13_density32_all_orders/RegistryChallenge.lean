-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic

/-!
# The Fourier gap and high-density crystallization on the density-32 grid

Version 1.00. The five comparison statements use the named companion results
and finite search certificates below. Their open bodies are intentional.
The proof library supplies the corresponding theorems through RegistrySolution.
-/

@[expose] public section
noncomputable section

namespace AllOrdersGap

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical

/-! ## 1. Core Euclidean and Lattice Definitions (matching B / G / H) -/

/-- Four-dimensional Euclidean space `ℝ⁴`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Embed an integer vector `Fin 4 → ℤ` into `ℝ⁴`. -/
def intVec (z : Fin 4 → ℤ) : E4 := WithLp.toLp 2 (fun i => (z i : ℝ))

/-- The four-dimensional checkerboard lattice `D = D₄ = {x ∈ ℤ⁴ : ∑ i, x_i ∈ 2ℤ}`. -/
def D4 : Set E4 :=
  {x | ∃ z : Fin 4 → ℤ, (∀ i, x i = (z i : ℝ)) ∧ Even (∑ i : Fin 4, z i)}

/-- The nonzero vectors of `D₄`. -/
def D4Nonzero : Set E4 := {v | v ∈ D4 ∧ v ≠ 0}

/-- The 24 roots of `D₄`: vectors in `D₄` of squared length 2. -/
def D4Roots : Set E4 := {v | v ∈ D4 ∧ ‖v‖ ^ 2 = 2}

/-- The dual lattice `P = D* = ℤ⁴ ∪ (ℤ + 1/2)⁴`. -/
def P4 : Set E4 :=
  {x | (∃ z : Fin 4 → ℤ, ∀ i, x i = (z i : ℝ)) ∨
       (∃ z : Fin 4 → ℤ, ∀ i, x i = (z i : ℝ) + 1 / 2)}

/-- The density-32 checkerboard grid `Λ = D / √8`. -/
def Lambda : Set E4 :=
  {x | ∃ v ∈ D4, x = (1 / Real.sqrt 8 : ℝ) • v}

/-- The target density-1/2 checkerboard sublattice `4P / √8` (isometric to `D₄`). -/
def FourPScaled : Set E4 :=
  {x | ∃ w ∈ P4, x = (4 / Real.sqrt 8 : ℝ) • w}

/-- Membership in the target order-64 subgroup `U = (D/4)/P ⊂ ℝ⁴/P`:
since `4P ⊂ D`, `x ∈ D/4 + P` if and only if `4x ∈ D`. -/
def InU (x : E4) : Prop := (4 : ℝ) • x ∈ D4

/-- Integer linear combination of four vectors in `ℝ⁴`. -/
def latticeShift (b : Fin 4 → E4) (n : Fin 4 → ℤ) : E4 :=
  ∑ i : Fin 4, (n i : ℝ) • b i

/-- Ordered Gaussian energy per site of `D₄`, `E_D(a) = ∑_{0 ≠ v ∈ D₄} e^{-a |v|²}`. -/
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

/-- Finite-ball ordered pair Gaussian energy per occurrence (diagonal omitted). -/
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

/-- `X` is supported on a translate of `Λ = D / √8`. -/
def OnLambdaTranslate (X : Config) : Prop :=
  ∃ t : E4, ∀ i : X.Site, X.pos i - t ∈ Lambda

/-- `X` is a translate of `4P / √8` (simple occupation). -/
def IsFourPScaledTranslate (X : Config) : Prop :=
  ∃ s : E4, ∃ e : X.Site ≃ FourPScaled, ∀ i : X.Site, X.pos i = s + (e i : E4)

end Config

/-- Reference energy `E_D(a)` in `ℝ≥0∞`. -/
def reference (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (energyD4 a)

/-- Energy comparison `E_a(X) ≥ E_a(D₄)` with periodic equality forcing congruence to `D₄`. -/
def Comparison (X : Config) (a : ℝ) : Prop :=
  checkerboard.energy a = reference a ∧ reference a ≤ X.energy a ∧
    (X.Periodic → X.energy a = reference a → X.Rigid)

/-- Regularity at a site `i` of `X` with tolerance `e` around `D₄` squared neighbor distance `2`. -/
def RegularAt (X : Config) (e : ℝ) (i : X.Site) : Prop :=
  (∀ j : X.Site, j ≠ i → 2 - e ≤ dist (X.pos i) (X.pos j) ^ 2) ∧
  ∃ F : Finset X.Site, F.card = 24 ∧ i ∉ F ∧
    ∀ j ∈ F, dist (X.pos i) (X.pos j) ^ 2 ≤ 2 + e

/-- Every site in the open ball `B(x, r)` is `e`-regular. -/
def Window (X : Config) (e r : ℝ) (x : E4) : Prop :=
  ∀ i : X.Site, dist (X.pos i) x < r → RegularAt X e i

/-- One-ball rigidity (`H` Theorem 2): one `e`-regular radius-`r` ball forces rigidity. -/
def OneBall (e r : ℝ) : Prop :=
  ∀ X : Config, X.TranslationBounded → X.UnitGap → (∃ x, Window X e r x) → X.Rigid

/-- Every translation-bounded vague limit of translates from `C (n_j)` with `UnitGap` is rigid. -/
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

/-- A nonempty locally finite grid `V ⊆ ℝ⁴` satisfying `1/2 - ε ≤ d₁ ≤ d₂₄ ≤ 1/2 + ε`
at every site (Theorem 2 hypothesis). -/
def GridRegular (V : Set E4) (ε : ℝ) : Prop :=
  V.Nonempty ∧
  (∀ r : ℝ, (V ∩ Metric.ball (0 : E4) r).Finite) ∧
  ∀ v ∈ V,
    (∀ w ∈ V, w ≠ v → 1 / 2 - ε ≤ dist v w) ∧
    ∃ F : Finset E4, F.card = 24 ∧ v ∉ F ∧ (↑F : Set E4) ⊆ V ∧
      ∀ w ∈ F, dist v w ≤ 1 / 2 + ε

/-- `X` is obtained by placing arbitrary nonnegative integer numbers of particles at
sites of `V` and moving each particle by a vector of length at most `ε`. -/
def FromGridWithMotion (V : Set E4) (ε : ℝ) (X : Config) : Prop :=
  ∃ origin : X.Site → E4, ∀ i : X.Site, origin i ∈ V ∧ dist (X.pos i) (origin i) ≤ ε

/-- All sites of `X` in `B(c, R)` lie within `δ` of a single rigid copy of `Λ`. -/
def PatchNearLambda (X : Config) (R δ : ℝ) (c : E4) : Prop :=
  ∃ g : E4 ≃ᵢ E4, ∀ i : X.Site, dist (X.pos i) c < R →
    ∃ v ∈ Lambda, dist (X.pos i) (g v) < δ

/-! ## 3. Torus Torsion Points, AR §2 Polynomial `F`, Primitive Average `A(x)`, and `d_S^2(x)` -/

/-- Exact order `n` of `x` in the torus `T = ℝ⁴ / P`. -/
def TorusOrder (x : E4) (n : ℕ) : Prop :=
  0 < n ∧ (n : ℝ) • x ∈ P4 ∧ ∀ k : ℕ, 0 < k → k < n → (k : ℝ) • x ∉ P4

/-- A torsion point `x` of order `n > 1` is admissible if every primitive multiple `kx`
has squared distance at least `1/8` from `P`. -/
def Admissible (x : E4) (n : ℕ) : Prop :=
  1 < n ∧ TorusOrder x n ∧
    ∀ k : ℕ, Nat.Coprime k n → ∀ w ∈ P4, (1 / 8 : ℝ) ≤ ‖(k : ℝ) • x - w‖ ^ 2

/-- Integer scaled coefficient table `C(v) = 1024000000 · c_v` from AR §2 (including `C(0) = S₀`). -/
def cTable (z : Fin 4 → ℤ) : ℤ :=
  if (∑ i : Fin 4, z i) % 2 ≠ 0 then 0
  else match (∑ i : Fin 4, z i ^ 2) with
  | 0  => 1024000000
  | 2  => 739831808
  | 4  => 436160512
  | 6  => 222880768
  | 8  => 100282368
  | 10 => 35345408
  | 12 => 6739968
  | 20 => 1889280
  | 22 => 3206144
  | 24 => 6929408
  | 26 => if ∃ i : Fin 4, |z i| = 4 then 1592320 else 9892864
  | 28 => 4692992
  | 30 => 3916800
  | _  => 0

/-- All vectors of `D₄` with squared length at most `30` (contained in `[-5, 5]⁴`). -/
def d4Box5 : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-5 : ℤ) 5).filter
    fun z => (∑ i : Fin 4, z i) % 2 = 0 ∧ ∑ i : Fin 4, z i ^ 2 ≤ 30

/-- The 24 integer root vectors of `D₄`. -/
def d4RootsInt : Finset (Fin 4 → ℤ) :=
  d4Box5.filter fun z => ∑ i : Fin 4, z i ^ 2 = 2

/-- The real trigonometric polynomial `F(x) = 1 + ∑ c_v cos(2π v·x)` of AR §2. -/
def FPoly (x : E4) : ℝ :=
  ∑ z ∈ d4Box5, ((cTable z : ℝ) / 1024000000) * Real.cos (2 * Real.pi * ⟪intVec z, x⟫_ℝ)

/-- Primitive average `A(x) = (1 / φ(n)) ∑_{1 ≤ k ≤ n, (k,n)=1} F(kx)`. -/
def PrimAvg (x : E4) (n : ℕ) : ℝ :=
  (Nat.totient n : ℝ)⁻¹ *
    ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n), FPoly ((k : ℝ) • x)

/-- An obstruction is an admissible torsion point `x ∉ U` with `A(x) ≥ 0`. -/
def Obstruction (x : E4) (n : ℕ) : Prop :=
  Admissible x n ∧ ¬ InU x ∧ 0 ≤ PrimAvg x n

/-- Radical `rad(n) = ∏_{p | n} p` (product of distinct prime divisors). -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- Prime divisors of `n` at least `5`. -/
def largePrimes (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun p => 5 ≤ p)

/-- Order-lemma conclusion for an order `n`. -/
def OrderLemmaBounds (n : ℕ) : Prop :=
  let m := n / rad n
  (largePrimes n).card ≤ 3 ∧
  (∀ p ∈ largePrimes n, m * p < 440) ∧
  (∀ p ∈ largePrimes n, ∀ q ∈ largePrimes n, p ≠ q → m * p * q < 880) ∧
  (∀ p ∈ largePrimes n, ∀ q ∈ largePrimes n, ∀ r ∈ largePrimes n,
    p ≠ q → p ≠ r → q ≠ r → m * p * q * r < 1500) ∧
  (largePrimes n = ∅ → m < 440) ∧
  128 < n ∧ n < 9000

/-- Lifting vector `z ∈ ℝ⁴` realizing on `S` the phases of `k • x` modulo `1`. -/
def HasPhaseLift (S : Set E4) (x : E4) (k : ℕ) (z : E4) : Prop :=
  ∀ v ∈ S, ∃ m : ℤ, ⟪v, z⟫_ℝ = (k : ℝ) * ⟪v, x⟫_ℝ + (m : ℝ)

/-- `d_S^2(x) ≥ c`: every primitive multiple and phase-matching lift has `‖z‖² ≥ c`. -/
def ProjDistSqGe (S : Set E4) (x : E4) (n : ℕ) (c : ℝ) : Prop :=
  ∀ k : ℕ, Nat.Coprime k n → ∀ z : E4, HasPhaseLift S x k z → c ≤ ‖z‖ ^ 2

/-- `d_S^2(x) ≤ c`: some primitive multiple and phase-matching lift has `‖z‖² ≤ c`. -/
def ProjDistSqLe (S : Set E4) (x : E4) (n : ℕ) (c : ℝ) : Prop :=
  ∃ k : ℕ, Nat.Coprime k n ∧ ∃ z : E4, HasPhaseLift S x k z ∧ ‖z‖ ^ 2 ≤ c

/-- Primitive vector `w ∈ P` (`w ≠ 0` and no `w / d ∈ P` for `d ≥ 2`). -/
def PrimitiveInP (w : E4) : Prop :=
  w ∈ P4 ∧ w ≠ 0 ∧ ∀ d : ℕ, 2 ≤ d → ((d : ℝ)⁻¹) • w ∉ P4

/-- Order of `x` restricted to a subset `S ⊆ D₄` (least positive `h` with `h (v·x) ∈ ℤ` on `S`). -/
def RestrictedOrder (S : Set E4) (x : E4) (h : ℕ) : Prop :=
  0 < h ∧ (∀ v ∈ S, ∃ m : ℤ, (h : ℝ) * ⟪v, x⟫_ℝ = (m : ℝ)) ∧
    ∀ k : ℕ, 0 < k → k < h → ¬ (∀ v ∈ S, ∃ m : ℤ, (k : ℝ) * ⟪v, x⟫_ℝ = (m : ℝ))

/-- Neither of the two AV §§6–7 excluded root phase patterns occurs at `x`:
no root has phase `1/2`, and no two roots of inner product `-1` both have phase `1/3`
or both have phase `-1/3`. -/
def NoExcludedRootPatterns (x : E4) : Prop :=
  (∀ r ∈ D4Roots, ¬ (∃ m : ℤ, 2 * ⟪r, x⟫_ℝ = (m : ℝ) ∧ Odd m)) ∧
  (∀ r₁ ∈ D4Roots, ∀ r₂ ∈ D4Roots, ⟪r₁, r₂⟫_ℝ = -1 →
    ¬ (∃ m₁ m₂ : ℤ, 3 * ⟪r₁, x⟫_ℝ = (m₁ : ℝ) ∧ 3 * ⟪r₂, x⟫_ℝ = (m₂ : ℝ) ∧
        ((m₁ % 3 = 1 ∧ m₂ % 3 = 1) ∨ (m₁ % 3 = 2 ∧ m₂ % 3 = 2))))

/-! ## 4. Exact Integer Helpers for §§2, 4, 5 Finite Specifications -/

/-- The `4 × 4` block-diagonal integer matrix `M₀ = diag([[1,1],[1,-1]], [[1,1],[1,-1]])`
satisfying `M₀² = 2I` and `M₀ P = D`. -/
def M0Int (v : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![v 0 + v 1, v 0 - v 1, v 2 + v 3, v 2 - v 3]

/-- Integer dot product in `ℤ⁴`. -/
def dot4 (u v : Fin 4 → ℤ) : ℤ := ∑ i : Fin 4, u i * v i

/-- Integer Ramanujan sum `R_d(t) = ∑_{b | gcd(d, t)} b · μ(d / b)`. -/
def ramanujanSum (d : ℕ) (t : ℤ) : ℤ :=
  ∑ b ∈ (Nat.gcd d t.natAbs).divisors,
    (b : ℤ) * (ArithmeticFunction.moebius (d / b) : ℤ)

/-- `3 × 3` integer matrix determinant. -/
def det3 (B : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1)
  - B 0 1 * (B 1 0 * B 2 2 - B 1 2 * B 2 0)
  + B 0 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0)

/-- `3 × 3` integer adjugate quadratic form `vᵀ adj(B) v`. -/
def quadAdj3 (B : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℤ) : ℤ :=
  let c00 := B 1 1 * B 2 2 - B 1 2 * B 2 1
  let c01 := -(B 1 0 * B 2 2 - B 1 2 * B 2 0)
  let c02 := B 1 0 * B 2 1 - B 1 1 * B 2 0
  let c10 := -(B 0 1 * B 2 2 - B 0 2 * B 2 1)
  let c11 := B 0 0 * B 2 2 - B 0 2 * B 2 0
  let c12 := -(B 0 0 * B 2 1 - B 0 1 * B 2 0)
  let c20 := B 0 1 * B 1 2 - B 0 2 * B 1 1
  let c21 := -(B 0 0 * B 1 2 - B 0 2 * B 1 0)
  let c22 := B 0 0 * B 1 1 - B 0 1 * B 1 0
  v 0 * (c00 * v 0 + c01 * v 1 + c02 * v 2) +
  v 1 * (c10 * v 0 + c11 * v 1 + c12 * v 2) +
  v 2 * (c20 * v 0 + c21 * v 1 + c22 * v 2)

/-- Canonical primitive direction `W = 2w ∈ ℤ⁴` as in AV §8 / §§2, 4. -/
def CanonicalDirW (W : Fin 4 → ℤ) (maxSq : ℤ) : Prop :=
  0 ≤ W 3 ∧ W 3 ≤ W 2 ∧ W 2 ≤ W 1 ∧ W 1 ≤ W 0 ∧
  W 1 + W 2 + W 3 ≤ W 0 ∧
  0 < dot4 W W ∧ dot4 W W ≤ maxSq ∧
  (∀ i : Fin 4, W i % 2 = W 0 % 2) ∧
  Nat.gcd (Nat.gcd ((W 0 - W 3) / 2).natAbs ((W 1 - W 3) / 2).natAbs)
          (Nat.gcd ((W 2 - W 3) / 2).natAbs (W 3).natAbs) = 1

/-- A basis `b : Fin 3 → (Fin 4 → ℤ)` of `S = D₄ ∩ W^⊥` with Gram determinant `|W|²`. -/
def IsSectionBasis (W : Fin 4 → ℤ) (b : Fin 3 → Fin 4 → ℤ) : Prop :=
  (∀ r : Fin 3, (∑ i : Fin 4, b r i) % 2 = 0 ∧ dot4 (b r) W = 0) ∧
  det3 (Matrix.of fun r s => dot4 (b r) (b s)) = dot4 W W

/-- Transverse integer lift rejection at rational threshold `num / den` (`31/250` in §2,
`49/400` in §4) for triple `u` modulo `h` with Gram matrix `B`. -/
def TransverseLiftRejected (B : Matrix (Fin 3) (Fin 3) ℤ) (h : ℕ) (u : Fin 3 → ℤ)
    (num den : ℤ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ 2 * a ≤ h ∧ Nat.Coprime a h ∧ ∃ z e : Fin 3 → ℤ,
    (∀ r : Fin 3, (h : ℤ) ∣ (a : ℤ) * u r - z r) ∧
    (∀ r : Fin 3, -(h : ℤ) ≤ 2 * z r ∧ 2 * z r < (h : ℤ)) ∧
    (∀ r : Fin 3, e r = -1 ∨ e r = 0 ∨ e r = 1) ∧
    den * quadAdj3 B (fun r => z r + (h : ℤ) * e r) < num * (h : ℤ) ^ 2 * det3 B

/-- Transverse root-pattern rejection for triple `u` modulo `h` on section basis `b`
(box `[-3, 3]³` as in AV §8 / §§2, 4). -/
def TransverseRootRejected (B : Matrix (Fin 3) (Fin 3) ℤ) (h : ℕ) (u : Fin 3 → ℤ) : Prop :=
  (∃ c : Fin 3 → ℤ, (∀ r : Fin 3, -3 ≤ c r ∧ c r ≤ 3) ∧
    (∑ r, ∑ s, c r * B r s * c s) = 2 ∧
    (h : ℤ) ∣ 2 * (∑ r, c r * u r) ∧ ¬ ((h : ℤ) ∣ ∑ r, c r * u r)) ∨
  (∃ c₁ c₂ : Fin 3 → ℤ,
    (∀ r : Fin 3, -3 ≤ c₁ r ∧ c₁ r ≤ 3) ∧
    (∀ r : Fin 3, -3 ≤ c₂ r ∧ c₂ r ≤ 3) ∧
    (∑ r, ∑ s, c₁ r * B r s * c₁ s) = 2 ∧
    (∑ r, ∑ s, c₂ r * B r s * c₂ s) = 2 ∧
    (∑ r, ∑ s, c₁ r * B r s * c₂ s) = -1 ∧
    ((3 * (∑ r, c₁ r * u r) % (3 * (h : ℤ)) = (h : ℤ) ∧
      3 * (∑ r, c₂ r * u r) % (3 * (h : ℤ)) = (h : ℤ)) ∨
     (3 * (∑ r, c₁ r * u r) % (3 * (h : ℤ)) = 2 * (h : ℤ) ∧
      3 * (∑ r, c₂ r * u r) % (3 * (h : ℤ)) = 2 * (h : ℤ))))

/-- The finite search keeps one triple per unit orbit. For each prime power,
the first coordinate which is a unit at that prime is one modulo the power. -/
def NormalizedTriple (h : ℕ) (u : Fin 3 → ℤ) : Prop :=
  (∀ r, 0 ≤ u r ∧ u r < (h : ℤ)) ∧
    ∀ p ∈ h.primeFactors, ∃ r : Fin 3, (∀ s : Fin 3, s < r → (p : ℤ) ∣ u s) ∧
      u r % ((p ^ h.factorization p : ℕ) : ℤ) = 1

/-- Qualifying orders for the §5 final integer check (`129 ≤ n < 9000`, `k ≤ 3`, `m < 440`,
`mp < 440`, `mpq < 1100`, `mpqr < 1500`). -/
def Sec5OrderQualifies (n : ℕ) : Prop :=
  let m := n / rad n
  129 ≤ n ∧ n < 9000 ∧
  (largePrimes n).card ≤ 3 ∧
  m < 440 ∧
  (∀ p ∈ largePrimes n, m * p < 440) ∧
  (∀ p ∈ largePrimes n, ∀ q ∈ largePrimes n, p ≠ q → m * p * q < 1100) ∧
  (∀ p ∈ largePrimes n, ∀ q ∈ largePrimes n, ∀ r ∈ largePrimes n,
    p ≠ q → p ≠ r → q ≠ r → m * p * q * r < 1500)

/-- Divisor bound `b ≤ n / (Q₁ Q₂)` (and `b = 1` when `n` has at most 2 distinct primes). -/
def Sec5DivisorBound (n b : ℕ) : Prop :=
  1 ≤ b ∧ b ∣ n ∧
  (n.primeFactors.card ≤ 2 → b = 1) ∧
  (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
    b * (p ^ n.factorization p * q ^ n.factorization q) ≤ n)

/-- Nearest integer to `l * t / n` with ties rounded up, for positive `n`. -/
def Sec5RootGcd.floorNearest (n l t : ℤ) : ℤ := (2 * l * t + n) / (2 * n)

/-- Canonical §5 integer tuple `a = (b, i, j, k + nε)` passing all pre-score tests. -/
def Sec5SurvivingTuple (n b : ℕ) (a : Fin 4 → ℤ) : Prop :=
  ∃ (i j k : ℕ) (eps : ℕ),
    a = ![(b : ℤ), (i : ℤ), (j : ℤ), (k + n * eps : ℤ)] ∧
    i ≤ j ∧ j ≤ k ∧ 2 * k < n ∧ (eps = 0 ∨ eps = 1) ∧
    b ≤ Nat.gcd n i ∧ b ≤ Nat.gcd n j ∧ b ≤ Nat.gcd n k ∧
    Even (b + i + j + (k + n * eps)) ∧
    -- Exact order n in ℝ⁴/D
    (let g := Nat.gcd n (Nat.gcd b (Nat.gcd i (Nat.gcd j (k + n * eps))))
     (if Even ((b + i + j + (k + n * eps)) / g) then n / g else 2 * n / g) = n) ∧
    -- Admissibility distance test for all units l mod 2n (1 ≤ l < n)
    (∀ l : ℕ, 1 ≤ l → l < n → Nat.Coprime l (2 * n) →
      let q : Fin 4 → ℤ := fun r => Sec5RootGcd.floorNearest n l (a r)
      Even (∑ r : Fin 4, q r) →
        (n : ℤ) ^ 2 ≤ 4 * ∑ r : Fin 4, ((l : ℤ) * a r - (n : ℤ) * q r) ^ 2) ∧
    -- Root-gcd minimality g_v ≥ b at all 24 roots
    (∀ v ∈ d4RootsInt, b ≤ Nat.gcd n ((dot4 (M0Int v) a) / 2).natAbs) ∧
    -- No excluded root phase patterns at x = M₀ a / (2n)
    (∀ v ∈ d4RootsInt, (dot4 (M0Int v) a) % (2 * (n : ℤ)) ≠ (n : ℤ)) ∧
    (∀ v₁ ∈ d4RootsInt, ∀ v₂ ∈ d4RootsInt, dot4 v₁ v₂ = -1 →
      ¬ ((3 * dot4 (M0Int v₁) a % (6 * (n : ℤ)) = 2 * (n : ℤ) ∧
          3 * dot4 (M0Int v₂) a % (6 * (n : ℤ)) = 2 * (n : ℤ)) ∨
         (3 * dot4 (M0Int v₁) a % (6 * (n : ℤ)) = 4 * (n : ℤ) ∧
          3 * dot4 (M0Int v₂) a % (6 * (n : ℤ)) = 4 * (n : ℤ))))

/-- Exact §5 integer numerator `W = ∑_{v ∈ D₄, |v|² ≤ 30} C(v) R_{2n}((M₀ v)·a)`. -/
def sec5Numerator (n : ℕ) (a : Fin 4 → ℤ) : ℤ :=
  ∑ v ∈ d4Box5, cTable v * ramanujanSum (2 * n) (dot4 (M0Int v) a)

/-! ## 5. Nine Named Companion-Paper Inputs from Five Companion Papers (Zero Custom Axioms) -/

/-- **Companion Input 1 (`AR` Theorem 1 and §2):** A translation-bounded unit-gap counting
measure on a translate of `Λ = D/√8` that is not a translate of `4P/√8` yields an
admissible torsion obstruction `x ∉ U` of order `n > 128`. -/
def AR_ObstructionOfNonCheckerboard : Prop :=
  ∀ X : Config, X.TranslationBounded → X.UnitGap → X.OnLambdaTranslate →
    ¬ X.IsFourPScaledTranslate → ∃ (x : E4) (n : ℕ), Obstruction x n ∧ 128 < n

/-- **Companion Input 2 (consequence of AR §2 (2)):** Every admissible torsion obstruction
`x ∉ U` has order strictly greater than `128`. -/
def AR_OrderGt128 : Prop :=
  ∀ (x : E4) (n : ℕ), Obstruction x n → 128 < n

/-- **Companion Input 3 (`AV` §§6–7):** Every admissible torsion obstruction avoids
both excluded root phase patterns (no root of phase `1/2`, and no two roots of inner
product `-1` both of phase `1/3` or both `-1/3`). -/
def AV_RootPhaseExclusions : Prop :=
  ∀ (x : E4) (n : ℕ), Obstruction x n → NoExcludedRootPatterns x

/-- Scalar centered phase mean square over primitive multiples of a phase of order `l ≥ 1`:
`(1/φ(l)) ∑_{(k,l)=1} ‖k/l‖²`. -/
def scalarMeanSq (l : ℕ) : ℝ :=
  (Nat.totient l : ℝ)⁻¹ *
    ∑ k ∈ (Finset.Icc 1 l).filter (fun k => Nat.Coprime k l),
      (min ((k : ℝ) / l) (1 - (k : ℝ) / l)) ^ 2

/-- **Companion Input 4 (`AV` §8, planar estimates and their proof):** Rank-1 and rank-2 projection estimates in the
absence of the two excluded root phase patterns, together with the AV §8 scalar phase
mean-square formula and the AV §8 reduction of `d_S^2(x) ≤ 19/180` from the `1/10`
scalar mean-square bound on phases of order dividing `hS` with a prime factor `p ≥ 5`.
(In AV §8 this reduction is applied at squarefree orders; §2 proves the `1/10`
scalar bound for all orders divisible by `p ≥ 5`, extending `19/180` to general orders.) -/
def AV_Rank12AndScalarMean : Prop :=
  -- (a) Rank-1 general and root bounds
  (∀ (x : E4) (n : ℕ) (v : E4), 1 < n → TorusOrder x n → NoExcludedRootPatterns x →
    v ∈ D4 → v ≠ 0 →
      ProjDistSqLe {v} x n (1 / (4 * ‖v‖ ^ 2)) ∧
      (v ∈ D4Roots → ProjDistSqLe {v} x n (1 / 18))) ∧
  -- (b) Rank-2 general bound 17/144
  (∀ (x : E4) (n : ℕ) (S : Set E4), 1 < n → TorusOrder x n → NoExcludedRootPatterns x →
    (∃ u₁ u₂ : E4, u₁ ∈ D4 ∧ u₂ ∈ D4 ∧ LinearIndependent ℝ ![u₁, u₂] ∧
      S = {v | ∃ c₁ c₂ : ℤ, v = (c₁ : ℝ) • u₁ + (c₂ : ℝ) • u₂}) →
      ProjDistSqLe S x n (17 / 144)) ∧
  -- (c) AV §8 exact formula for the centered phase mean square at order l > 1
  (∀ l : ℕ, 1 < l →
    let Rl : ℝ := ∏ p ∈ l.primeFactors, (1 - (p : ℝ))
    let Jl : ℝ := Rl / ((l : ℝ) * (Nat.totient l : ℝ))
    scalarMeanSq l = (1 / 12 : ℝ) +
      if l % 2 = 1 then -Jl / 12
      else if 4 ∣ l then Jl / 6
      else (∏ p ∈ (l / 2).primeFactors, (1 - (p : ℝ))) /
        (6 * ((l / 2 : ℕ) : ℝ) * (Nat.totient (l / 2) : ℝ))) ∧
  -- (d) AV §8 rank-2 bound 19/180 from the scalar mean square bound ≤ 1/10 on orders dividing hS
  (∀ (x : E4) (n : ℕ) (S : Set E4) (hS : ℕ), 1 < n → TorusOrder x n → NoExcludedRootPatterns x →
    (∃ u₁ u₂ : E4, u₁ ∈ D4 ∧ u₂ ∈ D4 ∧ LinearIndependent ℝ ![u₁, u₂] ∧
      S = {v | ∃ c₁ c₂ : ℤ, v = (c₁ : ℝ) • u₁ + (c₂ : ℝ) • u₂}) →
    RestrictedOrder S x hS → (∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ p ∣ hS) →
    (∀ l : ℕ, l ∣ hS → (∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ p ∣ l) → scalarMeanSq l ≤ 1 / 10) →
    ProjDistSqLe S x n (19 / 180))

/-- **Companion Input 5 (from the argument in AV §8):** Rank-3 compressed subgroup `K = {v ∈ S : s v·x ∈ ℤ}`
of covolume `2R` and **squarefree** restricted order `s = rad(h)`, together with the
adjoined lattice `L' = K* + ℤ(s/M)y` of covolume `1/(2RM)` for any squarefree divisor
`M ∣ s` of 1..3 distinct primes `≥ 5`. Because `K` has squarefree order `s`, every
rank-2 section `J ⊂ K` has squarefree restricted order dividing `s`, so AV §8's squarefree
`19/180` bound applies directly when `d < M`. -/
def AV_TransverseCompression : Prop :=
  ∀ (x : E4) (n : ℕ) (w : E4) (h : ℕ) (c : ℝ),
    1 < n → TorusOrder x n → NoExcludedRootPatterns x →
    PrimitiveInP w →
    let S : Set E4 := {v ∈ D4 | ⟪v, w⟫_ℝ = 0}
    RestrictedOrder S x h → ProjDistSqGe S x n c →
    let s := rad h
    let R : ℝ := ((h / s : ℕ) : ℝ) * ‖w‖
    -- (1) Volume geometry in compressed subgroup K of covolume 2R (reduced basis a, b, δ, Δ, ε)
    (∃ (a b : ℕ) (δ ε d1 d2 : ℝ),
      Even a ∧ 2 ≤ a ∧ Even b ∧ a ≤ b ∧
      (3 / 4 : ℝ) * (a : ℝ) ≤ δ ∧ (b : ℝ) ≤ δ + (a : ℝ) / 4 ∧
      0 < ε ∧ (a : ℝ) * δ * ε = 4 * R ^ 2 ∧
      d1 ≤ (if a = 2 then 1 / 18 else 1 / (4 * (a : ℝ))) ∧
      c ≤ d1 + 1 / (2 * δ) ∧
      c ≤ d2 + 1 / (4 * ε) ∧
      (a = 2 → b = 2 → d2 ≤ 1 / 9 ∧ (a : ℝ) * δ ≤ 4) ∧
      (a = 2 → b = 4 → d2 ≤ 17 / 144 ∧ (a : ℝ) * δ ≤ 8) ∧
      (a = 2 → b = 6 → d2 ≤ 10 / 99 ∧ (a : ℝ) * δ ≤ 12) ∧
      (a = 4 → b = 4 → d2 ≤ 1 / 9 ∧ (a : ℝ) * δ ≤ 16) ∧
      (a = 4 → b = 6 → d2 ≤ 5 / 48 ∧ (a : ℝ) * δ ≤ 24) ∧
      (a = 4 → b = 8 → d2 ≤ 3 / 32 ∧ (a : ℝ) * δ ≤ 32) ∧
      (a = 6 → d2 ≤ 1 / 12)) ∧
    -- (2) Adjoined lattice for any squarefree product M ∣ s of 1..3 distinct primes ≥ 5:
    (∀ Pset : Finset ℕ, Pset ⊆ largePrimes h → 1 ≤ Pset.card → Pset.card ≤ 3 →
      let M : ℕ := ∏ p ∈ Pset, p
      let Q : ℝ := R * (M : ℝ)
      ∃ (d : ℕ) (t dJ : ℝ),
        d ∣ M ∧ 0 < t ∧ t ^ 3 ≤ 1 / (2 * Q ^ 2) ∧
        let j := d.primeFactors.card
        let Δ := 4 * R ^ 2 * (d : ℝ) ^ 2 * t
        c ≤ dJ + ((j + 1 : ℕ) : ℝ) ^ 2 * t / 4 ∧
        (d = M → dJ ≤ 17 / 144) ∧
        (d < M → dJ ≤ 19 / 180) ∧
        (36 ≤ Δ → dJ ≤ 1 / 16 + 1 / Δ))

/-- Gram matrix `G_{ij} = ⟪b i, b j⟫_ℝ` of a tuple of vectors in `ℝ⁴`. -/
def gramMatrix {k : ℕ} (b : Fin k → E4) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => ⟪b i, b j⟫_ℝ

/-- **Companion Input 6 (`G` §6.3):** Sharp Hermite lattice minimum bounds in
dimensions 2, 3, and 4: every rank-`k` lattice `∑ ℤ b_i ⊂ ℝ⁴` contains a nonzero vector
whose squared norm satisfies `r² ≤ (4/3) det(G)` (`k = 2`), `r³ ≤ 2 det(G)` (`k = 3`),
and `r² ≤ 2 √(det G)` (`k = 4`, i.e. `r⁴ ≤ 4 det(G)`). -/
def G_LatticeMinBounds : Prop :=
  (∀ b : Fin 2 → E4, LinearIndependent ℝ b →
    ∃ c : Fin 2 → ℤ, c ≠ 0 ∧
      3 * (‖∑ i : Fin 2, (c i : ℝ) • b i‖ ^ 2) ^ 2 ≤ 4 * (gramMatrix b).det) ∧
  (∀ b : Fin 3 → E4, LinearIndependent ℝ b →
    ∃ c : Fin 3 → ℤ, c ≠ 0 ∧
      (‖∑ i : Fin 3, (c i : ℝ) • b i‖ ^ 2) ^ 3 ≤ 2 * (gramMatrix b).det) ∧
  (∀ b : Fin 4 → E4, LinearIndependent ℝ b →
    ∃ c : Fin 4 → ℤ, c ≠ 0 ∧
      (‖∑ i : Fin 4, (c i : ℝ) • b i‖ ^ 2) ^ 4 ≤ 4 * (gramMatrix b).det)

/-- **Companion Input 7 (`G` Theorem 2):** High-density Gaussian energy transfer from
classification of unit-gap translated vague limits. -/
def G_GapReduction : Prop := GapReduction

/-- **Companion Input 8 (`H` Theorem 2):** Rigidity from one sufficiently large regular ball. -/
def H_OneBallRigidity : Prop := ∃ e₀ r₀ : ℝ, 0 < e₀ ∧ 0 < r₀ ∧ OneBall e₀ r₀

/-- **Companion Input 9 (from B §2, piecewise-affine chart at scale `√8`):** For every
`η > 0`, there exists `ε > 0` such that any nonempty locally finite grid `V` with
`1/2 - ε ≤ d₁ ≤ d₂₄ ≤ 1/2 + ε` at every site admits a bijection `Y : E4 ≃ E4` mapping
`Λ` onto `V` whose piecewise-affine extension and inverse are `(1 + η)`-Lipschitz on
every unit step (`dist p q ≤ 1`). (§6 derives the global `(1 ± η)` distance
distortion by straight-segment subdivision.) -/
def B_LocalChart : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧
    ∀ V : Set E4, GridRegular V ε →
      ∃ Y : E4 ≃ E4,
        (∀ x : E4, Y x ∈ V ↔ x ∈ Lambda) ∧
        (∀ p q : E4, dist p q ≤ 1 → dist (Y p) (Y q) ≤ (1 + η) * dist p q) ∧
        (∀ p q : E4, dist p q ≤ 1 → dist (Y.symm p) (Y.symm q) ≤ (1 + η) * dist p q)

/-! ## 6. Three Explicit Finite Integer-Check Hypotheses (§§2, 4, 5) -/

/-- Exact §2 grouped integer coefficient `P_m` (`0 ≤ m ≤ 50`) for a surviving triple `(W, b, b₄, h, u)`
and `(c, l)` as specified in AV §8 and §2. Given `v ∈ d4Box5`, `k = (v · W) / 2` and
`j_v` is the integer inner product of the section coordinates of `v - k b₄` with `u`. -/
def sec2GroupedCoeff (W : Fin 4 → ℤ) (b : Fin 3 → Fin 4 → ℤ) (b4 : Fin 4 → ℤ)
    (h : ℕ) (u : Fin 3 → ℤ) (c : ℕ) (l : ℤ) (m : ℕ) : ℤ :=
  let B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun r s => dot4 (b r) (b s)
  let detB := det3 B
  -- Compute integer coordinates i_r of v - k b4 via Cramer's rule on Gram matrix B:
  -- dot4 (b s) (v - k b4) = ∑ r, B s r * i_r, so detB * i_r = (adj B * rhs)_r
  ∑ v ∈ d4Box5,
    let k := dot4 v W / 2
    if k.natAbs = c * m then
      let wv : Fin 4 → ℤ := fun t => v t - k * b4 t
      let rhs : Fin 3 → ℤ := fun s => dot4 (b s) wv
      let c00 := B 1 1 * B 2 2 - B 1 2 * B 2 1
      let c01 := -(B 1 0 * B 2 2 - B 1 2 * B 2 0)
      let c02 := B 1 0 * B 2 1 - B 1 1 * B 2 0
      let c10 := -(B 0 1 * B 2 2 - B 0 2 * B 2 1)
      let c11 := B 0 0 * B 2 2 - B 0 2 * B 2 0
      let c12 := -(B 0 0 * B 2 1 - B 0 1 * B 2 0)
      let c20 := B 0 1 * B 1 2 - B 0 2 * B 1 1
      let c21 := -(B 0 0 * B 1 2 - B 0 2 * B 1 0)
      let c22 := B 0 0 * B 1 1 - B 0 1 * B 1 0
      let i0 := (c00 * rhs 0 + c01 * rhs 1 + c02 * rhs 2) / detB
      let i1 := (c10 * rhs 0 + c11 * rhs 1 + c12 * rhs 2) / detB
      let i2 := (c20 * rhs 0 + c21 * rhs 1 + c22 * rhs 2) / detB
      let jv := i0 * u 0 + i1 * u 1 + i2 * u 2
      cTable v * ramanujanSum h (jv + (k / (c : ℤ)) * l)
    else 0

/-- **Section 2 line certificate.** The search supplies witnesses in the indicated
boxes. The certificate does not depend on the order of the search or its tie breaks.
For every canonical primitive direction `W` (`|W|² ≤ 336`) and order `2 ≤ h < 1800`
satisfying the §2 bounds (`R² ≤ 84`, `Rp < 50`, `Rpq < 300`, `≤ 2` primes `≥ 5`, `h|w| < 1800`),
there is a section basis of `D₄ ∩ W^⊥` such that every normalized triple either
has a projected lift below `31/250`, exhibits an excluded root pattern, or
admits a fourth basis vector and satisfies these integer sign checks.
- The constant term is negative.
- for every `1 ≤ c ≤ 50` with all prime factors dividing `h` and every `0 ≤ l < hc` with
  `gcd(l, c) = 1`, the bound `H = ⌊(∑_{m=1}^{50} m |P_m|) / (-P₀)⌋` is at most 74.
  Every `1 ≤ e ≤ 6 H`
  with `φ(e) ≤ H`, `gcd(e, h) = 1`, and `hce > 128` has strictly negative integer numerator
  `P₀ φ(e) + ∑_{m=1}^{50} P_m (φ(e) / φ(e / gcd(e, m))) μ(e / gcd(e, m)) < 0`. -/
def Section2LineCheck : Prop :=
  ∀ (W : Fin 4 → ℤ) (h : ℕ),
    CanonicalDirW W 336 → 2 ≤ h → h < 1800 →
    let s := rad h
    let rInt := h / s
    (rInt : ℤ) ^ 2 * dot4 W W ≤ 336 ∧
    (largePrimes h).card ≤ 2 ∧
    (∀ p ∈ h.primeFactors, ((rInt * p : ℕ) : ℤ) ^ 2 * dot4 W W < 4 * 50 ^ 2) ∧
    (∀ p ∈ largePrimes h, ∀ q ∈ largePrimes h, p ≠ q →
      ((rInt * p * q : ℕ) : ℤ) ^ 2 * dot4 W W < 4 * 300 ^ 2) ∧
    (h : ℤ) ^ 2 * dot4 W W < 4 * 1800 ^ 2 →
    ∃ b : Fin 3 → Fin 4 → ℤ,
      IsSectionBasis W b ∧ (∀ r i, |b r i| ≤ 10) ∧
      let B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun r s => dot4 (b r) (b s)
      ∀ u : Fin 3 → ℤ, NormalizedTriple h u →
        TransverseLiftRejected B h u 31 250 ∨
        TransverseRootRejected B h u ∨
        (∃ b4 : Fin 4 → ℤ, (∀ i, |b4 i| ≤ 10) ∧
         (∑ i : Fin 4, b4 i) % 2 = 0 ∧ dot4 b4 W = 2 ∧
         sec2GroupedCoeff W b b4 h u 1 0 0 < 0 ∧
         ∀ c : ℕ, 1 ≤ c → c ≤ 50 → c.primeFactors ⊆ h.primeFactors →
           ∀ l : ℕ, l < h * c → Nat.Coprime l c →
             let P := fun m : ℕ => sec2GroupedCoeff W b b4 h u c (l : ℤ) m
             let H : ℕ := ((∑ m ∈ Finset.Icc (1 : ℕ) 50, (m : ℤ) * |P m|) / (-P 0)).toNat
             H ≤ 74 ∧
             ∀ e : ℕ, 1 ≤ e → e ≤ 6 * H → Nat.totient e ≤ H → Nat.Coprime e h → 128 < h * c * e →
               P 0 * (Nat.totient e : ℤ) +
                 ∑ m ∈ Finset.Icc (1 : ℕ) 50,
                   P m * ((Nat.totient e / Nat.totient (e / Nat.gcd e m) : ℕ) : ℤ) *
                     (ArithmeticFunction.moebius (e / Nat.gcd e m) : ℤ) < 0)

/-- **Section 4 small-direction certificate.**
For every canonical primitive direction `W` (`|W|² ≤ 16`) and order `2 ≤ h < 450` with
`h² |W|² < 4 · 450²` and `35 | h ∨ 55 | h ∨ 65 | h`, there is a section basis `b` of `D₄ ∩ W^⊥`
in the search box such that every normalized triple fails the lift or root test. -/
def Section4SmallDirCheck : Prop :=
  ∀ (W : Fin 4 → ℤ) (h : ℕ),
    CanonicalDirW W 16 → 2 ≤ h → h < 450 →
    (h : ℤ) ^ 2 * dot4 W W < 4 * 450 ^ 2 →
    (35 ∣ h ∨ 55 ∣ h ∨ 65 ∣ h) →
    ∃ b : Fin 3 → Fin 4 → ℤ, IsSectionBasis W b ∧ (∀ r i, |b r i| ≤ 10) ∧
      let B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun r s => dot4 (b r) (b s)
      ∀ u : Fin 3 → ℤ, NormalizedTriple h u →
        TransverseLiftRejected B h u 49 400 ∨
        TransverseRootRejected B h u

/-- **Section 5 integer sign certificate.**
For every qualifying order `n` (`129 ≤ n < 9000`), divisor `b` within `Sec5DivisorBound`,
and surviving canonical tuple `a`, the exact integer Ramanujan numerator is strictly negative. -/
def Section5FinalCheck : Prop :=
  ∀ (n b : ℕ) (a : Fin 4 → ℤ),
    Sec5OrderQualifies n → Sec5DivisorBound n b → Sec5SurvivingTuple n b a →
    sec5Numerator n a < 0

/-! ## 7. Main Theorem Predicates (version 1.00) -/

/-- **Order Lemma** (§1 & §§2–4). -/
def OrderLemmaStmt : Prop :=
  ∀ (x : E4) (n : ℕ), Obstruction x n → OrderLemmaBounds n

/-- **Theorem 1** (§1 & §5): strict negativity of `A(x)` at every admissible
torsion point outside `U`, and rigidity of translation-bounded unit-gap configurations on translates of `Λ = D/√8`. -/
def Theorem1Stmt : Prop :=
  (∀ (x : E4) (n : ℕ), Admissible x n → ¬ InU x → PrimAvg x n < 0) ∧
  (∀ X : Config, X.TranslationBounded → X.UnitGap → X.OnLambdaTranslate →
    X.IsFourPScaledTranslate ∧ X.Rigid)

/-- In a translation-bounded unit-gap configuration, one radius-`R` patch near
one rigid copy of `Λ` forces global congruence to `D₄`. -/
def OnePatchStmt : Prop :=
  ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧
    ∀ X : Config, X.TranslationBounded → X.UnitGap →
      (∃ c : E4, PatchNearLambda X R δ c) → X.Rigid

/-- At centered density 1/2, `L`-recurrent `(R+1, δ)`-patches near rigid copies of `Λ`
give Gaussian comparison for small positive rates, with rigidity at periodic equality. -/
def RecurrentPatchesStmt : Prop :=
  ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧
    ∀ L : ℝ, 0 < L →
      ∃ a₀ : ℝ, 0 < a₀ ∧
        ∀ X : Config, X.HalfDensity →
          (∀ z : E4, ∃ c : E4, dist z c ≤ L ∧ PatchNearLambda X (R + 1) δ c) →
          ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a

/-- Theorem 2 gives Gaussian comparison for sufficiently small positive rates for arbitrary
nonnegative integer occupations of any sufficiently regular deformed density-32 grid
with motions of at most `ε` and final centered density `1/2`, with periodic equality forcing
congruence to `D₄`. -/
def Theorem2Stmt : Prop :=
  ∃ ε a₀ : ℝ, 0 < ε ∧ 0 < a₀ ∧
    ∀ V : Set E4, GridRegular V ε →
      ∀ X : Config, FromGridWithMotion V ε X → X.HalfDensity →
        ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a

end AllOrdersGap

namespace AllOrdersGap.Paper

/-- Given the AR cutoff, AV bounds, G minima and §2 and §4 searches, every obstruction order `n`
has at most 3 distinct prime divisors ≥ 5, satisfies `m < 440` (no prime ≥ 5),
`mp < 440`, `mpq < 880`, `mpqr < 1500`, and `128 < n < 9000`. -/
theorem order_lemma
    (hAR2 : AR_OrderGt128)
    (hAVr : AV_RootPhaseExclusions)
    (hAV12 : AV_Rank12AndScalarMean)
    (hAVc : AV_TransverseCompression)
    (hGmin : G_LatticeMinBounds)
    (hSec2 : Section2LineCheck)
    (hSec4 : Section4SmallDirCheck) : OrderLemmaStmt := by sorry

/-- Theorem 1 uses AR, AV, G minima and all three searches. Every admissible torsion point `x ∉ U` has
`A(x) < 0`, and every translation-bounded unit-gap counting measure on a translate
of `Λ = D/√8` is a translate of `4P/√8` (isometric to `D₄`), with no period or
spectral-order restriction. -/
theorem theorem1
    (hAR1 : AR_ObstructionOfNonCheckerboard)
    (hAR2 : AR_OrderGt128)
    (hAVr : AV_RootPhaseExclusions)
    (hAV12 : AV_Rank12AndScalarMean)
    (hAVc : AV_TransverseCompression)
    (hGmin : G_LatticeMinBounds)
    (hSec2 : Section2LineCheck)
    (hSec4 : Section4SmallDirCheck)
    (hSec5 : Section5FinalCheck) : Theorem1Stmt := by sorry

/-- Given the inputs of Theorem 1 and H, there exist `R, δ > 0` such that any
translation-bounded unit-gap counting measure whose sites in one radius-`R` ball
all lie within `δ` of some rigid copy of `Λ` is congruent to `D₄`. -/
theorem one_patch
    (hAR1 : AR_ObstructionOfNonCheckerboard)
    (hAR2 : AR_OrderGt128)
    (hAVr : AV_RootPhaseExclusions)
    (hAV12 : AV_Rank12AndScalarMean)
    (hAVc : AV_TransverseCompression)
    (hGmin : G_LatticeMinBounds)
    (hH : H_OneBallRigidity)
    (hSec2 : Section2LineCheck)
    (hSec4 : Section4SmallDirCheck)
    (hSec5 : Section5FinalCheck) : OnePatchStmt := by sorry

/-- Assume the one-patch inputs and G transfer. At centered density `1/2`, for each fixed
`L > 0`, recurrent `(R + 1, δ)`-patches with centers within `L` of every point give Gaussian
comparison for small positive rates and rigidity at periodic equality. Orientations may vary. -/
theorem recurrent_patches
    (hAR1 : AR_ObstructionOfNonCheckerboard)
    (hAR2 : AR_OrderGt128)
    (hAVr : AV_RootPhaseExclusions)
    (hAV12 : AV_Rank12AndScalarMean)
    (hAVc : AV_TransverseCompression)
    (hGmin : G_LatticeMinBounds)
    (hGred : G_GapReduction)
    (hH : H_OneBallRigidity)
    (hSec2 : Section2LineCheck)
    (hSec4 : Section4SmallDirCheck)
    (hSec5 : Section5FinalCheck) : RecurrentPatchesStmt := by sorry

/-- Theorem 2 uses the recurrence inputs and the B chart. For small positive rates the Gaussian comparison holds for arbitrary
nonnegative integer occupations of any sufficiently regular deformed density-32 grid
with motions of at most `ε` and final centered density `1/2`, with periodic equality forcing
congruence to `D₄`. -/
theorem theorem2
    (hAR1 : AR_ObstructionOfNonCheckerboard)
    (hAR2 : AR_OrderGt128)
    (hAVr : AV_RootPhaseExclusions)
    (hAV12 : AV_Rank12AndScalarMean)
    (hAVc : AV_TransverseCompression)
    (hGmin : G_LatticeMinBounds)
    (hGred : G_GapReduction)
    (hH : H_OneBallRigidity)
    (hB : B_LocalChart)
    (hSec2 : Section2LineCheck)
    (hSec4 : Section4SmallDirCheck)
    (hSec5 : Section5FinalCheck) : Theorem2Stmt := by sorry

end AllOrdersGap.Paper
