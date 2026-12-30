-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Tactic
@[expose] public section

namespace HalfGrid
noncomputable section

section
open MeasureTheory UnitAddTorus

/-- Root coordinates. An index represents a site of the half grid.
The undivided lattice occupies the indices of the form r + r. -/
abbrev G := Fin 4 → ℤ
abbrev Tor := UnitAddTorus (Fin 4)
abbrev E := EuclideanSpace ℝ (Fin 4)
abbrev FS (f : G → ℝ) := (Function.support f).Finite

def delta (r : G) (f : G → ℝ) (x : G) : ℝ := f (x + r) - f x
def sq (f : G → ℝ) : ℝ := ∑ᶠ x, (f x)^2
def collisions (n : G → ℕ) : ℝ := ∑ᶠ x, (n x : ℝ) * ((n x : ℝ) - 1)
def countR (n : G → ℕ) (x : G) : ℝ := n x
def centered (n : G → ℕ) (u : G → ℝ) (x : G) : ℝ := countR n x - u x / 16
def hat (f : G → ℝ) (t : Tor) : ℂ := ∑ᶠ x, (f x : ℂ) * mFourier x t
def spectral (R : C(Tor, ℝ)) (f : G → ℝ) : ℝ := ∫ t, R t * ‖hat f t‖^2

/-- A nonnegative multiplier vanishing precisely at the nonzero points of order two. -/
def Good (R : C(Tor, ℝ)) : Prop :=
  (∀ t, 0 ≤ R t) ∧ ∀ t, R t = 0 ↔ t + t = 0 ∧ t ≠ 0
def BasisRoots (S : Finset G) : Prop := ∀ i : Fin 4, Pi.single i 1 ∈ S
def Reps (H : Finset G) : Prop := ∀ x : G, ∃! h : G, h ∈ H ∧ ∃ d : G, x = h + (d+d)
end

/-- Cartesian coordinates in the simple root basis
`e₁ - e₂, e₂ - e₃, e₃ - e₄, e₃ + e₄` of D₄. -/
def d4Coords (x : G) : G :=
  ![x 0, x 1 - x 0, x 2 + x 3 - x 1, x 3 - x 2]

/-- The embedding into the undivided checkerboard lattice. -/
def embed (x : G) : E :=
  WithLp.toLp 2 fun i => (d4Coords x i : ℝ)

section
open Filter MeasureTheory
open scoped Topology ENNReal Classical

/-- Theta series of the checkerboard, including the origin. -/
def theta (a : ℝ) : ℝ := ∑' v : G, Real.exp (-a * ‖embed v‖ ^ 2)

/-- A locally finite counting measure. Indices distinguish occurrences even at coincident sites. -/
structure Config where
  Site : Type
  pos : Site → E
  finite : ∀ r : ℝ, {i | ‖pos i‖ < r}.Finite

def latticeShift (b : Fin 4 → E) (n : G) : E := ∑ i, (n i : ℝ) • b i

namespace Config

def window (X : Config) (r : ℝ) : Finset X.Site := (X.finite r).toFinset

def HasDensity (X : Config) (q : ℝ) : Prop :=
  Tendsto (fun r : ℝ => ((X.window r).card : ℝ) / volume.real (Metric.ball (0 : E) r))
    atTop (𝓝 q)

/-- Ordered pairs of distinct occurrences, normalized by the particle count. -/
def finiteEnergy (X : Config) (a r : ℝ) : ℝ :=
  ((X.window r).card : ℝ)⁻¹ *
    ∑ i ∈ X.window r, ∑ j ∈ (X.window r).erase i,
      Real.exp (-a * ‖X.pos i - X.pos j‖ ^ 2)

/-- Taking the lower limit in the extended nonnegative reals permits infinite energy. -/
def energy (X : Config) (a : ℝ) : ℝ≥0∞ :=
  liminf (fun r : ℝ => ENNReal.ofReal (X.finiteEnergy a r)) atTop

/-- A finite list of translates of one full lattice. Motif points may repeat. -/
def Periodic (X : Config) : Prop :=
  ∃ (b : Fin 4 → E) (m : ℕ) (p : Fin m → E) (e : Fin m × G ≃ X.Site),
    LinearIndependent ℝ b ∧ ∀ j n, X.pos (e (j, n)) = p j + latticeShift b n

def Rigid (X : Config) : Prop :=
  ∃ (g : E ≃ᵢ E) (e : X.Site ≃ G), ∀ i, X.pos i = g (embed (e i))

end Config

def Conclusion (X : Config) (a : ℝ) : Prop :=
  ENNReal.ofReal (theta a - 1) ≤ X.energy a ∧
    (X.Periodic → X.energy a = ENNReal.ofReal (theta a - 1) → X.Rigid)

def LocallyFiniteSet (V : Set E) : Prop :=
  ∀ r : ℝ, (V ∩ Metric.ball (0 : E) r).Finite

def SetHasDensity (V : Set E) (q : ℝ) : Prop :=
  LocallyFiniteSet V ∧
    Tendsto (fun r : ℝ => ((V ∩ Metric.ball (0 : E) r).ncard : ℝ) /
      volume.real (Metric.ball (0 : E) r)) atTop (𝓝 q)

/-- The first and twenty-fourth neighbor tests, with ties allowed. -/
def IsGridRegularSet (s ε : ℝ) (V : Set E) (x : E) : Prop :=
  x ∈ V ∧ (∀ y ∈ V, y ≠ x → s - ε ≤ dist x y) ∧
    ∃ S : Finset E, S.card = 24 ∧ ∀ y ∈ S, y ∈ V ∧ y ≠ x ∧ dist x y ≤ s + ε

/-- Each occurrence chooses a grid point. Empty fibers are allowed, and bounded
displacements together with local finiteness imply that all fibers are finite. -/
def SupportedOnGrid (V : Set E) (ε : ℝ) (X : Config) : Prop :=
  ∃ assign : X.Site → E, (∀ i, assign i ∈ V) ∧ ∀ i, ‖X.pos i - assign i‖ ≤ ε

def Eligible (ε : ℝ) (X : Config) : Prop :=
  X.HasDensity (1 / 2) ∧ ∃ V : Set E, SetHasDensity V 8 ∧
    (∀ x ∈ V, IsGridRegularSet (1 / Real.sqrt 2) ε V x) ∧ SupportedOnGrid V ε X

def MainResult : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ X : Config, Eligible ε X → ∀ a : ℝ, 0 < a → Conclusion X a

def Distortion (τ : ℝ) (F : E → E) : Prop :=
  ∀ x y : E, (1 - τ) * ‖x - y‖ ≤ ‖F x - F y‖ ∧ ‖F x - F y‖ ≤ (1 + τ) * ‖x - y‖

/-- Sufficiently tight neighbor bounds about `√2` make any nonempty locally finite set
an image of the checkerboard under an ambient homeomorphism of prescribed small distortion. -/
def ChartB : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ δ : ℝ, 0 < δ ∧
    ∀ W : Set E, W.Nonempty → LocallyFiniteSet W →
      (∀ x ∈ W, IsGridRegularSet (Real.sqrt 2) δ W x) →
      ∃ F : E ≃ₜ E, Distortion τ F ∧ Set.range (fun v : G => F (embed v)) = W

/-- At sufficiently small positive rates, the comparison and periodic rigidity hold
for small distortions and particle displacements of configurations with half-integral
squared distances, provided the resulting density is one half. -/
def SmallAW : Prop :=
  ∃ τ a₀ : ℝ, 0 < τ ∧ 0 < a₀ ∧
    ∀ Y : Config, (∀ i j, ∃ n : ℕ, dist (Y.pos i) (Y.pos j) ^ 2 = (n : ℝ) / 2) →
    ∀ F : E ≃ₜ E, Distortion τ F →
    ∀ X : Config, X.HasDensity (1 / 2) →
    ∀ e : X.Site ≃ Y.Site, (∀ i, ‖X.pos i - F (Y.pos (e i))‖ ≤ τ) →
    ∀ a : ℝ, 0 < a → a ≤ a₀ → Conclusion X a
end

section
open MeasureTheory

def window (Ω H : Finset G) : Finset G :=
  (Ω ×ˢ H).image fun p => p.1 + p.1 + p.2

def ind (W : Finset G) (x : G) : ℝ := if x ∈ W then 1 else 0

def variation (S : Finset G) (f : G → ℝ) : ℝ :=
  ∑ r ∈ S, sq (delta (r+r) f)
end

def mass (H : Finset G) (n : G → ℕ) (d : G) : ℝ :=
  ∑ h ∈ H, countR n (d+d+h)

def defect (Ω S H : Finset G) (n : G → ℕ) : ℝ :=
  collisions n + (∑ d ∈ Ω, (mass H n d - 1)^2) + ∑ r ∈ S, sq (delta (r+r) (countR n))

section
open UnitAddTorus

/-- The real Fourier series of the kernel. -/
def K (k : G → ℝ) (t : Tor) : ℝ :=
  ∑' v : G, k v * (mFourier v t).re
end

/-- Enumerate the shell in an integer box. The coordinate bound in
`mem_shell` shows that this box contains every vector of the given squared length. -/
def shell (j : ℕ) : Finset G :=
  (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(2*((j:ℤ)+1))) (2*((j:ℤ)+1))).filter
    fun v => ‖embed v‖ ^ 2 = (j : ℝ)

section
open UnitAddTorus MeasureTheory

def siteKernel (a : ℝ) (v : G) : ℝ := Real.exp (-(a/4) * ‖embed v‖^2)
def lowShell : Finset G := shell 2 ∪ shell 4
def shortShell : Finset G := lowShell ∪ shell 6

def shortWeight (v : G) : ℝ :=
  if v ∈ shell 2 then 1/2 else if v ∈ shell 4 then 1/4 else 1/8

def shellSeries (S : Finset G) (w : G → ℝ) (t : Tor) : ℝ :=
  ∑ v ∈ S, w v * (mFourier v t).re

def shortSymbol : C(Tor, ℝ) :=
  ⟨fun t => 2 + shellSeries shortShell shortWeight t, by unfold shellSeries; fun_prop⟩

/-- The three-shell polynomial satisfies `Good` and takes the value 32 at the origin. -/
def PolynomialInput : Prop := Good shortSymbol ∧ shortSymbol 0 = 32

/-- The pointwise bound of Parts III–VI for a single positive rate. The
coefficients may be chosen independently at each rate. -/
def PointwiseInput : Prop :=
  ∀ a : ℝ, 0 < a → ∃ (A : ℝ) (w : G → ℝ),
    0 < A ∧ (∀ v ∈ lowShell, 0 < w v) ∧ ∀ t : Tor,
      A + shellSeries lowShell w t ≤ K (siteKernel a) t ∧
      (K (siteKernel a) t = A + shellSeries lowShell w t ↔ t + t = 0 ∧ t ≠ 0)
end

section
variable {I : Type}

/-- Ordered Gaussian energy of a list, including its diagonal. -/
def listEnergy (a : ℝ) (Y : Finset I) (p : I → E) : ℝ :=
  ∑ i ∈ Y, ∑ j ∈ Y, Real.exp (-a * ‖p j - p i‖ ^ 2)
end

section
open Filter
open scoped Classical Topology

/-- The first and twenty-fourth neighbor tests on occurrences, allowing ties. -/
def Regular (ε : ℝ) (X : Config) (i : X.Site) : Prop :=
  (∀ j, j ≠ i → Real.sqrt 2 - ε ≤ dist (X.pos i) (X.pos j)) ∧
    ∃ S : Finset X.Site, S.card = 24 ∧
      ∀ j ∈ S, j ≠ i ∧ dist (X.pos i) (X.pos j) ≤ Real.sqrt 2 + ε
end

section
open Filter MeasureTheory
open scoped Topology Classical

/-- First and twenty-fourth neighbor tests on a finite list, counting ties separately. -/
def localRegular (ε : ℝ) (D : Finset G) (Z : G → E) (d : G) : Prop :=
  d ∈ D ∧ (∀ e ∈ D, e ≠ d → Real.sqrt 2 - ε ≤ ‖Z e - Z d‖) ∧
    ∃ S : Finset G, S.card = 24 ∧
      ∀ e ∈ S, e ∈ D ∧ e ≠ d ∧ ‖Z e - Z d‖ ≤ Real.sqrt 2 + ε

/-- For simple lists in expanding balls with limiting density one half and a vanishing
fraction of irregular sites, the lower limit of the energy per particle, including the
diagonal, is at least `theta a` at every positive rate. -/
def LocalInput (ε : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ D : ℝ → Finset G, ∀ Z : ℝ → G → E,
    (∀ᶠ r in atTop, Set.InjOn (Z r) (D r) ∧ ∀ d ∈ D r, ‖Z r d‖ < r) →
    Tendsto (fun r => ((D r).card : ℝ) / volume.real (Metric.ball (0 : E) r))
      atTop (𝓝 (1 / 2)) →
    Tendsto (fun r => (((D r).filter fun d => ¬ localRegular ε (D r) (Z r) d).card : ℝ) /
      (D r).card) atTop (𝓝 0) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ r in atTop,
      (theta a - δ) * ((D r).card : ℝ) ≤ listEnergy a (D r) (Z r)
end

section
open Filter
open scoped Classical Topology ENNReal

/-- The periodic equality assertion at a fixed regularity tolerance. -/
def PeriodicB (ε : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ X : Config, X.HasDensity (1 / 2) → X.Periodic →
    (∀ i, Regular ε X i) → X.energy a = ENNReal.ofReal (theta a - 1) → X.Rigid
end

section
open Filter
open scoped Topology

/-- Assume the chart, the local comparison and periodic rigidity at a shared tolerance
in `(0,1)`, the small-rate comparison with rigidity, and the two pointwise Fourier bounds.
One positive tolerance then works at every positive Gaussian rate.
On any locally finite density-eight grid whose first and twenty-fourth neighbor
distances lie within that tolerance of `1 / √2` everywhere, allow arbitrary nonnegative
integer occupations and move each particle by at most the same tolerance. At final
density one half the lower limit of the energy per particle, excluding self pairs,
is at least `theta a - 1`. Periodic equality forces congruence to the checkerboard. -/
theorem gaussian_optimality (hB : ChartB)
    (hlocal : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LocalInput ε ∧ PeriodicB ε)
    (hAW : SmallAW) (hp : PointwiseInput) (hp2 : PolynomialInput) : MainResult := by sorry
end

open MeasureTheory UnitAddTorus

/-- Fix a compact family of continuous nonnegative multipliers vanishing precisely
at the nonzero two-torsion points, a finite step set containing the coordinate basis,
and sixteen representatives modulo doubling. Uniformly over the family, finite cell
windows and finitely supported nonnegative integer counts, the defect is bounded by
a constant times the sum of collisions, centered spectral energy and the variation
of the window indicator under the doubled steps. Centering subtracts one sixteenth
of the window indicator. The target mass is one particle per sixteen-site cell. -/
theorem difference_lemma (K : Set C(Tor, ℝ)) (hK : IsCompact K)
    (hg : ∀ R ∈ K, Good R) (S H : Finset G) (hS : BasisRoots S) (hH : Reps H)
    (hc : H.card = 16) :
    ∃ C : ℝ, 0 < C ∧ ∀ R ∈ K, ∀ (Ω : Finset G) (n : G → ℕ), FS (countR n) →
      defect Ω S H n ≤ C * (collisions n + spectral R (centered n (ind (window Ω H))) +
        variation S (ind (window Ω H))) := by sorry
end
end HalfGrid
