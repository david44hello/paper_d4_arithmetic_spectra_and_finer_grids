-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Lattice counting definitions adapted from D4Crystallization under Apache 2.0.
module

public import Mathlib

/-!
# Periodic Gaussian comparison from changes in squared distances

The four principal statements and two auxiliary finiteness statements appear here
with open proofs for comparison. The separate solution imports the complete proofs.
Occurrences are indexed, so repeated positions contribute separately.
-/

@[expose] public section
noncomputable section
namespace Periodic
open MeasureTheory Filter Finset
open scoped ENNReal Classical Topology RealInnerProductSpace Real FourierTransform

section CountingData

abbrev E4 := EuclideanSpace ℝ (Fin 4)

abbrev Index := Fin 4 → ℤ

abbrev Frame := Module.Basis (Fin 4) ℝ E4

variable (b : Module.Basis (Fin 4) ℝ E4)

/-- The lattice vector `∑ n_i b_i`. -/
def per (n : Fin 4 → ℤ) : E4 := ∑ i, n i • b i

theorem finite_near (z : E4) (r : ℝ) : {d : Fin 4 → ℤ | ‖per b d - z‖ ≤ r}.Finite := by
  sorry

/-- The volume of a cell. -/
def cellVol : ℝ := (volume (ZSpan.fundamentalDomain b)).toReal

/-- The indices of the points of the class of `a` in the ball of radius `ρ`. -/
def classIdx (a : E4) (ρ : ℝ) : Finset (Fin 4 → ℤ) := (finite_near b (-a) ρ).toFinset.filter fun n => ‖a + per b n‖ < ρ

end CountingData

section ModuloData

def Near (t x : ℝ) : Prop := ∃ n : ℤ, |x - n| ≤ t

end ModuloData

section SampleData

/-- Indexed representatives. Distinct indices may give exactly the same coset. -/
structure Cell where
  b : Frame
  m : ℕ
  pos : 0 < m
  rep : Fin m → E4

namespace Cell
variable (X : Cell)

/-- Density one half, expressed using the half-open fundamental parallelepiped. -/
def Half : Prop := cellVol X.b = 2 * X.m

def K : AddSubgroup E4 := (Submodule.span ℤ (Set.range X.b)).toAddSubgroup

def Site (x : E4) : Prop := ∃ i, x - X.rep i ∈ X.K

def Covers (r : ℝ) : Prop := ∀ x : E4, ∃ v ∈ X.K, ‖x - v‖ ≤ r

def IsRadius (r : ℝ) : Prop := IsLeast {s | X.Covers s} r

def pt (i : Fin X.m) (k : Index) := X.rep i + per X.b k

def window (R : ℝ) (i : Fin X.m) := classIdx X.b (X.rep i) R

def pop (R : ℝ) : ℝ := ∑ i, ((X.window R i).card : ℝ)

/-- All ordered pairs of occurrences in the ball, with the population squared below. -/
def failures (Pass : E4 → E4 → Prop) (R : ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k ∈ X.window R i, ∑ l ∈ X.window R j,
    if Pass (X.pt i k) (X.pt j l) then (0:ℝ) else 1

def rate (Pass : E4 → E4 → Prop) (R : ℝ) : ℝ := X.failures Pass R / (X.pop R)^2

def defect (Pass : E4 → E4 → Prop) := liminf (X.rate Pass) atTop

end Cell

end SampleData

section QuantizeData

def Whole (x : ℝ) := ∃ z : ℤ, x = z

def dot2 (v w : E4) : ℝ := 2 * ⟪v,w⟫

def Absolute (t : ℝ) (p y : E4) : Prop := Near t (‖p-y‖ ^ 2)

namespace Cell
variable (X : Cell) {r t : ℝ}

def Step (r t : ℝ) (p y : E4) : Prop :=
  ∀ z, X.Site z → ‖z-p‖ ≤ 2*r → Near t (‖z-y‖^2 - ‖p-y‖^2)

def Mixed : Prop := ∀ x, X.Site x → ∀ y, X.Site y → ∀ w ∈ X.K, Whole (dot2 (x-y) w)

def Integral : Prop := ∀ w ∈ X.K, Whole (‖w‖^2)

end Cell

end QuantizeData

section ResiduesData

namespace Cell
variable (X : Cell) {r t : ℝ} {p y x a b : E4}

def Good (θ : ℝ) (y : E4) := ∀ x, X.Site x → Absolute θ x y

def badMass (θ : ℝ) : ℝ :=
  ∑ i, (1 / (X.m : ℝ)) * (if X.Good θ (X.rep i) then (0:ℝ) else 1)

/-- Section 2. Any covering bound suffices when t < 1/12 and the step failure fraction is below 1/2. -/
theorem proposition (hr : X.Covers r) (ht : t < 1/12)
    (h : X.defect (X.Step r t) < 1/2) :
    X.Integral ∧ X.Mixed ∧
    (∀ θ, Tendsto (X.rate (Absolute θ)) atTop (𝓝 (X.defect (Absolute θ)))) ∧
    (∀ θ, Tendsto (X.rate (X.Step r θ)) atTop (𝓝 (X.defect (X.Step r θ)))) ∧
    X.defect (Absolute (2*t)) ≤ X.defect (X.Step r t) ^ 2 ∧
    1 - X.defect (X.Step r t) ≤ 1 - X.badMass (2*t) := by
  sorry

end Cell

end ResiduesData

section AverageData

variable {ι : Type*} [Fintype ι]

/-- The normalized Fourier sum, with phases measured in cycles. -/
def phaseAverage (t : ι → ℝ) : ℂ :=
  (∑ i, Complex.exp (Complex.ofReal (2 * π * t i) * Complex.I)) /
    Complex.ofReal (Fintype.card ι)

end AverageData

section ParityData

abbrev E := EuclideanSpace ℝ (Fin 4)

def InP (p : E) : Prop :=
  (∀ i, ∃ n : ℤ, p i = n) ∨
  (∀ i, ∃ n : ℤ, p i = n + (1 : ℝ) / 2)

end ParityData

section DualData

def InD (z : E4) : Prop :=
  ∃ n : Fin 4 → ℤ, (∀ i, z i = n i) ∧ Even (∑ i, n i)

end DualData

section ComparisonData

abbrev Rotation := E4 ≃ₗᵢ[ℝ] E4

def eta : ℝ := 1 / 10^6

def checkerEnergy (a : ℝ) : ℝ :=
  ∑' v : {z : E4 // InD z ∧ z ≠ 0}, Real.exp (-a * ‖v.val‖ ^ 2)

def thetaD (a : ℝ) := 1 + checkerEnergy a

def checkerMixture (μ : Measure {a : ℝ // 0 < a}) :=
  ∫⁻ a, ENNReal.ofReal (checkerEnergy a.val) ∂μ

namespace Cell
variable (X : Cell)

abbrev Occ := Fin X.m × Index

/-- Each index translates independently. -/
def posAt (o : X.Occ) := X.pt o.1 o.2

def Rigid : Prop := Function.Injective X.posAt ∧
  ∃ (L : Rotation) (c : E4), ∀ x, X.Site x ↔ InD (L (x-c))

def InGrid : Prop := ∃ (L : Rotation) (c : E4), ∀ x, X.Site x → InP (L (x-c))

def Retained (f : ℝ) : Prop :=
  ∃ (L : Rotation) (c : E4) (T : Finset (Fin X.m)),
    (∀ v ∈ X.K, InP (L v)) ∧
    (∀ i ∈ T, InP (L (X.rep i - c))) ∧ f * X.m ≤ (T.card : ℝ)

def d := X.defect (Absolute eta)

def J (r : ℝ) := X.defect (X.Step r (eta/2))

/-- The representative and the translate together determine the occurrence to omit. -/
def energy (a : ℝ) : ℝ :=
  (∑ i, ∑ j, ∑' k : Index, if i = j ∧ k = 0 then (0:ℝ)
    else Real.exp (-a * ‖X.rep i - X.pt j k‖ ^ 2)) / X.m

def mixture (μ : Measure {a : ℝ // 0 < a}) :=
  ∫⁻ a, ENNReal.ofReal (X.energy a.val) ∂μ

def contacts (s : ℝ) : ℝ :=
  (∑ i, ∑ j, ∑' k : Index, if ¬ (i = j ∧ k = 0) ∧ ‖X.rep i - X.pt j k‖ = s
      then (1 : ℝ) else 0) / X.m

def Charged := 9 * X.contacts 0 + 2 * X.contacts 1 ≤ 1.8

def Comparison : Prop :=
  ∀ a : ℝ, 0 < a → checkerEnergy a ≤ X.energy a ∧ (X.energy a = checkerEnergy a → X.Rigid)

def MixtureComparison : Prop :=
  ∀ μ : Measure {a : ℝ // 0 < a}, μ ≠ 0 → checkerMixture μ ≠ ∞ →
    checkerMixture μ ≤ X.mixture μ ∧ (X.mixture μ = checkerMixture μ → X.Rigid)

end Cell

end ComparisonData

section GeometryData

def IntegralNorms (H : AddSubgroup E4) := ∀ x ∈ H, Whole (‖x‖^2)

end GeometryData

section BlocksData

variable {m k : ℕ}

/-- Ordered edges indexed by simplex and by two different vertices. -/
def simplexEdges (m k : ℕ) : Finset (Fin m × Fin k × Fin k) :=
  univ.filter fun e => e.2.1 ≠ e.2.2

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The displacement from the first vertex to the second. -/
def simplexDiff (v : Fin m → Fin k → G) (e : Fin m × Fin k × Fin k) : G :=
  v e.1 e.2.2 - v e.1 e.2.1

end BlocksData

section RowsData

/-- The ten rows of AK §3, indexed by simplex size `k`, number of
components used `m`, and covolume lower bound `V₀`, respectively.
The first row writes (7/4)^(3/2) as √((7/4)^3). -/
inductive AKRow : ℕ → ℕ → ℝ → Prop where
  | a1       : AKRow 2 1 (Real.sqrt ((7 / 4 : ℝ) ^ 3) / Real.sqrt 2)
  | a1_sq    : AKRow 2 2 (3 * Real.sqrt 3 / 4)
  | a2       : AKRow 3 1 (9 / 8)
  | a1_cube  : AKRow 2 3 (Real.sqrt 5 / 2)
  | a2_a1    : AKRow 3 1 (Real.sqrt 15 / 4)
  | a3       : AKRow 4 1 (Real.sqrt 10 / 4)
  | a2_a1_sq : AKRow 3 1 (Real.sqrt 3 / 2)
  | a2_sq    : AKRow 3 2 (3 / 4)
  | a3_a1    : AKRow 4 1 (1 / Real.sqrt 2)
  | a4       : AKRow 5 1 (Real.sqrt 5 / 4)

end RowsData

section ObservationData

/-- An orthogonal copy of the even-sum lattice in the subgroup. -/
def HasChecker (H : AddSubgroup E4) := ∃ L : Rotation, ∀ z, InD z → L.symm z ∈ H

/-- The simplex data of AK Section 3, with distinct directed edge differences
in the lattice itself. They need not stay distinct in a period quotient. -/
def HasSimplex (H : AddSubgroup E4) :=
  ∃ (k m : ℕ) (V₀ : ℝ) (v : Fin m → Fin k → H), AKRow k m V₀ ∧
    V₀ ≤ ZLattice.covolume H.toIntSubmodule ∧
    (∀ e ∈ simplexEdges m k, ‖(simplexDiff v e).val‖ = 1) ∧
    Set.InjOn (simplexDiff v) (simplexEdges m k : Set _)

/-- The no-unit case of the second covolume lemma, AM Section 4. -/
def SecondCovolume : Prop :=
  ∀ H : AddSubgroup E4, DiscreteTopology H → Submodule.span ℝ (H : Set E4) = ⊤ →
    IntegralNorms H → ZLattice.covolume H.toIntSubmodule < Real.sqrt 5 →
    (∀ v ∈ H, v ≠ 0 → 2 ≤ ‖v‖ ^ 2) → HasChecker H

/-- Unit-root alternatives from AK Section 3, with D contained in Z⁴ and P. -/
def UnitRootClassification : Prop :=
  ∀ H : AddSubgroup E4, DiscreteTopology H → Submodule.span ℝ (H : Set E4) = ⊤ →
    IntegralNorms H → (∃ v ∈ H, ‖v‖ = 1) →
    (∃ L : Rotation, ∀ z : E4, (∀ i, ∃ n : ℤ, z i = (n:ℝ)) → L.symm z ∈ H) ∨ HasSimplex H

end ObservationData

section RatesData

/-- AJ with the coincident-occurrence charge of AM Section 2, only at one rate. -/
def CompetitiveCharge : Prop :=
  ∀ X : Cell, X.Half → ∀ a, 0 < a → X.energy a ≤ checkerEnergy a → X.Charged

/-- AH Theorem 1 on the undeformed grid. -/
def ExactGridComparison : Prop := ∀ X : Cell, X.Half → X.InGrid → X.Comparison

/-- Real part of the dual checkerboard theta series, with cycle frequencies. -/
def Q (a : ℝ) (ξ : E4) : ℝ :=
  ∑' x : {v : E4 // InP v},
    Real.exp (-a * ‖x.val‖^2) * Real.cos (2 * Real.pi * ⟪x.val, ξ⟫)

/-- The minimum bound and the four-class average from AH Sections 2 and 3. -/
def TranslatedTheta : Prop :=
  ∀ a : ℝ, 0 < a → ∃ u : ℝ, 0 < u ∧ (∀ ξ, u ≤ Q a ξ) ∧
    thetaD a = Q a 0 / 4 + 3*u/4

end RatesData

section GapDefinitions

/-- A locally finite list. Distinct indices may occupy the same position. -/
structure Cloud where
  ι : Type
  countable : Countable ι
  pos : ι → E4
  finite_ball : ∀ (R : ℝ) (x : E4), {i | pos i ∈ Metric.ball x R}.Finite

namespace Cloud
def rho : ℝ := 1 / 2

variable (X : Cloud)

def μ : Measure E4 := Measure.sum fun i => Measure.dirac (X.pos i)

def window (R : ℝ) (x : E4) : Finset X.ι :=
  (X.finite_ball R x).toFinset

def count (R : ℝ) (x : E4) : ℕ := (X.window R x).card

def TranslationBounded : Prop :=
  ∃ M : ℕ, ∀ x : E4, X.count 1 x ≤ M

/-- The Fourier support is compact and contained in the open unit ball.
Mathlib's real Fourier transform uses cycle frequencies. -/
def GapTest (f : SchwartzMap E4 ℂ) : Prop :=
  HasCompactSupport (𝓕 (f : E4 → ℂ)) ∧
    tsupport (𝓕 (f : E4 → ℂ)) ⊆ Metric.ball (0 : E4) 1

/-- The counting measure agrees with density one half on the gap tests. -/
def UnitGap : Prop :=
  ∀ f : SchwartzMap E4 ℂ, GapTest f →
    Integrable (fun x => f x) X.μ ∧
      (∫ x, f x ∂X.μ) = (rho : ℂ) * (∫ x, f x)

/-- A rigid checkerboard has multiplicity one at every occupied position. -/
def Rigid : Prop :=
  Function.Injective X.pos ∧
    ∃ (L : Rotation) (c : E4), ∀ x, x ∈ Set.range X.pos ↔ InD (L (x - c))

/-- Ordered pairs of occurrences with both endpoints inside the sampling ball. -/
def failures (R : ℝ) (x : E4) : ℕ :=
  (((X.window R x).product (X.window R x)).filter fun p =>
    ¬ Absolute eta (X.pos p.1) (X.pos p.2)).card

def fraction (R : ℝ) (x : E4) : ℝ :=
  (X.failures R x : ℝ) / (X.count R x : ℝ) ^ 2

/-- The centered quantity is obtained by taking `center := fun _ => 0`. -/
def d (center : ℝ → E4) : ℝ :=
  liminf (fun R => X.fraction R (center R)) atTop

end Cloud

end GapDefinitions

section TransportData

namespace Cloud
/-- A finite partial matching covering both open balls.
Partners may lie outside their respective balls. -/
def Matches (X Y : Cloud) (c : E4) (R ε : ℝ) : Prop :=
  ∃ M : Finset (X.ι × Y.ι),
    Set.InjOn Prod.fst (M : Set (X.ι × Y.ι)) ∧
    Set.InjOn Prod.snd (M : Set (X.ι × Y.ι)) ∧
    (∀ e ∈ M, ‖X.pos e.1 - c - Y.pos e.2‖ < ε) ∧
    (∀ i, ‖X.pos i - c‖ < R → ∃ j, (i,j) ∈ M) ∧
    (∀ j, ‖Y.pos j‖ < R → ∃ i, (i,j) ∈ M)

def ConvergesOnBalls (X : ℕ → Cloud) (c : ℕ → E4) (Y : Cloud) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, (X n).Matches Y (c n) R ε

end Cloud

end TransportData

section LocalData

namespace Cloud
/-- AA Corollary 4, used with the weaker explicit lower bound. -/
def Separation : Prop := ∀ X : Cloud, X.TranslationBounded → X.UnitGap →
  ∀ i j : X.ι, i ≠ j → 0.73 < ‖X.pos i-X.pos j‖

/-- AA Section 2 compactness for arbitrary recentrings, expressed by local
matching of occurrences with their multiplicities. -/
def GapCompact : Prop := ∀ (X : ℕ → Cloud) (c : ℕ → E4),
  (∀ n, (X n).TranslationBounded) → (∀ n, (X n).UnitGap) →
  ∃ (φ : ℕ → ℕ) (Y : Cloud), StrictMono φ ∧ Y.TranslationBounded ∧ Y.UnitGap ∧
    ConvergesOnBalls (X ∘ φ) (c ∘ φ) Y

/-- AK Theorem 2, which uses the smaller tolerance 10⁻¹⁰ on one ball. -/
def TinyBall : Prop := ∃ R : ℝ, 0 < R ∧ ∀ X : Cloud, X.TranslationBounded → X.UnitGap →
  ∀ c : E4, (∀ i ∈ X.window R c, ∀ j ∈ X.window R c, i ≠ j →
     ∃ k : ℤ, 0 < k ∧ |‖X.pos i-X.pos j‖ ^ 2 - k| ≤ 1 / 10^10) → X.Rigid

end Cloud

end LocalData

section CubeDefinitions

namespace Cell
abbrev DPoint := {z : E4 // InD z}

def unitCube : Set E4 := {x | ∀ i, 0 ≤ x i ∧ x i < 1}

def cubeWindow : Set E4 := {x | Metric.infDist x unitCube ≤ 20}

variable (X : Cell)

def shifted (shift : E4) (o : X.Occ) : E4 := X.posAt o + shift

/-- The two projections of the matching are injective. Partners may lie
outside the window, and every point inside either window must be matched. -/
def goodCube (ε : ℝ) (shift : E4) : Prop :=
  ∃ (L : Rotation) (c : E4) (M : Finset (X.Occ × DPoint)),
    Set.InjOn Prod.fst (M : Set (X.Occ × DPoint)) ∧
    Set.InjOn Prod.snd (M : Set (X.Occ × DPoint)) ∧
    (∀ p ∈ M, ‖X.shifted shift p.1 - (c + L p.2.val)‖ < ε) ∧
    (∀ o : X.Occ, X.shifted shift o ∈ cubeWindow → ∃ z, (o,z) ∈ M) ∧
    (∀ z : DPoint, c + L z.val ∈ cubeWindow → ∃ o, (o,z) ∈ M)

def badCube (ε : ℝ) (shift : E4) : Prop := ¬ X.goodCube ε shift

theorem finite_cubeOcc (shift : E4) :
    {o : X.Occ | X.shifted shift o ∈ unitCube}.Finite := by
  sorry

def cubeOcc (shift : E4) : Finset X.Occ :=
  (X.finite_cubeOcc shift).toFinset

/-- An injection from `Fin j` witnesses at least `j` distinct other
occurrences, including any coincident occurrences. -/
def neighborRadii (o : X.Occ) (j : ℕ) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ f : Fin j → X.Occ, Function.Injective f ∧
    ∀ i, f i ≠ o ∧ ‖X.posAt (f i) - X.posAt o‖ ≤ r}

def trialOther (o : X.Occ) (n : ℕ) : X.Occ :=
  (o.1, fun k => o.2 k + (n : ℤ) + 1)

def neighborBound (o : X.Occ) (j : ℕ) : ℝ :=
  ∑ i : Fin j, ‖X.posAt (X.trialOther o i.val) - X.posAt o‖

/-- Cut off at an explicitly admissible radius to take a bounded infimum. -/
def nthDistance (o : X.Occ) (j : ℕ) : ℝ :=
  sInf (X.neighborRadii o j ∩ Set.Icc 0 (X.neighborBound o j))

def strainAt (o : X.Occ) : ℝ :=
  ∑ i ∈ Finset.range 24, (X.nthDistance o (i+1) ^ 2 - 2) ^ 2

/-- Uniform translation over the half-open period parallelepiped. -/
def shiftMean (f : E4 → ℝ) : ℝ :=
  (∫ shift in ZSpan.fundamentalDomain X.b, f shift ∂volume) / cellVol X.b

/-- The term `b` of Section 6. The field `Cell.b` names the period basis. -/
def badWeight (ε : ℝ) : ℝ :=
  X.shiftMean fun shift =>
    if X.badCube ε shift then 1 + ((X.cubeOcc shift).card : ℝ) ^ 2 else 0

/-- Squared strain with the site normalization at density one half. -/
def S (ε : ℝ) : ℝ :=
  (X.shiftMean fun shift =>
    if X.goodCube ε shift then ∑ o ∈ X.cubeOcc shift, X.strainAt o else 0) /
      (1 / 2 : ℝ)

/-- Reciprocal lattice in cycle frequencies. -/
def dualPeriod (v : E4) : Prop := ∀ w ∈ X.K, Whole ⟪v,w⟫

def amplitude (v : E4) : ℂ :=
  phaseAverage (fun i : Fin X.m => ⟪v, X.rep i⟫)

/-- Normalized energy excess at `T = π²/a`, parametrized by the rate. -/
def Δ (a : ℝ) : ℝ :=
  let T := Real.pi ^ 2 / a
  (a / Real.pi) ^ 2 * (Real.exp T / T) * (X.energy a - checkerEnergy a)

end Cell

end CubeDefinitions

section ProbesData

namespace Cell
variable (X : Cell)

def asCloud : Cloud where
  ι := X.Occ
  countable := inferInstance
  pos := X.posAt
  finite_ball R x := by
    refine (Set.finite_iUnion fun i : Fin X.m =>
      (finite_near X.b (x - X.rep i) R).image (fun k => (i,k))).subset ?_
    rintro ⟨i,k⟩ h
    refine Set.mem_iUnion.mpr ⟨i,k,?_,rfl⟩
    change ‖per X.b k - (x-X.rep i)‖ ≤ R
    rw [show per X.b k - (x-X.rep i) = X.posAt (i,k)-x by rw [sub_eq_add_neg, neg_sub, ← add_sub_assoc, add_comm]; rfl]
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp h).le

def discrepancyAt (g : SchwartzMap E4 ℂ) (u y : E4) : ℝ :=
  ‖(∑' i, g (y - X.shifted u i)) - (1/2:ℂ) * (∫ z, g z)‖ ^ 2

def probe (g : SchwartzMap E4 ℂ) (u : E4) : ℝ :=
  ∫ y, (1+‖y‖)⁻¹ ^ 8 * X.discrepancyAt g u y

end Cell

abbrev Samples := {X : Cell // X.Half} × E4

/-- The compactness conclusion used in G Section 5.2 and AA Section 6.
A finite window match is the occurrence form of vague convergence. -/
def DeterminesGap (g : ℕ → SchwartzMap E4 ℂ) : Prop :=
  ∀ u : ℕ → Samples, (∀ i, Tendsto (fun n => (u n).1.val.probe (g i) (u n).2)
    atTop (𝓝 0)) → ∃ (φ : ℕ → ℕ) (Y : Cloud), StrictMono φ ∧
      Y.TranslationBounded ∧ Y.UnitGap ∧
      Cloud.ConvergesOnBalls (fun n => (u (φ n)).1.val.asCloud)
        (fun n => -(u (φ n)).2) Y

end ProbesData

section EstimateData

/-- Countable determining tests and the compactness statement used in G
Section 5.2 and AA Section 6. The first test controls the population. -/
def TestFamily : Prop :=
  ∃ g : ℕ → SchwartzMap E4 ℂ, DeterminesGap g ∧ (∀ i, Cloud.GapTest (g i)) ∧
    (∀ y, 0 ≤ (g 0 y).re) ∧ (∫ y, g 0 y) = 1 ∧
    ∃ c : ℝ, 0 < c ∧ ∀ y : E4, ‖y‖ ≤ 3 → c ≤ (g 0 y).re

/-- The Parseval identity in G (14) for a test supported in frequency
strictly inside the gap. -/
def PeriodicParseval : Prop :=
  ∀ (X : Cell), X.Half → ∀ g : SchwartzMap E4 ℂ, Cloud.GapTest g → ∀ y : E4,
    IntegrableOn (fun u => X.discrepancyAt g u y) (ZSpan.fundamentalDomain X.b) ∧
    X.shiftMean (fun u => X.discrepancyAt g u y) =
    (1/4:ℝ) * (∑' v : {v : E4 // X.dualPeriod v ∧ v ≠ 0},
      ‖𝓕 (g : E4 → ℂ) v.val * X.amplitude v.val‖^2)

end EstimateData

section AJphysicalData

namespace Cell
def rowSum (X : Cell) (g : E4 → ℝ) : ℝ :=
  (∑ i, ∑ j, ∑' k : Index, g (X.rep i - X.pt j k)) / X.m

end Cell

end AJphysicalData

section ReciprocalData

def ftReal (g : SchwartzMap E4 ℂ) (v : E4) : ℝ :=
  (𝓕 (g : E4 → ℂ) v).re

def residual (g : SchwartzMap E4 ℂ) (a : ℝ) (v : E4) : ℝ :=
  let T := Real.pi^2 / a
  Real.exp (T*(1-‖v‖^2)) / T - ftReal g v

abbrev NonzeroModes (X : Cell) := {v : E4 // X.dualPeriod v ∧ v ≠ 0}

def mode (X : Cell) (w : E4 → ℝ) (v : NonzeroModes X) :=
  w v.val * ‖X.amplitude v.val‖^2

/-- Standard periodic Poisson summation with ordered rows including self.
The zero mode is displayed separately. -/
def PeriodicPoisson : Prop :=
  ∀ X : Cell, X.Half → ∀ g : SchwartzMap E4 ℂ,
    (∀ z : E4, Summable (fun n : Index => (g (z - per X.b n)).re)) ∧
    Summable (mode X (ftReal g)) ∧
    X.rowSum (fun x => (g x).re) = 1/2 * (ftReal g 0 + ∑' v, mode X (ftReal g) v)

/-- The last fixed-scale row of AJ with the extra weight of AM Section 2. -/
def FixedTest : Prop :=
  ∃ (g : SchwartzMap E4 ℂ) (m : ℝ), 0 < m ∧
    (∀ x, 0 ≤ (g x).re) ∧ 9*m ≤ (g 0).re ∧
    (∀ x, ‖x‖ = 1 → 2*m ≤ (g x).re) ∧
    (∀ v, 1 ≤ ‖v‖ → ftReal g v < 0) ∧
    (1/2:ℝ)*ftReal g 0 < (g 0).re + 1.8*m

/-- Energy with the diagonal on D. -/
def signedD (g : SchwartzMap E4 ℂ) : ℝ :=
  ∑' v : Cell.DPoint, (g v.val).re

/-- G Sections 2 and 3 give the residual and the signed inequality.
The two diagonal-inclusive expansions are the periodic Fourier identities
from G Section 5.2. The residual vanishes off zero on the reciprocal of D. -/
def SignedKernels : Prop :=
  ∃ ε c₁ C₁ : ℝ, 0 < ε ∧ 0 < c₁ ∧ 0 ≤ C₁ ∧
    ∀ r : ℝ, 0 < r → r < 1 → ∃ c₃ T₁ : ℝ, 0 < c₃ ∧ ∀ a : ℝ, 0 < a →
      T₁ ≤ Real.pi^2/a → ∃ g : SchwartzMap E4 ℂ,
        (∀ v, 0 ≤ residual g a v) ∧
        (∀ v, ‖v‖ ≤ r → Real.exp (c₃*(Real.pi^2/a)) ≤ residual g a v) ∧
        (let T := Real.pi^2/a
         (a / Real.pi)^2 * (Real.exp T / T) * thetaD a - signedD g =
           1/2 * residual g a 0) ∧
        ∀ X : Cell, X.Half →
          c₁ * X.S ε - C₁ * X.badWeight ε ≤ X.rowSum (fun x => (g x).re) - signedD g ∧
          Summable (mode X (residual g a)) ∧
          (let T := Real.pi^2/a
           (a / Real.pi)^2 * (Real.exp T / T) * (1+X.energy a) -
             X.rowSum (fun x => (g x).re) =
             1/2 * (residual g a 0 + ∑' v, mode X (residual g a) v))

end ReciprocalData

section MainData

/-- Theorem 2. At density one half and charge at most 1.8, recover at least
1−250d for d ≤ 10⁻¹⁰, and all occurrences on one grid for J ≤ 0.005 at the covering radius. -/
theorem theorem2 (ham : SecondCovolume) (hak : UnitRootClassification)
    (X : Cell) (hh : X.Half) (hc : X.Charged) :
    (X.d ≤ 1 / 10^10 → X.Retained (1-250*X.d)) ∧
    (∀ r : ℝ, X.IsRadius r → X.J r > 0.005 ∨ (X.InGrid ∧ X.J r = 0)) := by
  sorry

/-- Theorem 1. At density one half and J ≤ 0.005 at the covering radius,
comparison is rigid at every positive rate and for nonzero positive mixtures
of finite benchmark energy. Single-rate loss needs no step bound, with 500 for d ≤ 10⁻¹⁰. -/
theorem theorem1 (ham : SecondCovolume) (hak : UnitRootClassification)
    (hc : CompetitiveCharge) (ha : ExactGridComparison) (ht : TranslatedTheta)
    (X : Cell) (hh : X.Half) :
    (∀ r : ℝ, X.IsRadius r → X.J r ≤ 0.005 → X.Comparison ∧ X.MixtureComparison) ∧
    (∀ a : ℝ, 0 < a →
      checkerEnergy a - 10^10 * X.d * thetaD a ≤ X.energy a ∧
      (X.d ≤ 1 / 10^10 → checkerEnergy a - 500 * X.d * thetaD a ≤ X.energy a)) := by
  sorry

end MainData

section TheoremThreeData

/-- Theorem 3. The obstruction holds for translation-bounded noncheckerboards
at the unit gap. The periodic estimate uses density one half, a positive rate
and sufficiently large T at the matching tolerance from G. -/
theorem theorem3 (ham : SecondCovolume) (hak : UnitRootClassification)
    (ha : Cloud.Separation) (hc : Cloud.GapCompact) (hk : Cloud.TinyBall)
    (ht : TestFamily) (hp : PeriodicParseval) (hP : PeriodicPoisson)
    (hAJ : FixedTest) (hG : SignedKernels) :
    ∃ c C T₀ ε : ℝ, 0 < c ∧ 0 < C ∧ 0 < T₀ ∧ 0 < ε ∧
      (∀ X : Cloud, X.TranslationBounded → X.UnitGap → ¬ X.Rigid →
        ∀ center : ℝ → E4, c ≤ X.d center) ∧
      (∀ X : Cell, X.Half → ∀ a : ℝ, 0 < a → T₀ ≤ Real.pi^2 / a →
        c * (X.badWeight ε + X.S ε) - C * X.d ≤ X.Δ a) := by
  sorry

end TheoremThreeData

end Periodic
