-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Base

@[expose] public section
noncomputable section
namespace OddGrids
open Real MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal Classical

/-- Basic analytic facts about lattice Gaussians, with no optimization hypotheses. -/
structure GaussianFacts : Prop where
  series : ∀ x : E4, ∀ b : ℝ, 0 < b →
    Summable (fun w : P4 => exp (-b * ‖x + (w : E4)‖^2))
  bounded : ∀ b : ℝ, 0 < b → ∃ C : ℝ, ∀ t, V b t ≤ C
  integrable : ∀ b : ℝ, 0 < b → ∀ μ : Measure E4, IsFiniteMeasure μ → Integrable (V b) μ

def factor (b : ℝ) : ℝ := 1/2 * (b / π)^2
def dualRate (k : ℕ) (a : ℝ) : ℝ := (k : ℝ) * π^2 / a
def wave (v t : E4) : ℝ := cos (2 * π * ⟪v,t⟫_ℝ)
def sine (v t : E4) : ℝ := sin (2 * π * ⟪v,t⟫_ℝ)

/-- Character orthogonality on the reciprocal torus and Gaussian Fourier coefficients.
The cosines at two opposite frequencies represent the same real function. -/
structure HaarData (H : Measure E4) : Prop where
  prob : IsProbabilityMeasure H
  reduced : Reduced H
  cc : ∀ v ∈ D4, ∀ w ∈ D4, (∫ t, wave v t * wave w t ∂H) =
    ((if w = v then (1:ℝ) else 0) + (if w = -v then (1:ℝ) else 0)) / 2
  sc : ∀ v ∈ D4, ∀ w ∈ D4, (∫ t, sine v t * wave w t ∂H) = 0
  poisson : ∀ b : ℝ, 0 < b → ∀ w ∈ D4,
    (∫ t, (factor b * V b t) * wave w t ∂H) = exp (-(π^2 / b) * ‖w‖^2)

/-- Weak sequential compactness on the torus, restricted to the tests used here.
Representatives need not converge as points of Euclidean space. -/
def WeakCompact : Prop :=
  ∀ ν : ℕ → Measure E4, (∀ n, IsFiniteMeasure (ν n)) → (∀ n, Reduced (ν n)) →
  (∃ C : ℝ, ∀ n, (ν n).real Set.univ ≤ C) →
    ∃ (φ : ℕ → ℕ) (μ : Measure E4), StrictMono φ ∧ IsFiniteMeasure μ ∧ Reduced μ ∧
      (∀ v ∈ D4, Tendsto (fun n => coeff (ν (φ n)) v) atTop (𝓝 (coeff μ v)) ∧
        Tendsto (fun n => ∫ t, sine v t ∂ν (φ n)) atTop (𝓝 (∫ t, sine v t ∂μ))) ∧
      ∀ b : ℝ, 0 < b → Tendsto (fun n => ∫ t, V b t ∂ν (φ n)) atTop (𝓝 (∫ t, V b t ∂μ))

def ThetaDuality : Prop :=
  ∀ a : ℝ, 0 < a → 1 + energyD4 a =
    1/2 * (π/a)^2 * (1 + energyD4 (π^2 / (2*a)))
end OddGrids
