-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Haar
public import OddGrids.Poisson
public import OddGrids.Series
public import OddGrids.Transfer
public import OddGrids.Density
public import OddGrids.Fejer
public import OddGrids.Grid

@[expose] public section
noncomputable section
namespace OddGrids
open Real MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal Classical

/-- For dense samples in expanding balls, convergence to the minimum
at a fixed positive rate makes every k-fold lattice shift recur
with normalized count tending to one on one common subsequence. -/
theorem equality_pairs {k : ℕ} (T : ComparisonTools k) : EqualityPairs k := by
  intro s hr hd a ha he
  obtain ⟨φ,μ,hφ,obs,hm,_,ht⟩ := minimizing_subsequence T hr hd ha he
  let _ := obs.finite
  refine ⟨φ,hφ,fun v hv => ?_⟩
  have hlim := obs.pairs _ (integer_multiple (k := k) hv)
  rw [coeff_torsion ht v hv, hm] at hlim
  exact hlim

theorem rigidity_of_periods {k : ℕ} (hk : Allowed k) (hm : MotifRigidity k)
    (X : Config) (hd : X.HalfDensity) (per : HasPeriods k X) :
    ∀ a : ℝ, 0 < a → X.energy a = reference a → X.Rigid := by
  obtain ⟨g,n,q,e,he⟩ := list_of_physicalPeriods hk (X := X) per
  have hpos : 0 < √(2 * (k:ℝ)) := by rcases hk with rfl|rfl <;> positivity
  have hcount := tendsto_nhds_unique (periodic_density q g _ hpos X e he) hd
  rw [div_eq_iff (pow_ne_zero 4 hpos.ne'), show 4 = 2*2 by norm_num,
    pow_mul, Real.sq_sqrt (by positivity)] at hcount
  have hn : (n:ℝ) = (k:ℝ)^2 := by linarith
  exact hm X n (by exact_mod_cast hn) g q e he

/-- Torus compactness and Poisson summation give the finite spectral argument
on either of the two grids. -/
theorem rigid_tools (O : ThreeO) (R : FiveR) {k : ℕ} (hk : Allowed k) :
    ComparisonTools k := by
  obtain ⟨H,hH⟩ := haar_data (kernel_series comb_poisson)
  exact comparison_tools gaussian_facts O R hH (theta_duality (kernel_series comb_poisson))
    (weak_compact continuous_V V_period) fejer_boxes hk (lattice_box_upper hk)

/-- Theorem, first paragraph, given the torus estimates in O and R and
their periodic rigidity theorems for the exact period shape. At every
positive rate the rigid grids satisfy the comparison at half density, with
periodic rigidity. For finite lists in balls with radii tending to infinity
and lower limiting density at least one half, convergence to the bound at a fixed rate forces density convergence
to one half and vanishing ordered collisions per occurrence. -/
theorem rigid_grid (O : ThreeO) (R : FiveR)
    (motif : ∀ k : ℕ, Allowed k → MotifRigidity k) :
    ∀ k : ℕ, Allowed k → ListClaim k ∧ GridClaim k := by
  intro k hk
  have T := rigid_tools O R hk
  have L := list_comparison T
  exact ⟨L,grid_of_lists hk L (equality_pairs T) periodicAverages
    (rigidity_of_periods hk (motif k hk))⟩
end OddGrids
