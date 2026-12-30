-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.BallRows
public import Periodic.MixKernel

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

open MeasureTheory
open scoped ENNReal
namespace Cell
variable (X : Cell)

/-- At any positive rate, counting both occurrences in the expanding ball gives
the complete row energy in the limit, omitting only the identical occurrence. -/
theorem gaussian_ball_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (X.ballRows (fun z => ENNReal.ofReal (Real.exp (-a * ‖z‖^2)))) atTop
      (𝓝 (ENNReal.ofReal (X.energy a))) := by
  rw [← X.gaussian_rows_eq_energy ha]
  exact X.ballRows_limit _

/-- The same double-window average works for arbitrary positive mixtures
and permits an infinite value. -/
theorem mixture_ball_limit (μ : Measure {a : ℝ // 0 < a}) :
    Tendsto (X.ballRows (mixtureKernel μ)) atTop (𝓝 (X.mixture μ)) := by
  rw [← X.mixture_rows_eq_mixture μ]
  exact X.ballRows_limit _

end Cell
end Periodic
