-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

public import Periodic.CubeData
public import Periodic.Transport
public import Periodic.Event
public import Periodic.CubeProof

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

open MeasureTheory

namespace Cell
variable (X : Cell)

theorem probe_nn (g : SchwartzMap E4 ℂ) (u : E4) : 0 ≤ X.probe g u := by
  apply integral_nonneg
  intro y
  unfold discrepancyAt
  positivity

def cubeCost (ε : ℝ) (u : E4) : ℝ :=
  if X.badCube ε u then 1 + ((X.cubeOcc u).card : ℝ)^2 else 0

end Cell

end Periodic
