-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Definitions
@[expose] public section
open UnitAddTorus
noncomputable section
namespace HalfGrid

def boxSum (H : Finset G) (f : G → ℝ) (x : G) : ℝ := ∑ h ∈ H, f (x + h)
def z (r : G) (t : Tor) : ℝ := ‖mFourier (r+r) t - 1‖^2
def cellSymbol (H : Finset G) (t : Tor) : ℝ := ‖∑ h ∈ H, mFourier h t‖^2
end HalfGrid
