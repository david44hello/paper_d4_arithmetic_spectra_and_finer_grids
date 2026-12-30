-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.LocalB
public import HalfGrid.Sampling
public import HalfGrid.Coupling
public import HalfGrid.Transfer
public import HalfGrid.Regularity
public import HalfGrid.Boundary
public import HalfGrid.Frames

@[expose] public section
namespace HalfGrid
noncomputable section
open Filter
open scoped Topology

/-- Smallness requirements on the grid tolerance and the smoothing scale.
These are chosen before the configuration or the Gaussian rate is given. -/
structure Scale (C τ ε : ℝ) (L : ℕ) : Prop where
  frame : 0 < C
  tol : 0 < τ
  tiny : τ ≤ 1/1000
  side : 0 < L
  product : τ * L ≤ 1
  sep : τ + 1 / (L : ℝ) ≤ refThreshold C
  near : refBound C * (τ + 1 / (L : ℝ)) * 441 ≤ ε
  motion : 22 * τ ≤ ε
  pos : 0 < ε
  small : ε < 1

variable {C τ ε : ℝ} {L : ℕ} {X : Config}

theorem Scale.dist (s : Scale C τ ε L) : τ ≤ 1/100 := s.tiny.trans (by norm_num)

/-- An assignment in checkerboard coordinates, retaining the two densities separately. -/
structure Placement (τ : ℝ) (X : Config) where
  F : E ≃ₜ E
  b : X.Site → G
  dist : Distortion τ F
  grid : SetHasDensity (Set.range fun x : G => F ((1/2 : ℝ) • embed x)) 8
  move : ∀ i, ‖X.pos i - F ((1/2 : ℝ) • embed (b i))‖ ≤ τ
  particles : X.HasDensity (1/2)

namespace Placement

variable (A : Placement τ X)

def cells := Ω A.F
def pop := kept X A.F A.b
def counts (r : ℝ) := occ (A.pop r) A.b
def N (r : ℝ) := size (A.cells r)
def loss (r : ℝ) := J (A.cells r) (A.counts r)
def weight (r : ℝ) := A.loss r / A.N r
def energy (a r : ℝ) := listEnergy a (A.pop r) X.pos

theorem admissible (h : τ ≤ 1/100) : Admissible A.cells A.counts :=
  sample_admissible h A.dist A.grid A.move A.particles

theorem negligible (h : τ ≤ 1/100) :
    Tendsto (fun r => coordBoundary (A.cells r) / A.N r) atTop (𝓝 0) :=
  coord_boundary_small h A.dist A.grid

theorem negligible_weighted (h : τ ≤ 1/100) (hL : 0 < L)
    {g : G → ℝ} (hg : Summable g) (hg0 : ∀ v, 0 ≤ g v) :
    Tendsto (fun r => (∑' v, g v * outsideError (A.cells r)
      (raw (A.cells r) (A.counts r)) L v) / A.N r) atTop (𝓝 0) :=
  tsum_mul_outsideError_div_card_tendsto (D := A.cells)
    (s := fun r => raw (A.cells r) (A.counts r)) (Ω_boundary_tendsto h A.dist A.grid)
    (fun r _ hd => rawLabel_zero_of_notMem (A.counts r) labelVec hd)
    (fun r => norm_raw_le (A.cells r) (A.counts r)) hL hg hg0

theorem weight_nn (r : ℝ) : 0 ≤ A.weight r :=
  div_nonneg (defect_nn _ _ _ _) (Nat.cast_nonneg _)

theorem to_conclusion (s : Scale C τ ε L) (hB : PeriodicB ε) (a : ℝ) (ha : 0 < a)
    (c : ℝ) (hc : 0 < c)
    (he : ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop,
      theta a + c * A.weight r - η ≤ A.energy a r / A.N r) :
    Conclusion X a := by
  have hN : ∀ᶠ r in atTop, 0 < A.N r := (A.admissible s.dist).pos
  have hr : Tendsto (fun r => A.N r / (X.window r).card) atTop (𝓝 1) := by
    have hr := density_div (Ω_density s.dist A.dist A.grid) A.particles (by norm_num)
    rwa [div_self (by norm_num : (1/2 : ℝ) ≠ 0)] at hr
  have hrest := restore_normalize X a A.pop (Eventually.of_forall
    (kept_subset_window X A.F A.b)) A.N hN hr A.weight A.weight_nn c hc (by
      intro η hη
      filter_upwards [he η hη, hN] with r he' hr'
      exact (le_div_iff₀ hr').mp he')
  obtain ⟨B, _, hir⟩ := irregular_count_bound X A.F A.b s.pos s.small s.tol s.dist
    s.motion A.dist A.move A.particles A.grid
  exact transfer X A.particles a ε ha hB A.weight A.weight_nn (c/2) B (half_pos hc) hrest hir

/-- A reference list for each cropped ball. -/
structure References (C : ℝ) (L : ℕ) where
  data : ∀ r, RefData C τ L (A.cells r) (A.counts r)
  chart : ∀ r, (data r).F = A.F
  link : ∀ r, Linked (A.pop r) A.b X.pos (data r)

theorem references (s : Scale C τ ε L) (O : E → E ≃ₗᵢ[ℝ] E)
    (hO : ∀ x u : E, ‖A.F (x+u) - A.F x - O x u‖ ≤ C * τ * (1+‖u‖)^2)
    (hd : ∀ x v u : E, ‖O (x+v) u - O x u‖ ≤ C * τ * (1+‖v‖)^2 * ‖u‖) :
    Nonempty (A.References C L) := by
  have hh (r : ℝ) : ∃ P : RefData C τ L (A.cells r) (A.counts r),
      P.F = A.F ∧ Linked (A.pop r) A.b X.pos P :=
    construct_reference C τ L s.tol A.F A.dist O hO hd
      (kept_in_cells X A.F A.b r) (fun i _ => A.move i)
  choose P hp hlink using hh
  exact ⟨P, hp, hlink⟩

variable {A} (Z : A.References C L)

def References.energy (a r : ℝ) := listEnergy a (A.cells r) (Z.data r).zSite

theorem References.lower (s : Scale C τ ε L) (hB : LocalInput ε) (a : ℝ) (ha : 0 < a) :
    ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop, (theta a - η) * A.N r ≤ Z.energy a r := by
  apply hB.listEnergy_lower s.pos s.small a ha A.cells (fun r => (Z.data r).zSite)
    (Ω_density s.dist A.dist A.grid) (Ω_boundary_tendsto s.dist A.dist A.grid)
  · intro r d hd
    apply (Z.data r).zSite_ball s.tol s.dist s.side
    rw [Z.chart]
    exact (mem_Ω.mp hd).le
  · intro r d v _ hv
    refine (ref_distance (Z.data r) s.frame s.tol s.side d v).trans (le_trans ?_ s.near)
    have ht := s.tol
    have hf := refBound_pos s.frame
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [norm_nonneg (embed v)]
  · intro r d v hv
    have hne : v ≠ 0 := by rintro rfl; norm_num at hv
    exact ((Z.data r).zSite_separation s.frame s.tol s.dist s.side s.sep d hne).2

end Placement
end
end HalfGrid
