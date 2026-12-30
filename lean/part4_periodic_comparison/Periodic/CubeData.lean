-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

public import Periodic.Quantize
public import Periodic.Comparison
public import Periodic.Average

@[expose] public section
noncomputable section
namespace Periodic

open MeasureTheory
open scoped Classical RealInnerProductSpace

namespace Cell

def cubeCenter : E4 := WithLp.toLp 2 (fun _ : Fin 4 => (1 : ℝ) / 2)

theorem unitCube_nonempty : unitCube.Nonempty :=
  ⟨0, fun _ => ⟨le_rfl, zero_lt_one⟩⟩

variable (X : Cell)

@[simp]
theorem mem_cubeOcc (shift : E4) (o : X.Occ) :
    o ∈ X.cubeOcc shift ↔ X.shifted shift o ∈ unitCube := by
  simp [cubeOcc]

theorem neighborBound_mem (o : X.Occ) (j : ℕ) :
    X.neighborBound o j ∈ X.neighborRadii o j := by
  let f : Fin j → X.Occ := fun i => X.trialOther o i.val
  let d : Fin j → ℝ := fun i => ‖X.posAt (f i) - X.posAt o‖
  have hd : ∀ i ∈ (Finset.univ : Finset (Fin j)), 0 ≤ d i :=
    fun _ _ => norm_nonneg _
  refine ⟨Finset.sum_nonneg hd, f, ?_, fun i =>
    ⟨?_, Finset.single_le_sum hd (Finset.mem_univ i)⟩⟩
  · intro i k he
    have h := congrArg (fun p : X.Occ => p.2 0) he
    change o.2 0 + (i.val : ℤ) + 1 = o.2 0 + (k.val : ℤ) + 1 at h
    exact Fin.ext (by omega)
  · intro he
    have h := congrArg (fun p : X.Occ => p.2 0) he
    change o.2 0 + (i.val : ℤ) + 1 = o.2 0 at h
    omega

theorem neighborRadii_nonempty (o : X.Occ) (j : ℕ) :
    (X.neighborRadii o j).Nonempty :=
  ⟨_, X.neighborBound_mem o j⟩

theorem nthDistance_isGLB (o : X.Occ) (j : ℕ) :
    IsGLB (X.neighborRadii o j) (X.nthDistance o j) := by
  let A := X.neighborRadii o j ∩ Set.Icc 0 (X.neighborBound o j)
  have hR := X.neighborBound_mem o j
  have hm : X.neighborBound o j ∈ A := ⟨hR, hR.1, le_rfl⟩
  have hne : A.Nonempty := ⟨_, hm⟩
  have hb : BddBelow A := ⟨0, fun _ h => h.2.1⟩
  change IsGLB (X.neighborRadii o j) (sInf A)
  constructor
  · intro r hr
    rcases le_total r (X.neighborBound o j) with h | h
    · exact csInf_le hb ⟨hr, hr.1, h⟩
    · exact (csInf_le hb hm).trans h
  · intro a ha
    exact le_csInf hne fun _ h => ha h.1

theorem nthDistance_nonneg (o : X.Occ) (j : ℕ) :
    0 ≤ X.nthDistance o j :=
  (X.nthDistance_isGLB o j).2 (show 0 ∈ lowerBounds (X.neighborRadii o j)
    from fun _ h => h.1)

def shiftProb (A : E4 → Prop) : ℝ :=
  X.shiftMean fun shift => if A shift then 1 else 0

def positiveInts : Set ℝ := {x | ∃ n : ℤ, 0 < n ∧ x = n}

theorem positiveInts_nonempty : positiveInts.Nonempty :=
  ⟨1, 1, by norm_num, by norm_num⟩

def eventBall (L₀ : ℝ) : Set E4 :=
  Metric.closedBall cubeCenter (L₀ / 2 + 1)

/-- Translation affects membership in the ball and preserves pair distances. -/
def localPair (L₀ : ℝ) (shift : E4) (P : ℝ → Prop) : Prop :=
  ∃ p q : X.Occ, p ≠ q ∧
    X.shifted shift p ∈ eventBall L₀ ∧ X.shifted shift q ∈ eventBall L₀ ∧
    P ‖X.posAt p - X.posAt q‖

def F (L₀ : ℝ) (shift : E4) : Prop :=
  X.localPair L₀ shift fun r => 0.0001 < Metric.infDist (r ^ 2) positiveInts

def closePair (L₀ : ℝ) (shift : E4) : Prop :=
  X.localPair L₀ shift fun r => r ≤ 0.70

/-- The recovered grid translates together with the list. -/
def offGrid (L₀ : ℝ) (L : Rotation) (c shift : E4) : Prop :=
  ∃ o : X.Occ, X.shifted shift o ∈ eventBall L₀ ∧ ¬ InP (L (X.posAt o - c))

def prF (L₀ : ℝ) : ℝ := X.shiftProb (X.F L₀)

def prClosePair (L₀ : ℝ) : ℝ := X.shiftProb (X.closePair L₀)

def prOffGrid (L₀ : ℝ) (L : Rotation) (c : E4) : ℝ :=
  X.shiftProb (X.offGrid L₀ L c)

theorem F_imp_closePair_or_offGrid (L₀ : ℝ) (L : Rotation) (c shift : E4)
    (hf : X.F L₀ shift) :
    X.closePair L₀ shift ∨ X.offGrid L₀ L c shift := by
  obtain ⟨p,q,hpq,hp,hq,hbad⟩ := hf
  by_cases h : ‖X.posAt p - X.posAt q‖ ≤ 0.70
  · exact Or.inl ⟨p,q,hpq,hp,hq,h⟩
  right
  by_contra hoff
  have hg (o : X.Occ) (ho : X.shifted shift o ∈ eventBall L₀) :
      InP (L (X.posAt o - c)) := by
    by_contra hn
    exact hoff ⟨o,ho,hn⟩
  obtain ⟨n,hn⟩ := ((hg p hp).sub (hg q hq)).norm_sq_int
  rw [← map_sub, sub_sub_sub_cancel_right, LinearIsometryEquiv.norm_map] at hn
  have hnpos : 0 < (n : ℝ) := by
    rw [← hn]
    exact sq_pos_of_pos (by linarith [lt_of_not_ge h])
  have hi : ‖X.posAt p - X.posAt q‖ ^ 2 ∈ positiveInts :=
    ⟨n, by exact_mod_cast hnpos, hn⟩
  change 0.0001 < Metric.infDist (‖X.posAt p - X.posAt q‖ ^ 2) positiveInts at hbad
  rw [Metric.infDist_zero_of_mem hi] at hbad
  norm_num at hbad

/-- The nonzero reciprocal modes through radius `r`. -/
def Bstar (r : ℝ) : ℝ :=
  ∑' v : {v : E4 // X.dualPeriod v ∧ 0 < ‖v‖ ∧ ‖v‖ ≤ r},
    ‖X.amplitude v.val‖ ^ 2

theorem Bstar_nonneg (r : ℝ) : 0 ≤ X.Bstar r :=
  tsum_nonneg fun _ => sq_nonneg _

def ΔT (T : ℝ) : ℝ := X.Δ (Real.pi ^ 2 / T)

end Cell
end Periodic
end
