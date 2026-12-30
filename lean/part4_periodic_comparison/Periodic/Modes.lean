-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Union
public import Periodic.RowLimit
public import Periodic.OccCounts
public import Periodic.UniformGrid
public import Periodic.Packing
public import Periodic.Average

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

open scoped Pointwise ComplexConjugate
attribute [local instance 1100] Finset.nsmul
namespace Cell
variable (X : Cell)

theorem budget_exists : Nonempty X.Budget := by
  obtain ⟨R,u,hR,hn,hm,hl⟩ := X.row_limit
  exact X.budget_of_limits R u hR hn hm hl

abbrev Torus := E4 ⧸ X.K
def proj : E4 →+ X.Torus := QuotientAddGroup.mk' X.K
def A (T : Finset (Fin X.m)) := T.image X.repClass - T.image X.repClass
def ball300 (T : Finset (Fin X.m)) := (300 : ℕ) • X.A T
def spanA (T : Finset (Fin X.m)) := AddSubgroup.closure (X.A T : Set X.Torus)

def Polar (v : E4) := ∀ w ∈ X.K, Whole (dot2 v w)

def polarGroup : AddSubgroup E4 where
  carrier := {v | X.Polar v}
  zero_mem' := fun _ _ => ⟨0, by simp [dot2]⟩
  add_mem' := by
    intro x y hx hy w hw
    simpa only [dot2, inner_add_left, mul_add] using (hx w hw).add (hy w hw)
  neg_mem' := by
    intro x hx w hw
    obtain ⟨n,hn⟩ := hx w hw
    exact ⟨-n, by rw [Int.cast_neg, ← hn]; simp [dot2]⟩

def ambient : AddSubgroup X.Torus := X.polarGroup.map X.proj

def PolarSlice (T : Finset (Fin X.m)) := ∀ v ∈ diffSet (X.slice T), X.Polar v

def wave (g : X.Torus) (z : E4) :=
  Complex.exp (Complex.ofReal (2 * Real.pi * dot2 g.out z) * Complex.I)

def power (T : Finset (Fin X.m)) (g : X.Torus) : ℝ :=
  ∑ i ∈ T, ∑ j ∈ T, (X.wave g (X.rep i - X.rep j)).re

lemma proj_eq (x y : E4) : X.proj x = X.proj y ↔ x-y ∈ X.K :=
  QuotientAddGroup.eq_iff_sub_mem

lemma proj_out (g : X.Torus) : X.proj g.out = g := Quotient.out_eq g

lemma wave_lift {x z : E4} (hz : X.Polar z) :
    X.wave (X.proj x) z =
      Complex.exp (Complex.ofReal (2 * Real.pi * dot2 x z) * Complex.I) := by
  have hw := (X.proj_eq _ _).mp (X.proj_out (X.proj x))
  obtain ⟨n,hn⟩ := hz _ hw
  have he : dot2 (X.proj x).out z = dot2 x z + n := by
    rw [← hn, dot2, dot2, dot2, inner_sub_right, real_inner_comm z (X.proj x).out, real_inner_comm z x]
    ring
  rw [wave, he, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [show Complex.ofReal (2 * Real.pi * n) * Complex.I =
    (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma mem_A_iff (T : Finset (Fin X.m)) (g : X.Torus) :
    g ∈ X.A T ↔ ∃ v ∈ diffSet (X.slice T), X.proj v = g := by
  constructor
  · intro h
    obtain ⟨_,ha,_,hb,rfl⟩ := Finset.mem_sub.mp h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    exact ⟨_,diff_mem (X.member hi) (X.member hj),map_sub X.proj _ _⟩
  · rintro ⟨_,⟨x,⟨i,hi,hi'⟩,y,⟨j,hj,hj'⟩,rfl⟩,rfl⟩
    rw [map_sub, (X.proj_eq _ _).mpr hi', (X.proj_eq _ _).mpr hj']
    exact Finset.sub_mem_sub (Finset.mem_image_of_mem X.repClass hi)
      (Finset.mem_image_of_mem X.repClass hj)

lemma spanA_le {T : Finset (Fin X.m)} (hp : X.PolarSlice T) :
    X.spanA T ≤ X.ambient := by
  apply (AddSubgroup.closure_le _).mpr
  intro g hg
  obtain ⟨v,hv,rfl⟩ := (X.mem_A_iff T g).mp hg
  exact ⟨v,hp v hv,rfl⟩

lemma ball300_le (T : Finset (Fin X.m)) : (X.ball300 T : Set X.Torus) ⊆ X.spanA T := by
  suffices h : ∀ n : ℕ, ∀ x ∈ n • X.A T, x ∈ X.spanA T from h 300
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    intro g hg
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hg
    exact (X.spanA T).add_mem (ih x hx) (AddSubgroup.subset_closure hy)

end Cell
end Periodic
