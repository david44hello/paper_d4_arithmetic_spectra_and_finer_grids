-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

public import Periodic.Rates
public import Periodic.Roots

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

/-- The differences use all occurrences in a selected set of residue classes. -/
def diffSet (S : Set E4) : Set E4 := {v | ∃ p ∈ S, ∃ q ∈ S, p - q = v}

def generated (S : Set E4) := AddSubgroup.closure (diffSet S)

def ContainsD (S : Set E4) (L : Rotation) :=
  ∀ z, InD z → L.symm z ∈ generated S

def Paired (S : Set E4) (x : E4) := ∀ v ∈ diffSet S, Whole (dot2 x v)

lemma diff_mem {S : Set E4} {x y : E4} (hx : x ∈ S) (hy : y ∈ S) :
    x-y ∈ diffSet S := ⟨x,hx,y,hy,rfl⟩

lemma paired_span {S : Set E4} {x : E4} (h : Paired S x) :
    ∀ v ∈ generated S, Whole (dot2 x v) := by
  intro v hv
  refine AddSubgroup.closure_induction (p := fun u _ => Whole (dot2 x u))
    (fun w hw => h w hw) ?_ ?_ ?_ hv
  · exact ⟨0, by simp [dot2]⟩
  · intro u w _ _ hu hw
    simpa only [dot2, inner_add_right, mul_add] using hu.add hw
  · intro u _ hu
    obtain ⟨n,hn⟩ := hu
    exact ⟨-n, by rw [Int.cast_neg, ← hn]; simp [dot2]⟩

lemma generates_integral {S : Set E4} (h : ∀ v ∈ diffSet S, Whole (‖v‖^2))
    (hm : ∀ v ∈ diffSet S, Paired S v) : IntegralNorms (generated S) := by
  have hh (v : E4) (hv : v ∈ generated S) (w : E4) (hw : w ∈ generated S) :
      Whole (dot2 v w) := by
    apply paired_span _ w hw
    intro z hz
    simpa only [dot2, real_inner_comm z v] using paired_span (hm z hz) v hv
  intro v hv
  refine AddSubgroup.closure_induction (p := fun u _ => Whole (‖u‖^2)) h ?_ ?_ ?_ hv
  · exact ⟨0, by norm_num⟩
  · intro u w hu hw h₁ h₂
    rw [norm_add_sq_real]
    exact (h₁.add (hh u hu w hw)).add h₂
  · intro u _ hu
    rwa [norm_neg]

lemma inP_twice {S : Set E4} {L : Rotation} {x : E4}
    (hd : ContainsD S L) (hp : Paired S x) : InP ((2 : ℝ) • L x) := by
  apply (inP_iff_dual _).mpr
  intro z hz
  have he : ⟪L x,z⟫ = ⟪x,L.symm z⟫ := by
    simpa using L.inner_map_map x (L.symm z)
  rw [real_inner_smul_left, he]
  exact paired_span hp _ (hd z hz)

lemma integral_of_good {v : E4} (hg : Near eta (‖v‖^2)) (hp : Whole (dot2 v v)) :
    Whole (‖v‖^2) := by
  rw [dot2, real_inner_self_eq_norm_sq] at hp
  obtain ⟨n, hn⟩ := hp
  apply Near.int_of_four_mul (x := ‖v‖^2)
  · simpa only [eta, show (1:ℝ)/10^6 = 0.000001 by norm_num] using hg
  exact ⟨2*n, by push_cast; linarith⟩

lemma inP_of_passing {S : Set E4} {L : Rotation} {x y : E4}
    (hd : ContainsD S L) (hp : Paired S (x-y)) (hg : Absolute eta x y) :
    InP (L (x-y)) := by
  have h₂ := inP_twice hd hp
  apply inP_of_two_smul_of_norm_sq_int h₂
  apply Near.int_of_four_mul
  · rw [LinearIsometryEquiv.norm_map]
    simpa only [Absolute, eta, show (1:ℝ)/10^6 = 0.000001 by norm_num] using hg
  obtain ⟨k, hk⟩ := h₂.norm_sq_int
  rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hk
  exact ⟨k, by norm_num at hk ⊢; exact hk⟩

namespace Cell
variable (X : Cell)

def slice (T : Finset (Fin X.m)) : Set E4 := {x | ∃ i ∈ T, x - X.rep i ∈ X.K}
def fraction (T : Finset (Fin X.m)) := (T.card : ℝ) / X.m

lemma member {T : Finset (Fin X.m)} {i : Fin X.m} (hi : i ∈ T) :
    X.rep i ∈ X.slice T := ⟨i,hi,by simp⟩

lemma slice_add {T : Finset (Fin X.m)} {x v : E4} (hx : x ∈ X.slice T) (hv : v ∈ X.K) :
    x + v ∈ X.slice T := by
  obtain ⟨i, hi, hx⟩ := hx
  exact ⟨i,hi,by rw [add_sub_right_comm]; exact X.K.add_mem hx hv⟩

lemma slice_site {T : Finset (Fin X.m)} {x : E4} (hx : x ∈ X.slice T) : X.Site x := by
  obtain ⟨i, _, hi⟩ := hx
  exact ⟨i,hi⟩

lemma slice_incl {T U : Finset (Fin X.m)} (h : T ⊆ U) : X.slice T ⊆ X.slice U := by
  rintro _ ⟨i, hi, hx⟩
  exact ⟨i,h hi,hx⟩

lemma slice_nonempty {T : Finset (Fin X.m)} (h : 0.995 ≤ X.fraction T) :
    (X.slice T).Nonempty := by
  have ht : T.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he] at h
    norm_num [fraction] at h
  obtain ⟨i,hi⟩ := ht
  exact ⟨_,X.member hi⟩

def Observation : Prop := ∀ T : Finset (Fin X.m), 0.995 ≤ X.fraction T →
    IntegralNorms (generated (X.slice T)) → ∃ L : Rotation, ContainsD (X.slice T) L

/-- Convert simultaneous passing partners and the integral pairing on the
large coset into integral squared norms throughout its generated subgroup. -/
theorem integral_slice {Z : Finset (Fin X.m)}
    (hp : ∀ v ∈ diffSet (X.slice Z), Paired (X.slice Z) v)
    (ht : ∀ x ∈ X.slice Z, ∀ y ∈ X.slice Z,
      ∃ z ∈ X.slice Z, Absolute eta x z ∧ Absolute eta y z) :
    IntegralNorms (generated (X.slice Z)) := by
  refine generates_integral ?_ hp
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨z,hz,h₁,h₂⟩ := ht x hx y hy
  have h₃ := hp _ (diff_mem hx hz)
  have h₄ := hp _ (diff_mem hy hz)
  rw [show x-y = (x-z)-(y-z) by abel, norm_sub_sq_real]
  exact ((integral_of_good h₁ (h₃ _ (diff_mem hx hz))).sub
    (h₃ _ (diff_mem hy hz))).add (integral_of_good h₂ (h₄ _ (diff_mem hy hz)))

/-- An orthogonal copy of D inside the grid has the same roots. -/
theorem same_copy {S : Set E4} {L U : Rotation} (hd : ContainsD S U)
    (hp : ∀ v ∈ diffSet S, InP (L v)) : ContainsD S L := by
  have hs (v : E4) (hv : v ∈ generated S) : InP (L v) := by
    refine AddSubgroup.closure_induction (p := fun w _ => InP (L w)) hp ?_ ?_ ?_ hv
    · rw [map_zero]; exact Or.inl fun i => ⟨0, by simp⟩
    · intro u w _ _ hu hw
      have hn : InP 0 := Or.inl fun i => ⟨0,by simp⟩
      simpa only [map_add, zero_sub, sub_neg_eq_add] using hu.sub (hn.sub hw)
    · intro u _ hu
      have hn : InP 0 := Or.inl fun i => ⟨0,by simp⟩
      simpa using hn.sub hu
  intro x hx
  have h := inD_symm_of_mapsTo_inP (U.symm.trans L) (fun z hz => hs _ (hd z hz)) x hx
  simpa using hd _ h

end Cell
end Periodic
