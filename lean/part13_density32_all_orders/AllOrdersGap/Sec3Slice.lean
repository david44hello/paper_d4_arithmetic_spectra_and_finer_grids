-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Statements
public import AllOrdersGap.Sec3Round
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Algebra.Order.Round

/-!
# Phase descriptions of the projected lattices

At a section `S`, the points in the projected lattice are the vectors
`z ∈ W` satisfying `Phase S y u z` for some integer multiplier `u`.
Here `y = gx`. The order `N` is the least positive period on this section.
Clearing denominators in the inner products makes shortest-vector selection
an ordinary minimum over natural numbers.
-/

@[expose] public section
noncomputable section
namespace AllOrdersGap.Sec3Projections

open scoped InnerProductSpace
open Module

/-- The vector z realizes the phases of the signed multiple u of x on S. -/
def Phase (S : Set E4) (x : E4) (u : ℤ) (z : E4) : Prop :=
  ∀ w ∈ S, ∃ m : ℤ, ⟪w,z⟫_ℝ = (u : ℝ) * ⟪w,x⟫_ℝ + (m : ℝ)

def Per (S : Set E4) (x : E4) (u : ℤ) : Prop :=
  ∀ w ∈ S, ∃ m : ℤ, (u : ℝ) * ⟪w,x⟫_ℝ = (m : ℝ)

variable {S : Set E4} {x y z w : E4} {u k : ℤ}

lemma per_iff : Per S x u ↔ Phase S x u 0 := by
  constructor
  · intro h v hv
    obtain ⟨a,ha⟩ := h v hv
    exact ⟨-a, by simp [ha]⟩
  · intro h v hv
    obtain ⟨a,ha⟩ := h v hv
    exact ⟨-a, by simp only [inner_zero_right] at ha; push_cast; linarith⟩

lemma Phase.add (hz : Phase S x u z) (hw : Phase S x k w) :
    Phase S x (u+k) (z+w) := by
  intro v hv
  obtain ⟨a,ha⟩ := hz v hv
  obtain ⟨b,hb⟩ := hw v hv
  exact ⟨a+b, by rw [inner_add_right,ha,hb]; push_cast; ring⟩

lemma Phase.mul (hz : Phase S x u z) (a : ℤ) : Phase S x (a*u) ((a : ℝ) • z) := by
  intro v hv
  obtain ⟨b,hb⟩ := hz v hv
  exact ⟨a*b, by rw [real_inner_smul_right,hb]; push_cast; ring⟩

lemma Phase.zero : Phase S x 0 0 := fun _ _ => ⟨0, by simp⟩

lemma Phase.per (hz : Phase S x u z) (hw : Phase S x 0 z) : Per S x u := by
  intro v hv
  obtain ⟨a,ha⟩ := hz v hv
  obtain ⟨b,hb⟩ := hw v hv
  exact ⟨b-a, by simp at hb; push_cast; linarith⟩

/-- Euclidean division by the least positive element of an additive subgroup. -/
lemma int_period (P : ℤ → Prop) (h0 : P 0)
    (hsub : ∀ {a b : ℤ}, P a → P b → ∀ c : ℤ, P (a-c*b))
    (hex : ∃ n : ℕ, 0 < n ∧ P n) :
    ∃ n : ℕ, 0 < n ∧ P n ∧ ∀ a : ℤ, P a ↔ (n : ℤ) ∣ a := by
  classical
  let n := Nat.find hex
  obtain ⟨hp,hn⟩ : 0 < n ∧ P n := Nat.find_spec hex
  have hn' : (0 : ℤ) < n := by exact_mod_cast hp
  refine ⟨n,hp,hn,fun a => ⟨fun ha => ?_,?_⟩⟩
  · have h := hsub ha hn (a / n)
    rw [mul_comm, ← eq_sub_of_add_eq (Int.emod_add_mul_ediv a n)] at h
    apply Int.dvd_of_emod_eq_zero
    have h1 := Int.emod_nonneg a hn'.ne'
    have h2 := Int.emod_lt_of_pos a hn'
    by_contra he
    have h3 : n ≤ (a % n).toNat :=
      Nat.find_min' hex ⟨by omega, by rwa [Int.toNat_of_nonneg h1]⟩
    omega
  · rintro ⟨c,rfl⟩
    simpa [mul_comm] using hsub h0 hn (-c)

lemma per_generator {n : ℕ} (hn : 0 < n) (h : Per S x n) :
    ∃ d : ℕ, 0 < d ∧ Per S x d ∧ ∀ a : ℤ, Per S x a ↔ (d : ℤ) ∣ a := by
  apply int_period _ (per_iff.mpr Phase.zero) _ ⟨n,hn,h⟩
  intro a b ha hb c v hv
  obtain ⟨i,hi⟩ := ha v hv
  obtain ⟨j,hj⟩ := hb v hv
  exact ⟨i-c*j, by push_cast; linear_combination hi - c * hj⟩

lemma restricted_iff {n : ℕ} (hn : RestrictedOrder S x n) (a : ℤ) :
    Per S x a ↔ (n : ℤ) ∣ a := by
  have h : Per S x n := by simpa [Per] using hn.2.1
  obtain ⟨d,hd,hper,he⟩ := per_generator hn.1 h
  have hdn : d ∣ n := by exact_mod_cast (he _).mp h
  have hnd : n ≤ d := le_of_not_gt fun hlt =>
    hn.2.2 d hd hlt (by simpa [Per] using hper)
  rw [← le_antisymm (Nat.le_of_dvd hn.1 hdn) hnd]
  exact he a

lemma restricted_exists {n : ℕ} (hn : 0 < n) (h : Per S x n) :
    ∃ d : ℕ, RestrictedOrder S x d := by
  obtain ⟨d,hd,hper,he⟩ := per_generator hn h
  refine ⟨d,hd,by simpa [Per] using hper,?_⟩
  intro k hk hkd hk'
  have hdk : d ∣ k := by exact_mod_cast (he k).mp (by simpa [Per] using hk')
  exact (Nat.le_of_dvd hk hdk).not_gt hkd

lemma per_smul {g : ℕ} : Per S ((g : ℝ) • x) k ↔ Per S x (k*g) := by
  simp [Per,real_inner_smul_right,mul_assoc]

/-- A section together with its exact restricted order for the point y = gx.
The scale C clears all inner products on the projected lattice. -/
structure Slice (y : E4) where
  S : Set E4
  W : Submodule ℝ E4
  sub : S ⊆ D4
  mem : ∀ v ∈ S, v ∈ W
  zero : (0 : E4) ∈ S
  submul : ∀ v ∈ S, ∀ w ∈ S, ∀ a : ℤ, v - (a : ℝ) • w ∈ S
  sep : ∀ v ∈ W, (∀ w ∈ S, ⟪w,v⟫_ℝ = 0) → v = 0
  N : ℕ
  pos : 0 < N
  ord : ∀ a : ℤ, Per S y a ↔ (N : ℤ) ∣ a
  C : ℝ
  cp : 0 < C
  scale : ∀ {v w : E4} {a b : ℤ}, v ∈ W → Phase S y a v → w ∈ W → Phase S y b w →
    ∃ i : ℤ, C * ⟪v,w⟫_ℝ = i

namespace Slice
variable (T : Slice y)

def cut (z : E4) := {w ∈ T.S | ⟪w,z⟫_ℝ = 0}
def perp (z : E4) : Submodule ℝ E4 := (ℝ ∙ z)ᗮ ⊓ T.W

structure Short where
  z : E4
  u : ℤ
  mem : z ∈ T.W
  ne : z ≠ 0
  ph : Phase T.S y u z
  min : ∀ {w : E4} {k : ℤ}, w ∈ T.W → Phase T.S y k w → w ≠ 0 → ‖z‖ ^ 2 ≤ ‖w‖ ^ 2

lemma shortest (hdim : 0 < finrank ℝ T.W) : Nonempty T.Short := by
  classical
  let P := fun n : ℕ => ∃ z : E4, ∃ u : ℤ, z ∈ T.W ∧ Phase T.S y u z ∧ z ≠ 0 ∧
    T.C * ‖z‖ ^ 2 = n
  have hP : ∀ {z : E4} {u : ℤ}, z ∈ T.W → Phase T.S y u z → z ≠ 0 →
      ∃ n, P n ∧ T.C * ‖z‖ ^ 2 = n := by
    intro z u hz hph hne
    obtain ⟨i,hi⟩ := T.scale hz hph hz hph
    rw [real_inner_self_eq_norm_sq] at hi
    have hc := T.cp
    have hi' : (0 : ℝ) ≤ i := hi ▸ (by positivity : 0 ≤ T.C * ‖z‖ ^ 2)
    have he : T.C * ‖z‖ ^ 2 = (i.toNat : ℝ) := by
      rw [hi]; exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ i by exact_mod_cast hi')).symm
    exact ⟨_,⟨z,u,hz,hph,hne,he⟩,he⟩
  have hex : ∃ n, P n := by
    by_contra h
    have hw : T.W = ⊥ := by
      apply eq_bot_iff.mpr
      intro w hw
      apply T.sep w hw
      intro v hv
      by_cases h0 : v = 0
      · simp [h0]
      have hph : Phase T.S y 0 v := by
        intro r hr
        obtain ⟨a,ha,_⟩ := T.sub hr
        obtain ⟨b,hb,_⟩ := T.sub hv
        refine ⟨∑ i, a i * b i, ?_⟩
        simp [PiLp.inner_apply, ha, hb, mul_comm]
      obtain ⟨n,hn,_⟩ := hP (T.mem v hv) hph h0
      exact (h ⟨n,hn⟩).elim
    exact hdim.ne' (Submodule.finrank_eq_zero.mpr hw)
  obtain ⟨z,u,hz,hu,hn,he⟩ := Nat.find_spec hex
  refine ⟨⟨z,u,hz,hn,hu,?_⟩⟩
  intro w k hw hk hne
  obtain ⟨n,hp,he'⟩ := hP hw hk hne
  apply le_of_mul_le_mul_left _ T.cp
  rw [he,he']
  exact_mod_cast Nat.find_min' hex hp

end Slice
end AllOrdersGap.Sec3Projections
