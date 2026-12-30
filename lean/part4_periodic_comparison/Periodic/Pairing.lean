-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Quantize
public import Periodic.Geometry
public import Periodic.Packing

@[expose] public section
noncomputable section
namespace Periodic

open scoped Classical Pointwise RealInnerProductSpace

attribute [local instance 1100] Finset.nsmul

namespace Cell

variable (X : Cell)

def diffClasses (T : Finset (Fin X.m)) : Finset (E4 ⧸ X.K) :=
  let B := T.image (fun i => QuotientAddGroup.mk' X.K (X.rep i))
  B - B

variable {T : Finset (Fin X.m)}

private lemma quotient_zero_iff (v : E4) :
    QuotientAddGroup.mk' X.K v = 0 ↔ v ∈ X.K := by
  rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']

lemma mem_diffClasses_iff {a : E4 ⧸ X.K} :
    a ∈ X.diffClasses T ↔
      ∃ v ∈ diffSet (X.slice T), QuotientAddGroup.mk' X.K v = a := by
  let q := QuotientAddGroup.mk' X.K
  have himage {p : E4} (hp : p ∈ X.slice T) :
      q p ∈ T.image (fun i => q (X.rep i)) := by
    obtain ⟨i, hi, h⟩ := hp
    refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
    symm
    rw [← sub_eq_zero, ← map_sub]
    exact (X.quotient_zero_iff _).mpr h
  unfold diffClasses
  constructor
  · intro ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_sub.mp ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨_, diff_mem (X.member hi) (X.member hj), map_sub q _ _⟩
  · rintro ⟨_, ⟨p, hp, r, hr, rfl⟩, rfl⟩
    exact Finset.mem_sub.mpr ⟨q p, himage hp, q r, himage hr, (map_sub q p r).symm⟩

private lemma sums_mem_closure {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (n : ℕ) (a : G) (ha : a ∈ n • A) :
    a ∈ AddSubgroup.closure (A : Set G) := by
  induction n generalizing a with
  | zero =>
    rw [zero_smul] at ha
    have he : a = 0 := Finset.mem_singleton.mp ha
    rw [he]
    exact (AddSubgroup.closure (A : Set G)).zero_mem
  | succ n ih =>
    rw [succ_nsmul] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp ha
    exact (AddSubgroup.closure (A : Set G)).add_mem (ih b hb)
      (AddSubgroup.subset_closure hc)

/-- For nonempty T with at least 0.895m difference classes and fewer than 79m classes
in the 300-fold sumset, this sumset exhausts the generated subgroup. -/
theorem diffClasses_sum_eq_closure (hT : T.Nonempty)
    (hA : 0.895 * (X.m : ℝ) ≤ ((X.diffClasses T).card : ℝ))
    (h300 : (((300 : ℕ) • X.diffClasses T).card : ℝ) < 79 * (X.m : ℝ)) :
    (↑((300 : ℕ) • X.diffClasses T) : Set (E4 ⧸ X.K)) =
      (AddSubgroup.closure (X.diffClasses T : Set (E4 ⧸ X.K)) : Set (E4 ⧸ X.K)) := by
  have up := fun (k : ℕ) => (show (↑(k • X.diffClasses T) : Set (E4 ⧸ X.K)) ⊆
      AddSubgroup.closure (X.diffClasses T : Set (E4 ⧸ X.K)) from
      fun a ha => sums_mem_closure (X.diffClasses T) k a ha)
  refine Set.Subset.antisymm (up 300)
    (bounded_number_of_sums (X.diffClasses T) ?_ ?_ hA h300)
  · obtain ⟨i, hi⟩ := hT
    exact X.mem_diffClasses_iff.mpr
      ⟨_, diff_mem (X.member hi) (X.member hi), by rw [sub_self, map_zero]⟩
  · intro a ha
    obtain ⟨_, ⟨p, hp, r, hr, rfl⟩, rfl⟩ := X.mem_diffClasses_iff.mp ha
    exact X.mem_diffClasses_iff.mpr
      ⟨_, diff_mem hr hp, by rw [← map_neg, neg_sub]⟩

/-- Each summand costs at most one tolerance. The remaining period costs zero. -/
private lemma near_of_diff_sum (x : E4)
    (hp : ∀ w ∈ X.K, Whole (dot2 x w))
    (hb : ∀ v ∈ diffSet (X.slice T), Near 0.000004 (dot2 x v))
    (n : ℕ) (v : E4)
    (hv : QuotientAddGroup.mk' X.K v ∈ n • X.diffClasses T) :
    Near ((n : ℝ) * 0.000004) (dot2 x v) := by
  induction n generalizing v with
  | zero =>
    rw [zero_smul] at hv
    have he : QuotientAddGroup.mk' X.K v = 0 := Finset.mem_singleton.mp hv
    obtain ⟨k, hk⟩ := hp v ((X.quotient_zero_iff v).mp he)
    exact ⟨k, by simp [hk]⟩
  | succ n ih =>
    rw [succ_nsmul] at hv
    obtain ⟨a, ha, b, hb', hab⟩ := Finset.mem_add.mp hv
    obtain ⟨w, hw, rfl⟩ := X.mem_diffClasses_iff.mp hb'
    have hu : QuotientAddGroup.mk' X.K (v - w) ∈ n • X.diffClasses T := by
      rw [map_sub, ← hab, add_sub_cancel_right]
      exact ha
    rw [Nat.cast_succ, add_mul, one_mul]
    simpa only [dot2, inner_sub_right, mul_sub, sub_add_cancel] using
      (ih (v - w) hu).add (hb w hw)

private lemma multiples_mem {G : Type} [AddCommGroup G] {H : AddSubgroup G}
    {y : G} (hy : y ∈ H) (n : ℕ) : n • y ∈ (H : Set G) := H.nsmul_mem hy n

/-- Section 3. The uniform bound on all multiples forces integral pairing. -/
theorem paired_of_bounded_sums (hT : T.Nonempty)
    (hA : 0.895 * (X.m : ℝ) ≤ ((X.diffClasses T).card : ℝ))
    (h300 : (((300 : ℕ) • X.diffClasses T).card : ℝ) < 79 * (X.m : ℝ))
    (x : E4) (hp : ∀ w ∈ X.K, Whole (dot2 x w))
    (hb : ∀ v ∈ diffSet (X.slice T), Near 0.000004 (dot2 x v)) :
    Paired (X.slice T) x := by
  have he := X.diffClasses_sum_eq_closure hT hA h300
  suffices hh : ∀ k : ℕ, (k:ℝ) * 0.000004 < 1/3 →
      (↑(k • X.diffClasses T) : Set (E4 ⧸ X.K)) =
        (AddSubgroup.closure (X.diffClasses T : Set (E4 ⧸ X.K)) : Set _) →
      Paired (X.slice T) x from hh 300 (by norm_num) he
  intro k hsmall he v hv
  have hm : QuotientAddGroup.mk' X.K v ∈
      AddSubgroup.closure (X.diffClasses T : Set (E4 ⧸ X.K)) :=
    AddSubgroup.subset_closure
      ((X.mem_diffClasses_iff (T := T)).mpr ⟨v, hv, rfl⟩)
  refine exists_int_of_near_nat_mul
    (t := (k : ℝ) * 0.000004) ?_ hsmall
  intro n
  have hn : QuotientAddGroup.mk' X.K (n • v) ∈
      (↑(k • X.diffClasses T) : Set (E4 ⧸ X.K)) := by
    rw [he, map_nsmul]
    exact multiples_mem hm n
  simpa only [dot2, ← Nat.cast_smul_eq_nsmul ℝ, inner_smul_right, mul_left_comm] using
    X.near_of_diff_sum x hp hb k (n • v) hn

end Cell
end Periodic
end
