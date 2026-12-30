-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.BigCoset
public import Periodic.Orthogonal
public import Periodic.Selection
public import Periodic.Amplitudes
public import Periodic.SumLift
public import Periodic.BigStep
public import Periodic.Pairing
public import Periodic.CardBound

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

open scoped Pointwise
attribute [local instance 1100] Finset.nsmul
namespace Cell
variable (X : Cell)

/-- Elementary size and nondegeneracy of the doubled lattice pairing. -/
structure PolarFacts : Prop where
  finite : Finite X.ambient
  size : (Nat.card X.ambient : ℝ) ≤ 64 * (X.m : ℝ)^2
  dual : ∀ z : E4, (∀ v : E4, X.proj v ∈ X.ambient → Whole (dot2 v z)) → z ∈ X.K

theorem nonempty_of_fraction {T : Finset (Fin X.m)} (hf : 0.995 ≤ X.fraction T) :
    T.Nonempty := by
  obtain ⟨_,i,hi,_⟩ := X.slice_nonempty hf
  exact ⟨i,hi⟩

theorem collision_upper {T : Finset (Fin X.m)} (hf : X.PolarFacts)
    (hp : X.PolarSlice T) [Fintype X.ambient] :
    (∑ g : X.ambient, X.power T g.val) ≤
      (Fintype.card X.ambient : ℝ) * (X.m + (X.collisions.card : ℝ)) := by
  rw [X.sum_power X.ambient hp]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let f (i j : Fin X.m) := if X.repClass i = X.repClass j then (1 : ℝ) else 0
  have hn (i j) : 0 ≤ f i j := by unfold f; split <;> norm_num
  have he : ∑ i, ∑ j, f i j = X.m + (X.collisions.card : ℝ) := by
    rw [collisions, Finset.natCast_card_filter, Finset.sum_product]
    have hm : (X.m:ℝ) = ∑ i : Fin X.m, ∑ j : Fin X.m,
        if i = j then (1:ℝ) else 0 := by simp
    rw [hm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j <;> simp [f,hij]
  rw [← he]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
    (f := fun i => ∑ j, f i j) fun i _ _ => Finset.sum_nonneg fun j _ => hn i j)
  apply Finset.sum_le_sum
  intro i _
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
    (f := f i) fun j _ _ => hn i j)
  refine Finset.sum_le_sum fun j _ => ?_
  split
  · next h => simp [f,(X.repClass_eq_iff i j).mpr (hf.dual _ h)]
  · exact hn i j

theorem ball_card {T : Finset (Fin X.m)} (hf : X.PolarFacts)
    (hp : X.PolarSlice T) (hc : X.Charged)
    (hl : ∀ g ∈ X.ball300 T, 0.98 * (X.m : ℝ)^2 ≤ X.power T g) :
    ((X.ball300 T).card : ℝ) < 79 * X.m := by
  letI := hf.finite
  letI := Fintype.ofFinite X.ambient
  have sub : (X.ball300 T : Set X.Torus) ⊆ X.ambient :=
    Set.Subset.trans (X.ball300_le T) (X.spanA_le hp)
  exact X.card_ball300_lt T _ sub hc (by simpa only [Nat.card_eq_fintype_card] using hf.size)
    (X.collision_upper hf hp) hl

-- Keep the 300-fold sum folded while applying the membership lemmas.
attribute [local irreducible] ball300

theorem selected_power (W : X.Budget) (hd : X.d ≤ 1 / 10^10)
    {g : X.Torus} (hg : g ∈ X.ball300 (X.selected W)) :
    0.996 * (X.m : ℝ)^2 ≤ X.power (X.selected W) g := by
  have hf := X.selected_fraction W hd
  have ht := X.nonempty_of_fraction ((by norm_num : (0.995:ℝ) ≤ 0.999).trans hf)
  obtain ⟨p,q,hp,hq,he⟩ := X.lift_ball300 (g := g) ht hg
  let x := ∑ i, (p i - q i)
  have hx : x ∈ X.polarGroup :=
    X.polarGroup.sum_mem fun i _ => X.selected_dual W hd _ (diff_mem (hp i) (hq i))
  rw [← he]
  exact X.power_ge_of_phaseAverage _ hf (X.selected_dual W hd)
    (X.doubleAmplitude_norm_sq_gt W p q hp hq rfl hx)

theorem paired_coset (W : X.Budget) (hd : X.d ≤ 1 / 10^10)
    (hf : X.PolarFacts) (hc : X.Charged) :
    ∃ Z ⊆ X.selected W, 0.995 ≤ X.fraction Z ∧
      ∀ v ∈ diffSet (X.slice (X.selected W)), Paired (X.slice Z) v := by
  let T := X.selected W
  have hT : 0.995 ≤ X.fraction T :=
    (by norm_num : (0.995:ℝ) ≤ 0.999).trans (X.selected_fraction W hd)
  have hp : X.PolarSlice T := X.selected_dual W hd
  have hb := X.ball_card hf hp hc (fun g hg =>
    (mul_le_mul_of_nonneg_right (by norm_num : (0.98:ℝ) ≤ 0.996)
      (sq_nonneg (X.m:ℝ))).trans (X.selected_power W hd (g := g) hg))
  have he : (X.ball300 T : Set X.Torus) = (X.spanA T : Set X.Torus) := by
    unfold ball300 at hb ⊢
    exact X.diffClasses_sum_eq_closure (X.nonempty_of_fraction hT) (X.card_sub_image_repClass hc T hT) hb
  have hfin : (X.spanA T : Set X.Torus).Finite := by rw [← he]; exact Finset.finite_toSet _
  letI : Fintype (X.spanA T) := hfin.fintype
  refine X.exists_paired_of_power T hp (X.sum_power (X.spanA T) hp) ?_
  intro g hg
  apply X.selected_power W hd
  exact (Set.ext_iff.mp he g).mpr hg

theorem paired_best {r : ℝ} (hr : X.Covers r) (hj : X.J r ≤ 0.005)
    (hf : X.PolarFacts) (hc : X.Charged) :
    ∀ x, X.Site x → ∀ y, X.Site y → Paired (X.slice X.best) (x-y) := by
  obtain ⟨hm,_,ht,_⟩ := X.best_of_steps hr hj
  have hb := X.ball_card hf (X.best_polar hr hj) hc (X.power_best hr hj)
  unfold ball300 at hb
  exact fun x hx y hy => X.paired_of_bounded_sums (X.nonempty_of_fraction ht)
    (X.card_sub_image_repClass hc X.best ht) hb _ (hm x hx y hy) (X.best_dot hr hj x hx y hy)

end Cell
end Periodic
