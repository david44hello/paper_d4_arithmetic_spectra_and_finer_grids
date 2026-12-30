-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Quantize
public import Periodic.Budget

@[expose] public section
noncomputable section
namespace Periodic
open scoped Classical RealInnerProductSpace

namespace Cell

theorem passing_subset (X : Cell) (W : X.Budget) (hd : X.d ≤ 1/10^10)
    (L : Rotation) (c : E4)
    (ht : ∀ x ∈ X.slice (X.selected W), InP (L (x-c)))
    (i : Fin X.m) (hi : i ∈ X.recovered W) :
    (∀ v ∈ X.K, Whole (dot2 (X.rep i-c) v)) ∧
    ∃ Y ⊆ X.selected W, 0.995 ≤ X.fraction Y ∧
      ∀ y ∈ X.slice Y, Absolute eta (X.rep i) y := by
  let T := X.selected W
  have hT : 0.999 ≤ X.fraction T := X.selected_fraction W hd
  have hc : W.cost i ≤ 0.004 := (Finset.mem_filter.mp hi).2
  have hzero : X.pt i 0 = X.rep i := by simp [pt, per]
  have hsq (x : E4) (hx : x ∈ X.slice T) : Whole (‖c-x‖^2) := by
    rw [norm_sub_rev c x, ← L.norm_map (x-c)]
    exact (ht x hx).norm_sq_int
  have hdiff (x : E4) (hx : x ∈ X.slice T) (y : E4) (hy : y ∈ X.slice T) :
      Whole ((‖X.rep i-x‖^2 - ‖X.rep i-y‖^2) - dot2 (X.rep i-c) (y-x)) := by
    convert (hsq x hx).sub (hsq y hy) using 1
    simp only [dot2, norm_sub_sq_real, inner_sub_left, inner_sub_right]
    ring
  have hboth (v : E4) (hv : v ∈ X.K) :
      ∃ z ∈ X.slice T, Absolute eta (X.rep i) z ∧ Absolute eta (X.rep i+v) z := by
    obtain ⟨u, rfl⟩ := (mem_span_iff_per X.b v).mp hv
    by_contra hn
    have h := W.cover (ι := Fin 2) (fun _ => i) ![0,u] T (by
      intro j hj k
      have hk : X.pt j k ∈ X.slice T := X.slice_add (X.member hj) (X.per_mem k)
      by_cases h₁ : Absolute eta (X.pt i 0) (X.pt j k)
      · rw [hzero] at h₁
        exact ⟨1, fun h₂ => hn ⟨_, hk, h₁, h₂⟩⟩
      · exact ⟨0, h₁⟩)
    rw [Fin.sum_univ_two] at h
    linarith only [hT, hc, h]
  have hnear (v : E4) (hv : v ∈ X.K) :
      Near (2*eta) (dot2 (X.rep i-c) v) := by
    obtain ⟨z, hz, h₁, h₂⟩ := hboth v hv
    have hz' : z-v ∈ X.slice T := by
      rw [sub_eq_add_neg]
      exact X.slice_add hz (X.K.neg_mem hv)
    have he := hdiff (z-v) hz' z hz
    rw [sub_sub_cancel, show X.rep i-(z-v) = X.rep i+v-z by abel] at he
    rw [two_mul]
    exact (Near.sub h₂ h₁).congr he
  have hw (v : E4) (hv : v ∈ X.K) : Whole (dot2 (X.rep i-c) v) := by
    apply exists_int_of_near_nat_mul (t := 2*eta) _ (by norm_num [eta])
    intro n
    simpa only [dot2, ← Nat.cast_smul_eq_nsmul ℝ, inner_smul_right,
      mul_left_comm] using hnear _ (X.K.nsmul_mem hv n)
  have hpass (j : Fin X.m) (hj : j ∈ T) (u : Index) :
      Absolute eta (X.rep i) (X.rep j) ↔ Absolute eta (X.rep i) (X.pt j u) := by
    have he := hdiff _ (X.member hj) _ (X.slice_add (X.member hj) (X.per_mem u))
    rw [add_sub_cancel_left] at he
    have h := he.add (hw _ (X.per_mem u))
    rw [sub_add_cancel] at h
    exact near_iff h
  let P (j : Fin X.m) := Absolute eta (X.rep i) (X.rep j)
  have hb : X.fraction (T.filter fun j => ¬ P j) ≤ W.cost i := by
    have h := W.cover (ι := Unit) (fun _ => i) (fun _ => 0)
      (T.filter fun j => ¬ P j) (by
        intro j hj u
        obtain ⟨hj, hn⟩ := Finset.mem_filter.mp hj
        refine ⟨(), ?_⟩
        change ¬ Absolute eta (X.pt i 0) (X.pt j u)
        rw [hzero]
        exact fun hp => hn ((hpass j hj u).mpr hp))
    simpa using h
  have hpart : X.fraction (T.filter P) + X.fraction (T.filter fun j => ¬ P j) =
      X.fraction T := by
    unfold fraction
    rw [← add_div, ← Nat.cast_add, Finset.card_filter_add_card_filter_not]
  refine ⟨hw, T.filter P, Finset.filter_subset _ _, ?_, ?_⟩
  · linarith only [hT, hc, hb, hpart]
  · intro y hy
    obtain ⟨j, hj, u, rfl⟩ := X.pt_of_slice hy
    obtain ⟨hj, hp⟩ := Finset.mem_filter.mp hj
    exact (hpass j hj u).mp hp

end Cell
end Periodic
