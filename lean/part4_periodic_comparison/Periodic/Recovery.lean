-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Generation
public import Periodic.GridClose
public import Periodic.Coordinates

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

open scoped Pointwise
attribute [local instance 1100] Finset.nsmul

namespace Cell
variable (X : Cell)

theorem grid_diffs {S : Set E4} {L : Rotation} {c : E4}
    (hg : ∀ x ∈ S, InP (L (x-c))) : ∀ v ∈ diffSet S, InP (L v) := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  simpa only [← map_sub, sub_sub_sub_cancel_right] using (hg x hx).sub (hg y hy)

theorem step_recovery {r : ℝ} (hr : X.Covers r)
    (hpol : X.Integral → X.PolarFacts) (ho : X.Charged → X.Observation) :
    X.StepRecovery r := by
  intro hc hj
  obtain ⟨_,hi,hf,hgood⟩ := X.best_of_steps hr hj
  have hp := X.paired_best hr hj (hpol hi) hc
  obtain ⟨c,hc'⟩ := X.slice_nonempty hf
  have hi' : IntegralNorms (generated (X.slice X.best)) := by
    apply X.integral_slice
    · rintro _ ⟨x,hx,y,hy,rfl⟩
      exact hp _ (X.slice_site hx) _ (X.slice_site hy)
    · intro x hx y hy
      exact ⟨c,hc',hgood c hc' _ (X.slice_site hx),hgood c hc' _ (X.slice_site hy)⟩
  obtain ⟨L,hL⟩ := ho hc _ hf hi'
  exact ⟨L,c,fun x hx => inP_of_passing hL (hp x hx c (X.slice_site hc')) (hgood c hc' x hx)⟩

theorem selected_grid (W : X.Budget) (hd : X.d ≤ 1/10^10)
    (hf : X.PolarFacts) (hc : X.Charged) (ho : X.Observation) :
    ∃ (L : Rotation) (c : E4), X.K ≤ rotatedP L ∧
      ∀ x ∈ X.slice (X.selected W), InP (L (x-c)) := by
  obtain ⟨Z,hZ,hfZ,hp⟩ := X.paired_coset W hd hf hc
  have sub := X.slice_incl hZ
  have hi : IntegralNorms (generated (X.slice Z)) := by
    apply X.integral_slice
    · rintro _ ⟨x,hx,y,hy,rfl⟩
      exact hp _ (diff_mem (sub hx) (sub hy))
    · exact fun _ hx _ hy => X.together W hfZ (sub hx) (sub hy)
  obtain ⟨L,hL⟩ := ho Z hfZ hi
  obtain ⟨c,hc'⟩ := X.slice_nonempty hfZ
  have hg (x : E4) (hx : x ∈ X.slice (X.selected W)) : InP (L (x-c)) := by
    obtain ⟨z,hz,h₁,h₂⟩ := X.together W hfZ hx (sub hc')
    have h₃ := inP_of_passing hL (hp _ (diff_mem hx (sub hz))) h₁
    have h₄ := inP_of_passing hL (hp _ (diff_mem (sub hc') (sub hz))) h₂
    simpa only [← map_sub, sub_sub_sub_cancel_right] using h₃.sub h₄
  refine ⟨L,c,?_,hg⟩
  intro v hv
  change InP (L v)
  simpa only [add_sub_cancel_left] using hg _ (X.slice_add (sub hc') hv)

attribute [local irreducible] ball300 in
theorem grid_ball {L : Rotation} (hh : X.Half) (hk : X.K ≤ rotatedP L)
    {T : Finset (Fin X.m)} (hT : ∀ v ∈ diffSet (X.slice T), InP (L v)) :
    ((X.ball300 T).card : ℝ) < 79 * (X.m : ℝ) := by
  obtain ⟨hfin,hcard⟩ := X.rotatedP_quotient L hh hk
  let H := rotatedP L
  letI : Finite (X.Residue H) := hfin
  letI : Fintype (X.Residue H) := Fintype.ofFinite _
  have hs : X.spanA T ≤ H.map X.proj := by
    apply (AddSubgroup.closure_le _).mpr
    intro g hg
    obtain ⟨v,hv,rfl⟩ := (X.mem_A_iff T g).mp hg
    exact ⟨v,hT v hv,rfl⟩
  have hsub : (X.ball300 T : Set X.Torus) ⊆ Set.range (X.residueMap H) := by
    rw [X.residueMap_range]
    exact Set.Subset.trans (X.ball300_le T) hs
  have h' : (X.ball300 T).card ≤ 4*X.m := by
    rw [← hcard, Nat.card_eq_fintype_card]
    refine le_trans (Finset.card_le_card (t := Finset.univ.image (X.residueMap H)) ?_)
      (Finset.card_image_le.trans_eq Finset.card_univ)
    intro g hg
    obtain ⟨x,hx⟩ := hsub hg
    exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,hx⟩
  exact lt_of_le_of_lt (Nat.cast_le.mpr h') (by
    have hm : 0 < (X.m : ℝ) := Nat.cast_pos.mpr X.pos
    push_cast
    linarith)

lemma gram_P {x y : E4} (hx : InP x) (hy : InP y) : Whole (dot2 x y) := by
  have h₁ : Whole (‖x‖^2) := hx.norm_sq_int
  have h₂ : Whole (‖y‖^2) := hy.norm_sq_int
  have h₃ : Whole (‖x-y‖^2) := (hx.sub hy).norm_sq_int
  rw [norm_sub_sq_real] at h₃
  convert (h₁.add h₂).sub h₃ using 1
  unfold dot2
  ring

theorem recover_one (hh : X.Half) (hc : X.Charged) (ho : X.Observation)
    (W : X.Budget) (hd : X.d ≤ 1/10^10) (L : Rotation) (c : E4)
    (hk : X.K ≤ rotatedP L) (hg : ∀ x ∈ X.slice (X.selected W), InP (L (x-c)))
    (i : Fin X.m) (hi : i ∈ X.recovered W) : InP (L (X.rep i-c)) := by
  obtain ⟨hp,Y,hY,hf,hpass⟩ := X.passing_subset W hd L c hg i hi
  have hy := fun x (hx : x ∈ X.slice Y) => hg x (X.slice_incl hY hx)
  have hg' := grid_diffs hy
  have hInt : IntegralNorms (generated (X.slice Y)) := by
    apply generates_integral
    · intro v hv
      simpa only [Whole, LinearIsometryEquiv.norm_map] using (hg' v hv).norm_sq_int
    · intro v hv w hw
      simpa only [dot2, LinearIsometryEquiv.inner_map_map] using gram_P (hg' v hv) (hg' w hw)
  obtain ⟨U,hU⟩ := ho Y hf hInt
  have hD := same_copy hU hg'
  obtain ⟨z,hz⟩ := X.slice_nonempty hf
  have hgm (v : E4) (hv : v ∈ diffSet (X.slice Y)) : Whole (dot2 (z-c) v) := by
    simpa only [dot2, LinearIsometryEquiv.inner_map_map] using gram_P (hy z hz) (hg' v hv)
  have hpol (w : E4) (hw : w ∈ X.K) : Whole (dot2 (X.rep i-z) w) := by
    have he := hgm _ (diff_mem (X.slice_add hz hw) hz)
    rw [add_sub_cancel_left] at he
    convert (hp _ hw).sub he using 1
    simp only [dot2, inner_sub_left]; ring
  have hnear (v : E4) (hv : v ∈ diffSet (X.slice Y)) : Near 0.000004 (dot2 (X.rep i-z) v) := by
    obtain ⟨x,hx,y,hy',rfl⟩ := hv
    have hz₁ : Whole (‖z-x‖^2) := by
      simpa only [Whole, LinearIsometryEquiv.norm_map] using (hg' _ (diff_mem hz hx)).norm_sq_int
    have hz₂ : Whole (‖z-y‖^2) := by
      simpa only [Whole, LinearIsometryEquiv.norm_map] using (hg' _ (diff_mem hz hy')).norm_sq_int
    have h₀ := (hpass y hy').sub (hpass x hx)
    have hh' : Near (eta+eta) (dot2 (X.rep i-z) (x-y)) := by
      apply h₀.congr
      change Whole _
      convert hz₂.sub hz₁ using 1
      simp only [dot2,inner_sub_left,inner_sub_right,norm_sub_sq_real]; ring
    obtain ⟨n,hn⟩ := hh'
    exact ⟨n,hn.trans (by norm_num [eta])⟩
  have hb := X.grid_ball hh hk hg'
  unfold ball300 at hb
  have hp' := X.paired_of_bounded_sums (X.nonempty_of_fraction hf)
    (X.card_sub_image_repClass hc Y hf) hb _ hpol hnear
  have hin := inP_of_passing hD hp' (hpass z hz)
  have hn : InP 0 := Or.inl fun j => ⟨0, by simp⟩
  simpa only [zero_sub, sub_neg_eq_add, ← map_add, sub_add_sub_cancel] using
    hin.sub (hn.sub (hy z hz))

theorem recovery (hh : X.Half) (hpol : X.Integral → X.PolarFacts)
    (ho : X.Charged → X.Observation) : X.Recovery := by
  intro hc hd
  obtain ⟨W⟩ := X.budget_exists
  obtain ⟨L,c,hk,hg⟩ := X.selected_grid W hd (hpol (X.selected_integral W hd)) hc (ho hc)
  exact ⟨L,c,X.recovered W,fun _ hv => hk hv,X.recover_one hh hc (ho hc) W hd L c hk hg,
    (le_div_iff₀ (Nat.cast_pos.mpr X.pos)).mp (X.recovered_fraction W)⟩

end Cell
end Periodic
