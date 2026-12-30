-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Residues

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

namespace Cell
variable (X : Cell)

theorem nearest_period (x : E4) :
    ∃ v ∈ X.K, ∀ w ∈ X.K, ‖x-v‖ ≤ ‖x-w‖ := by
  let F := X.finite_K x ‖x‖
  have h₀ : 0 ∈ F.toFinset := F.mem_toFinset.mpr ⟨X.K.zero_mem, by simp⟩
  obtain ⟨v,hv,hm⟩ := F.toFinset.exists_min_image (fun y => ‖x-y‖) ⟨0,h₀⟩
  refine ⟨v,(F.mem_toFinset.mp hv).1,fun w hw => ?_⟩
  by_cases he : ‖x-w‖ ≤ ‖x‖
  · exact hm w (F.mem_toFinset.mpr ⟨hw, by rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]; exact he⟩)
  · have h := hm 0 h₀
    rw [sub_zero] at h
    exact h.trans (not_le.mp he).le

theorem radius_exists : ∃ r, X.IsRadius r := by
  choose v hv hm using X.nearest_period
  let d := fun x : E4 => ‖x-v x‖
  obtain ⟨D,hD⟩ := isBounded_iff_forall_norm_le.mp (ZSpan.fundamentalDomain_isBounded X.b)
  have hb : BddAbove (Set.range d) := by
    refine ⟨D,?_⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨n,hn⟩ := cell_decompose X.b x
    exact (hm x _ (X.per_mem n)).trans (hD _ hn)
  refine ⟨sSup (Set.range d), ?_, ?_⟩
  · intro x
    exact ⟨v x,hv x,le_csSup hb ⟨x,rfl⟩⟩
  · intro r hr
    change X.Covers r at hr
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    obtain ⟨w,hw,he⟩ := hr x
    exact (hm x w hw).trans he

def goodFrequency (t R : ℝ) : ℝ :=
  (∑ i, ∑ k ∈ X.window R i, if X.Good t (X.pt i k) then (1:ℝ) else 0) / X.pop R

lemma good_invariant (hi : X.Integral) (hm : X.Mixed) (t : ℝ) (i : Fin X.m) (k : Index) :
    X.Good t (X.pt i k) ↔ X.Good t (X.rep i) := by
  have he (x : E4) (hx : X.Site x) : Absolute t x (X.pt i k) ↔ Absolute t x (X.rep i) := by
    have h := X.sq_change hi hm hx (X.rep_site i) X.K.zero_mem (X.per_mem k)
    rw [add_zero] at h
    exact near_iff h
  exact ⟨fun h x hx => (he x hx).mp (h x hx), fun h x hx => (he x hx).mpr (h x hx)⟩

theorem good_frequency_limit (hi : X.Integral) (hm : X.Mixed) (t : ℝ) :
    Tendsto (X.goodFrequency t) atTop (𝓝 (1-X.badMass t)) := by
  have hc : (X.m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr X.pos.ne'
  have h₁ : (1:ℝ) = ∑ _i : Fin X.m, (1:ℝ)/X.m := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_div_assoc, mul_one, div_self hc]
  have hw (i : Fin X.m) : Tendsto (fun R => ((X.window R i).card : ℝ) / X.pop R)
      atTop (𝓝 (1 / (X.m : ℝ))) := by simpa using X.weight_limit i 0
  have he : 1 - X.badMass t =
      ∑ i, (1 / (X.m:ℝ)) * (if X.Good t (X.rep i) then (1:ℝ) else 0) := by
    unfold badMass
    conv_lhs => lhs; rw [h₁]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp
  rw [he]
  refine (tendsto_finsetSum Finset.univ fun i _ =>
    (hw i).mul_const (if X.Good t (X.rep i) then (1:ℝ) else 0)).congr' ?_
  refine Eventually.of_forall fun R => ?_
  simp only [goodFrequency, Finset.sum_div, X.good_invariant hi hm, Finset.sum_const, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

end Cell
end Periodic
