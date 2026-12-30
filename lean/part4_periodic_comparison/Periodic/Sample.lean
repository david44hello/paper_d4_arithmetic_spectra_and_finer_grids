-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

public import Periodic.Counting

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

namespace Cell
variable (X : Cell)

theorem per_mem (k : Index) : per X.b k ∈ X.K :=
  (mem_span_iff_per X.b _).2 ⟨k, rfl⟩

theorem rep_site (i : Fin X.m) : X.Site (X.rep i) :=
  ⟨i, by rw [sub_self]; exact X.K.zero_mem⟩

theorem add_site {x w : E4} (hx : X.Site x) (hw : w ∈ X.K) : X.Site (x+w) := by
  obtain ⟨i, hi⟩ := hx
  exact ⟨i, by rw [add_sub_right_comm]; exact X.K.add_mem hi hw⟩

theorem pt_site (i : Fin X.m) (k : Index) : X.Site (X.pt i k) :=
  X.add_site (X.rep_site i) (X.per_mem k)

theorem pop_limit (c : ℝ) :
    Tendsto (fun R : ℝ => X.pop (R+c) / R^4) atTop
      (𝓝 (X.m * (ballVol / cellVol X.b))) := by
  simpa only [pop, window, Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ (fun i _ => class_limit X.b (X.rep i) c)

theorem pop_pos : ∀ᶠ R in atTop, 0 < X.pop R := by
  have hp : 0 < (X.m : ℝ) * (ballVol / cellVol X.b) :=
    mul_pos (by exact_mod_cast X.pos) (div_pos ballVol_pos (cellVol_pos _))
  filter_upwards [(X.pop_limit 0).eventually (lt_mem_nhds hp), eventually_gt_atTop 0]
    with R h hR
  simp only [add_zero] at h
  exact (div_pos_iff_of_pos_right (by positivity : 0 < R^4)).mp h

theorem weight_limit (i : Fin X.m) (c : ℝ) :
    Tendsto (fun R : ℝ => ((X.window (R+c) i).card : ℝ) / X.pop R) atTop
      (𝓝 (1 / (X.m : ℝ))) := by
  have hp := div_pos ballVol_pos (cellVol_pos X.b)
  have hm : 0 < (X.m : ℝ) := by exact_mod_cast X.pos
  have h := (class_limit X.b (X.rep i) c).div (X.pop_limit 0) (mul_pos hm hp).ne'
  rw [show ballVol / cellVol X.b / (X.m * (ballVol / cellVol X.b)) =
     1 / (X.m : ℝ) by rw [mul_comm, ← div_div, div_self hp.ne']] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  simp only [window, add_zero]
  exact div_div_div_cancel_right₀ (by positivity : R^4 ≠ 0) _ _

def cellRate (Pass : E4 → E4 → Prop) : ℝ :=
  ∑ i, ∑ j, (1 / (X.m : ℝ)) * (1 / (X.m : ℝ)) *
     (if Pass (X.rep i) (X.rep j) then (0:ℝ) else 1)

theorem rate_le_one (Pass : E4 → E4 → Prop) (R : ℝ) : X.rate Pass R ≤ 1 := by
  have hb : X.failures Pass R ≤ X.pop R ^ 2 := by
    unfold failures pop
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc
      _ ≤ ∑ _k ∈ X.window R i, ∑ _l ∈ X.window R j, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split <;> norm_num
      _ = _ := by simp
  unfold rate
  by_cases h : X.pop R = 0
  · simp [h]
  exact (div_le_one (sq_pos_of_ne_zero h)).mpr hb

theorem rate_limit (Pass : E4 → E4 → Prop)
    (h : ∀ i j k l, Pass (X.pt i k) (X.pt j l) ↔ Pass (X.rep i) (X.rep j)) :
    Tendsto (X.rate Pass) atTop (𝓝 (X.cellRate Pass)) := by
  unfold cellRate
  have hw (i : Fin X.m) : Tendsto (fun R => ((X.window R i).card : ℝ) / X.pop R)
      atTop (𝓝 (1 / (X.m : ℝ))) := by simpa using X.weight_limit i 0
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ =>
      ((hw i).mul (hw j)).mul_const (if Pass (X.rep i) (X.rep j) then (0:ℝ) else 1)
  refine ht.congr' (Eventually.of_forall fun R => ?_)
  simp only [rate, failures, Finset.sum_div, h, Finset.sum_const, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Cell
end Periodic
