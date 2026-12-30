-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

noncomputable section

namespace Periodic

local notation "E" => EuclideanSpace ℝ (Fin 4)

variable (K : AddSubgroup E) {R : ℝ}
    (hfin : ∀ (x : E) (r : ℝ), ((K : Set E) ∩ Metric.closedBall x r).Finite)
    (hcover : ∀ x : E, ∃ v ∈ K, ‖x - v‖ ≤ R)

include hfin hcover

/-- Induction on periods by splitting a long period near its midpoint. -/
theorem short_period_induction (pred : E → Prop)
    (hshort : ∀ v ∈ K, ‖v‖ ≤ 2 * R → pred v)
    (hadd : ∀ u ∈ K, ∀ v ∈ K, pred u → pred v → pred (u + v)) :
    ∀ v ∈ K, pred v := by
  intro v hv
  by_contra hbad
  let S : Set E := {w | w ∈ K ∧ ‖w‖ ≤ ‖v‖ ∧ ¬ pred w}
  have hS : S.Finite := by
    refine (hfin 0 ‖v‖).subset ?_
    rintro w ⟨hw, hle, -⟩
    exact ⟨hw, by simpa only [Metric.mem_closedBall, dist_zero_right] using hle⟩
  obtain ⟨w, hwS, hmin⟩ := hS.toFinset.exists_min_image (fun u : E => ‖u‖)
    ⟨v, hS.mem_toFinset.mpr ⟨hv, le_rfl, hbad⟩⟩
  obtain ⟨hw, hwv, hn⟩ := hS.mem_toFinset.mp hwS
  have ih (u : E) (hu : u ∈ K) (hlt : ‖u‖ < ‖w‖) : pred u := by
    by_contra h
    exact hlt.not_ge (hmin u (hS.mem_toFinset.mpr ⟨hu, hlt.le.trans hwv, h⟩))
  have hlong : 2 * R < ‖w‖ :=
    lt_of_not_ge fun h => hn (hshort w hw h)
  let m := (2 : ℝ)⁻¹ • w
  have hsum : m + m = w := by
    dsimp only [m]
    rw [← add_smul, show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul]
  have hm : ‖m‖ = ‖w‖ / 2 := by
    dsimp only [m]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
      div_eq_mul_inv, mul_comm]
  obtain ⟨u, hu, hmu⟩ := hcover m
  have hbound : ‖m‖ + ‖m - u‖ < ‖w‖ := by
    linarith only [hm, hmu, hlong]
  have h₁ : ‖u‖ < ‖w‖ := by
    simpa only [sub_sub_cancel] using (norm_sub_le m (m - u)).trans_lt hbound
  have h₂ : ‖w - u‖ < ‖w‖ := by
    simpa only [← add_sub_assoc, hsum] using (norm_add_le m (m - u)).trans_lt hbound
  have hsub := K.sub_mem hw hu
  apply hn
  simpa only [sub_add_cancel] using
    hadd (w - u) hsub u hu (ih (w - u) hsub h₂) (ih u hu h₁)

end Periodic
