-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Base

@[expose] public section
noncomputable section
namespace OddGrids
open Filter
open scoped Topology Classical

/-! ## The three nearest lifts in the ternary case (§4) -/

private lemma p4_zero : (0 : E4) ∈ P4 :=
  Or.inl ⟨fun _ => 0, by simp⟩

private lemma p4_sub {x y : E4} (hx : x ∈ P4) (hy : y ∈ P4) : x - y ∈ P4 := by
  rcases hx with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases hy with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact Or.inl ⟨fun i => u i - v i, by intro i; simp [hu, hv]⟩
  · refine Or.inr ⟨fun i => u i - v i - 1, ?_⟩
    intro i
    simp only [PiLp.sub_apply, hu, hv, Int.cast_sub, Int.cast_one]
    ring
  · refine Or.inr ⟨fun i => u i - v i, ?_⟩
    intro i
    simp only [PiLp.sub_apply, hu, hv, Int.cast_sub]
    ring
  · refine Or.inl ⟨fun i => u i - v i, ?_⟩
    intro i
    simp only [PiLp.sub_apply, hu, hv, Int.cast_sub]
    ring

private lemma p4_neg {x : E4} (hx : x ∈ P4) : -x ∈ P4 := by
  simpa using p4_sub p4_zero hx

private lemma p4_add {x y : E4} (hx : x ∈ P4) (hy : y ∈ P4) : x + y ∈ P4 := by
  simpa using p4_sub hx (p4_neg hy)

theorem V_period (b : ℝ) (t w : E4) (hw : w ∈ P4) : V b (t + w) = V b t := by
  let e : P4 ≃ P4 :=
    { toFun := fun v => ⟨w + v.val, p4_add hw v.property⟩
      invFun := fun v => ⟨v.val - w, p4_sub v.property hw⟩
      left_inv := fun v => Subtype.ext (by simp)
      right_inv := fun v => Subtype.ext (by simp) }
  unfold V
  rw [← e.tsum_eq (fun v => Real.exp (-b * ‖t + v.val‖ ^ 2))]
  exact tsum_congr fun v => by simp [e, add_assoc]

/-- An integral nonzero vector has a coordinate of magnitude at least one.
For a half-integral vector all four coordinates contribute at least 1/4. -/
lemma p4_min {x : E4} (hx : x ∈ P4) (hne : x ≠ 0) : 1 ≤ ‖x‖ ^ 2 := by
  rcases hx with ⟨z, hz⟩ | ⟨z, hz⟩
  · obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! he
      apply hne
      ext i
      simp [hz, he]
    have hle : 1 ≤ ‖x‖ := by
      refine le_trans ?_ (PiLp.norm_apply_le x i)
      rw [Real.norm_eq_abs, hz i]
      have h : (1 : ℝ) ≤ z i ∨ (z i : ℝ) ≤ -1 := by
        exact_mod_cast (show (1 : ℤ) ≤ z i ∨ z i ≤ -1 by omega)
      rcases h with h | h
      · exact h.trans (le_abs_self _)
      · exact (show (1 : ℝ) ≤ -(z i : ℝ) by linarith).trans (neg_le_abs _)
    nlinarith
  · rw [EuclideanSpace.real_norm_sq_eq]
    calc
      (1 : ℝ) = ∑ _ : Fin 4, (1 / 4 : ℝ) := by norm_num
      _ ≤ ∑ i, (x i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hz i]
        have h : 0 ≤ (z i : ℝ) ∨ (z i : ℝ) ≤ -1 := by
          exact_mod_cast (show (0 : ℤ) ≤ z i ∨ z i ≤ -1 by omega)
        rcases h with h | h <;> nlinarith

private lemma lift_separation (t : E4) {u v : P4} (huv : u ≠ v) :
    1 ≤ ‖(t + (u : E4)) - (t + (v : E4))‖ ^ 2 := by
  rw [add_sub_add_left_eq_sub]
  exact p4_min (p4_sub u.property v.property) (sub_ne_zero.mpr (mt Subtype.ext huv))

private lemma three_sum_zero (x y z : E4)
    (hx : ‖x‖ ^ 2 = 1 / 3) (hy : ‖y‖ ^ 2 = 1 / 3) (hz : ‖z‖ ^ 2 = 1 / 3)
    (hxy : 1 ≤ ‖x - y‖ ^ 2) (hxz : 1 ≤ ‖x - z‖ ^ 2) (hyz : 1 ≤ ‖y - z‖ ^ 2) :
    x + y + z = 0 := by
  have hid : ‖x + y + z‖ ^ 2 + ‖x - y‖ ^ 2 + ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2 =
      3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
    simp only [norm_add_sq_real, norm_sub_sq_real, inner_add_left]
    ring
  apply norm_eq_zero.mp
  nlinarith [sq_nonneg ‖x + y + z‖]

private def zeroShift : P4 := ⟨0, p4_zero⟩

private def halfShift (n : ℤ) : P4 :=
  let z : Fin 4 → ℤ := ![n, -1, -1, -1]
  ⟨WithLp.toLp 2 (fun i => (z i : ℝ) + 1 / 2), Or.inr ⟨z, fun _ => rfl⟩⟩

private lemma target_three (b : ℝ) (hb : 0 < b)
    (hs : ∀ x : E4, ∀ b : ℝ, 0 < b →
      Summable (fun w : P4 => Real.exp (-b * ‖x + (w : E4)‖^2))) :
    3 * Real.exp (-b / 3) ≤ V b target := by
  have h₀ : zeroShift ≠ halfShift 0 := by
    intro he
    have := congrArg (fun w : P4 => (w : E4) 0) he
    norm_num [zeroShift, halfShift] at this
  have h₁ : zeroShift ≠ halfShift (-1) := by
    intro he
    have := congrArg (fun w : P4 => (w : E4) 0) he
    norm_num [zeroShift, halfShift] at this
  have h₂ : halfShift 0 ≠ halfShift (-1) := by
    intro he
    have := congrArg (fun w : P4 => (w : E4) 0) he
    norm_num [halfShift] at this
  have hsq₀ : ‖target + (zeroShift : E4)‖ ^ 2 = 1 / 3 := by
    norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, target, zeroShift]
  have hsq₁ : ‖target + (halfShift 0 : E4)‖ ^ 2 = 1 / 3 := by
    norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, target, halfShift]
  have hsq₂ : ‖target + (halfShift (-1) : E4)‖ ^ 2 = 1 / 3 := by
    norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, target, halfShift]
  refine le_trans ?_ ((hs target b hb).sum_le_tsum
    {zeroShift, halfShift 0, halfShift (-1)} (fun _ _ => (Real.exp_pos _).le))
  simp [h₀, h₁, h₂, hsq₀, hsq₁, hsq₂, div_eq_mul_inv]
  linarith

/-- The single-lift lower bound at the ternary target. -/
lemma target_lower (b : ℝ) (hb : 0 < b)
    (hs : ∀ x : E4, ∀ b : ℝ, 0 < b →
      Summable (fun w : P4 => Real.exp (-b * ‖x + (w : E4)‖^2))) :
    Real.exp (-b/3) ≤ V b target := by
  linarith [target_three b hb hs, Real.exp_pos (-b / 3)]

private def liftWeight (t : E4) (w : P4) : ℝ :=
  if ‖t + (w : E4)‖ ^ 2 = 1 / 3 then 1 else 0

private lemma scaled_term (b r : ℝ) :
    Real.exp (b / 3) * Real.exp (-b * r) = Real.exp (b * (1 / 3 - r)) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- After rescaling, only lifts at squared distance 1/3 survive.
For all b ≥ 1 the rescaled summands at rate one dominate the series. -/
private lemma lift_limit (t : E4) (ht : Far 3 t)
    (hs : ∀ x : E4, ∀ b : ℝ, 0 < b →
      Summable (fun w : P4 => Real.exp (-b * ‖x + (w : E4)‖^2))) :
    Tendsto (fun b : ℝ => Real.exp (b / 3) * V b t) atTop (𝓝 (∑' w, liftWeight t w)) := by
  have hle (w : P4) : 1 / 3 ≤ ‖t + (w : E4)‖ ^ 2 := by
    simpa using ht w w.property
  simp_rw [V, ← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence
    ((hs t 1 one_pos).mul_left (Real.exp (1 / 3))) ?_ ?_
  · intro w
    simp only [liftWeight, scaled_term]
    split
    · next he => simp [he]
    · next he =>
      have hneg := sub_neg.mpr (lt_of_le_of_ne (hle w) (Ne.symm he))
      exact Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hneg)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
    intro w
    rw [scaled_term, scaled_term, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_right hb (sub_nonpos.mpr (hle w))

private lemma exists_lift_outside (t : E4) (hl : 3 ≤ ∑' w, liftWeight t w)
    (s : Finset P4) (hc : s.card < 3) :
    ∃ w : P4, w ∉ s ∧ ‖t + (w : E4)‖ ^ 2 = 1 / 3 := by
  by_contra! h
  have hzero (w : P4) (hw : w ∉ s) : liftWeight t w = 0 := ite_eq_right (h w hw)
  have hlt : (∑' w, liftWeight t w) < 3 := by
    calc
      _ = ∑ w ∈ s, liftWeight t w := tsum_eq_sum hzero
      _ ≤ ∑ _ ∈ s, (1 : ℝ) := by
        refine Finset.sum_le_sum fun w _ => ?_
        unfold liftWeight
        split <;> norm_num
      _ = (s.card : ℝ) := by simp
      _ < 3 := by exact_mod_cast hc
  exact hlt.not_ge hl

/-- The ternary comparison on the gap region forces three distinct nearest
lifts. Their sum vanishes, so three times the original point belongs to P. -/
theorem ternary_lifts (t : E4) (ht : Far 3 t)
    (h : ∀ b : ℝ, 0 < b → V b target ≤ V b t)
    (hs : ∀ x : E4, ∀ b : ℝ, 0 < b →
      Summable (fun w : P4 => Real.exp (-b * ‖x + (w : E4)‖^2))) :
    Torsion 3 t := by
  have hl : 3 ≤ ∑' w, liftWeight t w := by
    refine ge_of_tendsto (lift_limit t ht hs) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    calc
      (3 : ℝ) = Real.exp (b / 3) * (3 * Real.exp (-b / 3)) := by
        rw [mul_left_comm, ← Real.exp_add, show b / 3 + -b / 3 = 0 by ring,
          Real.exp_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((target_three b hb hs).trans (h b hb))
        (Real.exp_pos _).le
  obtain ⟨u, _, hu⟩ := exists_lift_outside t hl ∅ (by simp)
  obtain ⟨v, hvu, hv⟩ := exists_lift_outside t hl {u} (by simp)
  simp only [Finset.mem_singleton] at hvu
  obtain ⟨w, hwuv, hw⟩ := exists_lift_outside t hl {u, v} (by simp [Ne.symm hvu])
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwuv
  have hsum := three_sum_zero _ _ _ hu hv hw (lift_separation t (Ne.symm hvu))
    (lift_separation t (Ne.symm hwuv.1)) (lift_separation t (Ne.symm hwuv.2))
  have heq : (3 : ℝ) • t = -((u : E4) + (v : E4) + (w : E4)) := by
    apply eq_neg_of_add_eq_zero_left
    convert hsum using 1
    module
  unfold Torsion
  rw [Nat.cast_ofNat, heq]
  exact p4_neg (p4_add (p4_add u.property v.property) w.property)

end OddGrids
