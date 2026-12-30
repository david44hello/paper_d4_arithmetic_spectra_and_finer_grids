-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see Apache-2.0.txt.
-- Adapted for indexed occurrences and Lean 4.37.1 from D4Crystallization,
-- Core/PeriodicWindow.lean and Core/PeriodicDensity.lean, version b176a54d4d4f.
module
public import Periodic.Defs

public import Mathlib

@[expose] public section
noncomputable section
namespace Periodic

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

variable (b : Module.Basis (Fin 4) ℝ E4)

theorem per_add (m n : Fin 4 → ℤ) : per b (m + n) = per b m + per b n := by
  simp [per, add_smul, Finset.sum_add_distrib]

theorem per_sub (m n : Fin 4 → ℤ) : per b (m - n) = per b m - per b n := by
  simp [per, sub_smul, Finset.sum_sub_distrib]

theorem per_injective : Function.Injective (per b) := by
  intro m n h
  funext i
  have h1 := per_repr b m i
  rw [h, per_repr] at h1
  exact_mod_cast h1.symm

theorem mem_span_iff_per (x : E4) : x ∈ Submodule.span ℤ (Set.range b) ↔ ∃ n, x = per b n := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, rfl⟩

/-- The volume of the unit ball. -/
def ballVol : ℝ := (volume (Metric.ball (0 : E4) 1)).toReal

theorem ballVol_pos : 0 < ballVol := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

theorem volume_ball_real (c : E4) {r : ℝ} (hr : 0 ≤ r) : (volume (Metric.ball c r)).toReal = r ^ 4 * ballVol := by
  rw [Measure.addHaar_ball volume c hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem cellVol_pos : 0 < cellVol b :=
  ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero b) (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne

theorem mem_classIdx {a : E4} {ρ : ℝ} {n : Fin 4 → ℤ} : n ∈ classIdx b a ρ ↔ ‖a + per b n‖ < ρ := by
  rw [classIdx, Finset.mem_filter, Set.Finite.mem_toFinset]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  change ‖per b n - -a‖ ≤ ρ
  rw [sub_neg_eq_add, add_comm]
  exact h.le

theorem cell_decompose (z : E4) : ∃ n : Fin 4 → ℤ, z - per b n ∈ ZSpan.fundamentalDomain b := by
  refine ⟨fun i => ⌊b.repr z i⌋, ?_⟩
  rw [ZSpan.mem_fundamentalDomain]
  intro i
  rw [map_sub, sub_apply, per_repr]
  exact ⟨by linarith [Int.floor_le (b.repr z i)], by linarith [Int.lt_floor_add_one (b.repr z i)]⟩

theorem cell_unique {z : E4} {n n' : Fin 4 → ℤ} (h : z - per b n ∈ ZSpan.fundamentalDomain b) (h' : z - per b n' ∈ ZSpan.fundamentalDomain b) :
    n = n' := by
  rw [ZSpan.mem_fundamentalDomain] at h h'
  funext i
  have h1 := h i
  have h2 := h' i
  rw [map_sub, sub_apply, per_repr] at h1 h2
  have h3 : (n i : ℝ) < n' i + 1 := by linarith [h1.1, h2.2]
  have h4 : (n' i : ℝ) < n i + 1 := by linarith [h2.1, h1.2]
  have h5 : n i < n' i + 1 := by exact_mod_cast h3
  have h6 : n' i < n i + 1 := by exact_mod_cast h4
  omega

/-- The number of points of a class in a ball, compared with volumes of balls. -/
theorem class_count (a : E4) : ∃ c : ℝ, 0 ≤ c ∧ ∀ ρ : ℝ, c ≤ ρ →
    (ρ - c) ^ 4 * ballVol ≤ (classIdx b a ρ).card * cellVol b ∧ (classIdx b a ρ).card * cellVol b ≤ (ρ + c) ^ 4 * ballVol := by
  obtain ⟨D, hD⟩ := (isBounded_iff_forall_norm_le).1 (ZSpan.fundamentalDomain_isBounded b)
  refine ⟨|D| + ‖a‖, by positivity, fun ρ hρ => ?_⟩
  set A : (Fin 4 → ℤ) → Set E4 := fun n => (fun z => per b n + z) '' ZSpan.fundamentalDomain b with hA
  have hAm : ∀ n z, z ∈ A n ↔ z - per b n ∈ ZSpan.fundamentalDomain b := by
    intro n z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · intro h
      exact ⟨z - per b n, h, by abel⟩
  have hvolA : ∀ n, volume (A n) = volume (ZSpan.fundamentalDomain b) := fun n => by rw [hA]; simp only [Set.image_add_left, measure_preimage_add]
  have hmeas : ∀ n, MeasurableSet (A n) := by
    intro n
    simp only [hA, Set.image_add_left]
    exact (measurable_const_add _) (ZSpan.fundamentalDomain_measurableSet b)
  have hfin : volume (ZSpan.fundamentalDomain b) ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  have hU : (volume (⋃ n ∈ classIdx b a ρ, A n)).toReal = (classIdx b a ρ).card * cellVol b := by
    rw [measure_biUnion_finset (fun n _ n' _ hne => Set.disjoint_left.2 fun z hz hz' => hne (cell_unique b ((hAm n z).1 hz) ((hAm n' z).1 hz')))
      fun n _ => hmeas n, Finset.sum_congr rfl fun n _ => hvolA n, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    rfl
  have hUfin : volume (⋃ n ∈ classIdx b a ρ, A n) ≠ ⊤ :=
    ((measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun n _ => by rw [hvolA]; exact hfin.lt_top)).ne
  have hw : ∀ w ∈ ZSpan.fundamentalDomain b, ‖w‖ ≤ |D| := fun w hw => (hD w hw).trans (le_abs_self D)
  constructor
  · rw [← hU, ← volume_ball_real 0 (by linarith)]
    refine ENNReal.toReal_mono hUfin (measure_mono fun z hz => ?_)
    rw [mem_ball_zero_iff] at hz
    obtain ⟨n, hn⟩ := cell_decompose b z
    refine Set.mem_iUnion₂.2 ⟨n, (mem_classIdx b).2 ?_, (hAm n z).2 hn⟩
    have h1 : a + per b n = a + z - (z - per b n) := by abel
    rw [h1]
    have h2 := norm_sub_le (a + z) (z - per b n)
    have h3 := norm_add_le a z
    have h4 := hw _ hn
    linarith
  · rw [← hU, ← volume_ball_real 0 (by linarith [abs_nonneg D, norm_nonneg a])]
    refine ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono fun z hz => ?_)
    obtain ⟨n, hn, hz⟩ := Set.mem_iUnion₂.1 hz
    rw [mem_ball_zero_iff]
    have h1 := hw _ ((hAm n z).1 hz)
    have h2 := (mem_classIdx b).1 hn
    have h3 : z = (z - per b n) + ((a + per b n) - a) := by abel
    rw [h3]
    have h4 := norm_add_le (z - per b n) ((a + per b n) - a)
    have h5 := norm_sub_le (a + per b n) a
    linarith

theorem shifted_ratio (c : ℝ) : Tendsto (fun ρ : ℝ => (ρ + c) ^ 4 / ρ ^ 4) atTop (nhds 1) := by
  have h1 : Tendsto (fun ρ : ℝ => (1 + c / ρ) ^ 4) atTop (nhds 1) := by
    have := ((tendsto_const_nhds (x := c)).div_atTop tendsto_id).const_add 1 |>.pow 4
    simpa using this
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with ρ hρ
  rw [← div_pow]
  congr 1
  field_simp

theorem class_limit (a : E4) (c' : ℝ) :
    Tendsto (fun ρ : ℝ => ((classIdx b a (ρ + c')).card : ℝ) / ρ ^ 4) atTop (nhds (ballVol / cellVol b)) := by
  obtain ⟨c, hc, hcount⟩ := class_count b a
  have hV := cellVol_pos b
  have hlow := (shifted_ratio (c' - c)).mul_const (ballVol / cellVol b)
  have hup := (shifted_ratio (c' + c)).mul_const (ballVol / cellVol b)
  rw [one_mul] at hlow hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (c + |c'| + 1)] with ρ hρ
    have hρ0 : 0 < ρ := by linarith [abs_nonneg c']
    have h1 := (hcount (ρ + c') (by linarith [neg_abs_le c'])).1
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : ρ + c' - c = ρ + (c' - c) := by ring
    rw [h2] at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ρ ^ 4)]
  · filter_upwards [Filter.eventually_ge_atTop (c + |c'| + 1)] with ρ hρ
    have hρ0 : 0 < ρ := by linarith [abs_nonneg c']
    have h1 := (hcount (ρ + c') (by linarith [neg_abs_le c'])).2
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : ρ + c' + c = ρ + (c' + c) := by ring
    rw [h2] at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ρ ^ 4)]

end Periodic
