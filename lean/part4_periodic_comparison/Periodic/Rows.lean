-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

public import Mathlib

@[expose] public section

noncomputable section

namespace Periodic

private theorem two_div_lt_of_sq {v b : ℝ}
    (hv : 0 < v) (hb : 0 < b) (hsq : 4 < b ^ 2 * v ^ 2) :
    2 / v < b := by
  apply (div_lt_iff₀ hv).2
  by_contra! h
  linarith only [hsq, mul_self_le_mul_self (mul_pos hb hv).le h]

/-- Every row has `mk ≤ 6`, and even at the smallest permitted fraction
its simplex count lower bound strictly exceeds `1.2`. -/
theorem AKRow.bounds {k m : ℕ} {V₀ f : ℝ}
    (row : AKRow k m V₀) (hf : 0.995 ≤ f) :
    (m : ℝ) * k ≤ 6 ∧
      1.2 < 2 * (m : ℝ) * ((k : ℝ) * f - 2 / V₀) := by
  have ht : 0 < (m : ℝ) ∧ (m : ℝ) * k ≤ 6 ∧
      2 / V₀ < (k : ℝ) * 0.995 - 0.6 / (m : ℝ) := by
    cases row <;>
      refine ⟨by norm_num, by norm_num,
        two_div_lt_of_sq (by positivity) (by norm_num) ?_⟩ <;>
      simp (disch := positivity) only [div_pow, mul_pow, Real.sq_sqrt] <;>
      norm_num
  obtain ⟨hm, hmk, hgap⟩ := ht
  refine ⟨hmk, ?_⟩
  have hk : 0 ≤ (k : ℝ) := by positivity
  have hlt : 0.6 / (m : ℝ) < (k : ℝ) * f - 2 / V₀ := by
    linarith only [hgap, mul_le_mul_of_nonneg_left hf hk]
  have hmul := (div_lt_iff₀ hm).mp hlt
  norm_num at hmul ⊢
  linarith only [hmul]

/-- Section 4 excludes each table row using just the simplex count
inequality for that particular triple. -/
theorem AKRow.excluded {k m : ℕ} {V₀ C U f : ℝ}
    (row : AKRow k m V₀)
    (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hcharge : 9 * C + 2 * U ≤ 1.8)
    (hf : 0.995 ≤ f)
    (hcount : 2 * (m : ℝ) * ((k : ℝ) * f - 2 / V₀) ≤
      (m : ℝ) * k * C + U) :
    False := by
  obtain ⟨hmk, hlower⟩ := row.bounds hf
  -- The charge bound gives mk C + U ≤ 6 C + U ≤ 1.2.
  have hupper : (m : ℝ) * k * C + U ≤ 1.2 := by
    norm_num at hcharge ⊢
    linarith only [hcharge, hU, mul_le_mul_of_nonneg_right hmk hC]
  exact hlower.not_ge (hcount.trans hupper)

/-- The collision bound in Section 4 gives the strict covolume cutoff
needed for the second covolume lemma of AM §4. -/
theorem covolume_lt_sqrt_five_of_collision {V C U f : ℝ}
    (hU : 0 ≤ U)
    (hcharge : 9 * C + 2 * U ≤ 1.8)
    (hf : 0.995 ≤ f)
    (hcollision : 2 * (f - 2 / V) ≤ C) :
    V < Real.sqrt 5 := by
  have hlower : (0.895 : ℝ) ≤ 2 / V := by
    norm_num at hcharge hf ⊢
    linarith only [hU, hcharge, hf, hcollision]
  have hstrict : 2 / Real.sqrt 5 < (0.895 : ℝ) := by
    refine two_div_lt_of_sq (by positivity) (by norm_num) ?_
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  by_contra! hV
  have hupper : 2 / V ≤ 2 / Real.sqrt 5 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hV
  exact hstrict.not_ge (hlower.trans hupper)

end Periodic

end
