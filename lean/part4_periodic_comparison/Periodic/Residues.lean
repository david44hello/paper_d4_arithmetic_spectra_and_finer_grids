-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

public import Periodic.Quantize

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

namespace Cell

variable (X : Cell) {r t : ℝ} {p y x a b : E4}

theorem sq_change (hi : X.Integral) (hm : X.Mixed)
    (hp : X.Site p) (hy : X.Site y) (ha : a ∈ X.K) (hb : b ∈ X.K) :
    Whole (‖p+a-(y+b)‖^2 - ‖p-y‖^2) := by
  have hab := X.K.sub_mem ha hb
  rw [add_sub_add_comm, norm_add_sq_real]
  convert (hm p hp y hy _ hab).add (hi _ hab) using 1
  unfold dot2
  ring

theorem step_translate (hi : X.Integral) (hm : X.Mixed)
    (hp : X.Site p) (hy : X.Site y) (ha : a ∈ X.K) (hb : b ∈ X.K)
    (h : X.Step r t p y) : X.Step r t (p+a) (y+b) := by
  intro z hz hd
  obtain ⟨q, rfl⟩ : ∃ q, z = q+a := ⟨z-a, by abel⟩
  rw [add_sub_add_right_eq_sub] at hd
  have hq : X.Site q := by simpa using X.add_site hz (X.K.neg_mem ha)
  refine (near_iff ?_).mp (h q hq hd)
  convert ((X.sq_change hi hm hq hy ha hb).sub (X.sq_change hi hm hp hy ha hb)).symm using 1
  ring

theorem step_limit (hi : X.Integral) (hm : X.Mixed) (R θ : ℝ) :
    Tendsto (X.rate (X.Step R θ)) atTop (𝓝 (X.cellRate (X.Step R θ))) := by
  apply X.rate_limit
  intro i j k l
  constructor
  · intro h
    have h' := X.step_translate hi hm (X.pt_site i k) (X.pt_site j l)
      (X.K.neg_mem (X.per_mem k)) (X.K.neg_mem (X.per_mem l)) h
    simpa [pt] using h'
  · exact X.step_translate hi hm (X.rep_site i) (X.rep_site j) (X.per_mem k) (X.per_mem l)

theorem absolute_limit (hi : X.Integral) (hm : X.Mixed) (θ : ℝ) :
    Tendsto (X.rate (Absolute θ)) atTop (𝓝 (X.cellRate (Absolute θ))) :=
  X.rate_limit _ fun i j k l =>
    near_iff (X.sq_change hi hm (X.rep_site i) (X.rep_site j) (X.per_mem k) (X.per_mem l))

/-- Given a covering bound and both integrality results, a passing pair certifies the column. -/
theorem column (hr : X.Covers r) (hi : X.Integral) (hm : X.Mixed)
    (hy : X.Site y) (h : X.Step r t p y) (hx : X.Site x) : Absolute (2*t) x y := by
  obtain ⟨v,hv,hyv,hd⟩ := X.nearest hr hy p
  have hr0 := (norm_nonneg _).trans hd
  have he := h _ hyv (by linarith)
  rw [add_sub_cancel_left] at he
  obtain ⟨u,hu,hxu,hdu⟩ := X.nearest hr hx p
  have hdif := (h _ hxu (by linarith)).sub he
  rw [two_mul]
  have hs := X.sq_change hi hm hx hy hu X.K.zero_mem
  rw [add_zero] at hs
  apply hdif.congr
  change Whole _
  convert hs.sub (hi _ hv) using 1
  ring

theorem badMass_nonneg (θ : ℝ) : 0 ≤ X.badMass θ := by
  apply Finset.sum_nonneg
  intro i _
  split <;> positivity

theorem badMass_le (hr : X.Covers r) (hi : X.Integral) (hm : X.Mixed) (θ : ℝ) :
    X.badMass (2*θ) ≤ X.cellRate (X.Step r θ) := by
  have hx : (X.m : ℝ) ≠ 0 := by exact_mod_cast X.pos.ne'
  unfold cellRate
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  by_cases hg : X.Good (2*θ) (X.rep j)
  · rw [ite_eq_left hg, mul_zero]
    exact Finset.sum_nonneg fun i _ => by split <;> positivity
  · have hn (i : Fin X.m) : ¬ X.Step r θ (X.rep i) (X.rep j) := fun h =>
      hg fun _ hx => X.column hr hi hm (X.rep_site j) h hx
    simp only [ite_eq_right hg, ite_eq_right (hn _), mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by field_simp)

theorem square_bound (θ : ℝ) : X.cellRate (Absolute θ) ≤ X.badMass θ ^ 2 := by
  unfold badMass
  rw [sq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : Absolute θ (X.rep i) (X.rep j)
  · rw [ite_eq_left h, mul_zero]
    split <;> split <;> positivity
  · have hi : ¬ X.Good θ (X.rep i) := fun hi => h (by
      simpa only [Absolute, norm_sub_rev (X.rep j) (X.rep i)] using hi _ (X.rep_site j))
    have hj : ¬ X.Good θ (X.rep j) := fun hj => h (hj _ (X.rep_site i))
    simp [h, hi, hj]

/-- Section 2. Any covering bound suffices when t < 1/12 and the step failure fraction is below 1/2. -/
theorem proposition (hr : X.Covers r) (ht : t < 1/12)
    (h : X.defect (X.Step r t) < 1/2) :
    X.Integral ∧ X.Mixed ∧
    (∀ θ, Tendsto (X.rate (Absolute θ)) atTop (𝓝 (X.defect (Absolute θ)))) ∧
    (∀ θ, Tendsto (X.rate (X.Step r θ)) atTop (𝓝 (X.defect (X.Step r θ)))) ∧
    X.defect (Absolute (2*t)) ≤ X.defect (X.Step r t) ^ 2 ∧
    1 - X.defect (X.Step r t) ≤ 1 - X.badMass (2*t) := by
  have hi := X.integral_of_steps hr ht h
  have hm := X.mixed_of_steps hr ht h
  have A := X.absolute_limit hi hm
  have S := X.step_limit hi hm r
  have hj : X.defect (X.Step r t) = X.cellRate (X.Step r t) := (S t).liminf_eq
  have hb := X.badMass_le hr hi hm t
  refine ⟨hi, hm, fun θ => ?_, fun θ => ?_, ?_, ?_⟩
  · rw [defect, (A θ).liminf_eq]
    exact A θ
  · rw [defect, (S θ).liminf_eq]
    exact S θ
  · rw [hj, defect, (A (2*t)).liminf_eq]
    exact (X.square_bound _).trans (pow_le_pow_left₀ (X.badMass_nonneg _) hb 2)
  · rw [hj]
    exact sub_le_sub_left hb 1

end Cell
end Periodic
