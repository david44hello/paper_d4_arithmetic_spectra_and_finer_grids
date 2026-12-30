-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Base
public import OddGrids.Lists

/-! # Convergence and periodicity of the Gaussian sum on the dual checkerboard -/

@[expose] public section
noncomputable section
namespace OddGrids
open Real MeasureTheory
open scoped Topology

private lemma add_intVec_mem (z : Fin 4 → ℤ) {w : E4} (hw : w ∈ P4) :
    intVec z + w ∈ P4 := by
  rcases hw with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact Or.inl ⟨z + v, fun i => by simp [intVec, hv]⟩
  · exact Or.inr ⟨z + v, fun i => by simp [intVec, hv, add_assoc]⟩

/-- Reindexing the sum by an integer translation works for every rate. -/
theorem V_int_shift (b : ℝ) (t : E4) (z : Fin 4 → ℤ) :
    V b (t + intVec z) = V b t := by
  have hneg : intVec (-z) = -intVec z := by ext i; simp [intVec]
  have h : ∀ w : E4, w ∈ P4 ↔ intVec z + w ∈ P4 := by
    intro w
    refine ⟨add_intVec_mem z, fun hw => ?_⟩
    simpa only [hneg, neg_add_cancel_left] using add_intVec_mem (-z) hw
  let e : P4 ≃ P4 := (Equiv.addLeft (intVec z)).subtypeEquiv h
  unfold V
  refine Eq.trans ?_ (e.tsum_eq (fun w : P4 => exp (-b * ‖t + (w : E4)‖^2)))
  apply tsum_congr
  intro w
  rw [add_assoc]
  rfl

private lemma summable_int_gaussian {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => exp (-c * (n : ℝ)^2)) := by
  simp only [summable_int_iff_summable_nat_and_neg, Int.cast_natCast, Int.cast_neg,
    neg_sq, and_self]
  exact summable_exp_nat_mul_of_ge (neg_lt_zero.mpr hc)
    (fun n => by exact_mod_cast Nat.le_self_pow two_ne_zero n)

/-- Doubling embeds both cosets of `P4` into the same integer grid. -/
private lemma doubled_coord (w : P4) (i : Fin 4) :
    ∃ n : ℤ, (n : ℝ) = 2 * (w : E4) i := by
  rcases w.property with ⟨z, hz⟩ | ⟨z, hz⟩
  · exact ⟨2 * z i, by simp [hz]⟩
  · refine ⟨2 * z i + 1, ?_⟩
    rw [hz]
    push_cast
    ring

private lemma summable_P4_origin (b : ℝ) (hb : 0 < b) :
    Summable (fun w : P4 => exp (-b * ‖(w : E4)‖^2)) := by
  choose z hz using doubled_coord
  let e : P4 → (ℤ × ℤ) × (ℤ × ℤ) := fun w => ((z w 0, z w 1), (z w 2, z w 3))
  have he : Function.Injective e := by
    intro v w h
    simp only [e, Prod.mk.injEq] at h
    apply Subtype.ext
    ext i
    have hi : z v i = z w i := by
      fin_cases i
      exacts [h.1.1, h.1.2, h.2.1, h.2.2]
    have hcast := congrArg (fun n : ℤ => (n : ℝ)) hi
    simp only [hz] at hcast
    exact mul_left_cancel₀ two_ne_zero hcast
  let f : ℤ → ℝ := fun n => exp (-(b / 4) * (n : ℝ)^2)
  have hf : Summable f := summable_int_gaussian (by positivity)
  have hf₀ : 0 ≤ f := fun _ => exp_nonneg _
  have h₂ := hf.mul_of_nonneg hf hf₀ hf₀
  have h₂₀ : 0 ≤ (fun p : ℤ × ℤ => f p.1 * f p.2) := fun _ => mul_nonneg (hf₀ _) (hf₀ _)
  have h₄ := h₂.mul_of_nonneg h₂ h₂₀ h₂₀
  refine (h₄.comp_injective he).congr fun w => ?_
  simp only [Function.comp_apply, e, f, hz, ← exp_add, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four]
  congr 1
  ring

/-- On each closed ball one Gaussian of half the rate dominates all translates,
up to a constant depending only on the ball and the rate. -/
private lemma gaussian_majorant (b : ℝ) (hb : 0 < b) (R : ℝ) :
    ∃ g : P4 → ℝ, Summable g ∧ ∀ (w : P4) (x : E4), x ∈ Metric.closedBall (0 : E4) R →
      ‖exp (-b * ‖x + (w : E4)‖^2)‖ ≤ g w := by
  refine ⟨_, (summable_P4_origin (b / 2) (by positivity)).mul_left (exp (b * R^2)), ?_⟩
  intro w x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [norm_of_nonneg (exp_nonneg _), ← exp_add, exp_le_exp]
  have h := parallelogram_law_with_norm ℝ (x + (w : E4)) x
  rw [add_sub_cancel_left] at h
  have hw : ‖(w : E4)‖^2 ≤ 2 * (‖x + (w : E4)‖^2 + R^2) := by
    linarith only [h, sq_nonneg ‖x + (w : E4) + x‖, pow_le_pow_left₀ (norm_nonneg x) hx 2]
  linarith only [mul_le_mul_of_nonneg_left hw hb.le]

/-- Locally uniform convergence of the Gaussian series gives continuity. -/
theorem continuous_V (b : ℝ) (hb : 0 < b) : Continuous (V b) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨g, hg, h⟩ := gaussian_majorant b hb (‖x‖ + 1)
  have hx : x ∈ Metric.ball (0 : E4) (‖x‖ + 1) := by simp
  apply ContinuousOn.continuousAt _ (Metric.closedBall_mem_nhds_of_mem hx)
  exact continuousOn_tsum (f := fun (w : P4) (y : E4) => exp (-b * ‖y + (w : E4)‖^2))
    (fun _ => by fun_prop) hg h

private lemma V_bounded_above (b : ℝ) (hb : 0 < b) : ∃ C : ℝ, ∀ t, V b t ≤ C := by
  let u : E4 := WithLp.toLp 2 (fun _ => (1 : ℝ))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) ‖u‖).bddAbove_image
    (continuous_V b hb).continuousOn
  refine ⟨C, fun t => ?_⟩
  let z : Fin 4 → ℤ := fun i => -⌊t i⌋
  rw [← V_int_shift b t z]
  apply hC
  refine ⟨t + intVec z, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply norm_le_norm_of_abs_le_abs
  intro i
  change |t i + ((-⌊t i⌋ : ℤ) : ℝ)| ≤ |(1 : ℝ)|
  rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _),
    abs_one]
  exact (Int.fract_lt_one _).le

/-- The Gaussian sum converges at every center and is bounded and integrable
against every finite measure for positive rates. -/
theorem gaussian_facts : GaussianFacts where
  series x b hb := by
    obtain ⟨g, hg, h⟩ := gaussian_majorant b hb ‖x‖
    exact hg.of_norm_bounded (fun w => h w x (by simp))
  bounded := V_bounded_above
  integrable b hb μ hμ := by
    obtain ⟨C, hC⟩ := V_bounded_above b hb
    refine Integrable.of_bound (continuous_V b hb).aestronglyMeasurable C (ae_of_all μ fun t => ?_)
    have hn : 0 ≤ V b t := tsum_nonneg (fun _ => exp_nonneg _)
    simpa only [norm_of_nonneg hn] using hC t

end OddGrids
