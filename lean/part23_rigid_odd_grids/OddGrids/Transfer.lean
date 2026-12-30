-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Comparison
public import OddGrids.Spectral
public import OddGrids.Lifts
public import OddGrids.Three
public import OddGrids.Five
public import OddGrids.Motion

@[expose] public section
noncomputable section
namespace OddGrids
open Real MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal Classical

/-- The strict inequality comes from the eight positive nonzero terms. -/
theorem three_strict (G : GaussianFacts) (O : ThreeO) (b : ℝ) (hb : 0 < b) :
    V b 0 < m 3 * J 3 b := by
  rw [O.mean b hb]
  norm_num [m]
  linarith [lt_of_lt_of_le (Real.exp_pos _) (target_lower b hb G.series)]

theorem probability_comparison (G : GaussianFacts) (O : ThreeO) (R : FiveR)
    {k : ℕ} (hk : Allowed k) {b : ℝ} (hb : 0 < b) : ProbBound k b := by
  rcases hk with rfl | rfl
  · exact probBound_three O hb (fun μ _ => G.integrable _ hb μ inferInstance)
  · exact R.bound _ hb

theorem finite_spectra (G : GaussianFacts) {H : Measure E4} (h : HaarData H)
    {k : ℕ} (hk : Allowed k) : FiniteSpectra k :=
  fun s => ⟨spectrum H s, spectrum_facts h G hk s⟩

theorem comparison_tools (G : GaussianFacts) (O : ThreeO) (R : FiveR)
    {H : Measure E4} (haar : HaarData H) (theta : ThetaDuality) (compact : WeakCompact)
    (boxes : FejerBoxes) {k : ℕ} (hk : Allowed k) (lat : LatticeBoxUpper k) :
    ComparisonTools k := by
  refine ⟨hk, finite_spectra G haar hk, compact, lat, boxes, theta, G,
    fun _ hb => probability_comparison G O R hk hb, ?_⟩
  rcases hk with rfl | rfl
  · exact three_strict G O
  · exact strict_penalty (Or.inr rfl)

theorem spectral_torsion (G : GaussianFacts) (O : ThreeO) (R : FiveR)
    {k : ℕ} (hk : Allowed k) (μ : Measure E4) (hp : IsProbabilityMeasure μ)
    (hr : Reduced μ) (hc : PositiveCoeffs μ) (hm : μ.real {0} = p k)
    (hg : ∀ᵐ t ∂μ, t = 0 ∨ Far k t) : ∀ᵐ t ∂μ, Torsion k t := by
  rcases hk with rfl | rfl
  · have hf : ∃ C : ℝ, ∀ b ≥ (1 : ℝ), ∀ t, Far 3 t → V b t ≤ C * exp (-b/3) := by
      simpa using uniform_far G (k := 3) (Or.inl rfl)
    have ht := three_target_ae O hf (fun b hb => target_lower b hb G.series) hc hm hg
    filter_upwards [hg,ht] with t hgap htarget
    by_cases h : t = 0
    · subst t
      unfold Torsion
      rw [smul_zero]
      exact Or.inl ⟨0, by simp⟩
    exact ternary_lifts t (hgap.resolve_left h) (htarget h) G.series
  · exact five_torsion G R μ hr hc hm hg

theorem integer_multiple {k : ℕ} {v : E4} (hv : v ∈ D4) : (k : ℝ) • v ∈ D4 := by
  obtain ⟨z,hz,he⟩ := hv
  refine ⟨fun i => (k:ℤ) * z i, ?_, ?_⟩
  · intro i
    simp [hz]
  rw [← Finset.mul_sum]
  exact he.mul_left _

end OddGrids
