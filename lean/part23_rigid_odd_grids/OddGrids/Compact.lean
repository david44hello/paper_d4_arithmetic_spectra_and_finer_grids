-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Function.Floor
public import OddGrids.Base
public import OddGrids.Lists

@[expose] public section
noncomputable section
namespace OddGrids
open Real MeasureTheory Filter
open scoped InnerProductSpace Topology NNReal Classical

/-! Weak compactness for periodic tests in §3. We use a closed cube, so a weak limit
can charge several representatives of the zero class. Only after taking the limit
do we collect all of these at the origin. -/

/-- Apply compactness to the mass and the normalized law together. Normalization
at zero mass is harmless because we multiply back by the mass. -/
private theorem mass_subsequence {K : Type} [MetricSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K] (σ : ℕ → FiniteMeasure K)
    (C : ℝ≥0) (hC : ∀ n, (σ n).mass ≤ C) :
    ∃ (φ : ℕ → ℕ) (ρ : FiniteMeasure K), StrictMono φ ∧ Tendsto (σ ∘ φ) atTop (𝓝 ρ) := by
  let u : ℕ → ℝ≥0 × ProbabilityMeasure K := fun n => ((σ n).mass, (σ n).normalize)
  have h : IsCompact (Set.Icc 0 C ×ˢ (Set.univ : Set (ProbabilityMeasure K))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨x, _, φ, hφ, hx⟩ := h.tendsto_subseq (x := u)
    (fun n => ⟨⟨zero_le, hC n⟩, Set.mem_univ _⟩)
  refine ⟨φ, x.1 • x.2.toFiniteMeasure, hφ, ?_⟩
  have hprob := ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp hx.snd_nhds
  exact (hx.fst_nhds.smul hprob).congr (fun n =>
    (σ (φ n)).self_eq_mass_smul_normalize.symm)

private abbrev Cube := Fin 4 → Set.Icc (0 : ℝ) 1

private def foldCube (t : E4) : Cube := fun i =>
  ⟨Int.fract (t i), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

private def cubePoint (x : Cube) : E4 := WithLp.toLp 2 fun i => (x i : ℝ)

private lemma measurable_foldCube : Measurable foldCube := by
  apply Measurable.of_eval
  intro i
  exact (show Continuous (fun t : E4 => t i) by fun_prop).measurable.fract.subtype_mk

private lemma continuous_cubePoint : Continuous cubePoint := by
  unfold cubePoint
  fun_prop

private lemma measurableSet_P4 : MeasurableSet P4 := by
  let half : (Fin 4 → ℤ) → E4 := fun z => WithLp.toLp 2 fun i => (z i : ℝ) + 1 / 2
  apply Set.Countable.measurableSet
  apply ((Set.countable_range intVec).union (Set.countable_range half)).mono
  rintro t (⟨z, hz⟩ | ⟨z, hz⟩)
  · exact Or.inl ⟨z, by ext i; exact (hz i).symm⟩
  · exact Or.inr ⟨z, by ext i; exact (hz i).symm⟩

private def collectZero (x : Cube) : E4 := if cubePoint x ∈ P4 then 0 else cubePoint x

private lemma measurable_collectZero : Measurable collectZero :=
  Measurable.ite (continuous_cubePoint.measurable measurableSet_P4)
    measurable_const continuous_cubePoint.measurable

private lemma reduced_collectZero (ρ : Measure Cube) : Reduced (ρ.map collectZero) := by
  have h : MeasurableSet {t : E4 | t ∈ P4 → t = 0} := by
    simpa only [Set.union_def, Set.mem_compl_iff, Set.mem_singleton_iff, imp_iff_not_or]
      using measurableSet_P4.compl.union (measurableSet_singleton (0 : E4))
  apply (ae_map_iff measurable_collectZero.aemeasurable h).mpr
  filter_upwards with x
  unfold collectZero
  split <;> simp_all

lemma dual_pairing {v w : E4} (hv : v ∈ D4) (hw : w ∈ P4) :
    ∃ n : ℤ, ⟪v, w⟫_ℝ = (n : ℝ) := by
  obtain ⟨z, hz, q, hq⟩ := hv
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change ∃ n : ℤ, ∑ i, w i * v i = (n : ℝ)
  rcases hw with ⟨y, hy⟩ | ⟨y, hy⟩
  · refine ⟨∑ i, y i * z i, ?_⟩
    simp [hy, hz]
  · refine ⟨(∑ i, y i * z i) + q, ?_⟩
    simp_rw [hy, hz, add_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Int.cast_sum, hq]
    push_cast
    ring

/-- Convergence for all continuous periodic tests, with one subsequence. -/
lemma periodic_subsequence (ν : ℕ → Measure E4) (hν : ∀ n, IsFiniteMeasure (ν n))
    (C : ℝ) (hC : ∀ n, (ν n).real Set.univ ≤ C) :
    ∃ (φ : ℕ → ℕ) (μ : Measure E4), StrictMono φ ∧ IsFiniteMeasure μ ∧ Reduced μ ∧
      ∀ f : E4 → ℝ, Continuous f → (∀ t w, w ∈ P4 → f (t + w) = f t) →
        Tendsto (fun n => ∫ t, f t ∂ν (φ n)) atTop (𝓝 (∫ t, f t ∂μ)) := by
  let σ : ℕ → FiniteMeasure Cube := fun n => ⟨(ν n).map foldCube, by infer_instance⟩
  have hσ (n : ℕ) : (σ n).mass ≤ C.toNNReal := by
    apply NNReal.coe_le_coe.mp
    change ((ν n).map foldCube).real Set.univ ≤ _
    rw [map_measureReal_apply measurable_foldCube MeasurableSet.univ, Set.preimage_univ]
    exact (hC n).trans (Real.le_coe_toNNReal C)
  obtain ⟨φ, ρ, hφ, hρ⟩ := mass_subsequence σ _ hσ
  refine ⟨φ, (ρ : Measure Cube).map collectZero, hφ, inferInstance, reduced_collectZero _, ?_⟩
  intro f hf hp
  have hf' : Continuous (fun x => f (cubePoint x)) := hf.comp continuous_cubePoint
  have hfold (t : E4) : f (cubePoint (foldCube t)) = f t := by
    let z : Fin 4 → ℤ := fun i => ⌊t i⌋
    have ht : cubePoint (foldCube t) + intVec z = t := by
      ext i
      exact Int.fract_add_floor (t i)
    exact (hp _ (intVec z) (Or.inl ⟨z, fun _ => rfl⟩)).symm.trans (congrArg f ht)
  have hzero (x : Cube) : f (collectZero x) = f (cubePoint x) := by
    unfold collectZero
    split
    · rename_i hx
      simpa only [zero_add] using (hp 0 _ hx).symm
    · rfl
  rw [integral_map measurable_collectZero.aemeasurable hf.aestronglyMeasurable]
  simp_rw [hzero]
  apply (FiniteMeasure.tendsto_integral_of_continuous_of_compactSpace hf' hρ).congr
  intro n
  change (∫ x, f (cubePoint x) ∂(ν (φ n)).map foldCube) = _
  rw [integral_map measurable_foldCube.aemeasurable hf'.aestronglyMeasurable]
  simp_rw [hfold]

/-- Weak compactness for the Fourier and Gaussian tests used in the list argument. -/
theorem weak_compact (hc : ∀ b : ℝ, 0 < b → Continuous (V b))
    (hs : ∀ (b : ℝ) (t w : E4), w ∈ P4 → V b (t + w) = V b t) : WeakCompact := by
  rintro ν hν _ ⟨C, hC⟩
  obtain ⟨φ, μ, hφ, hμ, hr, h⟩ := periodic_subsequence ν hν C hC
  refine ⟨φ, μ, hφ, hμ, hr, ?_, fun b hb => h _ (hc b hb) (hs b)⟩
  intro v hv
  have harg (t w : E4) (hw : w ∈ P4) :
      ∃ n : ℤ, 2 * π * ⟪v, t + w⟫_ℝ = 2 * π * ⟪v, t⟫_ℝ + n * (2 * π) := by
    obtain ⟨n, hn⟩ := dual_pairing hv hw
    exact ⟨n, by rw [inner_add_right, hn, mul_add, mul_comm _ (n : ℝ)]⟩
  constructor
  · apply h (wave v) (by unfold wave; fun_prop)
    intro t w hw
    obtain ⟨n, hn⟩ := harg t w hw
    unfold wave
    rw [hn, Real.cos_add_int_mul_two_pi]
  · apply h (sine v) (by unfold sine; fun_prop)
    intro t w hw
    obtain ⟨n, hn⟩ := harg t w hw
    unfold sine
    rw [hn, Real.sin_add_int_mul_two_pi]

end OddGrids
