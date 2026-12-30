-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Limits
public import OddGrids.Atom

@[expose] public section
noncomputable section
namespace OddGrids
open Real MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal Classical

variable {k : ℕ}

/-- Lemmas used in the passage from a bounded subsequence to a limiting spectrum.
The assembly theorem below the library supplies the finite spectra and measure bounds. -/
structure ComparisonTools (k : ℕ) : Prop where
  allowed : Allowed k
  spectra : FiniteSpectra k
  compact : WeakCompact
  lattice : LatticeBoxUpper k
  boxes : FejerBoxes
  theta : ThetaDuality
  gauss : GaussianFacts
  prob : ∀ b, 0 < b → ProbBound k b
  strict : ∀ b, 0 < b → V b 0 < m k * J k b

theorem limiting_comparison (T : ComparisonTools k) {s : ℕ → Sample k}
    {a : ℝ} (ha : 0 < a) {μ : Measure E4} (obs : Observed s a μ)
    (hr : Tendsto (fun n => (s n).radius) atTop atTop) (hd : Dense s) :
    1 + energyD4 a ≤ factor (dualRate k a) * (∫ t, V (dualRate k a) t ∂μ) ∧
      (factor (dualRate k a) * (∫ t, V (dualRate k a) t ∂μ) = 1 + energyD4 a →
        μ.real Set.univ = 1 ∧ μ.real {0} = p k ∧ ∀ᵐ t ∂μ, Torsion k t) := by
  let _ := obs.finite
  have hb := dual_pos T.allowed ha
  have hm : 1 ≤ μ.real Set.univ := ge_of_tendsto' obs.mass (fun n =>
    le_add_of_nonneg_right (collisions_nonneg (s n)))
  have hp := observed_atom T.allowed T.lattice T.boxes obs hr hd
  obtain ⟨_,hJ,hcase⟩ := atom_bound T.allowed hb (T.prob _ hb) (T.strict _ hb)
    μ obs.reduced obs.positive hp hm (T.gauss.integrable _ hb μ obs.finite)
  rw [← theta_value T.allowed T.theta ha]
  exact ⟨mul_le_mul_of_nonneg_left hJ (fact_pos hb).le,
    fun he => hcase (mul_left_cancel₀ (fact_pos hb).ne' he)⟩

private lemma dense_comp {s : ℕ → Sample k} (hd : Dense s)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : Dense (s ∘ φ) :=
  fun u hu => hφ.eventually (hd u hu)

private lemma select_bad {P : ℕ → Prop} (h : ¬ ∀ᶠ n in atTop, P n) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ n, ¬ P (φ n) := by
  simp only [eventually_atTop] at h
  push Not at h
  choose φ hge hp using h
  exact ⟨φ,tendsto_atTop_mono hge tendsto_id,hp⟩

theorem comparison_real (T : ComparisonTools k) {s : ℕ → Sample k}
    (hr : Tendsto (fun n => (s n).radius) atTop atTop) (hd : Dense s)
    {a : ℝ} (ha : 0 < a) {c : ℝ} (hc : c < energyD4 a) :
    ∀ᶠ n in atTop, c ≤ (s n).energy a := by
  by_contra h
  obtain ⟨φ,hφ,hlt⟩ := select_bad h
  obtain ⟨ψ,μ,hψ,obs⟩ := extract_observed T.allowed T.spectra T.compact (s ∘ φ)
    ha (C := c) (fun n => (lt_of_not_ge (hlt n)).le)
  have hlow := (limiting_comparison T ha obs ((hr.comp hφ).comp hψ)
    (dense_comp (dense_comp hd hφ) hψ)).1
  have hhigh := le_of_tendsto' obs.energy (b := 1 + c)
    (fun n => add_le_add_right (lt_of_not_ge (hlt (ψ n))).le _)
  linarith

theorem comparison_liminf (T : ComparisonTools k) {s : ℕ → Sample k}
    (hr : Tendsto (fun n => (s n).radius) atTop atTop) (hd : Dense s)
    {a : ℝ} (ha : 0 < a) :
    reference a ≤ liminf (fun n => ENNReal.ofReal ((s n).energy a)) atTop := by
  apply le_of_forall_lt
  intro c hc
  obtain ⟨d,hcd,hd'⟩ := exists_between hc
  have hdt : d ≠ ∞ := (hd'.trans_le le_top).ne
  have hdreal : d.toReal < energyD4 a := by
    by_contra! h
    exact hd'.not_ge ((ENNReal.ofReal_le_iff_le_toReal hdt).mpr h)
  apply hcd.trans_le
  refine le_liminf_of_le (h := ?_)
  filter_upwards [comparison_real T hr hd ha hdreal] with n hn
  simpa only [ENNReal.ofReal_toReal hdt] using ENNReal.ofReal_le_ofReal hn

theorem minimizing_subsequence (T : ComparisonTools k) {s : ℕ → Sample k}
    (hr : Tendsto (fun n => (s n).radius) atTop atTop) (hd : Dense s)
    {a : ℝ} (ha : 0 < a) (he : Tendsto (fun n => (s n).energy a) atTop (𝓝 (energyD4 a))) :
    ∃ (φ : ℕ → ℕ) (μ : Measure E4), Tendsto φ atTop atTop ∧ Observed (s ∘ φ) a μ ∧
      μ.real Set.univ = 1 ∧ μ.real {0} = p k ∧ ∀ᵐ t ∂μ, Torsion k t := by
  obtain ⟨C,hC⟩ := he.bddAbove_range
  obtain ⟨φ,μ,hφ,obs⟩ := extract_observed T.allowed T.spectra T.compact s ha
    (C := C) (fun n => hC (Set.mem_range_self n))
  exact ⟨φ,μ,hφ,obs,(limiting_comparison T ha obs (hr.comp hφ) (dense_comp hd hφ)).2
    (tendsto_nhds_unique obs.energy ((he.comp hφ).const_add 1))⟩

theorem density_at_equality (T : ComparisonTools k) {s : ℕ → Sample k}
    (hr : Tendsto (fun n => (s n).radius) atTop atTop) (hd : Dense s)
    {a : ℝ} (ha : 0 < a) (he : Tendsto (fun n => (s n).energy a) atTop (𝓝 (energyD4 a))) :
    Tendsto (fun n => (s n).density) atTop (𝓝 (1/2)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro c hc
    obtain ⟨d,hcd,hd'⟩ := exists_between hc
    exact (hd d hd').mono fun _ hn => hcd.trans_le hn
  intro c hc
  by_contra h
  obtain ⟨φ,hφ,hge⟩ := select_bad h
  obtain ⟨ψ,μ,hψ,obs,_,hp,_⟩ := minimizing_subsequence T (s := s ∘ φ)
    (hr.comp hφ) (dense_comp hd hφ) ha (he.comp hφ)
  have hl := observed_density T.allowed T.lattice T.boxes obs ((hr.comp hφ).comp hψ)
    (show 0 < c by linarith) (Eventually.of_forall fun n => le_of_not_gt (hge (ψ n)))
  rw [hp, p, div_le_div_iff_of_pos_right (m_pos T.allowed)] at hl
  linarith

theorem no_collisions_at_equality (T : ComparisonTools k) {s : ℕ → Sample k}
    (hr : Tendsto (fun n => (s n).radius) atTop atTop) (hd : Dense s)
    {a : ℝ} (ha : 0 < a) (he : Tendsto (fun n => (s n).energy a) atTop (𝓝 (energyD4 a))) :
    Tendsto (fun n => (s n).collisions) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hx => Eventually.of_forall fun n =>
    hx.trans_le (collisions_nonneg (s n)),?_⟩
  intro c hc
  by_contra h
  obtain ⟨φ,hφ,hge⟩ := select_bad h
  obtain ⟨ψ,μ,_,obs,hm,_,_⟩ := minimizing_subsequence T (s := s ∘ φ)
    (hr.comp hφ) (dense_comp hd hφ) ha (he.comp hφ)
  have hl := ge_of_tendsto' obs.mass (b := 1 + c)
    (fun n => add_le_add_right (le_of_not_gt (hge (ψ n))) _)
  linarith

theorem list_comparison (T : ComparisonTools k) : ListClaim k := by
  intro s hr hd a ha
  exact ⟨comparison_liminf T hr hd ha, fun he =>
    ⟨density_at_equality T hr hd ha he, no_collisions_at_equality T hr hd ha he⟩⟩

end OddGrids
