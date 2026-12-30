-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Periods

@[expose] public section
noncomputable section
namespace OddGrids
open Real MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal Classical

variable {k : ℕ}

private lemma d4_zero : (0:E4) ∈ D4 := by
  exact ⟨0, by simp, by simp⟩

lemma coeff_origin (μ : Measure E4) : coeff μ 0 = μ.real Set.univ := by
  simp [coeff]

lemma pair_origin (s : Sample k) :
    pair s.N s.x 0 = 1 + s.collisions := by
  have hn : (s.N:ℝ) ≠ 0 := by exact_mod_cast s.pos.ne'
  have hsum (i : Fin s.N) :
      (∑ j, if s.x j - s.x i = 0 then (1:ℝ) else 0) =
        1 + ∑ j ∈ Finset.univ.erase i, if s.x j = s.x i then (1:ℝ) else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [sub_eq_zero, ite_true]
  simp only [pair, hsum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_add,
    inv_mul_cancel₀ hn, Sample.collisions]

lemma collisions_nonneg (s : Sample k) : 0 ≤ s.collisions := by
  have h := pair_zero s.x s.pos
  rw [pair_origin] at h
  linarith

lemma collisions_le (s : Sample k) (a : ℝ) : s.collisions ≤ s.energy a := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => ?_) (by positivity)
  split
  · rename_i h
    simp [h]
  · exact (exp_pos _).le

lemma dual_pos (hk : Allowed k) {a : ℝ} (ha : 0 < a) : 0 < dualRate k a := by
  have hk' : 0 < k := by rcases hk with rfl|rfl <;> decide
  unfold dualRate
  positivity

lemma fact_pos {b : ℝ} (hb : 0 < b) : 0 < factor b := by
  unfold factor
  positivity

lemma theta_value (hk : Allowed k) (th : ThetaDuality) {a : ℝ} (ha : 0 < a) :
    factor (dualRate k a) * J k (dualRate k a) = 1 + energyD4 a := by
  have hk' : (k:ℝ) ≠ 0 := by rcases hk with rfl|rfl <;> norm_num
  have he : dualRate k a / (2 * k) = π^2 / (2*a) := by
    unfold dualRate
    field_simp
  unfold J
  rw [he, th a ha]
  unfold factor dualRate p m
  field_simp [Real.pi_ne_zero]

/-- The identities to be used for each finite sample. -/
def FiniteSpectra (k : ℕ) : Prop :=
  ∀ s : Sample k, ∃ ν : Measure E4, IsFiniteMeasure ν ∧ Reduced ν ∧
    (∀ v ∈ D4, coeff ν v = pair s.N s.x v ∧ (∫ t, sine v t ∂ν) = 0) ∧
    (∀ a : ℝ, 0 < a → factor (dualRate k a) * (∫ t, V (dualRate k a) t ∂ν) = 1 + s.energy a)

/-- Limits keep track of the energy, all ordered differences and the collisions. -/
structure Observed (s : ℕ → Sample k) (a : ℝ) (μ : Measure E4) : Prop where
  finite : IsFiniteMeasure μ
  reduced : Reduced μ
  positive : PositiveCoeffs μ
  pairs : ∀ v ∈ D4, Tendsto (fun n => pair (s n).N (s n).x v) atTop (𝓝 (coeff μ v))
  mass : Tendsto (fun n => 1 + (s n).collisions) atTop (𝓝 (μ.real Set.univ))
  energy : Tendsto (fun n => 1 + (s n).energy a) atTop
    (𝓝 (factor (dualRate k a) * ∫ t, V (dualRate k a) t ∂μ))

theorem extract_observed (hk : Allowed k) (sp : FiniteSpectra k) (wk : WeakCompact)
    (s : ℕ → Sample k) {a : ℝ} (ha : 0 < a) {C : ℝ} (hb : ∀ n, (s n).energy a ≤ C) :
    ∃ (φ : ℕ → ℕ) (μ : Measure E4), Tendsto φ atTop atTop ∧ Observed (s ∘ φ) a μ := by
  choose ν hf hr hc he using fun n => sp (s n)
  have hmass (n : ℕ) : (ν n).real Set.univ = 1 + (s n).collisions := by
    rw [← coeff_origin, (hc n 0 d4_zero).1, pair_origin]
  have hC (n : ℕ) : (ν n).real Set.univ ≤ 1 + C := by
    rw [hmass]
    exact add_le_add_right ((collisions_le _ a).trans (hb n)) _
  obtain ⟨φ, μ, hφ, hμ, hred, hlim, hint⟩ := wk ν hf hr ⟨_,hC⟩
  have hp (v : E4) (hv : v ∈ D4) :
      Tendsto (fun n => pair (s (φ n)).N (s (φ n)).x v) atTop (𝓝 (coeff μ v)) :=
    (hlim v hv).1.congr' (Eventually.of_forall fun n => (hc (φ n) v hv).1)
  refine ⟨φ, μ, hφ.tendsto_atTop, hμ, hred, ?_, hp, ?_, ?_⟩
  · intro v hv
    refine ⟨ge_of_tendsto' (hp v hv) (fun _ => pair_nonneg _ _ _), ?_⟩
    exact tendsto_nhds_unique (hlim v hv).2
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hc (φ n) v hv).2.symm))
  · have hm := hp 0 d4_zero
    simp only [pair_origin, coeff_origin] at hm
    exact hm
  · exact ((hint _ (dual_pos hk ha)).const_mul _).congr'
      (Eventually.of_forall fun n => he (φ n) a ha)

theorem observed_density (hk : Allowed k) (hl : LatticeBoxUpper k) (hf : FejerBoxes)
    {s : ℕ → Sample k} {a : ℝ} {μ : Measure E4} (obs : Observed s a μ)
    (hr : Tendsto (fun n => (s n).radius) atTop atTop)
    {u : ℝ} (hu : 0 < u) (hd : ∀ᶠ n in atTop, u ≤ (s n).density) :
    2 * u / m k ≤ μ.real {0} := by
  let _ := obs.finite
  exact origin_atom_of_pair hk hl hf (fun n => (s n).N) (fun n => (s n).x)
    (fun n => (s n).radius) (fun n => (s n).center) hr (fun n => (s n).mem)
    (fun n => (s n).inside) (fun n => (s n).pos) μ obs.pairs obs.reduced u hu hd

lemma m_pos (hk : Allowed k) : 0 < m k := by
  rcases hk with rfl | rfl <;> norm_num [m]

theorem observed_atom (hk : Allowed k) (hl : LatticeBoxUpper k) (hf : FejerBoxes)
    {s : ℕ → Sample k} {a : ℝ} {μ : Measure E4} (obs : Observed s a μ)
    (hr : Tendsto (fun n => (s n).radius) atTop atTop) (hd : Dense s) :
    p k ≤ μ.real {0} := by
  have hm := m_pos hk
  unfold p
  rw [div_le_iff₀ hm]
  by_contra! h
  obtain ⟨u,h1,h2⟩ := exists_between (show μ.real {0} * m k / 2 < 1/2 by linarith)
  have hu : 0 < u := lt_of_le_of_lt (by positivity) h1
  have h3 := (div_le_iff₀ hm).mp (observed_density hk hl hf obs hr hu (hd u h2))
  linarith

end OddGrids
