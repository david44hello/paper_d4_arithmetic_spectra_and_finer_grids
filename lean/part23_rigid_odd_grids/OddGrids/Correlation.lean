-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Base
public import OddGrids.OrbitData

/-! # The uncentered spectral measure of a stationary binary array (§4)

The expected squared Fourier sum on a finite ball gives a nonnegative density.
Stationarity separates each coefficient into the two-point function and the
fraction of sites retained by a shift. The latter tends to one. -/

@[expose] public section
noncomputable section
namespace OddGrids
open Real MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal Classical

variable {s : ℝ} {X : Config} {g : E4 ≃ᵢ E4} {H : Measure E4}

private lemma box_sub {n : ℕ} {i j : E4} (hi : i ∈ fejerBox n) (hj : j ∈ fejerBox n) :
    j - i ∈ D4 := by
  obtain ⟨x, hx, ex⟩ := (mem_fejerBox.mp hj).1
  obtain ⟨y, hy, ey⟩ := (mem_fejerBox.mp hi).1
  exact ⟨x - y, by simp [hx, hy], by simpa [Finset.sum_sub_distrib] using ex.sub ey⟩

private def moment (L : OrbitLaw s X g) (i j : E4) : ℝ := ∫ a, a i * a j ∂L.ρ

private lemma moment_shift (L : OrbitLaw s X g) {i : E4} (hi : i ∈ D4) (v : E4) :
    moment L i (i + v) = moment L 0 v := by
  have hm := L.stationary i hi
  have h := integral_map (μ := L.ρ) hm.measurable.aemeasurable
    (f := fun a : E4 → ℝ => a 0 * a v)
    ((measurable_pi_apply 0).mul (measurable_pi_apply v)).aestronglyMeasurable
  rw [hm.map_eq] at h
  simpa only [moment, zero_add, add_comm v i] using h.symm

private lemma moment_integrable (L : OrbitLaw s X g) {i j : E4} (hi : i ∈ D4) (hj : j ∈ D4) :
    Integrable (fun a => a i * a j) L.ρ := by
  have := L.prob
  refine Integrable.of_bound
    ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable 1 ?_
  filter_upwards [L.binary] with a ha
  rcases ha i hi with h | h <;> rcases ha j hj with h' | h' <;> simp [h, h']

private lemma integral_pairs {α : Type} [MeasurableSpace α] {μ : Measure α}
    (A : Finset E4) (F : E4 → E4 → α → ℝ)
    (hF : ∀ i ∈ A, ∀ j ∈ A, Integrable (F i j) μ) :
    (∫ z, ∑ i ∈ A, ∑ j ∈ A, F i j z ∂μ) =
      ∑ i ∈ A, ∑ j ∈ A, ∫ z, F i j z ∂μ := by
  rw [integral_finsetSum A (fun i hi => integrable_finsetSum A (hF i hi))]
  exact Finset.sum_congr rfl fun i hi => integral_finsetSum A (hF i hi)

private lemma sum_squares (A : Finset E4) (a : E4 → ℝ) (t : E4) :
    (∑ i ∈ A, ∑ j ∈ A, a i * a j * wave (j - i) t) =
      (∑ i ∈ A, a i * wave i t)^2 + (∑ i ∈ A, a i * sine i t)^2 := by
  have h (i j : E4) : a i * a j * wave (j - i) t =
      a i * wave i t * (a j * wave j t) + a i * sine i t * (a j * sine j t) := by
    unfold wave sine
    rw [inner_sub_left, mul_sub, Real.cos_sub]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]

private def weight (L : OrbitLaw s X g) (n : ℕ) (t : E4) : ℝ :=
  (((fejerBox n).card : ℝ) * s^4)⁻¹ *
    ∑ i ∈ fejerBox n, ∑ j ∈ fejerBox n, moment L i j * wave (j - i) t

private lemma weight_nonneg (L : OrbitLaw s X g) (n : ℕ) (t : E4) : 0 ≤ weight L n t := by
  have h := integral_pairs (μ := L.ρ) (fejerBox n)
    (fun i j a => a i * a j * wave (j - i) t) (fun i hi j hj =>
      (moment_integrable L (mem_fejerBox.mp hi).1 (mem_fejerBox.mp hj).1).mul_const _)
  simp only [integral_mul_const] at h
  unfold weight moment
  apply mul_nonneg (by positivity)
  rw [← h]
  apply integral_nonneg
  intro a
  simp only [Pi.zero_apply, sum_squares]
  positivity

private lemma wave_bound (v t : E4) : ‖wave v t‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

private lemma wave_meas (v : E4) : AEStronglyMeasurable (wave v) H := by
  unfold wave
  fun_prop

private lemma wave_integrable [IsFiniteMeasure H] (v : E4) : Integrable (wave v) H :=
  Integrable.of_bound (wave_meas v) 1 (ae_of_all _ (wave_bound v))

private lemma sine_integrable [IsFiniteMeasure H] (v : E4) : Integrable (sine v) H := by
  unfold sine
  refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

private lemma weight_integrable [IsFiniteMeasure H] (L : OrbitLaw s X g) (n : ℕ) :
    Integrable (weight L n) H := by
  unfold weight
  apply Integrable.const_mul
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (wave_integrable (j - i)).const_mul _

private def approxLaw (L : OrbitLaw s X g) (H : Measure E4) (n : ℕ) : Measure E4 :=
  H.withDensity fun t => ENNReal.ofReal (weight L n t)

private lemma integral_approxLaw [IsFiniteMeasure H] (L : OrbitLaw s X g) (n : ℕ)
    {f : E4 → ℝ} (hf : Integrable f H) :
    (∫ t, f t ∂approxLaw L H n) =
      (((fejerBox n).card : ℝ) * s^4)⁻¹ * ∑ i ∈ fejerBox n, ∑ j ∈ fejerBox n,
        moment L i j * ∫ t, f t * wave (j - i) t ∂H := by
  rw [approxLaw, integral_withDensity_eq_integral_toReal_smul₀
    (weight_integrable (H := H) L n).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weight_nonneg L n _), smul_eq_mul]
  simp only [weight, mul_assoc, Finset.sum_mul, mul_comm (wave _ _) (f _)]
  rw [integral_const_mul, integral_pairs (fejerBox n)
    (fun i j t => moment L i j * (f t * wave (j - i) t)) (fun i _ j _ =>
      (hf.mul_bdd (wave_meas _) (ae_of_all _ (wave_bound _))).const_mul _)]
  simp only [integral_const_mul]

/-- The weighted count of ordered pairs with a prescribed difference. -/
private def pairTotal (L : OrbitLaw s X g) (n : ℕ) (v : E4) : ℝ :=
  ∑ i ∈ fejerBox n, ∑ j ∈ fejerBox n, if j - i = v then moment L i j else 0

private lemma pairTotal_neg (L : OrbitLaw s X g) (n : ℕ) (v : E4) :
    pairTotal L n (-v) = pairTotal L n v := by
  have flip (x y : E4) : x - y = -v ↔ y - x = v := by
    rw [← neg_eq_iff_eq_neg, neg_sub]
  have symm (x y : E4) : moment L x y = moment L y x := by
    simp only [moment, mul_comm]
  unfold pairTotal
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact if_congr (flip i j) (symm j i) rfl

private lemma coeff_pairTotal (L : OrbitLaw s X g) (haar : HaarData H) (n : ℕ)
    {v : E4} (hv : v ∈ D4) :
    coeff (approxLaw L H n) v = (((fejerBox n).card : ℝ) * s^4)⁻¹ * pairTotal L n v := by
  have := haar.prob
  change (∫ t, wave v t ∂approxLaw L H n) = _
  rw [integral_approxLaw L n (wave_integrable v)]
  congr 1
  calc
    _ = (pairTotal L n v + pairTotal L n (-v)) / 2 := by
      simp only [pairTotal, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      rw [haar.cc v hv _ (box_sub hi hj), ← mul_div_assoc, mul_add]
      simp only [mul_ite, mul_one, mul_zero]
    _ = _ := by rw [pairTotal_neg, add_self_div_two]

private lemma sine_approxLaw (L : OrbitLaw s X g) (haar : HaarData H) (n : ℕ)
    {v : E4} (hv : v ∈ D4) : (∫ t, sine v t ∂approxLaw L H n) = 0 := by
  have := haar.prob
  rw [integral_approxLaw L n (sine_integrable v)]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_)
  rw [haar.sc v hv _ (box_sub hi hj), mul_zero]

private def inBox (n : ℕ) (x : E4) : ℝ := if x ∈ fejerBox n then 1 else 0

private def overlap (n : ℕ) (v : E4) : ℝ :=
  (∑ i ∈ fejerBox n, inBox n (i + v)) / ((fejerBox n).card : ℝ)

private lemma coeff_approxLaw (L : OrbitLaw s X g) (haar : HaarData H) (n : ℕ)
    {v : E4} (hv : v ∈ D4) :
    coeff (approxLaw L H n) v = moment L 0 v / s^4 * overlap n v := by
  have h : pairTotal L n v = (∑ i ∈ fejerBox n, inBox n (i + v)) * moment L 0 v := by
    rw [pairTotal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [sub_eq_iff_eq_add', Finset.sum_ite_eq', moment_shift L (mem_fejerBox.mp hi).1,
      inBox, ite_mul, one_mul, zero_mul]
  rw [coeff_pairTotal L haar n hv, h, overlap, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

private lemma sum_inBox (n : ℕ) : (∑ i ∈ fejerBox n, inBox n i) = ((fejerBox n).card : ℝ) := by
  calc
    _ = ∑ _i ∈ fejerBox n, (1 : ℝ) :=
      Finset.sum_congr rfl fun _ hi => ite_eq_left hi
    _ = _ := by simp

private lemma overlap_zero (n : ℕ) : overlap n 0 = 1 := by
  have hc : ((fejerBox n).card : ℝ) ≠ 0 := by exact_mod_cast (fejerBox_nonempty n).card_pos.ne'
  simp only [overlap, add_zero, sum_inBox, div_self hc]

private lemma tendsto_overlap {v : E4} (hv : v ∈ D4) :
    Tendsto (fun n => overlap n v) atTop (𝓝 1) := by
  have h := tendsto_fejerBox_shift hv inBox (by
    intro n x _
    unfold inBox
    split <;> simp)
  have h' : Tendsto (fun n => overlap n v - overlap n 0) atTop (𝓝 0) := by
    simpa only [overlap, add_zero, sub_div] using h
  simpa only [overlap_zero, sub_add_cancel, zero_add] using h'.add_const 1

/-- The uncentered two-point function, scaled by the reciprocal of the fourth
power of the spacing, is the Fourier transform of a finite reduced measure. -/
theorem spectral_law {s : ℝ} (hs : 0 < s) {X : Config} {g : E4 ≃ᵢ E4}
    (L : OrbitLaw s X g) (wk : WeakCompact) {H : Measure E4} (haar : HaarData H) :
    ∃ μ : Measure E4, IsFiniteMeasure μ ∧ Reduced μ ∧
      (∀ v ∈ D4, (∫ a, a 0 * a v ∂L.ρ) = s^4 * coeff μ v) ∧
      (∀ v ∈ D4, (∫ t, Real.sin (2 * π * ⟪v,t⟫_ℝ) ∂μ) = 0) := by
  have := haar.prob
  have hfin (n : ℕ) : IsFiniteMeasure (approxLaw L H n) :=
    isFiniteMeasure_withDensity_ofReal (weight_integrable (H := H) L n).2
  have hred (n : ℕ) : Reduced (approxLaw L H n) :=
    (withDensity_absolutelyContinuous H _).ae_le haar.reduced
  -- The zero-frequency coefficient is independent of the ball.
  have hmass (n : ℕ) : (approxLaw L H n).real Set.univ = moment L 0 0 / s^4 := by
    have h0 : (0 : E4) ∈ D4 := ⟨0, by simp, by simp⟩
    simpa only [overlap_zero, mul_one, show coeff (approxLaw L H n) 0 =
      (approxLaw L H n).real Set.univ by simp [coeff]] using coeff_approxLaw L haar n h0
  obtain ⟨φ, μ, hφ, hμ, hr, ht, _⟩ := wk (approxLaw L H) hfin hred
    ⟨moment L 0 0 / s^4, fun n => (hmass n).le⟩
  refine ⟨μ, hμ, hr, ?_, ?_⟩
  · intro v hv
    have hc := (ht v hv).1
    simp_rw [coeff_approxLaw L haar _ hv] at hc
    have hlim := ((tendsto_overlap hv).const_mul (moment L 0 v / s^4)).comp hφ.tendsto_atTop
    have he : moment L 0 v / s^4 = coeff μ v := by
      simpa only [mul_one] using tendsto_nhds_unique hlim hc
    rw [mul_comm]
    exact (div_eq_iff (pow_ne_zero 4 hs.ne')).mp he
  · intro v hv
    have hsin := (ht v hv).2
    simp_rw [sine_approxLaw L haar _ hv] at hsin
    exact tendsto_nhds_unique hsin tendsto_const_nhds

end OddGrids
