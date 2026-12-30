-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace Periodic

open Filter MeasureTheory
open scoped Topology

variable {Ω : Type*} {Z : ℕ → Ω → ℝ}

section

variable {bad : Ω → ℝ} {F : Set Ω}
    (hZ : ∀ i x, 0 ≤ Z i x)
    (hcompact : ∀ u : ℕ → Ω, (∀ n, u n ∉ F) →
      (∀ i, Tendsto (fun n => Z i (u n)) atTop (𝓝 0)) →
      ∃ n, bad (u n) = 0)

include hZ hcompact

/-- Sequential compactness gives a uniform positive discrepancy on
the nonzero bad objects outside the exceptional event. -/
theorem finite_test_gap :
    ∃ k : ℕ, 0 < k ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ x, x ∉ F → bad x ≠ 0 →
        δ ≤ ∑ i ∈ Finset.range k, Z i x := by
  by_contra! h
  have hfail (n : ℕ) :=
    h (n + 1) (Nat.succ_pos n) (1 / ((n : ℝ) + 1)) (by positivity)
      ((div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
        (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  choose u hu hne hs using hfail
  have hlim (i : ℕ) :
      Tendsto (fun n => Z i (u n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n => hZ i (u n)) ?_
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (Finset.single_le_sum (f := fun j => Z j (u n))
      (fun j _ => hZ j (u n))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (hs n).le
  obtain ⟨n, hn⟩ := hcompact u hu hlim
  exact hne n hn

variable {C : ℝ}
    (hb : ∀ x, 0 ≤ bad x)
    (hC : 0 < C)
    (hsmall : ∀ x, Z 0 x ≤ 1 → bad x ≤ C)
    (hlarge : ∀ x, 1 ≤ Z 0 x → bad x ≤ C * Z 0 x)

include hb hC hsmall hlarge

/-- Section 6. The zeroth test controls large populations.
The finite discrepancy gap controls the remaining objects. -/
theorem finite_test_bound :
    ∃ k : ℕ, 0 < k ∧ ∃ K : ℝ, 0 < K ∧
      ∀ x, bad x ≤ K * (F.indicator (1 : Ω → ℝ) x +
        ∑ i ∈ Finset.range k, Z i x) := by
  obtain ⟨k, hk, δ, hδ, hδ₁, hgap⟩ := finite_test_gap hZ hcompact
  refine ⟨k, hk, C / δ, div_pos hC hδ, fun x => ?_⟩
  have h₀ : Z 0 x ≤ ∑ i ∈ Finset.range k, Z i x :=
    Finset.single_le_sum (f := fun i => Z i x)
      (fun i _ => hZ i x) (Finset.mem_range.mpr hk)
  have hs := (hZ 0 x).trans h₀
  have hi : 0 ≤ F.indicator (1 : Ω → ℝ) x :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) x
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  rcases le_total 1 (Z 0 x) with hx | hx
  · exact (mul_le_of_le_one_right (hb x) hδ₁).trans
      ((hlarge x hx).trans (mul_le_mul_of_nonneg_left
        (h₀.trans (le_add_of_nonneg_left hi)) hC.le))
  by_cases hz : bad x = 0
  · rw [hz, zero_mul]
    exact mul_nonneg hC.le (add_nonneg hi hs)
  refine mul_le_mul (hsmall x hx) ?_ hδ.le hC.le
  by_cases hf : x ∈ F
  · rw [Set.indicator_of_mem hf]
    exact hδ₁.trans (le_add_of_nonneg_right hs)
  · exact (hgap x hf hz).trans (le_add_of_nonneg_left hi)

/-- Estimate (6). The test count and constant are chosen before the
measure and the spectral mass `B`. Only the selected tests require
integrability and expectation bounds. -/
theorem finite_test_expectation [MeasurableSpace Ω] (D : ℕ → ℝ) :
    ∃ k : ℕ, 0 < k ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (μ : Measure Ω) [IsFiniteMeasure μ] (B : ℝ), 0 ≤ B →
        AEStronglyMeasurable bad μ → MeasurableSet F →
        (∀ i < k, Integrable (Z i) μ) →
        (∀ i < k, (∫ x, Z i x ∂μ) ≤ D i * B) →
        (∫ x, bad x ∂μ) ≤ C₂ * (B + μ.real F) := by
  obtain ⟨k, hk, K, hK, hp⟩ :=
    finite_test_bound hZ hcompact hb hC hsmall hlarge
  let M := max 1 (∑ i ∈ Finset.range k, D i)
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨k, hk, K * M, mul_pos hK (zero_lt_one.trans_le hM), ?_⟩
  intro μ _ B hB hm hF hInt hE
  have hi : Integrable (F.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hF
  have hz : ∀ i ∈ Finset.range k, Integrable (Z i) μ :=
    fun i h => hInt i (Finset.mem_range.mp h)
  have hs := integrable_finsetSum (Finset.range k) (f := Z) hz
  have hdom : Integrable (fun x => K * (F.indicator (1 : Ω → ℝ) x +
      ∑ i ∈ Finset.range k, Z i x)) μ :=
    (hi.add hs).const_mul K
  have hbad := hdom.mono_nonneg hm
    (Eventually.of_forall hb) (Eventually.of_forall hp)
  have he := integral_mono hbad hdom hp
  rw [integral_const_mul, integral_add hi hs, integral_indicator_one hF,
    integral_finsetSum (Finset.range k) hz] at he
  have hsum : (∑ i ∈ Finset.range k, ∫ x, Z i x ∂μ) ≤
      (∑ i ∈ Finset.range k, D i) * B := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i h => hE i (Finset.mem_range.mp h)
  refine he.trans ?_
  rw [mul_assoc K M, add_comm B, mul_add M]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_left measureReal_nonneg hM)
    (hsum.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hB))) hK.le

end

/-- The close-pair estimate of Section 6. Here `P` is the close-pair
event and the exceptional event in the finite-test principle is empty. -/
theorem close_pair_probability [MeasurableSpace Ω] (P : Set Ω)
    (hZ : ∀ i x, 0 ≤ Z i x)
    (hcompact : ∀ u : ℕ → Ω,
      (∀ i, Tendsto (fun n => Z i (u n)) atTop (𝓝 0)) →
      ∃ n, u n ∉ P)
    (D : ℕ → ℝ) :
    ∃ k : ℕ, 0 < k ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (μ : Measure Ω) [IsFiniteMeasure μ] (B : ℝ), 0 ≤ B →
        MeasurableSet P →
        (∀ i < k, Integrable (Z i) μ) →
        (∀ i < k, (∫ x, Z i x ∂μ) ≤ D i * B) →
        μ.real P ≤ K * B := by
  have hup (x : Ω) : P.indicator (1 : Ω → ℝ) x ≤ 1 :=
    Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
  obtain ⟨k, hk, K, hK, h⟩ :=
    finite_test_expectation (F := ∅) (bad := P.indicator (1 : Ω → ℝ))
      (C := 1) hZ (fun u _ hu => by
        obtain ⟨n, hn⟩ := hcompact u hu
        exact ⟨n, Set.indicator_of_notMem hn _⟩)
      (Set.indicator_nonneg (fun _ _ => zero_le_one)) zero_lt_one
      (fun x _ => hup x)
      (fun x hx => (hup x).trans (by simpa only [one_mul] using hx)) D
  refine ⟨k, hk, K, hK, ?_⟩
  intro μ _ B hB hP hInt hE
  have hp : Integrable (P.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hP
  have he := h μ B hB hp.aestronglyMeasurable MeasurableSet.empty hInt hE
  rwa [integral_indicator_one hP, measureReal_empty, add_zero] at he

end Periodic

end
