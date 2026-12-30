-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

noncomputable section

namespace Periodic

open Filter
open scoped Classical Topology

variable {ι : Type*} [Fintype ι]

def rowMean (u : ι → ℝ) : ℝ :=
  (∑ i, u i) / Fintype.card ι

/-- A common subsequence for all conditional rows, also applicable to
the further extraction in Section 4. -/
theorem exists_row_subseq (f : ℕ → ι → ℝ)
    (hf : ∀ n i, f n i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (φ : ℕ → ℕ) (u : ι → ℝ), StrictMono φ ∧
      (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ i, Tendsto (fun n => f (φ n) i) atTop (𝓝 (u i)) := by
  have hK : IsCompact (Set.Icc (0 : ι → ℝ) 1) := isCompact_Icc
  have hbox (n : ℕ) : f n ∈ Set.Icc (0 : ι → ℝ) 1 :=
    ⟨fun i => (hf n i).1, fun i => (hf n i).2⟩
  obtain ⟨u, hu, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := f) hbox
  exact ⟨φ, u, hφ, fun i => ⟨hu.1 i, hu.2 i⟩, tendsto_pi_nhds.mp hlim⟩

variable [Nonempty ι]

/-- Section 3. Increasing radii simultaneously realize the lower limit
of the mean and all conditional row limits. -/
theorem exists_row_limits (rate : ℝ → ι → ℝ)
    (h : ∀ R i, rate R i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (R : ℕ → ℝ) (u : ι → ℝ), StrictMono R ∧ Tendsto R atTop atTop ∧
      (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, Tendsto (fun n => rate (R n) i) atTop (𝓝 (u i))) ∧
      Tendsto (fun n => rowMean (rate (R n))) atTop (𝓝 (rowMean u)) ∧
      rowMean u = liminf (fun r => rowMean (rate r)) atTop := by
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm (r : ℝ) : rowMean (rate r) ∈ Set.Icc (0 : ℝ) 1 := by
    unfold rowMean
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (h r i).1) hc.le,
      (div_le_one hc).mpr ?_⟩
    calc
      ∑ i, rate r i ≤ ∑ _i : ι, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => (h r i).2
      _ = _ := by simp
  obtain ⟨r, hr, hrTop⟩ := exists_seq_tendsto_liminf
    (f := atTop) (u := fun r => rowMean (rate r))
    (isCoboundedUnder_ge_of_le (x := 1) atTop fun r => (hm r).2)
    (isBoundedUnder_of_eventually_ge (a := 0)
      (Eventually.of_forall fun r => (hm r).1))
  obtain ⟨φ, hφ, hinc⟩ := strictMono_subseq_of_tendsto_atTop hrTop
  obtain ⟨ψ, u, hψ, hu, hlim⟩ := exists_row_subseq
    (fun n => rate (r (φ n))) (fun n => h (r (φ n)))
  let R := (r ∘ φ) ∘ ψ
  have havg : Tendsto (fun n => rowMean (rate (R n))) atTop (𝓝 (rowMean u)) :=
    (tendsto_finsetSum Finset.univ fun i _ => hlim i).div_const (Fintype.card ι : ℝ)
  have hseq := (hφ.comp hψ).tendsto_atTop
  exact ⟨R, u, hinc.comp hψ, hrTop.comp hseq, hu, hlim, havg,
    tendsto_nhds_unique havg (hr.comp hseq)⟩

variable {u : ι → ℝ} {d t : ℝ}

theorem row_tail_le (h₀ : ∀ i, 0 ≤ u i) (hm : rowMean u = d) (ht : 0 < t) :
    ((Finset.univ.filter fun i => t < u i).card : ℝ) / Fintype.card ι ≤ d / t := by
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs : (∑ i, if t < u i then t else 0) ≤ ∑ i, u i := by
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · exact le_of_lt ‹t < u i›
    · exact h₀ i
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hs
  rw [rowMean, div_eq_iff hc.ne'] at hm
  rw [div_le_div_iff₀ hc ht]
  exact hs.trans_eq hm

/-- The fraction of rows retained at any positive threshold. -/
theorem row_selection (h₀ : ∀ i, 0 ≤ u i) (hm : rowMean u = d) (ht : 0 < t) :
    1 - d / t ≤
      ((Finset.univ.filter fun i => u i ≤ t).card : ℝ) / Fintype.card ι := by
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun i => t < u i)
  simp only [not_lt, Finset.card_univ] at hpart
  rw [sub_le_comm]
  refine le_trans (le_of_eq ?_) (row_tail_le h₀ hm ht)
  rw [sub_eq_iff_eq_add, ← add_div, ← Nat.cast_add, hpart, div_self hc.ne']

/-- Section 3. Nonnegative row costs of mean at most 10⁻¹⁰ give initial fraction at least 0.999. -/
theorem row_small_count (h₀ : ∀ i, 0 ≤ u i) (hm : rowMean u = d)
    (hd : d ≤ 1 / 10 ^ 10) :
    0.999 ≤
      ((Finset.univ.filter fun i => u i ≤ 1 / 10 ^ 7).card : ℝ) /
        Fintype.card ι := by
  have ht : (0 : ℝ) < 1 / 10 ^ 7 := by norm_num
  refine le_trans ?_ (row_selection h₀ hm ht)
  calc
    (0.999 : ℝ) = 1 - (1 / 10 ^ 10) / (1 / 10 ^ 7) := by norm_num
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_right hd ht.le) 1

/-- Section 4. At most a fraction 250d lies above the recovery threshold. -/
theorem row_recovery_count (h₀ : ∀ i, 0 ≤ u i) (hm : rowMean u = d) :
    1 - 250 * d ≤
      ((Finset.univ.filter fun i => u i ≤ 0.004).card : ℝ) / Fintype.card ι ∧
    ((Finset.univ.filter fun i => 0.004 < u i).card : ℝ) / Fintype.card ι ≤
      250 * d := by
  have ht : (0 : ℝ) < 0.004 := by norm_num
  have he : d / 0.004 = 250 * d := by
    rw [div_eq_mul_inv, show (0.004 : ℝ)⁻¹ = 250 by norm_num, mul_comm]
  rw [← he]
  exact ⟨row_selection h₀ hm ht, row_tail_le h₀ hm ht⟩

end Periodic

end
