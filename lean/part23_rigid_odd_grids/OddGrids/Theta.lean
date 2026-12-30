-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Base
public import OddGrids.Lists
public import OddGrids.Gaussian

/-! # Theta duality for the four-dimensional checkerboard -/

@[expose] public section
noncomputable section
namespace OddGrids
open Real
open scoped InnerProductSpace

/-- The nonzero checkerboard vectors form a subset of the integer coset of `P4`. -/
theorem energy_summable (a : ℝ) (ha : 0 < a) :
    Summable (fun v : D4Nonzero => Real.exp (-a * ‖(v : E4)‖ ^ 2)) := by
  let ι : D4Nonzero → P4 := fun v => ⟨v.val, by
    obtain ⟨z, hz, _⟩ := v.property.1
    exact Or.inl ⟨z, hz⟩⟩
  have hι : Function.Injective ι := fun _ _ h =>
    Subtype.ext (congrArg (Subtype.val : P4 → E4) h)
  refine ((gaussian_facts.series 0 a ha).comp_injective hι).congr fun v => ?_
  simp [ι]

lemma theta_hasSum (a : ℝ) (ha : 0 < a) :
    HasSum (fun v : D4 => exp (-a * ‖v.val‖^2)) (1 + energyD4 a) := by
  let f : E4 → ℝ := fun v => exp (-a * ‖v‖^2)
  have hzero : HasSum (f ∘ (↑) : ({0} : Set E4) → ℝ) 1 := by
    have h : f 0 = 1 := by simp [f]
    rw [← h]
    exact hasSum_singleton 0 f
  have hd : Disjoint ({0} : Set E4) D4Nonzero :=
    Set.disjoint_singleton_left.mpr (fun h => h.2 rfl)
  have hu : ({0} : Set E4) ∪ D4Nonzero = D4 := by
    have h0 : (0 : E4) ∈ D4 := ⟨0, by simp, by simp⟩
    ext x
    by_cases hx : x = 0 <;> simp [D4Nonzero, hx, h0]
  have h := HasSum.add_disjoint (f := f) hd hzero (energy_summable a ha).hasSum
  rw [hu] at h
  exact h

/-- Two copies of the sum-and-difference map. -/
private def pairMap (x : E4) : E4 :=
  WithLp.toLp 2 ![x 0 + x 1, x 0 - x 1, x 2 + x 3, x 2 - x 3]

private lemma pairMap_mem (w : P4) : pairMap w ∈ D4 := by
  rcases w.property with ⟨z, h⟩ | ⟨z, h⟩
  · refine ⟨![z 0 + z 1, z 0 - z 1, z 2 + z 3, z 2 - z 3], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [pairMap, h]
    · refine ⟨z 0 + z 2, ?_⟩
      simp [Fin.sum_univ_four]
      ring
  · refine ⟨![z 0 + z 1 + 1, z 0 - z 1, z 2 + z 3 + 1, z 2 - z 3], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [pairMap, h] <;> ring
    · refine ⟨z 0 + z 2 + 1, ?_⟩
      simp [Fin.sum_univ_four]
      ring

/-- The two pair sums have the same parity, so all four inverse coordinates
are integers or all four are half-integers. -/
private lemma half_pairMap_mem (v : D4) : (1 / 2 : ℝ) • pairMap v ∈ P4 := by
  obtain ⟨z, hz, n, hn⟩ := v.property
  rw [Fin.sum_univ_four] at hn
  have hs := congrArg (fun t : ℤ => (t : ℝ)) hn
  push_cast at hs
  obtain ⟨r, hr | hr⟩ := Int.even_or_odd' (z 0 + z 1)
  · refine Or.inl ⟨![r, r - z 1, n - r, n - r - z 3], fun i => ?_⟩
    have he := congrArg (fun t : ℤ => (t : ℝ)) hr
    push_cast at he
    fin_cases i <;> simp [pairMap, hz] <;> linarith only [hs, he]
  · refine Or.inr ⟨![r, r - z 1, n - r - 1, n - r - 1 - z 3], fun i => ?_⟩
    have ho := congrArg (fun t : ℤ => (t : ℝ)) hr
    push_cast at ho
    fin_cases i <;> simp [pairMap, hz] <;> linarith only [hs, ho]

private def pairEquiv : P4 ≃ D4 where
  toFun w := ⟨pairMap w, pairMap_mem w⟩
  invFun v := ⟨(1 / 2 : ℝ) • pairMap v, half_pairMap_mem v⟩
  left_inv w := by
    apply Subtype.ext
    change (1 / 2 : ℝ) • pairMap (pairMap w) = w.val
    ext i
    fin_cases i <;> simp [pairMap] <;> ring
  right_inv v := by
    apply Subtype.ext
    change pairMap ((1 / 2 : ℝ) • pairMap v) = v.val
    ext i
    fin_cases i <;> simp [pairMap] <;> ring

private lemma pairEquiv_norm_sq (w : P4) : ‖(pairEquiv w).val‖^2 = 2 * ‖w.val‖^2 := by
  change ‖pairMap w‖^2 = _
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, pairMap]
  ring

lemma V_zero (b : ℝ) (hb : 0 < b) : V b 0 = 1 + energyD4 (b / 2) := by
  rw [← (theta_hasSum (b / 2) (by positivity)).tsum_eq, ← pairEquiv.tsum_eq]
  unfold V
  apply tsum_congr
  intro w
  rw [zero_add, pairEquiv_norm_sq]
  congr 1
  ring

/-- Evaluate the Fourier series at the origin and use the similarity from `P4` to `D4`. -/
theorem theta_duality
    (series : ∀ (b : ℝ), 0 < b → ∀ (t : E4),
      HasSum (fun v : D4 => Real.exp (-(Real.pi^2 / b) * ‖v.val‖^2) * wave v.val t)
        (factor b * V b t)) : ThetaDuality := by
  intro a ha
  have hb : 0 < π^2 / a := by positivity
  have hr : π^2 / (π^2 / a) = a := by field_simp
  have hf : factor (π^2 / a) = 1/2 * (π/a)^2 := by
    unfold factor
    field_simp
  have h := series _ hb 0
  simp only [hr, wave, inner_zero_right, mul_zero, cos_zero, mul_one] at h
  rw [V_zero _ hb, hf, show π^2 / a / 2 = π^2 / (2*a) by ring] at h
  exact (theta_hasSum a ha).unique h

end OddGrids
