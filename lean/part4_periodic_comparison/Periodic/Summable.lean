-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Quantize
public import Periodic.Dual

@[expose] public section
noncomputable section
namespace Periodic

private theorem summable_exp_pair {ι : Type*} {f : ι → ℝ}
    (hf : Summable (fun i => Real.exp (f i))) :
    Summable (fun p : ι × ι => Real.exp (f p.1 + f p.2)) := by
  simp only [Real.exp_add]
  rw [summable_prod_of_nonneg fun _ =>
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le]
  refine ⟨fun i => hf.mul_left (Real.exp (f i)), ?_⟩
  simp only [tsum_mul_left]
  exact hf.mul_right _

private theorem summable_exp_index {a : ℝ} (ha : 0 < a) :
    Summable (fun k : Index => Real.exp (-a * ∑ i, |(k i : ℝ)|)) := by
  have hn : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ))) := by
    refine (summable_geometric_of_lt_one (Real.exp_pos (-a)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).congr fun n => ?_
    rw [← Real.exp_natCast_mul, mul_comm]
  have hz : Summable (fun n : ℤ => Real.exp (-a * |(n : ℝ)|)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using hn
  let e : Index → (ℤ × ℤ) × (ℤ × ℤ) :=
    fun k => ((k 0, k 1), (k 2, k 3))
  have he : Function.Injective e := by
    intro k l h
    simp only [e, Prod.mk.injEq] at h
    funext i
    fin_cases i
    · exact h.1.1
    · exact h.1.2
    · exact h.2.1
    · exact h.2.2
  have h₄ := summable_exp_pair (summable_exp_pair hz)
  refine (h₄.comp_injective he).congr fun k => ?_
  simp only [Function.comp_apply, e, Fin.sum_univ_four, mul_add, add_assoc]

/-- The translated Gaussian is summable over every period lattice. -/
theorem gaussian_summable (b : Frame) (z : E4) {a : ℝ} (ha : 0 < a) :
    Summable (fun k : Index => Real.exp (-a * ‖z - per b k‖ ^ 2)) := by
  obtain ⟨c, hc, hb⟩ := coord_bound b
  let C := 4 * c * (‖z‖ + c)
  refine Summable.of_norm_bounded
    ((summable_exp_index ha).mul_left (Real.exp (a * C))) fun k => ?_
  have hsum : (∑ i, |(k i : ℝ)|) ≤ 4 * (c * ‖per b k‖) := by
    calc
      _ ≤ ∑ _i : Fin 4, c * ‖per b k‖ :=
        Finset.sum_le_sum fun i _ => by
          simpa only [per_repr] using hb (per b k) i
      _ = _ := by simp [nsmul_eq_mul]
  have ht : ‖per b k‖ ≤ ‖z‖ + ‖z - per b k‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le z (z - per b k)
  have hbound : (∑ i, |(k i : ℝ)|) ≤ C + ‖z - per b k‖ ^ 2 := by
    dsimp only [C]
    linarith only [hsum, mul_le_mul_of_nonneg_left ht hc.le,
      sq_nonneg (‖z - per b k‖ - 2 * c)]
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hbound ha.le]

/-- Summability of the nonzero checkerboard energy. -/
theorem checker_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun v : {z : E4 // InD z ∧ z ≠ 0} =>
      Real.exp (-a * ‖v.val‖ ^ 2)) := by
  let b : Frame := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have h (v : {z : E4 // InD z ∧ z ≠ 0}) :
      ∃ k : Index, per b k = v.val := by
    obtain ⟨k, hk, _⟩ := v.property.1
    refine ⟨k, PiLp.ext fun i => ?_⟩
    rw [hk i]
    simpa only [b, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr] using per_repr b k i
  choose k hk using h
  have hinj : Function.Injective k := by
    intro v w he
    apply Subtype.ext
    rw [← hk v, ← hk w, he]
  refine ((gaussian_summable b 0 ha).comp_injective hinj).congr fun v => ?_
  simp only [Function.comp_apply, hk, zero_sub, norm_neg]

end Periodic

end
