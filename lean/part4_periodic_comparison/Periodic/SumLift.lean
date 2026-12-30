-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Quantize
public import Periodic.Modes

@[expose] public section
noncomputable section
namespace Periodic

open scoped Classical Pointwise ComplexConjugate RealInnerProductSpace

attribute [local instance 1100] Finset.nsmul

namespace Cell

variable (X : Cell) {T : Finset (Fin X.m)}

theorem lift_nsmul_A (n : ℕ) (g : X.Torus) (hg : g ∈ n • X.A T) :
    ∃ p q : Fin n → E4, (∀ i, p i ∈ X.slice T) ∧
      (∀ i, q i ∈ X.slice T) ∧ X.proj (∑ i, (p i - q i)) = g := by
  induction n generalizing g with
  | zero =>
    rw [zero_smul] at hg
    have he : g = 0 := Finset.mem_singleton.mp hg
    exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, by simp [he]⟩
  | succ n ih =>
    rw [succ_nsmul] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hg
    obtain ⟨p, q, hp, hq, he⟩ := ih a ha
    obtain ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩ := (X.mem_A_iff T b).mp hb
    refine ⟨Fin.cons u p, Fin.cons v q, ?_, ?_, ?_⟩
    · simp [Fin.forall_fin_succ, hu, hp]
    · simp [Fin.forall_fin_succ, hv, hq]
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_add, he]
      exact add_comm _ _

theorem lift_ball300 (_hT : T.Nonempty) {g : X.Torus} : g ∈ X.ball300 T →
    ∃ p q : Fin 300 → E4, (∀ i, p i ∈ X.slice T) ∧
      (∀ i, q i ∈ X.slice T) ∧ X.proj (∑ i, (p i - q i)) = g :=
  X.lift_nsmul_A (T := T) 300 g

private lemma restrict_pair_sum {m : ℕ} (T : Finset (Fin m))
    (hT : 0.999 * (m : ℝ) ≤ T.card)
    (f : Fin m → Fin m → ℝ) (hf : ∀ i j, f i j ≤ 1)
    (hs : 0.9997 * (m : ℝ) ^ 2 < ∑ i, ∑ j, f i j) :
    0.996 * (m : ℝ) ^ 2 ≤ ∑ i ∈ T, ∑ j ∈ T, f i j := by
  have hd : (∑ i ∈ T, ∑ j ∈ T, (1 - f i j)) ≤
      ∑ i, ∑ j, (1 - f i j) := by
    calc
      _ ≤ ∑ i ∈ T, ∑ j, (1 - f i j) :=
        Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
            fun j _ _ => sub_nonneg.mpr (hf i j)
      _ ≤ _ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
          fun i _ _ => Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hf i j)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← sq] at hd
  have ht2 := pow_le_pow_left₀ (by positivity) hT 2
  rw [mul_pow] at ht2
  linarith only [hd, ht2, hs, sq_nonneg (m : ℝ)]

theorem power_ge_of_phaseAverage (x : E4)
    (hT : 0.999 ≤ X.fraction T) (hp : X.PolarSlice T)
    (ha : 0.9997 < ‖phaseAverage (fun i => dot2 x (X.rep i))‖ ^ 2) :
    0.996 * (X.m : ℝ) ^ 2 ≤ X.power T (X.proj x) := by
  let z (i : Fin X.m) :=
    Complex.exp (Complex.ofReal (2 * Real.pi * dot2 x (X.rep i)) * Complex.I)
  let w (i j : Fin X.m) :=
    Complex.exp (Complex.ofReal (2 * Real.pi * dot2 x (X.rep i - X.rep j)) *
      Complex.I)
  have hm : 0 < (X.m : ℝ) := Nat.cast_pos.mpr X.pos
  rw [fraction, le_div_iff₀ hm] at hT
  have hw (i j : Fin X.m) : (w i j).re ≤ 1 := by
    simpa only [w, Complex.norm_exp_ofReal_mul_I] using Complex.re_le_norm (w i j)
  have hpow : X.power T (X.proj x) = ∑ i ∈ T, ∑ j ∈ T, (w i j).re := by
    unfold power
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    exact congrArg Complex.re
      (X.wave_lift (x := x) (hp _ (diff_mem (X.member hi) (X.member hj))))
  rw [hpow]
  refine restrict_pair_sum T hT (fun i j => (w i j).re) hw ?_
  have hpair (i j : Fin X.m) : z i * conj (z j) = w i j := by
    have he : w i j * z j = z i := by
      dsimp only [w, z]
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← mul_add]
      simp only [dot2, inner_sub_right, mul_sub, sub_add_cancel]
    rw [← he, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [z, Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one,
      mul_one]
  calc
    _ < ‖∑ i, z i‖ ^ 2 := by
      apply (lt_div_iff₀ (pow_pos hm 2)).mp
      simpa only [phaseAverage, Fintype.card_fin, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hm, div_pow, z] using ha
    _ = ((∑ i, z i) * conj (∑ j, z j)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    _ = _ := by
      rw [map_sum, Finset.sum_mul_sum]
      simp only [Complex.re_sum, hpair]

end Cell
end Periodic
