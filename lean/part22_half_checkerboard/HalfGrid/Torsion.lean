-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
@[expose] public section

noncomputable section
namespace HalfGrid

open UnitAddTorus

private def halfCoord : Bool → UnitAddCircle
  | false => 0
  | true => ↑((1 : ℝ) / 2)

private def halfShift (ε : Fin 4 → Bool) : Tor :=
  fun i => halfCoord (ε i)

private lemma halfCoord_add (c : Bool) :
    halfCoord c + halfCoord c = 0 := by
  cases c with
  | false => exact zero_add (0 : UnitAddCircle)
  | true =>
    change (↑((1 : ℝ) / 2) : UnitAddCircle) + ↑((1 : ℝ) / 2) = 0
    rw [← AddCircle.coe_add, add_halves, AddCircle.coe_period]

private lemma fourier_half_one :
    AddCircle.fourier 1 (halfCoord true) = -1 := by
  have h := AddCircle.fourier_add_half_inv_index (T := 1) (n := 1)
    one_ne_zero zero_lt_one 0
  rw [Int.cast_one, div_one, zero_add, AddCircle.fourier_eval_zero] at h
  exact h

private lemma halfCoord_eq_false (c : Bool) (hc : halfCoord c = 0) :
    c = false := by
  cases c with
  | false => rfl
  | true =>
    have h := fourier_half_one
    rw [hc, AddCircle.fourier_eval_zero] at h
    have h' := congrArg Complex.re h
    norm_num at h'

private lemma fourier_double_half (d : ℤ) (c : Bool) :
    AddCircle.fourier (d + d) (halfCoord c) = 1 := by
  rw [AddCircle.fourier_apply, add_zsmul, ← zsmul_add, halfCoord_add, zsmul_zero,
    AddCircle.fourier_zero']

private lemma sum_const_halfShift (a : ℝ) :
    (∑ _ε : Fin 4 → Bool, a) = 16 * a := by
  norm_num [Finset.sum_const, Fintype.card_fun, nsmul_eq_mul]

private lemma sum_halfShift_double (d : G) :
    (∑ ε : Fin 4 → Bool, (mFourier (d + d) (halfShift ε)).re) = 16 := by
  have hone (ε : Fin 4 → Bool) :
      mFourier (d + d) (halfShift ε) = 1 := by
    change (∏ i : Fin 4, AddCircle.fourier (d i + d i) (halfCoord (ε i))) = 1
    exact Finset.prod_eq_one fun i _ => fourier_double_half (d i) (ε i)
  simp only [hone, Complex.one_re, sum_const_halfShift, mul_one]

private lemma sum_halfShift_of_not_double {v : G}
    (hv : ∀ d : G, v ≠ d + d) :
    (∑ ε : Fin 4 → Bool, (mFourier v (halfShift ε)).re) = 0 := by
  have hn : ¬ ∀ i : Fin 4, Even (v i) := by
    intro he
    unfold Even at he
    choose d hd using he
    apply hv d
    funext i
    exact hd i
  obtain ⟨i, hi⟩ := not_forall.mp hn
  obtain ⟨a, ha⟩ := Int.not_even_iff_odd.mp hi
  have hzero : (∑ c : Bool, AddCircle.fourier (v i) (halfCoord c)) = 0 := by
    rw [Fintype.sum_bool]
    change AddCircle.fourier (v i) (halfCoord true) + AddCircle.fourier (v i) (0 : UnitAddCircle) = 0
    rw [AddCircle.fourier_eval_zero, ha, two_mul, AddCircle.fourier_add, fourier_double_half,
      fourier_half_one, one_mul, neg_add_cancel]
  have hsum : (∑ ε : Fin 4 → Bool, mFourier v (halfShift ε)) = 0 := by
    calc
      _ = ∏ j : Fin 4, ∑ c : Bool, AddCircle.fourier (v j) (halfCoord c) := by
        change (∑ ε : Fin 4 → Bool,
          ∏ j : Fin 4, AddCircle.fourier (v j) (halfCoord (ε j))) = _
        exact (Fintype.prod_sum (κ := fun _ : Fin 4 => Bool)
          (fun j c => AddCircle.fourier (v j) (halfCoord c))).symm
      _ = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        exact hzero
  rw [← Complex.re_sum, hsum, Complex.zero_re]

private lemma sum_halfShift_good {R : C(Tor, ℝ)} (hR : Good R) :
    (∑ ε : Fin 4 → Bool, R (halfShift ε)) = R 0 := by
  calc
    _ = R (halfShift (fun _ => false)) := by
      refine Finset.sum_eq_single_of_mem (fun _ : Fin 4 => false)
        (Finset.mem_univ _) ?_
      intro ε _ hε
      apply (hR.2 (halfShift ε)).mpr
      constructor
      · funext i
        exact halfCoord_add (ε i)
      · intro h
        apply hε
        funext i
        exact halfCoord_eq_false (ε i) (congrFun h i)
    _ = R 0 := rfl

lemma summable_K_terms {k : G → ℝ} (hk : Summable k) (t : Tor) :
    Summable (fun v : G => k v * (mFourier v t).re) := by
  refine Summable.of_norm_bounded hk.norm fun v => ?_
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ‖mFourier v t‖ := Complex.abs_re_le_norm _
    _ ≤ ‖mFourier v‖ := (mFourier v).norm_coe_le_norm t
    _ = 1 := mFourier_norm

private lemma sum_K_halfShift {k : G → ℝ} (hk : Summable k) :
    (∑ ε : Fin 4 → Bool, K k (halfShift ε)) =
      (∑' d : G, k (d + d)) * 16 := by
  let w (v : G) : ℝ :=
    ∑ ε : Fin 4 → Bool, k v * (mFourier v (halfShift ε)).re
  have hi : Function.Injective (fun d : G => d + d) := by
    intro d e h
    funext i
    have h' : d i + d i = e i + e i := congrFun h i
    omega
  have hs : Function.support w ⊆ Set.range (fun d : G => d + d) := by
    apply Function.support_subset_iff'.mpr
    intro v hv
    have hne : ∀ d : G, v ≠ d + d :=
      fun d hd => hv ⟨d, hd.symm⟩
    unfold w
    rw [← Finset.mul_sum, sum_halfShift_of_not_double hne, mul_zero]
  calc
    _ = ∑' v : G, w v := by
      unfold K w
      exact (Summable.tsum_finsetSum
        (f := fun (ε : Fin 4 → Bool) (v : G) =>
          k v * (mFourier v (halfShift ε)).re)
        (s := Finset.univ)
        (fun ε _ => summable_K_terms hk (halfShift ε))).symm
    _ = ∑' d : G, w (d + d) := (hi.tsum_eq hs).symm
    _ = ∑' d : G, k (d + d) * 16 := by
      refine tsum_congr fun d => ?_
      unfold w
      rw [← Finset.mul_sum, sum_halfShift_double]
    _ = _ := tsum_mul_right

/-- Averaging over the sixteen half-period shifts extracts the coefficients
on the undivided lattice. The remainder contributes only at the origin. -/
theorem averaging_identity {k b : G → ℝ} {A : ℝ} {S : Finset G}
    {R : C(Tor, ℝ)} (hk : Summable k)
    (hS : ∀ v ∈ S, ∀ d : G, v ≠ d + d)
    (hR : Good R)
    (hK : ∀ t : Tor, K k t =
      A + (∑ v ∈ S, b v * (mFourier v t).re) + R t) :
    (∑' d : G, k (d + d)) = A + R 0 / 16 := by
  have hshell :
      (∑ ε : Fin 4 → Bool, ∑ v ∈ S,
        b v * (mFourier v (halfShift ε)).re) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [← Finset.mul_sum, sum_halfShift_of_not_double (hS v hv), mul_zero]
  have h : (∑' d : G, k (d + d)) * 16 = 16 * A + R 0 := by
    rw [← sum_K_halfShift hk]
    simp only [hK, Finset.sum_add_distrib, sum_const_halfShift, hshell,
      sum_halfShift_good hR, add_zero]
  linarith only [h]

end HalfGrid
