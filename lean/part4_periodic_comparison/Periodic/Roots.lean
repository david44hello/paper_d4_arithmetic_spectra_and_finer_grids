-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Quantize
public import Periodic.Dual

@[expose] public section

noncomputable section

namespace Periodic

private def dVec (n : Fin 4 → ℤ) : E4 :=
  WithLp.toLp 2 (fun i => (n i : ℝ))

private theorem dVec_apply (n : Fin 4 → ℤ) (i : Fin 4) :
    dVec n i = (n i : ℝ) := rfl

private def dSubgroup : AddSubgroup E4 where
  carrier := {x | InD x}
  zero_mem' := ⟨fun _ => 0, by simp, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨m, hm, k, hk⟩ ⟨n, hn, l, hl⟩
    refine ⟨fun i => m i + n i, fun i => ?_, k + l, ?_⟩
    · rw [PiLp.add_apply, hm, hn, Int.cast_add]
    · rw [Finset.sum_add_distrib, hk, hl]
      ring
  neg_mem' := by
    rintro x ⟨n, hn, k, hk⟩
    refine ⟨fun i => -n i, fun i => ?_, -k, ?_⟩
    · rw [PiLp.neg_apply, hn, Int.cast_neg]
    · rw [Finset.sum_neg_distrib, hk]
      ring

private def dRoots : Set E4 := {x | InD x ∧ ‖x‖ ^ 2 = 2}

private theorem finite_dRoots : dRoots.Finite := by
  refine ((Set.Finite.pi' (ι := Fin 4) (κ := fun _ => ℤ)
    fun _ => Set.finite_Icc (-2) 2).image dVec).subset ?_
  rintro x ⟨⟨n, hn, _⟩, h⟩
  refine ⟨n, ?_, ?_⟩
  · intro i
    have hs : (n i : ℝ) ^ 2 ≤ 2 := by
      rw [← hn, ← h, EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (f := fun j => x j ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hi : n i ^ 2 ≤ 2 := by exact_mod_cast hs
    exact ⟨by nlinarith only [hi, sq_nonneg (n i + 1)],
      by nlinarith only [hi, sq_nonneg (n i - 1)]⟩
  · ext i
    exact (hn i).symm

theorem inD_symm_of_mapsTo_inP (L : E4 ≃ₗᵢ[ℝ] E4)
    (hL : ∀ x, InD x → InP (L x)) :
    ∀ x, InD x → InD (L.symm x) := by
  classical
  letI := finite_dRoots.fintype
  let f : dRoots → dRoots := fun x =>
    have h : ‖L x‖ ^ 2 = 2 := by
      rw [L.norm_map]
      exact x.property.2
    ⟨L x, inD_of_two (hL x x.property.1) h, h⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply L.injective
    exact congrArg Subtype.val h
  have root (n : Fin 4 → ℤ) (hn : ∑ i, n i ^ 2 = 2) :
      L.symm (dVec n) ∈ dSubgroup := by
    have h : ‖dVec n‖ ^ 2 = 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq, dVec_apply]
      exact_mod_cast hn
    have hp : InP (dVec n) := Or.inl fun i => ⟨n i, rfl⟩
    obtain ⟨y, hy⟩ := Finite.surjective_of_injective hf
      ⟨dVec n, inD_of_two hp h, h⟩
    have he : L y = dVec n := congrArg Subtype.val hy
    rw [← he, L.symm_apply_apply]
    exact y.property.1
  let a : Fin 4 → ℤ := ![1, 0, 0, -1]
  let b : Fin 4 → ℤ := ![0, 1, 0, -1]
  let c : Fin 4 → ℤ := ![0, 0, 1, -1]
  let d : Fin 4 → ℤ := ![1, 0, 0, 1]
  have ha := root a (by norm_num [a, Fin.sum_univ_four])
  have hb := root b (by norm_num [b, Fin.sum_univ_four])
  have hc := root c (by norm_num [c, Fin.sum_univ_four])
  have hd := root d (by norm_num [d, Fin.sum_univ_four])
  rintro x ⟨z, hz, k, hk⟩
  have hdecomp : x = z 0 • dVec a + z 1 • dVec b + z 2 • dVec c +
      k • (dVec d - dVec a) := by
    rw [Fin.sum_univ_four] at hk
    have hs : (z 0 : ℝ) + z 1 + z 2 + z 3 = (k : ℝ) + k := by
      exact_mod_cast hk
    ext i
    simp only [hz, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      zsmul_eq_mul, dVec_apply]
    fin_cases i <;> norm_num [a, b, c, d] <;> linarith only [hs]
  change L.symm x ∈ dSubgroup
  rw [hdecomp]
  simp only [map_add, map_sub, map_zsmul]
  exact dSubgroup.add_mem
    (dSubgroup.add_mem
      (dSubgroup.add_mem (dSubgroup.zsmul_mem ha _) (dSubgroup.zsmul_mem hb _))
      (dSubgroup.zsmul_mem hc _))
    (dSubgroup.zsmul_mem (dSubgroup.sub_mem hd ha) _)

end Periodic

end
