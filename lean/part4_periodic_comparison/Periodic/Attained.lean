-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Quantize
public import Periodic.CubeData

@[expose] public section
noncomputable section
namespace Periodic
open scoped Classical

namespace Cell
variable (X : Cell)

theorem nthDistance_mem (o : X.Occ) (j : ℕ) :
    X.nthDistance o j ∈ X.neighborRadii o j := by
  let d (p : X.Occ) := ‖X.posAt p - X.posAt o‖
  let B := X.neighborBound o j
  let a := X.nthDistance o j
  have hfin : {p : X.Occ | a < d p ∧ d p ≤ B}.Finite := by
    refine (Set.finite_iUnion fun i : Fin X.m =>
      (finite_near X.b (X.posAt o - X.rep i) B).image (fun k => (i,k))).subset ?_
    rintro ⟨i,k⟩ ⟨_,hk⟩
    refine Set.mem_iUnion.mpr ⟨i,k,?_,rfl⟩
    change ‖per X.b k - (X.posAt o - X.rep i)‖ ≤ B
    rw [show per X.b k - (X.posAt o - X.rep i) =
      X.rep i + per X.b k - X.posAt o by abel]
    exact hk
  by_contra hn
  have step (r : ℝ) (hr : r ∈ X.neighborRadii o j) :
      ∃ p : X.Occ, a < d p ∧ d p ≤ r := by
    by_contra he
    obtain ⟨_,f,hf,h⟩ := hr
    refine hn ⟨X.nthDistance_nonneg o j, f, hf, fun i => ⟨(h i).1, ?_⟩⟩
    exact le_of_not_gt fun hi => he ⟨f i, hi, (h i).2⟩
  obtain ⟨p,hp,hpB⟩ := step _ (X.neighborBound_mem o j)
  obtain ⟨q,hq,hmin⟩ := hfin.toFinset.exists_min_image d
    ⟨p, hfin.mem_toFinset.mpr ⟨hp,hpB⟩⟩
  obtain ⟨haq,hqB⟩ := hfin.mem_toFinset.mp hq
  refine haq.not_ge ((X.nthDistance_isGLB o j).2 ?_)
  intro r hr
  rcases le_total r B with hrB | hBr
  · obtain ⟨u,hu,hur⟩ := step r hr
    exact (hmin u (hfin.mem_toFinset.mpr ⟨hu,hur.trans hrB⟩)).trans hur
  · exact hqB.trans hBr

theorem nthDistance_attained (o : X.Occ) {j : ℕ} (hj : 0 < j) :
    ∃ p : X.Occ, p ≠ o ∧ ‖X.posAt p - X.posAt o‖ = X.nthDistance o j := by
  obtain ⟨_,f,hf,h⟩ := X.nthDistance_mem o j
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image
    (fun k : Fin j => ‖X.posAt (f k) - X.posAt o‖)
    ⟨⟨0,hj⟩, Finset.mem_univ _⟩
  refine ⟨f i, (h i).1, le_antisymm (h i).2 ?_⟩
  exact (X.nthDistance_isGLB o j).1
    ⟨norm_nonneg _, f, hf, fun k => ⟨(h k).1, hi k (Finset.mem_univ k)⟩⟩

end Cell
end Periodic
end
