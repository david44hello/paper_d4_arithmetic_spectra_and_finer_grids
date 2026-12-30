-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.Probes

@[expose] public section
noncomputable section
namespace Periodic

open Filter
open scoped Classical

namespace Cell

private theorem cubeWindow_norm_lt {x : E4} (hx : x ∈ cubeWindow) :
    ‖x‖ < 24 := by
  change Metric.infDist x unitCube ≤ 20 at hx
  obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff unitCube_nonempty).mp
    (hx.trans_lt (show (20 : ℝ) < 21 by norm_num))
  rw [dist_eq_norm] at hxy
  linarith only [norm_le_norm_add_norm_sub' x y, cube_norm_le hy, hxy]

theorem good_of_match (X : Cell) (Y : Cloud) (u : E4) (ε : ℝ)
    (hY : Y.Rigid) (hm : X.asCloud.Matches Y (-u) 24 ε) :
    X.goodCube ε u := by
  obtain ⟨hinj, L, c, hD⟩ := hY
  obtain ⟨M, h₁, h₂, hε, hx, hy⟩ := hm
  let z (j : Y.ι) : DPoint :=
    ⟨L (Y.pos j - c), (hD _).mp ⟨j, rfl⟩⟩
  have hz (j : Y.ι) : c + L.symm (z j).val = Y.pos j := by
    change c + L.symm (L (Y.pos j - c)) = Y.pos j
    rw [L.symm_apply_apply, add_comm, sub_add_cancel]
  have hzi : Function.Injective z := by
    intro i j hij
    apply hinj
    rw [← hz i, ← hz j, hij]
  have hs (i : X.Occ) : X.shifted u i = X.asCloud.pos i - -u := by
    change X.posAt i + u = X.posAt i - -u
    rw [sub_neg_eq_add]
  let f : X.asCloud.ι × Y.ι → X.Occ × DPoint := fun p => (p.1, z p.2)
  refine ⟨L.symm, c, M.image f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ he
    exact congrArg f (h₁ hp hq he)
  · rw [Finset.coe_image]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ he
    change z p.2 = z q.2 at he
    exact congrArg f (h₂ hp hq (hzi he))
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    change ‖X.shifted u p.1 - (c + L.symm (z p.2).val)‖ < ε
    rw [hz]
    simpa only [shifted, sub_neg_eq_add] using (show ‖X.posAt p.1 - -u - Y.pos p.2‖ < ε from hε p hp)
  · intro i hi
    obtain ⟨j, hj⟩ := hx i (by rw [← hs]; exact cubeWindow_norm_lt hi)
    exact ⟨z j, Finset.mem_image_of_mem f hj⟩
  · intro d hd
    have he : L (c + L.symm d.val - c) = d.val := by
      rw [add_sub_cancel_left, L.apply_symm_apply]
    obtain ⟨j, hj⟩ := (hD (c + L.symm d.val)).mpr (by
      rw [he]
      exact d.property)
    obtain ⟨i, hi⟩ := hy j (by rw [hj]; exact cubeWindow_norm_lt hd)
    have hzd : z j = d := by
      apply Subtype.ext
      change L (Y.pos j - c) = d.val
      rw [hj, he]
    exact ⟨i, Finset.mem_image.mpr ⟨(i, j), hi, Prod.ext rfl hzd⟩⟩

theorem good_of_limit {X : ℕ → Cell} {u : ℕ → E4} {Y : Cloud}
    (h : Cloud.ConvergesOnBalls (fun n => (X n).asCloud) (fun n => -u n) Y)
    (hy : Y.Rigid) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, (X n).goodCube ε (u n) := by
  filter_upwards [h 24 (by norm_num) ε he] with n hm
  exact good_of_match (X n) Y (u n) ε hy hm

end Cell
end Periodic
end
