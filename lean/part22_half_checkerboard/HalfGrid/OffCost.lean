-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
public import HalfGrid.Coupling
public import HalfGrid.Split
public import HalfGrid.Distortion
@[expose] public section
namespace HalfGrid

/-- Sum the two kinds of errors with a common displacement weight. On the
diagonal both the reference error and the self terms vanish. -/
private theorem sum_off_cost {I : Type} {Y : Finset I} {b : I → G} {p : I → E}
    (D : Finset G) (Z : G → E) (a q : ℝ) (hq : 0 ≤ q)
    (w : G → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hs : Summable (fun v => (1 + ‖embed v‖) * w v))
    (hm : ∀ d e, ∀ i ∈ fiber Y b d, ∀ j ∈ fiber Y b e,
      |gauss a (p j - p i) - gauss a (originSite b j - originSite b i)| ≤ w (e-d) * q)
    (hz : ∀ v ≠ 0, ∀ d, |gauss a (Z (d+v) - Z d) - gauss a (embed v)| ≤ w v * q) :
    |(∑ d ∈ D, shiftCost Y b p Z a d d) +
      (∑ v ∈ offsets D, ∑ d ∈ badPairs D labels (occ Y b) v, shiftCost Y b p Z a d (d+v))| ≤
      (2 * w 0 + totalWeight (fun v => w v * (6 * (1 + coordLength v)))) *
        q * defect D roots labels (occ Y b) := by
  let f (i j : I) := gauss a (p j - p i) - gauss a (originSite b j - originSite b i)
  have hdiag (d : G) : |shiftCost Y b p Z a d d| ≤
      w 0 * q * (mass labels (occ Y b) d * (mass labels (occ Y b) d - 1)) := by
    simp only [shiftCost, sub_self, embed_zero, sub_zero]
    exact block_diagonal f d _ (fun i => by simp [f]) (by simpa only [sub_self] using hm d d)
  have hbad (v : G) (hv : v ≠ 0) (d : G) (_ : d ∈ badPairs D labels (occ Y b) v) :
      |shiftCost Y b p Z a d (d+v)| ≤
        w v * q * (1 + mass labels (occ Y b) d * mass labels (occ Y b) (d+v)) := by
    rw [shiftCost, add_sub_cancel_left]
    refine (abs_sub _ _).trans ((add_le_add
      (block_bound f d (d+v) (w v * q) ?_) (hz v hv d)).trans_eq ?_)
    · simpa only [add_sub_cancel_left] using hm d (d+v)
    · ring
  rw [add_mul, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_
    (sum_bad_bound D _ (occ_fs Y b) _ w hw q hq hbad hs))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun d _ => hdiag d).trans ?_)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (same_cell_bound D roots labels (occ Y b))
    (mul_nonneg (hw 0) hq)).trans_eq (by ring)

/-- The change in energy on same-cell and nonmatching pairs is controlled
by the defect, uniformly on a compact interval of positive Gaussian rates. -/
theorem nonmatching_compact (C l u : ℝ) (hC : 0 < C) (hl : 0 < l) (hu : l ≤ u) :
    ∃ B : ℝ, 0 < B ∧ ∀ a ∈ Set.Icc l u,
      ∀ {I : Type} {Y : Finset I} {b : I → G} {p : I → E} {τ : ℝ} {L : ℕ} {D : Finset G}
        (P : RefData C τ L D (occ Y b)), Linked Y b p P → 0 < τ → τ ≤ 1/100 → 0 < L →
        τ + 1/(L : ℝ) ≤ refThreshold C →
        |(∑ d ∈ D, shiftCost Y b p P.zSite a d d) +
          (∑ v ∈ offsets D, ∑ d ∈ badPairs D labels (occ Y b) v,
            shiftCost Y b p P.zSite a d (d+v))| ≤
          B * (1/(L : ℝ) + τ*L) * defect D roots labels (occ Y b) := by
  obtain ⟨g, hg, hgs, hm⟩ := gauss_moved_pair_compact hl hu
  obtain ⟨h, hh, hhs, hz⟩ := gauss_reference_pair_compact hl hu (refBound_pos hC)
  let w (v : G) := g v + h v
  have hw (v : G) : 0 ≤ w v := add_nonneg (hg v) (hh v)
  have hs : Summable (fun v => (1 + ‖embed v‖) * w v) := by
    simpa only [w, mul_add, Pi.add_apply] using hgs.add hhs
  have hB : 0 ≤ 2 * w 0 + totalWeight (fun v => w v * (6 * (1 + coordLength v))) :=
    add_nonneg (mul_nonneg (by norm_num) (hw 0)) (tsum_nonneg fun v =>
      mul_nonneg (hw v) (mul_nonneg (by norm_num) (add_nonneg zero_le_one (coordLength_nonneg v))))
  refine ⟨_, add_pos_of_nonneg_of_pos hB zero_lt_one, ?_⟩
  intro a ha I Y b p τ L D P hP hτ hsmall hL href
  let q := 1 / (L : ℝ) + τ * L
  have hq : 0 ≤ q := by unfold q; positivity
  have ht : τ + 1 / (L : ℝ) ≤ q := by
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast Nat.succ_le_of_lt hL
    rw [add_comm]
    exact add_le_add le_rfl (le_mul_of_one_le_right hτ.le hL')
  refine le_trans (sum_off_cost (Y := Y) (b := b) (p := p) D P.zSite a q hq w hw hs ?_ ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) hq) (defect_nn _ _ _ _))
  · intro d e i hi j hj
    obtain ⟨hi, hdi⟩ := mem_fiber.mp hi
    obtain ⟨hj, hej⟩ := mem_fiber.mp hj
    have hpair := hm a ha τ hτ hsmall P.F P.bi (b i) (b j) (p i) (p j)
      (hP.motion i hi) (hP.motion j hj)
    rw [hej, hdi] at hpair
    exact hpair.trans (mul_le_mul (le_add_of_nonneg_right (hh _))
      ((le_add_of_nonneg_right (by positivity)).trans ht) hτ.le (hw _))
  · intro v hv d
    have hσ : 0 ≤ τ + 1 / (L : ℝ) := by positivity
    exact (hz a ha v _ hσ _ (P.zSite_separation hC hτ hsmall hL href d hv).2
      (ref_distance P hC hτ hL d v)).trans
        (mul_le_mul (le_add_of_nonneg_left (hg v)) ht hσ (hw v))

end HalfGrid
