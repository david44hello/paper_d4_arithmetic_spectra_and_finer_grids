-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IntegralSquaredDist.BasicGeom

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-!
# Section 2: Exact Integrality from Near-Integral Squared Distances

Proves that if `Y ⊆ ℝ⁴` is locally finite of density `1/2` and satisfies
`dist(|p - q|², ℤ_{>0}) ≤ 10⁻¹⁰` for all distinct `p, q ∈ Y`, then:
1. After translating any `p₀ ∈ Y` to `0`, `2 ⟪x, y⟫ ∈ ℤ` for all `x, y ∈ Y - p₀`.
2. Every squared distance `‖p - q‖²` (`p, q ∈ Y`, `p ≠ q`) is a positive integer.
-/

namespace IntegralSquaredDist

open Filter MeasureTheory Topology
open scoped ENNReal RealInnerProductSpace

/-! ### Elementary algebraic and rounding helpers -/

private lemma int_eq_of_abs_cast_sub_lt_one {a b : ℤ} (h : |(a : ℝ) - (b : ℝ)| < 1) : a = b := by
  have h1 := abs_lt.mp h
  have h2 : ((-1 : ℤ) : ℝ) < ((a - b : ℤ) : ℝ) := by
    push_cast
    linarith [h1.1]
  have h3 : ((a - b : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
    push_cast
    linarith [h1.2]
  have : (-1 : ℤ) < a - b := Int.cast_lt.mp h2
  have : a - b < (1 : ℤ) := Int.cast_lt.mp h3
  omega

private lemma one_le_abs_cast_sub_of_ne {a b : ℤ} (h : a ≠ b) :
    (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have h1 : (1 : ℤ) ≤ b - a := by omega
    have h1' : ((1 : ℤ) : ℝ) ≤ ((b - a : ℤ) : ℝ) := Int.cast_le.mpr h1
    push_cast at h1'
    rw [abs_sub_comm]
    exact h1'.trans (le_abs_self _)
  · have h1 : (1 : ℤ) ≤ a - b := by omega
    have h1' : ((1 : ℤ) : ℝ) ≤ ((a - b : ℤ) : ℝ) := Int.cast_le.mpr h1
    push_cast at h1'
    exact h1'.trans (le_abs_self _)

private lemma pow_four_le_pow_four {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 4 ≤ b ^ 4 := by
  have hb : 0 ≤ b := ha.trans hab
  have h2 : a ^ 2 ≤ b ^ 2 := by
    have hdiff : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by ring
    have hnonneg : 0 ≤ (b - a) * (b + a) := mul_nonneg (sub_nonneg.mpr hab) (add_nonneg hb ha)
    linarith [hdiff, hnonneg]
  have h4 : b ^ 4 - a ^ 4 = (b ^ 2 - a ^ 2) * (b ^ 2 + a ^ 2) := by ring
  have hnonneg4 : 0 ≤ (b ^ 2 - a ^ 2) * (b ^ 2 + a ^ 2) :=
    mul_nonneg (sub_nonneg.mpr h2) (add_nonneg (sq_nonneg b) (sq_nonneg a))
  linarith [h4, hnonneg4]

private lemma sq_lt_sq_of_pos_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) : a ^ 2 < b ^ 2 := by
  have hdiff : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by ring
  have hpos : 0 < (b - a) * (b + a) := mul_pos (sub_pos.mpr hab) (by linarith [ha, hab])
  linarith [hdiff, hpos]

private lemma le_of_sq_lt_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (hsq : a ^ 2 < b ^ 2) : a ≤ b := by
  by_contra hnot
  have hba : b < a := lt_of_not_ge hnot
  have hdiff : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  have hpos : 0 < (a - b) * (a + b) := mul_pos (sub_pos.mpr hba) (by linarith [hb, hba])
  linarith [hdiff, hpos, hsq]

/-- Distance from a real number `t` to the nearest integer `round t`. -/
private noncomputable def fracDist (t : ℝ) : ℝ :=
  |t - (round t : ℝ)|

private lemma fracDist_nonneg (t : ℝ) : 0 ≤ fracDist t :=
  abs_nonneg _

private lemma fracDist_le_abs_sub_int (t : ℝ) (z : ℤ) : fracDist t ≤ |t - (z : ℝ)| :=
  round_le t z

private lemma fracDist_zero : fracDist 0 = 0 := by
  refine le_antisymm ?_ (fracDist_nonneg 0)
  have h := fracDist_le_abs_sub_int 0 0
  simpa using h

private lemma fracDist_eq_zero_iff (t : ℝ) : fracDist t = 0 ↔ ∃ z : ℤ, t = (z : ℝ) := by
  constructor
  · intro h
    have h1 : t - (round t : ℝ) = 0 := abs_eq_zero.mp h
    exact ⟨round t, sub_eq_zero.mp h1⟩
  · rintro ⟨z, rfl⟩
    refine le_antisymm ?_ (fracDist_nonneg _)
    have h := fracDist_le_abs_sub_int (z : ℝ) z
    simpa using h

private lemma fracDist_neg (t : ℝ) : fracDist (-t) = fracDist t := by
  have hle : ∀ s : ℝ, fracDist (-s) ≤ fracDist s := by
    intro s
    calc
      fracDist (-s) ≤ |-s - ((-round s : ℤ) : ℝ)| := fracDist_le_abs_sub_int (-s) (-round s)
      _ = |-(s - (round s : ℝ))| := by congr 1; push_cast; ring
      _ = fracDist s := by rw [abs_neg]; rfl
  refine le_antisymm (hle t) ?_
  have h2 := hle (-t)
  rwa [neg_neg] at h2

private lemma fracDist_add_le (a b : ℝ) : fracDist (a + b) ≤ fracDist a + fracDist b := by
  calc
    fracDist (a + b) ≤ |(a + b) - ((round a + round b : ℤ) : ℝ)| :=
      fracDist_le_abs_sub_int (a + b) (round a + round b)
    _ = |(a - (round a : ℝ)) + (b - (round b : ℝ))| := by congr 1; push_cast; ring
    _ ≤ |a - (round a : ℝ)| + |b - (round b : ℝ)| := abs_add_le _ _
    _ = fracDist a + fracDist b := rfl

private lemma fracDist_sub_le (a b : ℝ) : fracDist (a - b) ≤ fracDist a + fracDist b := by
  rw [sub_eq_add_neg, ← fracDist_neg b]
  exact fracDist_add_le a (-b)

private lemma fracDist_int_mul_le (k : ℤ) (a : ℝ) :
    fracDist ((k : ℝ) * a) ≤ |(k : ℝ)| * fracDist a := by
  calc
    fracDist ((k : ℝ) * a) ≤ |(k : ℝ) * a - ((k * round a : ℤ) : ℝ)| :=
      fracDist_le_abs_sub_int ((k : ℝ) * a) (k * round a)
    _ = |(k : ℝ) * (a - (round a : ℝ))| := by congr 1; push_cast; ring
    _ = |(k : ℝ)| * fracDist a := by rw [abs_mul]; rfl

private lemma fracDist_eq_abs_of_le_half {t : ℝ} (m : ℤ) (α : ℝ)
    (ht : t = (m : ℝ) + α) (hα : |α| ≤ 1 / 2) : fracDist t = |α| := by
  have hup : fracDist t ≤ |α| := by
    calc
      fracDist t ≤ |t - (m : ℝ)| := fracDist_le_abs_sub_int t m
      _ = |α| := by rw [ht, add_sub_cancel_left]
  refine le_antisymm hup ?_
  by_cases hrm : round t = m
  · unfold fracDist
    rw [hrm, ht, add_sub_cancel_left]
  · have hdiff : (1 : ℝ) ≤ |(m : ℝ) - (round t : ℝ)| :=
      one_le_abs_cast_sub_of_ne (Ne.symm hrm)
    have htri : |(m : ℝ) - (round t : ℝ)| ≤ fracDist t + |α| := by
      have heq : (m : ℝ) - (round t : ℝ) = (t - (round t : ℝ)) + (-α) := by linarith [ht]
      rw [heq]
      calc
        |(t - (round t : ℝ)) + (-α)| ≤ |t - (round t : ℝ)| + |-α| := abs_add_le _ _
        _ = fracDist t + |α| := by rw [abs_neg]; rfl
    linarith [hdiff, htri, hα]

/-! ### Counting configurations of translated sets and disjoint finite unions -/

private lemma ofSet_mult_of_mem {Y : Set E4} (hY : IsLocallyFiniteSet Y) {x : E4} (hx : x ∈ Y) :
    (CountingConfig.ofSet Y hY).mult x = 1 := by
  simp [CountingConfig.ofSet, hx]

private lemma ofSet_mult_of_not_mem {Y : Set E4} (hY : IsLocallyFiniteSet Y) {x : E4}
    (hx : x ∉ Y) : (CountingConfig.ofSet Y hY).mult x = 0 := by
  simp [CountingConfig.ofSet, hx]

private lemma ofSet_mult_ne_zero_iff {Y : Set E4} (hY : IsLocallyFiniteSet Y) (x : E4) :
    (CountingConfig.ofSet Y hY).mult x ≠ 0 ↔ x ∈ Y := by
  by_cases hx : x ∈ Y
  · simp [ofSet_mult_of_mem hY hx, hx]
  · simp [ofSet_mult_of_not_mem hY hx, hx]

private lemma ofSet_countInBall_eq_card {Y : Set E4} (hY : IsLocallyFiniteSet Y) (R : ℝ) :
    (CountingConfig.ofSet Y hY).countInBall R =
      ((CountingConfig.ofSet Y hY).locallyFinite R).toFinset.card := by
  unfold CountingConfig.countInBall
  have h1 : ∀ x ∈ ((CountingConfig.ofSet Y hY).locallyFinite R).toFinset,
      (CountingConfig.ofSet Y hY).mult x = 1 := by
    intro x hx
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ofSet_mult_ne_zero_iff] at hx
    exact ofSet_mult_of_mem hY hx.2
  rw [Finset.sum_congr rfl h1]
  simp

private lemma countInBall_eq_of_mult_eq (X₁ X₂ : CountingConfig)
    (h : ∀ x : E4, X₁.mult x = X₂.mult x) (R : ℝ) :
    X₁.countInBall R = X₂.countInBall R := by
  unfold CountingConfig.countInBall
  have hfin : (X₁.locallyFinite R).toFinset = (X₂.locallyFinite R).toFinset := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, h x]
  rw [hfin]
  exact Finset.sum_congr rfl (fun x _ => h x)

private lemma hasDensity_of_mult_eq {X₁ X₂ : CountingConfig} {ρ : ℝ}
    (h : ∀ x : E4, X₁.mult x = X₂.mult x) (hdens : X₁.HasDensity ρ) :
    X₂.HasDensity ρ := by
  unfold CountingConfig.HasDensity at hdens ⊢
  have hfun : (fun R : ℝ => (X₂.countInBall R : ℝ) / volume.real (Metric.ball (0 : E4) R)) =
      (fun R : ℝ => (X₁.countInBall R : ℝ) / volume.real (Metric.ball (0 : E4) R)) := by
    ext R
    rw [countInBall_eq_of_mult_eq X₁ X₂ h R]
  rwa [hfun]

private lemma locallyFiniteSet_translate {Y : Set E4} (hY : IsLocallyFiniteSet Y) (t : E4) :
    IsLocallyFiniteSet ((fun x => x + t) '' Y) := by
  intro R
  refine (((CountingConfig.ofSet Y hY).translate t).locallyFinite R).subset ?_
  rintro x ⟨⟨y, hy, rfl⟩, hxball⟩
  refine ⟨hxball, ?_⟩
  change (CountingConfig.ofSet Y hY).mult ((y + t) - t) ≠ 0
  rw [add_sub_cancel_right, ofSet_mult_ne_zero_iff]
  exact hy

private lemma hasDensity_translate_set {Y : Set E4} (hY : IsLocallyFiniteSet Y) (t : E4) {ρ : ℝ}
    (hdens : (CountingConfig.ofSet Y hY).HasDensity ρ) :
    (CountingConfig.ofSet ((fun x => x + t) '' Y) (locallyFiniteSet_translate hY t)).HasDensity
      ρ := by
  refine hasDensity_of_mult_eq ?_ (density_translate (CountingConfig.ofSet Y hY) t ρ hdens)
  intro x
  change (CountingConfig.ofSet Y hY).mult (x - t) = _
  by_cases hx : x - t ∈ Y
  · have hx' : x ∈ (fun y => y + t) '' Y := ⟨x - t, hx, sub_add_cancel x t⟩
    rw [ofSet_mult_of_mem hY hx, ofSet_mult_of_mem _ hx']
  · have hx' : x ∉ (fun y => y + t) '' Y := by
      rintro ⟨y, hy, rfl⟩
      rw [add_sub_cancel_right] at hx
      exact hx hy
    rw [ofSet_mult_of_not_mem hY hx, ofSet_mult_of_not_mem _ hx']

private lemma locallyFiniteSet_iUnion {N : ℕ} {Z : Fin N → Set E4}
    (hZ : ∀ j : Fin N, IsLocallyFiniteSet (Z j)) :
    IsLocallyFiniteSet (⋃ j : Fin N, Z j) := by
  intro R
  rw [Set.iUnion_inter]
  exact Set.finite_iUnion (fun j => hZ j R)

private lemma ofSet_mult_iUnion_disjoint {N : ℕ} {Z : Fin N → Set E4}
    (hZ : ∀ j : Fin N, IsLocallyFiniteSet (Z j))
    (hdisj : ∀ i j : Fin N, i ≠ j → Disjoint (Z i) (Z j)) (x : E4) :
    (CountingConfig.ofSet (⋃ j : Fin N, Z j) (locallyFiniteSet_iUnion hZ)).mult x =
      ∑ j : Fin N, (CountingConfig.ofSet (Z j) (hZ j)).mult x := by
  by_cases hx : x ∈ ⋃ j : Fin N, Z j
  · rw [ofSet_mult_of_mem _ hx]
    rcases Set.mem_iUnion.mp hx with ⟨j₀, hj₀⟩
    symm
    refine (Finset.sum_eq_single j₀ ?_ ?_).trans (ofSet_mult_of_mem (hZ j₀) hj₀)
    · intro j _ hne
      have hxj : x ∉ Z j := Set.disjoint_left.mp (hdisj j₀ j hne.symm) hj₀
      exact ofSet_mult_of_not_mem (hZ j) hxj
    · intro hnot
      exact absurd (Finset.mem_univ j₀) hnot
  · rw [ofSet_mult_of_not_mem _ hx]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hxj : x ∉ Z j := fun h => hx (Set.mem_iUnion.mpr ⟨j, h⟩)
    exact ofSet_mult_of_not_mem (hZ j) hxj

private lemma countInBall_iUnion_disjoint {N : ℕ} {Z : Fin N → Set E4}
    (hZ : ∀ j : Fin N, IsLocallyFiniteSet (Z j))
    (hdisj : ∀ i j : Fin N, i ≠ j → Disjoint (Z i) (Z j)) (R : ℝ) :
    (CountingConfig.ofSet (⋃ j : Fin N, Z j) (locallyFiniteSet_iUnion hZ)).countInBall R =
      ∑ j : Fin N, (CountingConfig.ofSet (Z j) (hZ j)).countInBall R := by
  let X := CountingConfig.ofSet (⋃ j : Fin N, Z j) (locallyFiniteSet_iUnion hZ)
  let Xj := fun j : Fin N => CountingConfig.ofSet (Z j) (hZ j)
  change X.countInBall R = ∑ j : Fin N, (Xj j).countInBall R
  unfold CountingConfig.countInBall
  have hsum : ∑ x ∈ (X.locallyFinite R).toFinset, X.mult x =
      ∑ x ∈ (X.locallyFinite R).toFinset, ∑ j : Fin N, (Xj j).mult x :=
    Finset.sum_congr rfl (fun x _ => ofSet_mult_iUnion_disjoint hZ hdisj x)
  rw [hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  symm
  refine Finset.sum_subset ?_ ?_
  · intro x hx
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have hx' : x ∈ Z j := (ofSet_mult_ne_zero_iff (hZ j) x).mp hx.2
    exact (ofSet_mult_ne_zero_iff (locallyFiniteSet_iUnion hZ) x).mpr (Set.mem_iUnion.mpr ⟨j, hx'⟩)
  · intro x hx hnot
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx hnot
    by_contra hne
    exact hnot ⟨hx.1, hne⟩

private lemma hasDensity_iUnion_disjoint {N : ℕ} {Z : Fin N → Set E4}
    (hZ : ∀ j : Fin N, IsLocallyFiniteSet (Z j))
    (hdisj : ∀ i j : Fin N, i ≠ j → Disjoint (Z i) (Z j)) {ρ : ℝ}
    (hdens : ∀ j : Fin N, (CountingConfig.ofSet (Z j) (hZ j)).HasDensity ρ) :
    (CountingConfig.ofSet (⋃ j : Fin N, Z j) (locallyFiniteSet_iUnion hZ)).HasDensity
      ((N : ℝ) * ρ) := by
  unfold CountingConfig.HasDensity
  have hfun : (fun R : ℝ =>
      (((CountingConfig.ofSet (⋃ j : Fin N, Z j) (locallyFiniteSet_iUnion hZ)).countInBall R : ℕ) :
        ℝ) / volume.real (Metric.ball (0 : E4) R)) =
      (fun R : ℝ => ∑ j : Fin N,
        (((CountingConfig.ofSet (Z j) (hZ j)).countInBall R : ℕ) : ℝ) /
          volume.real (Metric.ball (0 : E4) R)) := by
    ext R
    rw [countInBall_iUnion_disjoint hZ hdisj R, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    simp only [div_eq_mul_inv]
  rw [hfun]
  have hlim : (N : ℝ) * ρ = ∑ _j : Fin N, ρ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hlim]
  exact tendsto_finsetSum Finset.univ (fun j _ => hdens j)

/-! ### Packing and slab-translation volume bounds -/

private lemma disjoint_balls_volume_le
    {A : Set E4} (hA : IsLocallyFiniteSet A)
    {r R R_big : ℝ}
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2 * r ≤ ‖x - y‖)
    {T : Set E4} (hT_bound : T ⊆ Metric.ball (0 : E4) R_big)
    (hT_balls : ∀ x ∈ A, x ∈ Metric.ball (0 : E4) R → Metric.ball x r ⊆ T) :
    (((CountingConfig.ofSet A hA).countInBall R : ℕ) : ℝ) *
      volume.real (Metric.ball (0 : E4) r) ≤ volume.real T := by
  let F := ((CountingConfig.ofSet A hA).locallyFinite R).toFinset
  have hF_mem : ∀ x ∈ F, x ∈ Metric.ball (0 : E4) R ∧ x ∈ A := by
    intro x hx
    have hx' :
        x ∈ {y : E4 | y ∈ Metric.ball (0 : E4) R ∧ (CountingConfig.ofSet A hA).mult y ≠ 0} :=
      ((CountingConfig.ofSet A hA).locallyFinite R).mem_toFinset.mp hx
    exact ⟨hx'.1, (ofSet_mult_ne_zero_iff hA x).mp hx'.2⟩
  have hdisj : Set.PairwiseDisjoint (↑F : Set E4) (fun x : E4 => Metric.ball x r) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    change Disjoint (Metric.ball x r) (Metric.ball y r)
    rw [Set.disjoint_left]
    intro z hzx hzy
    have hz1 : dist z x < r := Metric.mem_ball.mp hzx
    have hz2 : dist z y < r := Metric.mem_ball.mp hzy
    have htri : ‖x - y‖ ≤ dist z x + dist z y := by
      rw [← dist_eq_norm]
      exact dist_triangle_left x y z
    have hge : 2 * r ≤ ‖x - y‖ := hsep x (hF_mem x hx).2 y (hF_mem y hy).2 hxy
    linarith [hz1, hz2, htri, hge]
  have hunion_sub : (⋃ x ∈ F, Metric.ball x r) ⊆ T :=
    Set.iUnion₂_subset fun x hx => hT_balls x (hF_mem x hx).2 (hF_mem x hx).1
  have hT_fin : volume T ≠ ∞ :=
    measure_ne_top_of_subset hT_bound measure_ball_lt_top.ne
  have hunion_vol :
      volume.real (⋃ x ∈ F, Metric.ball x r) =
        (((CountingConfig.ofSet A hA).countInBall R : ℕ) : ℝ) *
          volume.real (Metric.ball (0 : E4) r) := by
    rw [measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball)
      (fun _ _ => measure_ball_lt_top.ne)]
    have hconst : ∀ x ∈ F,
        volume.real (Metric.ball x r) = volume.real (Metric.ball (0 : E4) r) :=
      fun x _ => Measure.addHaar_real_ball_center volume x r
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      ofSet_countInBall_eq_card hA R]
  rw [← hunion_vol]
  exact measureReal_mono hunion_sub hT_fin

private noncomputable def slabCover (w : E4) (R : ℝ) : Set E4 :=
  let M : ℤ := ⌈2 * ‖w‖ * R + 1⌉
  ⋃ k ∈ Finset.Icc (-M) M,
    (Metric.ball (0 : E4) R ∩
      {t : E4 | 2 * ⟪w, t⟫ ∈ Set.Icc ((k : ℝ) - 55 / 1000) ((k : ℝ) + 55 / 1000)})

private lemma slabCover_subset_ball (w : E4) (R : ℝ) :
    slabCover w R ⊆ Metric.ball (0 : E4) R := by
  unfold slabCover
  exact Set.iUnion₂_subset fun _ _ => Set.inter_subset_left

private lemma mem_slabCover_of_fracDist_le (w : E4) {R : ℝ} {t : E4}
    (ht_ball : t ∈ Metric.ball (0 : E4) R) (ht_frac : fracDist (2 * ⟪w, t⟫) ≤ 55 / 1000) :
    t ∈ slabCover w R := by
  unfold slabCover
  dsimp only
  let M : ℤ := ⌈2 * ‖w‖ * R + 1⌉
  let k : ℤ := round (2 * ⟪w, t⟫)
  have ht_norm : ‖t‖ < R := by
    have h1 := Metric.mem_ball.mp ht_ball
    rwa [dist_zero_right] at h1
  have hinner_abs : |2 * ⟪w, t⟫| ≤ 2 * ‖w‖ * R := by
    have hcs : |⟪w, t⟫| ≤ ‖w‖ * ‖t‖ := abs_real_inner_le_norm w t
    have h2 : |2 * ⟪w, t⟫| = 2 * |⟪w, t⟫| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h3 : ‖w‖ * ‖t‖ ≤ ‖w‖ * R :=
      mul_le_mul_of_nonneg_left ht_norm.le (norm_nonneg w)
    linarith [hcs, h2, h3]
  have hfrac_abs : |2 * ⟪w, t⟫ - (k : ℝ)| ≤ 55 / 1000 := ht_frac
  have hk_abs : |(k : ℝ)| ≤ (M : ℝ) := by
    have h1 : |(k : ℝ)| ≤ |2 * ⟪w, t⟫| + |(k : ℝ) - 2 * ⟪w, t⟫| := by
      have heq : (k : ℝ) = 2 * ⟪w, t⟫ + ((k : ℝ) - 2 * ⟪w, t⟫) := by ring
      conv_lhs => rw [heq]
      exact abs_add_le _ _
    rw [abs_sub_comm] at h1
    have hceil : 2 * ‖w‖ * R + 1 ≤ (M : ℝ) := Int.le_ceil (2 * ‖w‖ * R + 1)
    linarith [h1, hceil, hinner_abs, hfrac_abs]
  have hk_mem : k ∈ Finset.Icc (-M) M := by
    rw [Finset.mem_Icc]
    have habs := abs_le.mp hk_abs
    have hlo : ((-M : ℤ) : ℝ) ≤ (k : ℝ) := by push_cast; exact habs.1
    have hhi : (k : ℝ) ≤ (M : ℝ) := habs.2
    exact ⟨Int.cast_le.mp hlo, Int.cast_le.mp hhi⟩
  refine Set.mem_iUnion₂.mpr ⟨k, hk_mem, ht_ball, ?_⟩
  rw [Set.mem_ofPred_eq, Set.mem_Icc]
  have hf := abs_le.mp hfrac_abs
  exact ⟨by linarith [hf.1], by linarith [hf.2]⟩

private lemma measurableSet_slabCover (w : E4) (R : ℝ) :
    MeasurableSet (slabCover w R) := by
  unfold slabCover
  dsimp only
  refine Finset.measurableSet_biUnion _ fun _ _ => ?_
  refine measurableSet_ball.inter ?_
  have hcont : Continuous (fun t : E4 => 2 * ⟪w, t⟫) :=
    continuous_const.mul (continuous_const.inner continuous_id)
  exact hcont.measurable isClosed_Icc.measurableSet

private lemma slabCover_volume_le (w : E4) (hw : w ≠ 0) (R : ℝ) :
    8 * volume.real (slabCover w R) ≤
      volume.real (Metric.ball (0 : E4) (R + 7 * ‖((12 / 100 / (2 * ‖w‖ ^ 2)) : ℝ) • w‖)) := by
  let v_step : E4 := ((12 / 100 / (2 * ‖w‖ ^ 2)) : ℝ) • w
  let T : Fin 8 → Set E4 :=
    fun m => (fun t : E4 => (-((m.1 : ℝ) • v_step)) + t) ⁻¹' slabCover w R
  have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hstep_inner : 2 * ⟪w, v_step⟫ = 12 / 100 := by
    dsimp [v_step]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h2ne : 2 * ‖w‖ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero hw_sq_pos.ne'
    calc
      2 * (12 / 100 / (2 * ‖w‖ ^ 2) * ‖w‖ ^ 2)
        = (12 / 100 / (2 * ‖w‖ ^ 2)) * (2 * ‖w‖ ^ 2) := by ring
      _ = 12 / 100 := div_mul_cancel₀ (12 / 100) h2ne
  have hmem_slab : ∀ u : E4, u ∈ slabCover w R →
      u ∈ Metric.ball (0 : E4) R ∧ ∃ k : ℤ, |2 * ⟪w, u⟫ - (k : ℝ)| ≤ 55 / 1000 := by
    intro u hu
    unfold slabCover at hu
    dsimp only at hu
    rcases Set.mem_iUnion₂.mp hu with ⟨k, _, hu_ball, hu_icc⟩
    refine ⟨hu_ball, k, ?_⟩
    rw [Set.mem_ofPred_eq, Set.mem_Icc] at hu_icc
    rw [abs_le]
    exact ⟨by linarith [hu_icc.1], by linarith [hu_icc.2]⟩
  have hdisj_lt : ∀ m₁ m₂ : Fin 8, m₁.1 < m₂.1 → Disjoint (T m₁) (T m₂) := by
    intro m₁ m₂ hlt
    rw [Set.disjoint_left]
    intro t ht1 ht2
    obtain ⟨_, k₁, hk₁⟩ := hmem_slab _ ht1
    obtain ⟨_, k₂, hk₂⟩ := hmem_slab _ ht2
    have hdiff_vec : (-((m₁.1 : ℝ) • v_step) + t) - (-((m₂.1 : ℝ) • v_step) + t) =
        ((m₂.1 : ℝ) - (m₁.1 : ℝ)) • v_step := by
      rw [sub_smul]
      abel
    have hdiff_inner :
        2 * ⟪w, -((m₁.1 : ℝ) • v_step) + t⟫ - 2 * ⟪w, -((m₂.1 : ℝ) • v_step) + t⟫ =
          ((m₂.1 : ℝ) - (m₁.1 : ℝ)) * (12 / 100) := by
      calc
        2 * ⟪w, -((m₁.1 : ℝ) • v_step) + t⟫ - 2 * ⟪w, -((m₂.1 : ℝ) • v_step) + t⟫
          = 2 * ⟪w, (-((m₁.1 : ℝ) • v_step) + t) - (-((m₂.1 : ℝ) • v_step) + t)⟫ := by
              rw [inner_sub_right]; ring
        _ = 2 * ⟪w, ((m₂.1 : ℝ) - (m₁.1 : ℝ)) • v_step⟫ := by rw [hdiff_vec]
        _ = ((m₂.1 : ℝ) - (m₁.1 : ℝ)) * (2 * ⟪w, v_step⟫) := by
              rw [real_inner_smul_right]; ring
        _ = ((m₂.1 : ℝ) - (m₁.1 : ℝ)) * (12 / 100) := by rw [hstep_inner]
    have hm_lo : (1 : ℝ) ≤ (m₂.1 : ℝ) - (m₁.1 : ℝ) := by
      have h1 : m₁.1 + 1 ≤ m₂.1 := hlt
      have h1' : ((m₁.1 + 1 : ℕ) : ℝ) ≤ (m₂.1 : ℝ) := Nat.cast_le.mpr h1
      push_cast at h1'
      linarith [h1']
    have hm_hi : (m₂.1 : ℝ) - (m₁.1 : ℝ) ≤ 7 := by
      have h2 : m₂.1 ≤ 7 := by omega
      have h2' : (m₂.1 : ℝ) ≤ ((7 : ℕ) : ℝ) := Nat.cast_le.mpr h2
      push_cast at h2'
      have h0 : (0 : ℝ) ≤ (m₁.1 : ℝ) := Nat.cast_nonneg m₁.1
      linarith [h2', h0]
    have hk1_bounds := abs_le.mp hk₁
    have hk2_bounds := abs_le.mp hk₂
    have hint_lo : ((0 : ℤ) : ℝ) < ((k₁ - k₂ : ℤ) : ℝ) := by
      push_cast
      have hlin : (12 / 100 : ℝ) ≤ ((m₂.1 : ℝ) - (m₁.1 : ℝ)) * (12 / 100) := by linarith [hm_lo]
      linarith [hk1_bounds.1, hk2_bounds.2, hdiff_inner, hlin]
    have hint_hi : ((k₁ - k₂ : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast
      have hlin : ((m₂.1 : ℝ) - (m₁.1 : ℝ)) * (12 / 100) ≤ 84 / 100 := by linarith [hm_hi]
      linarith [hk1_bounds.2, hk2_bounds.1, hdiff_inner, hlin]
    have : (0 : ℤ) < k₁ - k₂ := Int.cast_lt.mp hint_lo
    have : k₁ - k₂ < (1 : ℤ) := Int.cast_lt.mp hint_hi
    omega
  have hdisj : Pairwise (Function.onFun Disjoint T) := by
    intro m₁ m₂ hne
    change Disjoint (T m₁) (T m₂)
    have hval : m₁.1 ≠ m₂.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact hdisj_lt m₁ m₂ hlt
    · exact (hdisj_lt m₂ m₁ hgt).symm
  have hT_meas : ∀ m : Fin 8, MeasurableSet (T m) := fun _ =>
    (continuous_const.add continuous_id).measurable (measurableSet_slabCover w R)
  have hslab_fin : volume (slabCover w R) ≠ ∞ :=
    measure_ne_top_of_subset (slabCover_subset_ball w R) measure_ball_lt_top.ne
  have hT_fin : ∀ m : Fin 8, volume (T m) ≠ ∞ := by
    intro m
    change volume ((fun t : E4 => (-((m.1 : ℝ) • v_step)) + t) ⁻¹' slabCover w R) ≠ ∞
    rw [measure_preimage_add]
    exact hslab_fin
  have hT_vol : ∀ m : Fin 8, volume.real (T m) = volume.real (slabCover w R) := by
    intro m
    change volume.real ((fun t : E4 => (-((m.1 : ℝ) • v_step)) + t) ⁻¹' slabCover w R) =
      volume.real (slabCover w R)
    simp only [measureReal_def, measure_preimage_add]
  have hunion_sub : (⋃ m : Fin 8, T m) ⊆ Metric.ball (0 : E4) (R + 7 * ‖v_step‖) := by
    intro t ht
    rcases Set.mem_iUnion.mp ht with ⟨m, htm⟩
    have hball : -((m.1 : ℝ) • v_step) + t ∈ Metric.ball (0 : E4) R :=
      slabCover_subset_ball w R htm
    have hnorm1 : ‖-((m.1 : ℝ) • v_step) + t‖ < R := by
      have h1 := Metric.mem_ball.mp hball
      rwa [dist_zero_right] at h1
    have hdecomp : t = (-((m.1 : ℝ) • v_step) + t) + (m.1 : ℝ) • v_step := by abel
    have htri : ‖t‖ ≤ ‖-((m.1 : ℝ) • v_step) + t‖ + ‖(m.1 : ℝ) • v_step‖ := by
      conv_lhs => rw [hdecomp]
      exact norm_add_le _ _
    have hm_le : (m.1 : ℝ) ≤ 7 := by
      have h2 : m.1 ≤ 7 := by omega
      have h2' : (m.1 : ℝ) ≤ ((7 : ℕ) : ℝ) := Nat.cast_le.mpr h2
      push_cast at h2'
      exact h2'
    have hsmul_le : ‖(m.1 : ℝ) • v_step‖ ≤ 7 * ‖v_step‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg m.1)]
      exact mul_le_mul_of_nonneg_right hm_le (norm_nonneg v_step)
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hnorm1, htri, hsmul_le]
  have hunion_vol : volume.real (⋃ m : Fin 8, T m) = 8 * volume.real (slabCover w R) := by
    rw [measureReal_iUnion_fintype hdisj hT_meas hT_fin]
    rw [Finset.sum_congr rfl (fun m _ => hT_vol m), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [← hunion_vol]
  exact measureReal_mono hunion_sub measure_ball_lt_top.ne

/-! ### Core lemmas for Section 2 -/

private lemma cond1_translate_neg {Y : Set E4} (hcond : SatisfiesCond1Set Y) (p₀ : E4) :
    SatisfiesCond1Set ((fun x => x + (-p₀)) '' Y) := by
  rintro a ⟨p, hp, rfl⟩ b ⟨q, hq, rfl⟩ hab
  have hpq : p ≠ q := fun h => hab (by rw [h])
  have hdiff : (p + (-p₀)) - (q + (-p₀)) = p - q := by abel
  rcases hcond p hp q hq hpq with ⟨n, hn1, hndist⟩
  refine ⟨n, hn1, ?_⟩
  rwa [hdiff]

private lemma cond1_sep_098 {Y' : Set E4} (hcondY' : SatisfiesCond1Set Y') :
    ∀ x ∈ Y', ∀ y ∈ Y', x ≠ y → 2 * (49 / 100) ≤ ‖x - y‖ := by
  intro x hx y hy hxy
  rcases hcondY' x hx y hy hxy with ⟨n, hn1, hndist⟩
  have hn1' : ((1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn1
  push_cast at hn1'
  have habs := abs_le.mp hndist
  have hten : (10 : ℝ) ^ (-10 : ℤ) = 1 / 10000000000 := by norm_num
  rw [hten] at habs
  have hsq : (2 * (49 / 100 : ℝ)) ^ 2 < ‖x - y‖ ^ 2 := by linarith [hn1', habs.1]
  exact le_of_sq_lt_sq_of_nonneg (norm_nonneg (x - y)) hsq

private lemma cond1_polar_fracDist_le {Y' : Set E4}
    (hcondY' : SatisfiesCond1Set Y') (h0Y' : (0 : E4) ∈ Y') :
    ∀ x ∈ Y', ∀ y ∈ Y', fracDist (2 * ⟪x, y⟫) ≤ 3 * (10 : ℝ) ^ (-10 : ℤ) := by
  have hsq : ∀ a ∈ Y', ∀ b ∈ Y', fracDist (‖a - b‖ ^ 2) ≤ (10 : ℝ) ^ (-10 : ℤ) := by
    intro a ha b hb
    by_cases hab : a = b
    · rw [hab, sub_self, norm_zero]
      have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
      rw [h0, fracDist_zero]
      norm_num
    · rcases hcondY' a ha b hb hab with ⟨n, _, hndist⟩
      calc
        fracDist (‖a - b‖ ^ 2) ≤ |‖a - b‖ ^ 2 - ((n : ℤ) : ℝ)| :=
          fracDist_le_abs_sub_int (‖a - b‖ ^ 2) (n : ℤ)
        _ = |‖a - b‖ ^ 2 - (n : ℝ)| := by rw [Int.cast_natCast]
        _ ≤ (10 : ℝ) ^ (-10 : ℤ) := hndist
  have hnorm : ∀ a ∈ Y', fracDist (‖a‖ ^ 2) ≤ (10 : ℝ) ^ (-10 : ℤ) := by
    intro a ha
    have h := hsq a ha 0 h0Y'
    rwa [sub_zero] at h
  intro x hx y hy
  have hpol : 2 * ⟪x, y⟫ = (‖x‖ ^ 2 + ‖y‖ ^ 2) - ‖x - y‖ ^ 2 := by
    linarith [norm_sub_sq_real x y]
  rw [hpol]
  have h1 := fracDist_sub_le (‖x‖ ^ 2 + ‖y‖ ^ 2) (‖x - y‖ ^ 2)
  have h2 := fracDist_add_le (‖x‖ ^ 2) (‖y‖ ^ 2)
  have hx' := hnorm x hx
  have hy' := hnorm y hy
  have hxy' := hsq x hx y hy
  linarith [h1, h2, hx', hy', hxy']

private lemma no_short_vec_near_Y' {Y' : Set E4} (hY' : IsLocallyFiniteSet Y')
    (hdensY' : (CountingConfig.ofSet Y' hY').HasDensity (1 / 2))
    (hcondY' : SatisfiesCond1Set Y')
    (w : E4) (hw : w ≠ 0) (hw_norm : ‖w‖ ≤ 5 / 100)
    (hw_inner : ∀ x ∈ Y', fracDist (2 * ⟪w, x⟫) ≤ 6 / 1000) : False := by
  let C : ℝ := 7 * ‖((12 / 100 / (2 * ‖w‖ ^ 2)) : ℝ) • w‖
  have hC_nonneg : 0 ≤ C := mul_nonneg (by norm_num) (norm_nonneg _)
  have hev :=
    hdensY'.eventually_mem (isOpen_Ioi.mem_nhds (by norm_num : (49 / 100 : ℝ) < 1 / 2))
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev
  let R' : ℝ := max R₀ (1000 * (1 + C) + 1)
  have hR'0 : R₀ ≤ R' := le_max_left _ _
  have hR'C : 1000 * (1 + C) + 1 ≤ R' := le_max_right _ _
  have hR'_pos : 0 < R' := by linarith [hC_nonneg, hR'C]
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_pos : 0 < Real.pi := by linarith [hpi_gt]
  have hpi_sq_gt : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 :=
    sq_lt_sq_of_pos_lt (by norm_num) hpi_gt
  have hvolR'_eq : volume.real (Metric.ball (0 : E4) R') = Real.pi ^ 2 * R' ^ 4 / 2 :=
    volume_ball_E4 R' hR'_pos.le
  have hvolR'_pos : 0 < volume.real (Metric.ball (0 : E4) R') := by
    rw [hvolR'_eq]
    exact div_pos (mul_pos (sq_pos_of_pos hpi_pos) (pow_pos hR'_pos 4)) (by norm_num)
  have hcount_gt :
      (49 / 100 : ℝ) * volume.real (Metric.ball (0 : E4) R') <
        (((CountingConfig.ofSet Y' hY').countInBall R' : ℕ) : ℝ) := by
    have h1 : (49 / 100 : ℝ) <
        (((CountingConfig.ofSet Y' hY').countInBall R' : ℕ) : ℝ) /
          volume.real (Metric.ball (0 : E4) R') := hR₀ R' hR'0
    have h2 := mul_lt_mul_of_pos_right h1 hvolR'_pos
    rwa [div_mul_cancel₀ _ hvolR'_pos.ne'] at h2
  have hballs_in_slab :
      ∀ x ∈ Y', x ∈ Metric.ball (0 : E4) R' →
        Metric.ball x (49 / 100) ⊆ slabCover w (R' + 1) := by
    intro x hx hx_ball t ht_ball
    have ht_big : t ∈ Metric.ball (0 : E4) (R' + 1) := by
      rw [Metric.mem_ball] at hx_ball ht_ball ⊢
      linarith [dist_triangle t x (0 : E4), hx_ball, ht_ball]
    have ht_norm_diff : ‖t - x‖ < 49 / 100 := by
      rw [← dist_eq_norm]
      exact Metric.mem_ball.mp ht_ball
    have hdecomp : 2 * ⟪w, t⟫ = 2 * ⟪w, x⟫ + 2 * ⟪w, t - x⟫ := by
      have htx : t = x + (t - x) := by abel
      conv_lhs => rw [htx]
      rw [inner_add_right]
      ring
    have hshift_frac : fracDist (2 * ⟪w, t - x⟫) ≤ 49 / 1000 := by
      calc
        fracDist (2 * ⟪w, t - x⟫) ≤ |2 * ⟪w, t - x⟫ - ((0 : ℤ) : ℝ)| :=
          fracDist_le_abs_sub_int (2 * ⟪w, t - x⟫) 0
        _ = 2 * |⟪w, t - x⟫| := by
          push_cast
          rw [sub_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * (‖w‖ * ‖t - x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w (t - x)) (by norm_num)
        _ ≤ 2 * ((5 / 100) * (49 / 100)) := by
          have hmul : ‖w‖ * ‖t - x‖ ≤ (5 / 100) * (49 / 100) :=
            mul_le_mul hw_norm ht_norm_diff.le (norm_nonneg _) (by norm_num)
          linarith [hmul]
        _ = 49 / 1000 := by norm_num
    have ht_frac : fracDist (2 * ⟪w, t⟫) ≤ 55 / 1000 := by
      rw [hdecomp]
      have hadd := fracDist_add_le (2 * ⟪w, x⟫) (2 * ⟪w, t - x⟫)
      have hx_frac := hw_inner x hx
      linarith [hadd, hx_frac, hshift_frac]
    exact mem_slabCover_of_fracDist_le w ht_big ht_frac
  have hpack :
      (((CountingConfig.ofSet Y' hY').countInBall R' : ℕ) : ℝ) *
        volume.real (Metric.ball (0 : E4) (49 / 100)) ≤
        volume.real (slabCover w (R' + 1)) :=
    disjoint_balls_volume_le hY' (cond1_sep_098 hcondY')
      (slabCover_subset_ball w (R' + 1)) hballs_in_slab
  have hslab_up :
      8 * volume.real (slabCover w (R' + 1)) ≤
        volume.real (Metric.ball (0 : E4) (R' + 1 + C)) :=
    slabCover_volume_le w hw (R' + 1)
  have hvol49_eq :
      volume.real (Metric.ball (0 : E4) (49 / 100)) = Real.pi ^ 2 * (49 / 100) ^ 4 / 2 :=
    volume_ball_E4 (49 / 100) (by norm_num)
  have hvol49_pos : 0 < volume.real (Metric.ball (0 : E4) (49 / 100)) := by
    rw [hvol49_eq]
    exact div_pos (mul_pos (sq_pos_of_pos hpi_pos) (by norm_num)) (by norm_num)
  have hpow4 : (R' + 1 + C) ^ 4 ≤ ((1001 / 1000) * R') ^ 4 :=
    pow_four_le_pow_four (by linarith [hR'_pos, hC_nonneg]) (by linarith [hR'C])
  have hvolBig_le :
      volume.real (Metric.ball (0 : E4) (R' + 1 + C)) ≤
        (1001 / 1000) ^ 4 * volume.real (Metric.ball (0 : E4) R') := by
    rw [volume_ball_E4 (R' + 1 + C) (by linarith [hR'_pos, hC_nonneg]), hvolR'_eq]
    have h1 : Real.pi ^ 2 * (R' + 1 + C) ^ 4 ≤ Real.pi ^ 2 * ((1001 / 1000) * R') ^ 4 :=
      mul_le_mul_of_nonneg_left hpow4 (sq_nonneg Real.pi)
    have h2 : Real.pi ^ 2 * ((1001 / 1000) * R') ^ 4 / 2 =
        (1001 / 1000) ^ 4 * (Real.pi ^ 2 * R' ^ 4 / 2) := by ring
    linarith [h1, h2]
  have hstrict_vol :
      (8 * ((49 / 100 : ℝ) * volume.real (Metric.ball (0 : E4) (49 / 100)))) *
        volume.real (Metric.ball (0 : E4) R') <
        (1001 / 1000) ^ 4 * volume.real (Metric.ball (0 : E4) R') := by
    have hlt1 := mul_lt_mul_of_pos_right hcount_gt hvol49_pos
    have hring :
        (8 * ((49 / 100 : ℝ) * volume.real (Metric.ball (0 : E4) (49 / 100)))) *
          volume.real (Metric.ball (0 : E4) R') =
          8 * (((49 / 100 : ℝ) * volume.real (Metric.ball (0 : E4) R')) *
            volume.real (Metric.ball (0 : E4) (49 / 100))) := by ring
    linarith [hlt1, hring, hpack, hslab_up, hvolBig_le]
  have hcoeff_lt :
      8 * ((49 / 100 : ℝ) * (Real.pi ^ 2 * (49 / 100) ^ 4 / 2)) < (1001 / 1000) ^ 4 := by
    have h1 : 8 * ((49 / 100 : ℝ) * volume.real (Metric.ball (0 : E4) (49 / 100))) <
        (1001 / 1000) ^ 4 := by
      by_contra hnot
      have hge : (1001 / 1000) ^ 4 ≤
          8 * ((49 / 100 : ℝ) * volume.real (Metric.ball (0 : E4) (49 / 100))) :=
        le_of_not_gt hnot
      have hge' := mul_le_mul_of_nonneg_right hge hvolR'_pos.le
      linarith [hge', hstrict_vol]
    rwa [hvol49_eq] at h1
  have hnum_pi :
      (1001 / 1000 : ℝ) ^ 4 <
        8 * ((49 / 100 : ℝ) * ((3.14 : ℝ) ^ 2 * (49 / 100) ^ 4 / 2)) := by
    norm_num
  linarith [hpi_sq_gt, hcoeff_lt, hnum_pi]

private lemma no_dense_005_packing {Z : Set E4} (hZ : IsLocallyFiniteSet Z)
    (hdensZ : (CountingConfig.ofSet Z hZ).HasDensity 1000000)
    (hsepZ : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → 2 * (25 / 1000) ≤ ‖z₁ - z₂‖) : False := by
  have hev :=
    hdensZ.eventually_mem (isOpen_Ioi.mem_nhds (by norm_num : (900000 : ℝ) < 1000000))
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev
  let R' : ℝ := max R₀ 1000
  have hR'0 : R₀ ≤ R' := le_max_left _ _
  have hR'1000 : (1000 : ℝ) ≤ R' := le_max_right _ _
  have hR'_pos : 0 < R' := by linarith [hR'1000]
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_pos : 0 < Real.pi := by linarith [hpi_gt]
  have hpi_sq_gt : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 :=
    sq_lt_sq_of_pos_lt (by norm_num) hpi_gt
  have hvolR'_eq : volume.real (Metric.ball (0 : E4) R') = Real.pi ^ 2 * R' ^ 4 / 2 :=
    volume_ball_E4 R' hR'_pos.le
  have hvolR'_pos : 0 < volume.real (Metric.ball (0 : E4) R') := by
    rw [hvolR'_eq]
    exact div_pos (mul_pos (sq_pos_of_pos hpi_pos) (pow_pos hR'_pos 4)) (by norm_num)
  have hcount_gt :
      (900000 : ℝ) * volume.real (Metric.ball (0 : E4) R') <
        (((CountingConfig.ofSet Z hZ).countInBall R' : ℕ) : ℝ) := by
    have h1 : (900000 : ℝ) <
        (((CountingConfig.ofSet Z hZ).countInBall R' : ℕ) : ℝ) /
          volume.real (Metric.ball (0 : E4) R') := hR₀ R' hR'0
    have h2 := mul_lt_mul_of_pos_right h1 hvolR'_pos
    rwa [div_mul_cancel₀ _ hvolR'_pos.ne'] at h2
  have hballs_in_big :
      ∀ z ∈ Z, z ∈ Metric.ball (0 : E4) R' →
        Metric.ball z (25 / 1000) ⊆ Metric.ball (0 : E4) (R' + 1) := by
    intro z _ hz_ball t ht_ball
    rw [Metric.mem_ball] at hz_ball ht_ball ⊢
    linarith [dist_triangle t z (0 : E4), hz_ball, ht_ball]
  have hpack :
      (((CountingConfig.ofSet Z hZ).countInBall R' : ℕ) : ℝ) *
        volume.real (Metric.ball (0 : E4) (25 / 1000)) ≤
        volume.real (Metric.ball (0 : E4) (R' + 1)) :=
    disjoint_balls_volume_le hZ hsepZ Set.Subset.rfl hballs_in_big
  have hvol25_eq :
      volume.real (Metric.ball (0 : E4) (25 / 1000)) = Real.pi ^ 2 * (25 / 1000) ^ 4 / 2 :=
    volume_ball_E4 (25 / 1000) (by norm_num)
  have hvol25_pos : 0 < volume.real (Metric.ball (0 : E4) (25 / 1000)) := by
    rw [hvol25_eq]
    exact div_pos (mul_pos (sq_pos_of_pos hpi_pos) (by norm_num)) (by norm_num)
  have hpow4 : (R' + 1) ^ 4 ≤ ((1001 / 1000) * R') ^ 4 :=
    pow_four_le_pow_four (by linarith [hR'_pos]) (by linarith [hR'1000])
  have hvolBig_le :
      volume.real (Metric.ball (0 : E4) (R' + 1)) ≤
        (1001 / 1000) ^ 4 * volume.real (Metric.ball (0 : E4) R') := by
    rw [volume_ball_E4 (R' + 1) (by linarith [hR'_pos]), hvolR'_eq]
    have h1 : Real.pi ^ 2 * (R' + 1) ^ 4 ≤ Real.pi ^ 2 * ((1001 / 1000) * R') ^ 4 :=
      mul_le_mul_of_nonneg_left hpow4 (sq_nonneg Real.pi)
    have h2 : Real.pi ^ 2 * ((1001 / 1000) * R') ^ 4 / 2 =
        (1001 / 1000) ^ 4 * (Real.pi ^ 2 * R' ^ 4 / 2) := by ring
    linarith [h1, h2]
  have hstrict_vol :
      ((900000 : ℝ) * volume.real (Metric.ball (0 : E4) (25 / 1000))) *
        volume.real (Metric.ball (0 : E4) R') <
        (1001 / 1000) ^ 4 * volume.real (Metric.ball (0 : E4) R') := by
    have hlt1 := mul_lt_mul_of_pos_right hcount_gt hvol25_pos
    have hring :
        ((900000 : ℝ) * volume.real (Metric.ball (0 : E4) (25 / 1000))) *
          volume.real (Metric.ball (0 : E4) R') =
          ((900000 : ℝ) * volume.real (Metric.ball (0 : E4) R')) *
            volume.real (Metric.ball (0 : E4) (25 / 1000)) := by ring
    linarith [hlt1, hring, hpack, hvolBig_le]
  have hcoeff_lt :
      (900000 : ℝ) * (Real.pi ^ 2 * (25 / 1000) ^ 4 / 2) < (1001 / 1000) ^ 4 := by
    have h1 : (900000 : ℝ) * volume.real (Metric.ball (0 : E4) (25 / 1000)) <
        (1001 / 1000) ^ 4 := by
      by_contra hnot
      have hge : (1001 / 1000) ^ 4 ≤
          (900000 : ℝ) * volume.real (Metric.ball (0 : E4) (25 / 1000)) :=
        le_of_not_gt hnot
      have hge' := mul_le_mul_of_nonneg_right hge hvolR'_pos.le
      linarith [hge', hstrict_vol]
    rwa [hvol25_eq] at h1
  have hnum_pi :
      (1001 / 1000 : ℝ) ^ 4 <
        (900000 : ℝ) * ((3.14 : ℝ) ^ 2 * (25 / 1000) ^ 4 / 2) := by
    norm_num
  linarith [hpi_sq_gt, hcoeff_lt, hnum_pi]

private lemma translates_disjoint_of_delta {Y' : Set E4} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 3 * (10 : ℝ) ^ (-10 : ℤ))
    (hδ_ge : ∀ x ∈ Y', ∀ y ∈ Y', fracDist (2 * ⟪x, y⟫) ≤ δ)
    {u v : E4} (hu : u ∈ Y') (hv : v ∈ Y')
    (hδ_half : δ / 2 < fracDist (2 * ⟪u, v⟫)) :
    ∀ j k : Fin 2000000, j ≠ k →
      Disjoint ((fun x => x + ((5 * (j.1 : ℝ)) • u)) '' Y')
        ((fun x => x + ((5 * (k.1 : ℝ)) • u)) '' Y') := by
  intro j k hjk
  rw [Set.disjoint_left]
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyz⟩
  let d : ℤ := 5 * ((j.1 : ℤ) - (k.1 : ℤ))
  have hd_cast : (d : ℝ) = 5 * (j.1 : ℝ) - 5 * (k.1 : ℝ) := by
    dsimp [d]
    push_cast
    ring
  have heq_inner : (d : ℝ) * (2 * ⟪u, v⟫) = 2 * ⟪y, v⟫ - 2 * ⟪x, v⟫ := by
    have h1 : 2 * ⟪y + (5 * (k.1 : ℝ)) • u, v⟫ = 2 * ⟪x + (5 * (j.1 : ℝ)) • u, v⟫ := by
      dsimp only at hyz
      rw [hyz]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h1
    rw [hd_cast]
    have h2 : (5 * (j.1 : ℝ) - 5 * (k.1 : ℝ)) * (2 * ⟪u, v⟫) =
        2 * ((5 * (j.1 : ℝ)) * ⟪u, v⟫) - 2 * ((5 * (k.1 : ℝ)) * ⟪u, v⟫) := by ring
    linarith [h1, h2]
  have hval_ne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
  have hd_lo : (5 : ℝ) ≤ |(d : ℝ)| := by
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have h1 : d ≤ (-5 : ℤ) := by
        have : j.1 < k.1 := hlt
        dsimp [d]
        omega
      have h1' : (d : ℝ) ≤ ((-5 : ℤ) : ℝ) := Int.cast_le.mpr h1
      push_cast at h1'
      rw [abs_of_nonpos (by linarith [h1'])]
      linarith [h1']
    · have h1 : (5 : ℤ) ≤ d := by
        have : k.1 < j.1 := hgt
        dsimp [d]
        omega
      have h1' : ((5 : ℤ) : ℝ) ≤ (d : ℝ) := Int.cast_le.mpr h1
      push_cast at h1'
      rw [abs_of_nonneg (by linarith [h1'])]
      linarith [h1']
  have hd_hi : |(d : ℝ)| ≤ 10000000 := by
    have : j.1 < 2000000 := j.2
    have : k.1 < 2000000 := k.2
    have h1 : (-10000000 : ℤ) ≤ d := by dsimp [d]; omega
    have h2 : d ≤ (10000000 : ℤ) := by dsimp [d]; omega
    have h1' : ((-10000000 : ℤ) : ℝ) ≤ (d : ℝ) := Int.cast_le.mpr h1
    have h2' : (d : ℝ) ≤ ((10000000 : ℤ) : ℝ) := Int.cast_le.mpr h2
    push_cast at h1' h2'
    exact abs_le.mpr ⟨h1', h2'⟩
  let m : ℤ := round (2 * ⟪u, v⟫)
  let α : ℝ := 2 * ⟪u, v⟫ - (m : ℝ)
  have hα_abs : |α| = fracDist (2 * ⟪u, v⟫) := rfl
  have hα_le : |α| ≤ δ := by
    rw [hα_abs]
    exact hδ_ge u hu v hv
  have hα_gt : δ / 2 < |α| := by
    rw [hα_abs]
    exact hδ_half
  have hdα_le_half : |(d : ℝ) * α| ≤ 1 / 2 := by
    rw [abs_mul]
    have hmul : |(d : ℝ)| * |α| ≤ 10000000 * δ :=
      mul_le_mul hd_hi hα_le (abs_nonneg α) (by norm_num)
    have hδ_le' : δ ≤ 3 / 10000000000 := by
      have hten : (10 : ℝ) ^ (-10 : ℤ) = 1 / 10000000000 := by norm_num
      have h := hδ_le
      rw [hten] at h
      linarith
    linarith [hmul, hδ_le']
  have hdecomp_lhs : (d : ℝ) * (2 * ⟪u, v⟫) = ((d * m : ℤ) : ℝ) + (d : ℝ) * α := by
    dsimp [α]
    push_cast
    ring
  have hfrac_lhs : fracDist ((d : ℝ) * (2 * ⟪u, v⟫)) = |(d : ℝ)| * |α| := by
    rw [fracDist_eq_abs_of_le_half (d * m) ((d : ℝ) * α) hdecomp_lhs hdα_le_half, abs_mul]
  have hfrac_lhs_gt : 5 * (δ / 2) < fracDist ((d : ℝ) * (2 * ⟪u, v⟫)) := by
    rw [hfrac_lhs]
    have h1 : 5 * (δ / 2) < 5 * |α| := mul_lt_mul_of_pos_left hα_gt (by norm_num)
    have h2 : 5 * |α| ≤ |(d : ℝ)| * |α| := mul_le_mul_of_nonneg_right hd_lo (abs_nonneg α)
    linarith [h1, h2]
  have hfrac_rhs_le : fracDist ((d : ℝ) * (2 * ⟪u, v⟫)) ≤ 2 * δ := by
    rw [heq_inner]
    have h1 := fracDist_sub_le (2 * ⟪y, v⟫) (2 * ⟪x, v⟫)
    have hy' := hδ_ge y hy v hv
    have hx' := hδ_ge x hx v hv
    linarith [h1, hy', hx']
  linarith [hδ_pos, hfrac_lhs_gt, hfrac_rhs_le]

/-- After translating `p₀ ∈ Y` to `0`, all doubled inner products `2 ⟪p - p₀, q - p₀⟫` are integers. -/
theorem doubled_inner_int_of_cond1
    (Y : Set E4) (hY : IsLocallyFiniteSet Y)
    (hdens : (CountingConfig.ofSet Y hY).HasDensity (1 / 2))
    (hcond : SatisfiesCond1Set Y)
    {p₀ : E4} (hp₀ : p₀ ∈ Y) :
    ∀ p ∈ Y, ∀ q ∈ Y, ∃ z : ℤ, 2 * ⟪p - p₀, q - p₀⟫ = (z : ℝ) := by
  let Y' : Set E4 := (fun x => x + (-p₀)) '' Y
  have hY' : IsLocallyFiniteSet Y' := locallyFiniteSet_translate hY (-p₀)
  have hdensY' : (CountingConfig.ofSet Y' hY').HasDensity (1 / 2) :=
    hasDensity_translate_set hY (-p₀) hdens
  have h0Y' : (0 : E4) ∈ Y' := ⟨p₀, hp₀, by abel⟩
  have hcondY' : SatisfiesCond1Set Y' := cond1_translate_neg hcond p₀
  have hpolar : ∀ x ∈ Y', ∀ y ∈ Y', fracDist (2 * ⟪x, y⟫) ≤ 3 * (10 : ℝ) ^ (-10 : ℤ) :=
    cond1_polar_fracDist_le hcondY' h0Y'
  let S : Set ℝ := {r : ℝ | ∃ x ∈ Y', ∃ y ∈ Y', r = fracDist (2 * ⟪x, y⟫)}
  have hS_ne : S.Nonempty := ⟨fracDist (2 * ⟪(0 : E4), (0 : E4)⟫), 0, h0Y', 0, h0Y', rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨3 * (10 : ℝ) ^ (-10 : ℤ), ?_⟩
    rintro r ⟨x, hx, y, hy, rfl⟩
    exact hpolar x hx y hy
  let δ : ℝ := sSup S
  have hδ_ge : ∀ x ∈ Y', ∀ y ∈ Y', fracDist (2 * ⟪x, y⟫) ≤ δ :=
    fun x hx y hy => le_csSup hS_bdd ⟨x, hx, y, hy, rfl⟩
  have hδ_le : δ ≤ 3 * (10 : ℝ) ^ (-10 : ℤ) := by
    refine csSup_le hS_ne ?_
    rintro r ⟨x, hx, y, hy, rfl⟩
    exact hpolar x hx y hy
  have hδ_nonneg : 0 ≤ δ := (fracDist_nonneg _).trans (hδ_ge 0 h0Y' 0 h0Y')
  have hδ_zero : δ = 0 := by
    by_contra hδ_ne
    have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nonneg (Ne.symm hδ_ne)
    obtain ⟨_, ⟨u, hu, v, hv, rfl⟩, hδ_half⟩ :=
      exists_lt_of_lt_csSup hS_ne (by linarith [hδ_pos] : δ / 2 < δ)
    let Zj : Fin 2000000 → Set E4 := fun j => (fun x => x + ((5 * (j.1 : ℝ)) • u)) '' Y'
    have hZj_lf : ∀ j : Fin 2000000, IsLocallyFiniteSet (Zj j) :=
      fun j => locallyFiniteSet_translate hY' ((5 * (j.1 : ℝ)) • u)
    have hZj_dens : ∀ j : Fin 2000000,
        (CountingConfig.ofSet (Zj j) (hZj_lf j)).HasDensity (1 / 2) :=
      fun j => hasDensity_translate_set hY' ((5 * (j.1 : ℝ)) • u) hdensY'
    have hZj_disj : ∀ j k : Fin 2000000, j ≠ k → Disjoint (Zj j) (Zj k) :=
      translates_disjoint_of_delta hδ_pos hδ_le hδ_ge hu hv hδ_half
    let Z : Set E4 := ⋃ j : Fin 2000000, Zj j
    have hZ : IsLocallyFiniteSet Z := locallyFiniteSet_iUnion hZj_lf
    have hdensZ : (CountingConfig.ofSet Z hZ).HasDensity 1000000 := by
      have h1 := hasDensity_iUnion_disjoint hZj_lf hZj_disj hZj_dens
      have hnum : ((2000000 : ℕ) : ℝ) * (1 / 2) = 1000000 := by norm_num
      rwa [hnum] at h1
    have hZ_inner : ∀ z ∈ Z, ∀ x ∈ Y', fracDist (2 * ⟪z, x⟫) ≤ 3 / 1000 := by
      intro z hz x hx
      rcases Set.mem_iUnion.mp hz with ⟨j, y, hy, rfl⟩
      let k : ℤ := 5 * (j.1 : ℤ)
      have hk_cast : (k : ℝ) = 5 * (j.1 : ℝ) := by
        dsimp [k]
        push_cast
        ring
      have hinner_eq :
          2 * ⟪y + (5 * (j.1 : ℝ)) • u, x⟫ = 2 * ⟪y, x⟫ + (k : ℝ) * (2 * ⟪u, x⟫) := by
        rw [inner_add_left, real_inner_smul_left, hk_cast]
        ring
      rw [hinner_eq]
      have hadd := fracDist_add_le (2 * ⟪y, x⟫) ((k : ℝ) * (2 * ⟪u, x⟫))
      have hmul := fracDist_int_mul_le k (2 * ⟪u, x⟫)
      have : j.1 < 2000000 := j.2
      have hk_nonneg : (0 : ℤ) ≤ k := by dsimp [k]; omega
      have hk_le : k ≤ (9999995 : ℤ) := by dsimp [k]; omega
      have hk_nonneg' : ((0 : ℤ) : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hk_nonneg
      have hk_le' : (k : ℝ) ≤ ((9999995 : ℤ) : ℝ) := Int.cast_le.mpr hk_le
      push_cast at hk_nonneg' hk_le'
      have hk_abs : |(k : ℝ)| ≤ 9999995 := by
        rw [abs_of_nonneg hk_nonneg']
        exact hk_le'
      have hyx : fracDist (2 * ⟪y, x⟫) ≤ δ := hδ_ge y hy x hx
      have hux : fracDist (2 * ⟪u, x⟫) ≤ δ := hδ_ge u hu x hx
      have hprod : |(k : ℝ)| * fracDist (2 * ⟪u, x⟫) ≤ 9999995 * δ :=
        mul_le_mul hk_abs hux (fracDist_nonneg _) (by norm_num)
      have hδ_le' : δ ≤ 3 / 10000000000 := by
        have hten : (10 : ℝ) ^ (-10 : ℤ) = 1 / 10000000000 := by norm_num
        have h := hδ_le
        rw [hten] at h
        linarith
      linarith [hadd, hmul, hyx, hprod, hδ_le']
    have hsepZ : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → 2 * (25 / 1000) ≤ ‖z₁ - z₂‖ := by
      intro z₁ hz₁ z₂ hz₂ hz12
      by_contra hnot
      have hw_lt : ‖z₁ - z₂‖ < 2 * (25 / 1000) := lt_of_not_ge hnot
      have hw_le : ‖z₁ - z₂‖ ≤ 5 / 100 := by linarith [hw_lt]
      have hw_ne : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hz12
      have hw_inner : ∀ x ∈ Y', fracDist (2 * ⟪z₁ - z₂, x⟫) ≤ 6 / 1000 := by
        intro x hx
        have hsub : 2 * ⟪z₁ - z₂, x⟫ = 2 * ⟪z₁, x⟫ - 2 * ⟪z₂, x⟫ := by
          rw [inner_sub_left]
          ring
        rw [hsub]
        have h1 := fracDist_sub_le (2 * ⟪z₁, x⟫) (2 * ⟪z₂, x⟫)
        have hz1x := hZ_inner z₁ hz₁ x hx
        have hz2x := hZ_inner z₂ hz₂ x hx
        linarith [h1, hz1x, hz2x]
      exact no_short_vec_near_Y' hY' hdensY' hcondY' (z₁ - z₂) hw_ne hw_le hw_inner
    exact no_dense_005_packing hZ hdensZ hsepZ
  intro p hp q hq
  have hp' : p - p₀ ∈ Y' := ⟨p, hp, (sub_eq_add_neg p p₀).symm⟩
  have hq' : q - p₀ ∈ Y' := ⟨q, hq, (sub_eq_add_neg q p₀).symm⟩
  have hle0 : fracDist (2 * ⟪p - p₀, q - p₀⟫) ≤ 0 := by
    rw [← hδ_zero]
    exact hδ_ge (p - p₀) hp' (q - p₀) hq'
  have heq0 : fracDist (2 * ⟪p - p₀, q - p₀⟫) = 0 :=
    le_antisymm hle0 (fracDist_nonneg _)
  exact (fracDist_eq_zero_iff _).mp heq0

/-- **Section 2 (Exact integrality).** Every squared distance between distinct points of `Y`
is a positive integer. -/
theorem exact_integrality_proof
    (Y : Set E4) (hY : IsLocallyFiniteSet Y)
    (hdens : (CountingConfig.ofSet Y hY).HasDensity (1 / 2))
    (hcond : SatisfiesCond1Set Y) :
    ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → ∃ n : ℕ, 1 ≤ n ∧ ‖p - q‖ ^ 2 = (n : ℝ) := by
  intro p hp q hq hpq
  obtain ⟨z, hz⟩ := doubled_inner_int_of_cond1 Y hY hdens hcond hq p hp p hp
  rw [real_inner_self_eq_norm_sq] at hz
  obtain ⟨n, hn1, hndist⟩ := hcond p hp q hq hpq
  have habs_lt : |(z : ℝ) - ((2 * (n : ℤ) : ℤ) : ℝ)| < 1 := by
    have heq : (z : ℝ) - ((2 * (n : ℤ) : ℤ) : ℝ) = 2 * (‖p - q‖ ^ 2 - (n : ℝ)) := by
      push_cast
      linarith [hz]
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hnum : 2 * (10 : ℝ) ^ (-10 : ℤ) < 1 := by norm_num
    linarith [hndist, hnum]
  have hz_eq : z = 2 * (n : ℤ) := int_eq_of_abs_cast_sub_lt_one habs_lt
  refine ⟨n, hn1, ?_⟩
  have hz_real : (z : ℝ) = 2 * (n : ℝ) := by
    rw [hz_eq]
    push_cast
    ring
  linarith [hz, hz_real]

end IntegralSquaredDist
