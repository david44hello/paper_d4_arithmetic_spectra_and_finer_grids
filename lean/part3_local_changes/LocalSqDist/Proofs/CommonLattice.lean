-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalSqDist.Defs
public import LocalSqDist.Witnesses
public import LocalSqDist.Proofs.Interfaces
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# §3 Recovering a Common Lattice from Distant Pairs

Given a competitive vague subsequential limit `CompetitiveVagueLimit Y R a φ μ q` of a sequence
satisfying `(1)`:
1. Mixed products `(3)`: `distInt (2 * ⟪u, v⟫) ≤ 4 * eta0` for all `u, v ∈ VPos μ`.
2. Individual squared lengths `(4)`: `distInt ‖u‖² < 10⁻⁴` for all `u ∈ VPos μ` via typical
   sites and the strip volume bound.
3. Exact simultaneous rounding: `δ = sup distInt (2 * ⟪u, v⟫) = 0` via `2 · 10⁹` disjoint
   translates `𝒱 + 5 j u` and packing contradiction, yielding `‖u‖² ∈ ℤ` for all `u ∈ VPos μ`.
4. Full lattice `Λ = Submodule.span ℤ (VPos μ)`: discrete, full-rank `IsZLattice ℝ Λ`,
   `HasIntegralSqNorms Λ`, and `μ`-a.e. every configuration's pair differences lie in `Λ`.
-/

namespace LocalSqDist

open Filter MeasureTheory Topology
open scoped ENNReal RealInnerProductSpace

/-! ## Basic Properties of `distInt` and `sqDistChange` -/

private theorem distInt_nonneg (t : ℝ) : 0 ≤ distInt t :=
  abs_nonneg _

private theorem distInt_zero : distInt 0 = 0 := by
  simpa using distInt_int 0

private theorem distInt_le_abs_sub_int (t : ℝ) (k : ℤ) : distInt t ≤ |t - (k : ℝ)| := by
  by_cases hk : k = round t
  · rw [hk]; exact le_rfl
  · have h1 : (1 : ℤ) ≤ |round t - k| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hk))
    have h1R : (1 : ℝ) ≤ |(round t : ℝ) - (k : ℝ)| := by
      have : (1 : ℝ) ≤ ((|round t - k| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa [Int.cast_abs] using this
    have htri : |(round t : ℝ) - (k : ℝ)| ≤ |t - (round t : ℝ)| + |t - (k : ℝ)| := by
      have : (round t : ℝ) - (k : ℝ) = -(t - (round t : ℝ)) + (t - (k : ℝ)) := by ring
      rw [this]
      calc |-(t - (round t : ℝ)) + (t - (k : ℝ))|
          ≤ |-(t - (round t : ℝ))| + |t - (k : ℝ)| := abs_add_le _ _
        _ = |t - (round t : ℝ)| + |t - (k : ℝ)| := by rw [abs_neg]
    have hhalf : |t - (round t : ℝ)| ≤ 1 / 2 := abs_sub_round t
    unfold distInt
    linarith

private theorem distInt_add_le (s t : ℝ) : distInt (s + t) ≤ distInt s + distInt t := by
  calc distInt (s + t)
      ≤ |(s + t) - ((round s + round t : ℤ) : ℝ)| := distInt_le_abs_sub_int _ _
    _ = |(s - (round s : ℝ)) + (t - (round t : ℝ))| := by push_cast; ring_nf
    _ ≤ |s - (round s : ℝ)| + |t - (round t : ℝ)| := abs_add_le _ _
    _ = distInt s + distInt t := rfl

private theorem distInt_neg (t : ℝ) : distInt (-t) = distInt t := by
  apply le_antisymm
  · calc distInt (-t)
        ≤ |-t - ((-round t : ℤ) : ℝ)| := distInt_le_abs_sub_int _ _
      _ = |-(t - (round t : ℝ))| := by push_cast; ring_nf
      _ = distInt t := abs_neg _
  · calc distInt t
        = distInt (-(-t)) := by rw [neg_neg]
      _ ≤ |-(-t) - ((-round (-t) : ℤ) : ℝ)| := distInt_le_abs_sub_int _ _
      _ = |-((-t) - (round (-t) : ℝ))| := by push_cast; ring_nf
      _ = distInt (-t) := abs_neg _

private theorem distInt_sub_le (s t : ℝ) : distInt (s - t) ≤ distInt s + distInt t := by
  rw [sub_eq_add_neg, ← distInt_neg t]
  exact distInt_add_le s (-t)

private theorem distInt_le_abs (t : ℝ) : distInt t ≤ |t| := by
  simpa using distInt_le_abs_sub_int t 0

private theorem abs_distInt_sub_distInt_le (s t : ℝ) : |distInt s - distInt t| ≤ |s - t| := by
  rw [abs_le]
  constructor
  · have h1 : distInt t ≤ distInt s + distInt (t - s) := by
      simpa [add_sub_cancel] using distInt_add_le s (t - s)
    have h2 : distInt (t - s) ≤ |s - t| := by
      rw [← abs_neg, neg_sub]
      exact distInt_le_abs _
    linarith
  · have h1 : distInt s ≤ distInt t + distInt (s - t) := by
      simpa [add_sub_cancel] using distInt_add_le t (s - t)
    have h2 : distInt (s - t) ≤ |s - t| := distInt_le_abs _
    linarith

private theorem continuous_distInt : Continuous distInt := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  exact lt_of_le_of_lt (abs_distInt_sub_distInt_le y x) hy

private theorem distInt_add_int (t : ℝ) (k : ℤ) : distInt (t + (k : ℝ)) = distInt t := by
  apply le_antisymm
  · calc distInt (t + (k : ℝ))
        ≤ distInt t + distInt (k : ℝ) := distInt_add_le _ _
      _ = distInt t := by rw [distInt_int, add_zero]
  · calc distInt t
        = distInt ((t + (k : ℝ)) + ((-k : ℤ) : ℝ)) := by push_cast; ring_nf
      _ ≤ distInt (t + (k : ℝ)) + distInt ((-k : ℤ) : ℝ) := distInt_add_le _ _
      _ = distInt (t + (k : ℝ)) := by rw [distInt_int, add_zero]

private theorem distInt_int_mul_le (m : ℤ) (t : ℝ) :
    distInt ((m : ℝ) * t) ≤ |(m : ℝ)| * distInt t := by
  calc distInt ((m : ℝ) * t)
      ≤ |(m : ℝ) * t - ((m * round t : ℤ) : ℝ)| := distInt_le_abs_sub_int _ _
    _ = |(m : ℝ) * (t - (round t : ℝ))| := by push_cast; ring_nf
    _ = |(m : ℝ)| * distInt t := abs_mul _ _

private theorem distInt_eq_abs_of_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : distInt x = |x| := by
  apply le_antisymm (distInt_le_abs x)
  by_cases h0 : round x = 0
  · simp [distInt, h0]
  · have h1 : (1 : ℤ) ≤ |round x| := Int.one_le_abs h0
    have h1R : (1 : ℝ) ≤ |(round x : ℝ)| := by
      have : (1 : ℝ) ≤ ((|round x| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa [Int.cast_abs] using this
    have htri : |(round x : ℝ)| ≤ |x| + |x - (round x : ℝ)| := by
      calc |(round x : ℝ)|
          = |x + -(x - (round x : ℝ))| := by ring_nf
        _ ≤ |x| + |-(x - (round x : ℝ))| := abs_add_le _ _
        _ = |x| + |x - (round x : ℝ)| := by rw [abs_neg]
    unfold distInt
    linarith

private theorem distInt_int_mul_of_le_half {m : ℤ} {t : ℝ}
    (h : |(m : ℝ)| * distInt t ≤ 1 / 2) :
    distInt ((m : ℝ) * t) = |(m : ℝ)| * distInt t := by
  have heq : (m : ℝ) * t = (m : ℝ) * (t - (round t : ℝ)) + ((m * round t : ℤ) : ℝ) := by
    push_cast; ring
  rw [heq, distInt_add_int]
  have habs : |(m : ℝ) * (t - (round t : ℝ))| = |(m : ℝ)| * distInt t := abs_mul _ _
  rw [distInt_eq_abs_of_le_half (by rw [habs]; exact h), habs]

private theorem distInt_eq_zero_iff (t : ℝ) : distInt t = 0 ↔ ∃ k : ℤ, t = (k : ℝ) := by
  constructor
  · intro h
    unfold distInt at h
    rw [abs_eq_zero, sub_eq_zero] at h
    exact ⟨round t, h⟩
  · rintro ⟨k, rfl⟩
    exact distInt_int k

private theorem sqDistChange_expand (p p' z : E4) :
    sqDistChange p p' z = ‖p'‖ ^ 2 - ‖p‖ ^ 2 - 2 * ⟪p' - p, z⟫ := by
  unfold sqDistChange
  rw [norm_sub_sq_real p' z, norm_sub_sq_real p z, inner_sub_left]
  ring

private theorem sqDistChange_sub_sqDistChange (p p' z z' : E4) :
    sqDistChange p p' z - sqDistChange p p' z' = 2 * ⟪p' - p, z' - z⟫ := by
  rw [sqDistChange_expand p p' z, sqDistChange_expand p p' z', inner_sub_right]
  ring

private theorem sqDistChange_sub_affine (p p' z z' x : E4) :
    sqDistChange p p' x - sqDistChange z z' x =
      ⟪(2 : ℝ) • ((z' - z) - (p' - p)), x⟫ + ((‖p'‖ ^ 2 - ‖p‖ ^ 2) - (‖z'‖ ^ 2 - ‖z‖ ^ 2)) := by
  simp only [sqDistChange_expand, inner_smul_left, inner_sub_left, conj_trivial]
  ring

private theorem sqDistChange_self (p p' : E4) : sqDistChange p p' p = ‖p' - p‖ ^ 2 := by
  unfold sqDistChange
  simp

/-! ## Euclidean Ball Volumes and Unified Strip / Slab Volume Bounds -/

private theorem volume_real_ball_E4_one_eq :
    volume.real (Metric.ball (0 : E4) 1) = Real.pi ^ 2 / 2 := by
  have hvol := EuclideanSpace.volume_ball (x := (0 : E4)) (r := (1 : ℝ))
  simp only [Measure.real, hvol, Fintype.card_fin]
  have hG : Real.Gamma (((4 : ℕ) : ℝ) / 2 + 1) = 2 := by
    have : ((4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]
    norm_num
  have hsq : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
    have : (4 : ℕ) = 2 * 2 := rfl
    rw [this, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  rw [hG, hsq, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
    one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]

private theorem volume_real_ball_E4_one_ge :
    (9 / 2 : ℝ) ≤ volume.real (Metric.ball (0 : E4) 1) := by
  rw [volume_real_ball_E4_one_eq]
  nlinarith [Real.pi_gt_three]

private theorem volume_ball_E4_center (c : E4) (r : ℝ) :
    volume (Metric.ball c r) = volume (Metric.ball (0 : E4) r) := by
  rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]

/-- Disjoint open balls of radius `r` centered at `pt i` (`i ∈ S`) contained in a finite-volume
set `T` satisfy `S.card * vol(B_r) ≤ vol(T)`. -/
private theorem volume_disjoint_balls_le {ι : Type*} (S : Finset ι) (pt : ι → E4) (r : ℝ)
    (T : Set E4)
    (hpw : Set.PairwiseDisjoint (S : Set ι) fun i => Metric.ball (pt i) r)
    (hsub : (⋃ i ∈ S, Metric.ball (pt i) r) ⊆ T)
    (hT : volume T ≠ ⊤) :
    (S.card : ℝ) * volume.real (Metric.ball (0 : E4) r) ≤ volume.real T := by
  have heq : volume (⋃ i ∈ S, Metric.ball (pt i) r) =
      (S.card : ℝ≥0∞) * volume (Metric.ball (0 : E4) r) := by
    rw [measure_biUnion_finset hpw (fun _ _ => measurableSet_ball)]
    simp [volume_ball_E4_center, nsmul_eq_mul]
  have hmono := ENNReal.toReal_mono hT (le_trans (le_of_eq heq.symm) (measure_mono hsub))
  simpa [Measure.real, ENNReal.toReal_mul] using hmono

/-- Given any nonzero `b : E4`, there is an orthogonal transformation `U : E4 ≃ₗᵢ[ℝ] E4`
sending the unit vector `‖b‖⁻¹ • b` to `stdBasis4 0`. -/
private theorem exists_rotation_to_e0 {b : E4} (hb : b ≠ 0) :
    ∃ U : E4 ≃ₗᵢ[ℝ] E4, U ((‖b‖⁻¹) • b) = stdBasis4 0 := by
  let e : E4 := (‖b‖⁻¹) • b
  have he : ‖e‖ = 1 := by
    simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb)]
  have horth : Orthonormal ℝ (({(0 : Fin 4)} : Set (Fin 4)).domRestrict (fun _ : Fin 4 => e)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := by
      apply Subtype.ext
      have hi : i.1 = 0 := Set.mem_singleton_iff.mp i.2
      have hj : j.1 = 0 := Set.mem_singleton_iff.mp j.2
      rw [hi, hj]
    subst hij
    simp [Set.domRestrict, he]
  obtain ⟨B, hB⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨B.repr, ?_⟩
  have hB0 : B 0 = e := hB 0 (Set.mem_singleton 0)
  change B.repr e = stdBasis4 0
  rw [← hB0, B.repr_self]
  rfl

/-- 1D measure of `{u : distInt u ≤ ω}` on any unit interval `[u₀, u₀ + 1)` is at most `2 ω`. -/
private theorem volume_distInt_le_Ico_one {ω : ℝ} (hω0 : 0 ≤ ω) (u₀ : ℝ) :
    volume ({u : ℝ | distInt u ≤ ω} ∩ Set.Ico u₀ (u₀ + 1)) ≤ ENNReal.ofReal (2 * ω) := by
  let S : Set ℝ := {u : ℝ | distInt u ≤ ω}
  let m : ℤ := Int.floor u₀
  have hm_le : (m : ℝ) ≤ u₀ := Int.floor_le u₀
  have hm_lt : u₀ < (m : ℝ) + 1 := Int.lt_floor_add_one u₀
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_distInt continuous_const).measurableSet
  have hsplit : S ∩ Set.Ico u₀ (u₀ + 1) ⊆
      (S ∩ Set.Ico u₀ ((m : ℝ) + 1)) ∪ (S ∩ Set.Ico ((m : ℝ) + 1) (u₀ + 1)) := by
    intro u ⟨huS, hu1, hu2⟩
    by_cases hlt : u < (m : ℝ) + 1
    · exact Or.inl ⟨huS, hu1, hlt⟩
    · exact Or.inr ⟨huS, not_lt.mp hlt, hu2⟩
  have hshift : volume (S ∩ Set.Ico ((m : ℝ) + 1) (u₀ + 1)) = volume (S ∩ Set.Ico (m : ℝ) u₀) := by
    have hpre : (fun u : ℝ => u + 1) ⁻¹' (S ∩ Set.Ico ((m : ℝ) + 1) (u₀ + 1)) =
        S ∩ Set.Ico (m : ℝ) u₀ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico, S, Set.mem_ofPred_eq]
      have hper : distInt (u + 1) = distInt u := by
        simpa using distInt_add_int u 1
      rw [hper]
      constructor <;> (intro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩)
    rw [← hpre, measure_preimage_add_right]
  have hdisj : Disjoint (S ∩ Set.Ico (m : ℝ) u₀) (S ∩ Set.Ico u₀ ((m : ℝ) + 1)) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    exact not_le.mpr hu1.2.2 hu2.2.1
  have hunion_sub : (S ∩ Set.Ico (m : ℝ) u₀) ∪ (S ∩ Set.Ico u₀ ((m : ℝ) + 1)) ⊆
      Set.Icc (m : ℝ) ((m : ℝ) + ω) ∪ Set.Icc ((m : ℝ) + 1 - ω) ((m : ℝ) + 1) := by
    intro u hu
    have huS : distInt u ≤ ω := hu.elim (fun h => h.1) (fun h => h.1)
    have hu_lo : (m : ℝ) ≤ u := hu.elim (fun h => h.2.1) (fun h => le_trans hm_le h.2.1)
    have hu_hi : u < (m : ℝ) + 1 := hu.elim (fun h => lt_trans h.2.2 hm_lt) (fun h => h.2.2)
    have hdist : |u - (round u : ℝ)| ≤ ω := huS
    rw [abs_le] at hdist
    by_cases hr : round u ≤ m
    · have hrR : (round u : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr
      exact Or.inl ⟨hu_lo, by linarith⟩
    · have hr1 : m + 1 ≤ round u := by omega
      have hr1R : (m : ℝ) + 1 ≤ (round u : ℝ) := by exact_mod_cast hr1
      exact Or.inr ⟨by linarith, hu_hi.le⟩
  calc volume (S ∩ Set.Ico u₀ (u₀ + 1))
      ≤ volume ((S ∩ Set.Ico u₀ ((m : ℝ) + 1)) ∪ (S ∩ Set.Ico ((m : ℝ) + 1) (u₀ + 1))) :=
        measure_mono hsplit
    _ ≤ volume (S ∩ Set.Ico u₀ ((m : ℝ) + 1)) + volume (S ∩ Set.Ico ((m : ℝ) + 1) (u₀ + 1)) :=
        measure_union_le _ _
    _ = volume (S ∩ Set.Ico (m : ℝ) u₀) + volume (S ∩ Set.Ico u₀ ((m : ℝ) + 1)) := by
        rw [hshift, add_comm]
    _ = volume ((S ∩ Set.Ico (m : ℝ) u₀) ∪ (S ∩ Set.Ico u₀ ((m : ℝ) + 1))) := by
        rw [measure_union hdisj (hS_meas.inter measurableSet_Ico)]
    _ ≤ volume (Set.Icc (m : ℝ) ((m : ℝ) + ω) ∪ Set.Icc ((m : ℝ) + 1 - ω) ((m : ℝ) + 1)) :=
        measure_mono hunion_sub
    _ ≤ volume (Set.Icc (m : ℝ) ((m : ℝ) + ω)) + volume (Set.Icc ((m : ℝ) + 1 - ω) ((m : ℝ) + 1)) :=
        measure_union_le _ _
    _ = ENNReal.ofReal ω + ENNReal.ofReal ω := by
        rw [Real.volume_Icc, Real.volume_Icc]
        congr 2 <;> ring
    _ = ENNReal.ofReal (2 * ω) := by
        rw [← ENNReal.ofReal_add hω0 hω0]
        congr 1; ring

/-- 1D measure of `{x : distInt (α x + β) ≤ ω}` on any period interval `[a, a + 1/α)`. -/
private theorem volume_distInt_affine_Ico {α β ω : ℝ}
    (hα : 0 < α) (hω0 : 0 ≤ ω) (a : ℝ) :
    volume ({x : ℝ | distInt (α * x + β) ≤ ω} ∩ Set.Ico a (a + 1 / α)) ≤
      ENNReal.ofReal (2 * ω) * ENNReal.ofReal (1 / α) := by
  let S : Set ℝ := {u : ℝ | distInt u ≤ ω}
  have hpre : {x : ℝ | distInt (α * x + β) ≤ ω} ∩ Set.Ico a (a + 1 / α) =
      (fun x : ℝ => α * x) ⁻¹' ((fun u : ℝ => u + β) ⁻¹' (S ∩ Set.Ico (α * a + β) (α * a + β + 1))) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_preimage, S]
    have hmul : α * (a + 1 / α) = α * a + 1 := by field_simp
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, by nlinarith, ?_⟩
      have : α * x < α * (a + 1 / α) := mul_lt_mul_of_pos_left h3 hα
      linarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, by nlinarith, ?_⟩
      have : α * x < α * (a + 1 / α) := by linarith
      exact lt_of_mul_lt_mul_left this hα.le
  rw [hpre, Real.volume_preimage_mul_left hα.ne', measure_preimage_add_right]
  rw [abs_inv, abs_of_pos hα, ← one_div, mul_comm]
  exact mul_le_mul_left (volume_distInt_le_Ico_one hω0 (α * a + β)) _

private theorem lintegral_biUnion_finset_le_aux {ι : Type*} (s : Finset ι) (t : ι → Set ℝ)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ s, t i, f x ≤ ∑ i ∈ s, ∫⁻ x in t i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact le_trans (lintegral_union_le f (t a) (⋃ i ∈ s, t i)) (add_le_add_right ih _)

/-- Half-line periodic `lintegral` bound for an antitone weight `f : ℝ → ℝ≥0∞`
vanishing on `[R', ∞)`. -/
private theorem lintegral_periodic_Ici_le
    {f : ℝ → ℝ≥0∞} {R' α β ω : ℝ}
    (hα : 0 < α) (hω0 : 0 ≤ ω)
    (hf_anti : ∀ x y : ℝ, 0 ≤ x → x ≤ y → f y ≤ f x)
    (hf_zero : ∀ x : ℝ, R' ≤ x → f x = 0) :
    ∫⁻ x in {x : ℝ | distInt (α * x + β) ≤ ω} ∩ Set.Ici (0 : ℝ), f x ≤
      ENNReal.ofReal (2 * ω) * (f 0 * ENNReal.ofReal (1 / α) + ∫⁻ x in Set.Ici (0 : ℝ), f x) := by
  let A : Set ℝ := {x : ℝ | distInt (α * x + β) ≤ ω}
  let T : ℝ := 1 / α
  have hT : 0 < T := by positivity
  let K : ℕ := Nat.ceil (R' / T) + 1
  have hKT : R' ≤ (K : ℝ) * T := by
    have h1 : R' / T ≤ (Nat.ceil (R' / T) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (R' / T) : ℝ) ≤ (K : ℝ) := by
      push_cast [K]; linarith
    exact (div_le_iff₀ hT).mp (le_trans h1 h2)
  have hA_meas : MeasurableSet A :=
    (isClosed_le (continuous_distInt.comp ((continuous_const.mul continuous_id).add continuous_const))
      continuous_const).measurableSet
  have hstep1 : ∫⁻ x in A ∩ Set.Ici 0, f x = ∫⁻ x in A ∩ Set.Ico 0 ((K : ℝ) * T), f x := by
    have hsplit : A ∩ Set.Ici (0 : ℝ) =
        (A ∩ Set.Ico 0 ((K : ℝ) * T)) ∪ (A ∩ Set.Ici ((K : ℝ) * T)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico, Set.mem_union]
      constructor
      · rintro ⟨hxA, hx0⟩
        by_cases hlt : x < (K : ℝ) * T
        · exact Or.inl ⟨hxA, hx0, hlt⟩
        · exact Or.inr ⟨hxA, not_lt.mp hlt⟩
      · rintro (⟨hxA, hx0, _⟩ | ⟨hxA, hxK⟩)
        · exact ⟨hxA, hx0⟩
        · exact ⟨hxA, le_trans (by positivity) hxK⟩
    have hdisj : Disjoint (A ∩ Set.Ico 0 ((K : ℝ) * T)) (A ∩ Set.Ici ((K : ℝ) * T)) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact not_le.mpr hx1.2.2 hx2.2
    rw [hsplit, lintegral_union (hA_meas.inter measurableSet_Ici) hdisj]
    have htail : ∫⁻ x in A ∩ Set.Ici ((K : ℝ) * T), f x = 0 := by
      refine setLIntegral_eq_zero (hA_meas.inter measurableSet_Ici) ?_
      intro x hx
      exact hf_zero x (le_trans hKT hx.2)
    rw [htail, add_zero]
  have hcover : A ∩ Set.Ico 0 ((K : ℝ) * T) ⊆
      ⋃ k ∈ Finset.range K, A ∩ Set.Ico ((k : ℝ) * T) (((k : ℝ) + 1) * T) := by
    intro x ⟨hxA, hx0, hxK⟩
    rw [Set.mem_iUnion₂]
    let k : ℕ := Nat.floor (x / T)
    have hk_le : (k : ℝ) ≤ x / T := Nat.floor_le (div_nonneg hx0 hT.le)
    have hk_lt : x / T < (k : ℝ) + 1 := Nat.lt_floor_add_one (x / T)
    have hk_mem : k ∈ Finset.range K := by
      rw [Finset.mem_range]
      have : (k : ℝ) < (K : ℝ) := by
        have hdiv : x / T < (K : ℝ) := (div_lt_iff₀ hT).mpr hxK
        linarith
      exact_mod_cast this
    refine ⟨k, hk_mem, hxA, ?_, ?_⟩
    · exact (le_div_iff₀ hT).mp hk_le
    · exact (div_lt_iff₀ hT).mp hk_lt
  have hsum_le : ∫⁻ x in A ∩ Set.Ico 0 ((K : ℝ) * T), f x ≤
      ∑ k ∈ Finset.range K, ENNReal.ofReal (2 * ω) * (f ((k : ℝ) * T) * ENNReal.ofReal T) := by
    calc ∫⁻ x in A ∩ Set.Ico 0 ((K : ℝ) * T), f x
        ≤ ∫⁻ x in ⋃ k ∈ Finset.range K, A ∩ Set.Ico ((k : ℝ) * T) (((k : ℝ) + 1) * T), f x :=
          lintegral_mono_set hcover
      _ ≤ ∑ k ∈ Finset.range K, ∫⁻ x in A ∩ Set.Ico ((k : ℝ) * T) (((k : ℝ) + 1) * T), f x :=
          lintegral_biUnion_finset_le_aux _ _ _
      _ ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal (2 * ω) * (f ((k : ℝ) * T) * ENNReal.ofReal T) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hbound : ∫⁻ x in A ∩ Set.Ico ((k : ℝ) * T) (((k : ℝ) + 1) * T), f x ≤
              ∫⁻ _x in A ∩ Set.Ico ((k : ℝ) * T) (((k : ℝ) + 1) * T), f ((k : ℝ) * T) := by
            refine setLIntegral_mono' (hA_meas.inter measurableSet_Ico) fun x hx => ?_
            exact hf_anti _ _ (by positivity) hx.2.1
          rw [setLIntegral_const] at hbound
          have hvol := volume_distInt_affine_Ico (β := β) hα hω0 ((k : ℝ) * T)
          have heq : (k : ℝ) * T + 1 / α = ((k : ℝ) + 1) * T := by simp [T]; ring
          rw [heq] at hvol
          calc ∫⁻ x in A ∩ Set.Ico ((k : ℝ) * T) (((k : ℝ) + 1) * T), f x
              ≤ f ((k : ℝ) * T) * volume (A ∩ Set.Ico ((k : ℝ) * T) (((k : ℝ) + 1) * T)) := hbound
            _ ≤ f ((k : ℝ) * T) * (ENNReal.ofReal (2 * ω) * ENNReal.ofReal T) :=
                mul_le_mul_right hvol _
            _ = ENNReal.ofReal (2 * ω) * (f ((k : ℝ) * T) * ENNReal.ofReal T) := by ring
  have hsum_split :
      ∑ k ∈ Finset.range K, f ((k : ℝ) * T) * ENNReal.ofReal T =
        f 0 * ENNReal.ofReal T +
          ∑ m ∈ Finset.range (Nat.ceil (R' / T)), f (((m : ℝ) + 1) * T) * ENNReal.ofReal T := by
    simp only [K]
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have htail_le :
      ∑ m ∈ Finset.range (Nat.ceil (R' / T)), f (((m : ℝ) + 1) * T) * ENNReal.ofReal T ≤
        ∫⁻ x in Set.Ici (0 : ℝ), f x := by
    have hterm : ∀ m : ℕ,
        f (((m : ℝ) + 1) * T) * ENNReal.ofReal T ≤
          ∫⁻ x in Set.Ico ((m : ℝ) * T) (((m : ℝ) + 1) * T), f x := by
      intro m
      have hvol : volume (Set.Ico ((m : ℝ) * T) (((m : ℝ) + 1) * T)) = ENNReal.ofReal T := by
        rw [Real.volume_Ico]
        congr 1; ring
      rw [← hvol, ← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_Ico fun x hx => ?_
      exact hf_anti x (((m : ℝ) + 1) * T) (le_trans (by positivity) hx.1) hx.2.le
    have hpw : Set.PairwiseDisjoint (Finset.range (Nat.ceil (R' / T)) : Set ℕ)
        (fun m => Set.Ico ((m : ℝ) * T) (((m : ℝ) + 1) * T)) := by
      intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
        nlinarith [hx1.2, hx2.1]
      · have hle : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hgt
        nlinarith [hx2.2, hx1.1]
    have hsub : (⋃ m ∈ Finset.range (Nat.ceil (R' / T)),
        Set.Ico ((m : ℝ) * T) (((m : ℝ) + 1) * T)) ⊆ Set.Ici (0 : ℝ) := by
      intro x hx
      rw [Set.mem_iUnion₂] at hx
      obtain ⟨m, _, hx1, _⟩ := hx
      exact le_trans (by positivity) hx1
    calc ∑ m ∈ Finset.range (Nat.ceil (R' / T)), f (((m : ℝ) + 1) * T) * ENNReal.ofReal T
        ≤ ∑ m ∈ Finset.range (Nat.ceil (R' / T)),
            ∫⁻ x in Set.Ico ((m : ℝ) * T) (((m : ℝ) + 1) * T), f x :=
          Finset.sum_le_sum fun m _ => hterm m
      _ = ∫⁻ x in ⋃ m ∈ Finset.range (Nat.ceil (R' / T)),
            Set.Ico ((m : ℝ) * T) (((m : ℝ) + 1) * T), f x := by
          rw [lintegral_biUnion_finset hpw (fun _ _ => measurableSet_Ico)]
      _ ≤ ∫⁻ x in Set.Ici (0 : ℝ), f x := lintegral_mono_set hsub
  rw [hstep1]
  calc ∫⁻ x in A ∩ Set.Ico 0 ((K : ℝ) * T), f x
      ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal (2 * ω) * (f ((k : ℝ) * T) * ENNReal.ofReal T) :=
        hsum_le
    _ = ENNReal.ofReal (2 * ω) * ∑ k ∈ Finset.range K, f ((k : ℝ) * T) * ENNReal.ofReal T := by
        rw [Finset.mul_sum]
    _ = ENNReal.ofReal (2 * ω) *
          (f 0 * ENNReal.ofReal T +
            ∑ m ∈ Finset.range (Nat.ceil (R' / T)), f (((m : ℝ) + 1) * T) * ENNReal.ofReal T) := by
        rw [hsum_split]
    _ ≤ ENNReal.ofReal (2 * ω) * (f 0 * ENNReal.ofReal T + ∫⁻ x in Set.Ici (0 : ℝ), f x) :=
        mul_le_mul_right (add_le_add_right htail_le _) _

/-- Whole-line periodic `lintegral` bound for an even, antitone-on-`[0,∞)` weight `f : ℝ → ℝ≥0∞`
vanishing outside `(-R', R')`. -/
private theorem lintegral_periodic_le
    {f : ℝ → ℝ≥0∞} {R' α β ω : ℝ}
    (hα : 0 < α) (hω0 : 0 ≤ ω)
    (hf_even : ∀ x : ℝ, f (-x) = f x)
    (hf_anti : ∀ x y : ℝ, 0 ≤ x → x ≤ y → f y ≤ f x)
    (hf_zero : ∀ x : ℝ, R' ≤ x → f x = 0) :
    ∫⁻ x in {x : ℝ | distInt (α * x + β) ≤ ω}, f x ≤
      ENNReal.ofReal (2 * ω) * (2 * f 0 * ENNReal.ofReal (1 / α) + ∫⁻ x, f x) := by
  let A : Set ℝ := {x : ℝ | distInt (α * x + β) ≤ ω}
  let A' : Set ℝ := {x : ℝ | distInt (α * x - β) ≤ ω}
  have hpos : ∫⁻ x in A ∩ Set.Ici (0 : ℝ), f x ≤
      ENNReal.ofReal (2 * ω) * (f 0 * ENNReal.ofReal (1 / α) + ∫⁻ x in Set.Ici (0 : ℝ), f x) :=
    lintegral_periodic_Ici_le (f := f) (β := β) hα hω0 hf_anti hf_zero
  have hneg_pos := lintegral_periodic_Ici_le (f := f) (β := -β) hα hω0 hf_anti hf_zero
  have hA_neg : (fun x : ℝ => -x) ⁻¹' (A ∩ Set.Iic (0 : ℝ)) = A' ∩ Set.Ici (0 : ℝ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici, A, A',
      Set.mem_ofPred_eq, neg_nonpos]
    have hdist : distInt (α * -x + β) = distInt (α * x - β) := by
      have : α * -x + β = -(α * x - β) := by ring
      rw [this, distInt_neg]
    rw [hdist]
  have hneg_eq : ∫⁻ x in A ∩ Set.Iic (0 : ℝ), f x = ∫⁻ x in A' ∩ Set.Ici (0 : ℝ), f x := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have h1 := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding f
      (A ∩ Set.Iic (0 : ℝ))
    rw [hA_neg] at h1
    rw [← h1]
    exact setLIntegral_congr_fun
      (((isClosed_le (continuous_distInt.comp ((continuous_const.mul continuous_id).sub continuous_const))
        continuous_const).measurableSet).inter measurableSet_Ici)
      (fun x _ => hf_even x)
  have hneg : ∫⁻ x in A ∩ Set.Iic (0 : ℝ), f x ≤
      ENNReal.ofReal (2 * ω) * (f 0 * ENNReal.ofReal (1 / α) + ∫⁻ x in Set.Iic (0 : ℝ), f x) := by
    rw [hneg_eq]
    have hIci_eq : ∫⁻ x in Set.Ici (0 : ℝ), f x = ∫⁻ x in Set.Iic (0 : ℝ), f x := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have h1 := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding f
        (Set.Iic (0 : ℝ))
      have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by
        ext x; simp
      rw [hpre] at h1
      rw [← h1]
      exact setLIntegral_congr_fun measurableSet_Ici (fun x _ => (hf_even x).symm)
    rw [← hIci_eq]
    simpa [A', sub_eq_add_neg] using hneg_pos
  have hcover : A ⊆ (A ∩ Set.Ici (0 : ℝ)) ∪ (A ∩ Set.Iic (0 : ℝ)) := by
    intro x hx
    rcases le_total 0 x with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have hsplit_all :
      (∫⁻ x in Set.Ici (0 : ℝ), f x) + (∫⁻ x in Set.Iic (0 : ℝ), f x) = ∫⁻ x, f x := by
    have hIic : ∫⁻ x in Set.Iic (0 : ℝ), f x = ∫⁻ x in Set.Iio (0 : ℝ), f x := by
      rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    rw [hIic, add_comm]
    have hunion : Set.Iio (0 : ℝ) ∪ Set.Ici (0 : ℝ) = Set.univ := Set.Iio_union_Ici
    rw [← lintegral_union measurableSet_Ici (Set.Iio_disjoint_Ici le_rfl), hunion, setLIntegral_univ]
  calc ∫⁻ x in A, f x
      ≤ ∫⁻ x in (A ∩ Set.Ici (0 : ℝ)) ∪ (A ∩ Set.Iic (0 : ℝ)), f x := lintegral_mono_set hcover
    _ ≤ (∫⁻ x in A ∩ Set.Ici (0 : ℝ), f x) + (∫⁻ x in A ∩ Set.Iic (0 : ℝ), f x) :=
        lintegral_union_le f _ _
    _ ≤ ENNReal.ofReal (2 * ω) * (f 0 * ENNReal.ofReal (1 / α) + ∫⁻ x in Set.Ici (0 : ℝ), f x) +
        ENNReal.ofReal (2 * ω) * (f 0 * ENNReal.ofReal (1 / α) + ∫⁻ x in Set.Iic (0 : ℝ), f x) :=
        add_le_add hpos hneg
    _ = ENNReal.ofReal (2 * ω) *
          (2 * f 0 * ENNReal.ofReal (1 / α) +
            ((∫⁻ x in Set.Ici (0 : ℝ), f x) + (∫⁻ x in Set.Iic (0 : ℝ), f x))) := by ring
    _ = ENNReal.ofReal (2 * ω) * (2 * f 0 * ENNReal.ofReal (1 / α) + ∫⁻ x, f x) := by
        rw [hsplit_all]

/-- Coordinate-0 slice disintegration of `Metric.ball (0 : E4) R'` in `E4`. -/
private theorem volume_ball_e0_slice {R' : ℝ} (hR' : 0 < R') {A : Set ℝ} (hA : MeasurableSet A) :
    volume ({x : E4 | x ∈ Metric.ball (0 : E4) R' ∧ x 0 ∈ A}) =
      ∫⁻ t in A, volume {y : Fin 3 → ℝ | t ^ 2 + ∑ i : Fin 3, (y i) ^ 2 < R' ^ 2} := by
  let e1 : E4 ≃ᵐ (Fin 4 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm
  let e2 : (Fin 4 → ℝ) ≃ᵐ ℝ × (Fin 3 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  let Φ : E4 ≃ᵐ ℝ × (Fin 3 → ℝ) := e1.trans e2
  have hmp1 : MeasurePreserving e1 volume volume := (PiLp.volume_preserving_toLp (Fin 4)).symm
  have hmp2 : MeasurePreserving e2 volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have hmp : MeasurePreserving Φ volume (volume.prod volume) := hmp2.comp hmp1
  let B : Set (ℝ × (Fin 3 → ℝ)) :=
    {p | p.1 ^ 2 + ∑ i : Fin 3, (p.2 i) ^ 2 < R' ^ 2}
  let S : Set (ℝ × (Fin 3 → ℝ)) := (A ×ˢ Set.univ) ∩ B
  have hB_meas : MeasurableSet B := by
    refine measurableSet_lt ?_ measurable_const
    refine (measurable_fst.pow_const 2).add ?_
    exact Finset.measurable_sum Finset.univ fun i _ =>
      ((measurable_pi_apply i).comp measurable_snd).pow_const 2
  have hS_meas : MeasurableSet S := (hA.prod MeasurableSet.univ).inter hB_meas
  have hpre : Φ ⁻¹' S = {x : E4 | x ∈ Metric.ball (0 : E4) R' ∧ x 0 ∈ A} := by
    ext x
    simp only [Set.mem_preimage, S, B, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    have hnorm : ‖x‖ ^ 2 = (Φ x).1 ^ 2 + ∑ i : Fin 3, ((Φ x).2 i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [Φ, e1, e2, Fin.tail, Real.norm_eq_abs, sq_abs]
    have h0 : (Φ x).1 = x 0 := rfl
    rw [h0] at hnorm ⊢
    constructor
    · rintro ⟨hxA, hlt⟩
      refine ⟨?_, hxA⟩
      have hsq : ‖x‖ ^ 2 < R' ^ 2 := by linarith
      nlinarith [norm_nonneg x]
    · rintro ⟨hlt, hxA⟩
      refine ⟨hxA, ?_⟩
      have hsq : ‖x‖ ^ 2 < R' ^ 2 := by nlinarith [norm_nonneg x]
      linarith
  rw [← hpre, hmp.measure_preimage hS_meas.nullMeasurableSet, Measure.prod_apply hS_meas]
  have hfun : (fun t : ℝ => volume (Prod.mk t ⁻¹' S)) =
      Set.indicator A (fun t : ℝ => volume {y : Fin 3 → ℝ | t ^ 2 + ∑ i : Fin 3, (y i) ^ 2 < R' ^ 2}) := by
    funext t
    by_cases ht : t ∈ A
    · simp only [Set.indicator_of_mem ht]
      congr 1
      ext y
      simp [S, B, ht]
    · simp only [Set.indicator_of_notMem ht]
      have hemp : Prod.mk t ⁻¹' S = ∅ := by
        ext y
        simp [S, ht]
      rw [hemp, measure_empty]
  rw [hfun, lintegral_indicator hA]

/-- Unified 4D strip volume bound inside any ball `Metric.ball c R'`. -/
private theorem volume_ball_strip_le
    {c b : E4} {R' β ω : ℝ} (hb : b ≠ 0) (hR' : 0 < R') (hω0 : 0 ≤ ω) :
    volume.real {t ∈ Metric.ball c R' | distInt (⟪b, t⟫ + β) ≤ ω} ≤
      2 * ω * volume.real (Metric.ball (0 : E4) R') + 32 * ω / ‖b‖ * R' ^ 3 := by
  obtain ⟨U, hU⟩ := exists_rotation_to_e0 hb
  let α : ℝ := ‖b‖
  have hα : 0 < α := norm_pos_iff.mpr hb
  let β' : ℝ := ⟪b, c⟫ + β
  let A : Set ℝ := {x : ℝ | distInt (α * x + β') ≤ ω}
  have hA_meas : MeasurableSet A :=
    (isClosed_le (continuous_distInt.comp ((continuous_const.mul continuous_id).add continuous_const))
      continuous_const).measurableSet
  let T0 : Set E4 := {t ∈ Metric.ball c R' | distInt (⟪b, t⟫ + β) ≤ ω}
  let T1 : Set E4 := {x : E4 | x ∈ Metric.ball (0 : E4) R' ∧ x 0 ∈ A}
  have hpre : (fun t : E4 => U (t - c)) ⁻¹' T1 = T0 := by
    ext t
    simp only [Set.mem_preimage, T1, T0, A, Set.mem_ofPred_eq, Metric.mem_ball,
      dist_eq_norm, sub_zero, U.norm_map]
    have hinner : α * (U (t - c)) 0 = ⟪b, t - c⟫ := by
      have he : b = α • ((‖b‖⁻¹) • b) := by
        rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
      conv_rhs => rw [he]
      rw [inner_smul_left, conj_trivial, ← U.inner_map_map, hU]
      congr 1
      change (U (t - c)) 0 = ⟪stdBasis4 0, U (t - c)⟫
      simp [stdBasis4, EuclideanSpace.inner_single_left]
    have hadd : α * (U (t - c)) 0 + β' = ⟪b, t⟫ + β := by
      rw [hinner, inner_sub_right]
      simp only [β']
      ring
    rw [hadd]
  have hmp_sub : MeasurePreserving (fun t : E4 => t - c) volume volume :=
    measurePreserving_sub_right volume c
  have hmp_U : MeasurePreserving U volume volume := U.measurePreserving
  have hmp : MeasurePreserving (fun t : E4 => U (t - c)) volume volume := hmp_U.comp hmp_sub
  have hT1_meas : MeasurableSet T1 :=
    measurableSet_ball.inter (hA_meas.preimage (EuclideanSpace.proj (0 : Fin 4)).continuous.measurable)
  have hvol_eq : volume T0 = volume T1 := by
    rw [← hpre, hmp.measure_preimage hT1_meas.nullMeasurableSet]
  let f : ℝ → ℝ≥0∞ := fun t => volume {y : Fin 3 → ℝ | t ^ 2 + ∑ i : Fin 3, (y i) ^ 2 < R' ^ 2}
  have hvol_T1 : volume T1 = ∫⁻ t in A, f t := volume_ball_e0_slice hR' hA_meas
  have hvol_ball : volume (Metric.ball (0 : E4) R') = ∫⁻ t, f t := by
    have h := volume_ball_e0_slice hR' MeasurableSet.univ
    simp only [Set.mem_univ, and_true, setLIntegral_univ] at h
    exact h
  have hf_even : ∀ x : ℝ, f (-x) = f x := fun x => by simp [f]
  have hf_anti : ∀ x y : ℝ, 0 ≤ x → x ≤ y → f y ≤ f x := by
    intro x y hx hxy
    refine measure_mono fun v hv => ?_
    simp only [Set.mem_ofPred_eq] at hv ⊢
    nlinarith
  have hf_zero : ∀ x : ℝ, R' ≤ x → f x = 0 := by
    intro x hx
    have hemp : {y : Fin 3 → ℝ | x ^ 2 + ∑ i : Fin 3, (y i) ^ 2 < R' ^ 2} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hsum : 0 ≤ ∑ i : Fin 3, (y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    simp [f, hemp]
  have hf0 : f 0 ≤ ENNReal.ofReal (8 * R' ^ 3) := by
    have hsub : {y : Fin 3 → ℝ | (0 : ℝ) ^ 2 + ∑ i : Fin 3, (y i) ^ 2 < R' ^ 2} ⊆
        Set.univ.pi (fun _ : Fin 3 => Set.Icc (-R') R') := by
      intro y hy i _
      simp only [Set.mem_ofPred_eq, zero_pow two_ne_zero, zero_add] at hy
      have hi : (y i) ^ 2 ≤ ∑ j : Fin 3, (y j) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin 3 => (y j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hsq : (y i) ^ 2 < R' ^ 2 := lt_of_le_of_lt hi hy
      rw [Set.mem_Icc]
      constructor <;> nlinarith
    calc f 0
        ≤ volume (Set.univ.pi (fun _ : Fin 3 => Set.Icc (-R') R')) := measure_mono hsub
      _ = ∏ _i : Fin 3, volume (Set.Icc (-R') R') := MeasureTheory.volume_pi_pi _
      _ = ENNReal.ofReal (2 * R') ^ 3 := by
          simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 2; ring
      _ = ENNReal.ofReal (8 * R' ^ 3) := by
          rw [← ENNReal.ofReal_pow (by positivity)]
          congr 1; ring
  have hmain := lintegral_periodic_le (f := f) (β := β') hα hω0 hf_even hf_anti hf_zero
  have hbound_enn : volume T0 ≤
      ENNReal.ofReal (2 * ω) * volume (Metric.ball (0 : E4) R') +
        ENNReal.ofReal (32 * ω / α * R' ^ 3) := by
    rw [hvol_eq, hvol_T1, hvol_ball]
    calc ∫⁻ x in A, f x
        ≤ ENNReal.ofReal (2 * ω) * (2 * f 0 * ENNReal.ofReal (1 / α) + ∫⁻ x, f x) := hmain
      _ = (ENNReal.ofReal (2 * ω) * ∫⁻ x, f x) +
            ENNReal.ofReal (2 * ω) * (2 * f 0 * ENNReal.ofReal (1 / α)) := by ring
      _ ≤ (ENNReal.ofReal (2 * ω) * ∫⁻ x, f x) +
            ENNReal.ofReal (2 * ω) * (2 * ENNReal.ofReal (8 * R' ^ 3) * ENNReal.ofReal (1 / α)) := by
          gcongr
      _ = (ENNReal.ofReal (2 * ω) * ∫⁻ x, f x) + ENNReal.ofReal (32 * ω / α * R' ^ 3) := by
          congr 1
          have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hb_fin : volume (Metric.ball (0 : E4) R') ≠ ⊤ := measure_ball_lt_top.ne
  have hfin : ENNReal.ofReal (2 * ω) * volume (Metric.ball (0 : E4) R') +
      ENNReal.ofReal (32 * ω / α * R' ^ 3) ≠ ⊤ := by finiteness
  have hreal := ENNReal.toReal_mono hfin hbound_enn
  rw [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hreal
  exact hreal

/-- 4D hyperplane slab volume bound inside `Metric.ball c R'`. -/
private theorem volume_ball_slab_le
    {c e : E4} {R' δ : ℝ} (he : ‖e‖ = 1) (hR' : 0 < R') (hδ : 0 ≤ δ) :
    volume.real {t ∈ Metric.ball c R' | |⟪e, t⟫| ≤ δ} ≤ 16 * δ * R' ^ 3 := by
  have he0 : e ≠ 0 := by
    intro h; rw [h, norm_zero] at he; norm_num at he
  obtain ⟨U, hU⟩ := exists_rotation_to_e0 he0
  have hUe : U e = stdBasis4 0 := by simpa [he] using hU
  let β' : ℝ := ⟪e, c⟫
  let A : Set ℝ := Set.Icc (-β' - δ) (-β' + δ)
  let T0 : Set E4 := {t ∈ Metric.ball c R' | |⟪e, t⟫| ≤ δ}
  let T1 : Set E4 := {x : E4 | x ∈ Metric.ball (0 : E4) R' ∧ x 0 ∈ A}
  have hpre : (fun t : E4 => U (t - c)) ⁻¹' T1 = T0 := by
    ext t
    simp only [Set.mem_preimage, T1, T0, A, Set.mem_ofPred_eq, Set.mem_Icc,
      Metric.mem_ball, dist_eq_norm, sub_zero, U.norm_map]
    have hinner : (U (t - c)) 0 = ⟪e, t - c⟫ := by
      rw [← U.inner_map_map, hUe]
      change (U (t - c)) 0 = ⟪stdBasis4 0, U (t - c)⟫
      simp [stdBasis4, EuclideanSpace.inner_single_left]
    have hadd : (U (t - c)) 0 + β' = ⟪e, t⟫ := by
      rw [hinner, inner_sub_right]; simp only [β']; ring
    constructor
    · rintro ⟨hb, hlo, hhi⟩
      refine ⟨hb, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rintro ⟨hb, habs⟩
      rw [abs_le] at habs
      exact ⟨hb, by linarith, by linarith⟩
  have hmp : MeasurePreserving (fun t : E4 => U (t - c)) volume volume :=
    U.measurePreserving.comp (measurePreserving_sub_right volume c)
  have hT1_meas : MeasurableSet T1 :=
    measurableSet_ball.inter
      (measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 4)).continuous.measurable)
  have hvol_eq : volume T0 = volume T1 := by
    rw [← hpre, hmp.measure_preimage hT1_meas.nullMeasurableSet]
  have hvol_T1 : volume T1 =
      ∫⁻ t in A, volume {y : Fin 3 → ℝ | t ^ 2 + ∑ i : Fin 3, (y i) ^ 2 < R' ^ 2} :=
    volume_ball_e0_slice hR' measurableSet_Icc
  have hslice_le : ∀ t : ℝ,
      volume {y : Fin 3 → ℝ | t ^ 2 + ∑ i : Fin 3, (y i) ^ 2 < R' ^ 2} ≤
        ENNReal.ofReal (8 * R' ^ 3) := by
    intro t
    have hsub : {y : Fin 3 → ℝ | t ^ 2 + ∑ i : Fin 3, (y i) ^ 2 < R' ^ 2} ⊆
        Set.univ.pi (fun _ : Fin 3 => Set.Icc (-R') R') := by
      intro y hy i _
      simp only [Set.mem_ofPred_eq] at hy
      have hi : (y i) ^ 2 ≤ ∑ j : Fin 3, (y j) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin 3 => (y j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hsq : (y i) ^ 2 < R' ^ 2 := by nlinarith [sq_nonneg t]
      rw [Set.mem_Icc]
      constructor <;> nlinarith
    calc volume {y : Fin 3 → ℝ | t ^ 2 + ∑ i : Fin 3, (y i) ^ 2 < R' ^ 2}
        ≤ volume (Set.univ.pi (fun _ : Fin 3 => Set.Icc (-R') R')) := measure_mono hsub
      _ = ENNReal.ofReal (2 * R') ^ 3 := by
          rw [MeasureTheory.volume_pi_pi]
          simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 2; ring
      _ = ENNReal.ofReal (8 * R' ^ 3) := by
          rw [← ENNReal.ofReal_pow (by positivity)]
          congr 1; ring
  have hbound : volume T0 ≤ ENNReal.ofReal (16 * δ * R' ^ 3) := by
    rw [hvol_eq, hvol_T1]
    calc ∫⁻ t in A, volume {y : Fin 3 → ℝ | t ^ 2 + ∑ i : Fin 3, (y i) ^ 2 < R' ^ 2}
        ≤ ∫⁻ _t in A, ENNReal.ofReal (8 * R' ^ 3) :=
          setLIntegral_mono' measurableSet_Icc fun t _ => hslice_le t
      _ = ENNReal.ofReal (8 * R' ^ 3) * volume A := setLIntegral_const _ _
      _ = ENNReal.ofReal (8 * R' ^ 3) * ENNReal.ofReal (2 * δ) := by
          simp only [A, Real.volume_Icc]
          congr 2; ring
      _ = ENNReal.ofReal (16 * δ * R' ^ 3) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  exact hreal

/-! ## Step 1: Almost-Everywhere Containment of Differences in `VPos μ` -/

private theorem ae_diff_mem_VPos (μ : Measure CountingConfig) :
    ∀ᵐ X ∂μ, ∀ x y : E4, X.mult x ≠ 0 → X.mult y ≠ 0 → x - y ∈ VPos μ := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E4
  have : Countable D := hD_count.to_subtype
  let E : D → ℕ → ℕ → Set CountingConfig := fun d n M =>
    {X : CountingConfig | ∃ x y : E4,
      X.mult x ≠ 0 ∧ X.mult y ≠ 0 ∧ ‖x‖ < (M : ℝ) ∧ ‖y‖ < (M : ℝ) ∧
        ‖(x - y) - d.1‖ < 1 / ((n : ℝ) + 1)}
  let GoodPair : Set (D × ℕ) := {p | ∀ M : ℕ, μ (E p.1 p.2 M) = 0}
  have : Countable GoodPair := inferInstance
  have hsub : {X : CountingConfig | ¬ ∀ x y : E4, X.mult x ≠ 0 → X.mult y ≠ 0 → x - y ∈ VPos μ} ⊆
      ⋃ p : GoodPair, ⋃ M : ℕ, E p.1.1 p.1.2 M := by
    intro X hX
    push Not at hX
    obtain ⟨x, y, hx, hy, hnot⟩ := hX
    have hnot0 : x - y ∉ {u : E4 | ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
        0 < μ {X : CountingConfig | ∃ x' y' : E4,
          X.mult x' ≠ 0 ∧ X.mult y' ≠ 0 ∧ ‖x'‖ < M ∧ ‖y'‖ < M ∧ ‖(x' - y') - u‖ < ε}} :=
      fun h => hnot (Or.inr h)
    simp only [Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_lt, nonpos_iff_eq_zero] at hnot0
    obtain ⟨ε, hε, hzero⟩ := hnot0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by linarith)
    have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨d, hdu, hdD⟩ := Metric.dense_iff.mp hD_dense (x - y) (1 / ((n : ℝ) + 1)) hr
    rw [Metric.mem_ball, dist_eq_norm] at hdu
    have hgood : (⟨d, hdD⟩, n) ∈ GoodPair := by
      intro M
      rcases eq_or_ne M 0 with rfl | hM0
      · have hemp : E ⟨d, hdD⟩ n 0 = ∅ := by
          ext Z
          simp only [E, Set.mem_ofPred_eq, Nat.cast_zero, Set.mem_empty_iff_false, iff_false]
          rintro ⟨x', _, _, _, hx', _, _⟩
          linarith [norm_nonneg x']
        rw [hemp, measure_empty]
      · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
        refine measure_mono_null ?_ (hzero (M : ℝ) hMpos)
        rintro Z ⟨x', y', hx', hy', hnx', hny', hdiff⟩
        refine ⟨x', y', hx', hy', hnx', hny', ?_⟩
        have htri : ‖(x' - y') - (x - y)‖ ≤ ‖(x' - y') - d‖ + ‖d - (x - y)‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le ((x' - y') - d) (d - (x - y))
        linarith
    obtain ⟨M, hM⟩ := exists_nat_gt (max ‖x‖ ‖y‖)
    rw [Set.mem_iUnion]
    refine ⟨⟨(⟨d, hdD⟩, n), hgood⟩, ?_⟩
    rw [Set.mem_iUnion]
    refine ⟨M, x, y, hx, hy, lt_of_le_of_lt (le_max_left _ _) hM,
      lt_of_le_of_lt (le_max_right _ _) hM, ?_⟩
    rw [← norm_neg, neg_sub]
    exact hdu
  rw [ae_iff]
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun p => measure_iUnion_null fun M => p.2 M

/-! ## Step 2: Witnessing-Window Positive Probability Transfer -/

/-- Continuous compactly supported radial bump function on `E4`: `0 ≤ f ≤ 1`,
`= 1` on `B(z₀, δ/2)`, and `= 0` outside `B(z₀, δ)`. -/
private noncomputable def bumpFn (z₀ : E4) (δ : ℝ) (x : E4) : ℝ :=
  max 0 (min 1 (2 - 2 * ‖x - z₀‖ / δ))

private theorem bumpFn_nonneg (z₀ : E4) (δ : ℝ) (x : E4) : 0 ≤ bumpFn z₀ δ x :=
  le_max_left _ _

private theorem bumpFn_eq_one_of_lt {z₀ x : E4} {δ : ℝ} (hδ : 0 < δ) (hx : ‖x - z₀‖ < δ / 2) :
    bumpFn z₀ δ x = 1 := by
  unfold bumpFn
  have h1 : 1 ≤ 2 - 2 * ‖x - z₀‖ / δ := by
    have : 2 * ‖x - z₀‖ / δ < 1 := (div_lt_one hδ).mpr (by linarith)
    linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private theorem bumpFn_eq_zero_of_ge {z₀ x : E4} {δ : ℝ} (hδ : 0 < δ) (hx : δ ≤ ‖x - z₀‖) :
    bumpFn z₀ δ x = 0 := by
  unfold bumpFn
  have h1 : 2 - 2 * ‖x - z₀‖ / δ ≤ 0 := by
    have : 2 ≤ 2 * ‖x - z₀‖ / δ := (le_div_iff₀ hδ).mpr (by linarith)
    linarith
  rw [min_eq_right (by linarith), max_eq_left h1]

private noncomputable def bumpCcE4 (z₀ : E4) {δ : ℝ} (hδ : 0 < δ) : CcE4 :=
  ⟨bumpFn z₀ δ,
    continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_const.mul (continuous_id.sub continuous_const).norm).div_const δ))),
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ δ) fun x hx => by
      rw [Function.mem_support] at hx
      rw [Metric.mem_closedBall, dist_eq_norm]
      by_contra hgt
      push Not at hgt
      exact hx (bumpFn_eq_zero_of_ge hδ hgt.le)⟩

/-- Positive-probability witnessing window transfer from `μ` to `uniformBallMeasure (R (φ k))`. -/
private theorem exists_witness_window
    {Y : ℕ → List E4} {R : ℕ → ℝ} {a : ℝ} {φ : ℕ → ℕ}
    {μ : Measure CountingConfig} {q : ℝ}
    (h1 : SatisfiesHyp1 Y R)
    (hlim : CompetitiveVagueLimit Y R a φ μ q)
    {u : E4} (hu : u ∈ VPos μ) (hu0 : u ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ M c : ℝ, 0 < M ∧ 0 < c ∧
      ∀ᶠ k in atTop,
        ENNReal.ofReal c ≤
          uniformBallMeasure (R (φ k))
            {w : E4 | ∃ i i' : Fin (Y (φ k)).length,
              ‖(Y (φ k))[i] - w‖ < M ∧ ‖(Y (φ k))[i'] - w‖ < M ∧
              ‖((Y (φ k))[i'] - (Y (φ k))[i]) - u‖ < ε} := by
  have hu' : ∀ ε' : ℝ, 0 < ε' → ∃ M : ℝ, 0 < M ∧
      0 < μ {X : CountingConfig | ∃ x y : E4,
        X.mult x ≠ 0 ∧ X.mult y ≠ 0 ∧ ‖x‖ < M ∧ ‖y‖ < M ∧ ‖(x - y) - u‖ < ε'} := by
    rcases hu with rfl | h
    · exact absurd rfl hu0
    · exact h
  obtain ⟨M, hM, hμpos⟩ := hu' ε hε
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E4
  have : Countable D := hD_count.to_subtype
  let Valid : Set (D × D × ℕ) :=
    {t | ‖t.1.1‖ + 1 / ((t.2.2 : ℝ) + 1) < M ∧
      ‖t.2.1.1‖ + 1 / ((t.2.2 : ℝ) + 1) < M ∧
      ‖(t.1.1 - t.2.1.1) - u‖ + 2 * (1 / ((t.2.2 : ℝ) + 1)) < ε}
  have : Countable Valid := inferInstance
  let A : Valid → Set CountingConfig := fun t =>
    {X : CountingConfig |
      (∃ x : E4, X.mult x ≠ 0 ∧ ‖x - t.1.1.1‖ < (1 / ((t.1.2.2 : ℝ) + 1)) / 2) ∧
      (∃ y : E4, X.mult y ≠ 0 ∧ ‖y - t.1.2.1.1‖ < (1 / ((t.1.2.2 : ℝ) + 1)) / 2)}
  have hcover : {X : CountingConfig | ∃ x y : E4,
      X.mult x ≠ 0 ∧ X.mult y ≠ 0 ∧ ‖x‖ < M ∧ ‖y‖ < M ∧ ‖(x - y) - u‖ < ε} ⊆
      ⋃ t : Valid, A t := by
    rintro X ⟨x, y, hx, hy, hnx, hny, hdiff⟩
    let η : ℝ := min (M - ‖x‖) (min (M - ‖y‖) (ε - ‖(x - y) - u‖))
    have hη : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < η / 4 by linarith)
    let δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    obtain ⟨x₀, hxx₀, hx₀D⟩ := Metric.dense_iff.mp hD_dense x (δ / 2) (by linarith)
    obtain ⟨y₀, hyy₀, hy₀D⟩ := Metric.dense_iff.mp hD_dense y (δ / 2) (by linarith)
    rw [Metric.mem_ball, dist_eq_norm] at hxx₀ hyy₀
    have ht_valid : (⟨x₀, hx₀D⟩, ⟨y₀, hy₀D⟩, n) ∈ Valid := by
      refine ⟨?_, ?_, ?_⟩
      · have h1 : ‖x₀‖ ≤ ‖x‖ + ‖x₀ - x‖ := by
          simpa [add_sub_cancel] using norm_add_le x (x₀ - x)
        have h2 : η ≤ M - ‖x‖ := min_le_left _ _
        linarith
      · have h1 : ‖y₀‖ ≤ ‖y‖ + ‖y₀ - y‖ := by
          simpa [add_sub_cancel] using norm_add_le y (y₀ - y)
        have h2 : η ≤ M - ‖y‖ := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith
      · have h1 : ‖(x₀ - y₀) - u‖ ≤ ‖(x - y) - u‖ + ‖x₀ - x‖ + ‖y₀ - y‖ := by
          have heq : (x₀ - y₀) - u = ((x - y) - u) + (x₀ - x) - (y₀ - y) := by abel
          rw [heq]
          calc ‖((x - y) - u) + (x₀ - x) - (y₀ - y)‖
              ≤ ‖((x - y) - u) + (x₀ - x)‖ + ‖y₀ - y‖ := norm_sub_le _ _
            _ ≤ ‖(x - y) - u‖ + ‖x₀ - x‖ + ‖y₀ - y‖ := by gcongr; exact norm_add_le _ _
        have h2 : η ≤ ε - ‖(x - y) - u‖ := le_trans (min_le_right _ _) (min_le_right _ _)
        linarith
    rw [Set.mem_iUnion]
    refine ⟨⟨(⟨x₀, hx₀D⟩, ⟨y₀, hy₀D⟩, n), ht_valid⟩, ⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩⟩
    · rw [← norm_neg, neg_sub]; exact hxx₀
    · rw [← norm_neg, neg_sub]; exact hyy₀
  have hex_t : ∃ t : Valid, 0 < μ (A t) := by
    by_contra hall
    push Not at hall
    have hnull : μ (⋃ t : Valid, A t) = 0 :=
      measure_iUnion_null fun t => nonpos_iff_eq_zero.mp (hall t)
    have h0 : μ {X : CountingConfig | ∃ x y : E4,
        X.mult x ≠ 0 ∧ X.mult y ≠ 0 ∧ ‖x‖ < M ∧ ‖y‖ < M ∧ ‖(x - y) - u‖ < ε} = 0 :=
      measure_mono_null hcover hnull
    exact hμpos.ne' h0
  obtain ⟨t, ht_pos⟩ := hex_t
  let x₀ : E4 := t.1.1.1
  let y₀ : E4 := t.1.2.1.1
  let δ : ℝ := 1 / ((t.1.2.2 : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let f₁ : CcE4 := bumpCcE4 x₀ hδ
  let f₂ : CcE4 := bumpCcE4 y₀ hδ
  have hcont_pair : ∀ f : CcE4, Continuous (fun X : CountingConfig => X.pairTest f.1) := fun f =>
    (continuous_apply f).comp
      (continuous_induced_dom (f := fun X : CountingConfig => fun g : CcE4 => X.pairTest g.1))
  have hpair_nonneg : ∀ (X : CountingConfig) (z₀ : E4), 0 ≤ X.pairTest (bumpFn z₀ δ) := fun X z₀ =>
    tsum_nonneg fun x => mul_nonneg (Nat.cast_nonneg _) (bumpFn_nonneg z₀ δ x)
  let Φfun : CountingConfig → ℝ := fun X =>
    min 1 (X.pairTest f₁.1) * min 1 (X.pairTest f₂.1)
  have hΦ_nonneg : ∀ X, 0 ≤ Φfun X := fun X =>
    mul_nonneg (le_min zero_le_one (hpair_nonneg X x₀)) (le_min zero_le_one (hpair_nonneg X y₀))
  have hΦ_le_one : ∀ X, Φfun X ≤ 1 := fun X => by
    have h1 : 0 ≤ min 1 (X.pairTest f₁.1) := le_min zero_le_one (hpair_nonneg X x₀)
    have h2 : min 1 (X.pairTest f₁.1) ≤ 1 := min_le_left _ _
    have h3 : 0 ≤ min 1 (X.pairTest f₂.1) := le_min zero_le_one (hpair_nonneg X y₀)
    have h4 : min 1 (X.pairTest f₂.1) ≤ 1 := min_le_left _ _
    nlinarith
  have hΦ_cont : Continuous Φfun :=
    (continuous_const.min (hcont_pair f₁)).mul (continuous_const.min (hcont_pair f₂))
  let Φ : BoundedContinuousFunction CountingConfig ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨Φfun, hΦ_cont⟩ 1 fun X Y => by
      rw [Real.dist_eq, abs_le]
      dsimp only [ContinuousMap.coe_mk]
      constructor <;> linarith [hΦ_nonneg X, hΦ_le_one X, hΦ_nonneg Y, hΦ_le_one Y]
  have hA_sub : A t ⊆ {X : CountingConfig | (1 : ℝ) ≤ Φ X} := by
    rintro X ⟨⟨x, hx, hxx₀⟩, ⟨y, hy, hyy₀⟩⟩
    have hge1 : ∀ (z₀ z : E4), X.mult z ≠ 0 → ‖z - z₀‖ < δ / 2 → 1 ≤ X.pairTest (bumpFn z₀ δ) := by
      intro z₀ z hz hzz₀
      have hfin : (Function.support fun w : E4 => (X.mult w : ℝ) * bumpFn z₀ δ w).Finite :=
        (X.finite_closedBall z₀ δ).subset fun w hw => by
          rw [Function.mem_support] at hw
          refine ⟨?_, fun h0 => hw (by simp [h0])⟩
          rw [Metric.mem_closedBall, dist_eq_norm]
          by_contra hgt
          push Not at hgt
          exact hw (by simp [bumpFn_eq_zero_of_ge hδ hgt.le])
      have hsum : Summable (fun w : E4 => (X.mult w : ℝ) * bumpFn z₀ δ w) :=
        summable_of_ne_finset_zero (s := hfin.toFinset) fun w hw => by
          by_contra hne
          exact hw (hfin.mem_toFinset.mpr hne)
      have hle := hsum.le_tsum z fun w _ => mul_nonneg (Nat.cast_nonneg _) (bumpFn_nonneg z₀ δ w)
      have hm1 : (1 : ℝ) ≤ (X.mult z : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      rw [bumpFn_eq_one_of_lt hδ hzz₀, mul_one] at hle
      exact le_trans hm1 hle
    have h1 := hge1 x₀ x hx hxx₀
    have h2 := hge1 y₀ y hy hyy₀
    change (1 : ℝ) ≤ min 1 (X.pairTest (bumpFn x₀ δ)) * min 1 (X.pairTest (bumpFn y₀ δ))
    rw [min_eq_left h1, min_eq_left h2, mul_one]
  have : IsProbabilityMeasure μ := hlim.hweak.1
  let S1 : Set CountingConfig := {X : CountingConfig | (1 : ℝ) ≤ Φ X}
  have hS1_meas : MeasurableSet S1 := (isClosed_le continuous_const Φ.continuous).measurableSet
  have hS1_pos : 0 < μ.real S1 :=
    ENNReal.toReal_pos (lt_of_lt_of_le ht_pos (measure_mono hA_sub)).ne' (measure_ne_top μ S1)
  have hI_pos : 0 < ∫ X, Φ X ∂μ := by
    have hint : Integrable Φ μ := Φ.integrable μ
    have h1 : μ.real S1 ≤ ∫ X in S1, Φ X ∂μ := by
      calc μ.real S1 = ∫ _X in S1, (1 : ℝ) ∂μ := by simp
        _ ≤ ∫ X in S1, Φ X ∂μ :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ S1))
              hint.integrableOn hS1_meas fun X hX => hX
    have h2 : ∫ X in S1, Φ X ∂μ ≤ ∫ X, Φ X ∂μ :=
      setIntegral_le_integral hint (Eventually.of_forall hΦ_nonneg)
    linarith
  let c : ℝ := (∫ X, Φ X ∂μ) / 2
  have hc : 0 < c := by positivity
  refine ⟨M, c, hM, hc, ?_⟩
  have htend := hlim.hweak.2.2 Φ
  filter_upwards [htend.eventually (Ioi_mem_nhds (show c < ∫ X, Φ X ∂μ by simp [c]; linarith))]
    with k hk
  have hRk : 0 < R (φ k) := h1.1 (φ k)
  have : IsProbabilityMeasure (uniformBallMeasure (R (φ k))) :=
    isProbabilityMeasure_uniformBallMeasure hRk
  have hint_eq : ∫ X, Φ X ∂(recenteredLaw (Y (φ k)) (R (φ k))) =
      ∫ w, Φ (shiftListToConfig (Y (φ k)) w) ∂(uniformBallMeasure (R (φ k))) := by
    unfold recenteredLaw
    exact integral_map (continuous_shiftListToConfig _).measurable.aemeasurable
      Φ.continuous.aestronglyMeasurable
  rw [hint_eq] at hk
  let Wk : Set E4 := {w : E4 | 0 < Φ (shiftListToConfig (Y (φ k)) w)}
  have hWk_meas : MeasurableSet Wk :=
    (isOpen_lt continuous_const (Φ.continuous.comp (continuous_shiftListToConfig _))).measurableSet
  have hle_meas : ∫ w, Φ (shiftListToConfig (Y (φ k)) w) ∂(uniformBallMeasure (R (φ k))) ≤
      (uniformBallMeasure (R (φ k))).real Wk := by
    have hpt : ∀ w : E4, Φ (shiftListToConfig (Y (φ k)) w) ≤ Wk.indicator (fun _ => (1 : ℝ)) w := by
      intro w
      by_cases hw : w ∈ Wk
      · rw [Set.indicator_of_mem hw]; exact hΦ_le_one _
      · rw [Set.indicator_of_notMem hw]; exact not_lt.mp hw
    have hint_lhs : Integrable (fun w => Φ (shiftListToConfig (Y (φ k)) w))
        (uniformBallMeasure (R (φ k))) :=
      (Φ.compContinuous ⟨shiftListToConfig (Y (φ k)), continuous_shiftListToConfig _⟩).integrable _
    have hint_rhs : Integrable (Wk.indicator (fun _ : E4 => (1 : ℝ)))
        (uniformBallMeasure (R (φ k))) :=
      (integrable_const (1 : ℝ)).indicator hWk_meas
    calc ∫ w, Φ (shiftListToConfig (Y (φ k)) w) ∂(uniformBallMeasure (R (φ k)))
        ≤ ∫ w, Wk.indicator (fun _ : E4 => (1 : ℝ)) w ∂(uniformBallMeasure (R (φ k))) :=
          integral_mono hint_lhs hint_rhs hpt
      _ = (uniformBallMeasure (R (φ k))).real Wk := by
          rw [integral_indicator_const _ hWk_meas, smul_eq_mul, mul_one]
  have hWk_sub : Wk ⊆ {w : E4 | ∃ i i' : Fin (Y (φ k)).length,
      ‖(Y (φ k))[i] - w‖ < M ∧ ‖(Y (φ k))[i'] - w‖ < M ∧
      ‖((Y (φ k))[i'] - (Y (φ k))[i]) - u‖ < ε} := by
    intro w hw
    have hpos : 0 < min 1 ((shiftListToConfig (Y (φ k)) w).pairTest f₁.1) *
        min 1 ((shiftListToConfig (Y (φ k)) w).pairTest f₂.1) := hw
    have h1pos : 0 < (shiftListToConfig (Y (φ k)) w).pairTest f₁.1 := by
      by_contra hle
      push Not at hle
      have h0 : min 1 ((shiftListToConfig (Y (φ k)) w).pairTest f₁.1) ≤ 0 :=
        le_trans (min_le_right _ _) hle
      have h2nn : 0 ≤ min 1 ((shiftListToConfig (Y (φ k)) w).pairTest f₂.1) :=
        le_min zero_le_one (hpair_nonneg _ y₀)
      nlinarith
    have h2pos : 0 < (shiftListToConfig (Y (φ k)) w).pairTest f₂.1 := by
      by_contra hle
      push Not at hle
      have h0 : min 1 ((shiftListToConfig (Y (φ k)) w).pairTest f₂.1) ≤ 0 :=
        le_trans (min_le_right _ _) hle
      have h1nn : 0 ≤ min 1 ((shiftListToConfig (Y (φ k)) w).pairTest f₁.1) :=
        le_min zero_le_one (hpair_nonneg _ x₀)
      nlinarith
    rw [shiftListToConfig_pairTest] at h1pos h2pos
    have hex1 : ∃ i' : Fin (Y (φ k)).length, 0 < f₁.1 ((Y (φ k))[i'] - w) := by
      by_contra hall
      push Not at hall
      have : ∑ i' : Fin (Y (φ k)).length, f₁.1 ((Y (φ k))[i'] - w) ≤ 0 :=
        Finset.sum_nonpos fun i' _ => hall i'
      linarith
    have hex2 : ∃ i : Fin (Y (φ k)).length, 0 < f₂.1 ((Y (φ k))[i] - w) := by
      by_contra hall
      push Not at hall
      have : ∑ i : Fin (Y (φ k)).length, f₂.1 ((Y (φ k))[i] - w) ≤ 0 :=
        Finset.sum_nonpos fun i _ => hall i
      linarith
    obtain ⟨i', hi'⟩ := hex1
    obtain ⟨i, hi⟩ := hex2
    have hdi' : ‖((Y (φ k))[i'] - w) - x₀‖ < δ := by
      by_contra hge
      push Not at hge
      have h0 := bumpFn_eq_zero_of_ge hδ hge
      change 0 < bumpFn x₀ δ ((Y (φ k))[i'] - w) at hi'
      linarith
    have hdi : ‖((Y (φ k))[i] - w) - y₀‖ < δ := by
      by_contra hge
      push Not at hge
      have h0 := bumpFn_eq_zero_of_ge hδ hge
      change 0 < bumpFn y₀ δ ((Y (φ k))[i] - w) at hi
      linarith
    refine ⟨i, i', ?_, ?_, ?_⟩
    · have htri : ‖(Y (φ k))[i] - w‖ ≤ ‖((Y (φ k))[i] - w) - y₀‖ + ‖y₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (((Y (φ k))[i] - w) - y₀) y₀
      linarith [t.2.2.1]
    · have htri : ‖(Y (φ k))[i'] - w‖ ≤ ‖((Y (φ k))[i'] - w) - x₀‖ + ‖x₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (((Y (φ k))[i'] - w) - x₀) x₀
      linarith [t.2.1]
    · have heq : ((Y (φ k))[i'] - (Y (φ k))[i]) - u =
          (((Y (φ k))[i'] - w) - x₀) - (((Y (φ k))[i] - w) - y₀) + ((x₀ - y₀) - u) := by abel
      rw [heq]
      have htri : ‖(((Y (φ k))[i'] - w) - x₀) - (((Y (φ k))[i] - w) - y₀) + ((x₀ - y₀) - u)‖ ≤
          ‖((Y (φ k))[i'] - w) - x₀‖ + ‖((Y (φ k))[i] - w) - y₀‖ + ‖(x₀ - y₀) - u‖ := by
        calc _ ≤ ‖(((Y (φ k))[i'] - w) - x₀) - (((Y (φ k))[i] - w) - y₀)‖ + ‖(x₀ - y₀) - u‖ :=
              norm_add_le _ _
          _ ≤ ‖((Y (φ k))[i'] - w) - x₀‖ + ‖((Y (φ k))[i] - w) - y₀‖ + ‖(x₀ - y₀) - u‖ := by
              gcongr; exact norm_sub_le _ _
      linarith [t.2.2.2]
  have hc_le : ENNReal.ofReal c ≤ uniformBallMeasure (R (φ k)) Wk := by
    have h1 : c ≤ (uniformBallMeasure (R (φ k))).real Wk := le_trans hk.le hle_meas
    rw [← ENNReal.ofReal_toReal (measure_ne_top (uniformBallMeasure (R (φ k))) Wk)]
    exact ENNReal.ofReal_le_ofReal h1
  exact le_trans hc_le (measure_mono hWk_sub)

/-! ## Step 3: Mixed Products `(3)` -/

private theorem uniformBallMeasure_ball_le (R M : ℝ) (c : E4) :
    uniformBallMeasure R (Metric.ball c M) ≤
      (volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M) := by
  unfold uniformBallMeasure
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_ball]
  refine mul_le_mul_right ?_ _
  calc volume (Metric.ball c M ∩ Metric.ball (0 : E4) R)
      ≤ volume (Metric.ball c M) := measure_mono Set.inter_subset_left
    _ = volume (Metric.ball (0 : E4) M) := volume_ball_E4_center c M

private theorem volume_ball_inv_eq_ofReal {R : ℝ} (hR : 0 < R) :
    (volume (Metric.ball (0 : E4) R))⁻¹ =
      ENNReal.ofReal ((volume.real (Metric.ball (0 : E4) R))⁻¹) := by
  have hR_pos : 0 < volume.real (Metric.ball (0 : E4) R) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hR).ne' measure_ball_lt_top.ne
  rw [ENNReal.ofReal_inv_of_pos hR_pos, Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-- Upper bound on the product-measure probability that two uniform windows of radii `M₁, M₂`
contain a cross-exceptional pair (in either order) at step bound `L`. -/
private theorem prod_cross_exceptional_le
    (Y : List E4) {R M₁ M₂ L : ℝ} (hR : 0 < R) (hY : Y.length ≠ 0) :
    let ν := uniformBallMeasure R
    (ν.prod ν)
        {p : E4 × E4 | ∃ i m : Fin Y.length,
          (IsExceptionalPair Y L i m ∨ IsExceptionalPair Y L m i) ∧
          ‖Y[i] - p.1‖ < M₁ ∧ ‖Y[m] - p.2‖ < M₂} ≤
      ENNReal.ofReal
        (2 * ((exceptionalPairCount Y L : ℝ) / (Y.length : ℝ) ^ 2) *
          ((Y.length : ℝ) / volume.real (Metric.ball (0 : E4) R)) ^ 2 *
          volume.real (Metric.ball (0 : E4) M₁) * volume.real (Metric.ball (0 : E4) M₂)) := by
  classical
  intro ν
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformBallMeasure hR
  let E1 : Finset (Fin Y.length × Fin Y.length) :=
    Finset.univ.filter fun p => IsExceptionalPair Y L p.1 p.2
  let E2 : Finset (Fin Y.length × Fin Y.length) :=
    Finset.univ.filter fun p => IsExceptionalPair Y L p.1 p.2 ∨ IsExceptionalPair Y L p.2 p.1
  have hE2_sub : E2 ⊆ E1 ∪ E1.image Prod.swap := by
    intro p hp
    simp only [E2, E1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Prod.exists, Prod.swap_prod_mk] at hp ⊢
    rcases hp with h | h
    · exact Or.inl h
    · exact Or.inr ⟨p.2, p.1, h, rfl⟩
  have hE2_card : E2.card ≤ 2 * exceptionalPairCount Y L := by
    have h1 : E2.card ≤ E1.card + (E1.image Prod.swap).card :=
      le_trans (Finset.card_le_card hE2_sub) (Finset.card_union_le _ _)
    have h2 : (E1.image Prod.swap).card ≤ E1.card := Finset.card_image_le
    have hE1 : E1.card = exceptionalPairCount Y L := by
      unfold exceptionalPairCount; congr 1
    omega
  have hsub : {p : E4 × E4 | ∃ i m : Fin Y.length,
        (IsExceptionalPair Y L i m ∨ IsExceptionalPair Y L m i) ∧
        ‖Y[i] - p.1‖ < M₁ ∧ ‖Y[m] - p.2‖ < M₂} ⊆
      ⋃ q ∈ E2, Metric.ball Y[q.1] M₁ ×ˢ Metric.ball Y[q.2] M₂ := by
    rintro ⟨w₁, w₂⟩ ⟨i, m, hex, h1, h2⟩
    rw [Set.mem_iUnion₂]
    refine ⟨(i, m), ?_, ?_, ?_⟩
    · simp [E2, hex]
    · rw [Metric.mem_ball, dist_eq_norm, ← norm_neg, neg_sub]; exact h1
    · rw [Metric.mem_ball, dist_eq_norm, ← norm_neg, neg_sub]; exact h2
  have hR_pos : 0 < volume.real (Metric.ball (0 : E4) R) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hR).ne' measure_ball_lt_top.ne
  have hterm : ∀ q : Fin Y.length × Fin Y.length,
      (ν.prod ν) (Metric.ball Y[q.1] M₁ ×ˢ Metric.ball Y[q.2] M₂) ≤
        ((volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M₁)) *
        ((volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M₂)) := by
    intro q
    rw [Measure.prod_prod]
    exact mul_le_mul' (uniformBallMeasure_ball_le R M₁ Y[q.1])
      (uniformBallMeasure_ball_le R M₂ Y[q.2])
  have hN_ne : (Y.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hY
  have hR_ne : volume.real (Metric.ball (0 : E4) R) ≠ 0 := hR_pos.ne'
  have hM1_nn : 0 ≤ volume.real (Metric.ball (0 : E4) M₁) := ENNReal.toReal_nonneg
  have hM2_nn : 0 ≤ volume.real (Metric.ball (0 : E4) M₂) := ENNReal.toReal_nonneg
  calc (ν.prod ν)
        {p : E4 × E4 | ∃ i m : Fin Y.length,
          (IsExceptionalPair Y L i m ∨ IsExceptionalPair Y L m i) ∧
          ‖Y[i] - p.1‖ < M₁ ∧ ‖Y[m] - p.2‖ < M₂}
      ≤ (ν.prod ν) (⋃ q ∈ E2, Metric.ball Y[q.1] M₁ ×ˢ Metric.ball Y[q.2] M₂) :=
        measure_mono hsub
    _ ≤ ∑ q ∈ E2, (ν.prod ν) (Metric.ball Y[q.1] M₁ ×ˢ Metric.ball Y[q.2] M₂) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ E2,
          ((volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M₁)) *
          ((volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M₂)) :=
        Finset.sum_le_sum fun q _ => hterm q
    _ = (E2.card : ℝ≥0∞) *
          (((volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M₁)) *
           ((volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M₂))) := by
        simp [nsmul_eq_mul]
    _ ≤ ((2 * exceptionalPairCount Y L : ℕ) : ℝ≥0∞) *
          (((volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M₁)) *
           ((volume (Metric.ball (0 : E4) R))⁻¹ * volume (Metric.ball (0 : E4) M₂))) := by
        gcongr
    _ = ENNReal.ofReal
          (2 * ((exceptionalPairCount Y L : ℝ) / (Y.length : ℝ) ^ 2) *
            ((Y.length : ℝ) / volume.real (Metric.ball (0 : E4) R)) ^ 2 *
            volume.real (Metric.ball (0 : E4) M₁) * volume.real (Metric.ball (0 : E4) M₂)) := by
        have hvolM1 : volume (Metric.ball (0 : E4) M₁) =
            ENNReal.ofReal (volume.real (Metric.ball (0 : E4) M₁)) :=
          (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
        have hvolM2 : volume (Metric.ball (0 : E4) M₂) =
            ENNReal.ofReal (volume.real (Metric.ball (0 : E4) M₂)) :=
          (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
        have hnat : ((2 * exceptionalPairCount Y L : ℕ) : ℝ≥0∞) =
            ENNReal.ofReal ((2 * exceptionalPairCount Y L : ℕ) : ℝ) :=
          (ENNReal.ofReal_natCast _).symm
        rw [hnat, volume_ball_inv_eq_ofReal hR, hvolM1, hvolM2,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        field_simp

/-- §3 Mixed products `(3)`: `distInt (2 * ⟪u, v⟫) ≤ 4 * eta0` for all `u, v ∈ VPos μ`. -/
private theorem mixed_inner_distInt_le
    {Y : ℕ → List E4} {R : ℕ → ℝ} {a : ℝ} {φ : ℕ → ℕ}
    {μ : Measure CountingConfig} {q : ℝ}
    (h1 : SatisfiesHyp1 Y R) (hφ : StrictMono φ)
    (hlim : CompetitiveVagueLimit Y R a φ μ q)
    {u v : E4} (hu : u ∈ VPos μ) (hv : v ∈ VPos μ) :
    distInt (2 * ⟪u, v⟫) ≤ 4 * eta0 := by
  have heta_nn : 0 ≤ eta0 := by unfold eta0; positivity
  by_cases hu0 : u = 0
  · subst hu0; simp [distInt_zero]; linarith
  by_cases hv0 : v = 0
  · subst hv0; simp [distInt_zero]; linarith
  refine le_of_forall_pos_le_add fun γ hγ => ?_
  let ε : ℝ := min 1 (γ / (2 * (‖v‖ + ‖u‖ + 2)))
  have hε : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_err : 2 * (ε * ‖v‖ + (‖u‖ + ε) * ε) ≤ γ := by
    have hε_le : ε ≤ γ / (2 * (‖v‖ + ‖u‖ + 2)) := min_le_right _ _
    have hden : 0 < 2 * (‖v‖ + ‖u‖ + 2) := by positivity
    have hmul : ε * (2 * (‖v‖ + ‖u‖ + 2)) ≤ γ := (le_div_iff₀ hden).mp hε_le
    nlinarith [norm_nonneg u, norm_nonneg v]
  obtain ⟨Mu, cu, hMu, hcu, hEu⟩ := exists_witness_window h1 hlim hu hu0 hε
  obtain ⟨Mv, cv, hMv, hcv, hEv⟩ := exists_witness_window h1 hlim hv hv0 hε
  let L : ℝ := 2 * max Mu Mv + 1
  have hL : 0 < L := by positivity
  have hJL_φ : Tendsto
      (fun k => (exceptionalPairCount (Y (φ k)) L : ℝ) / ((Y (φ k)).length : ℝ) ^ 2)
      atTop (nhds 0) :=
    (h1.2.2.2.2.2 L hL).comp hφ.tendsto_atTop
  have hfail_tend : Tendsto
      (fun k => 2 * ((exceptionalPairCount (Y (φ k)) L : ℝ) / ((Y (φ k)).length : ℝ) ^ 2) *
        (((Y (φ k)).length : ℝ) / volume.real (Metric.ball (0 : E4) (R (φ k)))) ^ 2 *
        volume.real (Metric.ball (0 : E4) Mu) * volume.real (Metric.ball (0 : E4) Mv))
      atTop (nhds 0) := by
    simpa using (((tendsto_const_nhds.mul hJL_φ).mul (hlim.hdens.pow 2)).mul tendsto_const_nhds).mul
      tendsto_const_nhds
  have hfail_lt : ∀ᶠ k in atTop,
      2 * ((exceptionalPairCount (Y (φ k)) L : ℝ) / ((Y (φ k)).length : ℝ) ^ 2) *
        (((Y (φ k)).length : ℝ) / volume.real (Metric.ball (0 : E4) (R (φ k)))) ^ 2 *
        volume.real (Metric.ball (0 : E4) Mu) * volume.real (Metric.ball (0 : E4) Mv) <
      cu * cv :=
    hfail_tend.eventually (Iio_mem_nhds (mul_pos hcu hcv))
  obtain ⟨k, hku, hkv, hkfail⟩ := (hEu.and (hEv.and hfail_lt)).exists
  let Yk := Y (φ k)
  let Rk := R (φ k)
  let ν := uniformBallMeasure Rk
  have hRk : 0 < Rk := h1.1 (φ k)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformBallMeasure hRk
  let Eu : Set E4 := {w : E4 | ∃ i i' : Fin Yk.length,
    ‖Yk[i] - w‖ < Mu ∧ ‖Yk[i'] - w‖ < Mu ∧ ‖(Yk[i'] - Yk[i]) - u‖ < ε}
  let Ev : Set E4 := {w : E4 | ∃ j j' : Fin Yk.length,
    ‖Yk[j] - w‖ < Mv ∧ ‖Yk[j'] - w‖ < Mv ∧ ‖(Yk[j'] - Yk[j]) - v‖ < ε}
  let Bk : Set (E4 × E4) := {p : E4 × E4 | ∃ i m : Fin Yk.length,
    (IsExceptionalPair Yk L i m ∨ IsExceptionalPair Yk L m i) ∧
    ‖Yk[i] - p.1‖ < Mu ∧ ‖Yk[m] - p.2‖ < Mv}
  have hprod_ge : ENNReal.ofReal (cu * cv) ≤ (ν.prod ν) (Eu ×ˢ Ev) := by
    rw [Measure.prod_prod, ENNReal.ofReal_mul hcu.le]
    exact mul_le_mul' hku hkv
  have hprod_lt : (ν.prod ν) Bk < ENNReal.ofReal (cu * cv) := by
    refine lt_of_le_of_lt (prod_cross_exceptional_le Yk hRk (h1.2.2.1 (φ k))) ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hcu hcv)).mpr hkfail
  have hex_pt : ∃ p : E4 × E4, p ∈ Eu ×ˢ Ev ∧ p ∉ Bk := by
    by_contra hall
    push Not at hall
    have hsub : Eu ×ˢ Ev ⊆ Bk := fun p hp => hall p hp
    have hle : ENNReal.ofReal (cu * cv) ≤ (ν.prod ν) Bk := le_trans hprod_ge (measure_mono hsub)
    exact not_lt_of_ge hle hprod_lt
  obtain ⟨⟨w₁, w₂⟩, ⟨⟨i, i', hi, hi', hdu⟩, ⟨j, j', hj, hj', hdv⟩⟩, hnotB⟩ := hex_pt
  have hnot_ij : ¬ IsExceptionalPair Yk L i j := fun h => hnotB ⟨i, j, Or.inl h, hi, hj⟩
  have hnot_ij' : ¬ IsExceptionalPair Yk L i j' := fun h => hnotB ⟨i, j', Or.inl h, hi, hj'⟩
  have hstep : ‖Yk[i'] - Yk[i]‖ ≤ L := by
    have htri : ‖Yk[i'] - Yk[i]‖ ≤ ‖Yk[i'] - w₁‖ + ‖Yk[i] - w₁‖ := by
      have : Yk[i'] - Yk[i] = (Yk[i'] - w₁) - (Yk[i] - w₁) := by abel
      rw [this]; exact norm_sub_le _ _
    have : Mu ≤ max Mu Mv := le_max_left _ _
    linarith
  have hd1 : distInt (sqDistChange Yk[i] Yk[i'] Yk[j]) ≤ 2 * eta0 := by
    by_contra hgt; push Not at hgt; exact hnot_ij ⟨i', hstep, hgt⟩
  have hd2 : distInt (sqDistChange Yk[i] Yk[i'] Yk[j']) ≤ 2 * eta0 := by
    by_contra hgt; push Not at hgt; exact hnot_ij' ⟨i', hstep, hgt⟩
  set u' := Yk[i'] - Yk[i]
  set v' := Yk[j'] - Yk[j]
  have hdist_uv' : distInt (2 * ⟪u', v'⟫) ≤ 4 * eta0 := by
    rw [← sqDistChange_sub_sqDistChange Yk[i] Yk[i'] Yk[j] Yk[j']]
    linarith [distInt_sub_le (sqDistChange Yk[i] Yk[i'] Yk[j]) (sqDistChange Yk[i] Yk[i'] Yk[j'])]
  have hu'_norm : ‖u'‖ ≤ ‖u‖ + ε := by
    have : u' = u + (u' - u) := by abel
    rw [this]
    linarith [norm_add_le u (u' - u)]
  have hinner_diff : |⟪u, v⟫ - ⟪u', v'⟫| ≤ ε * ‖v‖ + (‖u‖ + ε) * ε := by
    have heq : ⟪u, v⟫ - ⟪u', v'⟫ = ⟪u - u', v⟫ + ⟪u', v - v'⟫ := by
      rw [inner_sub_left u u' v, inner_sub_right u' v v']; ring
    rw [heq]
    have h1 : |⟪u - u', v⟫| ≤ ‖u - u'‖ * ‖v‖ := abs_real_inner_le_norm _ _
    have h2 : |⟪u', v - v'⟫| ≤ ‖u'‖ * ‖v - v'‖ := abs_real_inner_le_norm _ _
    have hdu' : ‖u - u'‖ < ε := by rw [← norm_neg, neg_sub]; exact hdu
    have hdv' : ‖v - v'‖ < ε := by rw [← norm_neg, neg_sub]; exact hdv
    calc |⟪u - u', v⟫ + ⟪u', v - v'⟫|
        ≤ |⟪u - u', v⟫| + |⟪u', v - v'⟫| := abs_add_le _ _
      _ ≤ ‖u - u'‖ * ‖v‖ + ‖u'‖ * ‖v - v'‖ := add_le_add h1 h2
      _ ≤ ε * ‖v‖ + (‖u‖ + ε) * ε := by gcongr
  have habs := abs_distInt_sub_distInt_le (2 * ⟪u, v⟫) (2 * ⟪u', v'⟫)
  have h2diff : |2 * ⟪u, v⟫ - 2 * ⟪u', v'⟫| = 2 * |⟪u, v⟫ - ⟪u', v'⟫| := by
    rw [← mul_sub, abs_mul, abs_of_pos two_pos]
  rw [h2diff] at habs
  have hle := (abs_le.mp habs).2
  linarith

/-! ## Step 4: Individual Squared Lengths `(4)` -/

/-- Pure arithmetic contradiction for the Step 4 strip volume bound. -/
private theorem step4_strip_arith_contra
    {Rk Nk G bnorm ω : ℝ}
    (hRk1000 : 1000 ≤ Rk)
    (hNk_dens : (49 / 100 : ℝ) < Nk / volume.real (Metric.ball (0 : E4) Rk))
    (hG : (6 / 10 : ℝ) * Nk ≤ G)
    (hb_pos : 0 < bnorm)
    (hge : (10 : ℝ) ^ (-5 : ℤ) ≤ bnorm * (Rk + 1))
    (hω0 : 0 ≤ ω) (hω_hi : ω ≤ 2 * (10 : ℝ) ^ (-10 : ℤ))
    (hvol_ineq : G * volume.real (Metric.ball (0 : E4) (4 / 10 : ℝ)) ≤
      2 * ω * volume.real (Metric.ball (0 : E4) (Rk + 1)) + 32 * ω / bnorm * (Rk + 1) ^ 3) :
    False := by
  have hRk : 0 < Rk := by linarith
  have hR' : 0 < Rk + 1 := by linarith
  have hvol1 : (9 / 2 : ℝ) ≤ volume.real (Metric.ball (0 : E4) 1) := volume_real_ball_E4_one_ge
  have hvol1_pos : 0 < volume.real (Metric.ball (0 : E4) 1) := by linarith
  have hvolRk : volume.real (Metric.ball (0 : E4) Rk) = Rk ^ 4 * volume.real (Metric.ball (0 : E4) 1) :=
    volume_real_ball_E4 hRk.le
  have hvolR' : volume.real (Metric.ball (0 : E4) (Rk + 1)) =
      (Rk + 1) ^ 4 * volume.real (Metric.ball (0 : E4) 1) :=
    volume_real_ball_E4 hR'.le
  have hvol04 : volume.real (Metric.ball (0 : E4) (4 / 10 : ℝ)) =
      (4 / 10 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) 1) :=
    volume_real_ball_E4 (by norm_num)
  have hvolRk_pos : 0 < volume.real (Metric.ball (0 : E4) Rk) := by rw [hvolRk]; positivity
  have hvolR'_pos : 0 < volume.real (Metric.ball (0 : E4) (Rk + 1)) := by rw [hvolR']; positivity
  have hNk_lo : (49 / 100 : ℝ) * volume.real (Metric.ball (0 : E4) Rk) ≤ Nk :=
    ((lt_div_iff₀ hvolRk_pos).mp hNk_dens).le
  have hpow : (99 / 100 : ℝ) ^ 4 * (Rk + 1) ^ 4 ≤ Rk ^ 4 := by
    have : (99 / 100 : ℝ) * (Rk + 1) ≤ Rk := by linarith
    calc (99 / 100 : ℝ) ^ 4 * (Rk + 1) ^ 4 = ((99 / 100 : ℝ) * (Rk + 1)) ^ 4 := by rw [mul_pow]
      _ ≤ Rk ^ 4 := pow_le_pow_left₀ (by positivity) this 4
  have hlhs_lo : (3 / 100 : ℝ) * volume.real (Metric.ball (0 : E4) (Rk + 1)) ≤
      G * volume.real (Metric.ball (0 : E4) (4 / 10 : ℝ)) := by
    have hconst : (3 / 100 : ℝ) ≤
        (6 / 10 : ℝ) * (49 / 100 : ℝ) * (99 / 100 : ℝ) ^ 4 * (4 / 10 : ℝ) ^ 4 * (9 / 2 : ℝ) := by
      norm_num
    have hV1 : (3 / 100 : ℝ) ≤
        (6 / 10 : ℝ) * (49 / 100 : ℝ) * (99 / 100 : ℝ) ^ 4 * (4 / 10 : ℝ) ^ 4 *
          volume.real (Metric.ball (0 : E4) 1) := by nlinarith
    have hstepA : (3 / 100 : ℝ) * ((Rk + 1) ^ 4 * volume.real (Metric.ball (0 : E4) 1)) ≤
        ((6 / 10 : ℝ) * (49 / 100 : ℝ) * (99 / 100 : ℝ) ^ 4 * (4 / 10 : ℝ) ^ 4 *
          volume.real (Metric.ball (0 : E4) 1)) *
          ((Rk + 1) ^ 4 * volume.real (Metric.ball (0 : E4) 1)) :=
      mul_le_mul_of_nonneg_right hV1 (by positivity)
    have hstepB : ((6 / 10 : ℝ) * (49 / 100 : ℝ) * (99 / 100 : ℝ) ^ 4 * (4 / 10 : ℝ) ^ 4 *
          volume.real (Metric.ball (0 : E4) 1)) *
          ((Rk + 1) ^ 4 * volume.real (Metric.ball (0 : E4) 1)) ≤
        (6 / 10 : ℝ) * ((49 / 100 : ℝ) * (Rk ^ 4 * volume.real (Metric.ball (0 : E4) 1))) *
          ((4 / 10 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) 1)) := by
      have heq : ((6 / 10 : ℝ) * (49 / 100 : ℝ) * (99 / 100 : ℝ) ^ 4 * (4 / 10 : ℝ) ^ 4 *
            volume.real (Metric.ball (0 : E4) 1)) *
            ((Rk + 1) ^ 4 * volume.real (Metric.ball (0 : E4) 1)) =
          (6 / 10 : ℝ) * ((49 / 100 : ℝ) * (((99 / 100 : ℝ) ^ 4 * (Rk + 1) ^ 4) *
            volume.real (Metric.ball (0 : E4) 1))) *
            ((4 / 10 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) 1)) := by ring
      rw [heq]; gcongr
    have hstepC : (6 / 10 : ℝ) * ((49 / 100 : ℝ) * (Rk ^ 4 * volume.real (Metric.ball (0 : E4) 1))) *
          ((4 / 10 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) 1)) ≤
        G * ((4 / 10 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) 1)) := by
      rw [← hvolRk]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith
    rw [hvolR', hvol04]
    linarith
  have hinv : 1 / bnorm ≤ (10 : ℝ) ^ (5 : ℤ) * (Rk + 1) := by
    rw [div_le_iff₀ hb_pos]
    have h10 : (10 : ℝ) ^ (5 : ℤ) * (10 : ℝ) ^ (-5 : ℤ) = 1 := by norm_num
    nlinarith
  have hR4 : (Rk + 1) ^ 4 ≤ volume.real (Metric.ball (0 : E4) (Rk + 1)) / (9 / 2 : ℝ) := by
    rw [hvolR', le_div_iff₀ (by norm_num)]
    nlinarith [pow_nonneg hR'.le 4]
  have hterm2 : 32 * ω / bnorm * (Rk + 1) ^ 3 ≤
      (32 * (10 : ℝ) ^ (5 : ℤ) / (9 / 2 : ℝ)) * ω * volume.real (Metric.ball (0 : E4) (Rk + 1)) := by
    calc 32 * ω / bnorm * (Rk + 1) ^ 3
        = 32 * ω * (1 / bnorm) * (Rk + 1) ^ 3 := by ring
      _ ≤ 32 * ω * ((10 : ℝ) ^ (5 : ℤ) * (Rk + 1)) * (Rk + 1) ^ 3 := by gcongr
      _ = 32 * (10 : ℝ) ^ (5 : ℤ) * ω * (Rk + 1) ^ 4 := by ring
      _ ≤ 32 * (10 : ℝ) ^ (5 : ℤ) * ω * (volume.real (Metric.ball (0 : E4) (Rk + 1)) / (9 / 2 : ℝ)) := by
          gcongr
      _ = (32 * (10 : ℝ) ^ (5 : ℤ) / (9 / 2 : ℝ)) * ω * volume.real (Metric.ball (0 : E4) (Rk + 1)) := by
          ring
  have hcoef : (2 + 32 * (10 : ℝ) ^ (5 : ℤ) / (9 / 2 : ℝ)) * ω < 3 / 100 := by
    norm_num at hω_hi ⊢
    linarith
  nlinarith

open scoped Classical in
/-- Existence of a good step `k` and typical quadruple `(i, i', j, j')` in `Y (φ k)`
witnessing `u` twice with non-exceptional `(j, i)` and high isolated-site fraction. -/
private theorem exists_step4_typical_quadruple
    {Y : ℕ → List E4} {R : ℕ → ℝ} {a : ℝ} {φ : ℕ → ℕ}
    {μ : Measure CountingConfig} {q : ℝ}
    (h1 : SatisfiesHyp1 Y R) (hφ : StrictMono φ)
    (hlim : CompetitiveVagueLimit Y R a φ μ q)
    {u : E4} (hu : u ∈ VPos μ) (hu0 : u ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (L : ℝ) (i i' j j' : Fin (Y (φ k)).length),
      (1000 : ℝ) ≤ R (φ k) ∧
      (49 / 100 : ℝ) < ((Y (φ k)).length : ℝ) / volume.real (Metric.ball (0 : E4) (R (φ k))) ∧
      (7 / 10 : ℝ) * ((Y (φ k)).length : ℝ) ≤
        ((Finset.univ.filter fun m : Fin (Y (φ k)).length =>
          ∀ m' : Fin (Y (φ k)).length, m' ≠ m →
            (85 / 100 : ℝ) < ‖(Y (φ k))[m] - (Y (φ k))[m']‖).card : ℝ) ∧
      ‖(Y (φ k))[i'] - (Y (φ k))[i]‖ ≤ L ∧
      ‖(Y (φ k))[j'] - (Y (φ k))[j]‖ ≤ L ∧
      ‖((Y (φ k))[i'] - (Y (φ k))[i]) - u‖ < ε ∧
      ‖((Y (φ k))[j'] - (Y (φ k))[j]) - u‖ < ε ∧
      ¬ IsExceptionalPair (Y (φ k)) L j i ∧
      ((Finset.univ.filter fun m : Fin (Y (φ k)).length =>
        IsExceptionalPair (Y (φ k)) L i m).card : ℝ) ≤ (1 / 100 : ℝ) * ((Y (φ k)).length : ℝ) ∧
      ((Finset.univ.filter fun m : Fin (Y (φ k)).length =>
        IsExceptionalPair (Y (φ k)) L j m).card : ℝ) ≤ (1 / 100 : ℝ) * ((Y (φ k)).length : ℝ) := by
  classical
  obtain ⟨M, c, hM, hc, hEu⟩ := exists_witness_window h1 hlim hu hu0 hε
  let L : ℝ := 2 * M + 1
  have hL : 0 < L := by positivity
  have hJL_φ : Tendsto
      (fun k => (exceptionalPairCount (Y (φ k)) L : ℝ) / ((Y (φ k)).length : ℝ) ^ 2)
      atTop (nhds 0) :=
    (h1.2.2.2.2.2 L hL).comp hφ.tendsto_atTop
  have hR_φ : Tendsto (fun k => R (φ k)) atTop atTop :=
    h1.2.1.comp hφ.tendsto_atTop
  have hfail_tend : Tendsto
      (fun k =>
        2 * ((exceptionalPairCount (Y (φ k)) L : ℝ) / ((Y (φ k)).length : ℝ) ^ 2) *
          (((Y (φ k)).length : ℝ) / volume.real (Metric.ball (0 : E4) (R (φ k)))) ^ 2 *
          volume.real (Metric.ball (0 : E4) M) * volume.real (Metric.ball (0 : E4) M) +
        2 * (100 * ((exceptionalPairCount (Y (φ k)) L : ℝ) / ((Y (φ k)).length : ℝ) ^ 2) *
          (((Y (φ k)).length : ℝ) / volume.real (Metric.ball (0 : E4) (R (φ k)))) *
          volume.real (Metric.ball (0 : E4) M)))
      atTop (nhds 0) := by
    have hA : Tendsto
        (fun k => 2 * ((exceptionalPairCount (Y (φ k)) L : ℝ) / ((Y (φ k)).length : ℝ) ^ 2) *
          (((Y (φ k)).length : ℝ) / volume.real (Metric.ball (0 : E4) (R (φ k)))) ^ 2 *
          volume.real (Metric.ball (0 : E4) M) * volume.real (Metric.ball (0 : E4) M))
        atTop (nhds 0) := by
      simpa using (((tendsto_const_nhds.mul hJL_φ).mul (hlim.hdens.pow 2)).mul tendsto_const_nhds).mul
        tendsto_const_nhds
    have hB : Tendsto
        (fun k => 2 * (100 * ((exceptionalPairCount (Y (φ k)) L : ℝ) / ((Y (φ k)).length : ℝ) ^ 2) *
          (((Y (φ k)).length : ℝ) / volume.real (Metric.ball (0 : E4) (R (φ k)))) *
          volume.real (Metric.ball (0 : E4) M)))
        atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul
        (((tendsto_const_nhds.mul hJL_φ).mul hlim.hdens).mul tendsto_const_nhds)
    simpa using hA.add hB
  have hfail_ev : ∀ᶠ k in atTop,
      2 * ((exceptionalPairCount (Y (φ k)) L : ℝ) / ((Y (φ k)).length : ℝ) ^ 2) *
        (((Y (φ k)).length : ℝ) / volume.real (Metric.ball (0 : E4) (R (φ k)))) ^ 2 *
        volume.real (Metric.ball (0 : E4) M) * volume.real (Metric.ball (0 : E4) M) +
      2 * (100 * ((exceptionalPairCount (Y (φ k)) L : ℝ) / ((Y (φ k)).length : ℝ) ^ 2) *
        (((Y (φ k)).length : ℝ) / volume.real (Metric.ball (0 : E4) (R (φ k)))) *
        volume.real (Metric.ball (0 : E4) M)) < c * c :=
    hfail_tend.eventually (Iio_mem_nhds (mul_pos hc hc))
  have hdens_ev : ∀ᶠ k in atTop,
      (49 / 100 : ℝ) < ((Y (φ k)).length : ℝ) / volume.real (Metric.ball (0 : E4) (R (φ k))) :=
    hlim.hdens.eventually (Ioi_mem_nhds (by linarith [hlim.hq]))
  have hR_ev : ∀ᶠ k in atTop, (1000 : ℝ) ≤ R (φ k) :=
    hR_φ.eventually (eventually_ge_atTop (1000 : ℝ))
  obtain ⟨k, hku, hkfail, hkdens, hkR, hkiso⟩ :=
    (hEu.and (hfail_ev.and (hdens_ev.and (hR_ev.and hlim.hisolated_list)))).exists
  let Yk := Y (φ k)
  let Rk := R (φ k)
  let Nk : ℝ := (Yk.length : ℝ)
  have hNk_pos : 0 < Nk := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (h1.2.2.1 (φ k)))
  have hRk : 0 < Rk := h1.1 (φ k)
  let ν := uniformBallMeasure Rk
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformBallMeasure hRk
  let Atyp : Finset (Fin Yk.length) := Finset.univ.filter fun i =>
    (1 / 100 : ℝ) * Nk <
      ((Finset.univ.filter fun m : Fin Yk.length => IsExceptionalPair Yk L i m).card : ℝ)
  have hAtyp_card : (Atyp.card : ℝ) ≤
      100 * ((exceptionalPairCount Yk L : ℝ) / Nk ^ 2) * Nk := by
    have hsum1 : (1 / 100 : ℝ) * Nk * (Atyp.card : ℝ) ≤
        ∑ i ∈ Atyp, ((Finset.univ.filter fun m : Fin Yk.length =>
          IsExceptionalPair Yk L i m).card : ℝ) := by
      calc (1 / 100 : ℝ) * Nk * (Atyp.card : ℝ)
          = ∑ _i ∈ Atyp, (1 / 100 : ℝ) * Nk := by simp [mul_comm]
        _ ≤ ∑ i ∈ Atyp, ((Finset.univ.filter fun m : Fin Yk.length =>
              IsExceptionalPair Yk L i m).card : ℝ) :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
    have hsum2 : (∑ i ∈ Atyp, (Finset.univ.filter fun m : Fin Yk.length =>
          IsExceptionalPair Yk L i m).card) ≤ exceptionalPairCount Yk L := by
      have hle_univ : (∑ i ∈ Atyp, (Finset.univ.filter fun m : Fin Yk.length =>
            IsExceptionalPair Yk L i m).card) ≤
          ∑ i : Fin Yk.length, (Finset.univ.filter fun m : Fin Yk.length =>
            IsExceptionalPair Yk L i m).card :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have heq_count : (∑ i : Fin Yk.length, (Finset.univ.filter fun m : Fin Yk.length =>
            IsExceptionalPair Yk L i m).card) = exceptionalPairCount Yk L := by
        unfold exceptionalPairCount
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
          exact hp
        · intro p₁ _ p₂ _ h
          rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; rfl
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨⟨p.1, p.2⟩, by simp [hp], rfl⟩
      omega
    have hsum2R : (∑ i ∈ Atyp, ((Finset.univ.filter fun m : Fin Yk.length =>
          IsExceptionalPair Yk L i m).card : ℝ)) ≤ (exceptionalPairCount Yk L : ℝ) := by
      exact_mod_cast hsum2
    have hN_ne : Nk ≠ 0 := hNk_pos.ne'
    have hcomb : (1 / 100 : ℝ) * Nk * (Atyp.card : ℝ) ≤ (exceptionalPairCount Yk L : ℝ) :=
      le_trans hsum1 hsum2R
    have h100 : (Atyp.card : ℝ) ≤ 100 * ((exceptionalPairCount Yk L : ℝ) / Nk) := by
      rw [← mul_div_assoc, le_div_iff₀ hNk_pos]
      linarith
    have hrewrite : 100 * ((exceptionalPairCount Yk L : ℝ) / Nk) =
        100 * ((exceptionalPairCount Yk L : ℝ) / Nk ^ 2) * Nk := by
      field_simp
    linarith
  let Bad1 : Set E4 := {w : E4 | ∃ i ∈ Atyp, ‖Yk[i] - w‖ < M}
  have hBad1_le : ν Bad1 ≤
      ENNReal.ofReal (100 * ((exceptionalPairCount Yk L : ℝ) / Nk ^ 2) *
        (Nk / volume.real (Metric.ball (0 : E4) Rk)) * volume.real (Metric.ball (0 : E4) M)) := by
    have hsub : Bad1 ⊆ ⋃ i ∈ Atyp, Metric.ball Yk[i] M := by
      rintro w ⟨i, hi, hlt⟩
      rw [Set.mem_iUnion₂]
      refine ⟨i, hi, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, ← norm_neg, neg_sub]; exact hlt
    have hR_pos : 0 < volume.real (Metric.ball (0 : E4) Rk) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hRk).ne' measure_ball_lt_top.ne
    calc ν Bad1
        ≤ ν (⋃ i ∈ Atyp, Metric.ball Yk[i] M) := measure_mono hsub
      _ ≤ ∑ i ∈ Atyp, ν (Metric.ball Yk[i] M) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ Atyp, (volume (Metric.ball (0 : E4) Rk))⁻¹ * volume (Metric.ball (0 : E4) M) :=
          Finset.sum_le_sum fun i _ => uniformBallMeasure_ball_le Rk M Yk[i]
      _ = (Atyp.card : ℝ≥0∞) *
            ((volume (Metric.ball (0 : E4) Rk))⁻¹ * volume (Metric.ball (0 : E4) M)) := by
          simp [nsmul_eq_mul]
      _ = ENNReal.ofReal ((Atyp.card : ℝ) *
            ((volume.real (Metric.ball (0 : E4) Rk))⁻¹ * volume.real (Metric.ball (0 : E4) M))) := by
          have hvolM : volume (Metric.ball (0 : E4) M) =
              ENNReal.ofReal (volume.real (Metric.ball (0 : E4) M)) :=
            (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
          rw [← ENNReal.ofReal_natCast, volume_ball_inv_eq_ofReal hRk, hvolM,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (100 * ((exceptionalPairCount Yk L : ℝ) / Nk ^ 2) *
            (Nk / volume.real (Metric.ball (0 : E4) Rk)) * volume.real (Metric.ball (0 : E4) M)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hmul : (Atyp.card : ℝ) * ((volume.real (Metric.ball (0 : E4) Rk))⁻¹ *
              volume.real (Metric.ball (0 : E4) M)) ≤
              (100 * ((exceptionalPairCount Yk L : ℝ) / Nk ^ 2) * Nk) *
                ((volume.real (Metric.ball (0 : E4) Rk))⁻¹ * volume.real (Metric.ball (0 : E4) M)) :=
            mul_le_mul_of_nonneg_right hAtyp_card (mul_nonneg (inv_nonneg.mpr hR_pos.le) ENNReal.toReal_nonneg)
          have heq : (100 * ((exceptionalPairCount Yk L : ℝ) / Nk ^ 2) * Nk) *
              ((volume.real (Metric.ball (0 : E4) Rk))⁻¹ * volume.real (Metric.ball (0 : E4) M)) =
              100 * ((exceptionalPairCount Yk L : ℝ) / Nk ^ 2) *
                (Nk / volume.real (Metric.ball (0 : E4) Rk)) * volume.real (Metric.ball (0 : E4) M) := by
            ring
          linarith
  let Eu : Set E4 := {w : E4 | ∃ i i' : Fin Yk.length,
    ‖Yk[i] - w‖ < M ∧ ‖Yk[i'] - w‖ < M ∧ ‖(Yk[i'] - Yk[i]) - u‖ < ε}
  let Bk : Set (E4 × E4) := {p : E4 × E4 | ∃ i m : Fin Yk.length,
    (IsExceptionalPair Yk L i m ∨ IsExceptionalPair Yk L m i) ∧
    ‖Yk[i] - p.1‖ < M ∧ ‖Yk[m] - p.2‖ < M}
  let Btotal : Set (E4 × E4) := Bk ∪ (Bad1 ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bad1)
  have hprod_ge : ENNReal.ofReal (c * c) ≤ (ν.prod ν) (Eu ×ˢ Eu) := by
    rw [Measure.prod_prod, ENNReal.ofReal_mul hc.le]
    exact mul_le_mul' hku hku
  have hBtotal_lt : (ν.prod ν) Btotal < ENNReal.ofReal (c * c) := by
    have h1_le := prod_cross_exceptional_le Yk (M₁ := M) (M₂ := M) (L := L) hRk (h1.2.2.1 (φ k))
    have h2_le : (ν.prod ν) (Bad1 ×ˢ Set.univ) ≤
        ENNReal.ofReal (100 * ((exceptionalPairCount Yk L : ℝ) / Nk ^ 2) *
          (Nk / volume.real (Metric.ball (0 : E4) Rk)) * volume.real (Metric.ball (0 : E4) M)) := by
      rw [Measure.prod_prod, measure_univ, mul_one]; exact hBad1_le
    have h3_le : (ν.prod ν) (Set.univ ×ˢ Bad1) ≤
        ENNReal.ofReal (100 * ((exceptionalPairCount Yk L : ℝ) / Nk ^ 2) *
          (Nk / volume.real (Metric.ball (0 : E4) Rk)) * volume.real (Metric.ball (0 : E4) M)) := by
      rw [Measure.prod_prod, measure_univ, one_mul]; exact hBad1_le
    have hsum : (ν.prod ν) Btotal ≤
        ENNReal.ofReal
          (2 * ((exceptionalPairCount Yk L : ℝ) / Nk ^ 2) *
            (Nk / volume.real (Metric.ball (0 : E4) Rk)) ^ 2 *
            volume.real (Metric.ball (0 : E4) M) * volume.real (Metric.ball (0 : E4) M) +
          2 * (100 * ((exceptionalPairCount Yk L : ℝ) / Nk ^ 2) *
            (Nk / volume.real (Metric.ball (0 : E4) Rk)) * volume.real (Metric.ball (0 : E4) M))) := by
      calc (ν.prod ν) Btotal
          ≤ (ν.prod ν) (Bk ∪ (Bad1 ×ˢ Set.univ)) + (ν.prod ν) (Set.univ ×ˢ Bad1) :=
            measure_union_le _ _
        _ ≤ ((ν.prod ν) Bk + (ν.prod ν) (Bad1 ×ˢ Set.univ)) + (ν.prod ν) (Set.univ ×ˢ Bad1) :=
            add_le_add_left (measure_union_le _ _) _
        _ ≤ _ := by
            have hadd := add_le_add (add_le_add h1_le h2_le) h3_le
            have hR_pos : 0 ≤ volume.real (Metric.ball (0 : E4) Rk) := ENNReal.toReal_nonneg
            have hM_pos : 0 ≤ volume.real (Metric.ball (0 : E4) M) := ENNReal.toReal_nonneg
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)] at hadd
            refine le_trans hadd (le_of_eq (congrArg ENNReal.ofReal ?_))
            ring
    exact lt_of_le_of_lt hsum ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hc hc)).mpr hkfail)
  have hex_pt : ∃ p : E4 × E4, p ∈ Eu ×ˢ Eu ∧ p ∉ Btotal := by
    by_contra hall
    push Not at hall
    exact not_lt_of_ge (le_trans hprod_ge (measure_mono fun p hp => hall p hp)) hBtotal_lt
  obtain ⟨⟨w₁, w₂⟩, ⟨⟨i, i', hi, hi', hdu1⟩, ⟨j, j', hj, hj', hdu2⟩⟩, hnotTot⟩ := hex_pt
  have hnotB : (w₁, w₂) ∉ Bk := fun h => hnotTot (Or.inl (Or.inl h))
  have hnotBad1 : w₁ ∉ Bad1 := fun h => hnotTot (Or.inl (Or.inr ⟨h, trivial⟩))
  have hnotBad2 : w₂ ∉ Bad1 := fun h => hnotTot (Or.inr ⟨trivial, h⟩)
  have hi_typ : i ∉ Atyp := fun h => hnotBad1 ⟨i, h, hi⟩
  have hj_typ : j ∉ Atyp := fun h => hnotBad2 ⟨j, h, hj⟩
  have hnot_ji : ¬ IsExceptionalPair Yk L j i := fun h => hnotB ⟨i, j, Or.inr h, hi, hj⟩
  have hstep_p : ‖Yk[i'] - Yk[i]‖ ≤ L := by
    have : Yk[i'] - Yk[i] = (Yk[i'] - w₁) - (Yk[i] - w₁) := by abel
    rw [this]; linarith [norm_sub_le (Yk[i'] - w₁) (Yk[i] - w₁)]
  have hstep_z : ‖Yk[j'] - Yk[j]‖ ≤ L := by
    have : Yk[j'] - Yk[j] = (Yk[j'] - w₂) - (Yk[j] - w₂) := by abel
    rw [this]; linarith [norm_sub_le (Yk[j'] - w₂) (Yk[j] - w₂)]
  simp only [Atyp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi_typ hj_typ
  exact ⟨k, L, i, i', j, j', hkR, hkdens, hkiso, hstep_p, hstep_z, hdu1, hdu2, hnot_ji,
    hi_typ, hj_typ⟩

/-- §3 Individual squared lengths `(4)`: `distInt (‖u‖ ^ 2) < 10⁻⁴` for all `u ∈ VPos μ`. -/
private theorem sq_norm_distInt_lt
    {Y : ℕ → List E4} {R : ℕ → ℝ} {a : ℝ} {φ : ℕ → ℕ}
    {μ : Measure CountingConfig} {q : ℝ}
    (h1 : SatisfiesHyp1 Y R) (hφ : StrictMono φ)
    (hlim : CompetitiveVagueLimit Y R a φ μ q)
    {u : E4} (hu : u ∈ VPos μ) :
    distInt (‖u‖ ^ 2) < (10 : ℝ) ^ (-4 : ℤ) := by
  by_cases hu0 : u = 0
  · subst hu0; simp [distInt_zero]
  classical
  let ε : ℝ := min ((10 : ℝ) ^ (-10 : ℤ)) ((10 : ℝ) ^ (-5 : ℤ) / (2 * ‖u‖ + 1))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_le10 : ε ≤ (10 : ℝ) ^ (-10 : ℤ) := min_le_left _ _
  have hε_le_u : ε * (2 * ‖u‖ + 1) ≤ (10 : ℝ) ^ (-5 : ℤ) := by
    have h : ε ≤ (10 : ℝ) ^ (-5 : ℤ) / (2 * ‖u‖ + 1) := min_le_right _ _
    exact (le_div_iff₀ (by positivity)).mp h
  obtain ⟨k, L, i, i', j, j', hkR, hkdens, hkiso, hstep_p, hstep_z, hdu1, hdu2, hnot_ji,
    hExi_le, hExj_le⟩ := exists_step4_typical_quadruple h1 hφ hlim hu hu0 hε
  let Yk := Y (φ k)
  let Rk := R (φ k)
  let Nk : ℝ := (Yk.length : ℝ)
  have hNk_pos : 0 < Nk := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (h1.2.2.1 (φ k)))
  have hRk : 0 < Rk := h1.1 (φ k)
  let p := Yk[i]; let p' := Yk[i']; let z := Yk[j]; let z' := Yk[j']
  have hdist_zz'p : distInt (sqDistChange z z' p) ≤ 2 * eta0 := by
    by_contra hgt; push Not at hgt; exact hnot_ji ⟨j', hstep_z, hgt⟩
  let Iso : Finset (Fin Yk.length) := Finset.univ.filter fun m =>
    ∀ m' : Fin Yk.length, m' ≠ m → (85 / 100 : ℝ) < ‖Yk[m] - Yk[m']‖
  let Exi : Finset (Fin Yk.length) := Finset.univ.filter fun m => IsExceptionalPair Yk L i m
  let Exj : Finset (Fin Yk.length) := Finset.univ.filter fun m => IsExceptionalPair Yk L j m
  let Good : Finset (Fin Yk.length) := Iso.filter fun m =>
    ¬ IsExceptionalPair Yk L i m ∧ ¬ IsExceptionalPair Yk L j m
  have hGood_card : (6 / 10 : ℝ) * Nk ≤ (Good.card : ℝ) := by
    have hIso_sub : Iso ⊆ Good ∪ Exi ∪ Exj := by
      intro m hm
      by_cases h1 : IsExceptionalPair Yk L i m
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
      · by_cases h2 : IsExceptionalPair Yk L j m
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h1, h2⟩))
    have hcard_nat : Iso.card ≤ Good.card + Exi.card + Exj.card := by
      have h1 := Finset.card_le_card hIso_sub
      have h2 := Finset.card_union_le (Good ∪ Exi) Exj
      have h3 := Finset.card_union_le Good Exi
      omega
    have hcardR : (Iso.card : ℝ) ≤ (Good.card : ℝ) + (Exi.card : ℝ) + (Exj.card : ℝ) := by
      exact_mod_cast hcard_nat
    have hIso_card : (7 / 10 : ℝ) * Nk ≤ (Iso.card : ℝ) := hkiso
    have hExi_card : (Exi.card : ℝ) ≤ (1 / 100 : ℝ) * Nk := hExi_le
    have hExj_card : (Exj.card : ℝ) ≤ (1 / 100 : ℝ) * Nk := hExj_le
    linarith
  let b : E4 := (2 : ℝ) • ((z' - z) - (p' - p))
  let c₀ : ℝ := (‖p'‖ ^ 2 - ‖p‖ ^ 2) - (‖z'‖ ^ 2 - ‖z‖ ^ 2)
  have hb_norm : ‖b‖ ≤ 4 * ε := by
    have h1 : ‖(z' - z) - (p' - p)‖ ≤ 2 * ε := by
      have : (z' - z) - (p' - p) = ((z' - z) - u) - ((p' - p) - u) := by abel
      rw [this]; linarith [norm_sub_le ((z' - z) - u) ((p' - p) - u)]
    rw [norm_smul, Real.norm_of_nonneg two_pos.le]
    linarith
  have hGood_strip : ∀ m ∈ Good, distInt (⟪b, Yk[m]⟫ + c₀) ≤ 4 * eta0 := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hd_p : distInt (sqDistChange p p' Yk[m]) ≤ 2 * eta0 := by
      by_contra hgt; push Not at hgt; exact hm'.2.1 ⟨i', hstep_p, hgt⟩
    have hd_z : distInt (sqDistChange z z' Yk[m]) ≤ 2 * eta0 := by
      by_contra hgt; push Not at hgt; exact hm'.2.2 ⟨j', hstep_z, hgt⟩
    rw [← sqDistChange_sub_affine p p' z z' Yk[m]]
    linarith [distInt_sub_le (sqDistChange p p' Yk[m]) (sqDistChange z z' Yk[m])]
  have hbR'_lt : ‖b‖ * (Rk + 1) < (10 : ℝ) ^ (-5 : ℤ) := by
    by_contra hge
    push Not at hge
    have hb0 : b ≠ 0 := by
      intro hb0
      rw [hb0, norm_zero, zero_mul] at hge
      norm_num at hge
    let ω : ℝ := 4 * eta0 + (4 / 10 : ℝ) * ‖b‖
    have hω0 : 0 ≤ ω := by simp only [ω, eta0]; positivity
    have hω_hi : ω ≤ 2 * (10 : ℝ) ^ (-10 : ℤ) := by
      simp only [ω, eta0]
      have : ‖b‖ ≤ 4 * (10 : ℝ) ^ (-10 : ℤ) := by linarith
      norm_num at this ⊢; linarith
    have hball_sub : (⋃ m ∈ Good, Metric.ball Yk[m] (4 / 10 : ℝ)) ⊆
        {t ∈ Metric.ball (0 : E4) (Rk + 1) | distInt (⟪b, t⟫ + c₀) ≤ ω} := by
      intro t ht
      rw [Set.mem_iUnion₂] at ht
      obtain ⟨m, hm, htm⟩ := ht
      rw [Metric.mem_ball, dist_eq_norm] at htm
      have hYm : Yk[m] ∈ Metric.ball (0 : E4) Rk := h1.2.2.2.1 (φ k) m
      rw [Metric.mem_ball, dist_zero_right] at hYm
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        have : t = Yk[m] + (t - Yk[m]) := by abel
        rw [this]
        linarith [norm_add_le Yk[m] (t - Yk[m])]
      · have hdiff : |(⟪b, t⟫ + c₀) - (⟪b, Yk[m]⟫ + c₀)| ≤ (4 / 10 : ℝ) * ‖b‖ := by
          have : (⟪b, t⟫ + c₀) - (⟪b, Yk[m]⟫ + c₀) = ⟪b, t - Yk[m]⟫ := by
            rw [inner_sub_right]; ring
          rw [this]
          calc |⟪b, t - Yk[m]⟫|
              ≤ ‖b‖ * ‖t - Yk[m]‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖b‖ * (4 / 10 : ℝ) := mul_le_mul_of_nonneg_left htm.le (norm_nonneg b)
            _ = (4 / 10 : ℝ) * ‖b‖ := mul_comm _ _
        have habs := (abs_le.mp (abs_distInt_sub_distInt_le (⟪b, t⟫ + c₀) (⟪b, Yk[m]⟫ + c₀))).2
        simp only [ω]
        linarith [hGood_strip m hm]
    have hpw : Set.PairwiseDisjoint (Good : Set (Fin Yk.length))
        (fun m => Metric.ball Yk[m] (4 / 10 : ℝ)) := by
      intro m₁ hm₁ m₂ hm₂ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro t ht₁ ht₂
      rw [Metric.mem_ball, dist_eq_norm] at ht₁ ht₂
      have hm₁_iso : m₁ ∈ Iso := (Finset.mem_filter.mp hm₁).1
      have hsep : (85 / 100 : ℝ) < ‖Yk[m₁] - Yk[m₂]‖ :=
        (Finset.mem_filter.mp hm₁_iso).2 m₂ hne.symm
      have htri : ‖Yk[m₁] - Yk[m₂]‖ ≤ ‖t - Yk[m₁]‖ + ‖t - Yk[m₂]‖ := by
        have : Yk[m₁] - Yk[m₂] = -(t - Yk[m₁]) + (t - Yk[m₂]) := by abel
        rw [this]
        calc ‖-(t - Yk[m₁]) + (t - Yk[m₂])‖
            ≤ ‖-(t - Yk[m₁])‖ + ‖t - Yk[m₂]‖ := norm_add_le _ _
          _ = ‖t - Yk[m₁]‖ + ‖t - Yk[m₂]‖ := by rw [norm_neg]
      linarith
    have hfin : volume {t ∈ Metric.ball (0 : E4) (Rk + 1) | distInt (⟪b, t⟫ + c₀) ≤ ω} ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono fun _ h => h.1)
    have hlhs := volume_disjoint_balls_le Good (fun m => Yk[m]) (4 / 10 : ℝ) _ hpw hball_sub hfin
    have hrhs := volume_ball_strip_le (c := (0 : E4)) (R' := Rk + 1) (β := c₀) hb0 (by linarith) hω0
    exact step4_strip_arith_contra hkR hkdens hGood_card (norm_pos_iff.mpr hb0) hge hω0 hω_hi
      (le_trans hlhs hrhs)
  have hGood_ne : Good.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hGood_card
    linarith
  obtain ⟨m₀, hm₀⟩ := hGood_ne
  let x₀ := Yk[m₀]
  have hp_ball : ‖p‖ < Rk := by
    have := h1.2.2.2.1 (φ k) i; rwa [Metric.mem_ball, dist_zero_right] at this
  have hx₀_ball : ‖x₀‖ < Rk := by
    have := h1.2.2.2.1 (φ k) m₀; rwa [Metric.mem_ball, dist_zero_right] at this
  have hpx₀ : ‖p - x₀‖ ≤ 2 * (Rk + 1) := by
    have : ‖p - x₀‖ ≤ ‖p‖ + ‖x₀‖ := norm_sub_le p x₀
    linarith
  have haff_diff : |(⟪b, p⟫ + c₀) - (⟪b, x₀⟫ + c₀)| < 2 * (10 : ℝ) ^ (-5 : ℤ) := by
    have : (⟪b, p⟫ + c₀) - (⟪b, x₀⟫ + c₀) = ⟪b, p - x₀⟫ := by rw [inner_sub_right]; ring
    rw [this]
    calc |⟪b, p - x₀⟫|
        ≤ ‖b‖ * ‖p - x₀‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖b‖ * (2 * (Rk + 1)) := mul_le_mul_of_nonneg_left hpx₀ (norm_nonneg b)
      _ = 2 * (‖b‖ * (Rk + 1)) := by ring
      _ < 2 * (10 : ℝ) ^ (-5 : ℤ) := by linarith
  have hdist_bp : distInt (⟪b, p⟫ + c₀) < 4 * eta0 + 2 * (10 : ℝ) ^ (-5 : ℤ) := by
    have habs := (abs_le.mp (abs_distInt_sub_distInt_le (⟪b, p⟫ + c₀) (⟪b, x₀⟫ + c₀))).2
    linarith [hGood_strip m₀ hm₀]
  have hdist_p'p : distInt (‖p' - p‖ ^ 2) < 6 * eta0 + 2 * (10 : ℝ) ^ (-5 : ℤ) := by
    have heq : ‖p' - p‖ ^ 2 = (⟪b, p⟫ + c₀) + sqDistChange z z' p := by
      rw [← sqDistChange_self p p', ← sqDistChange_sub_affine p p' z z' p]; ring
    rw [heq]
    have htri := distInt_add_le (⟪b, p⟫ + c₀) (sqDistChange z z' p)
    linarith
  have hnorm_sq_diff : |‖u‖ ^ 2 - ‖p' - p‖ ^ 2| ≤ (10 : ℝ) ^ (-5 : ℤ) := by
    have h1 : |‖u‖ - ‖p' - p‖| ≤ ε := by
      calc |‖u‖ - ‖p' - p‖| = |‖p' - p‖ - ‖u‖| := abs_sub_comm _ _
        _ ≤ ‖(p' - p) - u‖ := abs_norm_sub_norm_le _ _
        _ ≤ ε := hdu1.le
    have h2 : ‖u‖ + ‖p' - p‖ ≤ 2 * ‖u‖ + 1 := by
      have : ‖p' - p‖ ≤ ‖u‖ + ε := by
        have := (abs_le.mp h1).1; linarith
      have hε1 : ε ≤ 1 := le_trans hε_le10 (by norm_num)
      linarith
    have hfac : |‖u‖ ^ 2 - ‖p' - p‖ ^ 2| = |‖u‖ - ‖p' - p‖| * (‖u‖ + ‖p' - p‖) := by
      have : ‖u‖ ^ 2 - ‖p' - p‖ ^ 2 = (‖u‖ - ‖p' - p‖) * (‖u‖ + ‖p' - p‖) := by ring
      rw [this, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [hfac]
    calc |‖u‖ - ‖p' - p‖| * (‖u‖ + ‖p' - p‖)
        ≤ ε * (2 * ‖u‖ + 1) :=
          mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) hε.le
      _ ≤ (10 : ℝ) ^ (-5 : ℤ) := hε_le_u
  have habs := (abs_le.mp (abs_distInt_sub_distInt_le (‖u‖ ^ 2) (‖p' - p‖ ^ 2))).2
  have hbound : 6 * eta0 + 3 * (10 : ℝ) ^ (-5 : ℤ) < (10 : ℝ) ^ (-4 : ℤ) := by
    unfold eta0; norm_num
  linarith

/-! ## Step 5: Dense Separated Subsets and Exact Simultaneous Rounding (`δ = 0`) -/

/-- For every `R' ≥ 1`, `VPos μ` contains a mutually `0.85`-separated finite subset `S ⊂ B(c, R')`
of size at least `0.35 * vol(B_{R'})`. -/
private theorem exists_dense_separated_VPos
    {Y : ℕ → List E4} {R : ℕ → ℝ} {a : ℝ} {φ : ℕ → ℕ}
    {μ : Measure CountingConfig} {q : ℝ}
    (hlim : CompetitiveVagueLimit Y R a φ μ q)
    (hae : ∀ᵐ X ∂μ, ∀ x y : E4, X.mult x ≠ 0 → X.mult y ≠ 0 → x - y ∈ VPos μ)
    {R' : ℝ} (hR' : 1 ≤ R') :
    ∃ (c : E4) (S : Finset E4),
      (∀ x ∈ S, x ∈ VPos μ) ∧
      (∀ x ∈ S, x ∈ Metric.ball c R') ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (85 / 100 : ℝ) ≤ ‖x - y‖) ∧
      (35 / 100 : ℝ) * volume.real (Metric.ball (0 : E4) R') ≤ (S.card : ℝ) := by
  have hR'pos : 0 < R' := by linarith
  have : IsProbabilityMeasure μ := hlim.hweak.1
  let C : ℝ := (35 / 100 : ℝ) * volume.real (Metric.ball (0 : E4) R')
  have hexX : ∃ X : CountingConfig,
      (∀ x y : E4, X.mult x ≠ 0 → X.mult y ≠ 0 → x - y ∈ VPos μ) ∧
      C ≤ (isolatedCountInBall X R' : ℝ) := by
    by_contra hall
    push Not at hall
    let g : CountingConfig → ℝ := fun X => C - (isolatedCountInBall X R' : ℝ)
    have hg_pos_ae : ∀ᵐ X ∂μ, 0 < g X := hae.mono fun X hX => sub_pos.mpr (hall X hX)
    have hg_nn_ae : 0 ≤ᵐ[μ] g := hg_pos_ae.mono fun _ h => h.le
    have hg_int : Integrable g μ := (integrable_const C).sub (hlim.hintegrable_iso R' hR'pos)
    have hsupp_pos : 0 < μ (Function.support g) := by
      have hcompl : μ (Function.support g)ᶜ = 0 := by
        refine measure_mono_null (t := {X | ¬ 0 < g X}) ?_ (ae_iff.mp hg_pos_ae)
        intro X hX hpos
        exact hX hpos.ne'
      have huniv : μ Set.univ ≤ μ (Function.support g) + μ (Function.support g)ᶜ := by
        rw [← Set.union_compl_self (Function.support g)]
        exact measure_union_le _ _
      rw [measure_univ, hcompl, add_zero] at huniv
      exact lt_of_lt_of_le zero_lt_one huniv
    have hint_pos : 0 < ∫ X, g X ∂μ :=
      (integral_pos_iff_support_of_nonneg_ae hg_nn_ae hg_int).mpr hsupp_pos
    have hint_eq : ∫ X, g X ∂μ = C - ∫ X, (isolatedCountInBall X R' : ℝ) ∂μ := by
      simp only [g]
      rw [integral_sub (integrable_const C) (hlim.hintegrable_iso R' hR'pos), integral_const]
      simp
    simp only [C] at hint_eq
    linarith [hlim.hisolated_stat R' hR'pos]
  obtain ⟨X, hXdiff, hXiso⟩ := hexX
  classical
  let T : Finset E4 := (X.locallyFinite R').toFinset.filter fun x =>
    X.mult x = 1 ∧ ∀ y : E4, y ≠ x → X.mult y ≠ 0 → (85 / 100 : ℝ) ≤ ‖y - x‖
  have hT_card : (T.card : ℝ) = (isolatedCountInBall X R' : ℝ) := by
    unfold isolatedCountInBall; congr 1
  have hvolR'_pos : 0 < volume.real (Metric.ball (0 : E4) R') :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hR'pos).ne' measure_ball_lt_top.ne
  have hT_ne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hT_card
    have : 0 < C := by positivity
    linarith
  obtain ⟨x₀, hx₀T⟩ := hT_ne
  have hx₀_mult : X.mult x₀ ≠ 0 := by
    have h := (Finset.mem_filter.mp hx₀T).2.1; omega
  let S : Finset E4 := T.image fun x => x - x₀
  refine ⟨-x₀, S, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨x, hxT, rfl⟩ := hu
    have hx_mult : X.mult x ≠ 0 := by
      have h := (Finset.mem_filter.mp hxT).2.1; omega
    exact hXdiff x x₀ hx_mult hx₀_mult
  · intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨x, hxT, rfl⟩ := hu
    have hxball : x ∈ Metric.ball (0 : E4) R' :=
      ((X.locallyFinite R').mem_toFinset.mp (Finset.mem_filter.mp hxT).1).1
    rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, sub_add_cancel]
    rwa [Metric.mem_ball, dist_zero_right] at hxball
  · intro u hu v hv huv
    rw [Finset.mem_image] at hu hv
    obtain ⟨x, hxT, rfl⟩ := hu
    obtain ⟨y, hyT, rfl⟩ := hv
    have hxy : x ≠ y := fun h => huv (by rw [h])
    have hx_mult : X.mult x ≠ 0 := by have := (Finset.mem_filter.mp hxT).2.1; omega
    have hsep := (Finset.mem_filter.mp hyT).2.2 x hxy hx_mult
    have heq : (x - x₀) - (y - x₀) = x - y := by abel
    rw [heq]; exact hsep
  · have hinj : Function.Injective (fun x : E4 => x - x₀) := fun a b h => sub_left_inj.mp h
    rw [Finset.card_image_of_injective T hinj, hT_card]
    exact hXiso

/-- Packing contradiction for `M` translates of a dense subset of `VPos μ` (parameterized by `M`
to avoid reducing `2 * 10^9` inside `Fin M`). -/
private theorem packing_translates_contra
    (M : ℕ) (hM_val : (M : ℝ) = 2 * (10 : ℝ) ^ (9 : ℕ))
    {V : Set E4} {u₀ : E4}
    (hdisj : ∀ (j₁ j₂ : Fin M) (x₁ x₂ : E4), x₁ ∈ V → x₂ ∈ V → j₁ ≠ j₂ →
      x₁ + ((5 * (j₁ : ℕ) : ℤ) : ℝ) • u₀ ≠ x₂ + ((5 * (j₂ : ℕ) : ℤ) : ℝ) • u₀)
    (hsep : ∀ (j₁ j₂ : Fin M) (x₁ x₂ : E4), x₁ ∈ V → x₂ ∈ V →
      x₁ + ((5 * (j₁ : ℕ) : ℤ) : ℝ) • u₀ ≠ x₂ + ((5 * (j₂ : ℕ) : ℤ) : ℝ) • u₀ →
      (1 / 100 : ℝ) < ‖(x₁ + ((5 * (j₁ : ℕ) : ℤ) : ℝ) • u₀) -
        (x₂ + ((5 * (j₂ : ℕ) : ℤ) : ℝ) • u₀)‖)
    (hdense : ∀ R' : ℝ, 1 ≤ R' → ∃ (c : E4) (S : Finset E4),
      (∀ x ∈ S, x ∈ V) ∧ (∀ x ∈ S, x ∈ Metric.ball c R') ∧
      (35 / 100 : ℝ) * volume.real (Metric.ball (0 : E4) R') ≤ (S.card : ℝ)) :
    False := by
  classical
  let Cshift : ℝ := 5 * (M : ℝ) * ‖u₀‖ + 1
  let R' : ℝ := max 1000 (1000 * Cshift)
  have hR'_ge1 : 1 ≤ R' := le_trans (by norm_num) (le_max_left _ _)
  have hR'_geC : 1000 * Cshift ≤ R' := le_max_right _ _
  obtain ⟨c, S, hS_V, hS_ball, hS_card⟩ := hdense R' hR'_ge1
  let f : Fin M × E4 → E4 := fun p => p.2 + ((5 * (p.1 : ℕ) : ℤ) : ℝ) • u₀
  let T : Finset E4 := (Finset.univ ×ˢ S).image f
  have hf_inj : Set.InjOn f (Finset.univ ×ˢ S : Finset (Fin M × E4)) := by
    rintro ⟨j₁, x₁⟩ h₁ ⟨j₂, x₂⟩ h₂ heq
    simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ,
      Finset.mem_coe, true_and] at h₁ h₂
    have hj : j₁ = j₂ := by
      by_contra hjne
      exact hdisj j₁ j₂ x₁ x₂ (hS_V x₁ h₁) (hS_V x₂ h₂) hjne heq
    subst hj
    have hx : x₁ = x₂ := add_right_cancel heq
    rw [hx]
  have hT_card : T.card = M * S.card := by
    rw [Finset.card_image_of_injOn hf_inj, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hT_pw : Set.PairwiseDisjoint (T : Set E4) (fun z => Metric.ball z (1 / 200 : ℝ)) := by
    intro z₁ hz₁ z₂ hz₂ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    rw [Metric.mem_ball, dist_eq_norm] at ht₁ ht₂
    rw [Finset.mem_coe, Finset.mem_image] at hz₁ hz₂
    obtain ⟨⟨j₁, x₁⟩, hm₁, rfl⟩ := hz₁
    obtain ⟨⟨j₂, x₂⟩, hm₂, rfl⟩ := hz₂
    have hsep12 := hsep j₁ j₂ x₁ x₂ (hS_V x₁ (Finset.mem_product.mp hm₁).2)
      (hS_V x₂ (Finset.mem_product.mp hm₂).2) hne
    have htri : ‖f (j₁, x₁) - f (j₂, x₂)‖ ≤ ‖t - f (j₁, x₁)‖ + ‖t - f (j₂, x₂)‖ := by
      have : f (j₁, x₁) - f (j₂, x₂) = -(t - f (j₁, x₁)) + (t - f (j₂, x₂)) := by abel
      rw [this]
      calc ‖-(t - f (j₁, x₁)) + (t - f (j₂, x₂))‖
          ≤ ‖-(t - f (j₁, x₁))‖ + ‖t - f (j₂, x₂)‖ := norm_add_le _ _
        _ = ‖t - f (j₁, x₁)‖ + ‖t - f (j₂, x₂)‖ := by rw [norm_neg]
    linarith
  have hT_sub_ball : (⋃ z ∈ T, Metric.ball z (1 / 200 : ℝ)) ⊆ Metric.ball c (R' + Cshift) := by
    intro t ht
    rw [Set.mem_iUnion₂] at ht
    obtain ⟨z, hzT, htz⟩ := ht
    rw [Finset.mem_image] at hzT
    obtain ⟨⟨j, x⟩, hmem, rfl⟩ := hzT
    have hxc := hS_ball x (Finset.mem_product.mp hmem).2
    rw [Metric.mem_ball, dist_eq_norm] at htz hxc ⊢
    have hshift_le : ‖((5 * (j : ℕ) : ℤ) : ℝ) • u₀‖ ≤ 5 * (M : ℝ) * ‖u₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hj : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast j.2.le
      push_cast
      nlinarith [norm_nonneg u₀]
    have htri : ‖t - c‖ ≤ ‖t - f (j, x)‖ + ‖x - c‖ + ‖((5 * (j : ℕ) : ℤ) : ℝ) • u₀‖ := by
      have : t - c = (t - f (j, x)) + (x - c) + ((5 * (j : ℕ) : ℤ) : ℝ) • u₀ := by
        simp only [f]; abel
      rw [this]
      calc _ ≤ ‖(t - f (j, x)) + (x - c)‖ + ‖((5 * (j : ℕ) : ℤ) : ℝ) • u₀‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    simp only [Cshift]
    linarith
  have hvol_pack := volume_disjoint_balls_le T id (1 / 200 : ℝ) (Metric.ball c (R' + Cshift))
    hT_pw hT_sub_ball measure_ball_lt_top.ne
  rw [show volume.real (Metric.ball c (R' + Cshift)) = volume.real (Metric.ball (0 : E4) (R' + Cshift))
    by simp only [Measure.real, volume_ball_E4_center]] at hvol_pack
  have hvol1 : (9 / 2 : ℝ) ≤ volume.real (Metric.ball (0 : E4) 1) := volume_real_ball_E4_one_ge
  have hvolR' : volume.real (Metric.ball (0 : E4) R') = R' ^ 4 * volume.real (Metric.ball (0 : E4) 1) :=
    volume_real_ball_E4 (by linarith)
  have hvolRC : volume.real (Metric.ball (0 : E4) (R' + Cshift)) =
      (R' + Cshift) ^ 4 * volume.real (Metric.ball (0 : E4) 1) :=
    volume_real_ball_E4 (by positivity)
  have hvol200 : volume.real (Metric.ball (0 : E4) (1 / 200 : ℝ)) =
      (1 / 200 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) 1) :=
    volume_real_ball_E4 (by norm_num)
  rw [hT_card, Nat.cast_mul, hvol200, hvolRC] at hvol_pack
  have hlhs : (M : ℝ) * ((35 / 100 : ℝ) * (R' ^ 4 * volume.real (Metric.ball (0 : E4) 1))) *
      ((1 / 200 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) 1)) ≤
      (M : ℝ) * (S.card : ℝ) * ((1 / 200 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) 1)) := by
    rw [← hvolR']; gcongr
  have hRC_le : (R' + Cshift) ^ 4 ≤ (1001 / 1000 : ℝ) ^ 4 * R' ^ 4 := by
    have : R' + Cshift ≤ (1001 / 1000 : ℝ) * R' := by linarith
    calc (R' + Cshift) ^ 4 ≤ ((1001 / 1000 : ℝ) * R') ^ 4 :=
          pow_le_pow_left₀ (by positivity) this 4
      _ = (1001 / 1000 : ℝ) ^ 4 * R' ^ 4 := by rw [mul_pow]
  have hcomb : (M : ℝ) * (35 / 100 : ℝ) * (1 / 200 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) 1) ≤
      (1001 / 1000 : ℝ) ^ 4 := by
    have hpos : 0 < R' ^ 4 * volume.real (Metric.ball (0 : E4) 1) := by positivity
    have h1 : ((M : ℝ) * (35 / 100 : ℝ) * (1 / 200 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) 1)) *
        (R' ^ 4 * volume.real (Metric.ball (0 : E4) 1)) ≤
        (1001 / 1000 : ℝ) ^ 4 * (R' ^ 4 * volume.real (Metric.ball (0 : E4) 1)) := by
      have hle1 : ((M : ℝ) * (35 / 100 : ℝ) * (1 / 200 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) 1)) *
          (R' ^ 4 * volume.real (Metric.ball (0 : E4) 1)) ≤
          (R' + Cshift) ^ 4 * volume.real (Metric.ball (0 : E4) 1) := by linarith
      have hle2 : (R' + Cshift) ^ 4 * volume.real (Metric.ball (0 : E4) 1) ≤
          (1001 / 1000 : ℝ) ^ 4 * R' ^ 4 * volume.real (Metric.ball (0 : E4) 1) := by gcongr
      linarith
    exact le_of_mul_le_mul_right h1 hpos
  have hcontra : (1001 / 1000 : ℝ) ^ 4 <
      (M : ℝ) * (35 / 100 : ℝ) * (1 / 200 : ℝ) ^ 4 * (9 / 2 : ℝ) := by
    rw [hM_val]; norm_num
  have hge_92 : (M : ℝ) * (35 / 100 : ℝ) * (1 / 200 : ℝ) ^ 4 * (9 / 2 : ℝ) ≤
      (M : ℝ) * (35 / 100 : ℝ) * (1 / 200 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) 1) := by
    gcongr
  linarith

/-- §3 Exact simultaneous rounding: `2 * ⟪u, v⟫ ∈ ℤ` for all `u, v ∈ VPos μ`. -/
private theorem two_inner_int_of_mem_VPos
    {Y : ℕ → List E4} {R : ℕ → ℝ} {a : ℝ} {φ : ℕ → ℕ}
    {μ : Measure CountingConfig} {q : ℝ}
    (h1 : SatisfiesHyp1 Y R) (hφ : StrictMono φ)
    (hlim : CompetitiveVagueLimit Y R a φ μ q)
    (hae : ∀ᵐ X ∂μ, ∀ x y : E4, X.mult x ≠ 0 → X.mult y ≠ 0 → x - y ∈ VPos μ) :
    ∀ u ∈ VPos μ, ∀ v ∈ VPos μ, ∃ k : ℤ, 2 * ⟪u, v⟫ = (k : ℝ) := by
  let DSet : Set ℝ := {r : ℝ | ∃ u ∈ VPos μ, ∃ v ∈ VPos μ, r = distInt (2 * ⟪u, v⟫)}
  have hD_ne : DSet.Nonempty := ⟨0, 0, Or.inl rfl, 0, Or.inl rfl, by simp [distInt_zero]⟩
  have hD_ub : ∀ r ∈ DSet, r ≤ 4 * eta0 := by
    rintro r ⟨u, hu, v, hv, rfl⟩
    exact mixed_inner_distInt_le h1 hφ hlim hu hv
  have hD_bdd : BddAbove DSet := ⟨4 * eta0, hD_ub⟩
  let δ : ℝ := sSup DSet
  have hδ_le : δ ≤ 4 * eta0 := csSup_le hD_ne hD_ub
  have hδ_nn : 0 ≤ δ := le_csSup hD_bdd ⟨0, Or.inl rfl, 0, Or.inl rfl, by simp [distInt_zero]⟩
  have hle_δ : ∀ u ∈ VPos μ, ∀ v ∈ VPos μ, distInt (2 * ⟪u, v⟫) ≤ δ :=
    fun u hu v hv => le_csSup hD_bdd ⟨u, hu, v, hv, rfl⟩
  have hδ_zero : δ = 0 := by
    by_contra hδ_ne
    have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ_ne)
    obtain ⟨r₀, ⟨u₀, hu₀, v₀, hv₀, rfl⟩, hr₀⟩ :=
      exists_lt_of_lt_csSup hD_ne (show δ / 2 < δ by linarith)
    have hM_exists : ∃ M : ℕ, M = 2 * 10 ^ 9 := ⟨2 * 10 ^ 9, rfl⟩
    obtain ⟨M, hM_eq⟩ := hM_exists
    have hM_real : (M : ℝ) = 2 * (10 : ℝ) ^ (9 : ℕ) := by rw [hM_eq]; norm_num
    -- (A) Translates for distinct j are disjoint
    have hdisj : ∀ (j₁ j₂ : Fin M) (x₁ x₂ : E4), x₁ ∈ VPos μ → x₂ ∈ VPos μ → j₁ ≠ j₂ →
        x₁ + ((5 * (j₁ : ℕ) : ℤ) : ℝ) • u₀ ≠ x₂ + ((5 * (j₂ : ℕ) : ℤ) : ℝ) • u₀ := by
      intro j₁ j₂ x₁ x₂ hx₁ hx₂ hjne heq
      let m : ℤ := 5 * ((j₁ : ℤ) - (j₂ : ℤ))
      have hm_eq : (m : ℝ) • u₀ = x₂ - x₁ := by
        have h1 : ((5 * (j₁ : ℕ) : ℤ) : ℝ) • u₀ - ((5 * (j₂ : ℕ) : ℤ) : ℝ) • u₀ = x₂ - x₁ := by
          rw [← sub_eq_zero] at heq ⊢
          have : (((5 * (j₁ : ℕ) : ℤ) : ℝ) • u₀ - ((5 * (j₂ : ℕ) : ℤ) : ℝ) • u₀) - (x₂ - x₁) =
              (x₁ + ((5 * (j₁ : ℕ) : ℤ) : ℝ) • u₀) - (x₂ + ((5 * (j₂ : ℕ) : ℤ) : ℝ) • u₀) := by abel
          rw [this, heq]
        rw [← sub_smul] at h1
        have hmcast : (m : ℝ) = ((5 * (j₁ : ℕ) : ℤ) : ℝ) - ((5 * (j₂ : ℕ) : ℤ) : ℝ) := by
          simp only [m]; push_cast; ring
        rwa [hmcast]
      have hinner : (m : ℝ) * (2 * ⟪u₀, v₀⟫) = 2 * ⟪x₂, v₀⟫ - 2 * ⟪x₁, v₀⟫ := by
        have h := congrArg (fun w : E4 => 2 * ⟪w, v₀⟫) hm_eq
        simp only [inner_smul_left, conj_trivial, inner_sub_left] at h
        linarith
      have hm_abs_ge : (5 : ℝ) ≤ |(m : ℝ)| := by
        have hjneZ : (j₁ : ℤ) ≠ (j₂ : ℤ) := fun h => hjne (Fin.ext (by exact_mod_cast h))
        have h1 : (1 : ℤ) ≤ |(j₁ : ℤ) - (j₂ : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hjneZ)
        have h5 : (5 : ℤ) ≤ |m| := by
          simp only [m, abs_mul]; norm_num; omega
        have : (5 : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast h5
        simpa [Int.cast_abs] using this
      have hm_abs_le : |(m : ℝ)| ≤ (10 : ℝ) ^ (10 : ℕ) := by
        have hj1 : (j₁ : ℕ) < M := j₁.2
        have hj2 : (j₂ : ℕ) < M := j₂.2
        have hmZ : |m| ≤ 5 * (M : ℤ) := by
          simp only [m, abs_mul]
          have : |(j₁ : ℤ) - (j₂ : ℤ)| ≤ (M : ℤ) := by
            rw [abs_le]; constructor <;> omega
          have h5 : |(5 : ℤ)| = 5 := by norm_num
          rw [h5]; omega
        have : ((|m| : ℤ) : ℝ) ≤ ((5 * (M : ℤ) : ℤ) : ℝ) := by exact_mod_cast hmZ
        simp only [Int.cast_abs, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hM_real] at this
        norm_num at this ⊢
        linarith
      have hsmall : |(m : ℝ)| * distInt (2 * ⟪u₀, v₀⟫) ≤ 1 / 2 := by
        have hδ_hi : δ ≤ 4 * (10 : ℝ) ^ (-14 : ℤ) := hδ_le
        have hdist_le : distInt (2 * ⟪u₀, v₀⟫) ≤ δ := hle_δ u₀ hu₀ v₀ hv₀
        calc |(m : ℝ)| * distInt (2 * ⟪u₀, v₀⟫)
            ≤ (10 : ℝ) ^ (10 : ℕ) * (4 * (10 : ℝ) ^ (-14 : ℤ)) :=
              mul_le_mul hm_abs_le (le_trans hdist_le hδ_hi) (distInt_nonneg _) (by positivity)
          _ ≤ 1 / 2 := by norm_num
      have hlhs : (5 / 2 : ℝ) * δ < distInt ((m : ℝ) * (2 * ⟪u₀, v₀⟫)) := by
        rw [distInt_int_mul_of_le_half hsmall]
        nlinarith
      have hrhs : distInt (2 * ⟪x₂, v₀⟫ - 2 * ⟪x₁, v₀⟫) ≤ 2 * δ := by
        linarith [distInt_sub_le (2 * ⟪x₂, v₀⟫) (2 * ⟪x₁, v₀⟫),
          hle_δ x₂ hx₂ v₀ hv₀, hle_δ x₁ hx₁ v₀ hv₀]
      rw [hinner] at hlhs
      linarith
    -- (B) Distinct translates are separated by > 1/100
    have hsep : ∀ (j₁ j₂ : Fin M) (x₁ x₂ : E4), x₁ ∈ VPos μ → x₂ ∈ VPos μ →
        x₁ + ((5 * (j₁ : ℕ) : ℤ) : ℝ) • u₀ ≠ x₂ + ((5 * (j₂ : ℕ) : ℤ) : ℝ) • u₀ →
        (1 / 100 : ℝ) < ‖(x₁ + ((5 * (j₁ : ℕ) : ℤ) : ℝ) • u₀) -
          (x₂ + ((5 * (j₂ : ℕ) : ℤ) : ℝ) • u₀)‖ := by
      intro j₁ j₂ x₁ x₂ hx₁ hx₂ hne
      by_contra hle
      push Not at hle
      set w := (x₁ + ((5 * (j₁ : ℕ) : ℤ) : ℝ) • u₀) - (x₂ + ((5 * (j₂ : ℕ) : ℤ) : ℝ) • u₀)
      have hw0 : w ≠ 0 := sub_ne_zero.mpr hne
      have hw_norm : ‖w‖ ≤ 1 / 100 := hle
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hw_VPos : ∀ x ∈ VPos μ, distInt (2 * ⟪w, x⟫) ≤ (81 / 100000 : ℝ) := by
        intro x hx
        have hz_bd : ∀ (j : Fin M) (x' : E4), x' ∈ VPos μ →
            distInt (2 * ⟪x' + ((5 * (j : ℕ) : ℤ) : ℝ) • u₀, x⟫) ≤ (5 * (M : ℝ) + 1) * δ := by
          intro j x' hx'
          have heq : 2 * ⟪x' + ((5 * (j : ℕ) : ℤ) : ℝ) • u₀, x⟫ =
              2 * ⟪x', x⟫ + ((5 * (j : ℕ) : ℤ) : ℝ) * (2 * ⟪u₀, x⟫) := by
            rw [inner_add_left, inner_smul_left, conj_trivial]; ring
          rw [heq]
          have h1 := distInt_add_le (2 * ⟪x', x⟫) (((5 * (j : ℕ) : ℤ) : ℝ) * (2 * ⟪u₀, x⟫))
          have h2 := distInt_int_mul_le (5 * (j : ℕ) : ℤ) (2 * ⟪u₀, x⟫)
          have hj_le : |((5 * (j : ℕ) : ℤ) : ℝ)| ≤ 5 * (M : ℝ) := by
            rw [abs_of_nonneg (by positivity)]
            have : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast j.2.le
            push_cast; linarith
          have h3 : |((5 * (j : ℕ) : ℤ) : ℝ)| * distInt (2 * ⟪u₀, x⟫) ≤ 5 * (M : ℝ) * δ :=
            mul_le_mul hj_le (hle_δ u₀ hu₀ x hx) (distInt_nonneg _) (by positivity)
          have h4 := hle_δ x' hx' x hx
          linarith
        have heq : 2 * ⟪w, x⟫ =
            2 * ⟪x₁ + ((5 * (j₁ : ℕ) : ℤ) : ℝ) • u₀, x⟫ -
            2 * ⟪x₂ + ((5 * (j₂ : ℕ) : ℤ) : ℝ) • u₀, x⟫ := by
          simp only [w, inner_sub_left]; ring
        rw [heq]
        have htri := distInt_sub_le
          (2 * ⟪x₁ + ((5 * (j₁ : ℕ) : ℤ) : ℝ) • u₀, x⟫)
          (2 * ⟪x₂ + ((5 * (j₂ : ℕ) : ℤ) : ℝ) • u₀, x⟫)
        have h1 := hz_bd j₁ x₁ hx₁
        have h2 := hz_bd j₂ x₂ hx₂
        have hδ_hi : δ ≤ 4 * (10 : ℝ) ^ (-14 : ℤ) := hδ_le
        have hmul_δ : 2 * (5 * (M : ℝ) + 1) * δ ≤ 2 * (5 * (M : ℝ) + 1) * (4 * (10 : ℝ) ^ (-14 : ℤ)) :=
          mul_le_mul_of_nonneg_left hδ_hi (by positivity)
        have hnum : 2 * (5 * (M : ℝ) + 1) * (4 * (10 : ℝ) ^ (-14 : ℤ)) ≤ 81 / 100000 := by
          rw [hM_real]; norm_num
        have hsum_eq : (5 * (M : ℝ) + 1) * δ + (5 * (M : ℝ) + 1) * δ =
            2 * (5 * (M : ℝ) + 1) * δ := by ring
        exact le_trans htri (le_trans (add_le_add h1 h2) (le_trans (le_of_eq hsum_eq)
          (le_trans hmul_δ hnum)))
      let R' : ℝ := max 1000 (1000 / ‖w‖)
      have hR'_ge1000 : 1000 ≤ R' := le_max_left _ _
      have hR'_ge_w : 1000 / ‖w‖ ≤ R' := le_max_right _ _
      obtain ⟨c, S, hS_V, hS_ball, hS_sep, hS_card⟩ :=
        exists_dense_separated_VPos hlim hae (by linarith : (1 : ℝ) ≤ R')
      let ω : ℝ := (81 / 100000 : ℝ) + 8 / 1000
      have hω0 : 0 ≤ ω := by simp only [ω]; positivity
      let b : E4 := (2 : ℝ) • w
      have hb0 : b ≠ 0 := smul_ne_zero two_ne_zero hw0
      have hb_norm : ‖b‖ = 2 * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg two_pos.le]
      have hsub : (⋃ x ∈ S, Metric.ball x (4 / 10 : ℝ)) ⊆
          {t ∈ Metric.ball c (R' + 1) | distInt (⟪b, t⟫ + 0) ≤ ω} := by
        intro t ht
        rw [Set.mem_iUnion₂] at ht
        obtain ⟨x, hxS, htx⟩ := ht
        rw [Metric.mem_ball, dist_eq_norm] at htx
        have hxc := hS_ball x hxS
        rw [Metric.mem_ball, dist_eq_norm] at hxc
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm]
          have : t - c = (t - x) + (x - c) := by abel
          rw [this]; linarith [norm_add_le (t - x) (x - c)]
        · rw [add_zero]
          have hbx : ⟪b, x⟫ = 2 * ⟪w, x⟫ := by simp only [b, inner_smul_left, conj_trivial]
          have hdiff : |⟪b, t⟫ - 2 * ⟪w, x⟫| ≤ 8 / 1000 := by
            rw [← hbx, ← inner_sub_right]
            calc |⟪b, t - x⟫| ≤ ‖b‖ * ‖t - x‖ := abs_real_inner_le_norm _ _
              _ = 2 * ‖w‖ * ‖t - x‖ := by rw [hb_norm]
              _ ≤ 2 * (1 / 100) * (4 / 10) := by
                  have := mul_le_mul hw_norm htx.le (norm_nonneg _) (by positivity)
                  linarith
              _ = 8 / 1000 := by norm_num
          have habs := (abs_le.mp (abs_distInt_sub_distInt_le ⟪b, t⟫ (2 * ⟪w, x⟫))).2
          simp only [ω]
          linarith [hw_VPos x (hS_V x hxS)]
      have hpw : Set.PairwiseDisjoint (S : Set E4) (fun x => Metric.ball x (4 / 10 : ℝ)) := by
        intro x hx y hy hxy
        change Disjoint _ _
        rw [Set.disjoint_left]
        intro t htx hty
        rw [Metric.mem_ball, dist_eq_norm] at htx hty
        have hsep_xy := hS_sep x hx y hy hxy
        have htri : ‖x - y‖ ≤ ‖t - x‖ + ‖t - y‖ := by
          have : x - y = -(t - x) + (t - y) := by abel
          rw [this]
          calc ‖-(t - x) + (t - y)‖ ≤ ‖-(t - x)‖ + ‖t - y‖ := norm_add_le _ _
            _ = ‖t - x‖ + ‖t - y‖ := by rw [norm_neg]
        linarith
      have hfin : volume {t ∈ Metric.ball c (R' + 1) | distInt (⟪b, t⟫ + 0) ≤ ω} ≠ ⊤ :=
        ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono fun _ h => h.1)
      have hlhs := volume_disjoint_balls_le S id (4 / 10 : ℝ) _ hpw hsub hfin
      have hrhs := volume_ball_strip_le (c := c) (R' := R' + 1) (β := 0) hb0 (by linarith) hω0
      have hvol1 : (9 / 2 : ℝ) ≤ volume.real (Metric.ball (0 : E4) 1) := volume_real_ball_E4_one_ge
      have hvolR' : volume.real (Metric.ball (0 : E4) R') = R' ^ 4 * volume.real (Metric.ball (0 : E4) 1) :=
        volume_real_ball_E4 (by linarith)
      have hvolR'1 : volume.real (Metric.ball (0 : E4) (R' + 1)) =
          (R' + 1) ^ 4 * volume.real (Metric.ball (0 : E4) 1) :=
        volume_real_ball_E4 (by linarith)
      have hvol04 : volume.real (Metric.ball (0 : E4) (4 / 10 : ℝ)) =
          (4 / 10 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) 1) :=
        volume_real_ball_E4 (by norm_num)
      have hlhs_lo : (39 / 1000 : ℝ) * volume.real (Metric.ball (0 : E4) (R' + 1)) ≤
          (S.card : ℝ) * volume.real (Metric.ball (0 : E4) (4 / 10 : ℝ)) := by
        have hpow : (999 / 1000 : ℝ) ^ 4 * (R' + 1) ^ 4 ≤ R' ^ 4 := by
          have : (999 / 1000 : ℝ) * (R' + 1) ≤ R' := by linarith
          calc (999 / 1000 : ℝ) ^ 4 * (R' + 1) ^ 4 = ((999 / 1000 : ℝ) * (R' + 1)) ^ 4 := by
                rw [mul_pow]
            _ ≤ R' ^ 4 := pow_le_pow_left₀ (by positivity) this 4
        have h1 : (35 / 100 : ℝ) * volume.real (Metric.ball (0 : E4) R') *
            volume.real (Metric.ball (0 : E4) (4 / 10 : ℝ)) ≤
            (S.card : ℝ) * volume.real (Metric.ball (0 : E4) (4 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_right hS_card ENNReal.toReal_nonneg
        rw [hvolR', hvol04] at h1
        rw [hvolR'1, hvol04]
        have hconst : (39 / 1000 : ℝ) ≤ (35 / 100 : ℝ) * (999 / 1000 : ℝ) ^ 4 *
            (4 / 10 : ℝ) ^ 4 * (9 / 2 : ℝ) := by norm_num
        have hfac : (39 / 1000 : ℝ) ≤ (35 / 100 : ℝ) * (999 / 1000 : ℝ) ^ 4 *
            (4 / 10 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) 1) := by nlinarith
        have h2 : (39 / 1000 : ℝ) * ((R' + 1) ^ 4 * volume.real (Metric.ball (0 : E4) 1)) ≤
            (35 / 100 : ℝ) * (((999 / 1000 : ℝ) ^ 4 * (R' + 1) ^ 4) *
              volume.real (Metric.ball (0 : E4) 1)) *
              ((4 / 10 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) 1)) := by
          have hpos : 0 ≤ (R' + 1) ^ 4 * volume.real (Metric.ball (0 : E4) 1) := by positivity
          nlinarith
        have h3 : (35 / 100 : ℝ) * (((999 / 1000 : ℝ) ^ 4 * (R' + 1) ^ 4) *
              volume.real (Metric.ball (0 : E4) 1)) *
              ((4 / 10 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) 1)) ≤
            (35 / 100 : ℝ) * (R' ^ 4 * volume.real (Metric.ball (0 : E4) 1)) *
              ((4 / 10 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) 1)) := by
          gcongr
        linarith
      have hrhs_hi : 2 * ω * volume.real (Metric.ball (0 : E4) (R' + 1)) +
          32 * ω / ‖b‖ * (R' + 1) ^ 3 <
          (39 / 1000 : ℝ) * volume.real (Metric.ball (0 : E4) (R' + 1)) := by
        have h1000 : 1000 ≤ ‖w‖ * (R' + 1) := by
          have : 1000 ≤ ‖w‖ * R' := by
            have := (div_le_iff₀ hw_pos).mp hR'_ge_w
            linarith
          nlinarith
        have hinv : 1 / ‖b‖ ≤ (R' + 1) / 2000 := by
          rw [hb_norm, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have hR4 : (R' + 1) ^ 4 ≤ volume.real (Metric.ball (0 : E4) (R' + 1)) / (9 / 2 : ℝ) := by
          rw [hvolR'1, le_div_iff₀ (by norm_num)]
          nlinarith [pow_nonneg (show 0 ≤ R' + 1 by linarith) 4]
        have hterm2 : 32 * ω / ‖b‖ * (R' + 1) ^ 3 ≤
            (32 * ω / 9000) * volume.real (Metric.ball (0 : E4) (R' + 1)) := by
          calc 32 * ω / ‖b‖ * (R' + 1) ^ 3
              = 32 * ω * (1 / ‖b‖) * (R' + 1) ^ 3 := by ring
            _ ≤ 32 * ω * ((R' + 1) / 2000) * (R' + 1) ^ 3 := by gcongr
            _ = (32 * ω / 2000) * (R' + 1) ^ 4 := by ring
            _ ≤ (32 * ω / 2000) * (volume.real (Metric.ball (0 : E4) (R' + 1)) / (9 / 2 : ℝ)) := by
                gcongr
            _ = (32 * ω / 9000) * volume.real (Metric.ball (0 : E4) (R' + 1)) := by ring
        have hvol_pos : 0 < volume.real (Metric.ball (0 : E4) (R' + 1)) := by
          rw [hvolR'1]; positivity
        have hcoef : 2 * ω + 32 * ω / 9000 < 39 / 1000 := by simp only [ω]; norm_num
        nlinarith
      linarith
    -- (C) Packing contradiction
    exact packing_translates_contra M hM_real hdisj hsep fun R' hR' => by
      obtain ⟨c, S, h1, h2, _, h4⟩ := exists_dense_separated_VPos hlim hae hR'
      exact ⟨c, S, h1, h2, h4⟩
  intro u hu v hv
  have h0 : distInt (2 * ⟪u, v⟫) = 0 :=
    le_antisymm (by rw [← hδ_zero]; exact hle_δ u hu v hv) (distInt_nonneg _)
  exact (distInt_eq_zero_iff _).mp h0

/-! ## Step 6: Main Theorem `common_lattice_proof` -/

/-- §3 Common lattice recovery: from `SatisfiesHyp1` and `CompetitiveVagueLimit`, there exists a
full discrete lattice `L ⊂ ℝ⁴` with integral squared norms containing all pair differences of
`μ`-almost every configuration. -/
theorem common_lattice_proof
    {Y : ℕ → List E4} {R : ℕ → ℝ} {a : ℝ} {φ : ℕ → ℕ}
    {μ : Measure CountingConfig} {q : ℝ}
    (ha : 0 < a) (h1 : SatisfiesHyp1 Y R) (hφ : StrictMono φ)
    (hlim : CompetitiveVagueLimit Y R a φ μ q) :
    ∃ (L : Submodule ℤ E4) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      HasIntegralSqNorms L ∧
      ∀ᵐ X ∂μ, ∀ x y : E4, X.mult x ≠ 0 → X.mult y ≠ 0 → x - y ∈ L := by
  have _ := ha
  have hae : ∀ᵐ X ∂μ, ∀ x y : E4, X.mult x ≠ 0 → X.mult y ≠ 0 → x - y ∈ VPos μ :=
    ae_diff_mem_VPos μ
  have h2inner : ∀ u ∈ VPos μ, ∀ v ∈ VPos μ, ∃ k : ℤ, 2 * ⟪u, v⟫ = (k : ℝ) :=
    two_inner_int_of_mem_VPos h1 hφ hlim hae
  have hsq_VPos : ∀ u ∈ VPos μ, ∃ n : ℤ, ‖u‖ ^ 2 = (n : ℝ) := by
    intro u hu
    obtain ⟨k, hk⟩ := h2inner u hu u hu
    rw [real_inner_self_eq_norm_sq] at hk
    rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨m, ?_⟩
      rw [hm] at hk; push_cast at hk; linarith
    · exfalso
      have hhalf : ‖u‖ ^ 2 = (1 / 2 : ℝ) + (m : ℝ) := by
        rw [hm] at hk; push_cast at hk; linarith
      have hdist : distInt (‖u‖ ^ 2) = 1 / 2 := by
        rw [hhalf, distInt_add_int, distInt_half]
      have hlt := sq_norm_distInt_lt h1 hφ hlim hu
      rw [hdist] at hlt
      norm_num at hlt
  let Λ : Submodule ℤ E4 := Submodule.span ℤ (VPos μ)
  have h2inner_L1 : ∀ x ∈ Λ, ∀ v ∈ VPos μ, ∃ k : ℤ, 2 * ⟪x, v⟫ = (k : ℝ) := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro u hu v hv; exact h2inner u hu v hv
    · intro v _; exact ⟨0, by simp⟩
    · intro x y _ _ ihx ihy v hv
      obtain ⟨kx, hkx⟩ := ihx v hv
      obtain ⟨ky, hky⟩ := ihy v hv
      refine ⟨kx + ky, ?_⟩
      rw [inner_add_left]; push_cast; linarith
    · intro c x _ ihx v hv
      obtain ⟨kx, hkx⟩ := ihx v hv
      refine ⟨c * kx, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_left, conj_trivial]
      push_cast
      calc 2 * ((c : ℝ) * ⟪x, v⟫) = (c : ℝ) * (2 * ⟪x, v⟫) := by ring
        _ = (c : ℝ) * (kx : ℝ) := by rw [hkx]
  have h2inner_L : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ k : ℤ, 2 * ⟪x, y⟫ = (k : ℝ) := by
    intro x hx y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro v hv; exact h2inner_L1 x hx v hv
    · exact ⟨0, by simp⟩
    · intro y₁ y₂ _ _ ih1 ih2
      obtain ⟨k1, hk1⟩ := ih1
      obtain ⟨k2, hk2⟩ := ih2
      refine ⟨k1 + k2, ?_⟩
      rw [inner_add_right]; push_cast; linarith
    · intro c y₁ _ ih1
      obtain ⟨k1, hk1⟩ := ih1
      refine ⟨c * k1, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_right]
      push_cast
      calc 2 * ((c : ℝ) * ⟪x, y₁⟫) = (c : ℝ) * (2 * ⟪x, y₁⟫) := by ring
        _ = (c : ℝ) * (k1 : ℝ) := by rw [hk1]
  have hint_sq : HasIntegralSqNorms Λ := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro u hu; exact hsq_VPos u hu
    · exact ⟨0, by simp⟩
    · intro x y hx' hy' ihx ihy
      obtain ⟨nx, hnx⟩ := ihx
      obtain ⟨ny, hny⟩ := ihy
      obtain ⟨kxy, hkxy⟩ := h2inner_L x hx' y hy'
      refine ⟨nx + kxy + ny, ?_⟩
      rw [norm_add_sq_real]; push_cast; linarith
    · intro c x _ ihx
      obtain ⟨nx, hnx⟩ := ihx
      refine ⟨c ^ 2 * nx, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      push_cast; nlinarith
  have hdisc : DiscreteTopology Λ := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    have heq : ({(0 : Λ)} : Set Λ) = Metric.ball (0 : Λ) 1 := by
      ext ⟨x, hx⟩
      simp only [Set.mem_singleton_iff, Metric.mem_ball, dist_zero_right]
      constructor
      · intro h0; rw [h0]; simp
      · intro hlt
        by_contra hne
        have hxne : x ≠ 0 := fun h => hne (Subtype.ext h)
        obtain ⟨n, hn⟩ := hint_sq x hx
        have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxne)
        have hn_pos : (0 : ℤ) < n := by
          have : (0 : ℝ) < (n : ℝ) := by linarith
          exact_mod_cast this
        have hge1 : (1 : ℝ) ≤ ‖x‖ ^ 2 := by
          have : (1 : ℤ) ≤ n := by omega
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        change ‖x‖ < 1 at hlt
        nlinarith [norm_nonneg x]
    rw [heq]
    exact Metric.isOpen_ball
  have hlat : IsZLattice ℝ Λ := by
    refine ⟨?_⟩
    by_contra hne_top
    let W : Submodule ℝ E4 := Submodule.span ℝ (Λ : Set E4)
    have hW_ne : W ≠ ⊤ := hne_top
    have hW_orth_ne : Wᗮ ≠ ⊥ := by
      intro hbot
      apply hW_ne
      rw [← Submodule.orthogonal_orthogonal W, hbot, Submodule.bot_orthogonal_eq_top]
    obtain ⟨b, hbW, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_orth_ne
    let e : E4 := (‖b‖⁻¹) • b
    have he_norm : ‖e‖ = 1 := by
      simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb0)]
    have he_orth : ∀ x ∈ VPos μ, ⟪e, x⟫ = 0 := by
      intro x hx
      have hxW : x ∈ W := Submodule.subset_span (Submodule.subset_span hx)
      have hxb : ⟪x, b⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hxW hbW
      rw [real_inner_comm] at hxb
      simp [e, inner_smul_left, hxb]
    let R' : ℝ := 1000
    obtain ⟨c, S, hS_V, hS_ball, hS_sep, hS_card⟩ :=
      exists_dense_separated_VPos hlim hae (by norm_num : (1 : ℝ) ≤ R')
    have hsub : (⋃ x ∈ S, Metric.ball x (4 / 10 : ℝ)) ⊆
        {t ∈ Metric.ball c (R' + 1) | |⟪e, t⟫| ≤ 4 / 10} := by
      intro t ht
      rw [Set.mem_iUnion₂] at ht
      obtain ⟨x, hxS, htx⟩ := ht
      rw [Metric.mem_ball, dist_eq_norm] at htx
      have hxc := hS_ball x hxS
      rw [Metric.mem_ball, dist_eq_norm] at hxc
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have : t - c = (t - x) + (x - c) := by abel
        rw [this]; linarith [norm_add_le (t - x) (x - c)]
      · have hinner : ⟪e, t⟫ = ⟪e, t - x⟫ := by
          rw [inner_sub_right, he_orth x (hS_V x hxS), sub_zero]
        rw [hinner]
        calc |⟪e, t - x⟫| ≤ ‖e‖ * ‖t - x‖ := abs_real_inner_le_norm _ _
          _ = ‖t - x‖ := by rw [he_norm, one_mul]
          _ ≤ 4 / 10 := htx.le
    have hpw : Set.PairwiseDisjoint (S : Set E4) (fun x => Metric.ball x (4 / 10 : ℝ)) := by
      intro x hx y hy hxy
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro t htx hty
      rw [Metric.mem_ball, dist_eq_norm] at htx hty
      have hsep_xy := hS_sep x hx y hy hxy
      have htri : ‖x - y‖ ≤ ‖t - x‖ + ‖t - y‖ := by
        have : x - y = -(t - x) + (t - y) := by abel
        rw [this]
        calc ‖-(t - x) + (t - y)‖ ≤ ‖-(t - x)‖ + ‖t - y‖ := norm_add_le _ _
          _ = ‖t - x‖ + ‖t - y‖ := by rw [norm_neg]
      linarith
    have hfin : volume {t ∈ Metric.ball c (R' + 1) | |⟪e, t⟫| ≤ 4 / 10} ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono fun _ h => h.1)
    have hlhs := volume_disjoint_balls_le S id (4 / 10 : ℝ) _ hpw hsub hfin
    have hrhs := volume_ball_slab_le (c := c) (R' := R' + 1) (δ := 4 / 10) he_norm
      (by positivity) (by norm_num)
    have hvol1 : (9 / 2 : ℝ) ≤ volume.real (Metric.ball (0 : E4) 1) := volume_real_ball_E4_one_ge
    have hvolR' : volume.real (Metric.ball (0 : E4) R') = R' ^ 4 * volume.real (Metric.ball (0 : E4) 1) :=
      volume_real_ball_E4 (by positivity)
    have hvol04 : volume.real (Metric.ball (0 : E4) (4 / 10 : ℝ)) =
        (4 / 10 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) 1) :=
      volume_real_ball_E4 (by norm_num)
    have hlo : (35 / 100 : ℝ) * (R' ^ 4 * (9 / 2 : ℝ)) * ((4 / 10 : ℝ) ^ 4 * (9 / 2 : ℝ)) ≤
        (S.card : ℝ) * volume.real (Metric.ball (0 : E4) (4 / 10 : ℝ)) := by
      have h1 : (35 / 100 : ℝ) * volume.real (Metric.ball (0 : E4) R') *
          volume.real (Metric.ball (0 : E4) (4 / 10 : ℝ)) ≤
          (S.card : ℝ) * volume.real (Metric.ball (0 : E4) (4 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_right hS_card ENNReal.toReal_nonneg
      rw [hvolR', hvol04] at h1
      rw [hvol04]
      have h2 : (35 / 100 : ℝ) * (R' ^ 4 * (9 / 2 : ℝ)) * ((4 / 10 : ℝ) ^ 4 * (9 / 2 : ℝ)) ≤
          (35 / 100 : ℝ) * (R' ^ 4 * volume.real (Metric.ball (0 : E4) 1)) *
            ((4 / 10 : ℝ) ^ 4 * volume.real (Metric.ball (0 : E4) 1)) := by
        gcongr
      linarith
    have hcontra : 16 * (4 / 10 : ℝ) * (R' + 1) ^ 3 <
        (35 / 100 : ℝ) * (R' ^ 4 * (9 / 2 : ℝ)) * ((4 / 10 : ℝ) ^ 4 * (9 / 2 : ℝ)) := by
      simp only [R']; norm_num
    linarith
  refine ⟨Λ, hdisc, hlat, hint_sq, ?_⟩
  exact hae.mono fun X hX x y hx hy => Submodule.subset_span (hX x y hx hy)

end LocalSqDist
