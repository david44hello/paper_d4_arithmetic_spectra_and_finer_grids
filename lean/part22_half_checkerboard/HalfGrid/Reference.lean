-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
public import HalfGrid.PairBound
public import HalfGrid.Smooth
public import HalfGrid.Gaussian
@[expose] public section
namespace HalfGrid
noncomputable section

def labelVec (h : ↥labels) : E := (1/2 : ℝ) • embed h

def raw (Ω : Finset G) (n : G → ℕ) := rawLabel Ω labels n labelVec

def refSite (L : ℕ) (s y : G → E) (O : G → E ≃ₗᵢ[ℝ] E) (d : G) : E :=
  y d - O d (boxResidual L s d)

/-- Distortion, frame and particle estimates used to construct the reference sites. -/
structure RefData (C τ : ℝ) (L : ℕ) (Ω : Finset G) (n : G → ℕ) where
  F : E → E
  O : G → E ≃ₗᵢ[ℝ] E
  y : G → E
  y_close : ∀ d, ‖y d - F (embed d + raw Ω n d)‖ ≤ τ
  bi : ∀ x y : E, (1-τ) * ‖x-y‖ ≤ ‖F x-F y‖ ∧ ‖F x-F y‖ ≤ (1+τ) * ‖x-y‖
  frame : ∀ d u, ‖F (embed d + u) - F (embed d) - O d u‖ ≤ C * τ * (1+‖u‖)^2
  drift : ∀ d v u, ‖O (d+v) u - O d u‖ ≤ C * τ * (1+‖embed v‖)^2 * ‖u‖

/-- Common coefficient for the reference and matching pair estimates. -/
def refBound (C : ℝ) : ℝ := 40 + 10 * C

/-- At distances up to twenty this tolerance gives an error at most one twentieth. -/
def refThreshold (C : ℝ) : ℝ := 1 / (8820 * refBound C)

variable {C τ : ℝ} {L : ℕ} {Ω : Finset G} {n : G → ℕ}

theorem refBound_pos (hC : 0 < C) : 0 < refBound C := by
  unfold refBound
  positivity

theorem refThreshold_pos (hC : 0 < C) : 0 < refThreshold C := by
  have := refBound_pos hC
  unfold refThreshold
  positivity

theorem norm_labelVec_le (h : ↥labels) : ‖labelVec h‖ ≤ 1 := by
  rw [labelVec, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  linarith only [label_norm_le h.property]

theorem norm_raw_le (Ω : Finset G) (n : G → ℕ) (d : G) : ‖raw Ω n d‖ ≤ 1 :=
  norm_rawLabel_le Ω n norm_labelVec_le d

theorem raw_finite (Ω : Finset G) (n : G → ℕ) : Function.HasFiniteSupport (raw Ω n) :=
  rawLabel_finite Ω n labelVec

theorem Matching.raw_eq {d e : G} (hm : Matching labels n d e)
    (hd : d ∈ Ω) (he : e ∈ Ω) : raw Ω n d = raw Ω n e :=
  hm.rawLabel_eq labelVec hd he

namespace RefData

variable (D : RefData C τ L Ω n)

def zSite := refSite L (raw Ω n) D.y D.O

def w (d v : G) : E := D.y (d+v) - D.y d

def ell (d v : G) : E := D.zSite (d+v) - D.zSite d - D.w d v

theorem w_add_ell (d v : G) : D.w d v + D.ell d v = D.zSite (d+v) - D.zSite d := by
  rw [ell, add_sub_cancel]

theorem ell_eq_residual (d v : G) :
    D.ell d v = D.O d (boxResidual L (raw Ω n) d) -
      D.O (d+v) (boxResidual L (raw Ω n) (d+v)) := by
  unfold ell zSite refSite w
  abel

/-- The change of raw labels cancels in the reference increment. -/
theorem ell_add_raw (d v : G) :
    D.ell d v + D.O d (raw Ω n (d+v) - raw Ω n d) =
      D.O d (boxAvg L (raw Ω n) (d+v) - boxAvg L (raw Ω n) d) +
      (D.O d (boxResidual L (raw Ω n) (d+v)) -
        D.O (d+v) (boxResidual L (raw Ω n) (d+v))) := by
  rw [D.ell_eq_residual]
  simp only [boxResidual, map_sub]
  abel

variable {d v : G}

theorem ell_eq (hd : d ∈ Ω) (he : d+v ∈ Ω) (hm : Matching labels n d (d+v)) :
    D.ell d v =
      D.O d (boxAvg L (raw Ω n) (d+v) - boxAvg L (raw Ω n) d) +
      (D.O d (boxResidual L (raw Ω n) (d+v)) -
        D.O (d+v) (boxResidual L (raw Ω n) (d+v))) := by
  simpa only [hm.raw_eq hd he, sub_self, map_zero, add_zero] using D.ell_add_raw d v

theorem norm_ell_le_four (hL : 0 < L) (d v : G) : ‖D.ell d v‖ ≤ 4 := by
  rw [D.ell_eq_residual]
  refine (norm_sub_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  have h := norm_boxResidual_le hL (norm_raw_le Ω n)
  exact (add_le_add (h d) (h (d+v))).trans_eq (by norm_num)

theorem norm_y_sub_le (hτ : 0 < τ) (hτ₁ : τ ≤ 1/100) (d : G) :
    ‖D.y d - D.F (embed d)‖ ≤ 2 := by
  have h := (D.bi (embed d + raw Ω n d) (embed d)).2
  rw [add_sub_cancel_left] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (norm_raw_le Ω n d) (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (D.y_close d) h').trans ?_)
  linarith only [hτ₁]

theorem zSite_close (hτ : 0 < τ) (hτ₁ : τ ≤ 1/100) (hL : 0 < L) (d : G) :
    ‖D.zSite d - D.F (embed d)‖ ≤ 4 := by
  rw [zSite, refSite, sub_right_comm]
  refine (norm_sub_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact (add_le_add (D.norm_y_sub_le hτ hτ₁ d)
    (norm_boxResidual_le hL (norm_raw_le Ω n) d)).trans_eq (by norm_num)

theorem zSite_ball (hτ : 0 < τ) (hτ₁ : τ ≤ 1/100) (hL : 0 < L)
    {R : ℝ} (hd : ‖D.F (embed d)‖ ≤ R - 5) : ‖D.zSite d‖ < R := by
  have h := (norm_sub_norm_le _ _).trans (D.zSite_close hτ hτ₁ hL d)
  linarith only [hd, h]

/-- Express the particle at the far endpoint in the frame at the initial cell. -/
theorem y_frame_at (hC : 0 < C) (hτ : 0 < τ) (d v : G) :
    ‖D.y (d+v) - D.F (embed d) - D.O d (embed v + raw Ω n (d+v))‖ ≤
      (1 + 4*C) * τ * (1 + ‖embed v‖)^2 := by
  let u := embed v + raw Ω n (d+v)
  have hy : ‖D.y (d+v) - D.F (embed d + u)‖ ≤ τ := by
    simpa only [embed_add, add_assoc, u] using D.y_close (d+v)
  have hu : 1 + ‖u‖ ≤ 2 * (1 + ‖embed v‖) := by
    linarith only [norm_nonneg (embed v), show ‖u‖ ≤ ‖embed v‖ + 1 from
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_raw_le Ω n (d+v)))]
  have hsq : (1 + ‖u‖)^2 ≤ (2 * (1 + ‖embed v‖))^2 := by gcongr
  have hv : 1 ≤ (1 + ‖embed v‖)^2 := by nlinarith [norm_nonneg (embed v)]
  have h := norm_add_le_of_le hy (D.frame d u)
  rw [← add_sub_assoc, sub_add_sub_cancel] at h
  refine h.trans ?_
  linarith only [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ C * τ),
    mul_le_mul_of_nonneg_left hv hτ.le]

theorem y_frame (hC : 0 < C) (hτ : 0 < τ) (d : G) :
    ‖D.y d - D.F (embed d) - D.O d (raw Ω n d)‖ ≤ (1 + 4*C) * τ := by
  simpa using D.y_frame_at hC hτ d 0

theorem zSite_frame (hC : 0 < C) (hτ : 0 < τ) (d : G) :
    ‖D.zSite d - D.F (embed d) - D.O d (boxAvg L (raw Ω n) d)‖ ≤ (1 + 4*C) * τ := by
  rw [show D.zSite d - D.F (embed d) - D.O d (boxAvg L (raw Ω n) d) =
      D.y d - D.F (embed d) - D.O d (raw Ω n d) by
    rw [zSite, refSite, boxResidual, map_sub]
    abel]
  exact D.y_frame hC hτ d

theorem w_error_raw (hC : 0 < C) (hτ : 0 < τ) (d v : G) :
    ‖D.w d v - D.O d (embed v) - D.O d (raw Ω n (d+v) - raw Ω n d)‖ ≤
      (2 + 8*C) * τ * (1 + ‖embed v‖)^2 := by
  have h := (norm_sub_le _ _).trans
    (add_le_add (D.y_frame_at hC hτ d v) (D.y_frame hC hτ d))
  rw [show D.w d v - D.O d (embed v) - D.O d (raw Ω n (d+v) - raw Ω n d) =
      (D.y (d+v) - D.F (embed d) - D.O d (embed v + raw Ω n (d+v))) -
        (D.y d - D.F (embed d) - D.O d (raw Ω n d)) by
    rw [w, map_add, map_sub]
    abel]
  refine h.trans ?_
  have hv : 1 ≤ (1 + ‖embed v‖)^2 := by nlinarith [norm_nonneg (embed v)]
  linarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (1 + 4*C) * τ)]

theorem w_error (hC : 0 < C) (hτ : 0 < τ)
    (hd : d ∈ Ω) (he : d+v ∈ Ω) (hm : Matching labels n d (d+v)) :
    ‖D.w d v - D.O d (embed v)‖ ≤ (2 + 8*C) * τ * (1 + ‖embed v‖)^2 := by
  simpa only [hm.raw_eq hd he, sub_self, map_zero, sub_zero] using D.w_error_raw hC hτ d v

theorem norm_ell_add_raw_le (hC : 0 < C) (hτ : 0 < τ) (hL : 0 < L) (d v : G) :
    ‖D.ell d v + D.O d (raw Ω n (d+v) - raw Ω n d)‖ ≤
      (40 * (1 / (L : ℝ)) + 2*C*τ) * (1 + ‖embed v‖)^2 := by
  rw [D.ell_add_raw]
  refine (norm_add_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map, norm_sub_rev (D.O d _), add_mul]
  apply add_le_add
  · refine (norm_boxAvg_change_le hL (norm_raw_le Ω n) v d).trans ?_
    have h : (∑ i, |(v i : ℝ)|) ≤ 20 * (1 + ‖embed v‖)^2 :=
      (coord_le_norm v).trans (by nlinarith [norm_nonneg (embed v)])
    calc
      _ ≤ 2 * (20 * (1 + ‖embed v‖)^2) / (L : ℝ) := by gcongr
      _ = _ := by ring
  · refine (D.drift d v _).trans ?_
    refine (mul_le_mul_of_nonneg_left (norm_boxResidual_le hL (norm_raw_le Ω n) (d+v))
      (by positivity)).trans_eq ?_
    ring

theorem ell_sup (hC : 0 < C) (hτ : 0 < τ) (hL : 0 < L)
    (hd : d ∈ Ω) (he : d+v ∈ Ω) (hm : Matching labels n d (d+v)) :
    ‖D.ell d v‖ ≤ (40 * (1 / (L : ℝ)) + 2*C*τ) * (1 + ‖embed v‖)^2 := by
  simpa only [hm.raw_eq hd he, sub_self, map_zero, add_zero] using
    D.norm_ell_add_raw_le hC hτ hL d v

private lemma combine_errors (hC : 0 < C) (hτ : 0 < τ) (v : G) :
    (2 + 8*C) * τ * (1 + ‖embed v‖)^2 +
      (40 * (1 / (L : ℝ)) + 2*C*τ) * (1 + ‖embed v‖)^2 ≤
        refBound C * (τ + 1 / (L : ℝ)) * (1 + ‖embed v‖)^2 := by
  rw [← add_mul, refBound]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [hτ, show 0 ≤ C * (1 / (L : ℝ)) by positivity]

/-- Uniform estimate for every pair, including cells with different labels. -/
theorem zSite_error (hC : 0 < C) (hτ : 0 < τ) (hL : 0 < L) (d v : G) :
    ‖D.zSite (d+v) - D.zSite d - D.O d (embed v)‖ ≤
      refBound C * (τ + 1 / (L : ℝ)) * (1 + ‖embed v‖)^2 := by
  have h := norm_add_le_of_le (D.w_error_raw hC hτ d v) (D.norm_ell_add_raw_le hC hτ hL d v)
  rw [← D.w_add_ell, show D.w d v + D.ell d v - D.O d (embed v) =
      D.w d v - D.O d (embed v) - D.O d (raw Ω n (d+v) - raw Ω n d) +
        (D.ell d v + D.O d (raw Ω n (d+v) - raw Ω n d)) by abel]
  exact h.trans (combine_errors hC hτ v)

theorem zSite_norm_error (hC : 0 < C) (hτ : 0 < τ) (hL : 0 < L) (d v : G) :
    |‖D.zSite (d+v) - D.zSite d‖ - ‖embed v‖| ≤
      refBound C * (τ + 1 / (L : ℝ)) * (1 + ‖embed v‖)^2 := by
  simpa only [LinearIsometryEquiv.norm_map] using
    (abs_norm_sub_norm_le _ _).trans (D.zSite_error hC hτ hL d v)

/-- A tolerance for the first and twenty-fourth neighbor tests. -/
theorem zSite_near (hC : 0 < C) (hτ : 0 < τ) (hL : 0 < L)
    {ε : ℝ} (hε : refBound C * (τ + 1 / (L : ℝ)) * 441 ≤ ε) (d : G)
    (hv : ‖embed v‖ ≤ 20) : |‖D.zSite (d+v) - D.zSite d‖ - ‖embed v‖| ≤ ε := by
  have hb := refBound_pos hC
  refine (D.zSite_norm_error hC hτ hL d v).trans (le_trans ?_ hε)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (1 + 20 : ℝ)^2 := by gcongr
    _ = _ := by norm_num

theorem norm_ell_le (hC : 0 < C) (hτ : 0 < τ) (hL : 0 < L)
    (hd : d ∈ Ω) (he : d+v ∈ Ω) (hm : Matching labels n d (d+v)) :
    ‖D.ell d v‖ ≤ refBound C * (τ + 1 / (L : ℝ)) * (1 + ‖embed v‖)^2 := by
  refine (D.ell_sup hC hτ hL hd he hm).trans ?_
  exact (le_add_of_nonneg_left (by positivity)).trans (combine_errors hC hτ v)

theorem segment_error (hC : 0 < C) (hτ : 0 < τ) (hL : 0 < L)
    (hd : d ∈ Ω) (he : d+v ∈ Ω) (hm : Matching labels n d (d+v))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖D.w d v + t • D.ell d v - D.O d (embed v)‖ ≤
      refBound C * (τ + 1 / (L : ℝ)) * (1 + ‖embed v‖)^2 := by
  rw [add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add (D.w_error hC hτ hd he hm) ?_).trans
    (combine_errors hC hτ v))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (D.ell_sup hC hτ hL hd he hm)

private lemma pair_bounds {p q x y : E} {a : ℝ}
    (hp : ‖p - D.F x‖ ≤ a) (hq : ‖q - D.F y‖ ≤ a) :
    (1 - τ) * ‖x - y‖ - 2*a ≤ ‖p - q‖ ∧ ‖p - q‖ ≤ (1 + τ) * ‖x - y‖ + 2*a := by
  have h := (norm_sub_le _ _).trans (add_le_add hp hq)
  rw [sub_sub_sub_comm] at h
  obtain ⟨h₁, h₂⟩ := abs_le.mp ((abs_norm_sub_norm_le _ _).trans h)
  constructor
  · linarith only [h₁, (D.bi x y).1]
  · linarith only [h₂, (D.bi x y).2]

/-- The endpoints of a matching pair have identical ideal offsets. -/
theorem w_bounds (hd : d ∈ Ω) (he : d+v ∈ Ω) (hm : Matching labels n d (d+v)) :
    (1 - τ) * ‖embed v‖ - 2*τ ≤ ‖D.w d v‖ ∧ ‖D.w d v‖ ≤ (1 + τ) * ‖embed v‖ + 2*τ := by
  have h := D.pair_bounds (D.y_close (d+v)) (D.y_close d)
  rw [hm.raw_eq hd he, add_sub_add_right_eq_sub, embed_add, add_sub_cancel_left] at h
  exact h

theorem w_norm_error (hd : d ∈ Ω) (he : d+v ∈ Ω) (hm : Matching labels n d (d+v)) :
    |‖D.w d v‖ - ‖embed v‖| ≤ τ * (‖embed v‖ + 2) := by
  obtain ⟨h₁, h₂⟩ := D.w_bounds hd he hm
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂]

theorem w_lower (hτ₁ : τ ≤ 1/100) (hd : d ∈ Ω) (he : d+v ∈ Ω)
    (hm : Matching labels n d (d+v)) :
    0.99 * ‖embed v‖ - 2*τ ≤ ‖D.w d v‖ := by
  linarith only [(D.w_bounds hd he hm).1, mul_le_mul_of_nonneg_right hτ₁ (norm_nonneg (embed v))]

theorem zSite_lower (hτ : 0 < τ) (hτ₁ : τ ≤ 1/100) (hL : 0 < L) (d v : G) :
    0.99 * ‖embed v‖ - 8 ≤ ‖D.zSite (d+v) - D.zSite d‖ := by
  have h := (D.pair_bounds (D.zSite_close hτ hτ₁ hL (d+v)) (D.zSite_close hτ hτ₁ hL d)).1
  rw [embed_add, add_sub_cancel_left] at h
  linarith only [h, mul_le_mul_of_nonneg_right hτ₁ (norm_nonneg (embed v))]

theorem zSite_far (hτ : 0 < τ) (hτ₁ : τ ≤ 1/100) (hL : 0 < L) (d : G)
    (hv : 20 < ‖embed v‖) : ‖embed v‖ / 2 ≤ ‖D.zSite (d+v) - D.zSite d‖ := by
  linarith only [D.zSite_lower hτ hτ₁ hL d v, hv]

theorem segment_lower (hτ₁ : τ ≤ 1/100) (hL : 0 < L)
    (hd : d ∈ Ω) (he : d+v ∈ Ω) (hm : Matching labels n d (d+v))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0.99 * ‖embed v‖ - 2*τ - 4 ≤ ‖D.w d v + t • D.ell d v‖ := by
  have h' := abs_norm_sub_norm_le (D.w d v + t • D.ell d v) (D.w d v)
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at h'
  have hh := (abs_le.mp h').1
  linarith only [D.w_lower hτ₁ hd he hm, hh,
    (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (D.norm_ell_le_four hL d v)]

/-- Uniform control of the frame error on the finite range of short displacements. -/
theorem short_error_le (hC : 0 < C) (hτ : 0 < τ)
    (hsmall : τ + 1 / (L : ℝ) ≤ refThreshold C) (hv : ‖embed v‖ ≤ 20) :
    refBound C * (τ + 1 / (L : ℝ)) * (1 + ‖embed v‖)^2 ≤ 1/20 := by
  have hb := refBound_pos hC
  have hs := (le_div_iff₀ (by positivity : 0 < 8820 * refBound C)).mp hsmall
  calc
    _ ≤ refBound C * (τ + 1 / (L : ℝ)) * (1 + 20 : ℝ)^2 := by gcongr
    _ ≤ _ := by linarith only [hs]

private lemma separated {x u : E} (hC : 0 < C) (hτ : 0 < τ)
    (hsmall : τ + 1 / (L : ℝ) ≤ refThreshold C) (hv : v ≠ 0) (hu : ‖u‖ = ‖embed v‖)
    (hnear : ‖x - u‖ ≤ refBound C * (τ + 1 / (L : ℝ)) * (1 + ‖embed v‖)^2)
    (hfar : 0.99 * ‖embed v‖ - 8 ≤ ‖x‖) :
    1.35 ≤ ‖x‖ ∧ ‖embed v‖ / 2 ≤ ‖x‖ := by
  by_cases h : ‖embed v‖ ≤ 20
  · have hmin : 1.4 ≤ ‖embed v‖ := by
      nlinarith only [two_le_embed_norm_sq hv, norm_nonneg (embed v)]
    have herr := (abs_norm_sub_norm_le x u).trans (hnear.trans (short_error_le hC hτ hsmall h))
    rw [hu] at herr
    constructor <;> linarith only [hmin, (abs_le.mp herr).1]
  · constructor <;> linarith only [h, hfar]

theorem zSite_separation (hC : 0 < C) (hτ : 0 < τ) (hτ₁ : τ ≤ 1/100) (hL : 0 < L)
    (hsmall : τ + 1 / (L : ℝ) ≤ refThreshold C) (d : G) (hv : v ≠ 0) :
    1.35 ≤ ‖D.zSite (d+v) - D.zSite d‖ ∧ ‖embed v‖ / 2 ≤ ‖D.zSite (d+v) - D.zSite d‖ :=
  separated hC hτ hsmall hv ((D.O d).norm_map _) (D.zSite_error hC hτ hL d v)
    (D.zSite_lower hτ hτ₁ hL d v)

theorem zSite_injective (hC : 0 < C) (hτ : 0 < τ) (hτ₁ : τ ≤ 1/100) (hL : 0 < L)
    (hsmall : τ + 1 / (L : ℝ) ≤ refThreshold C) : Function.Injective D.zSite := by
  intro d e hde
  by_contra h
  have hs := (D.zSite_separation hC hτ hτ₁ hL hsmall e (sub_ne_zero.mpr h)).1
  rw [add_sub_cancel, hde, sub_self, norm_zero] at hs
  norm_num at hs

/-- Both length bounds hold throughout the segment, including its endpoints. -/
theorem segment_separation (hC : 0 < C) (hτ : 0 < τ) (hτ₁ : τ ≤ 1/100) (hL : 0 < L)
    (hsmall : τ + 1 / (L : ℝ) ≤ refThreshold C) (hv : v ≠ 0)
    (hd : d ∈ Ω) (he : d+v ∈ Ω) (hm : Matching labels n d (d+v))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1.35 ≤ ‖D.w d v + t • D.ell d v‖ ∧ ‖embed v‖ / 2 ≤ ‖D.w d v + t • D.ell d v‖ := by
  refine separated hC hτ hsmall hv ((D.O d).norm_map _)
    (D.segment_error hC hτ hL hd he hm t ht) ?_
  linarith only [hτ₁, D.segment_lower hτ₁ hL hd he hm t ht]

theorem w_separation (hC : 0 < C) (hτ : 0 < τ) (hτ₁ : τ ≤ 1/100) (hL : 0 < L)
    (hsmall : τ + 1 / (L : ℝ) ≤ refThreshold C) (hv : v ≠ 0)
    (hd : d ∈ Ω) (he : d+v ∈ Ω) (hm : Matching labels n d (d+v)) :
    1.35 ≤ ‖D.w d v‖ ∧ ‖embed v‖ / 2 ≤ ‖D.w d v‖ := by
  simpa using D.segment_separation hC hτ hτ₁ hL hsmall hv hd he hm 0 (by simp)

private lemma sum_norm_le_finsum (A : Finset G) {s : G → E}
    (hs : Function.HasFiniteSupport s) :
    ∑ d ∈ A, ‖s d‖ ≤ ∑ᶠ d, ‖s d‖ := by
  have hf := hs.fun_comp (g := norm) norm_zero
  rw [finsum_eq_sum_of_support_toFinset_subset _ hf
    (show Set.Finite.toFinset hf ⊆ A ∪ Set.Finite.toFinset hf from Finset.subset_union_right)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => norm_nonneg _

theorem sum_norm_avg_change_le (hL : 0 < L) (hn : FS (countR n)) (A : Finset G) (v : G) :
    ∑ d ∈ A, ‖boxAvg L (raw Ω n) (d+v) - boxAvg L (raw Ω n) d‖ ≤
      20 * ‖embed v‖ * (defect Ω roots labels n + coordBoundary Ω) := by
  refine (sum_norm_le_finsum A (boxAvg_change_finite L (raw_finite Ω n) v)).trans ?_
  refine (boxAvg_variation_le hL (raw_finite Ω n) v).trans ?_
  refine (rawLabel_variation Ω basisRoots_roots reps_labels hn norm_labelVec_le v).trans ?_
  exact mul_le_mul_of_nonneg_right (coord_le_norm v)
    (add_nonneg (PairBound.defect_nonneg _ _ _ _) (coordBoundary_nonneg Ω))

theorem sum_norm_residual_le (hL : 0 < L) (hn : FS (countR n)) (A : Finset G) (v : G) :
    ∑ d ∈ A, ‖boxResidual L (raw Ω n) (d+v)‖ ≤
      2 * (L : ℝ) * (defect Ω roots labels n + coordBoundary Ω) := by
  rw [← PairBound.sum_translate A v (fun e => ‖boxResidual L (raw Ω n) e‖)]
  refine (sum_norm_le_finsum _ (boxResidual_finite L (raw_finite Ω n))).trans ?_
  exact finsum_norm_boxResidual_le_mul hL (raw_finite Ω n)
    (rawLabel_generator Ω basisRoots_roots reps_labels hn norm_labelVec_le)

/-- The drift correction retains a factor of the distortion times the box length. -/
theorem sum_norm_drift_le (hC : 0 < C) (hτ : 0 < τ) (hL : 0 < L)
    (hn : FS (countR n)) (A : Finset G) (v : G) :
    ∑ d ∈ A, ‖D.O d (boxResidual L (raw Ω n) (d+v)) -
        D.O (d+v) (boxResidual L (raw Ω n) (d+v))‖ ≤
      2*C * (τ * L) * (1 + ‖embed v‖)^2 * (defect Ω roots labels n + coordBoundary Ω) := by
  calc
    _ ≤ ∑ d ∈ A, C * τ * (1 + ‖embed v‖)^2 * ‖boxResidual L (raw Ω n) (d+v)‖ := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [norm_sub_rev]
      exact D.drift d v _
    _ ≤ C * τ * (1 + ‖embed v‖)^2 *
        (2 * (L : ℝ) * (defect Ω roots labels n + coordBoundary Ω)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_norm_residual_le hL hn A v) (by positivity)
    _ = _ := by ring

/-- Total size of the segment displacements on an arbitrary subset of matching pairs. -/
theorem sum_norm_ell_le (hC : 0 < C) (hτ : 0 < τ) (hL : 0 < L) (hτL : τ * L ≤ 1)
    (hn : FS (countR n)) (A : Finset G) (v : G)
    (hA : ∀ d ∈ A, d ∈ Ω ∧ d+v ∈ Ω ∧ Matching labels n d (d+v)) :
    ∑ d ∈ A, ‖D.ell d v‖ ≤
      (20 + 2*C) * (1 + ‖embed v‖)^2 * (defect Ω roots labels n + coordBoundary Ω) := by
  calc
    _ ≤ ∑ d ∈ A, (‖boxAvg L (raw Ω n) (d+v) - boxAvg L (raw Ω n) d‖ +
        ‖D.O d (boxResidual L (raw Ω n) (d+v)) -
          D.O (d+v) (boxResidual L (raw Ω n) (d+v))‖) := by
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨h₁, h₂, hm⟩ := hA d hd
      rw [D.ell_eq h₁ h₂ hm]
      exact (norm_add_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      refine (add_le_add (sum_norm_avg_change_le hL hn A v)
        (D.sum_norm_drift_le hC hτ hL hn A v)).trans ?_
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (add_nonneg (PairBound.defect_nonneg _ _ _ _)
        (coordBoundary_nonneg Ω))
      rw [add_mul 20 (2*C)]
      exact add_le_add (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (embed v)])
        (by norm_num)) (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by positivity) hτL) (sq_nonneg _))

end RefData

end
end HalfGrid
