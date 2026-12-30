-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
@[expose] public section
noncomputable section
namespace HalfGrid

/-- Gaussian of rate `a` on the ambient space. -/
def gauss (a : ℝ) (x : E) : ℝ := Real.exp (-a * ‖x‖ ^ 2)

private theorem gauss_segment_mvt (a : ℝ) (w l : E) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      gauss a (w + l) - gauss a w =
        -2 * a * (gauss a (w + t • l) * inner ℝ (w + t • l) l) := by
  let f : ℝ → ℝ := fun t => gauss a (w + t • l)
  let d : ℝ → ℝ := fun t =>
    -2 * a * (gauss a (w + t • l) * inner ℝ (w + t • l) l)
  have hd (t : ℝ) : HasDerivAt f (d t) t := by
    have hp : HasDerivAt (fun s : ℝ => w + s • l) l t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const l).const_add w
    dsimp only [f, d, gauss]
    refine (hp.norm_sq.const_mul (-a)).exp.congr_deriv ?_
    ring
  have hc : ContinuousOn f (Set.Icc 0 1) :=
    fun t _ => (hd t).continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f d
    (show (0 : ℝ) < 1 from zero_lt_one) hc (fun t _ => hd t)
  refine ⟨t, ⟨ht.1.le, ht.2.le⟩, ?_⟩
  simpa only [f, d, one_smul, zero_smul, add_zero, sub_zero, div_one] using he.symm

/-- Absorb a prefactor into the difference of two exponents. -/
private theorem gauss_absorb {p z b K : ℝ} (hK : 0 ≤ K)
    (h : p ≤ K * (b - z + 1)) :
    p * Real.exp z ≤ K * Real.exp b := by
  calc
    p * Real.exp z ≤ K * Real.exp (b - z) * Real.exp z :=
      mul_le_mul_of_nonneg_right
        (h.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hK)) (Real.exp_pos _).le
    _ = K * Real.exp b := by
      rw [mul_assoc, ← Real.exp_add, sub_add_cancel]

private theorem gauss_sq_compare {a₀ a R r : ℝ}
    (h₀ : 0 < a₀) (ha : a₀ ≤ a) (hR : 0 ≤ R) (hr : R / 2 ≤ r) :
    a₀ * R ^ 2 ≤ 4 * (a * r ^ 2) := by
  have hs := pow_le_pow_left₀ hR (show R ≤ 2 * r by linarith only [hr]) 2
  linarith only [mul_le_mul_of_nonneg_left hs h₀.le,
    mul_le_mul_of_nonneg_right ha (sq_nonneg r)]

/-- Apply the mean value theorem to radii, allowing a constant weight `p` for
the length of the vector in the gradient. -/
private theorem gauss_radial_mvt {a p b x y C : ℝ}
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hb : 0 ≤ b) (hx : b ≤ x) (hy : b ≤ y)
    (bound : ∀ r : ℝ, b ≤ r → 2 * a * r * p * Real.exp (-a * r ^ 2) ≤ C) :
    |Real.exp (-a * x ^ 2) - Real.exp (-a * y ^ 2)| * p ≤ C * |x - y| := by
  let f : ℝ → ℝ := fun r => Real.exp (-a * r ^ 2) * p
  let d : ℝ → ℝ := fun r => -(2 * a * r * p * Real.exp (-a * r ^ 2))
  have hd (r : ℝ) : HasDerivAt f (d r) r := by
    have hs : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    dsimp only [f, d]
    refine ((hs.const_mul (-a)).exp.mul_const p).congr_deriv ?_
    ring
  have hd_bound : ∀ r ∈ Set.Ici b, ‖d r‖ ≤ C := by
    intro r hr
    have hr₀ : 0 ≤ r := hb.trans hr
    dsimp only [d]
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact bound r hr
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := d) (s := Set.Ici b) (x := y) (y := x)
    (fun r _ => (hd r).hasDerivWithinAt) hd_bound (convex_Ici _) hy hx
  simpa only [f, ← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp] using hm

/-- On a compact rate interval, a common lower bound for two radii gives
Gaussian decay of the Lipschitz constant, even if the directions differ. -/
theorem gauss_two_radii_compact {a₀ a₁ : ℝ} (h₀ : 0 < a₀) (h₁ : a₀ ≤ a₁) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ a ∈ Set.Icc a₀ a₁, ∀ R r s : ℝ, 0 ≤ R → R / 2 ≤ r → R / 2 ≤ s →
        |Real.exp (-a * r ^ 2) - Real.exp (-a * s ^ 2)| ≤
          C * Real.exp (-c * R ^ 2) * |r - s| := by
  have ha₁ := h₀.trans_le h₁
  refine ⟨2 + a₁, a₀ / 8, by positivity, by positivity, ?_⟩
  intro a ha R r s hR hr hs
  have ha' := h₀.trans_le ha.1
  rw [← mul_one |Real.exp _ - Real.exp _|]
  refine gauss_radial_mvt ha'.le zero_le_one (div_nonneg hR zero_le_two) hr hs ?_
  intro t ht
  refine gauss_absorb (by positivity) ?_
  have hsq := gauss_sq_compare h₀ ha.1 hR ht
  have hgap : 0 ≤ -(a₀ / 8) * R ^ 2 - -a * t ^ 2 := by
    linarith only [hsq, mul_nonneg ha'.le (sq_nonneg t)]
  linarith only [hsq, ha.2, mul_nonneg ha'.le (sq_nonneg (t - 1)),
    mul_nonneg ha₁.le hgap]

/-- For nonmatching pairs the two lengths can lose a fixed additive amount
from the lower bound in terms of the distance between cells. -/
theorem gauss_two_radii_compact_shift {a₀ a₁ : ℝ} (h₀ : 0 < a₀) (h₁ : a₀ ≤ a₁) (b : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ a ∈ Set.Icc a₀ a₁, ∀ R r s : ℝ, 0 ≤ R → 0 ≤ r → 0 ≤ s →
        R / 2 - b ≤ r → R / 2 - b ≤ s →
        |Real.exp (-a * r ^ 2) - Real.exp (-a * s ^ 2)| ≤
          C * Real.exp (-c * R ^ 2) * |r - s| := by
  obtain ⟨C, c, hC, hc, h⟩ := gauss_two_radii_compact h₀ h₁
  refine ⟨C * Real.exp (4 * c * b ^ 2), c / 2, by positivity, by positivity, ?_⟩
  intro a ha R r s hR hr hs hr' hs'
  let T := max (R - 2 * b) 0
  have hT : 0 ≤ T := le_max_right _ _
  have hlower (x : ℝ) (hx : 0 ≤ x) (hx' : R / 2 - b ≤ x) : T / 2 ≤ x := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact max_le (by linarith) (by positivity)
  refine (h a ha T r s hT (hlower r hr hr') (hlower s hs hs')).trans ?_
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  have hdist : R ≤ T + 2 * b := sub_le_iff_le_add.mp (le_max_left _ _)
  have hsq : R ^ 2 ≤ 2 * T ^ 2 + 8 * b ^ 2 := by
    linarith only [pow_le_pow_left₀ hR hdist 2, sq_nonneg (T - 2 * b)]
  linarith only [mul_le_mul_of_nonneg_left hsq hc.le]

/-- Compare Gaussian factors using the interval between the two lengths. -/
private theorem gauss_radial_le {a₀ a : ℝ} (h₀ : 0 < a₀) (ha : a₀ ≤ a)
    (x u : E) (hx : ‖u‖ / 2 ≤ ‖x‖) :
    |gauss a x - gauss a u| * ‖u‖ ≤
      8 * Real.exp (-(a₀ / 8) * ‖u‖ ^ 2) * ‖x - u‖ := by
  have ha' := h₀.trans_le ha
  have hu := norm_nonneg u
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x u) (by positivity))
  have hb : 0 ≤ ‖u‖ / 2 := by positivity
  refine gauss_radial_mvt ha'.le hu hb hx (half_le_self hu) ?_
  intro r hr
  have hr₀ := hb.trans hr
  refine gauss_absorb (by norm_num) ?_
  have hm := mul_le_mul_of_nonneg_left
    (show ‖u‖ ≤ 2 * r by linarith only [hr])
    (show 0 ≤ 2 * a * r by positivity)
  linarith only [hm, gauss_sq_compare h₀ ha hu hr]

/-- Separate the change of the vector from the change of its Gaussian factor. -/
private theorem gauss_inner_sub_le {a₀ a : ℝ} (h₀ : 0 < a₀) (ha : a₀ ≤ a)
    (x u l : E) (hx : ‖u‖ / 2 ≤ ‖x‖) :
    |gauss a x * inner ℝ x l - gauss a u * inner ℝ u l| ≤
      9 * Real.exp (-(a₀ / 8) * ‖u‖ ^ 2) * (‖x - u‖ * ‖l‖) := by
  let B := Real.exp (-(a₀ / 8) * ‖u‖ ^ 2)
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have hg : 0 ≤ gauss a x := by
    unfold gauss
    exact (Real.exp_pos _).le
  have hgb : gauss a x ≤ B := by
    dsimp only [gauss, B]
    apply Real.exp_le_exp.mpr
    linarith only [gauss_sq_compare h₀ ha (norm_nonneg u) hx,
      mul_nonneg h₀.le (sq_nonneg ‖u‖)]
  have h₁ : |gauss a x * inner ℝ (x - u) l| ≤ B * (‖x - u‖ * ‖l‖) := by
    rw [abs_mul, abs_of_nonneg hg]
    exact mul_le_mul hgb (abs_real_inner_le_norm (x - u) l) (abs_nonneg _) hB
  have h₂ : |(gauss a x - gauss a u) * inner ℝ u l| ≤
      8 * B * ‖x - u‖ * ‖l‖ := by
    rw [abs_mul]
    calc
      _ ≤ |gauss a x - gauss a u| * (‖u‖ * ‖l‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u l) (abs_nonneg _)
      _ = |gauss a x - gauss a u| * ‖u‖ * ‖l‖ := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (gauss_radial_le h₀ ha x u hx) (norm_nonneg l)
  calc
    _ = |gauss a x * inner ℝ (x - u) l +
        (gauss a x - gauss a u) * inner ℝ u l| := by
      rw [inner_sub_left]
      congr 1
      ring
    _ ≤ |gauss a x * inner ℝ (x - u) l| +
        |(gauss a x - gauss a u) * inner ℝ u l| := abs_add_le _ _
    _ ≤ B * (‖x - u‖ * ‖l‖) + 8 * B * ‖x - u‖ * ‖l‖ :=
      add_le_add h₁ h₂
    _ = _ := by
      dsimp only [B]
      ring

/-- The matching-cell Taylor estimate of §4, uniform on a compact rate interval. -/
theorem gauss_matching_compact {a₀ a₁ : ℝ} (h₀ : 0 < a₀) (h₁ : a₀ ≤ a₁) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ a ∈ Set.Icc a₀ a₁, ∀ w u l : E,
        ‖w‖ ≥ ‖u‖ / 2 →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖w + t • l‖ ≥ ‖u‖ / 2) →
        |gauss a (w + l) - gauss a w -
          inner ℝ ((-2 * a * gauss a u) • u) l| ≤
          C * Real.exp (-c * ‖u‖ ^ 2) * (‖w - u‖ * ‖l‖ + ‖l‖ ^ 2) := by
  have ha₁ : 0 < a₁ := lt_of_lt_of_le h₀ h₁
  refine ⟨18 * a₁, a₀ / 8, by positivity, by positivity, ?_⟩
  intro a ha w u l _hw hseg
  have ha' : 0 < a := lt_of_lt_of_le h₀ ha.1
  obtain ⟨t, ht, he⟩ := gauss_segment_mvt a w l
  have hdist : ‖w + t • l - u‖ ≤ ‖w - u‖ + ‖l‖ := by
    rw [add_sub_right_comm]
    refine (norm_add_le (w - u) (t • l)).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact add_le_add le_rfl
      ((mul_le_mul_of_nonneg_right ht.2 (norm_nonneg l)).trans_eq (one_mul _))
  have hrem : ‖w + t • l - u‖ * ‖l‖ ≤ ‖w - u‖ * ‖l‖ + ‖l‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_right hdist (norm_nonneg l)).trans_eq ?_
    ring
  have hfac : |-2 * a| = 2 * a := by
    rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]
  have hi := gauss_inner_sub_le h₀ ha.1 (w + t • l) u l (hseg t ht)
  rw [he, real_inner_smul_left, mul_assoc (-2 * a) (gauss a u) (inner ℝ u l),
    ← mul_sub, abs_mul, hfac]
  calc
    _ ≤ 2 * a₁ * (9 * Real.exp (-(a₀ / 8) * ‖u‖ ^ 2) *
        (‖w + t • l - u‖ * ‖l‖)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha.2 (by norm_num))
        hi (abs_nonneg _) (by positivity)
    _ = 18 * a₁ * Real.exp (-(a₀ / 8) * ‖u‖ ^ 2) *
        (‖w + t • l - u‖ * ‖l‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrem (by positivity)

private theorem gauss_large_scalar {a R r : ℝ} (ha : 1 ≤ a)
    (hR : 0 ≤ R) (hr : R / 2 ≤ r) (hmin : 1.35 ≤ r) :
    2 * a * r * Real.exp (-a * r ^ 2) ≤
      32 * Real.exp (-1.6 * a) * Real.exp (-(1 / 100 : ℝ) * R ^ 2) := by
  have ha₀ : 0 ≤ a := by linarith only [ha]
  have hr₁ : 1 ≤ r := le_trans (by norm_num : (1 : ℝ) ≤ 1.35) hmin
  have hr₂ : (9 : ℝ) / 5 ≤ r ^ 2 := by
    calc
      (9 : ℝ) / 5 ≤ (1.35 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hmin 2
  have hr₃ : r ≤ r ^ 2 := le_self_pow₀ hr₁ (by norm_num)
  have hs := gauss_sq_compare zero_lt_one ha hR hr
  rw [show (1.6 : ℝ) = 8 / 5 by norm_num, mul_assoc (32 : ℝ), ← Real.exp_add]
  refine gauss_absorb (K := 32) (by norm_num) ?_
  linarith only [hs, mul_le_mul_of_nonneg_left hr₂ ha₀,
    mul_le_mul_of_nonneg_left hr₃ ha₀, ha₀]

/-- The matching-cell first derivative estimate of §4 for all rates at least one. -/
theorem gauss_matching_large :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ a : ℝ, 1 ≤ a → ∀ w u l : E,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖w + t • l‖ ≥ ‖u‖ / 2) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖w + t • l‖ ≥ 1.35) →
        |gauss a (w + l) - gauss a w| ≤
          C * Real.exp (-1.6 * a) * Real.exp (-c * ‖u‖ ^ 2) * ‖l‖ := by
  refine ⟨32, 1 / 100, by norm_num, by norm_num, ?_⟩
  intro a ha w u l hseg hmin
  have ha₀ : 0 ≤ a := by linarith only [ha]
  obtain ⟨t, ht, he⟩ := gauss_segment_mvt a w l
  let x := w + t • l
  have hg : 0 ≤ gauss a x := by
    unfold gauss
    exact (Real.exp_pos _).le
  have hfac : |-2 * a| = 2 * a := by
    rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]
  have hs := gauss_large_scalar ha (norm_nonneg u) (hseg t ht) (hmin t ht)
  rw [he]
  change |-2 * a * (gauss a x * inner ℝ x l)| ≤ _
  rw [abs_mul, hfac, abs_mul, abs_of_nonneg hg]
  calc
    _ ≤ 2 * a * (gauss a x * (‖x‖ * ‖l‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x l) hg)
        (by positivity)
    _ = 2 * a * ‖x‖ * Real.exp (-a * ‖x‖ ^ 2) * ‖l‖ := by
      unfold gauss
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (norm_nonneg l)

end HalfGrid
