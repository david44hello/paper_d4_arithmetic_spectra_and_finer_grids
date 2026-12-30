-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Kernel
public import HalfGrid.Torsion
public import HalfGrid.Gaussian
public import HalfGrid.Bounds
public import HalfGrid.RateCover

@[expose] public section
namespace HalfGrid
noncomputable section
open UnitAddTorus MeasureTheory

/-- Pointwise remainder after subtracting the constant and first two shells. -/
def Splitting (a A : ℝ) (w : G → ℝ) (R : C(Tor, ℝ)) : Prop :=
  0 < A ∧ (∀ v ∈ lowShell, 0 < w v) ∧ Good R ∧
    ∀ t, K (siteKernel a) t = A + shellSeries lowShell w t + R t

theorem site_summable {a : ℝ} (ha : 0 < a) : Summable (siteKernel a) :=
  summable_gauss _ (by positivity : 0 < a/4)

theorem pointwise_splitting (p : PointwiseInput) (a : ℝ) (ha : 0 < a) :
    ∃ A w R, Splitting a A w R := by
  obtain ⟨A,w,hA,hw,h⟩ := p a ha
  have hk : Continuous (K (siteKernel a)) := kernel_continuous _ (site_summable ha)
  have hs : Continuous (shellSeries lowShell w) := by unfold shellSeries; fun_prop
  let R : C(Tor, ℝ) := ⟨fun t => K (siteKernel a) t - (A + shellSeries lowShell w t),
    hk.sub (continuous_const.add hs)⟩
  refine ⟨A,w,R,hA,hw,⟨fun t => sub_nonneg.mpr (h t).1, ?_⟩, ?_⟩
  · intro t
    exact sub_eq_zero.trans (h t).2
  · intro t
    change K (siteKernel a) t = _ + (K (siteKernel a) t - (A + shellSeries lowShell w t))
    ring

theorem no_double_low (v : G) (hv : v ∈ lowShell) (d : G) : v ≠ d+d := by
  rintro rfl
  rcases Finset.mem_union.mp hv with h | h
  · exact double_not_mem_shell d (j := 2) (by decide) h
  · exact double_not_mem_shell d (j := 4) (by decide) h

theorem site_average {a A : ℝ} {w : G → ℝ} {R : C(Tor, ℝ)}
    (ha : 0 < a) (hs : Splitting a A w R) :
    (∑' v : G, Real.exp (-a * ‖embed v‖^2)) = A + R 0 / 16 := by
  rw [← averaging_identity (b := w) (site_summable ha) no_double_low hs.2.2.1 hs.2.2.2]
  refine tsum_congr fun d => ?_
  rw [siteKernel, embed_norm_sq_double]
  congr 1
  ring

def finiteCoeff (S : Finset G) (w : G → ℝ) (v : G) : ℝ := if v ∈ S then w v else 0
def twoTerms (A : ℝ) (S : Finset G) (w : G → ℝ) : G → ℝ :=
  finiteCoeff {0} (fun _ => A) + finiteCoeff S w

private theorem coeff_sum (S : Finset G) (w : G → ℝ) : Summable (finiteCoeff S w) :=
  summable_of_ne_finset_zero (s := S) fun v hv => by simp [finiteCoeff, hv]

theorem two_sum (A : ℝ) (S : Finset G) (w : G → ℝ) : Summable (twoTerms A S w) :=
  (coeff_sum _ _).add (coeff_sum _ _)

private theorem series_coeff (S : Finset G) (w : G → ℝ) (t : Tor) :
    K (finiteCoeff S w) t = shellSeries S w t := by
  rw [K, tsum_eq_sum (s := S) (fun v hv => by simp [finiteCoeff, hv])]
  exact Finset.sum_congr rfl fun v hv => by simp [finiteCoeff, hv]

theorem series_two (A : ℝ) (S : Finset G) (w : G → ℝ) (t : Tor) :
    K (twoTerms A S w) t = A + shellSeries S w t := by
  have h0 : K (finiteCoeff {0} (fun _ => A)) t = A := by
    simp [series_coeff, shellSeries, mFourier_zero]
  unfold twoTerms K
  simp only [Pi.add_apply, add_mul]
  rw [Summable.tsum_add (summable_K_terms (coeff_sum _ _) t)
    (summable_K_terms (coeff_sum _ _) t)]
  exact congrArg₂ (· + ·) h0 (series_coeff _ _ _)

theorem remainder_series {a A : ℝ} {w : G → ℝ} {R : C(Tor, ℝ)}
    (ha : 0 < a) (hs : Splitting a A w R) :
    ∃ b : G → ℝ, Summable b ∧ ∀ t, R t = K b t := by
  refine ⟨siteKernel a - twoTerms A lowShell w,
    (site_summable ha).sub (two_sum _ _ _), fun t => ?_⟩
  have ht := hs.2.2.2 t
  rw [← series_two] at ht
  unfold K at *
  simp only [Pi.sub_apply, sub_mul]
  rw [Summable.tsum_sub (summable_K_terms (site_summable ha) t)
    (summable_K_terms (two_sum _ _ _) t)]
  linarith

theorem series_at_zero (b : G → ℝ) : K b 0 = ∑' v, b v := by
  simp [K, mFourier]

def totalCount (n : G → ℕ) : ℝ := ∑ᶠ x, countR n x

theorem count_sq (n : G → ℕ) (hn : FS (countR n)) :
    sq (countR n) = totalCount n + collisions n := by
  have hf : Function.HasFiniteSupport (countR n) := hn
  have hc : Function.HasFiniteSupport (fun x => countR n x * (countR n x - 1)) :=
    hf.mul_left _
  change (∑ᶠ x, countR n x ^ 2) = (∑ᶠ x, countR n x) +
    ∑ᶠ x, countR n x * (countR n x - 1)
  rw [← finsum_add_distrib hf hc]
  exact finsum_congr fun x => by ring

/-- Short pairs grouped by oriented grid displacement. Zero displacement
contributes exactly the number of ordered collisions. -/
def shortPairs (n : G → ℕ) : ℝ :=
  collisions n + ∑ v ∈ shortShell, ∑ᶠ x, countR n x * countR n (x+v)

theorem collisions_le_pairs (n : G → ℕ) : collisions n ≤ shortPairs n := by
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun v _ => finsum_nonneg fun x => ?_)
  exact mul_nonneg (Nat.cast_nonneg (n x)) (Nat.cast_nonneg (n (x+v)))

theorem short_expansion (f : G → ℝ) (hf : FS f) :
    spectral shortSymbol f = 2 * sq f +
      ∑ v ∈ shortShell, shortWeight v * (∑ᶠ x, f x * f (x+v)) := by
  have hp := (continuous_hat f hf).norm.pow 2
  have hq : Continuous (shellSeries shortShell shortWeight) := by unfold shellSeries; fun_prop
  have hi : Integrable (fun t => 2 * ‖hat f t‖^2) :=
    (hp.const_mul (2:ℝ)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun t => shellSeries shortShell shortWeight t * ‖hat f t‖^2) :=
    (hq.mul hp).integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∫ t, (2 + shellSeries shortShell shortWeight t) * ‖hat f t‖^2) = _
  simp_rw [add_mul]
  rw [integral_add hi hj, integral_const_mul, ← parseval f hf]
  exact congrArg (2 * sq f + ·) (shell_integral f hf shortShell shortWeight)

theorem polynomial_upper (n : G → ℕ) (hn : FS (countR n)) :
    spectral shortSymbol (countR n) ≤ 2 * (totalCount n + collisions n) + shortPairs n / 2 := by
  rw [short_expansion _ hn, count_sq n hn, shortPairs, add_div, ← mul_one_div
    (∑ v ∈ shortShell, ∑ᶠ x, countR n x * countR n (x+v)), Finset.sum_mul]
  refine add_le_add le_rfl ((Finset.sum_le_sum ?_).trans
    (le_add_of_nonneg_left (div_nonneg (collisions_nn n) (by norm_num))))
  intro v _
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (finsum_nonneg fun x =>
    mul_nonneg (Nat.cast_nonneg (n x)) (Nat.cast_nonneg (n (x+v))))
  unfold shortWeight
  split_ifs <;> norm_num

end
end HalfGrid
