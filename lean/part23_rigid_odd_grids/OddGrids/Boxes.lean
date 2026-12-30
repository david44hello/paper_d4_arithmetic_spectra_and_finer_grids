-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Base

/-! # Finite box averages and the origin atom (§3)
The finite counts use occurrences, so a repeated grid site contributes with multiplicity.
The lattice point estimate and Fejér approximation are explicit hypotheses. -/

@[expose] public section
noncomputable section
namespace OddGrids
open MeasureTheory Filter
open scoped Topology Classical

/-- Ordered pair count per occurrence, including the diagonal. Zero for an empty list. -/
def pair (N : ℕ) (x : Fin N → E4) (v : E4) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, ∑ j, if x j - x i = v then (1 : ℝ) else 0

theorem pair_nonneg (N : ℕ) (x : Fin N → E4) (v : E4) : 0 ≤ pair N x v := by
  unfold pair
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split <;> norm_num)

theorem pair_zero {N : ℕ} (x : Fin N → E4) (hN : 0 < N) : 1 ≤ pair N x 0 := by
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  unfold pair
  rw [← div_eq_inv_mul, le_div_iff₀ h, one_mul]
  calc
    (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hdiag := Finset.single_le_sum
        (f := fun j => if x j - x i = 0 then (1 : ℝ) else 0)
        (fun _ _ => by split <;> norm_num) (Finset.mem_univ i)
      simpa using hdiag

/-- Normalized average over all ordered differences of elements of a finite set. Zero for the empty set. -/
def boxAvg (A : Finset E4) (f : E4 → ℝ) : ℝ :=
  (∑ a ∈ A, ∑ b ∈ A, f (b - a)) / (A.card : ℝ) ^ 2

/-- Uniform lattice point upper estimate in a ball enlarged by a fixed constant.
Quantifying over finite subsets suffices for every translated box support. -/
def LatticeBoxUpper (k : ℕ) : Prop :=
  ∀ C ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ (y : E4) (S : Finset E4),
    (∀ w ∈ S, w ∈ D4 ∧ dist (site k w) y < r + C) →
    (S.card : ℝ) ≤ (m k / 2 + ε) * volume.real (Metric.ball (0 : E4) r)

/-- One-sided consequence of convergence along expanding lattice boxes of the
integrals of squared normalized character sums to the mass of the zero class. -/
def FejerBoxes : Prop :=
  ∀ μ : Measure E4, IsFiniteMeasure μ → Reduced μ → ∀ ε : ℝ, 0 < ε →
    ∃ A : Finset E4, A.Nonempty ∧ (∀ a ∈ A, a ∈ D4) ∧
      boxAvg A (coeff μ) ≤ μ.real {0} + ε

/-- Number of occurrences in the translate `w + A`. -/
private def boxCount {N : ℕ} (x : Fin N → E4) (A : Finset E4) (w : E4) : ℝ :=
  ∑ a ∈ A, ∑ i, if x i - a = w then (1 : ℝ) else 0

private lemma sum_boxCount_mul {N : ℕ} (x : Fin N → E4) (A S : Finset E4)
    (hS : ∀ i, ∀ a ∈ A, x i - a ∈ S) (f : E4 → ℝ) :
    ∑ w ∈ S, boxCount x A w * f w = ∑ a ∈ A, ∑ i, f (x i - a) := by
  simp only [boxCount, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (hS i a ha)]

private lemma sum_boxCount_sq {N : ℕ} (x : Fin N → E4) (hN : 0 < N)
    (A S : Finset E4) (hS : ∀ i, ∀ a ∈ A, x i - a ∈ S) :
    ∑ w ∈ S, boxCount x A w ^ 2 = (N : ℝ) * ∑ a ∈ A, ∑ b ∈ A, pair N x (b - a) := by
  simp only [sq, sum_boxCount_mul x A S hS, Finset.mul_sum, pair, ← mul_assoc,
    mul_inv_cancel₀ (show (N : ℝ) ≠ 0 by positivity), one_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold boxCount
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  exact if_congr sub_eq_sub_iff_sub_eq_sub rfl rfl

/-- Finite Cauchy–Schwarz bound with any support containing all the translates
`x i - a`. The sites may coincide and need not lie on a lattice. -/
theorem box_cauchy {N : ℕ} (x : Fin N → E4) (hN : 0 < N)
    (A S : Finset E4) (hA : A.Nonempty) (hS : ∀ i, ∀ a ∈ A, x i - a ∈ S) :
    (N : ℝ) ≤ (S.card : ℝ) * boxAvg A (pair N x) := by
  have hsum : ∑ w ∈ S, boxCount x A w = (A.card : ℝ) * N := by
    simpa using sum_boxCount_mul x A S hS (fun _ => 1)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (boxCount x A)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsum,
    sum_boxCount_sq x hN A S hS] at hcs
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  unfold boxAvg
  rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos ha)]
  apply le_of_mul_le_mul_left _ h
  convert hcs using 1 <;> ring

private lemma sub_mem_D4 {v w : E4} (hv : v ∈ D4) (hw : w ∈ D4) :
    v - w ∈ D4 := by
  obtain ⟨z, hz, ez⟩ := hv
  obtain ⟨t, ht, et⟩ := hw
  refine ⟨fun i => z i - t i, fun i => ?_, ?_⟩
  · change v i - w i = ((z i - t i : ℤ) : ℝ)
    rw [hz, ht, Int.cast_sub]
  · rw [Finset.sum_sub_distrib]
    exact ez.sub et

/-- The support is contained in the original ball enlarged by the largest
physical norm in the fixed box. -/
private lemma box_support {k N : ℕ} (x : Fin N → E4) (y : E4) (r C : ℝ)
    (hx : ∀ i, x i ∈ D4) (hball : ∀ i, dist (site k (x i)) y < r)
    (A : Finset E4) (hD : ∀ a ∈ A, a ∈ D4) (hC : ∀ a ∈ A, ‖site k a‖ ≤ C) :
    ∃ S : Finset E4, (∀ i, ∀ a ∈ A, x i - a ∈ S) ∧
      ∀ w ∈ S, w ∈ D4 ∧ dist (site k w) y < r + C := by
  refine ⟨A.biUnion (fun a => Finset.univ.image (fun i => x i - a)), ?_, ?_⟩
  · exact fun i a ha => Finset.mem_biUnion.mpr
      ⟨a, ha, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  intro w hw
  obtain ⟨a, ha, hw⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨sub_mem_D4 (hx i) (hD a ha), ?_⟩
  rw [show site k (x i - a) = site k (x i) - site k a by unfold site; rw [smul_sub]]
  calc
    _ ≤ dist (site k (x i) - site k a) (site k (x i)) + dist (site k (x i)) y :=
      dist_triangle _ _ _
    _ = dist (site k (x i)) y + ‖site k a‖ := by
      rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, add_comm]
    _ < _ := add_lt_add_of_lt_of_le (hball i) (hC a ha)

private lemma boxAvg_tendsto (N : ℕ → ℕ) (x : ∀ n, Fin (N n) → E4) (μ : Measure E4)
    (hlim : ∀ v ∈ D4, Tendsto (fun n => pair (N n) (x n) v) atTop (𝓝 (coeff μ v)))
    (A : Finset E4) (hD : ∀ a ∈ A, a ∈ D4) :
    Tendsto (fun n => boxAvg A (pair (N n) (x n))) atTop (𝓝 (boxAvg A (coeff μ))) := by
  unfold boxAvg
  apply Tendsto.div_const
  refine tendsto_finsetSum A fun a ha => tendsto_finsetSum A fun b hb => ?_
  exact hlim _ (sub_mem_D4 (hD b hb) (hD a ha))

private lemma density_le_boxAvg {k N : ℕ} (x : Fin N → E4) (y : E4) (r C d u : ℝ)
    (hx : ∀ i, x i ∈ D4) (hball : ∀ i, dist (site k (x i)) y < r)
    (hN : 0 < N) (hu : 0 < u) (hdens : u ≤ (N : ℝ) / volume.real (Metric.ball (0 : E4) r))
    (A : Finset E4) (hA : A.Nonempty) (hD : ∀ a ∈ A, a ∈ D4) (hC : ∀ a ∈ A, ‖site k a‖ ≤ C)
    (hcount : ∀ S : Finset E4, (∀ w ∈ S, w ∈ D4 ∧ dist (site k w) y < r + C) →
      (S.card : ℝ) ≤ d * volume.real (Metric.ball (0 : E4) r)) :
    u ≤ d * boxAvg A (pair N x) := by
  obtain ⟨S, hS, hs⟩ := box_support x y r C hx hball A hD hC
  have hvol : 0 < volume.real (Metric.ball (0 : E4) r) :=
    (div_pos_iff_of_pos_left (show (0 : ℝ) < N by positivity)).mp (hu.trans_le hdens)
  have hnonneg : 0 ≤ boxAvg A (pair N x) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      pair_nonneg _ _ _) (sq_nonneg _)
  refine hdens.trans ((div_le_iff₀ hvol).mpr ?_)
  rw [mul_right_comm d]
  exact (box_cauchy x hN A S hA hS).trans (mul_le_mul_of_nonneg_right (hcount S hs) hnonneg)

/-- Lower bound on the mass of the origin for a coefficient limit of lists of
occurrences in expanding balls. The centers may vary arbitrarily. -/
theorem origin_atom_of_pair {k : ℕ} (hk : Allowed k)
    (hlat : LatticeBoxUpper k) (hfejer : FejerBoxes)
    (N : ℕ → ℕ) (x : ∀ n, Fin (N n) → E4) (R : ℕ → ℝ) (y : ℕ → E4)
    (hR : Tendsto R atTop atTop) (hx : ∀ n i, x n i ∈ D4)
    (hball : ∀ n i, dist (site k (x n i)) (y n) < R n)
    (hN : ∀ n, 0 < N n) (μ : Measure E4) [IsFiniteMeasure μ]
    (hlim : ∀ v ∈ D4, Tendsto (fun n => pair (N n) (x n) v) atTop (𝓝 (coeff μ v)))
    (hred : Reduced μ) (u : ℝ) (hu : 0 < u)
    (hdens : ∀ᶠ n in atTop, u ≤ (N n : ℝ) / volume.real (Metric.ball (0 : E4) (R n))) :
    2 * u / m k ≤ μ.real {0} := by
  have hm : 0 < m k := by rcases hk with rfl | rfl <;> norm_num [m]
  suffices h : u ≤ m k / 2 * μ.real {0} by
    rw [div_le_iff₀ hm]
    linarith
  -- Use the same positive error in both input estimates and let it tend to zero.
  have ht : Tendsto (fun ε : ℝ => (m k / 2 + ε) * (μ.real {0} + ε))
      (𝓝[>] 0) (𝓝 (m k / 2 * μ.real {0})) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (hid.const_add (m k / 2)).mul (hid.const_add (μ.real {0}))
  apply ge_of_tendsto ht
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  obtain ⟨A, hA, hD, havg⟩ := hfejer μ inferInstance hred ε hε
  obtain ⟨a, _, hC⟩ := A.exists_max_image (fun b => ‖site k b‖) hA
  -- Keep A fixed while passing to the coefficient limit.
  refine le_trans ?_ (mul_le_mul_of_nonneg_left havg (show 0 ≤ m k / 2 + ε by positivity))
  apply ge_of_tendsto ((boxAvg_tendsto N x μ hlim A hD).const_mul (m k / 2 + ε))
  filter_upwards [hdens, hR.eventually (hlat ‖site k a‖ ε hε)] with n hn hcount
  exact density_le_boxAvg (x n) (y n) (R n) ‖site k a‖ _ u (hx n) (hball n) (hN n)
    hu hn A hA hD hC (hcount (y n))

end OddGrids
