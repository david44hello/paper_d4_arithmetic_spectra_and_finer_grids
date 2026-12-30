-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Base
public import OddGrids.Boxes

/-! # Fejér averages over centered checkerboard balls (§§3–4)

Translate a ball by a fixed lattice vector. By convexity, the points lost
under translation are the first points of their lattice lines in the ball.
Packing disjoint translates of these points into a larger cube shows that
their fraction tends to zero. This gives cancellation of the real characters
and also allows the same balls to be used for stationary empirical means.
-/

@[expose] public section
noncomputable section
namespace OddGrids
open Real MeasureTheory Filter
open scoped Topology Classical InnerProductSpace

private lemma add_D {x y : E4} (hx : x ∈ D4) (hy : y ∈ D4) : x + y ∈ D4 := by
  obtain ⟨z,hz,ez⟩ := hx
  obtain ⟨w,hw,ew⟩ := hy
  exact ⟨z + w, by simp [hz, hw], by simpa [Finset.sum_add_distrib] using ez.add ew⟩

private lemma neg_D {x : E4} (hx : x ∈ D4) : -x ∈ D4 := by
  obtain ⟨z,hz,ez⟩ := hx
  exact ⟨-z, by simp [hz], by simpa using ez.neg⟩

private lemma nsmul_D {v : E4} (hv : v ∈ D4) (i : ℕ) : (i : ℝ) • v ∈ D4 := by
  induction i with
  | zero => simp only [Nat.cast_zero, zero_smul]; exact ⟨0, by simp, by simp⟩
  | succ i ih => rw [Nat.cast_succ, add_smul, one_smul]; exact add_D ih hv

/-- Lattice balls in unscaled coordinates, with radii tending to infinity. -/
def fejerBox (n : ℕ) : Finset E4 :=
  ((checkerboard.window (4 * ((n : ℝ) + 1))).image checkerboard.pos)

theorem mem_fejerBox {n : ℕ} {x : E4} :
    x ∈ fejerBox n ↔ x ∈ D4 ∧ ‖x‖ < 4 * ((n : ℝ) + 1) := by
  rw [fejerBox, Finset.mem_image]
  simp only [Config.window, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, h, rfl⟩
    exact ⟨a.property, h⟩
  · exact fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩

theorem fejerBox_nonempty (n : ℕ) : (fejerBox n).Nonempty := by
  refine ⟨0, mem_fejerBox.mpr ⟨⟨0, by simp, by simp⟩, ?_⟩⟩
  rw [norm_zero]
  positivity

private lemma card_lower (n : ℕ) : (n + 1)^4 ≤ (fejerBox n).card := by
  let f (z : Fin 4 → Fin (n + 1)) : E4 := WithLp.toLp 2 fun i => 2 * (z i).val
  have hf : Function.Injective f := by
    intro a b h
    ext i
    have hi : 2 * ((a i).val : ℝ) = 2 * ((b i).val : ℝ) := congrArg (fun x : E4 => x i) h
    exact_mod_cast (show ((a i).val : ℝ) = (b i).val by linarith)
  have hsub : Finset.univ.image f ⊆ fejerBox n := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_fejerBox]
    constructor
    · refine ⟨fun i => 2 * ((z i).val : ℤ), by simp [f], ?_⟩
      rw [← Finset.mul_sum]
      exact even_two_mul _
    · have h : ‖f z‖^2 ≤ ∑ _i : Fin 4, (2 * (n : ℝ))^2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
        have hi : ((z i).val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (z i).isLt
        exact pow_le_pow_left₀ (by change 0 ≤ 2 * ((z i).val : ℝ); positivity)
          (mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 2)) _
      simp at h
      nlinarith [show (0 : ℝ) ≤ n by positivity]
  simpa [Finset.card_image_of_injective _ hf, Fintype.card_fun] using Finset.card_le_card hsub

private def cube (N : ℕ) : Finset E4 :=
  (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(N : ℤ)) (N : ℤ)).image intVec

private lemma card_cube (N : ℕ) : (cube N).card ≤ (2 * N + 1)^4 := by
  unfold cube
  refine Finset.card_image_le.trans ?_
  have h : ((N : ℤ) + 1 + (N : ℤ)).toNat = 2 * N + 1 := by omega
  simp [Fintype.card_piFinset, Int.card_Icc, h]

private lemma mem_cube {N : ℕ} {x : E4} (hx : x ∈ D4) (h : ‖x‖ ≤ N) : x ∈ cube N := by
  obtain ⟨z, hz, _⟩ := hx
  refine Finset.mem_image.mpr ⟨z, Fintype.mem_piFinset.mpr fun i => ?_, by ext i; exact (hz i).symm⟩
  have hi : |(z i : ℝ)| ≤ N := by
    rw [← hz, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x i).trans h
  exact Finset.mem_Icc.mpr (by exact_mod_cast abs_le.mp hi)

/-- Labels x in the ball for which x − v is outside the label set. -/
private def entries (n : ℕ) (v : E4) :=
  fejerBox n \ (fejerBox n).image (· + v)

private lemma entry_order {n : ℕ} {v x y : E4} (hv : v ∈ D4)
    (hx : x ∈ entries n v) (hy : y ∈ entries n v) {i j : ℕ}
    (he : x + (i : ℝ) • v = y + (j : ℝ) • v) : j ≤ i := by
  by_contra! hij
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hD,hx⟩ := mem_fejerBox.mp hx
  have hy' := (mem_fejerBox.mp (Finset.mem_sdiff.mp hy).1).2
  have ht : 1 ≤ (j : ℝ) - i := by
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast hij
  have ht' : 0 < (j : ℝ) - i := by linarith
  have hdiff : y - x = ((j : ℝ) - i) • (-v) := by
    rw [sub_smul, smul_neg, smul_neg, neg_sub_neg, sub_eq_sub_iff_add_eq_add]
    exact he.symm.trans (add_comm _ _)
  have h := (convex_ball (0 : E4) (4 * ((n : ℝ) + 1))).add_smul_sub_mem
    (show x ∈ Metric.ball _ _ by simpa [Metric.mem_ball] using hx)
    (show y ∈ Metric.ball _ _ by simpa [Metric.mem_ball] using hy')
    (show ((j : ℝ) - i)⁻¹ ∈ Set.Icc (0 : ℝ) 1 from
      ⟨(inv_pos.mpr ht').le, inv_le_one_of_one_le₀ ht⟩)
  rw [hdiff, inv_smul_smul₀ ht'.ne', Metric.mem_ball, dist_zero_right] at h
  exact hn (Finset.mem_image.mpr ⟨x + -v, mem_fejerBox.mpr ⟨add_D hD (neg_D hv), h⟩,
    by abel⟩)

/-- Pack n+1 disjoint translates into one cube of side O(n+1). -/
private lemma entry_card {v : E4} (hv : v ∈ D4) {K : ℕ} (hK : ‖v‖ ≤ K) (n : ℕ) :
    (entries n v).card * (n + 1) ≤ (2 * (4 + K) + 1)^4 * (fejerBox n).card := by
  let S := entries n v ×ˢ Finset.range (n + 1)
  let N := (4 + K) * (n + 1)
  let f (p : E4 × ℕ) := p.1 + (p.2 : ℝ) • v
  have hf : Set.MapsTo f S (cube N) := by
    rintro ⟨x,i⟩ h
    obtain ⟨hx,hi⟩ := Finset.mem_product.mp h
    obtain ⟨hD,hx⟩ := mem_fejerBox.mp (Finset.mem_sdiff.mp hx).1
    refine mem_cube (add_D hD (nsmul_D hv i)) ((norm_add_le _ _).trans ?_)
    have hi' : (i : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (Finset.mem_range.mp hi).le
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    unfold N
    push_cast
    change ‖x‖ < _ at hx
    nlinarith [mul_le_mul hi' hK (norm_nonneg _) (by positivity)]
  have hinj : Set.InjOn f S := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy h
    have hx' : x ∈ entries n v := (Finset.mem_product.mp hx).1
    have hy' : y ∈ entries n v := (Finset.mem_product.mp hy).1
    have hij : i = j := le_antisymm (entry_order hv hy' hx' h.symm) (entry_order hv hx' hy' h)
    subst j
    exact Prod.ext (add_right_cancel (show x + (i : ℝ) • v = y + (i : ℝ) • v from h)) rfl
  have h := Finset.card_le_card_of_injOn f hf hinj
  unfold S at h
  rw [Finset.card_product, Finset.card_range] at h
  calc
    _ ≤ (2 * N + 1)^4 := h.trans (card_cube N)
    _ ≤ ((2 * (4 + K) + 1) * (n + 1))^4 := by
      gcongr
      unfold N
      nlinarith
    _ ≤ _ := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (card_lower n)

private lemma sum_bound (A : Finset E4) (f : E4 → ℝ) (hf : ∀ x ∈ A, |f x| ≤ 1) :
    |∑ x ∈ A, f x| ≤ (A.card : ℝ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum hf

private lemma sum_shift_bound {v : E4} (hv : v ∈ D4) (n : ℕ)
    (f : E4 → ℝ) (hf : ∀ x ∈ D4, |f x| ≤ 1) :
    |(∑ x ∈ fejerBox n, f (x + v)) - ∑ x ∈ fejerBox n, f x| ≤ 2 * (entries n v).card := by
  let A := fejerBox n
  let B := A.image (· + v)
  have hinj : Function.Injective (· + v) := fun _ _ h => add_right_cancel h
  have hc : (B \ A).card = (A \ B).card := by
    have h := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm, show B.card = A.card from Finset.card_image_of_injective A hinj] at h
    exact Nat.add_right_cancel (h.trans (Finset.card_sdiff_add_card_inter A B).symm)
  have hs : ∑ x ∈ B, f x = ∑ x ∈ fejerBox n, f (x + v) := Finset.sum_image hinj.injOn
  rw [← hs, ← Finset.sum_sdiff_sub_sum_sdiff, two_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · change _ ≤ ((A \ B).card : ℝ)
    rw [← hc]
    apply sum_bound
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hy).1
    exact hf _ (add_D (mem_fejerBox.mp hx).1 hv)
  · exact sum_bound _ f fun x hx => hf x (mem_fejerBox.mp (Finset.mem_sdiff.mp hx).1).1

/-- Translation by any fixed checkerboard vector has vanishing effect on
averages, uniformly for functions bounded by one on the lattice. -/
theorem tendsto_fejerBox_shift {v : E4} (hv : v ∈ D4) (f : ℕ → E4 → ℝ)
    (hf : ∀ n, ∀ x ∈ D4, |f n x| ≤ 1) :
    Tendsto (fun n => ((∑ x ∈ fejerBox n, f n (x + v)) -
      ∑ x ∈ fejerBox n, f n x) / ((fejerBox n).card : ℝ)) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := exists_nat_ge ‖v‖
  let C := (2 * (4 + K) + 1)^4
  have ht : Tendsto (fun n : ℕ => (2 * (C : ℝ)) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine squeeze_zero_norm (fun n => ?_) ht
  have ha : (0 : ℝ) < (fejerBox n).card := by exact_mod_cast (fejerBox_nonempty n).card_pos
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ha, div_le_div_iff₀ ha (by positivity)]
  have hc : ((entries n v).card : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ (C : ℝ) * (fejerBox n).card := by
    exact_mod_cast entry_card hv hK n
  refine (mul_le_mul_of_nonneg_right (sum_shift_bound hv n (f n) (hf n)) (by positivity)).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

private def cosine (t v : E4) := Real.cos (2 * π * ⟪v,t⟫_ℝ)

/-- Testing eᵢ + e₀ suffices. In particular, 2t₀ is integral, and all
coordinates of t belong to the same coset modulo the integers. -/
private lemma dual_of_cosine {t : E4} (h : ∀ v ∈ D4, cosine t v = 1) : t ∈ P4 := by
  have hi (i : Fin 4) : ∃ n : ℤ, t i + t 0 = n := by
    let v := EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single 0 (1 : ℝ)
    have hv : v ∈ D4 := by
      refine ⟨Pi.single i 1 + Pi.single 0 1, ?_, ?_⟩
      · intro j
        simp [v, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply]
      · simp [Pi.single_apply, Finset.sum_add_distrib]
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp (h v hv)
    refine ⟨n, mul_left_cancel₀ (show (2 : ℝ) * π ≠ 0 by positivity) ?_⟩
    simpa [v, inner_add_left, EuclideanSpace.inner_single_left, mul_comm (2 * π)] using hn.symm
  choose z hz using hi
  obtain ⟨r, hr | hr⟩ := Int.even_or_odd' (z 0)
  · left
    refine ⟨fun i => z i - r, fun i => ?_⟩
    have h0 := hz 0
    rw [hr] at h0
    push_cast at h0 ⊢
    linarith [hz i]
  · right
    refine ⟨fun i => z i - r - 1, fun i => ?_⟩
    have h0 := hz 0
    rw [hr] at h0
    push_cast at h0 ⊢
    linarith [hz i]

/-- The inner average in the double sum, as a function of its base point. -/
private def row (n : ℕ) (t x : E4) : ℝ :=
  (∑ b ∈ fejerBox n, cosine t (b - x)) / ((fejerBox n).card : ℝ)

private lemma avg_bound (n : ℕ) (f : E4 → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |(∑ x ∈ fejerBox n, f x) / ((fejerBox n).card : ℝ)| ≤ 1 := by
  have ha : (0 : ℝ) < (fejerBox n).card := by exact_mod_cast (fejerBox_nonempty n).card_pos
  rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, one_mul]
  exact sum_bound _ _ fun x _ => hf x

private lemma row_bound (n : ℕ) (t x : E4) : |row n t x| ≤ 1 :=
  avg_bound n _ fun _ => Real.abs_cos_le_one _

private lemma box_row (n : ℕ) (t : E4) :
    boxAvg (fejerBox n) (cosine t) =
      (∑ x ∈ fejerBox n, row n t x) / ((fejerBox n).card : ℝ) := by
  simp only [boxAvg, row, ← Finset.sum_div, div_div, sq]

private lemma row_translate (n : ℕ) (t x v : E4) :
    row n t (x + v) + row n t (x + -v) = 2 * cosine t v * row n t x := by
  unfold row
  rw [← add_div, ← Finset.sum_add_distrib, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show b - (x + v) = b - x - v by abel, show b - (x + -v) = b - x + v by abel]
  simp only [cosine, inner_add_left, inner_sub_left, mul_add, mul_sub, Real.cos_sub, Real.cos_add]
  ring

private lemma kernel_vanish {t : E4} (ht : t ∉ P4) :
    Tendsto (fun n => boxAvg (fejerBox n) (cosine t)) atTop (𝓝 0) := by
  obtain ⟨v,hv,hc⟩ : ∃ v ∈ D4, cosine t v ≠ 1 := by
    by_contra! h
    exact ht (dual_of_cosine h)
  have hne : 2 * cosine t v - 2 ≠ 0 := by intro h; apply hc; linarith
  have hs {w : E4} (hw : w ∈ D4) := tendsto_fejerBox_shift hw (fun n => row n t)
    (fun n x _ => row_bound n t x)
  have h := ((hs hv).add (hs (neg_D hv))).div_const (2 * cosine t v - 2)
  rw [zero_add, zero_div] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [box_row, div_eq_iff hne, ← add_div, div_mul_eq_mul_div]
  congr 1
  have hr : (∑ x ∈ fejerBox n, row n t (x + v)) + (∑ x ∈ fejerBox n, row n t (x + -v)) =
      2 * cosine t v * ∑ x ∈ fejerBox n, row n t x := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => row_translate n t x v
  linarith

private lemma kernel_limit {t : E4} (ht : t ∈ P4 → t = 0) :
    Tendsto (fun n => boxAvg (fejerBox n) (cosine t)) atTop
      (𝓝 (({0} : Set E4).indicator (1 : E4 → ℝ) t)) := by
  by_cases h : t = 0
  · subst t
    have h1 (n : ℕ) : boxAvg (fejerBox n) (cosine 0) = 1 := by
      have hc : ((fejerBox n).card : ℝ) ≠ 0 := by
        exact_mod_cast (fejerBox_nonempty n).card_pos.ne'
      simp [boxAvg, cosine, sq, hc]
    simp [h1]
  · rw [Set.indicator_of_notMem (show t ∉ ({0} : Set E4) from h)]
    exact kernel_vanish (mt ht h)

private lemma kernel_integral (μ : Measure E4) [IsFiniteMeasure μ] (A : Finset E4) :
    (∫ t, boxAvg A (cosine t) ∂μ) = boxAvg A (coeff μ) := by
  have hc (v : E4) : Integrable (fun t => cosine t v) μ := by
    refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable ?_) ?_
    · unfold cosine
      fun_prop
    · exact Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  unfold boxAvg
  rw [integral_div, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    exact integral_finsetSum A (f := fun b t => cosine t (b - a)) (fun b _ => hc (b - a))
  · exact fun a _ => integrable_finsetSum A fun b _ => hc (b - a)

/-- The coefficient averages tend to the full mass of the origin for every
finite reduced measure. No positivity assumption on the coefficients is used. -/
theorem tendsto_fejerBox_coeff (μ : Measure E4) [IsFiniteMeasure μ] (hred : Reduced μ) :
    Tendsto (fun n => boxAvg (fejerBox n) (coeff μ)) atTop (𝓝 (μ.real {0})) := by
  simp_rw [← kernel_integral]
  rw [← integral_indicator_one (measurableSet_singleton (0 : E4))]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
  · intro n
    apply Continuous.aestronglyMeasurable
    unfold boxAvg cosine
    fun_prop
  · intro n
    exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, box_row]
      exact avg_bound n _ (row_bound n t)
  · filter_upwards [hred] with t ht using kernel_limit ht

/-- The one-sided finite-box estimate of §3. -/
theorem fejer_boxes : FejerBoxes := by
  intro μ hμ hred ε hε
  obtain ⟨n, hn⟩ := ((tendsto_fejerBox_coeff μ hred).eventually_lt_const
    (lt_add_of_pos_right (μ.real {0}) hε)).exists
  exact ⟨fejerBox n, fejerBox_nonempty n, fun _ hx => (mem_fejerBox.mp hx).1, hn.le⟩

end OddGrids
