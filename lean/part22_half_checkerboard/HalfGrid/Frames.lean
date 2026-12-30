-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
@[expose] public section

namespace HalfGrid

open InnerProductSpace
open scoped InnerProductSpace

private theorem frame_sum_bound {V : Type} [NormedAddCommGroup V] (i : Fin 4)
    (f : Fin 4 → V) {r : ℝ} (hr : 0 ≤ r) (hf : ∀ j < i, ‖f j‖ ≤ r) :
    ‖∑ j ∈ Finset.Iio i, f j‖ ≤ 3 * r := by
  calc
    _ ≤ ∑ _j ∈ Finset.Iio i, r :=
      norm_sum_le_of_le _ fun j hj => hf j (Finset.mem_Iio.mp hj)
    _ = (i.val : ℝ) * r := by simp
    _ ≤ 3 * r := mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.val ≤ 3 by omega)) hr

/-- The correction at each Gram–Schmidt step is a sum of earlier normalized columns. -/
private theorem frame_projection (a : Fin 4 → E) (i : Fin 4) :
    a i - gramSchmidt ℝ a i =
      ∑ j ∈ Finset.Iio i, ⟪gramSchmidtNormed ℝ a j, a i⟫_ℝ • gramSchmidtNormed ℝ a j := by
  rw [gramSchmidt_def, sub_sub_cancel]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Submodule.starProjection_singleton, gramSchmidtNormed]
  simp only [RCLike.ofReal_real_eq_id, id_eq, real_inner_smul_left, smul_smul]
  congr 1
  ring

/-- Quantitative Gram–Schmidt. The inner products of a normalized column with later
columns stay small since each projection changes those inner products by at most
the product of two earlier bounds. -/
private theorem frame_basis (a : Fin 4 → E) {τ : ℝ} (hτ : 0 < τ) (hsmall : τ ≤ 1 / 400)
    (hlen : ∀ i, 1 - τ ≤ ‖a i‖ ∧ ‖a i‖ ≤ 1 + τ)
    (hoff : ∀ i k, i < k → |⟪a i, a k⟫_ℝ| ≤ 6 * τ) :
    ∃ b : OrthonormalBasis (Fin 4) ℝ E, ∀ i, ‖b i - a i‖ ≤ 61 * τ := by
  let g := gramSchmidt ℝ a
  let q := gramSchmidtNormed ℝ a
  have hscale (i : Fin 4) : ‖g i‖ • q i = g i := by
    change ‖g i‖ • NormedSpace.normalize (g i) = g i
    exact NormedSpace.norm_smul_normalize _
  have hstep (i : Fin 4) : ‖q i‖ = 1 ∧ ‖q i - a i‖ ≤ 61 * τ ∧
      ∀ k, i < k → |⟪q i, a k⟫_ℝ| ≤ 10 * τ := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hproj : a i - g i = ∑ j ∈ Finset.Iio i, ⟪q j, a i⟫_ℝ • q j :=
        frame_projection a i
      have hcor : ‖a i - g i‖ ≤ 30 * τ := by
        rw [hproj, show 30 * τ = 3 * (10 * τ) by ring]
        refine frame_sum_bound _ _ (by positivity) fun j hj => ?_
        rw [norm_smul, Real.norm_eq_abs, (ih j hj).1, mul_one]
        exact (ih j hj).2.2 i hj
      have hlen' : |‖g i‖ - 1| ≤ 31 * τ := by
        have h := (abs_norm_sub_norm_le (a i) (g i)).trans hcor
        rw [abs_le] at h ⊢
        constructor <;> linarith [hlen i]
      have hg : 9 / 10 ≤ ‖g i‖ := by linarith [(abs_le.mp hlen').1]
      have hq : ‖q i‖ = 1 := by
        change ‖NormedSpace.normalize (g i)‖ = 1
        exact NormedSpace.norm_normalize (norm_pos_iff.mp (by linarith))
      refine ⟨hq, ?_, ?_⟩
      · have hdist : ‖q i - g i‖ = |‖g i‖ - 1| := by
          have heq : q i - g i = (1 - ‖g i‖) • q i := by
            rw [sub_smul, one_smul, hscale]
          rw [heq, norm_smul, Real.norm_eq_abs, hq, mul_one, abs_sub_comm]
        have htri := norm_sub_le (q i - g i) (a i - g i)
        rw [sub_sub_sub_cancel_right, hdist] at htri
        linarith
      · intro k hik
        have hcross : |⟪a i - g i, a k⟫_ℝ| ≤ 3 * (10 * τ * (10 * τ)) := by
          rw [hproj, sum_inner, ← Real.norm_eq_abs]
          refine frame_sum_bound _ _ (by positivity) fun j hj => ?_
          rw [real_inner_smul_left, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((ih j hj).2.2 i hj) ((ih j hj).2.2 k (hj.trans hik))
            (abs_nonneg _) (by positivity)
        have hprod : ‖g i‖ * |⟪q i, a k⟫_ℝ| ≤ 9 * τ := by
          rw [← abs_of_nonneg (norm_nonneg (g i)), ← abs_mul, ← real_inner_smul_left, hscale]
          rw [inner_sub_left, abs_le] at hcross
          rw [abs_le]
          constructor <;> nlinarith [abs_le.mp (hoff i k hik)]
        nlinarith [abs_nonneg ⟪q i, a k⟫_ℝ]
  have hdim : Module.finrank ℝ E = Fintype.card (Fin 4) := finrank_euclideanSpace
  refine ⟨gramSchmidtOrthonormalBasis hdim a, fun i => ?_⟩
  have hne : q i ≠ 0 := norm_ne_zero_iff.mp (by rw [(hstep i).1]; norm_num)
  rw [gramSchmidtOrthonormalBasis_apply hdim hne]
  exact (hstep i).2.1

private theorem frame_sq_dist {τ : ℝ} (hsmall : τ ≤ 1 / 400) (x y : E)
    (h : (1 - τ) * ‖x‖ ≤ ‖y‖ ∧ ‖y‖ ≤ (1 + τ) * ‖x‖) :
    |‖y‖ ^ 2 - ‖x‖ ^ 2| ≤ 3 * τ * ‖x‖ ^ 2 := by
  have hdiff : |‖y‖ - ‖x‖| ≤ τ * ‖x‖ := by
    rw [abs_le]
    constructor <;> linarith
  have hsum : ‖y‖ + ‖x‖ ≤ 3 * ‖x‖ := by nlinarith [norm_nonneg x]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖y‖ + ‖x‖)]
  calc
    _ ≤ 3 * ‖x‖ * (τ * ‖x‖) := mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Polarize the three squared distances in the triangle based at the origin. -/
private theorem frame_polarize {τ : ℝ} (hsmall : τ ≤ 1 / 400) (f : E → E) (hzero : f 0 = 0)
    (hf : ∀ x y : E, (1 - τ) * ‖x - y‖ ≤ ‖f x - f y‖ ∧
      ‖f x - f y‖ ≤ (1 + τ) * ‖x - y‖) (x y : E) :
    2 * |⟪f x, f y⟫_ℝ - ⟪x, y⟫_ℝ| ≤
      3 * τ * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖x - y‖ ^ 2) := by
  have hs (u v : E) := frame_sq_dist hsmall (u - v) (f u - f v) (hf u v)
  have hx := hs x 0
  have hy := hs y 0
  have hxy := hs x y
  simp only [hzero, sub_zero, abs_le] at hx hy
  rw [norm_sub_sq_real, norm_sub_sq_real, abs_le] at hxy
  rw [norm_sub_sq_real]
  rcases le_total 0 (⟪f x, f y⟫_ℝ - ⟪x, y⟫_ℝ) with h | h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_nonpos h]
    linarith

/-- Approximate a map fixing the origin by the isometry sending coordinate vectors
to the orthonormalized images of those vectors. -/
private theorem frame_at_zero {τ : ℝ} (hτ : 0 < τ) (hsmall : τ ≤ 1 / 400)
    (f : E → E) (hzero : f 0 = 0)
    (hf : ∀ x y : E, (1 - τ) * ‖x - y‖ ≤ ‖f x - f y‖ ∧
      ‖f x - f y‖ ≤ (1 + τ) * ‖x - y‖) :
    ∃ A : E ≃ₗᵢ[ℝ] E, ∀ u : E, ‖f u - A u‖ ≤ 128 * τ * (1 + ‖u‖) ^ 2 := by
  let e : Fin 4 → E := fun i => EuclideanSpace.single i 1
  have he : Orthonormal ℝ e := EuclideanSpace.orthonormal_single
  have hp := frame_polarize hsmall f hzero hf
  have hlen (i : Fin 4) : 1 - τ ≤ ‖f (e i)‖ ∧ ‖f (e i)‖ ≤ 1 + τ := by
    simpa only [hzero, sub_zero, he.1 i, mul_one] using hf (e i) 0
  have hoff (i k : Fin 4) (hik : i < k) : |⟪f (e i), f (e k)⟫_ℝ| ≤ 6 * τ := by
    have h := hp (e i) (e k)
    rw [norm_sub_sq_real, he.1 i, he.1 k, he.2 hik.ne, sub_zero] at h
    linarith
  obtain ⟨b, hb⟩ := frame_basis (fun i => f (e i)) hτ hsmall hlen hoff
  refine ⟨b.repr.symm, fun u => ?_⟩
  have hfu : ‖f u‖ ≤ (1 + ‖u‖) ^ 2 := by
    have h := (hf u 0).2
    rw [hzero, sub_zero, sub_zero] at h
    nlinarith [norm_nonneg u]
  have hcoord (i : Fin 4) : |⟪f (e i), f u⟫_ℝ - u i| ≤ 3 * τ * (1 + ‖u‖) ^ 2 := by
    have h := hp (e i) u
    have hin : ⟪e i, u⟫_ℝ = u i := by simp [e, EuclideanSpace.inner_single_left]
    rw [he.1 i, hin] at h
    have hdist : ‖e i - u‖ ≤ 1 + ‖u‖ := by simpa only [he.1 i] using norm_sub_le (e i) u
    have hsum : 1 ^ 2 + ‖u‖ ^ 2 + ‖e i - u‖ ^ 2 ≤ 2 * (1 + ‖u‖) ^ 2 := by
      nlinarith [norm_nonneg u, norm_nonneg (e i - u)]
    linarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 3 * τ)]
  refine le_trans (b.norm_le_card_mul_iSup_norm_inner _) ?_
  have hdim : Real.sqrt (Fintype.card (Fin 4) : ℝ) = 2 := by norm_num
  rw [hdim, show 128 * τ * (1 + ‖u‖) ^ 2 = 2 * (64 * τ * (1 + ‖u‖) ^ 2) by ring]
  refine mul_le_mul_of_nonneg_left (ciSup_le fun i => ?_) (by norm_num)
  rw [Real.norm_eq_abs, inner_sub_right, ← b.repr_apply_apply (b.repr.symm u),
    LinearIsometryEquiv.apply_symm_apply]
  have herr : |⟪b i - f (e i), f u⟫_ℝ| ≤ 61 * τ * (1 + ‖u‖) ^ 2 :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hb i) hfu (norm_nonneg _) (by positivity))
  have hi := hcoord i
  rw [inner_sub_left, abs_le] at herr
  rw [abs_le] at hi ⊢
  constructor <;> linarith

/-- Compare the two frames on a unit vector by writing their difference as a sum
of three approximation errors, then use homogeneity. -/
private theorem frame_change {τ : ℝ} (hτ : 0 < τ) (F : E → E) (O : E → E ≃ₗᵢ[ℝ] E)
    (hO : ∀ x u : E, ‖F (x + u) - F x - O x u‖ ≤ 128 * τ * (1 + ‖u‖) ^ 2)
    (x v u : E) :
    ‖O (x + v) u - O x u‖ ≤ 1152 * τ * (1 + ‖v‖) ^ 2 * ‖u‖ := by
  let r (y z : E) := F (y + z) - F y - O y z
  have hb (y z : E) (hz : ‖z‖ ≤ ‖v‖ + 1) :
      ‖r y z‖ ≤ 512 * τ * (1 + ‖v‖) ^ 2 := by
    have hs : (1 + ‖z‖) ^ 2 ≤ 4 * (1 + ‖v‖) ^ 2 := by
      nlinarith [norm_nonneg z, norm_nonneg v]
    refine (hO y z).trans ?_
    linarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 128 * τ)]
  have hunit (w : E) (hw : ‖w‖ = 1) :
      ‖O (x + v) w - O x w‖ ≤ 1152 * τ * (1 + ‖v‖) ^ 2 := by
    have hdiff : O (x + v) w - O x w = r x (v + w) - r x v - r (x + v) w := by
      simp only [r, map_add, add_assoc]
      abel
    have h1 := hb x (v + w) (by simpa only [hw] using norm_add_le v w)
    have h2 := hb (x + v) w (by linarith [norm_nonneg v])
    rw [hdiff]
    calc
      _ ≤ ‖r x (v + w) - r x v‖ + ‖r (x + v) w‖ := norm_sub_le _ _
      _ ≤ 512 * τ * (1 + ‖v‖) ^ 2 + 128 * τ * (1 + ‖v‖) ^ 2 +
          512 * τ * (1 + ‖v‖) ^ 2 :=
        add_le_add ((norm_sub_le _ _).trans (add_le_add h1 (hO x v))) h2
      _ = _ := by ring
  obtain rfl | hu := eq_or_ne u 0
  · simp
  let w := NormedSpace.normalize u
  have hscale : ‖u‖ • w = u := NormedSpace.norm_smul_normalize _
  calc
    _ = ‖‖u‖ • (O (x + v) w - O x w)‖ := by rw [smul_sub, ← map_smul, ← map_smul, hscale]
    _ = ‖O (x + v) w - O x w‖ * ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg u), mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hunit w (NormedSpace.norm_normalize hu)) (norm_nonneg _)

/-- A small bi-Lipschitz distortion admits orthogonal frames at all base points,
with quadratic bounds for the approximation error and the variation of the frames. -/
theorem frames :
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ F : E ≃ₜ E,
        (∀ x y : E, (1 - τ) * ‖x - y‖ ≤ ‖F x - F y‖ ∧
          ‖F x - F y‖ ≤ (1 + τ) * ‖x - y‖) →
        ∃ O : E → E ≃ₗᵢ[ℝ] E,
          (∀ x u : E, ‖F (x + u) - F x - O x u‖ ≤ C * τ * (1 + ‖u‖) ^ 2) ∧
          ∀ x v u : E, ‖O (x + v) u - O x u‖ ≤ C * τ * (1 + ‖v‖) ^ 2 * ‖u‖ := by
  refine ⟨1152, 1 / 400, by norm_num, by norm_num, ?_⟩
  intro τ hτ hsmall F hF
  have hex (x : E) : ∃ A : E ≃ₗᵢ[ℝ] E, ∀ u : E,
      ‖F (x + u) - F x - A u‖ ≤ 128 * τ * (1 + ‖u‖) ^ 2 := by
    refine frame_at_zero hτ hsmall (fun u => F (x + u) - F x) (by simp) ?_
    intro u v
    simpa only [sub_sub_sub_cancel_right, add_sub_add_left_eq_sub] using hF (x + u) (x + v)
  choose O hO using hex
  refine ⟨O, fun x u => (hO x u).trans ?_, frame_change hτ F O hO⟩
  gcongr
  norm_num

end HalfGrid
