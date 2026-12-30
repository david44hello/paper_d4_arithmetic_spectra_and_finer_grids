-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
@[expose] public section
namespace HalfGrid

noncomputable section
open Function Finset

/-- The average on the translate by `x` of the four-dimensional box
with each coordinate ranging from 0 through `L - 1`. -/
def boxAvg (L : ℕ) (s : G → E) : G → E :=
  [0, 1, 2, 3].foldr (fun (i : Fin 4) (f : G → E) x =>
    (L : ℝ)⁻¹ • ∑ n ∈ range L, f (x + Pi.single i (n : ℤ))) s

/-- The part of a label left after subtracting the box average. -/
def boxResidual (L : ℕ) (s : G → E) (x : G) : E := s x - boxAvg L s x

variable {s : G → E} {L : ℕ} {J : ℝ}

private lemma shift_finite (hs : HasFiniteSupport s) (v : G) :
    HasFiniteSupport (fun x => s (x + v)) :=
  hs.fun_comp_of_injective (Equiv.addRight v).injective

private lemma norm_finite (hs : HasFiniteSupport s) :
    HasFiniteSupport (fun x => ‖s x‖) :=
  hs.fun_comp (g := norm) norm_zero

private lemma shift_sum {A : Type} [AddCommMonoid A] (f : G → A) (v : G) :
    (∑ᶠ x, f (x + v)) = ∑ᶠ x, f x :=
  finsum_comp_equiv (Equiv.addRight v) (f := f)

/-- Extension of generator estimates to a displacement in root coordinates. -/
private lemma extend_steps (P : G → ℝ → Prop) (hzero : P 0 0)
    (hadd : ∀ {v w : G} {a b : ℝ}, P v a → P w b → P (v + w) (a + b))
    (hneg : ∀ {v : G} {a : ℝ}, P v a → P (-v) a)
    (hstep : ∀ i : Fin 4, P (Pi.single i 1) J) (v : G) :
    P v ((∑ i, |(v i : ℝ)|) * J) := by
  have hn (i : Fin 4) (n : ℕ) : P (Pi.single i (n : ℤ)) ((n : ℝ) * J) := by
    induction n with
    | zero => simpa using hzero
    | succ n ih =>
      simpa only [Nat.cast_succ, Pi.single_add, add_mul, one_mul] using hadd ih (hstep i)
  have hz (i : Fin 4) (z : ℤ) : P (Pi.single i z) (|(z : ℝ)| * J) := by
    obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
    · simpa using hn i n
    · simpa [Pi.single_neg] using hneg (hn i n)
  have hsum (a : Finset (Fin 4)) :
      P (∑ i ∈ a, Pi.single i (v i)) (∑ i ∈ a, |(v i : ℝ)| * J) := by
    induction a using Finset.induction_on with
    | empty => simpa using hzero
    | @insert i a hi ih =>
      rw [sum_insert hi, sum_insert hi]
      exact hadd (hz i (v i)) ih
  simpa only [univ_sum_single, sum_mul] using hsum univ

private lemma l1_triangle {f g h : G → E} (hf : HasFiniteSupport f)
    (hg : HasFiniteSupport g) (hh : HasFiniteSupport h) :
    (∑ᶠ x, ‖f x - h x‖) ≤ (∑ᶠ x, ‖f x - g x‖) + ∑ᶠ x, ‖g x - h x‖ := by
  rw [← finsum_add_distrib (norm_finite (hf.fun_sub hg)) (norm_finite (hg.fun_sub hh))]
  exact finsum_le_finsum (norm_finite (hf.fun_sub hh))
    ((norm_finite (hf.fun_sub hg)).add (norm_finite (hg.fun_sub hh)))
    (fun x => norm_sub_le_norm_sub_add_norm_sub (f x) (g x) (h x))

/-- Telescoping the total variations of a finitely supported label along root steps. -/
theorem label_variation_le (hs : HasFiniteSupport s)
    (hJ : ∀ i : Fin 4, (∑ᶠ x, ‖s (x + Pi.single i 1) - s x‖) ≤ J) (v : G) :
    (∑ᶠ x, ‖s (x + v) - s x‖) ≤ (∑ i, |(v i : ℝ)|) * J := by
  refine extend_steps (fun w a => (∑ᶠ x, ‖s (x + w) - s x‖) ≤ a) ?_ ?_ ?_ hJ v
  · simp
  · intro u w a b hu hw
    refine (l1_triangle (shift_finite hs (u + w)) (shift_finite hs u) hs).trans ?_
    have he := shift_sum (fun x => ‖s (x + w) - s x‖) u
    simp only [add_assoc] at he
    rw [he]
    exact (add_le_add hw hu).trans_eq (add_comm b a)
  · intro u a hu
    rw [← shift_sum (fun x => ‖s (x + -u) - s x‖) u]
    simpa only [add_neg_cancel_right, norm_sub_rev] using hu

private lemma pointwise_variation {C : ℝ}
    (hC : ∀ (i : Fin 4) (x : G), ‖s (x + Pi.single i 1) - s x‖ ≤ C) (v : G) :
    ∀ x : G, ‖s (x + v) - s x‖ ≤ (∑ i, |(v i : ℝ)|) * C := by
  refine extend_steps (fun w a => ∀ x, ‖s (x + w) - s x‖ ≤ a) ?_ ?_ ?_ hC v
  · simp
  · intro u w a b hu hw x
    rw [← add_assoc]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (s (x + u)) _).trans
      ((add_le_add (hw (x + u)) (hu x)).trans_eq (add_comm b a))
  · intro u a hu x
    rw [norm_sub_rev]
    simpa only [add_assoc, neg_add_cancel, add_zero] using hu (x + -u)

private def mean (L : ℕ) (f : ℕ → G → E) (x : G) : E :=
  (L : ℝ)⁻¹ • ∑ n ∈ range L, f n x

private lemma mean_finite {f : ℕ → G → E} (hf : ∀ n, HasFiniteSupport (f n)) :
    HasFiniteSupport (mean L f) :=
  (HasFiniteSupport.sum hf (range L)).fun_comp
    (g := fun y : E => (L : ℝ)⁻¹ • y) (smul_zero _)

private lemma mean_norm_le (f : ℕ → G → E) (x : G) :
    ‖mean L f x‖ ≤ (L : ℝ)⁻¹ * ∑ n ∈ range L, ‖f n x‖ := by
  rw [mean, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (L : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

private lemma mean_l1_le {f : ℕ → G → E} (hf : ∀ n, HasFiniteSupport (f n)) :
    (∑ᶠ x, ‖mean L f x‖) ≤ (L : ℝ)⁻¹ * ∑ n ∈ range L, ∑ᶠ x, ‖f n x‖ := by
  rw [sum_finsum_comm (range L) (fun n x => ‖f n x‖) (fun n _ => norm_finite (hf n)),
    mul_finsum]
  exact finsum_le_finsum (norm_finite (mean_finite hf))
    ((HasFiniteSupport.sum (fun n => norm_finite (hf n)) (range L)).mul_right
      (fun _ => (L : ℝ)⁻¹)) (mean_norm_le f)

private lemma mean_bound (hL : 0 < L) {a : ℕ → ℝ} {b : ℝ} (h : ∀ n, a n ≤ b) :
    (L : ℝ)⁻¹ * ∑ n ∈ range L, a n ≤ b := by
  rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < L)]
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    (sum_le_sum (s := range L) fun n _ => h n)

private def line (L : ℕ) (i : Fin 4) (s : G → E) : G → E :=
  mean L (fun n x => s (x + Pi.single i (n : ℤ)))

private lemma line_finite (hs : HasFiniteSupport s) (i : Fin 4) :
    HasFiniteSupport (line L i s) :=
  mean_finite fun n => shift_finite hs (Pi.single i (n : ℤ))

private lemma line_norm_le (hL : 0 < L) {b : ℝ} (hs : ∀ x, ‖s x‖ ≤ b)
    (i : Fin 4) (x : G) : ‖line L i s x‖ ≤ b :=
  (mean_norm_le _ x).trans (mean_bound hL fun _ => hs _)

private lemma line_l1_le (hL : 0 < L) (hs : HasFiniteSupport s) (i : Fin 4) :
    (∑ᶠ x, ‖line L i s x‖) ≤ ∑ᶠ x, ‖s x‖ := by
  let f := fun (n : ℕ) (x : G) => s (x + Pi.single i (n : ℤ))
  have hf (n : ℕ) : HasFiniteSupport (f n) := shift_finite hs (Pi.single i (n : ℤ))
  have h (n : ℕ) : (∑ᶠ x, ‖f n x‖) ≤ ∑ᶠ x, ‖s x‖ :=
    (shift_sum (fun x => ‖s x‖) (Pi.single i (n : ℤ))).le
  exact (mean_l1_le (L := L) hf).trans (mean_bound hL h)

private lemma line_change (L : ℕ) (i : Fin 4) (s : G → E) (v : G) :
    (fun x => line L i s (x + v) - line L i s x) =
      line L i (fun x => s (x + v) - s x) := by
  funext x
  simp only [line, mean, ← smul_sub, ← sum_sub_distrib]
  simp only [add_right_comm x v]

/-- Along the averaged coordinate the change is a difference of the two endpoints. -/
private lemma line_unit (L : ℕ) (i : Fin 4) (s : G → E) (x : G) :
    line L i s (x + Pi.single i 1) - line L i s x =
      (L : ℝ)⁻¹ • (s (x + Pi.single i (L : ℤ)) - s x) := by
  simp only [line, mean, ← smul_sub, ← sum_sub_distrib]
  congr 1
  have h := sum_range_sub (fun n : ℕ => s (x + Pi.single i (n : ℤ))) L
  simpa [Pi.single_add, add_assoc, add_comm, add_left_comm] using h

private lemma line_unit_bound (L : ℕ) (hs : ∀ x, ‖s x‖ ≤ 1) (i : Fin 4) (x : G) :
    ‖line L i s (x + Pi.single i 1) - line L i s x‖ ≤ 2 / (L : ℝ) := by
  rw [line_unit, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (L : ℝ)⁻¹),
    div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sub_le _ _).trans ((add_le_add (hs _) (hs x)).trans_eq one_add_one_eq_two)

private lemma range_first_moment (hL : 0 < L) :
    (L : ℝ)⁻¹ * ∑ n ∈ range L, (n : ℝ) * J = ((L : ℝ) - 1) / 2 * J := by
  have h : (∑ n ∈ range L, (n : ℝ)) * 2 = (L : ℝ) * (L - 1) := by
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) (sum_range_id_mul_two L)
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_two, Nat.cast_sub hL, Nat.cast_one]
      using hcast
  rw [← sum_mul, ← div_eq_inv_mul, div_eq_iff (by positivity : (L : ℝ) ≠ 0)]
  linear_combination J / 2 * h

private lemma line_residual_le (hL : 0 < L) (hs : HasFiniteSupport s)
    (hJ : ∀ i : Fin 4, (∑ᶠ x, ‖s (x + Pi.single i 1) - s x‖) ≤ J) (i : Fin 4) :
    (∑ᶠ x, ‖s x - line L i s x‖) ≤ ((L : ℝ) - 1) / 2 * J := by
  let f := fun (n : ℕ) (x : G) => s x - s (x + Pi.single i (n : ℤ))
  have hf (n : ℕ) : HasFiniteSupport (f n) := hs.fun_sub (shift_finite hs (Pi.single i (n : ℤ)))
  have he (x : G) : s x - line L i s x = mean L f x := by
    simp only [f, line, mean, sum_sub_distrib, sum_const, card_range, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity : (L : ℝ) ≠ 0)]
  simp_rw [he]
  refine (mean_l1_le hf).trans ?_
  rw [← range_first_moment hL]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun n _ => ?_
  simp only [f]
  simp_rw [norm_sub_rev (s _) (s (_ + _))]
  simpa [Pi.single_apply, apply_ite abs] using label_variation_le hs hJ (Pi.single i (n : ℤ))

private def sweep (L : ℕ) (axes : List (Fin 4)) (s : G → E) : G → E :=
  axes.foldr (line L) s

private lemma sweep_finite (L : ℕ) (hs : HasFiniteSupport s) (axes : List (Fin 4)) :
    HasFiniteSupport (sweep L axes s) := by
  induction axes with
  | nil => exact hs
  | cons i _ ih => exact line_finite ih i

private lemma sweep_norm (hL : 0 < L) (hs : ∀ x, ‖s x‖ ≤ 1) (axes : List (Fin 4)) :
    ∀ x, ‖sweep L axes s x‖ ≤ 1 := by
  induction axes with
  | nil => exact hs
  | cons i _ ih => exact line_norm_le hL ih i

private lemma sweep_l1 (hL : 0 < L) (hs : HasFiniteSupport s) (axes : List (Fin 4)) :
    (∑ᶠ x, ‖sweep L axes s x‖) ≤ ∑ᶠ x, ‖s x‖ := by
  induction axes with
  | nil => exact le_rfl
  | cons i a ih => exact (line_l1_le hL (sweep_finite L hs a) i).trans ih

private lemma sweep_change (L : ℕ) (axes : List (Fin 4)) (s : G → E) (v : G) :
    (fun x => sweep L axes s (x + v) - sweep L axes s x) =
      sweep L axes (fun x => s (x + v) - s x) := by
  induction axes with
  | nil => rfl
  | cons i a ih =>
    exact (line_change L i (sweep L a s) v).trans (congrArg (line L i) ih)

private lemma sweep_variation (hL : 0 < L) (hs : HasFiniteSupport s)
    (axes : List (Fin 4)) (v : G) :
    (∑ᶠ x, ‖sweep L axes s (x + v) - sweep L axes s x‖) ≤ ∑ᶠ x, ‖s (x + v) - s x‖ := by
  simp_rw [congrFun (sweep_change L axes s v)]
  exact sweep_l1 hL ((shift_finite hs v).fun_sub hs) axes

private lemma sweep_unit (hL : 0 < L) (hs : ∀ x, ‖s x‖ ≤ 1)
    (axes : List (Fin 4)) (i : Fin 4) (hi : i ∈ axes) :
    ∀ x, ‖sweep L axes s (x + Pi.single i 1) - sweep L axes s x‖ ≤ 2 / (L : ℝ) := by
  induction axes with
  | nil => simp at hi
  | cons j a ih =>
    rcases List.mem_cons.mp hi with rfl | h
    · exact line_unit_bound L (sweep_norm hL hs a) _
    · intro x
      change ‖line L j (sweep L a s) (x + Pi.single i 1) - line L j (sweep L a s) x‖ ≤ _
      rw [congrFun (line_change L j (sweep L a s) (Pi.single i 1)) x]
      exact line_norm_le hL (ih h) j x

private lemma sweep_residual (hL : 0 < L) (hs : HasFiniteSupport s)
    (hJ : ∀ i : Fin 4, (∑ᶠ x, ‖s (x + Pi.single i 1) - s x‖) ≤ J)
    (axes : List (Fin 4)) :
    (∑ᶠ x, ‖s x - sweep L axes s x‖) ≤ axes.length * (((L : ℝ) - 1) / 2 * J) := by
  induction axes with
  | nil => simp [sweep]
  | cons i a ih =>
    have ha := sweep_finite L hs a
    have hstep (j : Fin 4) :
        (∑ᶠ x, ‖sweep L a s (x + Pi.single j 1) - sweep L a s x‖) ≤ J :=
      (sweep_variation hL hs a (Pi.single j 1)).trans (hJ j)
    rw [List.length_cons, Nat.cast_add_one, add_mul, one_mul]
    exact (l1_triangle hs ha (line_finite (L := L) ha i)).trans
      (add_le_add ih (line_residual_le hL ha hstep i))

/-- Averaging preserves finite support. -/
theorem boxAvg_finite (L : ℕ) (hs : HasFiniteSupport s) :
    HasFiniteSupport (boxAvg L s) :=
  sweep_finite L hs [0, 1, 2, 3]

theorem boxResidual_finite (L : ℕ) (hs : HasFiniteSupport s) :
    HasFiniteSupport (boxResidual L s) :=
  hs.fun_sub (boxAvg_finite L hs)

theorem boxAvg_change_finite (L : ℕ) (hs : HasFiniteSupport s) (v : G) :
    HasFiniteSupport (fun x => boxAvg L s (x + v) - boxAvg L s x) :=
  (shift_finite (boxAvg_finite L hs) v).fun_sub (boxAvg_finite L hs)

theorem norm_boxAvg_le (hL : 0 < L) (hs : ∀ x, ‖s x‖ ≤ 1) (x : G) :
    ‖boxAvg L s x‖ ≤ 1 :=
  sweep_norm hL hs [0, 1, 2, 3] x

theorem norm_boxResidual_le (hL : 0 < L) (hs : ∀ x, ‖s x‖ ≤ 1) (x : G) :
    ‖boxResidual L s x‖ ≤ 2 :=
  (norm_sub_le (s x) (boxAvg L s x)).trans
    ((add_le_add (hs x) (norm_boxAvg_le hL hs x)).trans_eq one_add_one_eq_two)

/-- The total norm cannot increase under box averaging. -/
theorem finsum_norm_boxAvg_le (hL : 0 < L) (hs : HasFiniteSupport s) :
    (∑ᶠ x, ‖boxAvg L s x‖) ≤ ∑ᶠ x, ‖s x‖ :=
  sweep_l1 hL hs [0, 1, 2, 3]

/-- Each of the four coordinates contributes its mean offset `(L - 1) / 2`. -/
theorem finsum_norm_boxResidual_le (hL : 0 < L) (hs : HasFiniteSupport s)
    (hJ : ∀ i : Fin 4, (∑ᶠ x, ‖s (x + Pi.single i 1) - s x‖) ≤ J) :
    (∑ᶠ x, ‖boxResidual L s x‖) ≤ 2 * ((L : ℝ) - 1) * J := by
  refine (sweep_residual hL hs hJ [0, 1, 2, 3]).trans_eq ?_
  simp only [List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  ring

theorem finsum_norm_boxResidual_le_mul (hL : 0 < L) (hs : HasFiniteSupport s)
    (hJ : ∀ i : Fin 4, (∑ᶠ x, ‖s (x + Pi.single i 1) - s x‖) ≤ J) :
    (∑ᶠ x, ‖boxResidual L s x‖) ≤ 2 * (L : ℝ) * J := by
  have h0 : 0 ≤ J := (finsum_nonneg fun _ => norm_nonneg _).trans (hJ 0)
  refine (finsum_norm_boxResidual_le hL hs hJ).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_self _ zero_le_one) (by norm_num)) h0

/-- The total variation contracts for each fixed displacement. -/
theorem boxAvg_variation_le (hL : 0 < L) (hs : HasFiniteSupport s) (v : G) :
    (∑ᶠ x, ‖boxAvg L s (x + v) - boxAvg L s x‖) ≤ ∑ᶠ x, ‖s (x + v) - s x‖ :=
  sweep_variation hL hs [0, 1, 2, 3] v

theorem finsum_norm_boxAvg_change_le (hL : 0 < L) (hs : HasFiniteSupport s)
    (hJ : ∀ i : Fin 4, (∑ᶠ x, ‖s (x + Pi.single i 1) - s x‖) ≤ J) (v : G) :
    (∑ᶠ x, ‖boxAvg L s (x + v) - boxAvg L s x‖) ≤ (∑ i, |(v i : ℝ)|) * J :=
  (boxAvg_variation_le hL hs v).trans (label_variation_le hs hJ v)

/-- The two faces perpendicular to each unit step give the factor `2 / L`. -/
theorem norm_boxAvg_change_le (hL : 0 < L) (hs : ∀ x, ‖s x‖ ≤ 1) (v x : G) :
    ‖boxAvg L s (x + v) - boxAvg L s x‖ ≤ 2 * (∑ i, |(v i : ℝ)|) / (L : ℝ) := by
  have hstep (i : Fin 4) (x : G) :
      ‖boxAvg L s (x + Pi.single i 1) - boxAvg L s x‖ ≤ 2 / (L : ℝ) :=
    sweep_unit hL hs [0, 1, 2, 3] i (by fin_cases i <;> simp) x
  exact (pointwise_variation hstep v x).trans_eq (by ring)

/-- Cancellation of the vector change over the whole lattice. -/
theorem finsum_boxAvg_change_eq_zero (L : ℕ) (hs : HasFiniteSupport s) (v : G) :
    (∑ᶠ x, (boxAvg L s (x + v) - boxAvg L s x)) = 0 := by
  have h := boxAvg_finite L hs
  rw [finsum_sub_distrib (shift_finite h v) h, shift_sum, sub_self]

/-- Cancellation also holds after pairing the change with any fixed vector. -/
theorem finsum_inner_boxAvg_change_eq_zero (L : ℕ) (hs : HasFiniteSupport s) (v : G)
    (u : E) :
    (∑ᶠ x, inner ℝ u (boxAvg L s (x + v) - boxAvg L s x)) = 0 := by
  have h := map_finsum (innerSL ℝ u) (boxAvg_change_finite L hs v)
  rw [finsum_boxAvg_change_eq_zero L hs v, map_zero] at h
  exact h.symm

/-- For labels supported on a window, the total smoothed norm is at most the window size. -/
theorem finsum_norm_boxAvg_le_card (hL : 0 < L) (Ω : Finset G)
    (hΩ : support s ⊆ Ω) (h1 : ∀ x, ‖s x‖ ≤ 1) :
    (∑ᶠ x, ‖boxAvg L s x‖) ≤ (Ω.card : ℝ) := by
  have hs : HasFiniteSupport s := Ω.finite_toSet.subset hΩ
  refine (finsum_norm_boxAvg_le hL hs).trans ?_
  have hnorm : support (fun x => ‖s x‖) ⊆ Ω :=
    fun x hx => hΩ (show s x ≠ 0 from norm_ne_zero_iff.mp hx)
  rw [finsum_eq_sum_of_support_subset _ hnorm]
  simpa using (sum_le_sum (s := Ω) fun x _ => h1 x)

/-- Box smoothing estimates for unit-bounded, finitely supported labels. -/
theorem box_smoothing (hL : 0 < L) (hs : HasFiniteSupport s) (h1 : ∀ x, ‖s x‖ ≤ 1)
    (hJ : ∀ i : Fin 4, (∑ᶠ x, ‖s (x + Pi.single i 1) - s x‖) ≤ J) :
    (∀ x, ‖boxResidual L s x‖ ≤ 2) ∧
    (∑ᶠ x, ‖boxResidual L s x‖) ≤ 2 * (L : ℝ) * J ∧
    (∀ v : G, (∑ᶠ x, ‖boxAvg L s (x + v) - boxAvg L s x‖) ≤ (∑ i, |(v i : ℝ)|) * J) ∧
    (∀ v x : G, ‖boxAvg L s (x + v) - boxAvg L s x‖ ≤ 2 * (∑ i, |(v i : ℝ)|) / (L : ℝ)) ∧
    (∀ v : G, (∑ᶠ x, (boxAvg L s (x + v) - boxAvg L s x)) = 0) :=
  ⟨norm_boxResidual_le hL h1, finsum_norm_boxResidual_le_mul hL hs hJ,
    finsum_norm_boxAvg_change_le hL hs hJ, norm_boxAvg_change_le hL h1,
    finsum_boxAvg_change_eq_zero L hs⟩

end
end HalfGrid
