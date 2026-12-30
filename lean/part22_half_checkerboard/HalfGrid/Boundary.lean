-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
public import HalfGrid.Smooth
public import HalfGrid.Geometry
public import HalfGrid.Gaussian
public import HalfGrid.PairBound
@[expose] public section
namespace HalfGrid

noncomputable section
open Filter Function Finset
open scoped Topology

/-- Starts of matching pairs whose two endpoints lie in the window. -/
def matchingStarts (D : Finset G) (n : G → ℕ) (v : G) : Finset G := by
  classical
  exact D.filter fun d => d + v ∈ D ∧ Matching labels n d (d + v)

@[simp] theorem mem_matchingStarts {D : Finset G} {n : G → ℕ} {v d : G} :
    d ∈ matchingStarts D n v ↔ d ∈ D ∧ d + v ∈ D ∧ Matching labels n d (d + v) := by
  classical
  exact mem_filter

/-- Total norm of the changes omitted when restricting both endpoints to the window. -/
def outsideError (D : Finset G) (s : G → E) (L : ℕ) (v : G) : ℝ :=
  ∑ᶠ d : G, if d ∈ D ∧ d + v ∈ D then (0 : ℝ) else ‖boxAvg L s (d + v) - boxAvg L s d‖

theorem outsideError_nonneg (D : Finset G) (s : G → E) (L : ℕ) (v : G) :
    0 ≤ outsideError D s L v :=
  finsum_nonneg fun _ => by split <;> positivity

variable {L : ℕ}

private theorem outsideError_eq_sum (D : Finset G) {s : G → E} (hs : HasFiniteSupport s)
    (L : ℕ) (v : G) :
    outsideError D s L v =
      ∑ d ∈ (boxAvg_change_finite L hs v).toFinset \ D.filter (fun d => d + v ∈ D),
        ‖boxAvg L s (d + v) - boxAvg L s d‖ := by
  let A := (boxAvg_change_finite L hs v).toFinset
  unfold outsideError
  rw [finsum_eq_sum_of_support_subset _ (s := A \ D.filter (fun d => d + v ∈ D)) (by
    intro d hd
    have hi : ¬(d ∈ D ∧ d + v ∈ D) := fun h => hd (ite_eq_left h)
    refine mem_sdiff.mpr ⟨(boxAvg_change_finite L hs v).mem_toFinset.mpr ?_, mt mem_filter.mp hi⟩
    simpa only [mem_support, ite_eq_right hi, norm_ne_zero_iff] using hd)]
  exact sum_congr rfl fun d hd => ite_eq_right (mt mem_filter.mpr (mem_sdiff.mp hd).2)

/-- The pointwise change bound pays for all interior nonmatching pairs. -/
theorem sum_badPairs_boxAvg_change_le (D : Finset G) {n : G → ℕ} (hn : FS (countR n))
    {s : G → E} (h1 : ∀ d, ‖s d‖ ≤ 1) (hL : 0 < L) (v : G) :
    ∑ d ∈ badPairs D labels n v, ‖boxAvg L s (d + v) - boxAvg L s d‖ ≤
      2 * coordLength v / L * (6 * (1 + coordLength v) * defect D roots labels n) := by
  have hc : 0 ≤ 2 * coordLength v / L :=
    div_nonneg (mul_nonneg (by norm_num) (coordLength_nonneg v)) (Nat.cast_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pair_bound D basisRoots_roots reps_labels hn v) hc)
  rw [mul_sum]
  refine sum_le_sum fun d _ => (norm_boxAvg_change_le hL h1 v d).trans ?_
  apply le_mul_of_one_le_right hc
  rw [PairBound.mass_cast, PairBound.mass_cast]
  exact le_add_of_nonneg_right (by positivity)

/-- Pairing with a fixed vector cancels on the full lattice. The omitted pairs
split into boundary terms and interior nonmatching pairs. -/
theorem matching_linear_bound (D : Finset G) (n : G → ℕ) (hn : FS (countR n))
    (s : G → E) (hs : HasFiniteSupport s) (h1 : ∀ d, ‖s d‖ ≤ 1)
    (hL : 0 < L) (v : G) (U : E) :
    |∑ d ∈ matchingStarts D n v, inner ℝ U (boxAvg L s (d + v) - boxAvg L s d)| ≤
      ‖U‖ * (outsideError D s L v +
        2 * coordLength v / L * (6 * (1 + coordLength v) * defect D roots labels n)) := by
  let f (d : G) := boxAvg L s (d + v) - boxAvg L s d
  let p (d : G) := inner ℝ U (f d)
  have hf : HasFiniteSupport f := boxAvg_change_finite L hs v
  let I := matchingStarts D n v ∪ badPairs D labels n v
  have hI : I = D.filter (fun d => d + v ∈ D) := by
    ext d
    simp only [I, mem_union, mem_matchingStarts, mem_badPairs, mem_filter]
    tauto
  have hd : Disjoint (matchingStarts D n v) (badPairs D labels n v) := by
    refine disjoint_left.mpr fun d hm hb => ?_
    exact (mem_badPairs.mp hb).2.2 (mem_matchingStarts.mp hm).2.2
  let O := hf.toFinset \ I
  have ho : outsideError D s L v = ∑ d ∈ O, ‖f d‖ := by
    unfold O
    rw [hI]
    exact outsideError_eq_sum D hs L v
  have hz : (∑ d ∈ O, p d) + (∑ d ∈ matchingStarts D n v, p d) +
      (∑ d ∈ badPairs D labels n v, p d) = 0 := by
    rw [add_assoc, ← sum_union hd, ← sum_union (show Disjoint O I from sdiff_disjoint)]
    have hp : support p ⊆ ↑(O ∪ I) := by
      intro d h
      by_cases hi : d ∈ I
      · exact mem_union_right _ hi
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hf.mem_toFinset.mpr
          (fun he => h (by simp [p, show f d = 0 from he])), hi⟩)
    rw [← finsum_eq_sum_of_support_subset p hp]
    exact finsum_inner_boxAvg_change_eq_zero L hs v U
  have hp (A : Finset G) : |∑ d ∈ A, p d| ≤ ‖U‖ * ∑ d ∈ A, ‖f d‖ := by
    rw [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => abs_real_inner_le_norm U (f d))
  have he : (∑ d ∈ matchingStarts D n v, p d) =
      -((∑ d ∈ O, p d) + ∑ d ∈ badPairs D labels n v, p d) := by linarith only [hz]
  change |∑ d ∈ matchingStarts D n v, p d| ≤ _
  rw [he, abs_neg, ho, mul_add]
  exact (abs_add_le _ _).trans (add_le_add (hp O)
    ((hp _).trans (mul_le_mul_of_nonneg_left (sum_badPairs_boxAvg_change_le D hn h1 hL v)
      (norm_nonneg U))))

private theorem support_in_window {D : Finset G} {s : G → E}
    (hs : ∀ d, d ∉ D → s d = 0) : support s ⊆ D :=
  fun d hd => by_contra fun h => hd (hs d h)

/-- A bound independent of the displacement and box size for dominated convergence. -/
theorem outsideError_le_two_card (D : Finset G) {s : G → E}
    (hs : ∀ d, d ∉ D → s d = 0) (h1 : ∀ d, ‖s d‖ ≤ 1) (hL : 0 < L) (v : G) :
    outsideError D s L v ≤ 2 * (D.card : ℝ) := by
  have hfs : HasFiniteSupport s := D.finite_toSet.subset (support_in_window hs)
  have part (A : Finset G) : ∑ d ∈ A, ‖boxAvg L s d‖ ≤ (D.card : ℝ) := by
    refine le_trans ?_ (finsum_norm_boxAvg_le_card hL D (support_in_window hs) h1)
    have hf := boxAvg_finite L hfs
    rw [finsum_eq_sum_of_support_subset _ (s := A ∪ hf.toFinset) (by
      intro d hd
      exact mem_union_right _ (hf.mem_toFinset.mpr (norm_ne_zero_iff.mp hd)))]
    exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => norm_nonneg _
  rw [outsideError_eq_sum D hfs]
  refine le_trans (sum_le_sum fun d _ => norm_sub_le _ _) ?_
  rw [sum_add_distrib, ← PairBound.sum_translate _ v (fun d => ‖boxAvg L s d‖), two_mul]
  exact add_le_add (part _) (part _)

theorem summable_mul_outsideError (D : Finset G) {s : G → E}
    (hs : ∀ d, d ∉ D → s d = 0) (h1 : ∀ d, ‖s d‖ ≤ 1) (hL : 0 < L)
    {g : G → ℝ} (hg : Summable g) (hg0 : ∀ v, 0 ≤ g v) :
    Summable (fun v => g v * outsideError D s L v) :=
  Summable.of_nonneg_of_le (fun v => mul_nonneg (hg0 v) (outsideError_nonneg D s L v))
    (fun v => mul_le_mul_of_nonneg_left (outsideError_le_two_card D hs h1 hL v) (hg0 v))
    (hg.mul_right (2 * (D.card : ℝ)))

/-- Only finitely many translates of the original label can affect a box average.
The translates depend on the side length alone. -/
private theorem boxAvg_offsets (L : ℕ) :
    ∃ B : Finset G, ∀ (s : G → E) (d : G), boxAvg L s d ≠ 0 → ∃ b ∈ B, s (d + b) ≠ 0 := by
  let step (i : Fin 4) (f : G → E) (x : G) :=
    (L : ℝ)⁻¹ • ∑ n ∈ range L, f (x + Pi.single i (n : ℤ))
  suffices ∀ axes : List (Fin 4), ∃ B : Finset G, ∀ (s : G → E) (d : G),
      axes.foldr step s d ≠ 0 → ∃ b ∈ B, s (d + b) ≠ 0 from this [0, 1, 2, 3]
  intro axes
  induction axes with
  | nil =>
    exact ⟨{0}, fun s d h => ⟨0, mem_singleton_self _, by simpa using h⟩⟩
  | cons i axes ih =>
    obtain ⟨B, hB⟩ := ih
    let u (n : ℕ) : G := Pi.single i (n : ℤ)
    refine ⟨(range L).biUnion fun n => B.image (u n + ·), ?_⟩
    intro s d h
    change (L : ℝ)⁻¹ • (∑ n ∈ range L, axes.foldr step s (d + u n)) ≠ 0 at h
    obtain ⟨n, hn, hne⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul h)
    obtain ⟨b, hb, hsb⟩ := hB s (d + u n) hne
    exact ⟨u n + b, mem_biUnion.mpr ⟨n, hn, mem_image.mpr ⟨b, hb, rfl⟩⟩,
      by rwa [← add_assoc]⟩

/-- A nonzero omitted change has a contributing label inside the window and
at least one endpoint outside. Count exits from the contributing label. -/
private theorem outsideError_le_exits (hL : 0 < L) (v : G) :
    ∃ B : Finset G, ∀ (D : Finset G) (s : G → E),
      (∀ d, d ∉ D → s d = 0) → (∀ d, ‖s d‖ ≤ 1) →
      outsideError D s L v ≤ 2 * ∑ b ∈ B,
        (((D.filter fun x => x + -b ∉ D).card : ℝ) +
          ((D.filter fun x => x + (v - b) ∉ D).card : ℝ)) := by
  obtain ⟨A, hA⟩ := boxAvg_offsets L
  let B := A ∪ A.image (v + ·)
  refine ⟨B, ?_⟩
  intro D s hs h1
  have hfs : HasFiniteSupport s := D.finite_toSet.subset (support_in_window hs)
  have hf := boxAvg_change_finite L hfs v
  let O := hf.toFinset \ D.filter (fun d => d + v ∈ D)
  let X (w : G) := D.filter fun x => x + w ∉ D
  let T (b : G) := (X (-b) ∪ X (v - b)).image (· - b)
  have hcover : O ⊆ B.biUnion T := by
    intro d hd
    obtain ⟨hne, hout⟩ := mem_sdiff.mp hd
    have h : boxAvg L s (d + v) - boxAvg L s d ≠ 0 := hf.mem_toFinset.mp hne
    obtain ⟨b, hb, hx⟩ : ∃ b ∈ B, d + b ∈ D := by
      by_cases hd : boxAvg L s d = 0
      · rw [hd, sub_zero] at h
        obtain ⟨a, ha, hsa⟩ := hA s (d + v) h
        rw [add_assoc] at hsa
        exact ⟨v + a, mem_union_right _ (mem_image.mpr ⟨a, ha, rfl⟩), support_in_window hs hsa⟩
      · obtain ⟨a, ha, hsa⟩ := hA s d hd
        exact ⟨a, mem_union_left _ ha, support_in_window hs hsa⟩
    refine mem_biUnion.mpr ⟨b, hb, mem_image.mpr ⟨d + b, ?_, add_sub_cancel_right _ _⟩⟩
    by_cases hd : d ∈ D
    · have hv : d + v ∉ D := fun h => hout (mem_filter.mpr ⟨hd, h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hx, by rwa [show d + b + (v - b) = d + v by abel]⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, by rwa [add_neg_cancel_right]⟩)
  have hc : O.card ≤ ∑ b ∈ B, ((X (-b)).card + (X (v - b)).card) := by
    refine (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum fun b _ => ?_))
    exact card_image_le.trans (card_union_le _ _)
  rw [outsideError_eq_sum D hfs L v]
  calc
    _ ≤ ∑ _d ∈ O, (2 : ℝ) := by
      refine sum_le_sum fun d _ => (norm_sub_le _ _).trans ?_
      exact (add_le_add (norm_boxAvg_le hL h1 _) (norm_boxAvg_le hL h1 _)).trans_eq
        one_add_one_eq_two
    _ = 2 * (O.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact_mod_cast hc

section Limits

variable {D : ℝ → Finset G} {s : ℝ → G → E}
  (hD : ∀ v : G, Tendsto (fun r =>
    (((D r).filter fun d => d + v ∉ D r).card : ℝ) / (D r).card) atTop (𝓝 0))
  (hs : ∀ r d, d ∉ D r → s r d = 0) (h1 : ∀ r d, ‖s r d‖ ≤ 1) (hL : 0 < L)

include hD hs h1 hL

/-- The finite set of contributing offsets is fixed as the window grows. -/
theorem outsideError_div_card_tendsto (v : G) :
    Tendsto (fun r => outsideError (D r) (s r) L v / (D r).card) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := outsideError_le_exits hL v
  have ht := (tendsto_finsetSum B fun b _ => (hD (-b)).add (hD (v - b))).const_mul (2 : ℝ)
  simp only [add_zero, sum_const_zero, mul_zero, ← add_div, ← sum_div, ← mul_div_assoc] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · exact fun r => div_nonneg (outsideError_nonneg _ _ _ _) (Nat.cast_nonneg _)
  · exact fun r => div_le_div_of_nonneg_right (hB (D r) (s r) (hs r) (h1 r)) (Nat.cast_nonneg _)

/-- The total weighted boundary omission is negligible relative to the window size.
The normalized summands are dominated by twice the summable weight. -/
theorem tsum_mul_outsideError_div_card_tendsto {g : G → ℝ}
    (hg : Summable g) (hg0 : ∀ v, 0 ≤ g v) :
    Tendsto (fun r => (∑' v : G, g v * outsideError (D r) (s r) L v) / (D r).card)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun r => ∑' v : G, g v * outsideError (D r) (s r) L v / (D r).card)
      atTop (𝓝 (∑' _v : G, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun r v => g v * outsideError (D r) (s r) L v / (D r).card)
      (g := fun _ => (0 : ℝ)) (hg.mul_right 2) ?_ ?_
    · intro v
      simpa only [mul_zero, mul_div_assoc] using
        (outsideError_div_card_tendsto hD hs h1 hL v).const_mul (g v)
    · refine Eventually.of_forall fun r v => ?_
      have he := outsideError_nonneg (D r) (s r) L v
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (hg0 v) he) (Nat.cast_nonneg _)),
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num)
        (outsideError_le_two_card (D r) (hs r) (h1 r) hL v)) (hg0 v)
  simpa only [tsum_div_const, tsum_zero] using ht

end Limits

end
end HalfGrid
