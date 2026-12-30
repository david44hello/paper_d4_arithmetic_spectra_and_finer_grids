-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Ideal
public import HalfGrid.Config
@[expose] public section
namespace HalfGrid
noncomputable section
open Filter
open scoped Topology

def J (D : Finset G) (n : G → ℕ) : ℝ := defect D roots labels n

variable {D : ℝ → Finset G} {n : ℝ → G → ℕ}

def cross (D : Finset G) (n : G → ℕ) (R : C(Tor, ℝ)) : ℝ :=
  spectral R (countR n) - spectral R (centered n (indicator D))

private theorem gain_bound {A B V P M j k : ℝ}
    (hb : 0 < B) (hk : 0 < k) (ha : k ≤ A) (h1 : k ≤ 1)
    (hp : 0 ≤ P) (hm : 0 ≤ M) (hj : j ≤ B * (M+P+V)) :
    k/B * j ≤ A*M + P + k*V := by
  calc
    _ ≤ k/B * (B * (M+P+V)) := mul_le_mul_of_nonneg_left hj (by positivity)
    _ = k * (M+P+V) := by field_simp
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right ha hm, mul_le_mul_of_nonneg_right h1 hp]

/-- A positive defect gain at each individual rate, with a finite-window
error whose ratio to the number of cells tends to zero. -/
theorem fixed_defect (p : PointwiseInput) (a : ℝ) (hpos : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D n, Admissible D n →
      ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ r in atTop,
        size (D r) * theta a + δ * J (D r) (n r) ≤
          form (siteKernel a) (countR (n r)) + size (D r) * e r := by
  obtain ⟨A,w,R,hs⟩ := pointwise_splitting p a hpos
  obtain ⟨B,hb,hdiff⟩ := difference_lemma {R} isCompact_singleton
    (by intro T ht; rw [Set.mem_singleton_iff] at ht; exact ht ▸ hs.2.2.1)
    roots labels basisRoots_roots reps_labels labels_card
  let k := min A 1
  have hk : 0 < k := lt_min hs.1 one_pos
  refine ⟨k/B, by positivity, ?_⟩
  intro D n hd
  have ht : theta a = A + R 0 / 16 := site_average hpos hs
  let e (r : ℝ) := A * (1 - totalCount (n r) / size (D r)) +
    (R 0 / 16 - cross (D r) (n r) R / size (D r)) +
    k * (variation roots (indicator (D r)) / size (D r))
  refine ⟨e, ?_, ?_⟩
  · have hc := hd.center R (remainder_series hpos hs)
    have htend := (((hd.count.const_sub 1).const_mul A).add
      (hc.const_sub (R 0 / 16))).add (hd.boundary.const_mul k)
    simp only [sub_self, mul_zero, add_zero] at htend
    exact htend
  · filter_upwards [hd.pos] with r hr
    have bound := gain_bound hb hk (min_le_left _ _) (min_le_right _ _)
      (spectral_nn R hs.2.2.1 (centered (n r) (indicator (D r)))) (collisions_nn (n r))
      (hdiff R rfl (D r) (n r) (hd.fs r))
    have hi := ideal_kernel_lower hpos hs (n r) (hd.fs r)
    have he : size (D r) * e r = A * (size (D r) - totalCount (n r)) +
        (size (D r) * (R 0 / 16) - cross (D r) (n r) R) +
        k * variation roots (indicator (D r)) := by
      dsimp [e]
      field_simp
    rw [he, ht, J, cross]
    unfold indicator at *
    linarith only [hi, bound]

private theorem short_series : ∃ b : G → ℝ, Summable b ∧ ∀ t, shortSymbol t = K b t :=
  ⟨twoTerms 2 shortShell shortWeight, two_sum _ _ _, fun _ => (series_two _ _ _ _).symm⟩

/-- Estimate (2). The short-distance count includes distinct coincident occurrences. -/
theorem short_defect (p : PolynomialInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ D n, Admissible D n →
      ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ r in atTop,
        J (D r) (n r) ≤ C * shortPairs (n r) + size (D r) * e r := by
  obtain ⟨B, hb, hdiff⟩ := difference_lemma {shortSymbol} isCompact_singleton
    (by intro R hr; rw [Set.mem_singleton_iff] at hr; exact hr ▸ p.1)
    roots labels basisRoots_roots reps_labels labels_card
  refine ⟨4 * B, by positivity, ?_⟩
  intro D n hd
  let e (r : ℝ) := B * (2 * (totalCount (n r) / size (D r)) -
    cross (D r) (n r) shortSymbol / size (D r) +
    variation roots (indicator (D r)) / size (D r))
  refine ⟨e, ?_, ?_⟩
  · have hc := hd.center shortSymbol short_series
    have ht := (((hd.count.const_mul 2).sub hc).add hd.boundary).const_mul B
    rw [p.2, show (2:ℝ) * 1 - 32/16 + 0 = 0 by norm_num, mul_zero] at ht
    exact ht
  · filter_upwards [hd.pos] with r hr
    have he : size (D r) * e r = B * (2 * totalCount (n r) -
        cross (D r) (n r) shortSymbol + variation roots (indicator (D r))) := by
      dsimp [e]
      field_simp
    have h1 := polynomial_upper (n r) (hd.fs r)
    have h2 := collisions_le_pairs (n r)
    have h3 := collisions_nn (n r)
    rw [he, J, cross]
    refine (hdiff shortSymbol rfl (D r) (n r) (hd.fs r)).trans ?_
    rw [mul_assoc, mul_left_comm 4, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hb.le
    unfold indicator
    linarith only [h1, h2, h3]

end
end HalfGrid
