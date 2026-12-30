-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
public import HalfGrid.Config
public import HalfGrid.Gaussian
public import HalfGrid.Occupations
@[expose] public section

namespace HalfGrid
noncomputable section
open Filter MeasureTheory
open scoped Topology Classical

/-- A test that holds whenever a fixed set of translates is present
can fail only in the union of the corresponding exit sets. -/
private theorem tendsto_bad_fraction (D : ℝ → Finset G)
    (hexit : ∀ v : G, Tendsto (fun r =>
      (((D r).filter fun d => d + v ∉ D r).card : ℝ) / (D r).card) atTop (𝓝 0))
    (S : Finset G) (P : ℝ → G → Prop) [∀ r, DecidablePred (P r)]
    (hP : ∀ r d, d ∈ D r → (∀ v ∈ S, d + v ∈ D r) → P r d) :
    Tendsto (fun r => (((D r).filter fun d => ¬ P r d).card : ℝ) / (D r).card)
      atTop (𝓝 0) := by
  have hsum : Tendsto (fun r => ∑ v ∈ S,
      (((D r).filter fun d => d + v ∉ D r).card : ℝ) / (D r).card) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum S (fun v _ => hexit v)
  refine squeeze_zero (fun _ => by positivity) (fun r => ?_) hsum
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum, Nat.cast_le]
  refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
  intro d hd
  obtain ⟨hd, hbad⟩ := Finset.mem_filter.mp hd
  by_contra h
  apply hbad (hP r d hd ?_)
  intro v hv
  by_contra hout
  exact h (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hd, hout⟩⟩)

section Reference

variable {ε : ℝ} {Z : G → E}

/-- The short increments control the first neighbor distance. The coarse
lower bound keeps every longer increment outside the same exclusion ball. -/
theorem local_separation (hε : 0 < ε)
    (hnear : ∀ d v, v ≠ 0 → ‖embed v‖ ≤ 20 →
      |‖Z (d + v) - Z d‖ - ‖embed v‖| ≤ ε)
    (hfar : ∀ d v, 20 < ‖embed v‖ → ‖embed v‖ / 2 ≤ ‖Z (d + v) - Z d‖)
    (d e : G) (hne : e ≠ d) : Real.sqrt 2 - ε ≤ ‖Z e - Z d‖ := by
  have hv := sub_ne_zero.mpr hne
  rcases le_or_gt ‖embed (e - d)‖ 20 with h | h
  · have hlow := (abs_le.mp (hnear d (e - d) hv h)).1
    rw [add_sub_cancel] at hlow
    linarith [sqrt_two_le_embed_norm hv]
  · have hlow := hfar d (e - d) h
    rw [add_sub_cancel] at hlow
    linarith [Real.sqrt_two_lt_three_halves]

/-- A full translated root shell supplies 24 distinct other indices. -/
theorem localRegular_of_roots {D : Finset G} {d : G} (hd : d ∈ D)
    (hroots : ∀ v ∈ roots, d + v ∈ D)
    (hsep : ∀ e, e ≠ d → Real.sqrt 2 - ε ≤ ‖Z e - Z d‖)
    (hnear : ∀ v, v ≠ 0 → ‖embed v‖ ≤ 20 →
      |‖Z (d + v) - Z d‖ - ‖embed v‖| ≤ ε) :
    localRegular ε D Z d := by
  refine ⟨hd, fun e _ => hsep e, roots.image (d + ·),
    (Finset.card_image_of_injective _ (add_right_injective d)).trans roots_card, ?_⟩
  intro e he
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
  have hv0 : v ≠ 0 := by
    intro h
    have hs := root_norm_sq hv
    norm_num [h] at hs
  refine ⟨hroots v hv, by simpa using hv0, ?_⟩
  have hshort : ‖embed v‖ ≤ 20 := by
    rw [root_norm hv]
    linarith [Real.sqrt_two_lt_three_halves]
  have hn := (abs_le.mp (hnear v hv0 hshort)).2
  linarith [root_norm hv]

end Reference

/-- The first comparison in (4). Only sites missing a root translate may
fail the two neighbor tests, so B applies to the simple reference lists. -/
theorem LocalInput.listEnergy_lower {ε : ℝ} (hB : LocalInput ε)
    (hε : 0 < ε) (hε₁ : ε < 1) (a : ℝ) (ha : 0 < a)
    (D : ℝ → Finset G) (Z : ℝ → G → E)
    (hdens : Tendsto (fun r => ((D r).card : ℝ) / volume.real (Metric.ball (0 : E) r))
      atTop (𝓝 (1 / 2)))
    (hexit : ∀ v : G, Tendsto (fun r =>
      (((D r).filter fun d => d + v ∉ D r).card : ℝ) / (D r).card) atTop (𝓝 0))
    (hball : ∀ r d, d ∈ D r → ‖Z r d‖ < r)
    (hnear : ∀ r d v, v ≠ 0 → ‖embed v‖ ≤ 20 →
      |‖Z r (d + v) - Z r d‖ - ‖embed v‖| ≤ ε)
    (hfar : ∀ r d v, 20 < ‖embed v‖ → ‖embed v‖ / 2 ≤ ‖Z r (d + v) - Z r d‖) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ r in atTop,
      (theta a - δ) * ((D r).card : ℝ) ≤ listEnergy a (D r) (Z r) := by
  have hsep (r : ℝ) := local_separation hε (hnear r) (hfar r)
  refine hB a ha D Z ?_ hdens ?_
  · refine Eventually.of_forall fun r => ⟨?_, hball r⟩
    intro d _ e _ heq
    by_contra hne
    have h := hsep r e d hne
    rw [heq, sub_self, norm_zero] at h
    linarith [Real.one_lt_sqrt_two]
  · exact tendsto_bad_fraction D hexit roots (fun r => localRegular ε (D r) (Z r))
      fun r d hd hroots => localRegular_of_roots hd hroots (hsep r d) (hnear r d)

/-- The energy in each row is a subsum of the full checkerboard series. -/
theorem listEnergy_embed_le (a : ℝ) (ha : 0 < a) (D : Finset G) :
    listEnergy a D embed ≤ theta a * (D.card : ℝ) := by
  have hrow (d : G) : (∑ e ∈ D, Real.exp (-a * ‖embed e - embed d‖ ^ 2)) ≤ theta a := by
    have h := (summable_gauss a ha).sum_le_tsum (D.image (· - d))
      (fun _ _ => (Real.exp_pos _).le)
    rw [Finset.sum_image sub_left_injective.injOn] at h
    simpa only [embed_sub, theta] using h
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm (D.card : ℝ), listEnergy] using
    Finset.sum_le_sum (s := D) (fun d _ => hrow d)

/-- Retain the displacements in a finite truncation at every site for
which all their endpoints are present. -/
theorem listEnergy_embed_trunc_le (a : ℝ) (D S : Finset G) :
    ((D.filter fun d => ∀ v ∈ S, d + v ∈ D).card : ℝ) *
      (∑ v ∈ S, Real.exp (-a * ‖embed v‖ ^ 2)) ≤ listEnergy a D embed := by
  let U := D.filter fun d => ∀ v ∈ S, d + v ∈ D
  calc
    _ = ∑ _d ∈ U, ∑ v ∈ S, Real.exp (-a * ‖embed v‖ ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ U, ∑ e ∈ D, Real.exp (-a * ‖embed e - embed d‖ ^ 2) := by
      refine Finset.sum_le_sum fun d hd => ?_
      refine Finset.sum_le_sum_of_injOn (d + ·) (add_right_injective d).injOn
        (Finset.image_subset_iff.mpr (Finset.mem_filter.mp hd).2) ?_
        (fun _ _ _ => (Real.exp_pos _).le)
      intro v _
      rw [embed_add, add_sub_cancel_left]
    _ ≤ listEnergy a D embed :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

/-- For a fixed truncation almost every site contributes the entire sum. -/
private theorem tendsto_interior_fraction (D : ℝ → Finset G)
    (hpos : ∀ᶠ r in atTop, 0 < ((D r).card : ℝ))
    (hexit : ∀ v : G, Tendsto (fun r =>
      (((D r).filter fun d => d + v ∉ D r).card : ℝ) / (D r).card) atTop (𝓝 0))
    (S : Finset G) :
    Tendsto (fun r => (((D r).filter fun d => ∀ v ∈ S, d + v ∈ D r).card : ℝ) /
      (D r).card) atTop (𝓝 1) := by
  have hbad := tendsto_bad_fraction D hexit S (fun r d => ∀ v ∈ S, d + v ∈ D r)
    fun _ _ _ h => h
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hbad
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hpos] with r hr
  rw [sub_eq_iff_eq_add, ← add_div, ← Nat.cast_add,
    Finset.card_filter_add_card_filter_not, div_self hr.ne']

/-- The checkerboard energy per site converges on any eventually nonempty
family with vanishing relative exits. No ball containment is needed. -/
theorem tendsto_listEnergy_embed_of_pos (a : ℝ) (ha : 0 < a) (D : ℝ → Finset G)
    (hpos : ∀ᶠ r in atTop, 0 < ((D r).card : ℝ))
    (hexit : ∀ v : G, Tendsto (fun r =>
      (((D r).filter fun d => d + v ∉ D r).card : ℝ) / (D r).card) atTop (𝓝 0)) :
    Tendsto (fun r => listEnergy a (D r) embed / (D r).card) atTop (𝓝 (theta a)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    have hsum : Tendsto (fun S : Finset G => ∑ v ∈ S, Real.exp (-a * ‖embed v‖ ^ 2))
        atTop (𝓝 (theta a)) := (summable_gauss a ha).hasSum
    obtain ⟨S, hS⟩ := ((tendsto_order.mp hsum).1 b hb).exists
    have h := (tendsto_interior_fraction D hpos hexit S).mul_const
      (∑ v ∈ S, Real.exp (-a * ‖embed v‖ ^ 2))
    rw [one_mul] at h
    filter_upwards [(tendsto_order.mp h).1 b hS] with r hr
    apply lt_of_lt_of_le hr
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (listEnergy_embed_trunc_le a (D r) S) (Nat.cast_nonneg _)
  · intro b hb
    filter_upwards [hpos] with r hr
    exact lt_of_le_of_lt ((div_le_iff₀ hr).mpr (listEnergy_embed_le a ha (D r))) hb

/-- The second comparison in (4), obtained by truncation on the undeformed
checkerboard. The density hypothesis ensures eventual nonemptiness. -/
theorem tendsto_listEnergy_embed (a : ℝ) (ha : 0 < a) (D : ℝ → Finset G)
    (hdens : Tendsto (fun r => ((D r).card : ℝ) / volume.real (Metric.ball (0 : E) r))
      atTop (𝓝 (1 / 2)))
    (hexit : ∀ v : G, Tendsto (fun r =>
      (((D r).filter fun d => d + v ∉ D r).card : ℝ) / (D r).card) atTop (𝓝 0)) :
    Tendsto (fun r => listEnergy a (D r) embed / (D r).card) atTop (𝓝 (theta a)) := by
  refine tendsto_listEnergy_embed_of_pos a ha D ?_ hexit
  filter_upwards [(tendsto_order.mp hdens).1 0 (by norm_num)] with r hr
  exact pos_of_mul_pos_left (by simpa [div_eq_mul_inv] using hr)
    (inv_nonneg.mpr (measureReal_nonneg : 0 ≤ volume.real (Metric.ball (0 : E) r)))

end
end HalfGrid
