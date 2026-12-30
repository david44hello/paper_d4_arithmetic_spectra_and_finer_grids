-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Bounds
@[expose] public section
noncomputable section
namespace HalfGrid

open Filter
open scoped Topology

def corr (f : G → ℝ) (v : G) : ℝ :=
  ∑ᶠ x, f x * f (x + v)

def form (b f : G → ℝ) : ℝ :=
  ∑' v, b v * corr f v

variable {ι : Type}

private theorem finsum_window {s : Finset G} {f : G → ℝ}
    (hf : ∀ x ∉ s, f x = 0) :
    (∑ᶠ x, f x) = ∑ x ∈ s, f x := by
  apply finsum_eq_sum_of_support_subset
  exact Function.support_subset_iff'.2 hf

private theorem finsum_window_mul {s : Finset G} {f : G → ℝ}
    (hf : ∀ x ∉ s, f x = 0) (g : G → ℝ) (v : G) :
    (∑ᶠ x, f x * g (x + v)) = ∑ x ∈ s, f x * g (x + v) := by
  apply finsum_window
  intro x hx
  rw [hf x hx, zero_mul]

private theorem summable_mul_corr {s : Finset G} {f : G → ℝ}
    (hf : ∀ x ∉ s, f x = 0) (b : G → ℝ) :
    Summable (fun v => b v * corr f v) := by
  classical
  refine summable_of_ne_finset_zero
    (s := (s ×ˢ s).image (fun p : G × G => p.2 - p.1)) ?_
  intro v hv
  have hz : corr f v = 0 := by
    unfold corr
    rw [finsum_window_mul hf f v]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxv : x + v ∉ s := by
      intro h
      apply hv
      exact Finset.mem_image.mpr
        ⟨(x, x + v), Finset.mk_mem_product hx h, add_sub_cancel_left x v⟩
    rw [hf _ hxv, mul_zero]
  rw [hz, mul_zero]

private def windowOverlap (W : ι → Finset G) (i : ι)
    (a : G → ℝ) (v : G) : ℝ :=
  ∑ x ∈ W i, a x * ind (W i) (x + v)

private theorem corr_sub_centered (W : ι → Finset G) (i : ι)
    (n : G → ℕ) (hn : ∀ x ∉ W i, countR n x = 0)
    (hc : ∀ x ∉ W i, centered n (ind (W i)) x = 0) (v : G) :
    corr (countR n) v - corr (centered n (ind (W i))) v =
      (windowOverlap W i (countR n) v +
        windowOverlap W i (countR n) (-v)) / 16 -
      windowOverlap W i (fun _ => 1) v / 256 := by
  have hu : ∀ x ∉ W i, ind (W i) x = 0 := by
    intro x hx
    simp [ind, hx]
  have hshift :
      (∑ x ∈ W i, ind (W i) x * countR n (x + v)) =
        ∑ x ∈ W i, countR n x * ind (W i) (x + -v) := by
    rw [← finsum_window_mul hu (countR n) v,
      ← finsum_window_mul hn (ind (W i)) (-v)]
    refine finsum_eq_of_bijective (fun x : G => x + v)
      (Equiv.addRight v).bijective ?_
    intro x
    rw [add_neg_cancel_right, mul_comm]
  unfold corr windowOverlap
  rw [finsum_window_mul hn (countR n) v,
    finsum_window_mul hc (centered n (ind (W i))) v, ← hshift]
  simp only [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have hux : ind (W i) x = 1 := by simp [ind, hx]
  simp only [centered, hux]
  ring

variable [Preorder ι]

private theorem windowOverlap_limit
    (W : ι → Finset G) (N : ι → ℝ) (n : ι → G → ℕ)
    (hN : ∀ i, 0 ≤ N i)
    (hboundary : ∀ v : G,
      Tendsto (fun i =>
        (∑ x ∈ W i, (countR (n i) x + 1) * (1 - ind (W i) (x + v))) / N i)
        atTop (𝓝 0))
    (a : ι → G → ℝ) {c : ℝ}
    (ha : ∀ i x, 0 ≤ a i x)
    (hle : ∀ i x, a i x ≤ countR (n i) x + 1)
    (ht : Tendsto (fun i => (∑ x ∈ W i, a i x) / N i) atTop (𝓝 c)) :
    (∀ v : G, Tendsto (fun i => windowOverlap W i (a i) v / N i)
      atTop (𝓝 c)) ∧
    (∀ᶠ i in atTop, ∀ v : G,
      0 ≤ windowOverlap W i (a i) v / N i ∧
      windowOverlap W i (a i) v / N i ≤ c + 1) := by
  have hbounds (i : ι) (v : G) :
      0 ≤ windowOverlap W i (a i) v / N i ∧
      windowOverlap W i (a i) v / N i ≤ (∑ x ∈ W i, a i x) / N i := by
    have hw (x : G) :
        0 ≤ a i x * ind (W i) (x + v) ∧ a i x * ind (W i) (x + v) ≤ a i x := by
      by_cases hx : x + v ∈ W i <;> simp [ind, hx, ha i x]
    unfold windowOverlap
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun x _ => (hw x).1) (hN i)
    · exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun x _ => (hw x).2) (hN i)
  constructor
  · intro v
    have hlower := ht.sub (hboundary v)
    rw [sub_zero] at hlower
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower ht ?_
      (fun i => (hbounds i v).2)
    intro i
    dsimp only [windowOverlap]
    rw [← sub_div, ← Finset.sum_sub_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (hN i)
    intro x _
    by_cases hx : x + v ∈ W i
    · simp [ind, hx]
    · simpa [ind, hx] using sub_nonpos.mpr (hle i x)
  · filter_upwards [ht.eventually_le_const (show c < c + 1 by linarith)] with i hi
    intro v
    exact ⟨(hbounds i v).1, (hbounds i v).2.trans hi⟩

private theorem centering_bound {a b c : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1 + 1)
    (hb : 0 ≤ b ∧ b ≤ 1 + 1)
    (hc : 0 ≤ c ∧ c ≤ 16 + 1) :
    ‖(a + b) / 16 - c / 256‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith only [ha.1, hb.1, hc.2]
  · linarith only [ha.2, hb.2, hc.1]

/-- Physical centering for absolutely summable coefficients.
The two cross terms use opposite translates of the window. -/
theorem physical_centering
    (b : G → ℝ) (hb : Summable b)
    (W : ι → Finset G) (N : ι → ℝ) (n : ι → G → ℕ)
    (hN : ∀ i, 0 ≤ N i)
    (hposN : ∀ᶠ i in atTop, 0 < N i)
    (hcard : ∀ i, ((W i).card : ℝ) = 16 * N i)
    (hsupp : ∀ i x, x ∉ W i → n i x = 0)
    (hmass : Tendsto (fun i => (∑ᶠ x, countR (n i) x) / N i)
      atTop (𝓝 1))
    (hboundary : ∀ v : G,
      Tendsto (fun i =>
        (∑ x ∈ W i, (countR (n i) x + 1) * (1 - ind (W i) (x + v))) / N i)
        atTop (𝓝 0)) :
    Tendsto (fun i =>
      (form b (countR (n i)) - form b (centered (n i) (ind (W i)))) / N i)
      atTop (𝓝 ((∑' v, b v) / 16)) := by
  have hn (i : ι) : ∀ x ∉ W i, countR (n i) x = 0 := by
    intro x hx
    simp [countR, hsupp i x hx]
  have hc (i : ι) : ∀ x ∉ W i, centered (n i) (ind (W i)) x = 0 := by
    intro x hx
    simp [centered, hn i x hx, ind, hx]
  have hpos (i : ι) (x : G) : 0 ≤ countR (n i) x := by
    unfold countR
    exact Nat.cast_nonneg _
  have htotal :
      Tendsto (fun i => (∑ x ∈ W i, countR (n i) x) / N i)
        atTop (𝓝 1) := by
    refine hmass.congr fun i => ?_
    rw [finsum_window (hn i)]
  have hones :
      Tendsto (fun i => (∑ _x ∈ W i, (1 : ℝ)) / N i)
        atTop (𝓝 16) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hposN] with i hi
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard i,
      mul_div_cancel_right₀ _ hi.ne']
  obtain ⟨hA, hAb⟩ := windowOverlap_limit W N n hN hboundary
    (fun i => countR (n i)) hpos
    (fun _ _ => le_add_of_nonneg_right zero_le_one) htotal
  obtain ⟨hU, hUb⟩ := windowOverlap_limit W N n hN hboundary
    (fun _ _ => 1) (fun _ _ => zero_le_one)
    (fun i x => le_add_of_nonneg_left (hpos i x)) hones
  let D (i : ι) (v : G) : ℝ :=
    (windowOverlap W i (countR (n i)) v / N i +
      windowOverlap W i (countR (n i)) (-v) / N i) / 16 -
    windowOverlap W i (fun _ => 1) v / N i / 256
  have hlim :
      Tendsto (fun i => ∑' v, b v * D i v)
        atTop (𝓝 (∑' v, b v / 16)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun i v => b v * D i v) (g := fun v => b v / 16)
      hb.norm ?_ ?_
    · intro v
      have h := (((hA v).add (hA (-v))).div_const 16).sub
        ((hU v).div_const 256)
      have h' := h.const_mul (b v)
      rw [show b v * (((1 : ℝ) + 1) / 16 - 16 / 256) = b v / 16 by ring] at h'
      exact h'
    · filter_upwards [hAb, hUb] with i hi hj
      intro v
      change ‖b v * D i v‖ ≤ ‖b v‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (centering_bound (hi v) (hi (-v)) (hj v))
  rw [tsum_div_const] at hlim
  refine hlim.congr fun i => ?_
  unfold form
  rw [← (summable_mul_corr (hn i) b).tsum_sub (summable_mul_corr (hc i) b),
    ← tsum_div_const]
  refine tsum_congr fun v => ?_
  rw [← mul_sub, corr_sub_centered W i (n i) (hn i) (hc i) v]
  simp only [D, div_eq_mul_inv]
  ring

end HalfGrid
