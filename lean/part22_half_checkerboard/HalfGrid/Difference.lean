-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Bounds
public import HalfGrid.Binary
public import HalfGrid.Plancherel
public import HalfGrid.Symbols

@[expose] public section
namespace HalfGrid
noncomputable section
open MeasureTheory UnitAddTorus

private theorem root_cont (r : G) : Continuous (z r) := by
  unfold z
  fun_prop

private theorem cell_cont (H : Finset G) : Continuous (cellSymbol H) := by
  unfold cellSymbol
  fun_prop

private theorem integrate_root (R : C(Tor, ℝ)) (r : G) (C : ℝ)
    (hC : ∀ t, 10000 * (z r t)^2 ≤ z r t / 2 + C * R t)
    (f : G → ℝ) (hf : FS f) :
    10000 * sq (delta (r+r) (delta (r+r) f)) ≤
      sq (delta (r+r) f) / 2 + C * spectral R f := by
  have hp : Continuous (fun t => ‖hat f t‖^2) := (continuous_hat f hf).norm.pow 2
  have hu : Continuous (fun t => z r t * ‖hat f t‖^2) := (root_cont r).mul hp
  have hv : Continuous (fun t => R t * ‖hat f t‖^2) := R.continuous.mul hp
  rw [parseval_second f hf, parseval_first f hf, spectral, ← integral_const_mul,
    ← integral_div, ← integral_const_mul, ← integral_add ((hu.div_const 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hv.const_mul C).integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_mono (((root_cont r).pow 2 |>.mul hp |>.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _))
    (((hu.div_const 2).add (hv.const_mul C)).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
  intro t
  dsimp
  linarith only [mul_le_mul_of_nonneg_right (hC t) (sq_nonneg ‖hat f t‖)]

private theorem integrate_cell (R : C(Tor, ℝ)) (S H : Finset G) (C : ℝ)
    (hC : ∀ t, cellSymbol H t ≤ C * (R t + ∑ r ∈ S, z r t))
    (f : G → ℝ) (hf : FS f) :
    sq (boxSum H f) ≤ C * (spectral R f + variation S f) := by
  have hp : Continuous (fun t => ‖hat f t‖^2) := (continuous_hat f hf).norm.pow 2
  have hz (r : G) : Continuous (fun t => z r t * ‖hat f t‖^2) := (root_cont r).mul hp
  have hs : Continuous (fun t => ∑ r ∈ S, z r t * ‖hat f t‖^2) :=
    continuous_finsetSum _ fun r _ => hz r
  have hR : Continuous (fun t => R t * ‖hat f t‖^2) := R.continuous.mul hp
  rw [parseval_box f hf H, spectral, variation]
  simp_rw [parseval_first f hf]
  rw [← integral_finsetSum S (fun r _ => (hz r).integrable_of_hasCompactSupport (.of_compactSpace _)),
    ← integral_add (hR.integrable_of_hasCompactSupport (.of_compactSpace _)) (hs.integrable_of_hasCompactSupport (.of_compactSpace _)), ← integral_const_mul]
  refine integral_mono (((cell_cont H).mul hp).integrable_of_hasCompactSupport (.of_compactSpace _))
    (((hR.add hs).const_mul C).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
  intro t
  dsimp
  rw [← Finset.sum_mul, ← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC t) (sq_nonneg _)

private theorem control_variation (K : Set C(Tor, ℝ)) (hK : IsCompact K)
    (hg : ∀ R ∈ K, Good R) (S : Finset G) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ R ∈ K, ∀ n u, FS (countR n) → FS u →
      variation S (centered n u) ≤ A * (collisions n + spectral R (centered n u)) +
        20000 * variation S u := by
  choose C hC hsym using first_symbol K hK hg
  refine ⟨∑ r ∈ S, (20000 + 2 * C r), Finset.sum_nonneg (fun r _ => by
    have := hC r
    positivity), ?_⟩
  intro R hR n u hn hu
  unfold variation
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  have he := integrate_root R r (C r) (hsym r R hR) (centered n u) (centered_fs hn hu)
  have hb := binary_estimate n u hn hu (r+r)
  linarith only [hb, he, mul_nonneg (hC r).le (collisions_nn n),
    spectral_nn R (hg R hR) (centered n u)]

private theorem uncenter_variation (S : Finset G) (n : G → ℕ) (u : G → ℝ)
    (hn : FS (countR n)) (hu : FS u) :
    variation S (countR n) ≤ 2 * variation S (centered n u) + 2 * variation S u := by
  unfold variation
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun r _ => uncenter_estimate n u hn hu (r+r)

/-- Uniform finite-window difference estimate. The explicit last term measures only
the boundary of the window under the finitely many root translations. -/
theorem difference_lemma (K : Set C(Tor, ℝ)) (hK : IsCompact K)
    (hg : ∀ R ∈ K, Good R) (S H : Finset G) (hS : BasisRoots S) (hH : Reps H)
    (hc : H.card = 16) :
    ∃ C : ℝ, 0 < C ∧ ∀ R ∈ K, ∀ (Ω : Finset G) (n : G → ℕ), FS (countR n) →
      defect Ω S H n ≤ C * (collisions n + spectral R (centered n (ind (window Ω H))) +
        variation S (ind (window Ω H))) := by
  obtain ⟨A, hA, ha⟩ := control_variation K hK hg S
  obtain ⟨B, hB, hb⟩ := cell_symbol K hK hg S H hS hH
  refine ⟨(B+2) * (A+20000) + B + 3, by positivity, ?_⟩
  intro R hR Ω n hn
  let u := ind (window Ω H)
  have hu : FS u := ind_fs _
  have hn₀ := collisions_nn n
  have hp := spectral_nn R (hg R hR) (centered n u)
  have hd := variation_nn S u
  have h1 := cell_error_le Ω H n hn hc
  have h2 := integrate_cell R S H B (hb R hR) (centered n u) (centered_fs hn hu)
  have h3 := uncenter_variation S n u hn hu
  have h4 := ha R hR n u hn hu
  have h5 : variation S (centered n u) ≤ (A+20000) *
      (collisions n + spectral R (centered n u) + variation S u) := by
    linarith only [h4, hn₀, hp, mul_nonneg hA hd]
  change collisions n + _ + variation S (countR n) ≤ _ *
    (collisions n + spectral R (centered n u) + variation S u)
  change _ ≤ sq (boxSum H (centered n u)) at h1
  linarith only [h1, h2, h3, mul_le_mul_of_nonneg_left h5 (show 0 ≤ B+2 by positivity),
    hn₀, hp, hd, mul_nonneg hB.le hn₀, mul_nonneg hB.le hd]

end
end HalfGrid
