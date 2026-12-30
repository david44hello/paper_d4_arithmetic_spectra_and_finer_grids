-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Real.Pi.Bounds
public import OddGrids.Rigid
public import OddGrids.Twist
public import OddGrids.Correlation
public import OddGrids.Mean
public import OddGrids.Orbit
public import OddGrids.Hole
public import OddGrids.OneBall

@[expose] public section
noncomputable section
namespace OddGrids
open Real MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal Classical

theorem simple_of_multiplicity (AA : MultiplicityBound)
    (X : Config) (ht : X.TranslationBounded) (hg : X.UnitGap) :
    Function.Injective X.pos := by
  intro i j he
  by_contra hne
  have hc := AA X ht hg (X.pos i) {i,j} (by simp [he])
  rw [Finset.card_pair hne] at hc
  norm_num at hc
  nlinarith [Real.pi_gt_three]

def ballAverages : LatticeAverages where
  sets := fejerBox
  nonempty := fejerBox_nonempty
  lattice := fun _ _ hv => (mem_fejerBox.mp hv).1
  shift := by
    intro w hw f hf
    have h := tendsto_fejerBox_shift hw (fun _ => f) (fun _ x _ => hf x)
    exact h.congr fun n => by simp only [empirical, div_eq_inv_mul, mul_sub]

/-- Stationary averaging on a rotated, translated grid at any positive spacing.
The spectral law, the mean and the gap are constructed here. -/
theorem averaging (s : ℝ) (hs : 0 < s) (X : Config) (g : E4 ≃ᵢ E4)
    (hgrid : ∀ i : X.Site, ∃ v ∈ D4, X.pos i = g (s • v))
    (inj : Function.Injective X.pos) (tb : X.TranslationBounded) (gap : X.UnitGap) :
    Nonempty (AveragingLaw s X g) := by
  obtain ⟨L,hgap⟩ := orbit_law hs X g hgrid inj tb gap
  obtain ⟨H,hH⟩ := haar_data (kernel_series comb_poisson)
  obtain ⟨μ,hμ,hr,hc,hi⟩ := spectral_law hs L (weak_compact continuous_V V_period) hH
  have tw := twisted_comb comb_poisson
  refine ⟨L.ρ, L.prob, ballAverages, L.binary, L.stationary, ?_, L.orbit, μ, hμ,
    hr, hc, hi, spectral_hole tw hs L hgap μ hr hc hi⟩
  filter_upwards [L.binary,hgap] with a ha hg
  exact gap_mean tw hs a ha hg

theorem gap_rigidity (O : ThreeO) (R : FiveR) (AA : MultiplicityBound)
    (quad : ∀ k : ℕ, Allowed k → QuadratureLift k) (H : H_OneBallRigidity) :
    ∀ k : ℕ, Allowed k → GapClaim k := by
  intro k hk
  exact gap_of_spectral hk ⟨simple_of_multiplicity AA,averaging,rigid_from_limit H,
    comb_poisson,quad k hk⟩ (spectral_torsion gaussian_facts O R hk)

private lemma enlarge_error {k : ℕ} {ε δ : ℝ} {X : Config} (h : Perturbed k ε X)
    (he : ε ≤ δ) : Perturbed k δ X := by
  obtain ⟨f,hf,hx⟩ := h
  refine ⟨f,?_,?_⟩
  · intro v hv w hw
    obtain ⟨h1,h2⟩ := hf v hv w hw
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg) h1,
      le_trans h2 (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)⟩
  · intro i
    obtain ⟨v,hv,hd⟩ := hx i
    exact ⟨v,hv,hd.trans he⟩

/-- Theorem, second paragraph, given the torus estimates in O and R,
the multiplicity estimate of AA, the quadrature and lift results in O,
Four and R, one-ball rigidity in H, and Gaussian transfer in G. The
translation-bounded unit-gap configuration is rigid on either grid.
For the perturbed grids one tolerance and one positive rate threshold
work on both grids, at final density one half with periodic rigidity. -/
theorem gap_and_motion (O : ThreeO) (R : FiveR) (AA : MultiplicityBound)
    (quad : ∀ k : ℕ, Allowed k → QuadratureLift k)
    (H : H_OneBallRigidity) (G : GapReduction) :
    (∀ k : ℕ, Allowed k → GapClaim k) ∧ UniformBroad := by
  have gaps := gap_rigidity O R AA quad H
  obtain ⟨e₃,a₃,he₃,ha₃,h₃⟩ := broad_of_gap (k := 3) (Or.inl rfl) G (gaps 3 (Or.inl rfl))
  obtain ⟨e₅,a₅,he₅,ha₅,h₅⟩ := broad_of_gap (k := 5) (Or.inr rfl) G (gaps 5 (Or.inr rfl))
  refine ⟨gaps,min e₃ e₅,min a₃ a₅,lt_min he₃ he₅,lt_min ha₃ ha₅,?_⟩
  rintro k (rfl|rfl) X hx hd a ha hb
  · exact h₃ X (enlarge_error hx (min_le_left _ _)) hd a ha (le_min_iff.mp hb).1
  · exact h₅ X (enlarge_error hx (min_le_right _ _)) hd a ha (le_min_iff.mp hb).2
end OddGrids
