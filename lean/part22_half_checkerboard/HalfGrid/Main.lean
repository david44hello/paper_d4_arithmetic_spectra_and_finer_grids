-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Constants
public import HalfGrid.Comparison
public import HalfGrid.Uniform
@[expose] public section
namespace HalfGrid
noncomputable section
open Filter
open scoped Topology

private theorem fix_scale (C ε t B δ : ℝ) (hC : 0 < C) (he : 0 < ε) (he' : ε < 1)
    (ht : 0 < t) (hB : 0 < B) (hδ : 0 < δ) :
    ∃ (L : ℕ) (τ : ℝ), Scale C τ ε L ∧ τ ≤ t ∧ B * (1/(L:ℝ) + τ*L) < δ := by
  have hb := refBound_pos hC
  have hp := refThreshold_pos hC
  let q := min (min (1/1000 : ℝ) t) (min (refThreshold C) (min (ε/22) (ε / (refBound C * 441))))
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨L, τ, hl, hτ, hprod, hs, hδ'⟩ := choose_scale B δ q hB hδ hq
  obtain ⟨htiny, htt⟩ := le_min_iff.mp (le_min_iff.mp hs).1
  obtain ⟨hsep, hm⟩ := le_min_iff.mp (le_min_iff.mp hs).2
  obtain ⟨hmove, hnear⟩ := le_min_iff.mp hm
  have hτ' : τ ≤ τ + 1/(L:ℝ) := le_add_of_nonneg_right (by positivity)
  refine ⟨L, τ, ⟨hC,hτ,hτ'.trans htiny,hl,hprod,hsep,?_,?_,he,he'⟩,hτ'.trans htt,hδ'⟩
  · linarith only [(le_div_iff₀ (by positivity : 0 < refBound C * 441)).mp hnear]
  · linarith only [hτ', hmove]

namespace Placement
variable {C τ ε : ℝ} {L : ℕ} {X : Config} {A : Placement τ X}

private theorem compact_rates (C l u : ℝ) (hC : 0 < C) (hl : 0 < l) (hu : l ≤ u)
    (hp : PointwiseInput) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ {τ ε : ℝ} {L : ℕ}, Scale C τ ε L →
      B * (1/(L:ℝ)+τ*L) < δ → LocalInput ε → PeriodicB ε →
      ∀ {X : Config} {A : Placement τ X}, A.References C L →
      ∀ a ∈ Set.Icc l u, Conclusion X a := by
  obtain ⟨B,g,hB,hg,hsg,hcomp⟩ := compact_comparison C l u hC hl hu
  obtain ⟨δ,hδ,hdef⟩ := compact_defect hp l u hl hu
  refine ⟨B,δ,hB,hδ,?_⟩
  intro τ ε L s hgap hLoc hPer X A Z a ha
  have ha' := hl.trans_le ha.1
  have hd := A.admissible s.dist
  obtain ⟨e,he,hyde⟩ := hdef a ha A.cells A.counts hd
  let f (r : ℝ) := edgeError (A.cells r) (A.counts r) L g / A.N r
  let k := B * (1/(L:ℝ)+τ*L)
  let Y₀ (r : ℝ) := listEnergy a (A.pop r) (originSite A.b)
  have hy₀ : ∀ᶠ r in atTop, A.N r * theta a + δ * A.loss r ≤ Y₀ r + A.N r * e r := by
    filter_upwards [hyde] with r hr
    have heq : Y₀ r = form (siteKernel a) (countR (A.counts r)) :=
      listEnergy_ideal a (A.pop r) A.b
    rw [heq]
    exact hr
  refine A.to_conclusion s hPer a ha' (δ-k) (sub_pos.mpr hgap) ?_
  refine compact_passage A.N A.loss (Z.energy a) (fun r => listEnergy a (A.cells r) embed)
    (A.energy a) Y₀ (fun r => coordBoundary (A.cells r)) e f (theta a) δ k hd.pos he
    (A.negligible_weighted s.dist s.side hsg hg) (A.negligible s.dist)
    (Z.lower s hLoc a ha') (fun r => listEnergy_embed_le a ha' (A.cells r)) hy₀ ?_
  intro r
  unfold f N
  rw [normalized_edge _ _ s.side]
  exact hcomp a ha s (Z.data r) (Z.link r)

private theorem steep_rates (C l : ℝ) (hC : 0 < C) (hp2 : PolynomialInput) :
    ∃ u : ℝ, l ≤ u ∧ ∀ {τ ε : ℝ} {L : ℕ}, Scale C τ ε L →
      LocalInput ε → PeriodicB ε → ∀ {X : Config} {A : Placement τ X},
      A.References C L → ∀ a : ℝ, u ≤ a → Conclusion X a := by
  obtain ⟨B,hB,hcomp⟩ := steep_comparison C hC
  obtain ⟨K,hK,hdef⟩ := short_defect hp2
  obtain ⟨u,hu,hlu,hgap⟩ := large_cutoff B K l hB hK
  refine ⟨u,hlu,?_⟩
  intro τ ε L s hLoc hPer X A Z a ha
  have ha' := hu.trans ha
  have hpos := zero_lt_one.trans_le ha'
  have hd := A.admissible s.dist
  obtain ⟨e,he,hm⟩ := hdef A.cells A.counts hd
  let k := B * Real.exp (-1.6*a)
  let p := Real.exp (-1.56*a)
  refine A.to_conclusion s hPer a hpos (p/K-k) (sub_pos.mpr (hgap a ha)) ?_
  refine large_passage A.N A.loss (Z.energy a) (A.energy a) (fun r => shortPairs (A.counts r))
    (fun r => coordBoundary (A.cells r)) e (fun r => ((A.pop r).card:ℝ)) (theta a) p k K
    (Real.exp_pos _) hK hd.pos he
    (kept_card_div_Ω s.dist A.dist A.grid A.move A.particles) (A.negligible s.dist)
    (Z.lower s hLoc a hpos) hm ?_
  exact fun r => hcomp a ha' s (Z.data r) (Z.link r)

end Placement

/-- For all positive Gaussian rates, one common grid and motion tolerance
suffices at grid density eight and final density one half. Equality implies
rigidity for periodic configurations. The hypotheses give the chart, local
and small-rate comparisons and the two pointwise torus bounds. -/
theorem gaussian_optimality (hB : ChartB)
    (hlocal : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LocalInput ε ∧ PeriodicB ε)
    (hAW : SmallAW) (hp : PointwiseInput) (hp2 : PolynomialInput) : MainResult := by
  obtain ⟨ε,he,he',hLoc,hPer⟩ := hlocal
  obtain ⟨η,a₀,hη,ha₀,hsmall⟩ := small_rates hB hAW
  obtain ⟨C,t,hC,ht,hframes⟩ := frames
  obtain ⟨u,hu,hsteep⟩ := Placement.steep_rates C a₀ hC hp2
  obtain ⟨B,δ,hB',hδ,hcompact⟩ := Placement.compact_rates C a₀ u hC ha₀ hu hp
  obtain ⟨L,τ,s,hτ,hgap⟩ := fix_scale C ε t B δ hC he he' ht hB' hδ
  obtain ⟨κ,hκ,_,hchart⟩ := eligible_chart hB τ s.tol
  refine ⟨min η κ, lt_min hη hκ, ?_⟩
  intro X hX a ha
  rcases le_total a a₀ with h | h
  · exact hsmall X (eligible_mono (min_le_left _ _) hX) a ha h
  obtain ⟨F,hF,hV,b,hm⟩ := hchart X (eligible_mono (min_le_right _ _) hX)
  let A : Placement τ X := ⟨F,b,hF,hV,hm,hX.1⟩
  obtain ⟨O,hO,hd⟩ := hframes τ s.tol hτ F hF
  obtain ⟨Z⟩ := A.references s O hO hd
  rcases le_total a u with h' | h'
  · exact hcompact s hgap hLoc hPer Z a ⟨h,h'⟩
  · exact hsteep s hLoc hPer Z a h'

end
end HalfGrid
