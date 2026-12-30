-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Defect
public import HalfGrid.LocalB
public import HalfGrid.CountsRealization
public import HalfGrid.RateCosts
@[expose] public section
namespace HalfGrid
noncomputable section
open Filter
open scoped Topology

private theorem missing_leaves (D : Finset G) (n : G → ℕ) (v : G) :
    (((D.filter fun d => d+v ∉ D).card) : ℝ) ≤ missing D n (v+v) := by
  refine (exit_le_window D v).trans ?_
  have hcard (s : Finset G) : (s.card : ℝ) = ∑ _ ∈ s, (1:ℝ) := by simp
  rw [hcard, Finset.sum_filter, missing]
  refine Finset.sum_le_sum fun x _ => ?_
  unfold indicator ind
  by_cases h : x+(v+v) ∈ window D labels <;> simp [h, countR]

private theorem lattice_limit {D : ℝ → Finset G} {n : ℝ → G → ℕ}
    (hd : Admissible D n) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun r => listEnergy a (D r) embed / size (D r)) atTop (𝓝 (theta a)) := by
  apply tendsto_listEnergy_embed_of_pos a ha D hd.pos
  intro v
  refine squeeze_zero (fun r => by positivity) ?_ (hd.exits (v+v))
  exact fun r => div_le_div_of_nonneg_right (missing_leaves (D r) (n r) v)
    (Nat.cast_nonneg _)

/-- Interpolate the difference between the two ideal energies, rather than
either extensive sum. Only the defect is charged for a change of rate. -/
private theorem rate_loss (l : ℝ) (hl : 0 < l) :
    ∃ B : ℝ, 0 < B ∧ ∀ a b : ℝ, l ≤ a → l ≤ b →
      ∀ (D : Finset G) (n : G → ℕ), (∀ x ∉ window D labels, n x = 0) →
      form (siteKernel b) (countR n) - listEnergy b D embed ≤
        form (siteKernel a) (countR n) - listEnergy a D embed + B * |a-b| * J D n := by
  obtain ⟨B,hB,h⟩ := ideal_variation l hl
  refine ⟨B,hB,?_⟩
  intro a b ha hb D n hn
  obtain ⟨Y,hY,rfl⟩ := realize_counts D n hn
  have hid (c : ℝ) : listEnergy c Y (originSite Prod.fst) =
      form (siteKernel c) (countR (occ Y Prod.fst)) := listEnergy_ideal c Y Prod.fst
  have hf := (abs_le.mp (h a b ha hb (b := Prod.fst) hY)).1
  rw [hid, hid] at hf
  unfold J
  linarith only [hf]

/-- Estimate (1) on a compact positive rate interval. No continuity is
required of the choices of the pointwise Fourier bounds. -/
theorem compact_defect (p : PointwiseInput) (l u : ℝ) (hl : 0 < l) (hlu : l ≤ u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Set.Icc l u, ∀ D n, Admissible D n →
      ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ r in atTop,
        size (D r) * theta a + δ * J (D r) (n r) ≤
          form (siteKernel a) (countR (n r)) + size (D r) * e r := by
  obtain ⟨B,hB,hchange⟩ := rate_loss l hl
  choose! g hg hdef using fun a (ha : a ∈ Set.Icc l u) => fixed_defect p a (hl.trans_le ha.1)
  obtain ⟨δ,hδ,hcover⟩ := uniform_gain l u B hl hlu hB g hg
  refine ⟨δ,hδ,?_⟩
  intro a ha D n hd
  obtain ⟨b,hb,hgain⟩ := hcover a ha
  obtain ⟨e,he,heq⟩ := hdef b hb D n hd
  let err (r : ℝ) := theta a - listEnergy a (D r) embed / size (D r)
  refine ⟨fun r => e r + err r, ?_, ?_⟩
  · have ht := he.add ((lattice_limit hd a (hl.trans_le ha.1)).const_sub (theta a))
    rw [sub_self, add_zero] at ht
    exact ht
  · filter_upwards [hd.pos, heq] with r hr hy
    have hz : listEnergy b (D r) embed ≤ theta b * size (D r) :=
      listEnergy_embed_le b (hl.trans_le hb.1) (D r)
    have herr : size (D r) * err r = size (D r) * theta a - listEnergy a (D r) embed := by
      dsimp [err]
      rw [mul_sub, mul_div_cancel₀ _ hr.ne']
    have hk := hchange a b ha.1 hb.1 (D r) (n r) (hd.supp r)
    have hJ : 0 ≤ J (D r) (n r) := defect_nn _ _ _ _
    rw [mul_add, herr]
    linarith only [hk, hz, hy, mul_le_mul_of_nonneg_right hgain hJ]

end
end HalfGrid
