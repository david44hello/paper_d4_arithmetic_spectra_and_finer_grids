-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Expansion
public import HalfGrid.Centering
public import HalfGrid.Difference
@[expose] public section
namespace HalfGrid
noncomputable section
open Filter MeasureTheory UnitAddTorus
open scoped Topology

def size (D : Finset G) : ℝ := D.card
def indicator (D : Finset G) : G → ℝ := ind (window D labels)
def missing (D : Finset G) (n : G → ℕ) (v : G) : ℝ :=
  ∑ x ∈ window D labels, (countR n x + 1) * (1 - indicator D (x + v))

/-- Window hypotheses in index coordinates. Only the boundary in each fixed
direction is measured, with both grid sites and particles counted. -/
structure Admissible (D : ℝ → Finset G) (n : ℝ → G → ℕ) : Prop where
  pos : ∀ᶠ r in atTop, 0 < size (D r)
  card : ∀ r, ((window (D r) labels).card : ℝ) = 16 * size (D r)
  supp : ∀ r x, x ∉ window (D r) labels → n r x = 0
  count : Tendsto (fun r => totalCount (n r) / size (D r)) atTop (𝓝 1)
  exits : ∀ v, Tendsto (fun r => missing (D r) (n r) v / size (D r)) atTop (𝓝 0)

variable {D : ℝ → Finset G} {n : ℝ → G → ℕ}

theorem Admissible.fs (h : Admissible D n) (r : ℝ) : FS (countR (n r)) := by
  apply (window (D r) labels).finite_toSet.subset
  intro x hx
  by_contra hh
  exact hx (by simp [countR, h.supp r x hh])

theorem Admissible.center (h : Admissible D n) (R : C(Tor, ℝ))
    (hR : ∃ b : G → ℝ, Summable b ∧ ∀ t, R t = K b t) :
    Tendsto (fun r => (spectral R (countR (n r)) -
      spectral R (centered (n r) (indicator (D r)))) / size (D r)) atTop (𝓝 (R 0 / 16)) := by
  obtain ⟨b, hb, hbk⟩ := hR
  rw [hbk, series_at_zero]
  refine (physical_centering b hb (fun r => window (D r) labels) (fun r => size (D r)) n
    (fun _ => Nat.cast_nonneg _) h.pos h.card h.supp h.count h.exits).congr fun r => ?_
  unfold indicator
  rw [kernel_integral _ (h.fs r) _ hb _ hbk, kernel_integral _
    (centered_fs (h.fs r) (ind_fs (window (D r) labels))) _ hb _ hbk]
  rfl

private theorem ind_exit (W : Finset G) (v : G) :
    sq (delta v (ind W)) =
      (∑ x ∈ W, (1 - ind W (x+v))) + (∑ x ∈ W, (1 - ind W (x+ -v))) := by
  let f (w x : G) := ind W x * (1 - ind W (x+w))
  have hw : Function.HasFiniteSupport (ind W) := ind_fs W
  have hf (w : G) : Function.HasFiniteSupport (f w) :=
    hw.mul_left (fun x => 1 - ind W (x+w))
  have eq (w : G) : (∑ᶠ x, f w x) = ∑ x ∈ W, (1 - ind W (x+w)) := by
    rw [finsum_eq_sum_of_support_subset _ (s := W) (by
      intro x hx
      by_contra hw
      exact hx (by simp [f,ind,show x ∉ W from hw]))]
    exact Finset.sum_congr rfl fun x hx => by simp [f,ind,hx]
  have ht : Function.HasFiniteSupport (fun x => f (-v) (Equiv.addRight v x)) :=
    (hf (-v)).comp_of_injective (Equiv.addRight v).injective
  rw [← eq, ← eq, ← finsum_comp_equiv (Equiv.addRight v) (f := f (-v)), ← finsum_add_distrib (hf v) ht]
  apply finsum_congr
  intro x
  by_cases hx : x ∈ W <;> by_cases hv : x+v ∈ W <;> norm_num [delta, f, ind, hx, hv]

private theorem exit_le (A : Finset G) (m : G → ℕ) (v : G) :
    (∑ x ∈ window A labels, (1 - ind (window A labels) (x+v))) ≤ missing A m v := by
  refine Finset.sum_le_sum fun x _ => le_mul_of_one_le_left ?_ ?_
  · unfold ind
    split <;> norm_num
  · exact le_add_of_nonneg_left (Nat.cast_nonneg (m x))

theorem Admissible.boundary (h : Admissible D n) :
    Tendsto (fun r => variation roots (indicator (D r)) / size (D r)) atTop (𝓝 0) := by
  have one (v : G) :
      Tendsto (fun r => sq (delta v (indicator (D r))) / size (D r)) atTop (𝓝 0) := by
    have hh := (h.exits v).add (h.exits (-v))
    rw [add_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun r => div_nonneg (sq_nn _) (Nat.cast_nonneg _)) ?_
    intro r
    simp only [indicator, ind_exit, ← add_div]
    exact div_le_div_of_nonneg_right (add_le_add (exit_le _ _ _) (exit_le _ _ _))
      (Nat.cast_nonneg _)
  simp only [variation, Finset.sum_div]
  simpa using tendsto_finsetSum roots (fun v _ => one (v+v))

theorem ideal_kernel_lower {a A : ℝ} {w : G → ℝ} {R : C(Tor, ℝ)}
    (ha : 0 < a) (hs : Splitting a A w R) (m : G → ℕ) (hm : FS (countR m)) :
    A * (totalCount m + collisions m) + spectral R (countR m) ≤
      form (siteKernel a) (countR m) := by
  let f := countR m
  have hi : Integrable (fun t => A * ‖hat f t‖^2) :=
    ((continuous_hat f hm).norm.pow 2 |>.const_mul A).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hj : Integrable (fun t => shellSeries lowShell w t * ‖hat f t‖^2) := by
    have hcont := continuous_hat f hm
    exact Continuous.integrable_of_hasCompactSupport (by unfold shellSeries; fun_prop)
      (.of_compactSpace _)
  have hk : Integrable (fun t => R t * ‖hat f t‖^2) :=
    (R.continuous.mul ((continuous_hat f hm).norm.pow 2)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he : (∫ t, K (siteKernel a) t * ‖hat f t‖^2) = form (siteKernel a) f :=
    kernel_integral_series f hm _ (site_summable ha)
  simp_rw [hs.2.2.2, add_mul] at he
  have hij : Integrable (fun t => A * ‖hat f t‖^2 + shellSeries lowShell w t * ‖hat f t‖^2) volume := hi.add hj
  rw [integral_add hij hk, integral_add hi hj, integral_const_mul,
    ← parseval f hm] at he
  change _ ≤ form (siteKernel a) f
  rw [← he, ← count_sq m hm]
  exact add_le_add (le_add_of_nonneg_right
    (shell_integral_nonneg m hm lowShell w (fun v hv => (hs.2.1 v hv).le))) le_rfl

end
end HalfGrid
