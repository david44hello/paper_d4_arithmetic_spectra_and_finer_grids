-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.Probes

@[expose] public section
noncomputable section
namespace Periodic

open Filter MeasureTheory
open scoped Classical

theorem integrable_probe_weight :
    Integrable (fun y : E4 => (1 + ‖y‖)⁻¹ ^ 8) := by
  have hd : (Module.finrank ℝ E4 : ℝ) < ((8 : ℕ) : ℝ) := by
    norm_num [E4]
  simpa only [Real.rpow_neg_natCast, zpow_neg, zpow_natCast, inv_pow] using
    (integrable_one_add_norm (μ := volume) hd)

namespace Cell

variable (X : Cell)

theorem summable_shifted_weight (u : E4) :
    Summable (fun i : X.Occ => (1 + ‖X.shifted u i‖)⁻¹ ^ 8) := by
  let L := Submodule.span ℤ (Set.range X.b)
  let e : Index → L := fun k =>
    ⟨per X.b k, (mem_span_iff_per X.b _).mpr ⟨k, rfl⟩⟩
  have he : Function.Injective e := by
    intro k l h
    exact per_injective X.b (congrArg (fun v : L => v.val) h)
  have hd : Module.finrank ℤ L < 8 := by
    rw [ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
    decide
  refine (summable_prod_of_nonneg
    (f := fun i : X.Occ => (1 + ‖X.shifted u i‖)⁻¹ ^ 8)
    (fun _ => by positivity)).mpr ⟨fun i => ?_, .of_finite⟩
  let z := -(X.rep i + u)
  have hs := (ZLattice.summable_norm_sub_inv_pow L 8 hd z).comp_injective he
  refine Summable.of_norm_bounded_eventually hs ?_
  have hpos : ∀ᶠ k : Index in cofinite, 0 < ‖per X.b k - z‖ := by
    simpa only [eventually_cofinite, not_lt] using finite_near X.b z 0
  filter_upwards [hpos] with k hk
  change ‖(1 + ‖X.shifted u (i,k)‖)⁻¹ ^ 8‖ ≤ ‖per X.b k - z‖⁻¹ ^ 8
  have hshift : X.shifted u (i,k) = per X.b k - z := by
    change X.rep i + per X.b k + u = per X.b k - -(X.rep i + u)
    abel
  rw [hshift, Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity)
    (inv_anti₀ hk (le_add_of_nonneg_left zero_le_one)) 8

/-- A summable majorant uniform over each bounded ball. -/
private theorem schwartz_majorant (g : SchwartzMap E4 ℂ) (u : E4)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ w : X.Occ → ℝ, Summable w ∧
      ∀ i y, ‖y‖ ≤ R → ‖g (y - X.shifted u i)‖ ≤ w i := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ z : E4, (1 + ‖z‖) ^ 8 * ‖g z‖ ≤ C := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (8, 0)) (k := 8) (n := 0) le_rfl le_rfl g
    simp only [norm_iteratedFDeriv_zero] at h
    exact ⟨_, h⟩
  refine ⟨_, (X.summable_shifted_weight u).mul_left ((1 + R) ^ 8 * C), ?_⟩
  intro i y hy
  let p := X.shifted u i
  change ‖g (y - p)‖ ≤ (1 + R) ^ 8 * C * (1 + ‖p‖)⁻¹ ^ 8
  have hp : 1 + ‖p‖ ≤ (1 + R) * (1 + ‖y - p‖) := by
    linarith only [hy, norm_le_norm_add_norm_sub y p,
      mul_nonneg hR (norm_nonneg (y - p))]
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp 8)
    (norm_nonneg (g (y - p)))).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC (y - p)) (by positivity)

theorem summable_schwartz_shifted (g : SchwartzMap E4 ℂ) (u y : E4) :
    Summable (fun i => g (y - X.shifted u i)) := by
  obtain ⟨w, hw, hb⟩ := X.schwartz_majorant g u ‖y‖ (norm_nonneg _)
  exact Summable.of_norm_bounded hw fun i => hb i y le_rfl

theorem continuous_schwartz_sum (g : SchwartzMap E4 ℂ) (u : E4) :
    Continuous (fun y : E4 => ∑' i, g (y - X.shifted u i)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨w, hw, hb⟩ := X.schwartz_majorant g u (‖x‖ + 1) (by positivity)
  refine ContinuousOn.continuousAt (s := Metric.ball (0 : E4) (‖x‖ + 1)) ?_
    (Metric.isOpen_ball.mem_nhds (by simp))
  exact continuousOn_tsum (f := fun i y => g (y - X.shifted u i))
    (fun _ => by fun_prop) hw fun i y hy => hb i y (mem_ball_zero_iff.mp hy).le

theorem continuous_discrepancyAt (g : SchwartzMap E4 ℂ) (u : E4) :
    Continuous (X.discrepancyAt g u) := by
  have hc : Continuous (fun _ : E4 => (1/2 : ℂ) * (∫ z, g z)) := continuous_const
  unfold discrepancyAt
  exact ((X.continuous_schwartz_sum g u).sub hc).norm.pow 2

theorem discrepancyAt_sub_per (g : SchwartzMap E4 ℂ) (u y : E4) (n : Index) :
    X.discrepancyAt g u (y - per X.b n) = X.discrepancyAt g u y := by
  let e : X.Occ ≃ X.Occ :=
    Equiv.prodCongr (Equiv.refl (Fin X.m)) (Equiv.addRight n)
  have h (i : X.Occ) :
      y - per X.b n - X.shifted u i = y - X.shifted u (e i) := by
    change y - per X.b n - (X.rep i.1 + per X.b i.2 + u) =
      y - (X.rep i.1 + per X.b (i.2 + n) + u)
    rw [per_add]
    abel
  unfold discrepancyAt
  simp_rw [h]
  rw [e.tsum_eq (fun i => g (y - X.shifted u i))]

theorem bounded_discrepancyAt (g : SchwartzMap E4 ℂ) (u : E4) :
    ∃ C : ℝ, ∀ y, ‖X.discrepancyAt g u y‖ ≤ C := by
  have hK := (ZSpan.fundamentalDomain_isBounded X.b).isCompact_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (X.continuous_discrepancyAt g u).continuousOn
  refine ⟨C, fun y => ?_⟩
  obtain ⟨n, hn⟩ := cell_decompose X.b y
  rw [← X.discrepancyAt_sub_per g u y n]
  exact hC _ (subset_closure hn)

theorem probe_integrable (g : SchwartzMap E4 ℂ) (u : E4) :
    Integrable (fun y : E4 => (1 + ‖y‖)⁻¹ ^ 8 * X.discrepancyAt g u y) := by
  obtain ⟨C, hC⟩ := X.bounded_discrepancyAt g u
  exact integrable_probe_weight.mul_bdd (c := C)
    (X.continuous_discrepancyAt g u).aestronglyMeasurable
    (Eventually.of_forall hC)

end Cell
end Periodic
end
