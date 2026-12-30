-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.GapData

@[expose] public section
noncomputable section
namespace Periodic

open Filter
open scoped Classical

section Matching

variable {ι : Type*}

def pairEnd (p : ι × ι) : Bool → ι
  | false => p.1
  | true => p.2

/-- Each occurrence belongs to at most one endpoint of one pair. -/
def PairMatching (P : Finset (ι × ι)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ a b, pairEnd p a = pairEnd q b → p = q ∧ a = b

theorem PairMatching.injective {P : Finset (ι × ι)} (h : PairMatching P) :
    Function.Injective (fun z : ↥P × Bool => pairEnd z.1.val z.2) := by
  rintro ⟨p,a⟩ ⟨q,b⟩ hab
  obtain ⟨hpq, hab'⟩ := h p.val p.property q.val q.property a b hab
  exact Prod.ext (Subtype.ext hpq) hab'

/-- Greedily retain an edge whenever both its endpoints are unused.
Every original edge meets a retained edge. -/
theorem greedy_pairs (E : Finset (ι × ι)) (hne : ∀ e ∈ E, e.1 ≠ e.2) :
    ∃ P ⊆ E, PairMatching P ∧
      ∀ e ∈ E, ∃ p ∈ P, ∃ a b, pairEnd e a = pairEnd p b := by
  induction E using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp [PairMatching], by simp⟩
  | @insert e E _ ih =>
    have he := hne e (Finset.mem_insert_self _ _)
    obtain ⟨P, hP, hm, hc⟩ :=
      ih fun p hp => hne p (Finset.mem_insert.mpr (Or.inr hp))
    by_cases h : ∃ p ∈ P, ∃ a b, pairEnd e a = pairEnd p b
    · refine ⟨P, ?_, hm, ?_⟩
      · intro p hp
        exact Finset.mem_insert.mpr (Or.inr (hP hp))
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact h
        · exact hc p hp'
    refine ⟨insert e P, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert.mpr (Or.inr (hP hp'))
    · intro p hp q hq a b hab
      rcases Finset.mem_insert.mp hp with rfl | hp' <;>
        rcases Finset.mem_insert.mp hq with rfl | hq'
      · refine ⟨rfl, ?_⟩
        cases a <;> cases b
        · rfl
        · exact (he hab).elim
        · exact (he hab.symm).elim
        · rfl
      · exact (h ⟨q, hq', a, b, hab⟩).elim
      · exact (h ⟨p, hp', b, a, hab.symm⟩).elim
      · exact hm p hp' q hq' a b hab
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf'
      · exact ⟨_, Finset.mem_insert_self _ _, false, false, rfl⟩
      obtain ⟨p, hp, a, b, hab⟩ := hc f hf'
      exact ⟨p, Finset.mem_insert.mpr (Or.inr hp), a, b, hab⟩

end Matching

namespace Cloud

variable (X : Cloud)

/-- Failure of the unrestricted integer test at the tolerance of (4). -/
def LocalFailure (L₀ : ℝ) (y : E4) : Prop :=
  ∃ i ∈ X.window (L₀ / 2) y, ∃ j ∈ X.window (L₀ / 2) y,
    i ≠ j ∧ ¬ Absolute 0.0001 (X.pos i) (X.pos j)

/-- Short violating pairs of occurrences in the sampling ball. -/
def witnessPairs (L₀ R : ℝ) (x : E4) : Finset (X.ι × X.ι) :=
  ((X.window R x).product (X.window R x)).filter fun p =>
    p.1 ≠ p.2 ∧ ‖X.pos p.1 - X.pos p.2‖ ≤ L₀ ∧
      ¬ Absolute 0.0001 (X.pos p.1) (X.pos p.2)

/-- Section 6. The two endpoint neighborhoods of each retained pair
cover at most `2 * M` inner occurrences. -/
theorem witness_matching {M : ℕ} (L₀ R : ℝ) (x : E4)
    (hM : ∀ y : E4, X.count (L₀ / 2) y ≤ M)
    (hf : ∀ i ∈ X.window (R - L₀) x, X.LocalFailure L₀ (X.pos i)) :
    ∃ P ⊆ X.witnessPairs L₀ R x, PairMatching P ∧
      X.count (R - L₀) x ≤ P.card * 2 * M := by
  obtain ⟨P, hP, hm, hc⟩ := greedy_pairs (X.witnessPairs L₀ R x) (by
    intro p hp
    rw [witnessPairs, Finset.mem_filter] at hp
    exact hp.2.1)
  refine ⟨P, hP, hm, ?_⟩
  let S := P.product (Finset.univ : Finset Bool)
  let B (z : (X.ι × X.ι) × Bool) :=
    X.window (L₀ / 2) (X.pos (pairEnd z.1 z.2))
  have hcover : X.window (R - L₀) x ⊆ S.biUnion B := by
    intro i hi
    obtain ⟨j, hj, k, hk, hjk, hbad⟩ := hf i hi
    rw [X.mem_window, Metric.mem_ball] at hi hj hk
    have hL : 0 < L₀ / 2 := lt_of_le_of_lt dist_nonneg hj
    have out (u : X.ι) (hu : dist (X.pos u) (X.pos i) < L₀ / 2) :
        u ∈ X.window R x := by
      rw [X.mem_window, Metric.mem_ball]
      linarith only [dist_triangle (X.pos u) (X.pos i) x, hu, hi, hL]
    have hlen : ‖X.pos j - X.pos k‖ ≤ L₀ := by
      rw [← dist_eq_norm]
      refine (dist_triangle _ (X.pos i) _).trans ?_
      rw [dist_comm (X.pos i) (X.pos k)]
      linarith only [hj, hk]
    have hedge : (j,k) ∈ X.witnessPairs L₀ R x := by
      rw [witnessPairs, Finset.mem_filter]
      exact ⟨Finset.mem_product.mpr ⟨out j hj, out k hk⟩, hjk, hlen, hbad⟩
    obtain ⟨p, hp, a, b, he⟩ := hc (j,k) hedge
    refine Finset.mem_biUnion.mpr
      ⟨(p,b), Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩, ?_⟩
    change i ∈ X.window (L₀ / 2) (X.pos (pairEnd p b))
    rw [X.mem_window, Metric.mem_ball, ← he, dist_comm]
    cases a
    · exact hj
    · exact hk
  calc
    X.count (R - L₀) x ≤ (S.biUnion B).card := Finset.card_le_card hcover
    _ ≤ ∑ z ∈ S, (B z).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ S, M :=
      Finset.sum_le_sum fun z _ => hM (X.pos (pairEnd z.1 z.2))
    _ = P.card * 2 * M := by
      simp [S, Finset.card_product, nsmul_eq_mul]

/-- Removing a fixed boundary width eventually leaves at least half
the occurrences, uniformly over the centers. -/
theorem inner_count_half (hd : X.UniformDensity) (L₀ : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ x : E4,
      X.count R x ≤ 2 * X.count (R - L₀) x := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hd (1 / 10) (by norm_num))
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop (A + L₀),
    eventually_gt_atTop (0 : ℝ), eventually_gt_atTop L₀,
    (shifted_ratio (-L₀)).eventually
      (lt_mem_nhds (show (3 : ℝ) / 4 < 1 by norm_num))]
    with R hR hRL hr hs hv
  intro x
  have hu := (abs_lt.mp (hA R hR x)).2
  have hl := (abs_lt.mp (hA (R - L₀) (by linarith only [hRL]) x)).1
  unfold density rho at hu hl
  have h₁ : (X.count R x : ℝ) < 3 / 5 * (R ^ 4 * ballVol) :=
    (div_lt_iff₀ (mul_pos (pow_pos hr 4) ballVol_pos)).mp
      (by linarith only [hu])
  have h₂ : 2 / 5 * ((R - L₀) ^ 4 * ballVol) <
      (X.count (R - L₀) x : ℝ) :=
    (lt_div_iff₀ (mul_pos (pow_pos (sub_pos.mpr hs) 4) ballVol_pos)).mp
      (by linarith only [hl])
  change (3 : ℝ) / 4 < (R + -L₀) ^ 4 / R ^ 4 at hv
  rw [← sub_eq_add_neg] at hv
  have h₃ := mul_lt_mul_of_pos_right
    ((lt_div_iff₀ (pow_pos hr 4)).mp hv) ballVol_pos
  have h : (X.count R x : ℝ) ≤ 2 * (X.count (R - L₀) x : ℝ) := by
    linarith only [h₁, h₂, h₃]
  exact_mod_cast h

/-- Section 6. The fraction depends only on the common local count
bound. The radius threshold is uniform over sampling centers. -/
theorem many_disjoint_pairs (M : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (X : Cloud) (L₀ : ℝ),
      X.UniformDensity →
      (∀ y : E4, X.count (L₀ / 2) y ≤ M) →
      (∀ y : E4, X.LocalFailure L₀ y) →
      ∀ᶠ R : ℝ in atTop, ∀ x : E4,
        ∃ P ⊆ X.witnessPairs L₀ R x,
          Function.Injective (fun z : ↥P × Bool => pairEnd z.1.val z.2) ∧
          c₀ * (X.count R x : ℝ) ≤ (P.card : ℝ) := by
  refine ⟨1 / (4 * ((M : ℝ) + 1)), by positivity, ?_⟩
  intro X L₀ hd hM hf
  filter_upwards [X.inner_count_half hd L₀] with R hR
  intro x
  obtain ⟨P, hP, hm, hc⟩ :=
    X.witness_matching L₀ R x hM (fun i _ => hf (X.pos i))
  refine ⟨P, hP, hm.injective, ?_⟩
  have h : (X.count R x : ℝ) ≤ 2 * ((P.card : ℝ) * 2 * (M : ℝ)) := by
    exact_mod_cast (hR x).trans (Nat.mul_le_mul_left 2 hc)
  rw [div_mul_eq_mul_div, one_mul,
    div_le_iff₀ (by positivity : 0 < 4 * ((M : ℝ) + 1))]
  linarith only [h, (show 0 ≤ (P.card : ℝ) from Nat.cast_nonneg _)]

end Cloud
end Periodic
end
