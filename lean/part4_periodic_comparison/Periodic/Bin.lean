-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.GapData

@[expose] public section
noncomputable section
namespace Periodic

open Filter
open scoped Classical

namespace Cloud

/-- The endpoints are occurrence indices, so multiplicities are preserved. -/
def binEnds {α : Type*} (p : α × α) : Set α := {p.1, p.2}

/-- Distinct sources have disjoint sets of possible witnesses. -/
private theorem card_le_by_witness {α β : Type*}
    {s : Finset α} {t : Finset β} (r : α → β → Prop)
    (h : ∀ p ∈ s, ∃ a ∈ t, r p a)
    (hu : ∀ p ∈ s, ∀ q ∈ s, ∀ a, r p a → r q a → p = q) :
    s.card ≤ t.card := by
  choose f hf hr using h
  let g : ↥s → ↥t := fun p => ⟨f p.val p.property, hf p.val p.property⟩
  refine Finset.card_le_card_of_injective (f := g) ?_
  intro p q he
  have he' : f p.val p.property = f q.val q.property :=
    congrArg Subtype.val he
  have hp := hr p.val p.property
  rw [he'] at hp
  exact Subtype.ext (hu _ p.property _ q.property _ hp (hr _ q.property))

variable (X : Cloud)

def failureDegree (R : ℝ) (x : E4) (a : X.ι) : ℕ :=
  ((X.window R x).filter fun b => ¬ Absolute eta (X.pos a) (X.pos b)).card

def lightPair (R : ℝ) (x : E4) (p : X.ι × X.ι) : Prop :=
  ∀ a ∈ binEnds p, (X.failureDegree R x a : ℝ) ≤ (X.count R x : ℝ) / 100

def CrossFailure (p q : X.ι × X.ι) : Prop :=
  ∃ a ∈ binEnds p, ∃ b ∈ binEnds q,
    ¬ Absolute eta (X.pos a) (X.pos b) ∨
      ¬ Absolute eta (X.pos b) (X.pos a)

theorem sum_failureDegree (R : ℝ) (x : E4) :
    (∑ a ∈ X.window R x, (X.failureDegree R x a : ℝ)) =
      (X.failures R x : ℝ) := by
  simp only [failureDegree, failures, Finset.product_eq_sprod,
    Finset.natCast_card_filter, Finset.sum_product]

/-- Charge each discarded pair to one of its high-degree endpoints. -/
theorem discarded_le (R : ℝ) (x : E4) (P : Finset (X.ι × X.ι))
    (hw : ∀ p ∈ P, binEnds p ⊆ (X.window R x : Set X.ι))
    (hd : (P : Set (X.ι × X.ι)).PairwiseDisjoint binEnds) :
    ((P.filter fun p => ¬ X.lightPair R x p).card : ℝ) ≤
      100 * (X.count R x : ℝ) * X.fraction R x := by
  let H := (X.window R x).filter fun a =>
    (X.count R x : ℝ) / 100 < (X.failureDegree R x a : ℝ)
  have hD : (P.filter fun p => ¬ X.lightPair R x p).card ≤ H.card := by
    refine card_le_by_witness (fun p a => a ∈ binEnds p) ?_ ?_
    · intro p hp
      obtain ⟨hp, hb⟩ := Finset.mem_filter.mp hp
      by_contra hn
      apply hb
      intro a ha
      exact le_of_not_gt fun hgt =>
        hn ⟨a, Finset.mem_filter.mpr ⟨hw p hp ha, hgt⟩, ha⟩
    · intro p hp q hq a ha hb
      exact hd.elim_set (Finset.mem_filter.mp hp).1
        (Finset.mem_filter.mp hq).1 a ha hb
  refine le_trans (Nat.cast_le.mpr hD) ?_
  rcases (X.window R x).eq_empty_or_nonempty with he | he
  · simp [H, count, he]
  have hN : 0 < (X.count R x : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr he)
  have hs : (∑ _a ∈ H, (X.count R x : ℝ) / 100) ≤
      (X.failures R x : ℝ) := by
    calc
      _ ≤ ∑ a ∈ H, (X.failureDegree R x a : ℝ) :=
        Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2.le
      _ ≤ ∑ a ∈ X.window R x, (X.failureDegree R x a : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => Nat.cast_nonneg _
      _ = _ := X.sum_failureDegree R x
  rw [Finset.sum_const, nsmul_eq_mul, ← X.count_sq_mul_fraction R x] at hs
  refine le_of_mul_le_mul_right ?_ hN
  linarith only [hs]

/-- The geometric input for one window. Only retained pairs need colors. -/
def HasBinColoring (c₀ : ℝ) (k : ℕ) (R : ℝ) (x : E4) : Prop :=
  ∃ P : Finset (X.ι × X.ι),
    (∀ p ∈ P, binEnds p ⊆ (X.window R x : Set X.ι)) ∧
    (P : Set (X.ι × X.ι)).PairwiseDisjoint binEnds ∧
    c₀ * (X.count R x : ℝ) ≤ (P.card : ℝ) ∧
    ∃ color : ↥(P.filter (X.lightPair R x)) → Fin k,
      ∀ p q, p ≠ q → color p = color q → X.CrossFailure p.val q.val

/-- Section 6. Count the retained pairs by color and inject each bin's
ordered off-diagonal into the ordered failures of the window. -/
theorem finite_bin_bound {c₀ : ℝ} {k : ℕ} {R : ℝ} {x : E4}
    (h : X.HasBinColoring c₀ k R x) :
    ∃ m : Fin k → ℕ,
      c₀ * (X.count R x : ℝ) ≤
        100 * (X.count R x : ℝ) * X.fraction R x + (∑ i, (m i : ℝ)) ∧
      ∀ i, (m i : ℝ) * ((m i : ℝ) - 1) / 2 ≤ (X.failures R x : ℝ) := by
  obtain ⟨P, hw, hd, hP, color, hcross⟩ := h
  let S := P.filter (X.lightPair R x)
  let B (i : Fin k) := S.attach.filter fun p => color p = i
  refine ⟨fun i => (B i).card, ?_, ?_⟩
  · have hpart : S.card + (P.filter fun p => ¬ X.lightPair R x p).card =
        P.card :=
      Finset.card_filter_add_card_filter_not (s := P) (X.lightPair R x)
    have hsum : S.attach.card = ∑ i, (B i).card :=
      Finset.card_eq_sum_card_fiberwise (s := S.attach) (t := Finset.univ)
        (f := color) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_attach] at hsum
    refine hP.trans ?_
    rw [← hpart, hsum, Nat.cast_add, Nat.cast_sum, add_comm]
    exact add_le_add (X.discarded_le R x P hw hd) le_rfl
  · intro i
    have hmem (p : ↥S) : p.val ∈ P :=
      (Finset.mem_filter.mp p.property).1
    have huniq (p q : ↥S) (a : X.ι)
        (hp : a ∈ binEnds p.val) (hq : a ∈ binEnds q.val) : p = q :=
      Subtype.ext (hd.elim_set (hmem p) (hmem q) a hp hq)
    have hc : (B i).offDiag.card ≤ X.failures R x := by
      unfold failures
      rw [Finset.product_eq_sprod]
      refine card_le_by_witness (s := (B i).offDiag)
        (fun z (e : X.ι × X.ι) =>
          e.1 ∈ binEnds z.1.val ∧ e.2 ∈ binEnds z.2.val) ?_ ?_
      · intro z hz
        obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hz
        have he : color z.1 = color z.2 :=
          (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
        obtain ⟨a, ha, b, hb, hf⟩ := hcross z.1 z.2 hne he
        have hab : ¬ Absolute eta (X.pos a) (X.pos b) := by
          rcases hf with hf | hf
          · exact hf
          · rw [Absolute, norm_sub_rev]
            exact hf
        exact ⟨(a, b), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
            ⟨hw _ (hmem z.1) ha, hw _ (hmem z.2) hb⟩, hab⟩, ha, hb⟩
      · intro z _ w _ e hz hw'
        exact Prod.ext (huniq _ _ e.1 hz.1 hw'.1)
          (huniq _ _ e.2 hz.2 hw'.2)
    rw [Finset.offDiag_card, Nat.sub_le_iff_le_add,
      ← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_add] at hc
    have hn : (0 : ℝ) ≤ (X.failures R x : ℝ) := Nat.cast_nonneg _
    linarith only [hc, hn]

theorem binBound_of_colorings {c₀ : ℝ} {k : ℕ}
    (h : ∀ᶠ R : ℝ in atTop, ∀ x : E4, X.HasBinColoring c₀ k R x) :
    X.BinBound c₀ k := by
  unfold BinBound
  exact h.mono fun _ hR x => X.finite_bin_bound (hR x)

end Cloud
end Periodic

end
