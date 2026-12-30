-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

noncomputable section

namespace Periodic

universe u

/-- The strict scalar AJ margin gives a uniform positive cutoff for the
low-frequency mass. Here `M` represents the Fourier supremum norm. -/
theorem aj_small_B_charge (M : ℝ) {ρ g₀ gHat₀ m : ℝ}
    (hm : 0 < m) (hgap : ρ * gHat₀ < g₀ + 1.8 * m) :
    ∃ β : ℝ, 0 < β ∧
      ∀ B C U : ℝ, 0 ≤ B → B ≤ β →
        g₀ + m * (9 * C + 2 * U) ≤ ρ * gHat₀ + ρ * M * B →
        9 * C + 2 * U ≤ 1.8 := by
  have hden : 0 < |ρ * M| + 1 := by positivity
  refine ⟨(g₀ + 1.8 * m - ρ * gHat₀) / (|ρ * M| + 1),
    div_pos (sub_pos.mpr hgap) hden, ?_⟩
  intro B C U hB hsmall hAJ
  have h₁ := (le_div_iff₀ hden).mp hsmall
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self (ρ * M)) hB
  refine le_of_mul_le_mul_left ?_ hm
  linarith only [hAJ, h₁, h₂, hB]

/-- Estimate (6) and the local probability estimate give a global bound.
Outside the small ranges, the probability bound by one suffices. -/
theorem bad_cube_bound (K : ℝ) {C₂ β δ : ℝ}
    (hC₂ : 0 ≤ C₂) (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ b B d p : ℝ, 0 ≤ B → 0 ≤ d → p ≤ 1 →
        b ≤ C₂ * (B + p) →
        (B ≤ β → d ≤ δ → p ≤ K * (B + d)) →
        b ≤ C₄ * (B + d) := by
  let ε := min β δ
  have hε : 0 < ε := lt_min hβ hδ
  let L := max K (1 / ε)
  have hL : 0 < L :=
    (div_pos zero_lt_one hε).trans_le (le_max_right _ _)
  refine ⟨C₂ * (1 + L) + 1, by positivity, ?_⟩
  intro b B d p hB hd hp h₆ hsmall
  have hBd := add_nonneg hB hd
  have hP : p ≤ L * (B + d) := by
    rcases le_total (B + d) ε with hs | hl
    · have hB' : B ≤ β :=
        (le_add_of_nonneg_right hd).trans (hs.trans (min_le_left β δ))
      have hd' : d ≤ δ :=
        (le_add_of_nonneg_left hB).trans (hs.trans (min_le_right β δ))
      exact (hsmall hB' hd').trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hBd)
    · have h₁ : 1 ≤ L * ε :=
        (div_le_iff₀ hε).mp (le_max_right K (1 / ε))
      exact hp.trans (h₁.trans (mul_le_mul_of_nonneg_left hl hL.le))
  calc
    b ≤ C₂ * (B + p) := h₆
    _ ≤ C₂ * ((B + d) + L * (B + d)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (le_add_of_nonneg_right hd) hP) hC₂
    _ ≤ (C₂ * (1 + L) + 1) * (B + d) := by
      linarith only [hBd]

/-- Section 6, periodic defect absorption. The constants are chosen before
the configuration type and all its observables. Here `p X` is `Pr(F)` and
`Δ X a` is the normalized excess at `T = Real.pi ^ 2 / a`. -/
theorem periodic_defect_absorption (TG K : ℝ)
    {c₁ C₁ c₂ c₃ C₂ β δ : ℝ}
    (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁)
    (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hC₂ : 0 ≤ C₂) (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ c C' T₀ : ℝ, 0 < c ∧ 0 < C' ∧ 0 < T₀ ∧
      ∀ {ι : Type u} (b S B d p : ι → ℝ) (Δ : ι → ℝ → ℝ),
        (∀ X, 0 ≤ B X) →
        (∀ X, 0 ≤ d X) →
        (∀ X, p X ≤ 1) →
        (∀ X, b X ≤ C₂ * (B X + p X)) →
        (∀ X, B X ≤ β → d X ≤ δ → p X ≤ K * (B X + d X)) →
        (∀ (X : ι) (a : ℝ), 0 < a → TG ≤ Real.pi ^ 2 / a →
          c₁ * S X - C₁ * b X +
            c₂ * Real.exp (c₃ * (Real.pi ^ 2 / a)) * B X ≤ Δ X a) →
        ∀ (X : ι) (a : ℝ), T₀ ≤ Real.pi ^ 2 / a →
          c * (b X + S X) - C' * d X ≤ Δ X a := by
  obtain ⟨C₄, hC₄, h₄⟩ := bad_cube_bound K hC₂ hβ hδ
  let C' := (C₁ + c₁) * C₄
  have hsum : 0 < C₁ + c₁ := add_pos_of_nonneg_of_pos hC₁ hc₁
  have hC' : 0 < C' := mul_pos hsum hC₄
  let T₀ := max TG (C' / (c₂ * c₃))
  have hT₀ : 0 < T₀ :=
    (div_pos hC' (mul_pos hc₂ hc₃)).trans_le (le_max_right _ _)
  refine ⟨c₁, C', T₀, hc₁, hC', hT₀, ?_⟩
  intro ι b S B d p Δ hB hd hp h₆ hsmall h₅ X a hT
  have ha : 0 < a := by
    by_contra! hn
    exact (hT₀.trans_le hT).not_ge
      (div_nonpos_of_nonneg_of_nonpos (sq_nonneg Real.pi) hn)
  have hb := h₄ (b X) (B X) (d X) (p X)
    (hB X) (hd X) (hp X) (h₆ X) (hsmall X)
  have hcost : (C₁ + c₁) * b X ≤ C' * (B X + d X) := by
    simpa only [C', mul_assoc] using
      mul_le_mul_of_nonneg_left hb hsum.le
  have hres : C' ≤ c₂ * Real.exp (c₃ * (Real.pi ^ 2 / a)) := by
    let T := Real.pi ^ 2 / a
    calc
      C' ≤ T * (c₂ * c₃) :=
        (div_le_iff₀ (mul_pos hc₂ hc₃)).mp
          ((le_max_right TG (C' / (c₂ * c₃))).trans hT)
      _ = c₂ * (c₃ * T) := by ring
      _ ≤ c₂ * Real.exp (c₃ * T) :=
        mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right zero_le_one).trans
            (Real.add_one_le_exp (c₃ * T))) hc₂.le
  have hTG : TG ≤ Real.pi ^ 2 / a :=
    (le_max_left TG (C' / (c₂ * c₃))).trans hT
  refine le_trans ?_ (h₅ X a ha hTG)
  linarith only [hcost, mul_le_mul_of_nonneg_right hres (hB X)]

/-- Theorem 3(2) from the scalar AJ inequalities, the event estimate under
the local charge bound and `d ≤ 10⁻¹⁰`, and estimates (5) and (6). -/
theorem periodic_defect_of_aj (TG K M : ℝ)
    {c₁ C₁ c₂ c₃ C₂ ρ g₀ gHat₀ m : ℝ}
    (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁)
    (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hC₂ : 0 ≤ C₂)
    (hm : 0 < m) (hgap : ρ * gHat₀ < g₀ + 1.8 * m) :
    ∃ c C' T₀ : ℝ, 0 < c ∧ 0 < C' ∧ 0 < T₀ ∧
      ∀ {ι : Type u} (b S B d p C U : ι → ℝ) (Δ : ι → ℝ → ℝ),
        (∀ X, 0 ≤ B X) →
        (∀ X, 0 ≤ d X) →
        (∀ X, p X ≤ 1) →
        (∀ X, g₀ + m * (9 * C X + 2 * U X) ≤
          ρ * gHat₀ + ρ * M * B X) →
        (∀ X, 9 * C X + 2 * U X ≤ 1.8 → d X ≤ 1 / 10 ^ 10 →
          p X ≤ K * (B X + d X)) →
        (∀ X, b X ≤ C₂ * (B X + p X)) →
        (∀ (X : ι) (a : ℝ), 0 < a → TG ≤ Real.pi ^ 2 / a →
          c₁ * S X - C₁ * b X +
            c₂ * Real.exp (c₃ * (Real.pi ^ 2 / a)) * B X ≤ Δ X a) →
        ∀ (X : ι) (a : ℝ), T₀ ≤ Real.pi ^ 2 / a →
          c * (b X + S X) - C' * d X ≤ Δ X a := by
  obtain ⟨β, hβ, hcharge⟩ := aj_small_B_charge M hm hgap
  have hδ : (0 : ℝ) < 1 / 10 ^ 10 := by positivity
  obtain ⟨c, C', T₀, hc, hC', hT₀, hbound⟩ :=
    periodic_defect_absorption.{u} TG K hc₁ hC₁ hc₂ hc₃ hC₂ hβ hδ
  refine ⟨c, C', T₀, hc, hC', hT₀, ?_⟩
  intro ι b S B d p C U Δ hB hd hp hAJ hF h₆ h₅
  refine hbound b S B d p Δ hB hd hp h₆ ?_ h₅
  intro X hBX hdX
  exact hF X (hcharge (B X) (C X) (U X) (hB X) hBX (hAJ X)) hdX

end Periodic
