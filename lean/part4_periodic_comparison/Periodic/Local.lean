-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

public import Periodic.Density
public import Periodic.Transport
public import Periodic.OneBall
public import Periodic.Separation

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

namespace Cloud

theorem injective_of_separation (ha : Separation) (X : Cloud) (ht : X.TranslationBounded)
    (hg : X.UnitGap) : Function.Injective X.pos := by
  intro i j h
  by_contra he
  have hh := ha X ht hg i j he
  rw [h,sub_self,norm_zero] at hh
  norm_num at hh

theorem integral_of_gap (ha : Separation) (hc : CommonDensity)
    (X : Cloud) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hs : ∀ o w : E4, 0 < ‖w‖ → ‖w‖ < 1/2 →
      ∃ t ∈ Set.range (fun i => X.pos i - o), ¬ Near 0.24 (dot2 w t))
    (h : ∀ p q, Absolute 0.0001 (X.pos p) (X.pos q)) :
    ∀ p q, Whole (‖X.pos p - X.pos q‖^2) := by
  intro p q
  let o := X.pos p
  let S := Set.range (fun i => X.pos i-o)
  have h₀ : 0 ∈ S := ⟨p,sub_self _⟩
  have hh : ∀ x ∈ S, ∀ y ∈ S, Near 0.0001 (‖x-y‖^2) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [sub_sub_sub_cancel_right]
    exact h i j
  have hi := global_integrality S h₀ hh
    (X.pack110 (injective_of_separation ha X ht hg) (hc.uniformDensity X ht hg) o) (hs o)
  have hw := hi _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
  rwa [sub_sub_sub_cancel_right] at hw

/-- Passing from a global arithmetic test to a uniform one-ball obstruction
uses compactness and the *tighter* fixed-ball statement from AK. -/
theorem obstruction_of_global (ha : Separation) (hcompact : GapCompact) (hak : TinyBall)
    (hint : ∀ X : Cloud, X.TranslationBounded → X.UnitGap →
      (∀ p q, Absolute 0.0001 (X.pos p) (X.pos q)) →
        ∀ p q, Whole (‖X.pos p - X.pos q‖^2)) :
    ∃ L : ℝ, 0 < L ∧ Obstruction L := by
  by_contra! hn
  have fail (n : ℕ) : ∃ (X : Cloud) (c : E4), X.TranslationBounded ∧ X.UnitGap ∧ ¬ X.Rigid ∧
      ¬ X.LocalFailure (2 * ((n:ℝ)+1)) c := by
    have hx := hn (2 * ((n:ℝ)+1)) (by positivity)
    unfold Obstruction at hx
    push Not at hx
    obtain ⟨X,ht,hg,hne,c,hf⟩ := hx
    exact ⟨X,c,ht,hg,hne,hf⟩
  choose X c ht hg hne hf using fail
  obtain ⟨φ,Y,hφ,hY,hgap,hlim⟩ := hcompact X c ht hg
  have hsmall (n : ℕ) : ¬ (X (φ n)).LocalFailure (2*((n:ℝ)+1)) (c (φ n)) := by
    rintro ⟨i,hi,j,hj,hne',hbad⟩
    have hsub : (X (φ n)).window (2*((n:ℝ)+1)/2) (c (φ n)) ⊆
        (X (φ n)).window (2*((φ n:ℝ)+1)/2) (c (φ n)) := by
      intro k hk
      rw [mem_window, Metric.mem_ball] at hk ⊢
      exact lt_of_lt_of_le hk (by gcongr; exact hφ.id_le n)
    exact hf _ ⟨i,hsub hi,j,hsub hj,hne',hbad⟩
  have hy := hint Y hY hgap (match_limit hlim hsmall)
  obtain ⟨R,hR,he⟩ := hak
  obtain ⟨n,hnear⟩ := (match_approx hlim hy R hR).exists
  apply hne (φ n)
  apply he _ (ht _) (hg _) (c (φ n))
  intro i hi j hj hij
  obtain ⟨k,hk⟩ := hnear i hi j hj
  refine ⟨k,?_,hk⟩
  have hlo := ha _ (ht (φ n)) (hg (φ n)) i j hij
  change |‖(X (φ n)).pos i - (X (φ n)).pos j‖^2 - (k:ℝ)| ≤ 1/10^10 at hk
  exact_mod_cast (show (0:ℝ) < k by nlinarith [abs_le.mp hk])

end Cloud
end Periodic
