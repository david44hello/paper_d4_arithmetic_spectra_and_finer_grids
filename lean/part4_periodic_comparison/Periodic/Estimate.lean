-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

public import Periodic.Gap
public import Periodic.Absorb
public import Periodic.CompactTest
public import Periodic.ProbeMatch
public import Periodic.ProbePass
public import Periodic.ProbeAvg
public import Periodic.ProbeInt
public import Periodic.ProbeCount
public import Periodic.ProbeFourier

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

open MeasureTheory
open scoped FourierTransform

theorem test_bound (hp : PeriodicParseval) (g : SchwartzMap E4 ℂ) (hg : Cloud.GapTest g) :
    ∃ r D : ℝ, r < 1 ∧ ∀ X : Cell, X.Half →
      IntegrableOn (X.probe g) (ZSpan.fundamentalDomain X.b) ∧
      X.shiftMean (X.probe g) ≤ D * X.Bstar r := by
  let F := 𝓕 (g : E4 → ℂ)
  have hF : Continuous F := (𝓕 g).continuous
  have hs : IsCompact (insert (0:E4) (tsupport F)) := hg.1.insert _
  obtain ⟨v,hv,hm⟩ := hs.exists_isMaxOn (Set.insert_nonempty _ _) continuous_norm.continuousOn
  obtain ⟨z,_,hz⟩ := hs.exists_isMaxOn (Set.insert_nonempty _ _) hF.norm.continuousOn
  have hv' : ‖v‖ < 1 := by
    rcases hv with rfl | h
    · simp
    · exact mem_ball_zero_iff.mp (hg.2 h)
  have hout (w : E4) (hw : ‖v‖ < ‖w‖) : F w = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hw.not_ge (hm (Set.mem_insert_of_mem _ h)))
  have hM (w : E4) : ‖F w‖ ≤ ‖F z‖ := by
    by_cases h : w ∈ tsupport F
    · exact hz (Set.mem_insert_of_mem _ h)
    · rw [image_eq_zero_of_notMem_tsupport h, norm_zero]; exact norm_nonneg _
  let B := ∫ y : E4, (1+‖y‖)⁻¹ ^ 8
  refine ⟨‖v‖, B * (‖F z‖^2/4), hv', ?_⟩
  intro X hh
  rw [mul_assoc]
  exact X.probe_average g (fun y => (hp X hh g hg y).1)
    (fun y => (hp X hh g hg y).2.trans_le (X.parseval_upper F hout hM))

theorem common_cutoff (b : ℕ → ℝ) (hb : ∀ i, b i < 1) (k : ℕ)
    {a : ℝ} (ha : a < 1) :
    ∃ r : ℝ, a ≤ r ∧ r < 1 ∧ ∀ i < k, b i ≤ r := by
  induction k with
  | zero => exact ⟨a,le_rfl,ha,by simp⟩
  | succ k ih =>
    obtain ⟨r,h,h',h''⟩ := ih
    refine ⟨max r (b k), h.trans (le_max_left _ _), max_lt h' (hb k), ?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact (h'' i hi).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- The test family can be cut to a finite list before any averaging.
One constant works across all lists and all larger reciprocal cutoffs. -/
theorem finite_control (hp : PeriodicParseval)
    (g : ℕ → SchwartzMap E4 ℂ) (hg : ∀ i, Cloud.GapTest (g i))
    (f : Cell → E4 → ℝ) (A : Cell → E4 → Prop)
    (hn : ∀ X u, 0 ≤ f X u) (ha : ∀ X, MeasurableSet {u | A X u})
    (h : ∃ k : ℕ, 0 < k ∧ ∃ K : ℝ, 0 < K ∧ ∀ X : Cell, X.Half → ∀ u,
      f X u ≤ K * ((if A X u then (1:ℝ) else 0) +
        ∑ i ∈ Finset.range k, X.probe (g i) u)) :
    ∃ r C : ℝ, r < 1 ∧ 0 < C ∧ ∀ X : Cell, X.Half →
      X.shiftMean (f X) ≤ C * (X.Bstar r + X.shiftProb (A X)) := by
  obtain ⟨k,_,K,hK,hs⟩ := h
  choose b D hb hi using fun i => test_bound hp (g i) (hg i)
  obtain ⟨r,_,hr,hk⟩ := common_cutoff b hb k (a := 0) zero_lt_one
  let d := fun i => |D i|
  let d' := ∑ i ∈ Finset.range k, d i
  have hd : 0 ≤ d' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨r,K*(1+d'),hr,by positivity,?_⟩
  intro X hh
  have he (i : ℕ) (h : i < k) : X.shiftMean (X.probe (g i)) ≤ d i * X.Bstar r :=
    (hi i X hh).2.trans (mul_le_mul (le_abs_self _) (X.Bstar_mono (hk i h))
      (X.Bstar_nonneg _) (abs_nonneg _))
  have hnA : 0 ≤ X.shiftProb (A X) :=
    div_nonneg (integral_nonneg (fun _ => by split <;> norm_num)) (cellVol_pos X.b).le
  refine (X.finite_probe_expectation (hn X) (A X) (ha X) (fun i => X.probe (g i))
    d k (X.Bstar r) K hK (fun i _ => (hi i X hh).1) he (hs X hh)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK.le
  change X.shiftProb (A X) + d' * X.Bstar r ≤ _
  linarith only [X.Bstar_nonneg r, mul_nonneg hd hnA]

end Periodic
