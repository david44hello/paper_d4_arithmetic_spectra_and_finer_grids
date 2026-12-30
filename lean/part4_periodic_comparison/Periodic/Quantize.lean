-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

public import Periodic.Shift
public import Periodic.Nearest
public import Periodic.Modulo

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

lemma Whole.add {x y : ℝ} (hx : Whole x) (hy : Whole y) : Whole (x+y) := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact ⟨i+j, by simp⟩

lemma Whole.sub {x y : ℝ} (hx : Whole x) (hy : Whole y) : Whole (x-y) := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact ⟨i-j, by simp⟩

lemma Whole.symm {x y : ℝ} (h : Whole (x-y)) : Whole (y-x) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨-i, by rw [Int.cast_neg, ← hi]; ring⟩

lemma near_iff {x y t : ℝ} (h : Whole (x-y)) : Near t x ↔ Near t y :=
  ⟨fun a => a.congr h, fun a => a.congr h.symm⟩

namespace Cell
variable (X : Cell) {r t : ℝ}

theorem finite_K (x : E4) (s : ℝ) : ((X.K : Set E4) ∩ Metric.closedBall x s).Finite := by
  refine ((finite_near X.b x s).image (per X.b)).subset ?_
  rintro v ⟨hv, hs⟩
  obtain ⟨w, rfl⟩ := (mem_span_iff_per X.b v).mp hv
  exact ⟨w, by change ‖per X.b w - x‖ ≤ s; simpa only [Metric.mem_closedBall, dist_eq_norm] using hs, rfl⟩

theorem nearest {x : E4} (hr : X.Covers r) (hx : X.Site x) (p : E4) :
    ∃ v ∈ X.K, X.Site (x+v) ∧ ‖x+v-p‖ ≤ r := by
  obtain ⟨v, hv, h⟩ := hr (p-x)
  exact ⟨v, hv, X.add_site hx hv, by rw [← norm_neg, show -(x+v-p) = p-x-v by abel]; exact h⟩

theorem step_diff {p y w : E4} (h : X.Step r t p y) (hw : X.Step r t p (y+w))
    {z : E4} (hz : X.Site z) (hd : ‖z-p‖ ≤ 2*r) : Near (2*t) (dot2 (z-p) w) := by
  have a := (h z hz hd).sub (hw z hz hd)
  rw [← sub_sub, ← sub_sub p y w, norm_sub_sq_real (z-y) w,
    norm_sub_sq_real (p-y) w] at a
  convert a using 1
  · ring
  · simp only [dot2, inner_sub_left]; ring

theorem period_dot (hr : X.Covers r) (ht : t < 1/12)
    (h : X.defect (X.Step r t) < 1/2) (v : E4) (hv : v ∈ X.K) (w : E4) (hw : w ∈ X.K) :
    Whole (dot2 v w) := by
  refine short_period_induction X.K X.finite_K hr (fun u => Whole (dot2 u w)) ?_ ?_ v hv
  · intro u hu hshort
    apply exists_int_of_near_nat_mul (t := 2*t) _ (by linarith)
    intro n
    obtain ⟨p,y,hp,_,h₁,h₂⟩ := X.simultaneous _ h _ (X.K.nsmul_mem hw n)
    have he := X.step_diff h₁ h₂ (X.add_site hp hu) (by simpa using hshort)
    simpa only [dot2, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℝ, inner_smul_right, mul_left_comm] using he
  · intro u _ z _ hu hz
    simpa only [dot2, inner_add_left, mul_add] using hu.add hz

theorem mixed_of_steps (hr : X.Covers r) (ht : t < 1/12)
    (h : X.defect (X.Step r t) < 1/2) : X.Mixed := by
  intro x hx z hz w hw
  apply exists_int_of_near_nat_mul (t := 2*t + 2*t) _ (by linarith)
  intro n
  have hn := X.K.nsmul_mem hw n
  obtain ⟨p,y,_,_,h₁,h₂⟩ := X.simultaneous _ h _ hn
  obtain ⟨u,hu,hxu,hdu⟩ := X.nearest hr hx p
  obtain ⟨v,hv,hzv,hdv⟩ := X.nearest hr hz p
  have hr0 := (norm_nonneg _).trans hdu
  have a := (X.step_diff h₁ h₂ hxu (by linarith)).sub (X.step_diff h₁ h₂ hzv (by linarith))
  apply a.congr
  change Whole _
  convert X.period_dot hr ht h (u-v) (X.K.sub_mem hu hv) _ hn using 1
  simp only [dot2, inner_sub_left, inner_add_left, ← Nat.cast_smul_eq_nsmul ℝ,
    inner_smul_right]
  ring

theorem integral_of_steps (hr : X.Covers r) (ht : t < 1/12)
    (h : X.defect (X.Step r t) < 1/2) : X.Integral := by
  have hm := X.mixed_of_steps hr ht h
  refine short_period_induction X.K X.finite_K hr (fun v => Whole (‖v‖^2)) ?_ ?_
  · intro u hu hshort
    obtain ⟨p,y,hp,hy,h₁,_⟩ := X.simultaneous _ h u hu
    have hn : Near t (‖u‖^2) := by
      apply (h₁ _ (X.add_site hp hu) (by simpa using hshort)).congr
      rw [add_sub_right_comm, norm_add_sq_real]
      change Whole _
      convert hm p hp y hy u hu using 1
      unfold dot2
      ring
    have hd := X.period_dot hr ht h u hu u hu
    rw [dot2, real_inner_self_eq_norm_sq] at hd
    obtain ⟨m, hm⟩ := hd
    obtain ⟨k, hk⟩ := hn
    have he : m = 2*k := by
      have ha : |(m:ℝ) - ((2*k:ℤ):ℝ)| < 1 := by
        rw [abs_lt]; push_cast; constructor <;> linarith [abs_le.mp hk]
      have ha' : |m - 2*k| < (1:ℤ) := by exact_mod_cast ha
      rw [abs_lt] at ha'
      omega
    exact ⟨k, by rw [he] at hm; push_cast at hm; linarith⟩
  · intro v hv w hw h₁ h₂
    rw [norm_add_sq_real]
    exact (h₁.add (X.period_dot hr ht h v hv w hw)).add h₂

end Cell
end Periodic
