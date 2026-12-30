-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
@[expose] public section

namespace HalfGrid

open Function (HasFiniteSupport)

private lemma finite_shift {f : G → ℝ} (hf : HasFiniteSupport f) (v : G) :
    HasFiniteSupport (fun x => f (x + v)) :=
  hf.fun_comp_of_injective (Equiv.addRight v).injective

private lemma finite_delta {f : G → ℝ} (hf : HasFiniteSupport f) (v : G) :
    HasFiniteSupport (delta v f) :=
  (finite_shift hf v).sub hf

private lemma finite_centered {n : G → ℕ} {u : G → ℝ}
    (hn : HasFiniteSupport (countR n)) (hu : HasFiniteSupport u) :
    HasFiniteSupport (centered n u) :=
  hn.sub (hu.fun_comp (g := fun a : ℝ => a / 16) (by simp))

private lemma finite_square {f : G → ℝ} (hf : HasFiniteSupport f) :
    HasFiniteSupport (fun x => f x ^ 2) :=
  hf.fun_comp (g := fun a : ℝ => a ^ 2) (by simp)

private lemma sq_shift (f : G → ℝ) (v : G) : sq (fun x => f (x + v)) = sq f :=
  finsum_comp_equiv (Equiv.addRight v) (f := fun x => f x ^ 2)

private lemma sq_bound {f g h : G → ℝ}
    (hf : HasFiniteSupport f) (hg : HasFiniteSupport g) (hh : HasFiniteSupport h)
    (hp : ∀ x, f x ^ 2 ≤ 2 * (g x ^ 2 + h x ^ 2)) :
    sq f ≤ 2 * (sq g + sq h) := by
  unfold sq
  rw [← finsum_add_distrib (finite_square hg) (finite_square hh), mul_finsum]
  exact finsum_le_finsum (finite_square hf)
    (HasFiniteSupport.mul_right (fun _ => 2) ((finite_square hg).fun_add (finite_square hh))) hp

private lemma sq_delta_le {f : G → ℝ} (hf : HasFiniteSupport f) (v : G) :
    sq (delta v f) ≤ 4 * sq f := by
  have h := sq_bound (finite_delta hf v) (finite_shift hf v) hf fun x => by
    unfold delta
    linarith only [sq_nonneg (f (x + v) + f x)]
  rw [sq_shift] at h
  linarith

/-- Consecutive differences of a binary array have opposite signs or one is zero. -/
private lemma binary_delta {b : G → ℝ} (hb : HasFiniteSupport b)
    (hbin : ∀ x, b x = 0 ∨ b x = 1) (v : G) :
    2 * sq (delta v b) ≤ sq (delta v (delta v b)) := by
  let g := delta v b
  have hg : HasFiniteSupport g := finite_delta hb v
  have hs := finite_square (finite_shift hg v)
  have ht := finite_square hg
  calc
    2 * sq (delta v b) = ∑ᶠ x, (g (x + v) ^ 2 + g x ^ 2) := by
      rw [finsum_add_distrib hs ht, two_mul]
      exact congrArg (· + sq g) (sq_shift g v).symm
    _ ≤ sq (delta v (delta v b)) := by
      refine finsum_le_finsum (hs.fun_add ht) (finite_square (finite_delta hg v)) fun x => ?_
      have hprod : g (x + v) * g x ≤ 0 := by
        unfold g delta
        rcases hbin x with hx | hx <;> rcases hbin (x + v) with hy | hy <;>
          rcases hbin (x + v + v) with hz | hz <;> norm_num [hx, hy, hz]
      change g (x + v) ^ 2 + g x ^ 2 ≤ (g (x + v) - g x) ^ 2
      linarith only [hprod]

private lemma truncation (m : ℕ) :
    (min 1 (m : ℝ) = 0 ∨ min 1 (m : ℝ) = 1) ∧
    ((m : ℝ) - min 1 (m : ℝ)) ^ 2 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
  rcases eq_or_ne m 0 with rfl | hm
  · norm_num
  have h : 1 ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  rw [min_eq_left h]
  exact ⟨Or.inr rfl, by linarith⟩

theorem uncenter_estimate (n : G → ℕ) (u : G → ℝ) (hn : FS (countR n)) (hu : FS u) (v : G) :
    sq (delta v (countR n)) ≤ 2 * sq (delta v (centered n u)) + 2 * sq (delta v u) := by
  rw [← mul_add]
  refine sq_bound (finite_delta hn v) (finite_delta (finite_centered hn hu) v)
    (finite_delta hu v) fun x => ?_
  unfold delta centered
  linarith only [sq_nonneg (countR n (x + v) - countR n x - (u (x + v) - u x) / 8),
    sq_nonneg (u (x + v) - u x)]

/-- Transfer a lower bound on the energy of a difference from h to a nearby array g. -/
private lemma transfer {g h : G → ℝ} (hg : HasFiniteSupport g) (hh : HasFiniteSupport h)
    (v : G) (hlower : 2 * sq h ≤ sq (delta v h)) :
    sq g ≤ 2 * sq (delta v g) + 10 * sq (g - h) := by
  have he := hg.sub hh
  have h₁ := sq_bound hg hh he fun x => by
    simp only [Pi.sub_apply]
    linarith only [sq_nonneg (g x - 2 * h x)]
  have h₂ := sq_bound (finite_delta hh v) (finite_delta hg v) (finite_delta he v) fun x => by
    simp only [delta, Pi.sub_apply]
    linarith only [sq_nonneg (2 * (g (x + v) - g x) - (h (x + v) - h x))]
  linarith only [h₁, hlower, h₂, sq_delta_le he v]

private lemma sq_nonnegative (f : G → ℝ) : 0 ≤ sq f :=
  finsum_nonneg fun _ => sq_nonneg _

theorem binary_estimate (n : G → ℕ) (u : G → ℝ) (hn : FS (countR n)) (hu : FS u) (v : G) :
    sq (delta v (centered n u)) ≤ 10000 *
      (sq (delta v (delta v (centered n u))) + collisions n + sq (delta v u)) := by
  let b : G → ℝ := fun x => min 1 (countR n x)
  let d := countR n - b
  have hc : HasFiniteSupport (countR n) := hn
  have hb : HasFiniteSupport b := hc.fun_comp (g := min 1) (by norm_num)
  have hd : HasFiniteSupport d := hc.sub hb
  have hcoll : sq d ≤ collisions n :=
    finsum_le_finsum (finite_square hd) (hc.mul_left (fun x => countR n x - 1))
      fun x => (truncation (n x)).2
  have hf := finite_delta (finite_centered hn hu) v
  have hbinary := binary_delta hb (fun x => (truncation (n x)).1) v
  have hmain := transfer hf (finite_delta hb v) v hbinary
  have herr : sq (delta v (centered n u) - delta v b) ≤
      2 * (sq (delta v d) + sq (delta v u)) := by
    refine sq_bound (hf.sub (finite_delta hb v)) (finite_delta hd v)
      (finite_delta hu v) fun x => ?_
    have heq : (delta v (centered n u) - delta v b) x = delta v d x - delta v u x / 16 := by
      simp only [d, Pi.sub_apply, delta, centered]
      ring
    rw [heq]
    linarith only [sq_nonneg (delta v d x + delta v u x / 16), sq_nonneg (delta v u x)]
  have hsharp : sq (delta v (centered n u)) ≤
      2 * sq (delta v (delta v (centered n u))) + 80 * collisions n + 20 * sq (delta v u) := by
    linarith only [hmain, herr, sq_delta_le hd v, hcoll]
  linarith only [hsharp, sq_nonnegative (delta v (delta v (centered n u))),
    (sq_nonnegative d).trans hcoll, sq_nonnegative (delta v u)]

end HalfGrid
