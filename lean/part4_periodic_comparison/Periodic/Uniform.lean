-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

noncomputable section

namespace Periodic

open Filter

/-! ## Section 6. A uniform lower bound from the bin estimates -/

def binScale (c₀ : ℝ) (k : ℕ) : ℝ :=
  c₀ / (100 + (k : ℝ))

def failureFloor (c₀ : ℝ) (k : ℕ) : ℝ :=
  min (binScale c₀ k) (binScale c₀ k ^ 2 / 4)

def BinEstimate (c₀ : ℝ) (k : ℕ) (N d : ℝ) : Prop :=
  0 ≤ d ∧ ∃ m : Fin k → ℝ,
    c₀ * N ≤ 100 * N * d + (∑ i, m i) ∧
    ∀ i, 0 ≤ m i ∧ m i * (m i - 1) / 2 ≤ N ^ 2 * d

variable {c₀ : ℝ} {k : ℕ}

theorem failureFloor_pos (hc₀ : 0 < c₀) (k : ℕ) :
    0 < failureFloor c₀ k := by
  unfold failureFloor binScale
  positivity

/-- An explicit threshold and lower bound, valid also for zero bins. -/
theorem failureFloor_le {N d : ℝ} (hc₀ : 0 < c₀)
    (hN : 2 / binScale c₀ k ≤ N)
    (hb : BinEstimate c₀ k N d) :
    failureFloor c₀ k ≤ d := by
  obtain ⟨_, m, hcover, hm⟩ := hb
  let t := binScale c₀ k
  have ht : 0 < t := by
    dsimp [t, binScale]
    positivity
  have hscale : t * (100 + (k : ℝ)) = c₀ :=
    div_mul_cancel₀ c₀ (by positivity)
  have hN₀ : 0 < N := (show 0 < 2 / t by positivity).trans_le hN
  have hNt : 2 ≤ N * t := (div_le_iff₀ ht).mp hN
  refine le_of_not_gt fun hd => ?_
  obtain ⟨hd₁, hd₂⟩ := lt_min_iff.mp (show d < min t (t ^ 2 / 4) from hd)
  have hbin (i : Fin k) : m i ≤ N * t := by
    refine le_of_not_gt fun hi => ?_
    have hhalf : N * t / 2 ≤ m i - 1 := by
      linarith only [hNt, hi]
    have hprod := mul_le_mul hi.le hhalf (by positivity) (hm i).1
    apply not_le_of_gt (mul_lt_mul_of_pos_left hd₂ (sq_pos_of_pos hN₀))
    calc
      N ^ 2 * (t ^ 2 / 4) = N * t * (N * t / 2) / 2 := by ring
      _ ≤ m i * (m i - 1) / 2 :=
        div_le_div_of_nonneg_right hprod (by norm_num)
      _ ≤ N ^ 2 * d := (hm i).2
  refine lt_irrefl (c₀ * N) ?_
  calc
    c₀ * N ≤ 100 * N * d + ∑ i, m i := hcover
    _ < 100 * N * t + ∑ _i : Fin k, N * t :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hd₁ (by positivity))
        (Finset.sum_le_sum fun i _ => hbin i)
    _ = t * (100 + (k : ℝ)) * N := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ = c₀ * N := by rw [hscale]

section Limits

variable {ι : Type*} {l : Filter ι} {N d : ι → ℝ}

theorem eventually_failureFloor_le (hc₀ : 0 < c₀)
    (hN : Tendsto N l atTop)
    (hb : ∀ᶠ i in l, BinEstimate c₀ k (N i) (d i)) :
    ∀ᶠ i in l, failureFloor c₀ k ≤ d i := by
  filter_upwards [tendsto_atTop.mp hN (2 / binScale c₀ k), hb] with i hi hbi
  exact failureFloor_le hc₀ hi hbi

/-- The extended-real conclusion requires no upper bound on the data. -/
theorem failureFloor_le_liminf_ereal (hc₀ : 0 < c₀)
    (hN : Tendsto N l atTop)
    (hb : ∀ᶠ i in l, BinEstimate c₀ k (N i) (d i)) :
    (failureFloor c₀ k : EReal) ≤ Filter.liminf (fun i => (d i : EReal)) l := by
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_failureFloor_le hc₀ hN hb] with i hi
  exact EReal.coe_le_coe_iff.mpr hi

/-- Failure fractions are bounded above by one, ensuring a real liminf. -/
theorem failureFloor_le_liminf [l.NeBot] (hc₀ : 0 < c₀)
    (hN : Tendsto N l atTop)
    (hb : ∀ᶠ i in l, BinEstimate c₀ k (N i) (d i))
    (hd : ∀ᶠ i in l, d i ≤ 1) :
    failureFloor c₀ k ≤ Filter.liminf d l :=
  le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le l hd)
    (eventually_failureFloor_le hc₀ hN hb)

/-- The same positive constant works for every choice of ball centers
along which the populations tend to infinity. -/
theorem movingBall_liminf {X : Type*} [l.NeBot]
    {count : ι → X → ℕ} {frac : ι → X → ℝ}
    (hc₀ : 0 < c₀)
    (hb : ∀ᶠ i in l, ∀ x,
      BinEstimate c₀ k (count i x) (frac i x) ∧ frac i x ≤ 1) :
    0 < failureFloor c₀ k ∧
      ∀ center : ι → X,
        Tendsto (fun i => count i (center i)) l atTop →
        failureFloor c₀ k ≤ Filter.liminf (fun i => frac i (center i)) l := by
  refine ⟨failureFloor_pos hc₀ k, ?_⟩
  intro center hcount
  have hN : Tendsto (fun i => (count i (center i) : ℝ)) l atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hcount
  exact failureFloor_le_liminf hc₀ hN
    (hb.mono fun i hi => (hi (center i)).1)
    (hb.mono fun i hi => (hi (center i)).2)

end Limits

/-! ## Section 6. Arithmetic of the strip contradiction -/

namespace Strip

def η : ℝ := 1 / 1000000

/-- Distance to the nearest integer. -/
def residual (x : ℝ) : ℝ := ‖(x : UnitAddCircle)‖

theorem residual_sub (x y : ℝ) :
    residual (x - y) ≤ residual x + residual y :=
  norm_sub_le (x : UnitAddCircle) (y : UnitAddCircle)

theorem residual_shift (x y : ℝ) :
    residual x ≤ residual y + |x - y| := by
  have h : residual (x - y) ≤ |x - y| := by
    rw [residual, UnitAddCircle.norm_eq]
    simpa using round_le (x - y) 0
  exact (norm_le_norm_add_norm_sub' (x : UnitAddCircle) (y : UnitAddCircle)).trans
    (add_le_add le_rfl h)

theorem two_tests {x y : ℝ} (hx : residual x ≤ η) (hy : residual y ≤ η) :
    residual (x - y) ≤ 2 * η := by
  linarith only [residual_sub x y, hx, hy]

theorem four_tests {a b c d : ℝ}
    (ha : residual a ≤ η) (hb : residual b ≤ η)
    (hc : residual c ≤ η) (hd : residual d ≤ η) :
    residual ((a - b) - (c - d)) ≤ 4 * η := by
  linarith only [residual_sub (a - b) (c - d), two_tests ha hb, two_tests hc hd]

/-- Extend a successful affine test to its entire grid cube. -/
theorem cube_bound {l b x y : ℝ} (hl : 1 ≤ l)
    (hb : b ≤ 2 * (η / (4 * l)))
    (hxy : |x - y| ≤ 2 * l * b)
    (hy : residual y ≤ 4 * η) :
    residual x ≤ 5 * η := by
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hw : 2 * l * b ≤ η := by
    calc
      2 * l * b ≤ 2 * l * (2 * (η / (4 * l))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = η := by field_simp <;> ring
  linarith only [residual_shift x y, hy, hxy, hw]

/-- The population threshold `11/24` is strictly below the limiting density
`1/2`. Here `V` is the enlarged ball volume and `W` the occupied cube volume. -/
theorem coverage_lower {N V W : ℝ} (hV : 0 < V)
    (hN : 11 / 24 * V < N)
    (hcubes : 96 / 100 * N ≤ 55 / 100 * W) :
    4 / 5 < W / V := by
  rw [lt_div_iff₀ hV]
  linarith only [hN, hcubes]

/-- Convert the interval count, interval length and maximal perpendicular
section estimate into the strip volume bound. -/
theorem axis_bound {b R f : ℝ} {n : ℕ} (hb : 0 < b) (hR : 0 < R)
    (hn : (n : ℝ) ≤ 2 * b * R + 2)
    (haxis : f ≤ (n : ℝ) * (10 * η / b) * (8 / (3 * Real.pi * R))) :
    f ≤ 20 * η * (1 + 1 / (b * R)) := by
  have hη : 0 < η := by norm_num [η]
  have hsection : 8 / (3 * Real.pi * R) ≤ 1 / R := by
    rw [div_le_div_iff₀ (by positivity) hR]
    linarith only [hR, mul_lt_mul_of_pos_right Real.pi_gt_three hR]
  calc
    f ≤ (n : ℝ) * (10 * η / b) * (8 / (3 * Real.pi * R)) := haxis
    _ ≤ (2 * b * R + 2) * (10 * η / b) * (1 / R) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hn (by positivity))
        hsection (by positivity) (by positivity)
    _ = 20 * η * (1 + 1 / (b * R)) := by field_simp <;> ring

theorem wide_strip_bound {s : ℝ} (hs : 40 * η ≤ s) :
    20 * η * (1 + 1 / s) ≤ 50002 / 100000 := by
  calc
    20 * η * (1 + 1 / s) ≤ 20 * η * (1 + 1 / (40 * η)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (one_div_le_one_div_of_le (by norm_num [η]) hs))
        (by norm_num [η])
    _ = 50002 / 100000 := by norm_num [η]

/-- The parameter `s` is the product of the affine slope norm and the
enlarged ball radius. The conditional estimate also permits zero slope. -/
theorem small_of_coverage {s f : ℝ} (hfull : 4 / 5 < f)
    (hstrip : 40 * η ≤ s → f ≤ 20 * η * (1 + 1 / s)) :
    s < 40 * η := by
  refine lt_of_not_ge fun hs => ?_
  have hu := (hstrip hs).trans (wide_strip_bound hs)
  linarith only [hfull, hu]

/-- Here `q` is the witness squared distance, `z = L_z(p)` and `a` is
the affine difference evaluated at a successful test site. -/
theorem endpoint_bound {s q z a : ℝ}
    (hs : s < 40 * η) (ht : residual a ≤ 4 * η)
    (hz : residual z ≤ 2 * η)
    (hmove : |(q - z) - a| ≤ 2 * s) :
    residual q < 86 * η := by
  have hq : residual q ≤ residual z + residual (q - z) :=
    norm_le_norm_add_norm_sub' (q : UnitAddCircle) (z : UnitAddCircle)
  linarith only [hq, hz, residual_shift (q - z) a, hmove, ht, hs]

theorem strip_contradiction {s f q z a : ℝ}
    (hfull : 4 / 5 < f)
    (hstrip : 40 * η ≤ s → f ≤ 20 * η * (1 + 1 / s))
    (ht : residual a ≤ 4 * η)
    (hz : residual z ≤ 2 * η)
    (hmove : |(q - z) - a| ≤ 2 * s)
    (hbad : 1 / 10000 < residual q) :
    False := by
  have hq := endpoint_bound (small_of_coverage hfull hstrip) ht hz hmove
  exact (not_lt_of_ge hbad.le) (hq.trans (by norm_num [η]))

/-- At least one of the two cross distances used in `L_z(p)` fails. -/
theorem cross_failure {s f q u v a : ℝ}
    (hfull : 4 / 5 < f)
    (hstrip : 40 * η ≤ s → f ≤ 20 * η * (1 + 1 / s))
    (ht : residual a ≤ 4 * η)
    (hmove : |(q - (u - v)) - a| ≤ 2 * s)
    (hbad : 1 / 10000 < residual q) :
    η < residual u ∨ η < residual v := by
  by_contra! h
  exact strip_contradiction hfull hstrip ht (two_tests h.1 h.2) hmove hbad

end Strip

end Periodic

end
