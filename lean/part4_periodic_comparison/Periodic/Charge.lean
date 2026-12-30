-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Periodic.Rows

@[expose] public section

noncomputable section

namespace Periodic

variable {G : Type*} [Fintype G] {k m M : ℕ} {V V₀ f C U : ℝ}

/-- Occupations of the retained sublist on the finite lattice quotient.
`M` counts all occurrences in the original period cell. -/
structure QuotientCounts (n : G → ℕ) (M : ℕ) (V f C : ℝ) : Prop where
  card : (Fintype.card G : ℝ) = 2 * (M : ℝ) / V
  total : (∑ x, (n x : ℝ)) = f * M
  same : (∑ x, (n x : ℝ) * ((n x : ℝ) - 1)) ≤ C * M

private theorem occupancy_bound (b : G → ℕ) :
    2 * ((∑ x, (b x : ℝ)) - Fintype.card G) ≤
      ∑ x, (b x : ℝ) * ((b x : ℝ) - 1) := by
  calc
    _ = ∑ x, 2 * ((b x : ℝ) - 1) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : 2 ≤ b x
      · have h : (2 : ℝ) ≤ b x := by exact_mod_cast hx
        exact mul_le_mul_of_nonneg_right h (by linarith only [h])
      · have h : b x = 0 ∨ b x = 1 := by omega
        rcases h with h | h <;> norm_num [h]

variable {n : G → ℕ}

private theorem QuotientCounts.population_pos [Nonempty G]
    (h : QuotientCounts n M V f C) : 0 < (M : ℝ) := by
  have hp : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hM => ?_)
  rw [h.card, hM] at hp
  simp at hp

/-- The collision inequality of §4, including repeated positions. -/
theorem QuotientCounts.collision [Nonempty G]
    (h : QuotientCounts n M V f C) :
    2 * (f - 2 / V) ≤ C := by
  have hb := (occupancy_bound n).trans h.same
  rw [h.total, h.card] at hb
  refine le_of_mul_le_mul_right ?_ h.population_pos
  convert hb using 1 <;> ring

theorem QuotientCounts.covolume_lt_sqrt_five [Nonempty G]
    (h : QuotientCounts n M V f C)
    (hU : 0 ≤ U) (hcharge : 9 * C + 2 * U ≤ 1.8)
    (hf : 0.995 ≤ f) :
    V < Real.sqrt 5 :=
  covolume_lt_sqrt_five_of_collision hU hcharge hf h.collision

/-- Split the ordered pairs in a clique according to whether their
vertex indices agree. -/
private theorem split_clique_pairs (a : Fin k → ℝ) :
    (∑ i, a i) * ((∑ i, a i) - 1) =
      (∑ i, a i * (a i - 1)) +
        ∑ i, ∑ j ∈ Finset.univ.erase i, a i * a j := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ← Finset.add_sum_erase _ a (Finset.mem_univ i)]
  ring

variable [AddCommGroup G]

/-- Ordered pairs at distinct vertices, summed over all translates.
Vertices remain indexed even when their images in the quotient coincide. -/
def cliquePairs (n : G → ℕ) (v : Fin k → G) : ℝ :=
  ∑ x : G, ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
    (n (x + v i) : ℝ) * (n (x + v j) : ℝ)

private theorem sum_clique_translates (v : Fin k → G) (g : G → ℝ) :
    (∑ x : G, ∑ i, g (x + v i)) = (k : ℝ) * ∑ x, g x := by
  rw [Finset.sum_comm]
  have ht (i : Fin k) : (∑ x, g (x + v i)) = ∑ x, g x :=
    Fintype.sum_equiv (Equiv.addRight (v i)) _ _ fun _ => rfl
  simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Apply the integer occupancy inequality to the total population
of each translated clique. Each vertex contributes one full copy
of the same-position pair count. -/
theorem clique_occupancy (n : G → ℕ) (v : Fin k → G) :
    2 * ((k : ℝ) * (∑ x, (n x : ℝ)) - Fintype.card G) ≤
      (k : ℝ) * (∑ x, (n x : ℝ) * ((n x : ℝ) - 1)) +
        cliquePairs n v := by
  have hb := occupancy_bound (fun x : G => ∑ i, n (x + v i))
  simp only [Nat.cast_sum, split_clique_pairs, Finset.sum_add_distrib] at hb
  rw [sum_clique_translates v (fun y => (n y : ℝ)),
    sum_clique_translates v (fun y => (n y : ℝ) * ((n y : ℝ) - 1))] at hb
  exact hb

/-- The translated simplex count before replacing the actual covolume
by the lower bound in the AK table. -/
theorem QuotientCounts.clique_bound (h : QuotientCounts n M V f C)
    (v : Fin m → Fin k → G)
    (hunit : (∑ a, cliquePairs n (v a)) ≤ (M : ℝ) * U) :
    2 * (m : ℝ) * ((k : ℝ) * f - 2 / V) ≤
      (m : ℝ) * k * C + U := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    fun a _ => clique_occupancy n (v a)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, h.total, h.card] at hs
  have hb := hs.trans (add_le_add
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h.same (Nat.cast_nonneg k))
      (Nat.cast_nonneg m)) hunit)
  refine le_of_mul_le_mul_right ?_ h.population_pos
  convert hb using 1 <;> ring

/-- The simplex inequality of §4 for every row of the AK table. -/
theorem AKRow.count_of_quotient (row : AKRow k m V₀)
    (h : QuotientCounts n M V f C) (hV : V₀ ≤ V)
    (v : Fin m → Fin k → G)
    (hunit : (∑ a, cliquePairs n (v a)) ≤ (M : ℝ) * U) :
    2 * (m : ℝ) * ((k : ℝ) * f - 2 / V₀) ≤
      (m : ℝ) * k * C + U := by
  have hpos : 0 < V₀ := by cases row <;> positivity
  have hdiv : 2 / V ≤ 2 / V₀ :=
    div_le_div_of_nonneg_left (by norm_num) hpos hV
  refine le_trans ?_ (h.clique_bound v hunit)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hdiv _) (by positivity)

/-- The charge bound excludes every AK row admitting the stated
ordered unit-contact count on the quotient. -/
theorem AKRow.excluded_of_quotient (row : AKRow k m V₀)
    (h : QuotientCounts n M V f C) (hV : V₀ ≤ V)
    (v : Fin m → Fin k → G)
    (hunit : (∑ a, cliquePairs n (v a)) ≤ (M : ℝ) * U)
    (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hcharge : 9 * C + 2 * U ≤ 1.8)
    (hf : 0.995 ≤ f) :
    False :=
  row.excluded hC hU hcharge hf (row.count_of_quotient h hV v hunit)

end Periodic

end
