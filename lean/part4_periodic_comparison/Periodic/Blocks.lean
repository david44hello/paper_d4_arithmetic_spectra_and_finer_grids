-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

public import Mathlib

@[expose] public section
noncomputable section
namespace Periodic

open Finset

open scoped Classical in
/-- Section 3. Each excess occurrence in a sublist accounts for at least
two ordered collisions in the full list. -/
theorem two_mul_excess_le_collisions {ι G : Type*} [Fintype ι] [DecidableEq G]
    (x : ι → G) (T : Finset ι) :
    2 * (T.card - (T.image x).card) ≤
      ((univ ×ˢ univ : Finset (ι × ι)).filter
        (fun p => p.1 ≠ p.2 ∧ x p.1 = x p.2)).card := by
  let C (s : Finset ι) :=
    (s ×ˢ s).filter (fun p => p.1 ≠ p.2 ∧ x p.1 = x p.2)
  have monoC : Monotone C := by
    intro s t h p hp
    simp only [C, mem_filter, mem_product] at hp ⊢
    exact ⟨⟨h hp.1.1, h hp.1.2⟩, hp.2⟩
  refine le_trans ?_ (card_le_card (monoC (subset_univ T)))
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : C s ⊆ C (insert a s) := monoC (subset_insert _ _)
    rw [card_insert_of_notMem ha, image_insert]
    by_cases hx : x a ∈ s.image x
    · rw [insert_eq_of_mem hx]
      obtain ⟨b, hb, hba⟩ := mem_image.mp hx
      have hab : a ≠ b := by
        rintro rfl
        exact ha hb
      have hsub : insert (a, b) (insert (b, a) (C s)) ⊆ C (insert a s) := by
        intro p hp
        simp only [mem_insert] at hp
        rcases hp with rfl | rfl | hp
        · simp [C, hb, hab, hba]
        · simp [C, hb, hab.symm, hba]
        · exact hs hp
      have h₁ : (a, b) ∉ insert (b, a) (C s) := by simp [C, ha, hab]
      have h₂ : (b, a) ∉ C s := by simp [C, ha]
      have h := card_le_card hsub
      rw [card_insert_of_notMem h₁, card_insert_of_notMem h₂] at h
      omega
    · rw [card_insert_of_notMem hx]
      have h := card_le_card hs
      omega

variable {m k : ℕ}

private theorem pairs_in_sum (w : Fin k → ℕ) :
    (∑ i, w i) * ((∑ i, w i) - 1) =
      (∑ i, w i * (w i - 1)) +
        ∑ i, ∑ j, if i ≠ j then w i * w j else 0 := by
  have sqn (b : ℕ) : b * b = b * (b - 1) + b := by
    cases b with
    | zero => rfl
    | succ b => rw [Nat.succ_sub_one, Nat.mul_succ]
  have h : (∑ i, w i) * (∑ i, w i) =
      (∑ i, w i * w i) +
        ∑ i, ∑ j, if i ≠ j then w i * w j else 0 := by
    rw [sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hd : w i * w i = ∑ j, if i = j then w i * w j else 0 := by
      simp
    rw [hd, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i = j <;> simp [hij]
  simp only [sqn, sum_add_distrib] at h
  omega

private theorem two_mul_le_pairs_add_two (b : ℕ) :
    2 * b ≤ b * (b - 1) + 2 := by
  by_cases hb : 2 ≤ b
  · have := Nat.mul_le_mul_right (b - 1) hb
    omega
  · omega

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Total occupation of the translate by `t` of a single simplex. -/
def simplexLoad (n : G → ℕ) (w : Fin k → G) (t : G) : ℕ :=
  ∑ i, n (t + w i)

/-- Each vertex visits each group element exactly once over all shifts. -/
theorem sum_simplexLoad (n : G → ℕ) (w : Fin k → G) :
    (∑ t, simplexLoad n w t) = k * ∑ x, n x := by
  unfold simplexLoad
  rw [sum_comm]
  calc
    _ = ∑ _i : Fin k, ∑ x, n x :=
      sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.addRight (w i)) n
    _ = _ := by simp [nsmul_eq_mul]

theorem simplexLoad_pairs_lower (n : G → ℕ) (w : Fin k → G) :
    2 * (k * (∑ x, n x) - Fintype.card G) ≤
      ∑ t, simplexLoad n w t * (simplexLoad n w t - 1) := by
  have h := sum_le_sum (s := (univ : Finset G))
    fun t _ => two_mul_le_pairs_add_two (simplexLoad n w t)
  rw [← mul_sum, sum_simplexLoad, sum_add_distrib] at h
  simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at h
  omega

/-- Section 4. Exact double count over all simplices and all shifts.
Pairs at one vertex contribute `m*k` copies of the collision count.
Each ordered edge contributes the full pair sum at its displacement. -/
theorem simplex_double_count (n : G → ℕ) (v : Fin m → Fin k → G) :
    (∑ a, ∑ t, simplexLoad n (v a) t * (simplexLoad n (v a) t - 1)) =
      m * k * (∑ x, n x * (n x - 1)) +
        ∑ e ∈ simplexEdges m k, ∑ x, n x * n (x + simplexDiff v e) := by
  have diag (a : Fin m) :
      (∑ t : G, ∑ i, n (t + v a i) * (n (t + v a i) - 1)) =
        k * ∑ x, n x * (n x - 1) :=
    sum_simplexLoad (fun x => n x * (n x - 1)) (v a)
  simp only [simplexLoad, pairs_in_sum, sum_add_distrib]
  refine congrArg₂ Nat.add ?_ ?_
  · simp only [diag, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id, mul_assoc]
  · simp only [simplexEdges, sum_filter, Fintype.sum_prod_type, simplexDiff]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [ite_eq_left hij]
      refine Fintype.sum_equiv (Equiv.addRight (v a i)) _ _ fun t => ?_
      change n (t + v a i) * n (t + v a j) =
        n (t + v a i) * n (t + v a i + (v a j - v a i))
      rw [show t + v a i + (v a j - v a i) = t + v a j by abel]

variable [DecidableEq G]

/-- Ordered pairs of occurrences at distinct sites with displacement in `U`. -/
def orderedUnitPairs (n : G → ℕ) (U : Finset G) : ℕ :=
  ∑ x : G, ∑ y ∈ univ.filter (fun y => x ≠ y ∧ y - x ∈ U), n x * n y

/-- Grouping the ordered unit pairs by their displacement. -/
theorem orderedUnitPairs_eq (n : G → ℕ) (U : Finset G) (h0 : 0 ∉ U) :
    orderedUnitPairs n U = ∑ d ∈ U, ∑ x, n x * n (x + d) := by
  unfold orderedUnitPairs
  symm
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  refine sum_bij (fun d _ => x + d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    have hd' : x + d - x ∈ U := by rwa [add_sub_cancel_left]
    refine mem_filter.mpr ⟨mem_univ _, ?_, hd'⟩
    intro he
    rw [← he, sub_self] at hd'
    exact h0 hd'
  · exact fun _ _ _ _ he => add_left_cancel he
  · intro y hy
    exact ⟨y - x, (mem_filter.mp hy).2.2, by abel⟩

/-- Section 4. All ordered vertex differences are nonzero unit displacements,
and distinct ordered edges across the entire family have distinct differences.
Consequently each ordered unit pair contributes at most once. -/
theorem simplex_pair_bound (n : G → ℕ) (v : Fin m → Fin k → G)
    (U : Finset G) (h0 : 0 ∉ U)
    (hunit : ∀ a i j, i ≠ j → v a j - v a i ∈ U)
    (hdistinct : Set.InjOn (simplexDiff v)
      (simplexEdges m k : Set (Fin m × Fin k × Fin k))) :
    2 * m * (k * (∑ x, n x) - Fintype.card G) ≤
      m * k * (∑ x, n x * (n x - 1)) + orderedUnitPairs n U := by
  have hsub : (simplexEdges m k).image (simplexDiff v) ⊆ U := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := mem_image.mp hd
    exact hunit e.1 e.2.1 e.2.2 (mem_filter.mp he).2
  have hedge :
      (∑ d ∈ (simplexEdges m k).image (simplexDiff v),
        ∑ x, n x * n (x + d)) ≤ orderedUnitPairs n U := by
    rw [orderedUnitPairs_eq n U h0]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  rw [sum_image hdistinct] at hedge
  calc
    _ = ∑ _a : Fin m, 2 * (k * (∑ x, n x) - Fintype.card G) := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
      ring
    _ ≤ ∑ a, ∑ t, simplexLoad n (v a) t * (simplexLoad n (v a) t - 1) :=
      sum_le_sum fun a _ => simplexLoad_pairs_lower n (v a)
    _ ≤ _ := by
      rw [simplex_double_count]
      exact Nat.add_le_add le_rfl hedge

end Periodic

end
