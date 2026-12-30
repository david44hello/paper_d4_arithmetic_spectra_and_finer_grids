-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
@[expose] public section

namespace HalfGrid
noncomputable section

variable {Ω S H : Finset G} {n : G → ℕ}

/-- Number of coordinate steps, regarded as a real number. -/
def coordLength (v : G) : ℝ := ∑ i, |(v i : ℝ)|

theorem coordLength_nonneg (v : G) : 0 ≤ coordLength v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

namespace PairBound

theorem abs_count_le_sq (a b : ℕ) : |(a : ℝ) - b| ≤ ((a : ℝ) - b)^2 := by
  rcases lt_trichotomy a b with h | h | h
  · have h' : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    nlinarith
  · simp [h]
  · have h' : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    nlinarith

theorem mass_cast (H : Finset G) (n : G → ℕ) (d : G) :
    mass H n d = ((∑ h ∈ H, n (d + d + h) : ℕ) : ℝ) := by
  simp [mass, countR]

theorem collisions_nonneg (n : G → ℕ) : 0 ≤ collisions n := by
  apply finsum_nonneg
  intro x
  by_cases h : n x = 0
  · simp [h]
  exact mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))

theorem root_nonneg (n : G → ℕ) (r : G) :
    0 ≤ sq (delta (r+r) (countR n)) :=
  finsum_nonneg fun _ => sq_nonneg _

theorem mass_sq_le (Ω S H : Finset G) (n : G → ℕ) :
    ∑ d ∈ Ω, (mass H n d - 1)^2 ≤ defect Ω S H n := by
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (collisions_nonneg n))
    (Finset.sum_nonneg fun r _ => root_nonneg n r)

theorem root_sum_le (Ω S H : Finset G) (n : G → ℕ) :
    ∑ r ∈ S, sq (delta (r+r) (countR n)) ≤ defect Ω S H n :=
  le_add_of_nonneg_left (add_nonneg (collisions_nonneg n)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem root_le (Ω H : Finset G) (n : G → ℕ) {r : G} (hr : r ∈ S) :
    sq (delta (r+r) (countR n)) ≤ defect Ω S H n :=
  (Finset.single_le_sum (f := fun t => sq (delta (t+t) (countR n)))
    (fun t _ => root_nonneg n t) hr).trans (root_sum_le Ω S H n)

theorem defect_nonneg (Ω S H : Finset G) (n : G → ℕ) : 0 ≤ defect Ω S H n :=
  (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (mass_sq_le Ω S H n)

end PairBound

open PairBound

/-- Ordered distinct occurrences in the same cell, summed over the window. -/
theorem same_cell_bound (Ω S H : Finset G) (n : G → ℕ) :
    ∑ d ∈ Ω, mass H n d * (mass H n d - 1) ≤ 2 * defect Ω S H n := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_sq_le Ω S H n) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  rw [mass_cast]
  generalize (∑ h ∈ H, n (d + d + h)) = k
  have h := abs_count_le_sq k 1
  rw [Nat.cast_one] at h
  linarith [(le_abs_self _).trans h]

namespace PairBound

theorem sum_translate (D : Finset G) (u : G) (f : G → ℝ) :
    ∑ d ∈ D.image (· + u), f d = ∑ d ∈ D, f (d + u) :=
  Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)

/-- A bound on all finite subsums can be added along a path even when the
intermediate points leave the initial set. -/
theorem telescope (c : G → G → ℝ) (cz : ∀ d, c d d = 0)
    (cs : ∀ d e, c d e = c e d) (ct : ∀ d e f, c d f ≤ c d e + c e f)
    (B : ℝ) (step : ∀ (i : Fin 4) (D : Finset G), ∑ d ∈ D, c d (d + Pi.single i 1) ≤ B)
    (v : G) (D : Finset G) :
    ∑ d ∈ D, c d (d + v) ≤ coordLength v * B := by
  let P (u : G) (b : ℝ) := ∀ A : Finset G, ∑ d ∈ A, c d (d + u) ≤ b
  have zero : P 0 0 := by intro A; simp [cz]
  have add {u w : G} {a b : ℝ} (hu : P u a) (hw : P w b) : P (u+w) (a+b) := by
    intro A
    have h := hw (A.image (· + u))
    rw [sum_translate] at h
    refine le_trans ?_ (add_le_add (hu A) h)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d _
    rw [← add_assoc]
    exact ct _ _ _
  have neg {u : G} {a : ℝ} (hu : P u a) : P (-u) a := by
    intro A
    have h := hu (A.image (· + -u))
    rw [sum_translate] at h
    refine le_trans (le_of_eq ?_) h
    apply Finset.sum_congr rfl
    intro d _
    rw [neg_add_cancel_right, cs]
  have positive (i : Fin 4) (k : ℕ) : P (Pi.single i (k : ℤ)) ((k : ℝ) * B) := by
    induction k with
    | zero => simpa using zero
    | succ k ih =>
      rw [Nat.cast_succ, Nat.cast_succ, Pi.single_add, add_mul, one_mul]
      exact add ih (step i)
  have along (i : Fin 4) (z : ℤ) : P (Pi.single i z) (|(z : ℝ)| * B) := by
    obtain ⟨k, rfl | rfl⟩ := z.eq_nat_or_neg
    · simpa using positive i k
    · simpa [Pi.single_neg] using neg (positive i k)
  have sum (s : Finset (Fin 4)) :
      P (∑ i ∈ s, Pi.single i (v i)) (∑ i ∈ s, |(v i : ℝ)| * B) := by
    induction s using Finset.induction_on with
    | empty => simpa using zero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact add (along i (v i)) ih
  simpa only [Finset.univ_sum_single, ← Finset.sum_mul, coordLength] using sum Finset.univ D

theorem site_inj (D : Finset G) {H : Finset G} (hH : Reps H) :
    Set.InjOn (fun p : G × G => p.1 + p.1 + p.2) ↑(D ×ˢ H) := by
  rintro ⟨d,h⟩ hd ⟨e,k⟩ he heq
  change d + d + h = e + e + k at heq
  have hk : h = k :=
    (hH (d+d+h)).unique
      ⟨(Finset.mem_product.mp hd).2, d, add_comm _ _⟩
      ⟨(Finset.mem_product.mp he).2, e, heq.trans (add_comm _ _)⟩
  subst k
  have hde := add_right_cancel heq
  have de : d = e := by
    ext i
    have hi := congrFun hde i
    simp only [Pi.add_apply] at hi
    omega
  rw [de]

theorem sum_delta_sq_le (A : Finset G) (r : G) {f : G → ℝ} (hf : FS f) :
    ∑ x ∈ A, (delta r f x)^2 ≤ sq (delta r f) := by
  have hf' : Function.HasFiniteSupport f := hf
  have hr : Function.HasFiniteSupport (fun x => f (x+r)) :=
    hf'.fun_comp_of_injective (Equiv.addRight r).injective
  have ht : Function.HasFiniteSupport (fun x => (delta r f x)^2) :=
    (hr.fun_sub hf').fun_comp (g := fun t => t^2) (by norm_num)
  unfold sq
  rw [finsum_eq_sum_of_support_toFinset_subset _ ht
    (show Set.Finite.toFinset ht ⊆ A ∪ Set.Finite.toFinset ht from Finset.subset_union_right)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => sq_nonneg _

end PairBound

/-- Total absolute change of the occupation entries in two cells. -/
def cellChange (H : Finset G) (n : G → ℕ) (d e : G) : ℝ :=
  ∑ h ∈ H, |countR n (e+e+h) - countR n (d+d+h)|

namespace PairBound

theorem change_nonneg (H : Finset G) (n : G → ℕ) (d e : G) :
    0 ≤ cellChange H n d e :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem change_step (hH : Reps H) (hn : FS (countR n)) (r : G) (D : Finset G) :
    ∑ d ∈ D, cellChange H n d (d+r) ≤ sq (delta (r+r) (countR n)) := by
  let A := (D ×ˢ H).image (fun p : G × G => p.1 + p.1 + p.2)
  refine le_trans ?_ (sum_delta_sq_le A (r+r) hn)
  unfold A
  rw [Finset.sum_image (site_inj D hH), Finset.sum_product]
  apply Finset.sum_le_sum
  intro d _
  apply Finset.sum_le_sum
  intro h _
  change |countR n (d+r+(d+r)+h) - countR n (d+d+h)| ≤
    (countR n (d+d+h+(r+r)) - countR n (d+d+h))^2
  rw [show d+r+(d+r)+h = d+d+h+(r+r) by abel]
  exact abs_count_le_sq _ _

end PairBound

/-- Integer changes along a path of root steps, counted once per site. -/
theorem cellChange_bound (Ω : Finset G) (hS : BasisRoots S) (hH : Reps H)
    (hn : FS (countR n)) (v : G) (D : Finset G) :
    ∑ d ∈ D, cellChange H n d (d+v) ≤ coordLength v * defect Ω S H n := by
  apply telescope (cellChange H n)
  · intro d
    simp [cellChange]
  · intro d e
    exact Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _
  · intro d e f
    unfold cellChange
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro h _
    exact (abs_sub_le _ (countR n (e+e+h)) _).trans_eq (add_comm _ _)
  · intro i A
    exact (change_step hH hn _ A).trans (root_le Ω H n (hS i))

/-- In a cell of mass one there is one occupied representative, of count one. -/
theorem single_cell {d : G} (hd : mass H n d = 1) :
    ∃ h : H, n (d+d+h) = 1 ∧ ∀ k : H, k ≠ h → n (d+d+k) = 0 := by
  rw [mass_cast] at hd
  have hs : ∑ h ∈ H, n (d+d+h) = 1 := by exact_mod_cast hd
  obtain ⟨h, hh, hp⟩ : ∃ h ∈ H, n (d+d+h) ≠ 0 := by
    by_contra! hall
    rw [Finset.sum_eq_zero hall] at hs
    contradiction
  rw [← Finset.add_sum_erase _ _ hh] at hs
  refine ⟨⟨h, hh⟩, show n (d+d+h) = 1 by omega, ?_⟩
  have hz : ∑ k ∈ H.erase h, n (d+d+k) = 0 := by omega
  intro k hk
  apply (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz
  exact Finset.mem_erase.mpr ⟨fun he => hk (Subtype.ext he), k.property⟩

/-- Both cells are single and their occupied representatives agree. -/
def Matching (H : Finset G) (n : G → ℕ) (d e : G) : Prop :=
  mass H n d = 1 ∧ mass H n e = 1 ∧
    ∃ h : H, n (d+d+h) = 1 ∧ n (e+e+h) = 1

/-- Initial cells of nonmatching pairs with both endpoints in the window. -/
def badPairs (Ω H : Finset G) (n : G → ℕ) (v : G) : Finset G := by
  classical
  exact Ω.filter fun d => d+v ∈ Ω ∧ ¬Matching H n d (d+v)

@[simp] theorem mem_badPairs {d v : G} :
    d ∈ badPairs Ω H n v ↔ d ∈ Ω ∧ d+v ∈ Ω ∧ ¬Matching H n d (d+v) := by
  classical
  exact Finset.mem_filter

namespace PairBound

theorem nonsingle {d : G} (hd : mass H n d ≠ 1) :
    1 + mass H n d ≤ 3 * (mass H n d - 1)^2 ∧
    1 + (mass H n d)^2 ≤ 5 * (mass H n d - 1)^2 := by
  rw [mass_cast] at hd ⊢
  generalize (∑ h ∈ H, n (d+d+h)) = k at hd ⊢
  have hk : k ≠ 1 := by exact_mod_cast hd
  by_cases hz : k = 0
  · norm_num [hz]
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  constructor <;> nlinarith [sq_nonneg ((k:ℝ) - 2)]

theorem pair_pointwise {d e : G} (h : ¬Matching H n d e) :
    1 + mass H n d * mass H n e ≤
      3 * (mass H n d - 1)^2 + 3 * (mass H n e - 1)^2 + 2 * cellChange H n d e := by
  have h0 := change_nonneg H n d e
  by_cases hd : mass H n d = 1
  · by_cases he : mass H n e = 1
    · obtain ⟨a, ha, _⟩ := single_cell hd
      obtain ⟨b, hb, hz⟩ := single_cell he
      have hab : a ≠ b := by
        rintro rfl
        exact h ⟨hd, he, a, ha, hb⟩
      have h1 : 1 ≤ cellChange H n d e := by
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun k => |countR n (e+e+k) - countR n (d+d+k)|)
          (fun _ _ => abs_nonneg _) a.property)
        simp [countR, ha, hz a hab]
      rw [hd, he]
      linarith
    · rw [hd]
      linarith [(nonsingle he).1]
  · by_cases he : mass H n e = 1
    · rw [he]
      linarith [(nonsingle hd).1]
    · nlinarith [(nonsingle hd).2, (nonsingle he).2,
        sq_nonneg (mass H n d - mass H n e), sq_nonneg (mass H n d - 1),
        sq_nonneg (mass H n e - 1)]

end PairBound

/-- The quadratic weight of the nonsingle cells is controlled by their mass errors. -/
theorem nonsingle_bound (Ω S H : Finset G) (n : G → ℕ) :
    (∑ d ∈ Ω with mass H n d ≠ 1, (1 + (mass H n d)^2)) ≤ 5 * defect Ω S H n := by
  refine le_trans (Finset.sum_le_sum fun _ hd => (nonsingle (Finset.mem_filter.mp hd).2).2) ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine le_trans ?_ (mass_sq_le Ω S H n)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => sq_nonneg _

/-- Weighted nonmatching pairs. For each endpoint the sum of squared mass errors is
bounded by the defect. For the remaining term telescope over the whole lattice. -/
theorem pair_bound (Ω : Finset G) (hS : BasisRoots S) (hH : Reps H)
    (hn : FS (countR n)) (v : G) :
    ∑ d ∈ badPairs Ω H n v, (1 + mass H n d * mass H n (d+v)) ≤
      6 * (1 + coordLength v) * defect Ω S H n := by
  let D := badPairs Ω H n v
  have bound (A : Finset G) (ha : A ⊆ Ω) :
      ∑ d ∈ A, (mass H n d - 1)^2 ≤ defect Ω S H n :=
    (Finset.sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => sq_nonneg _)).trans
      (mass_sq_le Ω S H n)
  have h₁ := bound D fun _ hd => (mem_badPairs.mp hd).1
  have h₂ := bound (D.image (· + v)) (by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    exact (mem_badPairs.mp hd).2.1)
  rw [sum_translate] at h₂
  refine le_trans (Finset.sum_le_sum fun d hd => pair_pointwise (mem_badPairs.mp hd).2.2) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hv := cellChange_bound Ω hS hH hn v D
  have h0 := mul_nonneg (coordLength_nonneg v) (defect_nonneg Ω S H n)
  linarith

/-- Extend the label of a single cell by zero on nonsingle cells and off the window. -/
def rawLabel (Ω H : Finset G) (n : G → ℕ) (label : H → E) (d : G) : E :=
  if d ∈ Ω ∧ mass H n d = 1 then ∑ h : H, countR n (d+d+h) • label h else 0

variable {label : H → E} {d e : G}

theorem rawLabel_eq (label : H → E) (hd : d ∈ Ω) (hm : mass H n d = 1)
    {h : H} (hh : n (d+d+h) = 1) :
    rawLabel Ω H n label d = label h := by
  obtain ⟨a, _, ha⟩ := single_cell hm
  have he : h = a := by
    by_contra hne
    exact one_ne_zero (hh.symm.trans (ha h hne))
  subst a
  rw [rawLabel, ite_eq_left ⟨hd, hm⟩, Finset.sum_eq_single h]
  · simp [countR, hh]
  · intro k _ hk
    simp [countR, ha k hk]
  · simp

theorem Matching.rawLabel_eq (hm : Matching H n d e) (label : H → E)
    (hd : d ∈ Ω) (he : e ∈ Ω) :
    rawLabel Ω H n label d = rawLabel Ω H n label e := by
  obtain ⟨h₁, h₂, a, ha, hb⟩ := hm
  rw [HalfGrid.rawLabel_eq label hd h₁ ha, HalfGrid.rawLabel_eq label he h₂ hb]

theorem rawLabel_zero_of_notMem (n : G → ℕ) (label : H → E) (hd : d ∉ Ω) :
    rawLabel Ω H n label d = 0 := by simp [rawLabel, hd]

theorem rawLabel_zero_of_nonsingle (Ω : Finset G) (label : H → E) (hm : mass H n d ≠ 1) :
    rawLabel Ω H n label d = 0 := by simp [rawLabel, hm]

theorem rawLabel_finite (Ω : Finset G) (n : G → ℕ) (label : H → E) :
    Function.HasFiniteSupport (rawLabel Ω H n label) := by
  apply Ω.finite_toSet.subset
  intro d hd
  by_contra h
  exact hd (rawLabel_zero_of_notMem n label h)

theorem norm_rawLabel_le (Ω : Finset G) (n : G → ℕ) (hl : ∀ h, ‖label h‖ ≤ 1) (d : G) :
    ‖rawLabel Ω H n label d‖ ≤ 1 := by
  by_cases hd : d ∈ Ω ∧ mass H n d = 1
  · obtain ⟨h, hh, _⟩ := single_cell hd.2
    rw [rawLabel_eq label hd.1 hd.2 hh]
    exact hl h
  simp [rawLabel, hd]

namespace PairBound

theorem mass_gap (hm : mass H n d ≠ 1) : 1 ≤ |mass H n d - 1| := by
  rw [mass_cast] at hm ⊢
  generalize (∑ h ∈ H, n (d+d+h)) = k at hm ⊢
  have hk : k ≠ 1 := by exact_mod_cast hm
  by_cases hz : k = 0
  · norm_num [hz]
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  exact le_trans (by linarith) (le_abs_self _)

/-- On the window the label map is nonexpansive for the sum of absolute changes
of cell entries. If only one cell is single, the integer mass gap pays for its label. -/
theorem rawLabel_inside (hl : ∀ h, ‖label h‖ ≤ 1) (hd : d ∈ Ω) (he : e ∈ Ω) :
    ‖rawLabel Ω H n label e - rawLabel Ω H n label d‖ ≤ cellChange H n d e := by
  have hmass : |mass H n e - mass H n d| ≤ cellChange H n d e := by
    unfold mass cellChange
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  by_cases h₁ : mass H n d = 1
  · by_cases h₂ : mass H n e = 1
    · rw [rawLabel, rawLabel, ite_eq_left ⟨he, h₂⟩, ite_eq_left ⟨hd, h₁⟩,
        ← Finset.sum_sub_distrib]
      refine le_trans (norm_sum_le _ _) ?_
      unfold cellChange
      rw [← Finset.sum_attach H]
      apply Finset.sum_le_sum
      intro h _
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hl h)
    · rw [rawLabel_zero_of_nonsingle Ω label h₂, zero_sub, norm_neg]
      rw [h₁] at hmass
      exact (norm_rawLabel_le Ω n hl d).trans ((mass_gap h₂).trans hmass)
  · rw [rawLabel_zero_of_nonsingle Ω label h₁, sub_zero]
    by_cases h₂ : mass H n e = 1
    · rw [h₂, abs_sub_comm] at hmass
      exact (norm_rawLabel_le Ω n hl e).trans ((mass_gap h₁).trans hmass)
    rw [rawLabel_zero_of_nonsingle Ω label h₂, norm_zero]
    exact change_nonneg _ _ _ _

end PairBound

/-- Number of edges crossing the window in a fixed direction. The two terms
count exits from the two ends of the edge, respectively. -/
def edgeBoundary (Ω : Finset G) (v : G) : ℝ :=
  ((Ω.filter fun d => d+v ∉ Ω).card : ℝ) + ((Ω.filter fun d => d+(-v) ∉ Ω).card : ℝ)

/-- Total number of boundary edges in the four coordinate directions. -/
def coordBoundary (Ω : Finset G) : ℝ :=
  ∑ i : Fin 4, edgeBoundary Ω (Pi.single i 1)

theorem edgeBoundary_nonneg (Ω : Finset G) (v : G) : 0 ≤ edgeBoundary Ω v :=
  add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem coordBoundary_nonneg (Ω : Finset G) : 0 ≤ coordBoundary Ω :=
  Finset.sum_nonneg fun _ _ => edgeBoundary_nonneg _ _

namespace PairBound

theorem exits_le (Ω D : Finset G) (v : G) :
    (∑ d ∈ D, if d ∈ Ω ∧ d+v ∉ Ω then (1:ℝ) else 0) ≤
      ((Ω.filter fun d => d+v ∉ Ω).card : ℝ) := by
  rw [Finset.sum_boole]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro d hd
  exact Finset.mem_filter.mpr (Finset.mem_filter.mp hd).2

theorem rawLabel_sub_le (Ω : Finset G) (n : G → ℕ) (hl : ∀ h, ‖label h‖ ≤ 1) (d e : G) :
    ‖rawLabel Ω H n label e - rawLabel Ω H n label d‖ ≤ cellChange H n d e +
      ((if d ∈ Ω ∧ e ∉ Ω then 1 else 0) + (if e ∈ Ω ∧ d ∉ Ω then 1 else 0)) := by
  have h0 := change_nonneg H n d e
  by_cases hd : d ∈ Ω
  · by_cases he : e ∈ Ω
    · simpa [hd, he] using rawLabel_inside (n := n) hl hd he
    · rw [rawLabel_zero_of_notMem n label he, zero_sub, norm_neg]
      simp only [hd, he, not_false_eq_true, and_self, ite_true, false_and, ite_false, add_zero]
      exact le_add_of_nonneg_of_le h0 (norm_rawLabel_le Ω n hl d)
  · rw [rawLabel_zero_of_notMem n label hd, sub_zero]
    by_cases he : e ∈ Ω
    · simp only [hd, he, not_false_eq_true, and_self, ite_true, false_and, ite_false, zero_add]
      exact le_add_of_nonneg_of_le h0 (norm_rawLabel_le Ω n hl e)
    · rw [rawLabel_zero_of_notMem n label he, norm_zero]
      simpa [hd, he] using h0

theorem rawLabel_sum_le (Ω : Finset G) (hH : Reps H) (hn : FS (countR n))
    (hl : ∀ h, ‖label h‖ ≤ 1) (v : G) (D : Finset G) :
    ∑ d ∈ D, ‖rawLabel Ω H n label (d+v) - rawLabel Ω H n label d‖ ≤
      sq (delta (v+v) (countR n)) + edgeBoundary Ω v := by
  refine le_trans (Finset.sum_le_sum fun d _ => rawLabel_sub_le Ω n hl d (d+v)) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine add_le_add (change_step hH hn v D) (add_le_add (exits_le Ω D v) ?_)
  have h := exits_le Ω (D.image (· + v)) (-v)
  rw [sum_translate] at h
  simpa only [add_neg_cancel_right] using h

theorem total_of_sum_le (Ω : Finset G) (n : G → ℕ) (label : H → E)
    (v : G) {B : ℝ}
    (h : ∀ D : Finset G, ∑ d ∈ D, ‖rawLabel Ω H n label (d+v) - rawLabel Ω H n label d‖ ≤ B) :
    ∑ᶠ d, ‖rawLabel Ω H n label (d+v) - rawLabel Ω H n label d‖ ≤ B := by
  have hf := rawLabel_finite Ω n label
  have hs : Function.HasFiniteSupport (fun d => rawLabel Ω H n label (d+v)) :=
    hf.fun_comp_of_injective (Equiv.addRight v).injective
  have ht := (hs.fun_sub hf).fun_comp (g := norm) norm_zero
  rw [finsum_eq_sum _ ht]
  exact h _

end PairBound

/-- Each oriented step costs at most its squared occupation difference and
one unit for each edge crossing the boundary. -/
theorem rawLabel_step (Ω : Finset G) (hH : Reps H) (hn : FS (countR n))
    (hl : ∀ h, ‖label h‖ ≤ 1) (v : G) :
    ∑ᶠ d, ‖rawLabel Ω H n label (d+v) - rawLabel Ω H n label d‖ ≤
      sq (delta (v+v) (countR n)) + edgeBoundary Ω v :=
  total_of_sum_le Ω n label v (rawLabel_sum_le Ω hH hn hl v)

/-- The four coordinate variations taken together cost the defect plus
the number of boundary edges, since the generators are distinct roots. -/
theorem rawLabel_total_variation (Ω : Finset G) (hS : BasisRoots S) (hH : Reps H)
    (hn : FS (countR n)) (hl : ∀ h, ‖label h‖ ≤ 1) :
    (∑ i : Fin 4, ∑ᶠ d, ‖rawLabel Ω H n label (d + Pi.single i 1) - rawLabel Ω H n label d‖) ≤
      defect Ω S H n + coordBoundary Ω := by
  let u (i : Fin 4) : G := Pi.single i 1
  have hinj : Function.Injective u := by
    intro i j he
    by_contra h
    have h' := congrFun he i
    simp [u, h] at h'
  have hsub : Finset.univ.image u ⊆ S := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact hS i
  refine le_trans (Finset.sum_le_sum fun i _ => rawLabel_step Ω hH hn hl (u i)) ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ le_rfl
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun r => sq (delta (r+r) (countR n))) hsub (fun r _ _ => root_nonneg n r)
  rw [Finset.sum_image hinj.injOn] at h
  exact h.trans (root_sum_le Ω S H n)

/-- Uniform generator bound for use with box averaging. -/
theorem rawLabel_generator (Ω : Finset G) (hS : BasisRoots S) (hH : Reps H)
    (hn : FS (countR n)) (hl : ∀ h, ‖label h‖ ≤ 1) (i : Fin 4) :
    ∑ᶠ d, ‖rawLabel Ω H n label (d + Pi.single i 1) - rawLabel Ω H n label d‖ ≤
      defect Ω S H n + coordBoundary Ω := by
  refine (rawLabel_step Ω hH hn hl _).trans (add_le_add (root_le Ω H n (hS i)) ?_)
  exact Finset.single_le_sum (f := fun j : Fin 4 => edgeBoundary Ω (Pi.single j 1))
    (fun _ _ => edgeBoundary_nonneg _ _) (Finset.mem_univ i)


/-- Total variation of the zero-extended raw labels for any displacement. -/
theorem rawLabel_variation (Ω : Finset G) (hS : BasisRoots S) (hH : Reps H)
    (hn : FS (countR n)) (hl : ∀ h, ‖label h‖ ≤ 1) (v : G) :
    ∑ᶠ d, ‖rawLabel Ω H n label (d+v) - rawLabel Ω H n label d‖ ≤
      coordLength v * (defect Ω S H n + coordBoundary Ω) := by
  apply total_of_sum_le
  let s := rawLabel Ω H n label
  intro D
  apply telescope (fun d e => ‖s e - s d‖)
  · intro d
    simp
  · exact fun _ _ => norm_sub_rev _ _
  · intro d e f
    exact (norm_sub_le_norm_sub_add_norm_sub _ (s e) _).trans_eq (add_comm _ _)
  · intro i A
    refine (rawLabel_sum_le Ω hH hn hl _ A).trans (add_le_add (root_le Ω H n (hS i)) ?_)
    exact Finset.single_le_sum (f := fun j : Fin 4 => edgeBoundary Ω (Pi.single j 1))
      (fun _ _ => edgeBoundary_nonneg _ _) (Finset.mem_univ i)

end
end HalfGrid
