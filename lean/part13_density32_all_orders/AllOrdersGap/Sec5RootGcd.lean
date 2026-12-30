-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Statements

/-!
# Section 5a: `M₀` Coordinates, Root-Zero Count `≤ 12`, `b ≤ n/(Q₁ Q₂)`, and Floor-Code Acceleration Soundness

Proves the key algebraic and combinatorial results of §5:
1. `M₀² = 2I`, `M₀ P = D`, and dot-product/norm identities.
2. **Root-zero count `≤ 12`:** For any two points `y₁, y₂ ∉ P₄`, there exists a root
   `v ∈ d4RootsInt` that does not vanish modulo `1` at `y₁` and does not vanish at `y₂`
   (`exists_root_nonvanishing_both`), yielding `b ≤ n / (Q₁ Q₂)` (and `b = 1` for ≤ 2 primes).
3. **Optional floor-code acceleration soundness:** If `∑ C_l(a_r)` is even and `≤ 56`,
   then `∑ b_t(a_r)` is even and `4 * ∑ (l * a_r - n * b_t(a_r))² < n²`; adding `n` to `t`
   toggles the low bit of `C_l(t)` when `l` is odd.
-/

@[expose] public section
noncomputable section

namespace AllOrdersGap.Sec5RootGcd

open Real
open scoped InnerProductSpace BigOperators Classical

/-! ## 1. `M₀` Coordinate Map Identities -/

lemma M0Int_invol (v : Fin 4 → ℤ) : M0Int (M0Int v) = fun i => 2 * v i := by
  ext i
  fin_cases i <;> simp [M0Int] <;> ring

lemma dot4_M0Int_symm (u v : Fin 4 → ℤ) : dot4 (M0Int u) v = dot4 u (M0Int v) := by
  simp only [dot4, M0Int, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

lemma dot4_M0Int_M0Int (u v : Fin 4 → ℤ) : dot4 (M0Int u) (M0Int v) = 2 * dot4 u v := by
  simp only [dot4, M0Int, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Real linear map `M₀` on `ℝ⁴` satisfying `M₀² = 2I` and `M₀ P = D`. -/
def M0Real (x : E4) : E4 :=
  WithLp.toLp 2 ![x 0 + x 1, x 0 - x 1, x 2 + x 3, x 2 - x 3]

lemma M0Real_invol (x : E4) : M0Real (M0Real x) = (2 : ℝ) • x := by
  ext i
  fin_cases i <;> simp [M0Real] <;> ring

lemma M0Real_norm_sq (x : E4) : ‖M0Real x‖ ^ 2 = 2 * ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four, M0Real]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma M0Real_inner (x y : E4) : ⟪M0Real x, y⟫_ℝ = ⟪x, M0Real y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_four, M0Real, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma M0Real_maps_P4_to_D4 {w : E4} (hw : w ∈ P4) : M0Real w ∈ D4 := by
  rcases hw with ⟨z, hz⟩ | ⟨z, hz⟩
  · refine ⟨M0Int z, fun i => ?_, ?_⟩
    · fin_cases i <;> simp [M0Real, M0Int, hz]
    · refine ⟨z 0 + z 2, ?_⟩
      simp only [Fin.sum_univ_four, M0Int, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
  · refine ⟨![z 0 + z 1 + 1, z 0 - z 1, z 2 + z 3 + 1, z 2 - z 3], fun i => ?_, ?_⟩
    · fin_cases i <;> simp [M0Real, hz] <;> ring
    · refine ⟨z 0 + z 2 + 1, ?_⟩
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring

lemma M0Real_maps_D4_to_2P4 {v : E4} (hv : v ∈ D4) : ((1 / 2 : ℝ) • M0Real v) ∈ P4 := by
  obtain ⟨z, hz, hev⟩ := hv
  obtain ⟨k, hk⟩ := hev
  by_cases hp : Even (z 0 + z 1)
  · left
    obtain ⟨a, ha⟩ := hp
    have h2 : Even (z 2 + z 3) := by
      refine ⟨k - a, ?_⟩
      simp only [Fin.sum_univ_four] at hk
      omega
    obtain ⟨b, hb⟩ := h2
    have haR : (z 0 : ℝ) + (z 1 : ℝ) = (a : ℝ) + (a : ℝ) := by exact_mod_cast ha
    have hbR : (z 2 : ℝ) + (z 3 : ℝ) = (b : ℝ) + (b : ℝ) := by exact_mod_cast hb
    refine ⟨![a, z 0 - a, b, z 2 - b], fun i => ?_⟩
    fin_cases i <;> simp [M0Real, hz] <;> linarith
  · right
    have ho1 : Odd (z 0 + z 1) := Int.not_even_iff_odd.mp hp
    obtain ⟨a, ha⟩ := ho1
    have ho2 : Odd (z 2 + z 3) := by
      refine ⟨k - a - 1, ?_⟩
      simp only [Fin.sum_univ_four] at hk
      omega
    obtain ⟨b, hb⟩ := ho2
    have haR : (z 0 : ℝ) + (z 1 : ℝ) = 2 * (a : ℝ) + 1 := by exact_mod_cast ha
    have hbR : (z 2 : ℝ) + (z 3 : ℝ) = 2 * (b : ℝ) + 1 := by exact_mod_cast hb
    refine ⟨![a, z 0 - a - 1, b, z 2 - b - 1], fun i => ?_⟩
    fin_cases i <;> simp [M0Real, hz] <;> linarith

/-! ## 2. Root-Zero Count `≤ 12` and Equality Characterization -/

/-- A root `v ∈ D₄` vanishes modulo `1` at `y : E4` iff `⟪intVec v, y⟫_ℝ ∈ ℤ`. -/
def RootZeroAt (y : E4) (v : Fin 4 → ℤ) : Prop :=
  ∃ m : ℤ, ⟪intVec v, y⟫_ℝ = (m : ℝ)

/-- Explicit root vector `e_i + s e_j` (`i ≠ j`, `s ∈ {1, -1}`). -/
def rootVec (i j : Fin 4) (s : ℤ) : Fin 4 → ℤ :=
  fun k => if k = i then 1 else if k = j then s else 0

lemma rootVec_mem_d4RootsInt {i j : Fin 4} (hij : i ≠ j) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    rootVec i j s ∈ d4RootsInt := by
  simp only [d4RootsInt, d4Box5, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  rcases hs with rfl | rfl <;>
    fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij |
      exact ⟨⟨fun k => by fin_cases k <;> simp [rootVec], by decide, by decide⟩, by decide⟩

lemma rootZeroAt_rootVec {y : E4} {i j : Fin 4} (hij : i ≠ j) (s : ℤ) :
    RootZeroAt y (rootVec i j s) ↔ ∃ m : ℤ, y i + (s : ℝ) * y j = (m : ℝ) := by
  unfold RootZeroAt
  have hip : ⟪intVec (rootVec i j s), y⟫_ℝ = y i + (s : ℝ) * y j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, intVec, rootVec, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp_all <;> ring
  rw [hip]

/-- Exact equivalence: `a + b ∈ ℤ ∧ a - b ∈ ℤ` iff both are in `ℤ` or both in `ℤ + 1/2`. -/
lemma both_sum_diff_int_iff (a b : ℝ) :
    ((∃ m : ℤ, a + b = (m : ℝ)) ∧ (∃ m : ℤ, a - b = (m : ℝ))) ↔
    ((∃ m : ℤ, a = (m : ℝ)) ∧ (∃ m : ℤ, b = (m : ℝ))) ∨
    ((∃ m : ℤ, a = (m : ℝ) + 1 / 2) ∧ (∃ m : ℤ, b = (m : ℝ) + 1 / 2)) := by
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨k, hk⟩⟩
    by_cases hev : Even (m + k)
    · left
      obtain ⟨p, hp⟩ := hev
      have hmk : (m : ℝ) + k = (p : ℝ) + p := by exact_mod_cast hp
      exact ⟨⟨p, by linarith⟩, ⟨m - p, by push_cast; linarith⟩⟩
    · right
      obtain ⟨p, hp⟩ := Int.not_even_iff_odd.mp hev
      have hmk : (m : ℝ) + k = 2 * p + 1 := by exact_mod_cast hp
      exact ⟨⟨p, by linarith⟩, ⟨m - p - 1, by push_cast; linarith⟩⟩
  · rintro (⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩ | ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩)
    · exact ⟨⟨p + q, by push_cast; ring⟩, ⟨p - q, by push_cast; ring⟩⟩
    · exact ⟨⟨p + q + 1, by push_cast; ring⟩, ⟨p - q, by push_cast; ring⟩⟩

private def rootPairCount (y : E4) (i j : Fin 4) : ℕ :=
  (if ∃ m : ℤ, y i + y j = (m : ℝ) then 1 else 0) +
  (if ∃ m : ℤ, y i - y j = (m : ℝ) then 1 else 0)

private lemma rootPairCount_symm (y : E4) (i j : Fin 4) :
    rootPairCount y i j = rootPairCount y j i := by
  unfold rootPairCount
  have h1 : (∃ m : ℤ, y i + y j = (m : ℝ)) ↔ (∃ m : ℤ, y j + y i = (m : ℝ)) := by
    constructor <;> rintro ⟨m, hm⟩ <;> exact ⟨m, by linarith⟩
  have h2 : (∃ m : ℤ, y i - y j = (m : ℝ)) ↔ (∃ m : ℤ, y j - y i = (m : ℝ)) := by
    constructor <;> rintro ⟨m, hm⟩ <;> exact ⟨-m, by push_cast; linarith⟩
  simp only [h1, h2]

private lemma star_forces_P4 {y y' : E4} (i₀ : Fin 4)
    (hzero : ∀ j : Fin 4, j ≠ i₀ → rootPairCount y i₀ j = 0)
    (hy' : ∀ i j : Fin 4, i ≠ j → ∀ s : ℤ, (s = 1 ∨ s = -1) →
      ¬ RootZeroAt y (rootVec i j s) → RootZeroAt y' (rootVec i j s)) : y' ∈ P4 := by
  have hboth_j : ∀ j : Fin 4, j ≠ i₀ →
      (∃ m : ℤ, y' i₀ + y' j = (m : ℝ)) ∧ (∃ m : ℤ, y' i₀ - y' j = (m : ℝ)) := by
    intro j hj
    have hz0 := hzero j hj
    unfold rootPairCount at hz0
    have hn1 : ¬ ∃ m : ℤ, y i₀ + y j = (m : ℝ) := by split_ifs at hz0; omega
    have hn2 : ¬ ∃ m : ℤ, y i₀ - y j = (m : ℝ) := by split_ifs at hz0; omega
    have hv1 := hy' i₀ j hj.symm 1 (Or.inl rfl) (by rw [rootZeroAt_rootVec hj.symm]; simpa using hn1)
    have hv2 := hy' i₀ j hj.symm (-1) (Or.inr rfl) (by
      rw [rootZeroAt_rootVec hj.symm]; simpa [sub_eq_add_neg] using hn2)
    rw [rootZeroAt_rootVec hj.symm] at hv1 hv2
    exact ⟨by simpa using hv1, by simpa [sub_eq_add_neg] using hv2⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin 4, j ≠ i₀ := by
    fin_cases i₀ <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
  rcases (both_sum_diff_int_iff (y' i₀) (y' j₀)).mp (hboth_j j₀ hj₀) with ⟨hZ0, _⟩ | ⟨hH0, _⟩
  · left
    have hallZ : ∀ j : Fin 4, ∃ m : ℤ, y' j = (m : ℝ) := fun j => by
      by_cases hj : j = i₀
      · subst hj; exact hZ0
      · rcases (both_sum_diff_int_iff (y' i₀) (y' j)).mp (hboth_j j hj) with ⟨_, hZj⟩ | ⟨hH0', _⟩
        · exact hZj
        · obtain ⟨m, hm⟩ := hZ0; obtain ⟨k, hk⟩ := hH0'
          have : (2 * m : ℤ) = 2 * k + 1 := by exact_mod_cast (by linarith : (2 * m : ℝ) = 2 * k + 1)
          omega
    choose z hz using hallZ; exact ⟨z, hz⟩
  · right
    have hallH : ∀ j : Fin 4, ∃ m : ℤ, y' j = (m : ℝ) + 1 / 2 := fun j => by
      by_cases hj : j = i₀
      · subst hj; exact hH0
      · rcases (both_sum_diff_int_iff (y' i₀) (y' j)).mp (hboth_j j hj) with ⟨hZ0', _⟩ | ⟨_, hHj⟩
        · obtain ⟨m, hm⟩ := hZ0'; obtain ⟨k, hk⟩ := hH0
          have : (2 * m : ℤ) = 2 * k + 1 := by exact_mod_cast (by linarith : (2 * m : ℝ) = 2 * k + 1)
          omega
        · exact hHj
    choose z hz using hallH; exact ⟨z, hz⟩

private lemma O4_forces_P4 {y y' : E4}
    (h2y0 : ¬ ∃ m : ℤ, 2 * y 0 = (m : ℝ))
    (heq01 : rootPairCount y 0 1 = 1) (heq02 : rootPairCount y 0 2 = 1) (heq03 : rootPairCount y 0 3 = 1)
    (hy' : ∀ i j : Fin 4, i ≠ j → ∀ s : ℤ, (s = 1 ∨ s = -1) →
      ¬ RootZeroAt y (rootVec i j s) → RootZeroAt y' (rootVec i j s)) : y' ∈ P4 := by
  have hsign : ∀ k : Fin 4, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∃ m : ℤ, y 0 - (σ : ℝ) * y k = (m : ℝ) := by
    intro k; fin_cases k
    · exact ⟨1, Or.inl rfl, 0, by simp⟩
    · unfold rootPairCount at heq01
      by_cases h : ∃ m : ℤ, y 0 + y 1 = (m : ℝ)
      · exact ⟨-1, Or.inr rfl, by obtain ⟨m, hm⟩ := h; exact ⟨m, by push_cast; linarith⟩⟩
      · have h2 : ∃ m : ℤ, y 0 - y 1 = (m : ℝ) := by simp [h] at heq01; exact heq01
        exact ⟨1, Or.inl rfl, by obtain ⟨m, hm⟩ := h2; exact ⟨m, by push_cast; linarith⟩⟩
    · unfold rootPairCount at heq02
      by_cases h : ∃ m : ℤ, y 0 + y 2 = (m : ℝ)
      · exact ⟨-1, Or.inr rfl, by obtain ⟨m, hm⟩ := h; exact ⟨m, by push_cast; linarith⟩⟩
      · have h2 : ∃ m : ℤ, y 0 - y 2 = (m : ℝ) := by simp [h] at heq02; exact heq02
        exact ⟨1, Or.inl rfl, by obtain ⟨m, hm⟩ := h2; exact ⟨m, by push_cast; linarith⟩⟩
    · unfold rootPairCount at heq03
      by_cases h : ∃ m : ℤ, y 0 + y 3 = (m : ℝ)
      · exact ⟨-1, Or.inr rfl, by obtain ⟨m, hm⟩ := h; exact ⟨m, by push_cast; linarith⟩⟩
      · have h2 : ∃ m : ℤ, y 0 - y 3 = (m : ℝ) := by simp [h] at heq03; exact heq03
        exact ⟨1, Or.inl rfl, by obtain ⟨m, hm⟩ := h2; exact ⟨m, by push_cast; linarith⟩⟩
  choose σ hσ mσ hmσ using hsign
  have hnonvan : ∀ i j : Fin 4, ¬ ∃ m : ℤ, (σ i : ℝ) * y i + (σ j : ℝ) * y j = (m : ℝ) := by
    intro i j ⟨m, hm⟩
    apply h2y0
    exact ⟨m + mσ i + mσ j, by push_cast; linarith [hmσ i, hmσ j]⟩
  have hvan' : ∀ i j : Fin 4, i ≠ j → ∃ m : ℤ, (σ i : ℝ) * y' i + (σ j : ℝ) * y' j = (m : ℝ) := by
    intro i j hij
    let s : ℤ := σ i * σ j
    have hs : s = 1 ∨ s = -1 := by rcases hσ i with h1 | h1 <;> rcases hσ j with h2 | h2 <;> simp [s, h1, h2]
    have hnv : ¬ RootZeroAt y (rootVec i j s) := by
      rw [rootZeroAt_rootVec hij]
      rintro ⟨m, hm⟩
      apply hnonvan i j
      rcases hσ i with h1 | h1 <;> rcases hσ j with h2 | h2
      · exact ⟨m, by simp [s, h1, h2] at hm ⊢; linarith⟩
      · exact ⟨m, by simp [s, h1, h2] at hm ⊢; linarith⟩
      · exact ⟨-m, by simp [s, h1, h2] at hm ⊢; linarith⟩
      · exact ⟨-m, by simp [s, h1, h2] at hm ⊢; linarith⟩
    have hv := hy' i j hij s hs hnv
    rw [rootZeroAt_rootVec hij] at hv
    obtain ⟨m, hm⟩ := hv
    rcases hσ i with h1 | h1 <;> rcases hσ j with h2 | h2
    · exact ⟨m, by simp [s, h1, h2] at hm ⊢; linarith⟩
    · exact ⟨m, by simp [s, h1, h2] at hm ⊢; linarith⟩
    · exact ⟨-m, by simp [s, h1, h2] at hm ⊢; linarith⟩
    · exact ⟨-m, by simp [s, h1, h2] at hm ⊢; linarith⟩
  obtain ⟨m01, hm01⟩ := hvan' 0 1 (by decide)
  obtain ⟨m02, hm02⟩ := hvan' 0 2 (by decide)
  obtain ⟨m12, hm12⟩ := hvan' 1 2 (by decide)
  obtain ⟨m03, hm03⟩ := hvan' 0 3 (by decide)
  have h2s0 : 2 * ((σ 0 : ℝ) * y' 0) = ((m01 + m02 - m12 : ℤ) : ℝ) := by push_cast; linarith
  by_cases hev : Even (m01 + m02 - m12)
  · left
    obtain ⟨k, hk⟩ := hev
    have hs0 : (σ 0 : ℝ) * y' 0 = (k : ℝ) := by
      have : ((m01 + m02 - m12 : ℤ) : ℝ) = (k : ℝ) + k := by exact_mod_cast hk
      linarith
    have hallZ : ∀ i : Fin 4, ∃ m : ℤ, y' i = (m : ℝ) := fun i => by
      have hsi_z : ∃ m : ℤ, (σ i : ℝ) * y' i = (m : ℝ) := by
        fin_cases i
        · exact ⟨k, hs0⟩
        · exact ⟨m01 - k, by push_cast; linarith⟩
        · exact ⟨m02 - k, by push_cast; linarith⟩
        · exact ⟨m03 - k, by push_cast; linarith⟩
      obtain ⟨m, hm⟩ := hsi_z
      rcases hσ i with h1 | h1
      · exact ⟨m, by simp [h1] at hm; exact hm⟩
      · exact ⟨-m, by simp [h1] at hm; push_cast; linarith⟩
    choose z hz using hallZ; exact ⟨z, hz⟩
  · right
    obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hev
    have hs0 : (σ 0 : ℝ) * y' 0 = (k : ℝ) + 1 / 2 := by
      have : ((m01 + m02 - m12 : ℤ) : ℝ) = 2 * k + 1 := by exact_mod_cast hk
      linarith
    have hallH : ∀ i : Fin 4, ∃ m : ℤ, y' i = (m : ℝ) + 1 / 2 := fun i => by
      have hsi_h : ∃ m : ℤ, (σ i : ℝ) * y' i = (m : ℝ) + 1 / 2 := by
        fin_cases i
        · exact ⟨k, hs0⟩
        · exact ⟨m01 - k - 1, by push_cast; linarith⟩
        · exact ⟨m02 - k - 1, by push_cast; linarith⟩
        · exact ⟨m03 - k - 1, by push_cast; linarith⟩
      obtain ⟨m, hm⟩ := hsi_h
      rcases hσ i with h1 | h1
      · exact ⟨m, by simp [h1] at hm; linarith⟩
      · exact ⟨-m - 1, by simp [h1] at hm; push_cast; linarith⟩
    choose z hz using hallH; exact ⟨z, hz⟩

private def clsPairMax (a b : Fin 3) : ℕ :=
  if a = b then (if a = 2 then 1 else 2) else 0

private def clsSumMax (a b c d : Fin 3) : ℕ :=
  clsPairMax a b + clsPairMax a c + clsPairMax a d +
  clsPairMax b c + clsPairMax b d + clsPairMax c d

private lemma cls_fin_le6 :
    (List.finRange 3).all (fun a => (List.finRange 3).all (fun b =>
      (List.finRange 3).all (fun c => (List.finRange 3).all (fun d =>
        decide ((a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
          clsSumMax a b c d ≤ 6))))) = true := by decide

private lemma cls_fin_eq6 :
    (List.finRange 3).all (fun a => (List.finRange 3).all (fun b =>
      (List.finRange 3).all (fun c => (List.finRange 3).all (fun d =>
        decide ((a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
          (a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 2) ∨ clsSumMax a b c d < 6 ∨
          (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∨ (b ≠ a ∧ b ≠ c ∧ b ≠ d) ∨
          (c ≠ a ∧ c ≠ b ∧ c ≠ d) ∨ (d ≠ a ∧ d ≠ b ∧ d ≠ c)))))) = true := by decide

/-- For any `y ∉ P₄`, the total count of vanishing unordered root pairs `rootPairCount` over the
6 pairs `i < j` is `≤ 6`, and equality `= 6` forces any `y'` vanishing on all complementary
roots to lie in `P₄`. -/
private lemma total_rootPairCount_le_6 {y : E4} (hy : y ∉ P4) :
    let S := rootPairCount y 0 1 + rootPairCount y 0 2 + rootPairCount y 0 3 +
             rootPairCount y 1 2 + rootPairCount y 1 3 + rootPairCount y 2 3
    S ≤ 6 ∧ (S = 6 → ∀ y' : E4,
      (∀ i j : Fin 4, i ≠ j → ∀ s : ℤ, (s = 1 ∨ s = -1) →
        ¬ RootZeroAt y (rootVec i j s) → RootZeroAt y' (rootVec i j s)) → y' ∈ P4) := by
  intro S
  let isZ (t : ℝ) : Prop := ∃ m : ℤ, t = (m : ℝ)
  let isH (t : ℝ) : Prop := ∃ m : ℤ, t = (m : ℝ) + 1 / 2
  let cls (i : Fin 4) : Fin 3 := if isZ (y i) then 0 else if isH (y i) then 1 else 2
  have hZH_not : ∀ i : Fin 4, ¬ (isZ (y i) ∧ isH (y i)) := by
    rintro i ⟨⟨m, hm⟩, ⟨k, hk⟩⟩
    have : (2 * m : ℤ) = 2 * k + 1 := by exact_mod_cast (by linarith : (2 * m : ℝ) = 2 * k + 1)
    omega
  have hcls : ∀ i : Fin 4, (cls i = 0 ↔ isZ (y i)) ∧ (cls i = 1 ↔ isH (y i)) ∧
      (cls i = 2 ↔ ¬ isZ (y i) ∧ ¬ isH (y i)) := by
    intro i; dsimp only [cls]
    by_cases hZ : isZ (y i)
    · have hnotH : ¬ isH (y i) := fun hH => hZH_not i ⟨hZ, hH⟩
      simp [hZ, hnotH]
    · by_cases hH : isH (y i)
      · simp [hZ, hH]
      · simp [hZ, hH]
  have hpair_bd : ∀ i j : Fin 4,
      rootPairCount y i j ≤ (if cls i = cls j then (if cls i = 2 then 1 else 2) else 0) := by
    intro i j
    have hi := hcls i; have hj := hcls j
    by_cases hij : cls i = cls j
    · rw [ite_eq_left hij]
      by_cases h2 : cls i = 2
      · rw [ite_eq_left h2]
        by_contra hgt1
        have heq2 : rootPairCount y i j = 2 := by unfold rootPairCount at *; split_ifs at * <;> omega
        have hboth : (∃ m : ℤ, y i + y j = (m : ℝ)) ∧ (∃ m : ℤ, y i - y j = (m : ℝ)) := by
          unfold rootPairCount at heq2; split_ifs at heq2 with ha hb <;> first | exact ⟨ha, hb⟩ | omega
        rcases (both_sum_diff_int_iff (y i) (y j)).mp hboth with ⟨hZ, _⟩ | ⟨hH, _⟩
        · exact (hi.2.2.mp h2).1 hZ
        · exact (hi.2.2.mp h2).2 hH
      · rw [ite_eq_right h2]; unfold rootPairCount; split_ifs <;> omega
    · rw [ite_eq_right hij]
      have h0 : rootPairCount y i j = 0 := by
        unfold rootPairCount
        have hn1 : ¬ ∃ m : ℤ, y i + y j = (m : ℝ) := by
          rintro ⟨m, hm⟩
          -- If one is Z, the other must be Z; if one is H, the other must be H
          by_cases hZi : isZ (y i)
          · have ⟨k, hk⟩ := hZi
            have hZj : isZ (y j) := ⟨m - k, by push_cast; linarith⟩
            exact hij ((hi.1.mpr hZi).trans (hj.1.mpr hZj).symm)
          · by_cases hZj : isZ (y j)
            · have ⟨k, hk⟩ := hZj
              have hZi' : isZ (y i) := ⟨m - k, by push_cast; linarith⟩
              exact hZi hZi'
            · by_cases hHi : isH (y i)
              · have ⟨k, hk⟩ := hHi
                have hHj : isH (y j) := ⟨m - k - 1, by push_cast; linarith⟩
                exact hij ((hi.2.1.mpr hHi).trans (hj.2.1.mpr hHj).symm)
              · by_cases hHj : isH (y j)
                · have ⟨k, hk⟩ := hHj
                  have hHi' : isH (y i) := ⟨m - k - 1, by push_cast; linarith⟩
                  exact hHi hHi'
                · exact hij ((hi.2.2.mpr ⟨hZi, hHi⟩).trans (hj.2.2.mpr ⟨hZj, hHj⟩).symm)
        have hn2 : ¬ ∃ m : ℤ, y i - y j = (m : ℝ) := by
          rintro ⟨m, hm⟩
          by_cases hZi : isZ (y i)
          · have ⟨k, hk⟩ := hZi
            have hZj : isZ (y j) := ⟨k - m, by push_cast; linarith⟩
            exact hij ((hi.1.mpr hZi).trans (hj.1.mpr hZj).symm)
          · by_cases hZj : isZ (y j)
            · have ⟨k, hk⟩ := hZj
              have hZi' : isZ (y i) := ⟨k + m, by push_cast; linarith⟩
              exact hZi hZi'
            · by_cases hHi : isH (y i)
              · have ⟨k, hk⟩ := hHi
                have hHj : isH (y j) := ⟨k - m, by push_cast; linarith⟩
                exact hij ((hi.2.1.mpr hHi).trans (hj.2.1.mpr hHj).symm)
              · by_cases hHj : isH (y j)
                · have ⟨k, hk⟩ := hHj
                  have hHi' : isH (y i) := ⟨k + m, by push_cast; linarith⟩
                  exact hHi hHi'
                · exact hij ((hi.2.2.mpr ⟨hZi, hHi⟩).trans (hj.2.2.mpr ⟨hZj, hHj⟩).symm)
        simp [hn1, hn2]
      omega
  have hnot0 : ¬ (cls 0 = 0 ∧ cls 1 = 0 ∧ cls 2 = 0 ∧ cls 3 = 0) := by
    rintro ⟨h0, h1, h2, h3⟩
    apply hy; left
    have hall : ∀ i : Fin 4, isZ (y i) := fun i => by
      fin_cases i <;> [exact (hcls 0).1.mp h0; exact (hcls 1).1.mp h1;
        exact (hcls 2).1.mp h2; exact (hcls 3).1.mp h3]
    choose z hz using hall; exact ⟨z, hz⟩
  have hnot1 : ¬ (cls 0 = 1 ∧ cls 1 = 1 ∧ cls 2 = 1 ∧ cls 3 = 1) := by
    rintro ⟨h0, h1, h2, h3⟩
    apply hy; right
    have hall : ∀ i : Fin 4, isH (y i) := fun i => by
      fin_cases i <;> [exact (hcls 0).2.1.mp h0; exact (hcls 1).2.1.mp h1;
        exact (hcls 2).2.1.mp h2; exact (hcls 3).2.1.mp h3]
    choose z hz using hall; exact ⟨z, hz⟩
  have hb01 := hpair_bd 0 1; have hb02 := hpair_bd 0 2; have hb03 := hpair_bd 0 3
  have hb12 := hpair_bd 1 2; have hb13 := hpair_bd 1 3; have hb23 := hpair_bd 2 3
  -- Notice: if cls i₀ ≠ cls j for all j ≠ i₀, then rootPairCount y i₀ j = 0 for all j ≠ i₀!
  have hiso : ∀ i₀ : Fin 4, (∀ j : Fin 4, j ≠ i₀ → cls i₀ ≠ cls j) →
      ∀ j : Fin 4, j ≠ i₀ → rootPairCount y i₀ j = 0 := by
    intro i₀ hne j hj
    have hbd := hpair_bd i₀ j
    rw [ite_eq_right (hne j hj)] at hbd; omega
  -- Pure finite combinatorics on 4 elements of Fin 3 via top-level Bool decide (instant!)
  have hS_le_max : S ≤ clsSumMax (cls 0) (cls 1) (cls 2) (cls 3) := by
    dsimp only [S, clsSumMax, clsPairMax]; omega
  have hmax_le6 : clsSumMax (cls 0) (cls 1) (cls 2) (cls 3) ≤ 6 := by
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp cls_fin_le6 (cls 0) (List.mem_finRange _))
      (cls 1) (List.mem_finRange _)) (cls 2) (List.mem_finRange _)) (cls 3) (List.mem_finRange _)
    rw [decide_eq_true_eq] at h1
    rcases h1 with h | h | h
    · exact absurd h hnot0
    · exact absurd h hnot1
    · exact h
  refine ⟨hS_le_max.trans hmax_le6, fun hS6 y' hy' => ?_⟩
  by_cases hall2 : cls 0 = 2 ∧ cls 1 = 2 ∧ cls 2 = 2 ∧ cls 3 = 2
  · have h0 := hall2.1; have h1 := hall2.2.1; have h2 := hall2.2.2.1; have h3 := hall2.2.2.2
    rw [h0, h1] at hb01; rw [h0, h2] at hb02; rw [h0, h3] at hb03
    rw [h1, h2] at hb12; rw [h1, h3] at hb13; rw [h2, h3] at hb23
    simp at hb01 hb02 hb03 hb12 hb13 hb23
    have h2y0 : ¬ ∃ m : ℤ, 2 * y 0 = (m : ℝ) := by
      rintro ⟨m, hm⟩
      by_cases hev : Even m
      · obtain ⟨k, hk⟩ := hev
        exact ((hcls 0).2.2.mp h0).1 ⟨k, by linarith [show (m : ℝ) = (k : ℝ) + k by exact_mod_cast hk]⟩
      · obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hev
        exact ((hcls 0).2.2.mp h0).2 ⟨k, by linarith [show (m : ℝ) = 2 * k + 1 by exact_mod_cast hk]⟩
    exact O4_forces_P4 h2y0 (by dsimp [S] at hS6; omega) (by dsimp [S] at hS6; omega)
      (by dsimp [S] at hS6; omega) hy'
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp cls_fin_eq6 (cls 0) (List.mem_finRange _))
      (cls 1) (List.mem_finRange _)) (cls 2) (List.mem_finRange _)) (cls 3) (List.mem_finRange _)
    rw [decide_eq_true_eq] at h1
    rcases h1 with h | h | h | hlt | h0 | h1' | h2 | h3
    · exact absurd h hnot0
    · exact absurd h hnot1
    · exact absurd h hall2
    · omega
    · exact star_forces_P4 0 (hiso 0 fun j hj => by fin_cases j <;> simp_all) hy'
    · exact star_forces_P4 1 (hiso 1 fun j hj => by fin_cases j <;> simp_all) hy'
    · exact star_forces_P4 2 (hiso 2 fun j hj => by fin_cases j <;> simp_all) hy'
    · exact star_forces_P4 3 (hiso 3 fun j hj => by fin_cases j <;> simp_all) hy'

/-- **Key §5 algebraic theorem:** For any two points `y₁, y₂ ∉ P₄`, there exists a root
`v ∈ d4RootsInt` that does NOT vanish at `y₁` and does NOT vanish at `y₂`. -/
theorem exists_root_nonvanishing_both {y₁ y₂ : E4} (hy₁ : y₁ ∉ P4) (hy₂ : y₂ ∉ P4) :
    ∃ v ∈ d4RootsInt, ¬ RootZeroAt y₁ v ∧ ¬ RootZeroAt y₂ v := by
  by_contra hall
  push Not at hall
  have hcover : ∀ i j : Fin 4, i ≠ j → ∀ s : ℤ, (s = 1 ∨ s = -1) →
      ¬ RootZeroAt y₁ (rootVec i j s) → RootZeroAt y₂ (rootVec i j s) :=
    fun i j hij s hs h1 => hall (rootVec i j s) (rootVec_mem_d4RootsInt hij hs) h1
  -- For every pair (i < j), rootPairCount y₁ i j + rootPairCount y₂ i j ≥ 2!
  have hpair_ge2 : ∀ i j : Fin 4, i ≠ j → 2 ≤ rootPairCount y₁ i j + rootPairCount y₂ i j := by
    intro i j hij
    have h1 : (∃ m : ℤ, y₁ i + y₁ j = (m : ℝ)) ∨ (∃ m : ℤ, y₂ i + y₂ j = (m : ℝ)) := by
      by_cases ha : ∃ m : ℤ, y₁ i + y₁ j = (m : ℝ)
      · exact Or.inl ha
      · right
        have hv := hcover i j hij 1 (Or.inl rfl) (by rw [rootZeroAt_rootVec hij]; simpa using ha)
        rw [rootZeroAt_rootVec hij] at hv; simpa using hv
    have h2 : (∃ m : ℤ, y₁ i - y₁ j = (m : ℝ)) ∨ (∃ m : ℤ, y₂ i - y₂ j = (m : ℝ)) := by
      by_cases ha : ∃ m : ℤ, y₁ i - y₁ j = (m : ℝ)
      · exact Or.inl ha
      · right
        have hv := hcover i j hij (-1) (Or.inr rfl) (by
          rw [rootZeroAt_rootVec hij]; simpa [sub_eq_add_neg] using ha)
        rw [rootZeroAt_rootVec hij] at hv; simpa [sub_eq_add_neg] using hv
    unfold rootPairCount
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2] <;> omega
  obtain ⟨h1_le, h1_eq⟩ := total_rootPairCount_le_6 hy₁
  obtain ⟨h2_le, _⟩ := total_rootPairCount_le_6 hy₂
  have h01 := hpair_ge2 0 1 (by decide); have h02 := hpair_ge2 0 2 (by decide)
  have h03 := hpair_ge2 0 3 (by decide); have h12 := hpair_ge2 1 2 (by decide)
  have h13 := hpair_ge2 1 3 (by decide); have h23 := hpair_ge2 2 3 (by decide)
  have hS1_eq6 : rootPairCount y₁ 0 1 + rootPairCount y₁ 0 2 + rootPairCount y₁ 0 3 +
      rootPairCount y₁ 1 2 + rootPairCount y₁ 1 3 + rootPairCount y₁ 2 3 = 6 := by omega
  exact hy₂ (h1_eq hS1_eq6 y₂ hcover)

/-! ## 3. Soundness of the §5 Optional Floor-Code Acceleration -/

/-- Centered remainder `d_t = l*t - n * b_t`. -/
def floorRem (n l t : ℤ) : ℤ := l * t - n * floorNearest n l t

/-- Optional acceleration code `C_l(t) = 2 * ⌊128 * d_t² / n²⌋ + (b_t mod 2)` (§5). -/
def floorCode (n l t : ℤ) : ℤ :=
  2 * ((128 * (floorRem n l t) ^ 2) / (n ^ 2)) + (floorNearest n l t % 2)

/-- **Acceleration soundness (§5):** If `n > 0` and the four codes `C_l(a_r)` have
even sum `≤ 56`, then `q_r = b_t(a_r)` has even sum and `4 * ∑ (l * a_r - n * q_r)² < n²`. -/
theorem floorCode_discard_sound {n l : ℤ} {a : Fin 4 → ℤ}
    (hn : 0 < n)
    (heven : Even (∑ r : Fin 4, floorCode n l (a r)))
    (hle56 : ∑ r : Fin 4, floorCode n l (a r) ≤ 56) :
    let q : Fin 4 → ℤ := fun r => floorNearest n l (a r)
    Even (∑ r : Fin 4, q r) ∧
      4 * ∑ r : Fin 4, (l * a r - n * q r) ^ 2 < n ^ 2 := by
  intro q
  have hn2 : 0 < n ^ 2 := sq_pos_of_pos hn
  have hcode_split : ∑ r : Fin 4, floorCode n l (a r) =
      2 * (∑ r : Fin 4, (128 * (floorRem n l (a r)) ^ 2) / (n ^ 2)) +
      (∑ r : Fin 4, q r % 2) := by
    simp only [floorCode, q, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hq_even : Even (∑ r : Fin 4, q r) := by
    obtain ⟨m, hm⟩ := heven
    rw [hcode_split] at hm
    have hmod_even : (∑ r : Fin 4, q r % 2) % 2 = 0 := by omega
    have hsum_mod : (∑ r : Fin 4, q r) % 2 = (∑ r : Fin 4, q r % 2) % 2 := by
      simp only [Fin.sum_univ_four]; omega
    rw [hmod_even] at hsum_mod
    exact Int.even_iff.mpr hsum_mod
  have hmod_nn : 0 ≤ ∑ r : Fin 4, q r % 2 :=
    Finset.sum_nonneg fun r _ => Int.emod_nonneg (q r) (by decide)
  have hfl_le28 : ∑ r : Fin 4, (128 * (floorRem n l (a r)) ^ 2) / (n ^ 2) ≤ 28 := by
    omega
  have hterm_lt : ∀ r : Fin 4,
      128 * (floorRem n l (a r)) ^ 2 <
        n ^ 2 * ((128 * (floorRem n l (a r)) ^ 2) / (n ^ 2) + 1) := by
    intro r
    have hdiv := Int.mul_ediv_add_emod (128 * (floorRem n l (a r)) ^ 2) (n ^ 2)
    have hrem := Int.emod_lt_of_pos (128 * (floorRem n l (a r)) ^ 2) hn2
    nlinarith
  have hsum_lt : ∑ r : Fin 4, 128 * (floorRem n l (a r)) ^ 2 <
      ∑ r : Fin 4, n ^ 2 * ((128 * (floorRem n l (a r)) ^ 2) / (n ^ 2) + 1) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ => hterm_lt r
  have hrhs_le : ∑ r : Fin 4, n ^ 2 * ((128 * (floorRem n l (a r)) ^ 2) / (n ^ 2) + 1) ≤
      32 * n ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
    nlinarith
  have h128 : 128 * ∑ r : Fin 4, (l * a r - n * q r) ^ 2 < 32 * n ^ 2 := by
    have hlhs : ∑ r : Fin 4, 128 * (floorRem n l (a r)) ^ 2 =
        128 * ∑ r : Fin 4, (l * a r - n * q r) ^ 2 := by
      rw [Finset.mul_sum]; rfl
    linarith
  exact ⟨hq_even, by omega⟩

/-- Adding `n` to `t` shifts `b_t` by `l` and leaves `d_t` unchanged, hence toggles the
low bit of `floorCode n l t` whenever `l` is odd (§5). -/
lemma floorCode_add_n {n l t : ℤ} (hn : 0 < n) (hl : Odd l) :
    floorNearest n l (t + n) = floorNearest n l t + l ∧
    floorRem n l (t + n) = floorRem n l t ∧
    floorCode n l (t + n) % 2 ≠ floorCode n l t % 2 := by
  have hb : floorNearest n l (t + n) = floorNearest n l t + l := by
    unfold floorNearest
    have h1 : 2 * l * (t + n) + n = (2 * l * t + n) + l * (2 * n) := by ring
    rw [h1, Int.add_mul_ediv_right _ _ (by omega : 2 * n ≠ 0)]
  have hd : floorRem n l (t + n) = floorRem n l t := by
    unfold floorRem; rw [hb]; ring
  refine ⟨hb, hd, ?_⟩
  unfold floorCode
  rw [hb, hd]
  obtain ⟨k, rfl⟩ := hl
  omega

end AllOrdersGap.Sec5RootGcd
