-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Sec3Slice

/-!
# Initial data for the four projections

The dual of the checkerboard is the union of the integer and common half-integer
classes. This identifies the initial phase constraint with the original distance
condition and computes the order after multiplying by the unmarked prime product.
-/

@[expose] public section
noncomputable section
namespace AllOrdersGap.Sec3Projections

open scoped InnerProductSpace

private def twiceAxis (i : Fin 4) := intVec (fun j => if j = i then 2 else 0)

private lemma twiceAxis_mem (i : Fin 4) : twiceAxis i ∈ D4 := by
  refine ⟨fun j => if j = i then 2 else 0, fun j => rfl, ?_⟩
  simp

private lemma twiceAxis_inner (i : Fin 4) (z : E4) : ⟪twiceAxis i,z⟫_ℝ = 2 * z i := by
  simp [twiceAxis, intVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    mul_comm]

theorem dual_D4 (z : E4) :
    (∀ v ∈ D4, ∃ m : ℤ, ⟪v,z⟫_ℝ = (m : ℝ)) ↔ z ∈ P4 := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := h _ (twiceAxis_mem 0)
    rw [twiceAxis_inner] at ha
    have hdiff (i : Fin 4) : ∃ b : ℤ, z i - z 0 = (b : ℝ) := by
      let w := fun j : Fin 4 => (if j = i then (1 : ℤ) else 0) - (if j = 0 then 1 else 0)
      have hw : intVec w ∈ D4 := by
        refine ⟨w,fun _ => rfl, ?_⟩
        simp [w, Finset.sum_sub_distrib]
      obtain ⟨b,hb⟩ := h _ hw
      refine ⟨b, ?_⟩
      simpa [intVec, w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_sub, mul_ite,
        Finset.sum_sub_distrib] using hb
    choose b hb using hdiff
    have hcases : a = 2 * (a / 2) ∨ a = 2 * (a / 2) + 1 := by omega
    rcases hcases with he | he
    · left
      have he' : (a : ℝ) = 2 * ((a / 2 : ℤ) : ℝ) := by exact_mod_cast he
      refine ⟨fun i => b i + a / 2, fun i => ?_⟩
      rw [Int.cast_add]; linarith [hb i]
    · right
      have he' : (a : ℝ) = 2 * ((a / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast he
      refine ⟨fun i => b i + a / 2, fun i => ?_⟩
      rw [Int.cast_add]; linarith [hb i]
  · rintro hz v ⟨w,hw,q,hq⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    rcases hz with ⟨b,hb⟩ | ⟨b,hb⟩
    · refine ⟨∑ i, b i * w i, ?_⟩
      simp [hw, hb]
    · refine ⟨(∑ i, b i * w i) + q, ?_⟩
      have hqr := congrArg (Int.cast : ℤ → ℝ) hq
      push_cast at hqr ⊢
      simp_rw [hw, hb, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hqr]
      ring

theorem startSafe {x : E4} {n : ℕ} (ha : Admissible x n) : SafeGe D4 x n ∅ (1/8) := by
  intro k hk y hy
  have hunit : Nat.Coprime k n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra he
    obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd he
    exact hk p (Nat.mem_primeFactors.mpr
      ⟨hp,h.trans (Nat.gcd_dvd_right k n),ha.2.1.1.ne'⟩) (by simp)
      (h.trans (Nat.gcd_dvd_left k n))
  have hw : (k : ℝ) • x - y ∈ P4 := by
    apply (dual_D4 _).mp
    intro v hv
    obtain ⟨m,hm⟩ := hy v hv
    exact ⟨-m,by rw [inner_sub_right, real_inner_smul_right, hm, Int.cast_neg]; ring⟩
  simpa only [sub_sub_cancel] using ha.2.2 k hunit _ hw

theorem torus_restricted {x : E4} {n : ℕ} (h : TorusOrder x n) : RestrictedOrder D4 x n := by
  have he (m : ℕ) : (∀ v ∈ D4, ∃ q : ℤ, (m : ℝ) * ⟪v,x⟫_ℝ = (q : ℝ)) ↔
      (m : ℝ) • x ∈ P4 := by
    simpa only [real_inner_smul_right] using dual_D4 ((m : ℝ) • x)
  exact ⟨h.1, (he _).mpr h.2.1, fun k hk hkn hper => h.2.2 k hk hkn ((he k).mp hper)⟩

theorem per_div {x : E4} {n g : ℕ} {S : Set E4}
    (h : RestrictedOrder S x n) (hg : 0 < g) (hd : g ∣ n) (a : ℤ) :
    Per S ((g : ℝ) • x) a ↔ ((n / g : ℕ) : ℤ) ∣ a := by
  rw [per_smul, restricted_iff h]
  have hng : (n : ℤ) = ((n / g : ℕ) : ℤ) * g := by exact_mod_cast (Nat.div_mul_cancel hd).symm
  have hg' : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  conv_lhs => rw [hng]
  exact mul_dvd_mul_iff_right hg'

theorem D4_submul {v w : E4} (hv : v ∈ D4) (hw : w ∈ D4) (a : ℤ) :
    v - (a : ℝ) • w ∈ D4 := by
  obtain ⟨i,hi,hi'⟩ := hv
  obtain ⟨j,hj,hj'⟩ := hw
  refine ⟨fun r => i r - a * j r, fun r => ?_, ?_⟩
  · simp [hi,hj]
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact hi'.sub (hj'.mul_left a)

private lemma phase_scaled {y v : E4} {N : ℕ} (hy : Per D4 y N) {a : ℤ}
    (hv : Phase D4 y a v) (i : Fin 4) : ∃ t : ℤ, 2 * (N : ℝ) * v i = (t : ℝ) := by
  obtain ⟨q,hq⟩ := hy _ (twiceAxis_mem i)
  obtain ⟨m,hm⟩ := hv _ (twiceAxis_mem i)
  rw [twiceAxis_inner, twiceAxis_inner] at hm
  rw [twiceAxis_inner, Int.cast_natCast] at hq
  refine ⟨a * q + N * m, ?_⟩
  push_cast
  linear_combination (N : ℝ) * hm + (a : ℝ) * hq

/-- Initial section. Multiplying each vector by twice the order clears
denominators, so multiplying an inner product by the square does as well. -/
def startSlice {x : E4} {n g : ℕ} (h : TorusOrder x n) (hg : 0 < g) (hd : g ∣ n) :
    Slice ((g : ℝ) • x) where
  S := D4
  W := ⊤
  sub := Set.Subset.rfl
  mem := fun _ _ => Submodule.mem_top
  zero := ⟨0,by simp,by simp⟩
  submul := fun _ hv _ hw => D4_submul hv hw
  sep := by
    intro v _ hzero
    ext i
    have hi := hzero _ (twiceAxis_mem i)
    rw [twiceAxis_inner] at hi
    change v i = 0
    linarith
  N := n / g
  pos := Nat.div_pos (Nat.le_of_dvd h.1 hd) hg
  ord := per_div (torus_restricted h) hg hd
  C := (2 * ((n / g : ℕ) : ℝ)) ^ 2
  cp := by
    have := Nat.div_pos (Nat.le_of_dvd h.1 hd) hg
    positivity
  scale := by
    intro v w a b _ hv _ hw
    have hy := (per_div (torus_restricted h) hg hd _).mpr (dvd_refl _)
    choose i hi using phase_scaled hy hv
    choose j hj using phase_scaled hy hw
    refine ⟨∑ r, j r * i r, ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← hi, ← hj]
    ring

end AllOrdersGap.Sec3Projections
