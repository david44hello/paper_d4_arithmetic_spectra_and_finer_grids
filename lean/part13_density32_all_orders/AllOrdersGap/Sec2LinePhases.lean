-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Symmetry

/-! Integral coordinates and exact order of the phase along the line of §2. -/

@[expose] public section
noncomputable section

namespace AllOrdersGap.Sec2LineSoundness

open Symmetry
open scoped InnerProductSpace

lemma dual_pairing {x v : E4} {n : ℕ} (hnxP : (n : ℝ) • x ∈ P4) (hvD : v ∈ D4) :
    ∃ m : ℤ, (n : ℝ) * ⟪v, x⟫_ℝ = (m : ℝ) := by
  obtain ⟨vz, hvz, hvev⟩ := hvD
  have hip : (n : ℝ) * ⟪v, x⟫_ℝ = ⟪v, (n : ℝ) • x⟫_ℝ := by rw [inner_smul_right]
  rw [hip]
  rcases hnxP with ⟨wz, hwz⟩ | ⟨wz, hwz⟩
  · refine ⟨∑ i : Fin 4, vz i * wz i, ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [hvz i, hwz i]; ring
  · obtain ⟨k, hk⟩ := hvev
    refine ⟨∑ i : Fin 4, vz i * wz i + k, ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Int.cast_add, Int.cast_sum, Int.cast_mul]
    have hkR : (∑ i : Fin 4, (vz i : ℝ)) = 2 * (k : ℝ) := by
      have := congr_arg ((↑) : ℤ → ℝ) hk; push_cast at this; linarith
    have hsum : ∑ i : Fin 4, (v i) * (((n : ℝ) • x) i) =
        ∑ i : Fin 4, (vz i : ℝ) * (wz i : ℝ) + (1 / 2 : ℝ) * ∑ i : Fin 4, (vz i : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [hvz i, hwz i]; ring
    have : ∑ i : Fin 4, ((n : ℝ) • x) i * v i = ∑ i : Fin 4, v i * ((n : ℝ) • x) i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [this, hsum, hkR]; ring

lemma restricted_dvd {S : Set E4} {x : E4} {h n : ℕ} (hh : RestrictedOrder S x h)
    (hn_ann : ∀ v ∈ S, ∃ m : ℤ, (n : ℝ) * ⟪v, x⟫_ℝ = (m : ℝ)) : h ∣ n := by
  by_contra hndvd
  have hrem_pos : 0 < n % h := Nat.pos_of_ne_zero fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hrem_lt : n % h < h := Nat.mod_lt n hh.1
  refine hh.2.2 _ hrem_pos hrem_lt fun v hv => ?_
  obtain ⟨m1, hm1⟩ := hn_ann v hv
  obtain ⟨m2, hm2⟩ := hh.2.1 v hv
  refine ⟨m1 - (n / h : ℕ) * m2, ?_⟩
  have hdiv : (n : ℝ) = (h : ℝ) * ((n / h : ℕ) : ℝ) + ((n % h : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n h).symm
  push_cast only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  linear_combination hm1 - ((n / h : ℕ) : ℝ) * hm2 - ⟪v, x⟫_ℝ * hdiv

/-- The pair sums with coordinate 0 characterize P₄, including twice coordinate 0. -/
private lemma dual_of_integral {y : E4}
    (hy : ∀ v : Fin 4 → ℤ, (∑ i, v i) % 2 = 0 → ∃ m : ℤ, ⟪intVec v, y⟫_ℝ = (m : ℝ)) :
    y ∈ P4 := by
  have hp : ∀ i : Fin 4, ∃ m : ℤ, y i + y 0 = (m : ℝ) := by
    intro i
    let v : Fin 4 → ℤ := fun j => (if j = i then 1 else 0) + (if j = 0 then 1 else 0)
    obtain ⟨m, hm⟩ := hy v (by simp [v, Finset.sum_add_distrib])
    exact ⟨m, by simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, intVec, v,
      mul_add, Finset.sum_add_distrib] using hm⟩
  choose m hm using hp
  have h0 := hm 0
  have hcases : m 0 = 2 * (m 0 / 2) ∨ m 0 = 2 * (m 0 / 2) + 1 := by omega
  rcases hcases with he | ho
  · left
    refine ⟨fun i => m i - m 0 / 2, fun i => ?_⟩
    rw [he] at h0
    push_cast only [Int.cast_mul, Int.cast_ofNat, Int.cast_sub] at h0 ⊢
    linarith [hm i]
  · right
    refine ⟨fun i => m i - m 0 / 2 - 1, fun i => ?_⟩
    rw [ho] at h0
    push_cast only [Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_add, Int.cast_one] at h0 ⊢
    linarith [hm i]

/-- The evaluation of the three Cramer coordinates used by sec2GroupedCoeff. -/
def cramerEval (B : Matrix (Fin 3) (Fin 3) ℤ) (rhs u : Fin 3 → ℤ) : ℤ :=
  let detB := det3 B
  let c00 := B 1 1 * B 2 2 - B 1 2 * B 2 1
  let c01 := -(B 1 0 * B 2 2 - B 1 2 * B 2 0)
  let c02 := B 1 0 * B 2 1 - B 1 1 * B 2 0
  let c10 := -(B 0 1 * B 2 2 - B 0 2 * B 2 1)
  let c11 := B 0 0 * B 2 2 - B 0 2 * B 2 0
  let c12 := -(B 0 0 * B 2 1 - B 0 1 * B 2 0)
  let c20 := B 0 1 * B 1 2 - B 0 2 * B 1 1
  let c21 := -(B 0 0 * B 1 2 - B 0 2 * B 1 0)
  let c22 := B 0 0 * B 1 1 - B 0 1 * B 1 0
  let i0 := (c00 * rhs 0 + c01 * rhs 1 + c02 * rhs 2) / detB
  let i1 := (c10 * rhs 0 + c11 * rhs 1 + c12 * rhs 2) / detB
  let i2 := (c20 * rhs 0 + c21 * rhs 1 + c22 * rhs 2) / detB
  i0 * u 0 + i1 * u 1 + i2 * u 2

-- The checker uses the cofactor matrix, so recover a from Bᵀ a.
-- For a Gram matrix the reversed indices follow by commuting the dot product.
private lemma cramerEval_eq {B : Matrix (Fin 3) (Fin 3) ℤ} (hd : det3 B ≠ 0)
    (a u : Fin 3 → ℤ) :
    cramerEval B (fun s => ∑ r, B r s * a r) u = ∑ r, a r * u r := by
  unfold cramerEval
  simp only [Fin.sum_univ_three]
  have div_eq : ∀ x y : ℤ, x = det3 B * y → x / det3 B = y :=
    fun x y h => h ▸ Int.mul_ediv_cancel_left y hd
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (· * u 0) (div_eq _ _ ?_))
    (congrArg (· * u 1) (div_eq _ _ ?_))) (congrArg (· * u 2) (div_eq _ _ ?_))
  all_goals unfold det3; ring

def lineIndex (W v : Fin 4 → ℤ) : ℤ := dot4 v W / 2

def sectionPhase (W : Fin 4 → ℤ) (b : Fin 3 → Fin 4 → ℤ) (b4 : Fin 4 → ℤ)
    (u : Fin 3 → ℤ) (v : Fin 4 → ℤ) : ℤ :=
  cramerEval (Matrix.of fun r s => dot4 (b r) (b s))
    (fun s => dot4 (b s) (fun i => v i - lineIndex W v * b4 i)) u

lemma grouped_expand (W : Fin 4 → ℤ) (b : Fin 3 → Fin 4 → ℤ) (b4 : Fin 4 → ℤ)
    (h : ℕ) (u : Fin 3 → ℤ) (c : ℕ) (l : ℤ) (m : ℕ) :
    sec2GroupedCoeff W b b4 h u c l m =
      ∑ v ∈ d4Box5, if (lineIndex W v).natAbs = c * m then
        cTable v * ramanujanSum h (sectionPhase W b b4 u v + lineIndex W v / c * l)
      else 0 := by rfl

lemma lineIndex_bound {W v : Fin 4 → ℤ} (hW : CanonicalDirW W 336) (hv : v ∈ d4Box5) :
    (lineIndex W v).natAbs ≤ 50 := by
  have hv30 := (Finset.mem_filter.mp hv).2.2
  have hw336 : ∑ i, W i ^ 2 ≤ 336 := by
    simpa [dot4, sq] using hW.2.2.2.2.2.2.1
  have hsq : dot4 v W ^ 2 ≤ 30 * 336 :=
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v W).trans
      (mul_le_mul hv30 hw336 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by decide))
  have hr : -100 ≤ dot4 v W ∧ dot4 v W ≤ 100 := by
    constructor <;> by_contra! hf <;> nlinarith
  unfold lineIndex
  omega

private lemma twice_index {W v : Fin 4 → ℤ} (hW : CanonicalDirW W 336)
    (hv : (∑ i, v i) % 2 = 0) : dot4 v W = 2 * lineIndex W v := by
  have hpar := hW.2.2.2.2.2.2.2.1
  have heq : dot4 v W = (∑ i, v i) * (W 0 % 2) + 2 * ∑ i, v i * (W i / 2) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hw : W i = W 0 % 2 + 2 * (W i / 2) := by have := hpar i; omega
    linear_combination v i * hw
  have hsum : (∑ i, v i) = 2 * ((∑ i, v i) / 2) := by omega
  have hd : 2 ∣ dot4 v W := by
    rw [heq, hsum]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_right _ _)
  exact (Int.mul_ediv_cancel' hd).symm

/-- Recover the integral section phase for every checkerboard vector, including
those outside the coefficient table which test exact order. -/
lemma line_phase {W v : Fin 4 → ℤ} {b : Fin 3 → Fin 4 → ℤ} {b4 : Fin 4 → ℤ}
    {x : E4} {h : ℕ} {u : Fin 3 → ℤ}
    (hW : CanonicalDirW W 336) (hb : IsSectionBasis W b)
    (hb4_even : (∑ i : Fin 4, b4 i) % 2 = 0) (hb4_W : dot4 b4 W = 2)
    (hu : ∀ r : Fin 3, ∃ m : ℤ, (h : ℝ) * ⟪intVec (b r), x⟫_ℝ = (u r : ℝ) + (h : ℝ) * (m : ℝ))
    (hv : (∑ i, v i) % 2 = 0) :
    ∃ z : ℤ, (h : ℝ) * ⟪intVec v, x⟫_ℝ =
      (sectionPhase W b b4 u v : ℝ) + h * (z : ℝ) +
      (lineIndex W v : ℝ) * ((h : ℝ) * ⟪intVec b4, x⟫_ℝ) := by
  let k := lineIndex W v
  let w := fun i => v i - k * b4 i
  have hw : (∑ i, w i) % 2 = 0 := by
    simp only [w, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Int.sub_emod, Int.mul_emod, hv, hb4_even]
    simp
  have hperp : dot4 w W = 0 := by
    have heq : dot4 w W = dot4 v W - k * dot4 b4 W := by
      unfold dot4
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by dsimp [w]; ring
    rw [heq, hb4_W, twice_index hW hv]
    dsimp [k]; ring
  have hW' : CanonicalDirW W (dot4 W W) :=
    ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2.1,
      le_rfl, hW.2.2.2.2.2.2.2⟩
  obtain ⟨a, ha⟩ := section_basis_span_D4_perp hb hW' w hw hperp
  let B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun r s => dot4 (b r) (b s)
  have heval : sectionPhase W b b4 u v = ∑ r, a r * u r := by
    change cramerEval B (fun s => dot4 (b s) w) u = _
    have hrhs : (fun s => dot4 (b s) w) = fun s => ∑ r, B r s * a r := by
      funext s
      rw [ha]
      simp only [B, Matrix.of_apply, dot4, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hd : det3 B ≠ 0 := ne_of_gt (hb.2.symm ▸ hW.2.2.2.2.2.1)
    rw [hrhs, cramerEval_eq hd]
  have hvcomb : intVec v = (∑ r, (a r : ℝ) • intVec (b r)) + (k : ℝ) • intVec b4 := by
    ext i
    have hi : v i = (∑ r, a r * b r i) + k * b4 i := sub_eq_iff_eq_add.mp (congrFun ha i)
    simp [WithLp.ofLp_sum, Finset.sum_apply, intVec, hi]
  choose m hm using hu
  refine ⟨∑ r, a r * m r, ?_⟩
  rw [heval, hvcomb, inner_add_left, sum_inner, mul_add, Finset.mul_sum]
  have hterm : ∀ r, (h : ℝ) * ⟪(a r : ℝ) • intVec (b r), x⟫_ℝ =
      ((a r * u r : ℤ) : ℝ) + h * ((a r * m r : ℤ) : ℝ) := by
    intro r
    rw [real_inner_smul_left, mul_left_comm, hm]
    push_cast; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Int.cast_sum, Int.cast_sum, real_inner_smul_left]
  dsimp [k]; ring

/-- Multiply the section identity by the quotient of orders. -/
lemma line_numerator {n h M : ℕ} {a k j z : ℤ} {t θ : ℝ}
    (hn : n = h * M) (ha : (n : ℝ) * θ = (a : ℝ))
    (ht : (h : ℝ) * t = (j : ℝ) + h * (z : ℝ) + (k : ℝ) * (h * θ)) :
    (n : ℝ) * t = (((M : ℤ) * (j + h * z) + k * a : ℤ) : ℝ) := by
  subst n
  push_cast at ha ⊢
  linear_combination (M : ℝ) * ht + (k : ℝ) * ha

/-- Exact torus order forces the numerator along the fourth basis vector
to be coprime to the quotient of the orders. A shared prime would give
integral pairings on all of D₄ at the smaller order n/p. -/
lemma exact_line_order {n h M : ℕ} {x : E4} {A : ℤ} {θ : ℝ}
    (hord : TorusOrder x n) (hn : n = h * M) (ha : (n : ℝ) * θ = (A : ℝ))
    (hphase : ∀ v : Fin 4 → ℤ, (∑ i, v i) % 2 = 0 →
      ∃ j z k : ℤ, (h : ℝ) * ⟪intVec v, x⟫_ℝ =
        (j : ℝ) + h * (z : ℝ) + (k : ℝ) * (h * θ)) :
    A.natAbs.Coprime M := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpm
  have hpn : p ∣ n := hn.symm ▸ dvd_mul_of_dvd_right hpm h
  apply hord.2.2 (n / p) (Nat.div_pos (Nat.le_of_dvd hord.1 hpn) hp.pos)
    (Nat.div_lt_self hord.1 hp.one_lt)
  apply dual_of_integral
  intro v hv
  obtain ⟨j, z, k, ht⟩ := hphase v hv
  have hnum := line_numerator hn ha ht
  have hd : (p : ℤ) ∣ (M : ℤ) * (j + h * z) + k * A :=
    dvd_add (dvd_mul_of_dvd_left (by exact_mod_cast hpm) _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hpa) _)
  obtain ⟨m, hm⟩ := hd
  refine ⟨m, ?_⟩
  rw [hm, Int.cast_mul, Int.cast_natCast] at hnum
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr hp.ne_zero)
  rw [inner_smul_right, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hpn, hnum]

end AllOrdersGap.Sec2LineSoundness
