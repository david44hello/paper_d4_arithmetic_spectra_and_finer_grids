-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HalfIntegralGap.Statements
public import HalfIntegralGap.LatticeCommon
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.PSeries

/-!
# Section 2 (Parts 2–3): Discriminant Gauss Sum, Local Classification, and Large Covolumes

Proves:
1. `sec2_finite_quad_classification`: For any maximal even integral rank-4 lattice `M`
   of integer covolume `d ∈ {1..32}` (`det G = d²`, no proper even integral superlattice
   inside `M*`), `d ∈ {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 30, 31}`, and when `d = p` is an
   odd prime, `∀ w ∈ M*, p • w ∈ M` and `√p M*` is even integral of covolume `p`.
2. `sec2_hermite_primes`: Using `G_LatticeMinBounds` and `min(2M*) ≥ 1`, excludes `p = 17`,
   identifies `M ≅ D₄` at `d = 2`, and proves `min(√p M*) = 4` at `p = 11, 13`.
3. `sec2_unoccupied_density_bound`: Every translation-bounded counting measure `Z` in `ℝ⁴`
   with Fourier transform `σ δ₀` on the open unit ball (`σ > 0`) satisfies `π² / 27 ≤ σ`,
   and `16 / d - 1 / 2 < π² / 27` for all `d ≥ 19`.
-/

@[expose] public section
noncomputable section

namespace HalfIntegralGap.Sec2Discriminant

open Real MeasureTheory Filter FourierTransform HalfIntegralGap.LatticeCommon
open scoped InnerProductSpace Matrix SchwartzMap Classical ContDiff Topology

/-- `b` generates a maximal even integral rank-4 lattice: no vector `w ∈ M* \ M` has
even integer squared norm. -/
def MaximalEvenLattice (b : Fin 4 → E4) : Prop :=
  EvenIntegralBasis b ∧
  ∀ w ∈ dualLattice b, (∃ m : ℤ, ‖w‖ ^ 2 = 2 * (m : ℝ)) → w ∈ latticeSpan b

/-- Scaled unit-gap condition `Ẑ = σ δ₀` on the open unit ball. -/
def ScaledUnitGap (Z : Config) (σ : ℝ) : Prop :=
  ∀ f : 𝓢(E4, ℂ), HasCompactSupport f → tsupport f ⊆ Metric.ball (0 : E4) 1 →
    HasSum (fun i : Z.Site => (𝓕 f) (Z.pos i)) ((σ : ℂ) * f 0)

private lemma evenIntegral_inner (b : Fin 4 → E4) (hb : EvenIntegralBasis b)
    {u v : E4} (hu : u ∈ latticeSpan b) (hv : v ∈ latticeSpan b) :
    ∃ m : ℤ, ⟪u, v⟫_ℝ = (m : ℝ) := by
  obtain ⟨n₁, rfl⟩ := hu
  obtain ⟨n₂, rfl⟩ := hv
  choose g hg using hb.2.2
  refine ⟨∑ i : Fin 4, ∑ j : Fin 4, n₁ i * n₂ j * g i j, ?_⟩
  unfold latticeShift
  rw [sum_inner, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, hg i j]
  push_cast; ring

private lemma evenIntegral_norm_sq (b : Fin 4 → E4) (hb : EvenIntegralBasis b)
    {v : E4} (hv : v ∈ latticeSpan b) :
    ∃ m : ℤ, ‖v‖ ^ 2 = 2 * (m : ℝ) := by
  obtain ⟨n, rfl⟩ := hv
  choose d hd using hb.2.1
  choose g hg using hb.2.2
  refine ⟨(∑ i : Fin 4, n i ^ 2 * d i) +
      ∑ i : Fin 4, ∑ j : Fin 4, if i < j then n i * n j * g i j else 0, ?_⟩
  rw [← real_inner_self_eq_norm_sq]
  unfold latticeShift
  rw [sum_inner]
  have h1 : ∑ i : Fin 4, ⟪(n i : ℝ) • b i, ∑ j : Fin 4, (n j : ℝ) • b j⟫_ℝ =
      ∑ i : Fin 4, ∑ j : Fin 4, (n i : ℝ) * (n j : ℝ) * ⟪b i, b j⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  rw [h1]
  have hsplit : ∀ (f : Fin 4 → Fin 4 → ℝ), (∀ i j, f i j = f j i) →
      ∑ i : Fin 4, ∑ j : Fin 4, f i j =
        (∑ i : Fin 4, f i i) + 2 * ∑ i : Fin 4, ∑ j : Fin 4, if i < j then f i j else 0 := by
    intro f hsym
    have hdiag : ∀ i j : Fin 4, f i j =
        (if i = j then f i j else 0) + (if i < j then f i j else 0) +
        (if j < i then f i j else 0) := fun i j => by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [hlt.ne, hlt, not_lt_of_gt hlt]
      · simp
      · simp [hgt.ne', hgt, not_lt_of_gt hgt]
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [hdiag i j]
    simp only [Finset.sum_add_distrib]
    have hD : ∑ i : Fin 4, ∑ j : Fin 4, (if i = j then f i j else 0) = ∑ i : Fin 4, f i i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    have hL : ∑ i : Fin 4, ∑ j : Fin 4, (if j < i then f i j else 0) =
        ∑ i : Fin 4, ∑ j : Fin 4, (if i < j then f i j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i]
    rw [hD, hL]; ring
  rw [hsplit (fun i j => (n i : ℝ) * (n j : ℝ) * ⟪b i, b j⟫_ℝ) (fun i j => by
    rw [real_inner_comm]; ring)]
  push_cast
  have hA : ∑ i : Fin 4, (n i : ℝ) * (n i : ℝ) * ⟪b i, b i⟫_ℝ =
      2 * ∑ i : Fin 4, (n i : ℝ) ^ 2 * (d i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_self_eq_norm_sq, hd i]; ring
  have hB : ∑ i : Fin 4, ∑ j : Fin 4, (if i < j then (n i : ℝ) * (n j : ℝ) * ⟪b i, b j⟫_ℝ else 0) =
      ∑ i : Fin 4, ∑ j : Fin 4, if i < j then (n i : ℝ) * (n j : ℝ) * (g i j : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [hg i j]
  rw [hA, hB]; ring

private lemma latticeShift_ne_zero {b : Fin 4 → E4} (hb : LinearIndependent ℝ b)
    {c : Fin 4 → ℤ} (hc : c ≠ 0) : latticeShift b c ≠ 0 := by
  intro h0
  apply hc
  ext i
  have hi := Fintype.linearIndependent_iff.mp hb (fun j => (c j : ℝ)) h0 i
  exact Int.cast_eq_zero.mp hi

private lemma e4_integral_prod (f : Fin 4 → ℝ → ℂ) :
    (∫ x : E4, ∏ k : Fin 4, f k (x k)) = ∏ k : Fin 4, ∫ t : ℝ, f k t := by
  have hmp := (PiLp.volume_preserving_toLp (Fin 4))
  rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding
    (fun x : E4 => ∏ k : Fin 4, f k (x k))]
  change (∫ x : Fin 4 → ℝ, ∏ k : Fin 4, f k (x k) ∂(Measure.pi fun _ : Fin 4 => volume)) = _
  exact integral_fintype_prod_eq_prod f

private lemma continuous_finset_sum' {α ι E : Type*} [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum' {α ι E : Type*} {l : Filter α}
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → α → E} {a : ι → E} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert b t hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma summable_fintype_prod_fin : ∀ (k : ℕ) (f : Fin k → ℤ → ℝ),
    (∀ j, 0 ≤ fun n => f j n) → (∀ j, Summable (f j)) →
    Summable (fun n : Fin k → ℤ => ∏ j : Fin k, f j (n j)) := by
  intro k
  induction k with
  | zero =>
    intro f _ _
    exact summable_of_ne_finset_zero (s := Finset.univ) fun x hx => (hx (Finset.mem_univ x)).elim
  | succ k ih =>
    intro f hnn hsum
    let eZ : ℤ × (Fin k → ℤ) ≃ (Fin (k + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun n => (n 0, fun j => n j.succ)
        left_inv := fun ⟨n₀, n'⟩ => by ext <;> simp
        right_inv := fun n => by ext j; refine Fin.cases ?_ ?_ j <;> simp }
    rw [← eZ.summable_iff]
    have hprod : ((fun n : Fin (k + 1) → ℤ => ∏ j : Fin (k + 1), f j (n j)) ∘ ⇑eZ) =
        fun p : ℤ × (Fin k → ℤ) => f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j) := by
      funext ⟨n₀, n'⟩; dsimp only [Function.comp_apply]; rw [Fin.prod_univ_succ]; rfl
    rw [hprod]
    exact (hsum 0).mul_of_nonneg (ih (fun j => f j.succ) (fun j => hnn j.succ) (fun j => hsum j.succ))
      (fun n => hnn 0 n) (fun n' => Finset.prod_nonneg fun j _ => hnn j.succ (n' j))

/-! ## §2.2 Finite Anisotropic Quadratic Groups and Local Classification -/

private def e1 (x : AddCircle (1 : ℝ)) : ℂ :=
  Quotient.liftOn' x (fun r : ℝ => Complex.exp (2 * π * Complex.I * (r : ℂ))) fun r₁ r₂ h => by
    rw [QuotientAddGroup.leftRel_apply] at h
    obtain ⟨k, hk⟩ := h
    simp only [zsmul_eq_mul, mul_one] at hk
    have hr : (r₂ : ℂ) = (r₁ : ℂ) + (k : ℂ) := by
      have : r₂ = r₁ + (k : ℝ) := by linarith
      exact_mod_cast this
    rw [hr, mul_add, Complex.exp_add]
    have hk1 : Complex.exp (2 * π * Complex.I * (k : ℂ)) = 1 := by
      rw [mul_comm (2 * π * Complex.I) (k : ℂ)]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hk1, mul_one]

private lemma e1_coe (r : ℝ) :
    e1 (r : AddCircle (1 : ℝ)) = Complex.exp (2 * π * Complex.I * (r : ℂ)) := rfl

private lemma e1_zero : e1 0 = 1 := by
  change e1 ((0 : ℝ) : AddCircle (1 : ℝ)) = 1
  rw [e1_coe]; simp

private lemma e1_add (x y : AddCircle (1 : ℝ)) : e1 (x + y) = e1 x * e1 y := by
  induction x using QuotientAddGroup.induction_on with
  | H r₁ =>
    induction y using QuotientAddGroup.induction_on with
    | H r₂ =>
      change e1 ((r₁ + r₂ : ℝ) : AddCircle (1 : ℝ)) = e1 (r₁ : AddCircle (1 : ℝ)) * e1 (r₂ : AddCircle (1 : ℝ))
      simp only [e1_coe, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma e1_nsmul (n : ℕ) (x : AddCircle (1 : ℝ)) : e1 (n • x) = (e1 x) ^ n := by
  induction n with
  | zero => simp [e1_zero]
  | succ n ih => rw [succ_nsmul, e1_add, ih, pow_succ]

private lemma e1_half : e1 ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = -1 := by
  rw [e1_coe]
  have h : 2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) = (π : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

private lemma e1_eq_one_iff (x : AddCircle (1 : ℝ)) : e1 x = 1 ↔ x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [e1_coe, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      have hr : r = (k : ℝ) := by
        have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hC : (r : ℂ) = (k : ℂ) := by
          apply mul_left_cancel₀ hpi
          linear_combination hk
        exact_mod_cast hC
      change (r : AddCircle (1 : ℝ)) = (0 : ℝ)
      rw [QuotientAddGroup.eq, add_zero]
      refine ⟨-k, ?_⟩
      simp [zsmul_eq_mul, hr]
    · intro h0
      change (r : AddCircle (1 : ℝ)) = (0 : ℝ) at h0
      rw [QuotientAddGroup.eq, add_zero] at h0
      obtain ⟨k, hk⟩ := h0
      simp only [zsmul_eq_mul, mul_one] at hk
      refine ⟨-k, ?_⟩
      have hr : (r : ℂ) = -(k : ℂ) := by
        have : r = -(k : ℝ) := by linarith
        exact_mod_cast this
      rw [hr]; push_cast; ring

private lemma addCircle_two_torsion {x : AddCircle (1 : ℝ)} (h : (2 : ℕ) • x = 0) :
    x = 0 ∨ x = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    have h2 : ((2 * r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      simpa [two_nsmul, ← QuotientAddGroup.mk_add, two_mul] using h
    have he1 : e1 ((2 * r : ℝ) : AddCircle (1 : ℝ)) = 1 := by rw [h2, e1_zero]
    rw [e1_coe, Complex.exp_eq_one_iff] at he1
    obtain ⟨k, hk⟩ := he1
    have h2r : 2 * r = (k : ℝ) := by
      have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hC : ((2 * r : ℝ) : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi (by linear_combination hk)
      exact_mod_cast hC
    rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      rw [← e1_eq_one_iff, e1_coe, Complex.exp_eq_one_iff]
      refine ⟨m, ?_⟩
      have hr : r = (m : ℝ) := by
        have : (k : ℝ) = 2 * (m : ℝ) := by rw [hm]; push_cast; ring
        linarith
      rw [hr]; push_cast; ring
    · right
      have hsub : ((r - 1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [← e1_eq_one_iff, e1_coe, Complex.exp_eq_one_iff]
        refine ⟨m, ?_⟩
        have hr : r - 1 / 2 = (m : ℝ) := by
          have : (k : ℝ) = 2 * (m : ℝ) + 1 := by rw [hm]; push_cast; ring
          linarith
        rw [hr]; push_cast; ring
      have heq : (r : AddCircle (1 : ℝ)) - ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := hsub
      exact sub_eq_zero.mp heq

private lemma addCircle_four_torsion {x : AddCircle (1 : ℝ)} (h : (4 : ℕ) • x = 0) :
    ∃ k : Fin 4, x = k.val • ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    have h4 : ((4 * r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      have hm := (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).map_nsmul 4 r
      change ((4 • r : ℝ) : AddCircle (1 : ℝ)) = (4 : ℕ) • (r : AddCircle (1 : ℝ)) at hm
      rw [nsmul_eq_mul, h] at hm
      simpa using hm
    have he1 : e1 ((4 * r : ℝ) : AddCircle (1 : ℝ)) = 1 := by rw [h4, e1_zero]
    rw [e1_coe, Complex.exp_eq_one_iff] at he1
    obtain ⟨m, hm⟩ := he1
    have h4r : 4 * r = (m : ℝ) := by
      have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hC : ((4 * r : ℝ) : ℂ) = (m : ℂ) := mul_left_cancel₀ hpi (by linear_combination hm)
      exact_mod_cast hC
    have hmod_nn : 0 ≤ m % 4 := Int.emod_nonneg m (by norm_num)
    have hmod_lt : m % 4 < 4 := Int.emod_lt_of_pos m (by norm_num)
    refine ⟨⟨(m % 4).toNat, by omega⟩, ?_⟩
    have hk_eq : (((m % 4).toNat : ℕ) : ℝ) = ((m % 4 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hmod_nn
    have hsub : ((r - ((m % 4).toNat : ℝ) * (1 / 4) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [← e1_eq_one_iff, e1_coe, Complex.exp_eq_one_iff]
      refine ⟨m / 4, ?_⟩
      have hdiv : (m : ℝ) = 4 * ((m / 4 : ℤ) : ℝ) + ((m % 4 : ℤ) : ℝ) := by
        have hR : (4 * (m / 4) + m % 4 : ℤ) = m := Int.mul_ediv_add_emod m 4
        exact_mod_cast hR.symm
      have hr : r - ((m % 4).toNat : ℝ) * (1 / 4) = ((m / 4 : ℤ) : ℝ) := by
        rw [hk_eq]; linarith
      rw [hr]; push_cast; ring
    have hnsmul : ((m % 4).toNat : ℕ) • ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) =
        ((((m % 4).toNat : ℝ) * (1 / 4) : ℝ) : AddCircle (1 : ℝ)) := by
      have hm' := (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).map_nsmul (m % 4).toNat (1 / 4 : ℝ)
      change (((m % 4).toNat • (1 / 4 : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
        ((m % 4).toNat : ℕ) • ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) at hm'
      rw [nsmul_eq_mul] at hm'
      exact hm'.symm
    rw [hnsmul]
    exact sub_eq_zero.mp hsub

private lemma addCircle_p_torsion_equiv {p : ℕ} [Fact p.Prime] :
    ∃ (φ : ZMod p →+ AddCircle (1 : ℝ)),
      Function.Injective φ ∧
      (∀ k : ZMod p, φ k = (((k.val : ℝ) / (p : ℝ) : ℝ) : AddCircle (1 : ℝ))) ∧
      (∀ x : AddCircle (1 : ℝ), p • x = 0 → ∃ k : ZMod p, φ k = x) := by
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
  let f : ZMod p → AddCircle (1 : ℝ) := fun k => (((k.val : ℝ) / (p : ℝ) : ℝ) : AddCircle (1 : ℝ))
  have hf_add : ∀ a b : ZMod p, f (a + b) = f a + f b := fun a b => by
    dsimp only [f]
    rw [← QuotientAddGroup.mk_add]
    apply sub_eq_zero.mp
    change ((((a + b).val : ℝ) / p - ((a.val : ℝ) / p + (b.val : ℝ) / p) : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [← e1_eq_one_iff, e1_coe, Complex.exp_eq_one_iff]
    have hdvd : (p : ℤ) ∣ (((a + b).val : ℤ) - ((a.val : ℤ) + (b.val : ℤ))) := by
      rw [ZMod.val_add]
      have hdiv : p * ((a.val + b.val) / p) + (a.val + b.val) % p = a.val + b.val :=
        Nat.div_add_mod (a.val + b.val) p
      refine ⟨-(((a.val + b.val) / p : ℕ) : ℤ), ?_⟩
      have hZ : (p : ℤ) * (((a.val + b.val) / p : ℕ) : ℤ) + (((a.val + b.val) % p : ℕ) : ℤ) =
          (a.val : ℤ) + (b.val : ℤ) := by exact_mod_cast hdiv
      linarith
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨m, ?_⟩
    have hmR : (((a + b).val : ℝ) - ((a.val : ℝ) + (b.val : ℝ))) = (p : ℝ) * (m : ℝ) := by
      exact_mod_cast hm
    have hdiv : ((a + b).val : ℝ) / p - ((a.val : ℝ) / p + (b.val : ℝ) / p) = (m : ℝ) := by
      field_simp [hpR]; linarith
    rw [hdiv]; push_cast; ring
  let φ : ZMod p →+ AddCircle (1 : ℝ) :=
    { toFun := f
      map_zero' := by simp [f]
      map_add' := hf_add }
  refine ⟨φ, ?_, fun k => rfl, ?_⟩
  · intro a b hab
    have hsub : f a - f b = 0 := sub_eq_zero.mpr hab
    change ((((a.val : ℝ) / p - (b.val : ℝ) / p : ℝ) : AddCircle (1 : ℝ))) = 0 at hsub
    rw [← e1_eq_one_iff, e1_coe, Complex.exp_eq_one_iff] at hsub
    obtain ⟨m, hm⟩ := hsub
    have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hC : (((a.val : ℝ) / p - (b.val : ℝ) / p : ℝ) : ℂ) = (m : ℂ) :=
      mul_left_cancel₀ hpi (by linear_combination hm)
    have hR : (a.val : ℝ) / p - (b.val : ℝ) / p = (m : ℝ) := by exact_mod_cast hC
    have hZ : (a.val : ℤ) - (b.val : ℤ) = (p : ℤ) * m := by
      have : (a.val : ℝ) - (b.val : ℝ) = (p : ℝ) * (m : ℝ) := by field_simp [hpR] at hR; linarith
      exact_mod_cast this
    have ha_lt : (a.val : ℤ) < (p : ℤ) := by exact_mod_cast a.val_lt
    have hb_lt : (b.val : ℤ) < (p : ℤ) := by exact_mod_cast b.val_lt
    have hm0 : m = 0 := by nlinarith
    have hval : a.val = b.val := by
      have : (a.val : ℤ) = (b.val : ℤ) := by rw [hm0, mul_zero] at hZ; linarith
      exact_mod_cast this
    exact ZMod.val_injective p hval
  · intro x hx
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      have hpr : ((p * r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        have hm := (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).map_nsmul p r
        change ((p • r : ℝ) : AddCircle (1 : ℝ)) = p • (r : AddCircle (1 : ℝ)) at hm
        rw [nsmul_eq_mul, hx] at hm
        exact hm
      rw [← e1_eq_one_iff, e1_coe, Complex.exp_eq_one_iff] at hpr
      obtain ⟨m, hm⟩ := hpr
      have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hC : ((p * r : ℝ) : ℂ) = (m : ℂ) := mul_left_cancel₀ hpi (by linear_combination hm)
      have hR : (p : ℝ) * r = (m : ℝ) := by exact_mod_cast hC
      refine ⟨(m : ZMod p), ?_⟩
      change (((((m : ZMod p).val : ℝ) / p : ℝ) : AddCircle (1 : ℝ))) = (r : AddCircle (1 : ℝ))
      apply sub_eq_zero.mp
      change (((((m : ZMod p).val : ℝ) / p - r : ℝ) : AddCircle (1 : ℝ))) = 0
      rw [← e1_eq_one_iff, e1_coe, Complex.exp_eq_one_iff]
      have hdvd : (p : ℤ) ∣ ((((m : ZMod p).val : ℤ) - m)) := by
        have hcast : (((((m : ZMod p).val : ℤ) - m : ℤ) : ZMod p)) = 0 := by simp
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      have hqR : (((m : ZMod p).val : ℝ) - (m : ℝ)) = (p : ℝ) * (q : ℝ) := by exact_mod_cast hq
      have hdiv : ((m : ZMod p).val : ℝ) / p - r = (q : ℝ) := by
        field_simp [hpR]; linarith
      rw [hdiv]; push_cast; ring

private structure AnisoQuadGroup (A : Type*) [AddCommGroup A] [Fintype A] where
  q : A → AddCircle (1 : ℝ)
  B : A →+ A →+ AddCircle (1 : ℝ)
  B_symm : ∀ a b, B a b = B b a
  q_add : ∀ a b, q (a + b) = q a + q b + B a b
  q_nsmul : ∀ (n : ℕ) (a : A), q (n • a) = (n ^ 2) • q a
  two_q : ∀ a, (2 : ℕ) • q a = B a a
  B_nondeg : ∀ a, (∀ b, B a b = 0) → a = 0
  q_aniso : ∀ a, q a = 0 → a = 0

private def AnisoQuadGroup.gaussSum {A : Type*} [AddCommGroup A] [Fintype A]
    (Q : AnisoQuadGroup A) : ℂ :=
  ∑ a : A, e1 (Q.q a)

private lemma AnisoQuadGroup.q_zero {A : Type*} [AddCommGroup A] [Fintype A]
    (Q : AnisoQuadGroup A) : Q.q 0 = 0 := by
  have := Q.q_nsmul 0 0
  simpa using this

private lemma AnisoQuadGroup.B_nsmul_left {A : Type*} [AddCommGroup A] [Fintype A]
    (Q : AnisoQuadGroup A) (n : ℕ) (a b : A) : Q.B (n • a) b = n • Q.B a b := by
  rw [Q.B_symm, map_nsmul, Q.B_symm]

private lemma AnisoQuadGroup.B_zsmul_left {A : Type*} [AddCommGroup A] [Fintype A]
    (Q : AnisoQuadGroup A) (n : ℤ) (a b : A) : Q.B (n • a) b = n • Q.B a b := by
  rw [Q.B_symm, map_zsmul, Q.B_symm]

private lemma AnisoQuadGroup.B_zero_left {A : Type*} [AddCommGroup A] [Fintype A]
    (Q : AnisoQuadGroup A) (b : A) : Q.B 0 b = 0 := by
  rw [Q.B_symm, map_zero]

private lemma AnisoQuadGroup.q_neg {A : Type*} [AddCommGroup A] [Fintype A]
    (Q : AnisoQuadGroup A) (a : A) : Q.q (-a) = Q.q a := by
  have h1 := Q.q_add a (-a)
  rw [add_neg_cancel, Q.q_zero, map_neg, ← Q.two_q a, two_nsmul] at h1
  have h2 : Q.q (-a) - Q.q a = 0 := by
    calc Q.q (-a) - Q.q a = Q.q a + Q.q (-a) + -(Q.q a + Q.q a) := by abel
      _ = 0 := h1.symm
  exact sub_eq_zero.mp h2

private lemma anisoQuadGroup_split {A : Type*} [AddCommGroup A] [Fintype A]
    (Q : AnisoQuadGroup A) {m n : ℕ} (hcard : Fintype.card A = m * n) (hcop : Nat.Coprime m n) :
    ∃ (Am An : AddSubgroup A) (_ : Fintype Am) (_ : Fintype An)
      (Qm : AnisoQuadGroup Am) (Qn : AnisoQuadGroup An),
      Fintype.card Am = m ∧ Fintype.card An = n ∧
      Q.gaussSum = Qm.gaussSum * Qn.gaussSum ∧
      (∀ a : Am, m • a = 0) ∧ (∀ a : An, n • a = 0) := by
  have hmn : ∀ a : A, (m * n) • a = 0 := fun a => by
    rw [← hcard]; exact addOrderOf_dvd_iff_nsmul_eq_zero.mp addOrderOf_dvd_card
  let Am : AddSubgroup A :=
    { carrier := {a | m • a = 0}
      add_mem' := fun {a b} ha hb => by change m • (a + b) = 0; rw [smul_add, ha, hb, add_zero]
      zero_mem' := by change m • (0 : A) = 0; simp
      neg_mem' := fun {a} ha => by change m • (-a) = 0; rw [smul_neg, ha, neg_zero] }
  let An : AddSubgroup A :=
    { carrier := {a | n • a = 0}
      add_mem' := fun {a b} ha hb => by change n • (a + b) = 0; rw [smul_add, ha, hb, add_zero]
      zero_mem' := by change n • (0 : A) = 0; simp
      neg_mem' := fun {a} ha => by change n • (-a) = 0; rw [smul_neg, ha, neg_zero] }
  have hbez : (Nat.gcdA m n) * (m : ℤ) + (Nat.gcdB m n) * (n : ℤ) = 1 := by
    have h := Nat.gcd_eq_gcd_ab m n
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    linarith
  let u : ℤ := Nat.gcdA m n
  let v : ℤ := Nat.gcdB m n
  have hAm_zsmul : ∀ a ∈ Am, (m : ℤ) • a = 0 := fun a ha => by
    have ha' : m • a = 0 := ha; rwa [natCast_zsmul]
  have hAn_zsmul : ∀ a ∈ An, (n : ℤ) • a = 0 := fun a ha => by
    have ha' : n • a = 0 := ha; rwa [natCast_zsmul]
  have hmn_zsmul : ∀ a : A, ((m : ℤ) * (n : ℤ)) • a = 0 := fun a => by
    have := hmn a
    rwa [← natCast_zsmul, Nat.cast_mul] at this
  have hproj_m : ∀ a : A, (v * (n : ℤ)) • a ∈ Am := fun a => by
    change m • ((v * (n : ℤ)) • a) = 0
    rw [← natCast_zsmul, ← mul_zsmul]
    have hmul : (m : ℤ) * (v * (n : ℤ)) = v * ((m : ℤ) * (n : ℤ)) := by ring
    rw [hmul, mul_zsmul, hmn_zsmul, smul_zero]
  have hproj_n : ∀ a : A, (u * (m : ℤ)) • a ∈ An := fun a => by
    change n • ((u * (m : ℤ)) • a) = 0
    rw [← natCast_zsmul, ← mul_zsmul]
    have hmul : (n : ℤ) * (u * (m : ℤ)) = u * ((m : ℤ) * (n : ℤ)) := by ring
    rw [hmul, mul_zsmul, hmn_zsmul, smul_zero]
  let e : Am × An ≃ A :=
    { toFun := fun p => p.1.1 + p.2.1
      invFun := fun a => (⟨(v * (n : ℤ)) • a, hproj_m a⟩, ⟨(u * (m : ℤ)) • a, hproj_n a⟩)
      left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by
        apply Prod.ext <;> apply Subtype.ext
        · change (v * (n : ℤ)) • (a + b) = a
          rw [smul_add, mul_zsmul b v (n : ℤ), hAn_zsmul b hb, smul_zero, add_zero]
          have hv : v * (n : ℤ) = 1 - u * (m : ℤ) := by linarith
          rw [hv, sub_zsmul, one_zsmul, mul_zsmul a u (m : ℤ), hAm_zsmul a ha, smul_zero, neg_zero, add_zero]
        · change (u * (m : ℤ)) • (a + b) = b
          rw [smul_add, mul_zsmul a u (m : ℤ), hAm_zsmul a ha, smul_zero, zero_add]
          have hu : u * (m : ℤ) = 1 - v * (n : ℤ) := by linarith
          rw [hu, sub_zsmul, one_zsmul, mul_zsmul b v (n : ℤ), hAn_zsmul b hb, smul_zero, neg_zero, add_zero]
      right_inv := fun a => by
        change (v * (n : ℤ)) • a + (u * (m : ℤ)) • a = a
        rw [← add_zsmul]
        have : v * (n : ℤ) + u * (m : ℤ) = 1 := by linarith
        rw [this, one_zsmul] }
  have horth : ∀ a ∈ Am, ∀ b ∈ An, Q.B a b = 0 := fun a ha b hb => by
    have h1 : (m : ℤ) • Q.B a b = 0 := by
      rw [← Q.B_zsmul_left, hAm_zsmul a ha, Q.B_zero_left]
    have h2 : (n : ℤ) • Q.B a b = 0 := by
      rw [← map_zsmul, hAn_zsmul b hb, map_zero]
    calc Q.B a b = (1 : ℤ) • Q.B a b := (one_zsmul _).symm
      _ = (u * (m : ℤ) + v * (n : ℤ)) • Q.B a b := by rw [hbez]
      _ = u • ((m : ℤ) • Q.B a b) + v • ((n : ℤ) • Q.B a b) := by
          rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [h1, h2, smul_zero, smul_zero, add_zero]
  let : Fintype Am := Fintype.ofFinite Am
  let : Fintype An := Fintype.ofFinite An
  let Qm : AnisoQuadGroup Am :=
    { q := fun a => Q.q a.1
      B := { toFun := fun a => { toFun := fun b => Q.B a.1 b.1
                                 map_zero' := by simp
                                 map_add' := fun x y => by simp }
             map_zero' := by ext; simp
             map_add' := fun x y => by ext; simp }
      B_symm := fun a b => Q.B_symm a.1 b.1
      q_add := fun a b => Q.q_add a.1 b.1
      q_nsmul := fun k a => Q.q_nsmul k a.1
      two_q := fun a => Q.two_q a.1
      B_nondeg := fun a ha => by
        apply Subtype.ext
        apply Q.B_nondeg a.1
        intro x
        rw [← e.right_inv x]
        change Q.B a.1 ((e.symm x).1.1 + (e.symm x).2.1) = 0
        rw [map_add, horth a.1 a.2 (e.symm x).2.1 (e.symm x).2.2, add_zero]
        exact ha (e.symm x).1
      q_aniso := fun a ha => Subtype.ext (Q.q_aniso a.1 ha) }
  let Qn : AnisoQuadGroup An :=
    { q := fun a => Q.q a.1
      B := { toFun := fun a => { toFun := fun b => Q.B a.1 b.1
                                 map_zero' := by simp
                                 map_add' := fun x y => by simp }
             map_zero' := by ext; simp
             map_add' := fun x y => by ext; simp }
      B_symm := fun a b => Q.B_symm a.1 b.1
      q_add := fun a b => Q.q_add a.1 b.1
      q_nsmul := fun k a => Q.q_nsmul k a.1
      two_q := fun a => Q.two_q a.1
      B_nondeg := fun a ha => by
        apply Subtype.ext
        apply Q.B_nondeg a.1
        intro x
        rw [← e.right_inv x]
        change Q.B a.1 ((e.symm x).1.1 + (e.symm x).2.1) = 0
        rw [map_add, Q.B_symm a.1 (e.symm x).1.1,
          horth (e.symm x).1.1 (e.symm x).1.2 a.1 a.2, zero_add]
        exact ha (e.symm x).2
      q_aniso := fun a ha => Subtype.ext (Q.q_aniso a.1 ha) }
  have hprod_card : Fintype.card Am * Fintype.card An = m * n := by
    rw [← Fintype.card_prod, Fintype.card_congr e, hcard]
  have hcop_m : Nat.Coprime (Fintype.card Am) n := by
    refine Nat.coprime_of_dvd fun p hp hpA hpn => ?_
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hpA
    have hm0 : m • x = 0 := Subtype.ext (x.2)
    have hpdvd_m : p ∣ m := hx ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hm0
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpdvd_m hpn)
  have hcop_n : Nat.Coprime (Fintype.card An) m := by
    refine Nat.coprime_of_dvd fun p hp hpA hpm => ?_
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hpA
    have hn0 : n • x = 0 := Subtype.ext (x.2)
    have hpdvd_n : p ∣ n := hx ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn0
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpdvd_n)
  have hcard_Am : Fintype.card Am = m := by
    have h1 : Fintype.card Am ∣ m := hcop_m.dvd_of_dvd_mul_right ⟨Fintype.card An, hprod_card.symm⟩
    have h2 : m ∣ Fintype.card Am :=
      hcop_n.symm.dvd_of_dvd_mul_right ⟨n, by linarith⟩
    exact Nat.dvd_antisymm h1 h2
  have hcard_An : Fintype.card An = n := by
    have h1 : Fintype.card An ∣ n := hcop_n.dvd_of_dvd_mul_left ⟨Fintype.card Am, by linarith⟩
    have h2 : n ∣ Fintype.card An :=
      hcop_m.symm.dvd_of_dvd_mul_left ⟨m, by linarith⟩
    exact Nat.dvd_antisymm h1 h2
  have hsum : Q.gaussSum = Qm.gaussSum * Qn.gaussSum := by
    unfold AnisoQuadGroup.gaussSum
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change e1 (Q.q (a.1 + b.1)) = e1 (Q.q a.1) * e1 (Q.q b.1)
    rw [Q.q_add, horth a.1 a.2 b.1 b.2, add_zero, e1_add]
  exact ⟨Am, An, inferInstance, inferInstance, Qm, Qn, hcard_Am, hcard_An, hsum,
    fun a => Subtype.ext a.2, fun a => Subtype.ext a.2⟩

private lemma conic_solution_card {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    {u v c : ZMod p} (hu : u ≠ 0) (hv : v ≠ 0) (hc : c ≠ 0)
    (haniso : ∀ x y : ZMod p, u * x ^ 2 + v * y ^ 2 = 0 → x = 0 ∧ y = 0) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p => u * xy.1 ^ 2 + v * xy.2 ^ 2 = c).card =
      p + 1 := by
  have hp_card : Fintype.card (ZMod p) = p := ZMod.card p
  have hp_mod2 : Fintype.card (ZMod p) % 2 = 1 := by
    rw [hp_card]; obtain ⟨k, rfl⟩ := hp_odd; omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    obtain ⟨k, hk⟩ := hp_odd; omega
  -- Existence of one solution (x₀, y₀) via FiniteField.exists_root_sum_quadratic
  have hex : ∃ x₀ y₀ : ZMod p, u * x₀ ^ 2 + v * y₀ ^ 2 = c := by
    let f : Polynomial (ZMod p) := Polynomial.C u * Polynomial.X ^ 2 - Polynomial.C c
    let g : Polynomial (ZMod p) := Polynomial.C v * Polynomial.X ^ 2
    have hf : f.degree = 2 := by
      have h1 : (Polynomial.C u * Polynomial.X ^ 2).degree = 2 := by
        rw [Polynomial.degree_C_mul_X_pow 2 hu]; rfl
      have h2 : (Polynomial.C c).degree < (Polynomial.C u * Polynomial.X ^ 2).degree := by
        rw [h1]; exact (Polynomial.degree_C_le).trans_lt (by decide)
      rw [Polynomial.degree_sub_eq_left_of_degree_lt h2, h1]
    have hg : g.degree = 2 := by
      rw [Polynomial.degree_C_mul_X_pow 2 hv]; rfl
    obtain ⟨x₀, y₀, hxy⟩ := FiniteField.exists_root_sum_quadratic hf hg hp_mod2
    simp only [f, g, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at hxy
    exact ⟨x₀, y₀, by linear_combination hxy⟩
  obtain ⟨x₀, y₀, hxy₀⟩ := hex
  have hden_ne : ∀ t : ZMod p, u + v * t ^ 2 ≠ 0 := fun t h0 => by
    have h := haniso 1 t (by simpa using h0)
    exact one_ne_zero h.1
  let Sol := {xy : ZMod p × ZMod p // u * xy.1 ^ 2 + v * xy.2 ^ 2 = c}
  let s : ZMod p → ZMod p := fun t => -2 * (u * x₀ + v * y₀ * t) / (u + v * t ^ 2)
  let Φ : Option (ZMod p) → Sol
    | none => ⟨(x₀, -y₀), by linear_combination hxy₀⟩
    | some t => ⟨(x₀ + s t, y₀ + t * s t), by
        have hd := hden_ne t
        have hs : (u + v * t ^ 2) * s t = -2 * (u * x₀ + v * y₀ * t) := by
          dsimp only [s]; exact mul_div_cancel₀ _ hd
        calc u * (x₀ + s t) ^ 2 + v * (y₀ + t * s t) ^ 2
            = (u * x₀ ^ 2 + v * y₀ ^ 2) + s t * ((u + v * t ^ 2) * s t + 2 * (u * x₀ + v * y₀ * t)) := by ring
          _ = c + s t * 0 := by rw [hxy₀, hs]; ring
          _ = c := by ring⟩
  let Ψ : Sol → Option (ZMod p) := fun ⟨⟨x, y⟩, _⟩ =>
    if x = x₀ then
      if y = -y₀ then none else some (-(u * x₀) / (v * y₀))
    else
      some ((y - y₀) / (x - x₀))
  let e : Option (ZMod p) ≃ Sol :=
    { toFun := Φ
      invFun := Ψ
      left_inv := fun z => by
        cases z with
        | none => simp [Φ, Ψ]
        | some t =>
          dsimp only [Φ, Ψ]
          by_cases hs0 : s t = 0
          · have hx_eq : x₀ + s t = x₀ := by rw [hs0, add_zero]
            have hy_eq : y₀ + t * s t = y₀ := by rw [hs0, mul_zero, add_zero]
            simp only [hx_eq, ↓reduceIte]
            have hlin : u * x₀ + v * y₀ * t = 0 := by
              have hnum : -2 * (u * x₀ + v * y₀ * t) = 0 := by
                have := congrArg ((u + v * t ^ 2) * ·) hs0
                rw [mul_zero] at this
                rwa [mul_div_cancel₀ _ (hden_ne t)] at this
              exact (mul_eq_zero.mp hnum).resolve_left (neg_ne_zero.mpr h2ne)
            have hy₀_ne : y₀ ≠ 0 := by
              intro hy0
              rw [hy0, mul_zero, zero_mul, add_zero] at hlin
              have hx0 : x₀ = 0 := (mul_eq_zero.mp hlin).resolve_left hu
              rw [hx0, hy0] at hxy₀
              simp at hxy₀; exact hc hxy₀.symm
            have hy_ne_neg : y₀ + t * s t ≠ -y₀ := by
              rw [hy_eq]; intro hneg
              have : (2 : ZMod p) * y₀ = 0 := by linear_combination hneg
              exact hy₀_ne ((mul_eq_zero.mp this).resolve_left h2ne)
            simp only [hy_ne_neg, ↓reduceIte]
            congr 1
            rw [div_eq_iff (mul_ne_zero hv hy₀_ne)]
            linear_combination -hlin
          · have hx_ne : x₀ + s t ≠ x₀ := fun h =>
              hs0 (add_left_cancel (a := x₀) (by simpa using h))
            simp only [hx_ne, ↓reduceIte]
            congr 1
            have : (y₀ + t * s t - y₀) / (x₀ + s t - x₀) = (t * s t) / s t := by ring_nf
            rw [this, mul_div_cancel_right₀ _ hs0]
      right_inv := fun ⟨⟨x, y⟩, hxy⟩ => by
        dsimp only [Ψ]
        by_cases hx : x = x₀
        · subst hx
          simp only [↓reduceIte]
          by_cases hy : y = -y₀
          · apply Subtype.ext; dsimp only [Φ]; rw [hy]; simp
          · simp only [hy, ↓reduceIte]
            have hysq : y ^ 2 = y₀ ^ 2 := by
              have : v * (y ^ 2 - y₀ ^ 2) = 0 := by linear_combination hxy - hxy₀
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hv)
            have hy_eq : y = y₀ := by
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with h | h
              · exact h
              · exact (hy h).elim
            have hy₀_ne : y₀ ≠ 0 := by intro h; apply hy; rw [hy_eq, h]; simp
            have hs0 : s (-(u * x) / (v * y₀)) = 0 := by
              dsimp only [s]
              have hnum : u * x + v * y₀ * (-(u * x) / (v * y₀)) = 0 := by
                rw [mul_div_cancel₀ _ (mul_ne_zero hv hy₀_ne)]; ring
              rw [hnum, mul_zero, zero_div]
            apply Subtype.ext; dsimp only [Φ]
            rw [hs0, hy_eq]; simp
        · simp only [hx, ↓reduceIte]
          apply Subtype.ext; dsimp only [Φ]
          let δ : ZMod p := x - x₀
          have hδ : δ ≠ 0 := sub_ne_zero.mpr hx
          let t : ZMod p := (y - y₀) / δ
          have hy_eq : y = y₀ + t * δ := by
            dsimp only [t]; rw [div_mul_cancel₀ _ hδ]; ring
          have hx_eq : x = x₀ + δ := by dsimp only [δ]; ring
          have hquad : δ * ((u + v * t ^ 2) * δ + 2 * (u * x₀ + v * y₀ * t)) = 0 := by
            have hdiff : u * (x₀ + δ) ^ 2 + v * (y₀ + t * δ) ^ 2 - (u * x₀ ^ 2 + v * y₀ ^ 2) = 0 := by
              rw [← hx_eq, ← hy_eq, hxy, hxy₀, sub_self]
            linear_combination hdiff
          have hlin : (u + v * t ^ 2) * δ + 2 * (u * x₀ + v * y₀ * t) = 0 :=
            (mul_eq_zero.mp hquad).resolve_left hδ
          have hs_eq : s t = δ := by
            dsimp only [s]; rw [div_eq_iff (hden_ne t)]; linear_combination -hlin
          change (x₀ + s t, y₀ + t * s t) = (x, y)
          rw [hs_eq, ← hx_eq, ← hy_eq] }
  have hcard_sol : Fintype.card Sol = p + 1 := by
    rw [← Fintype.card_congr e, Fintype.card_option, hp_card]
  simpa only [Sol, Fintype.card_subtype] using hcard_sol

private lemma anisoQuadGroup_odd_prime {A : Type*} [AddCommGroup A] [Fintype A]
    (Q : AnisoQuadGroup A) {p e : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (he : 1 ≤ e) (hcard : Fintype.card A = p ^ (2 * e)) :
    (∀ a : A, p • a = 0) ∧ e = 1 ∧ Q.gaussSum = -(p : ℂ) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  -- Step 1: Every element has order dividing p (p • a = 0)
  have h_elem : ∀ a : A, p • a = 0 := by
    intro a
    have hdvd : addOrderOf a ∣ p ^ (2 * e) := hcard ▸ addOrderOf_dvd_card
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp_prime).mp hdvd
    by_cases hk1 : k ≤ 1
    · interval_cases k
      · have h0 : a = 0 := by
          rw [pow_zero] at hk
          rw [← one_nsmul a, ← hk]; exact addOrderOf_nsmul_eq_zero a
        simp [h0]
      · rw [pow_one] at hk; rw [← hk]; exact addOrderOf_nsmul_eq_zero a
    · exfalso
      have hk2 : 2 ≤ k := by omega
      have hcop : Nat.Coprime 2 (p ^ k) :=
        Nat.Coprime.pow_right k hp_odd.coprime_two_left
      have h2pk : (2 : ℕ) • ((p ^ k) • Q.q a) = 0 := by
        rw [smul_comm, Q.two_q a, ← Q.B_nsmul_left, ← hk, addOrderOf_nsmul_eq_zero, Q.B_zero_left]
      have hpk2 : (p ^ k) • ((p ^ k) • Q.q a) = 0 := by
        rw [← mul_nsmul, ← sq, ← Q.q_nsmul, ← hk, addOrderOf_nsmul_eq_zero, Q.q_zero]
      have hpk_q : (p ^ k) • Q.q a = 0 := by
        have hbez : (Nat.gcdA 2 (p ^ k)) * (2 : ℤ) + (Nat.gcdB 2 (p ^ k)) * ((p ^ k : ℕ) : ℤ) = 1 := by
          have h := Nat.gcd_eq_gcd_ab 2 (p ^ k)
          rw [hcop.gcd_eq_one] at h; push_cast at h ⊢; linarith
        have h2z : (2 : ℤ) • ((p ^ k) • Q.q a) = 0 := by
          change ((2 : ℕ) : ℤ) • ((p ^ k) • Q.q a) = 0; rw [natCast_zsmul]; exact h2pk
        have hpz : ((p ^ k : ℕ) : ℤ) • ((p ^ k) • Q.q a) = 0 := by
          rw [natCast_zsmul]; exact hpk2
        calc (p ^ k) • Q.q a = (1 : ℤ) • ((p ^ k) • Q.q a) := (one_zsmul _).symm
          _ = ((Nat.gcdA 2 (p ^ k)) * 2 + (Nat.gcdB 2 (p ^ k)) * ((p ^ k : ℕ) : ℤ)) • ((p ^ k) • Q.q a) := by
              rw [hbez]
          _ = (Nat.gcdA 2 (p ^ k)) • ((2 : ℤ) • ((p ^ k) • Q.q a)) +
              (Nat.gcdB 2 (p ^ k)) • (((p ^ k : ℕ) : ℤ) • ((p ^ k) • Q.q a)) := by
              rw [add_zsmul, mul_zsmul, mul_zsmul]
          _ = 0 := by rw [h2z, hpz, smul_zero, smul_zero, add_zero]
      let x : A := (p ^ (k - 1)) • a
      have hx_ne : x ≠ 0 := by
        intro hx0
        have hdvd' : addOrderOf a ∣ p ^ (k - 1) := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx0
        rw [hk] at hdvd'
        have hle : p ^ k ≤ p ^ (k - 1) := Nat.le_of_dvd (pow_pos hp_pos _) hdvd'
        have hlt : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp_prime.one_lt (by omega)
        omega
      have hqx : Q.q x = 0 := by
        dsimp only [x]
        rw [Q.q_nsmul]
        have hexp : (p ^ (k - 1)) ^ 2 = p ^ (k - 2) * p ^ k := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [hexp, mul_comm (p ^ (k - 2)), mul_nsmul, hpk_q, smul_zero]
      exact hx_ne (Q.q_aniso x hqx)
  -- Step 2: Lift q and B to ZMod p
  obtain ⟨φ, hφ_inj, hφ_val, hφ_surj⟩ := addCircle_p_torsion_equiv (p := p)
  have hp_q : ∀ a : A, p • Q.q a = 0 := fun a => by
    have hcop : Nat.Coprime 2 p := hp_odd.coprime_two_left
    have h2p : (2 : ℕ) • (p • Q.q a) = 0 := by
      rw [smul_comm, Q.two_q a, ← Q.B_nsmul_left, h_elem a, Q.B_zero_left]
    have hp2 : p • (p • Q.q a) = 0 := by
      rw [← mul_nsmul, ← sq, ← Q.q_nsmul, h_elem a, Q.q_zero]
    have hbez : (Nat.gcdA 2 p) * (2 : ℤ) + (Nat.gcdB 2 p) * (p : ℤ) = 1 := by
      have h := Nat.gcd_eq_gcd_ab 2 p
      rw [hcop.gcd_eq_one] at h; push_cast at h; linarith
    have h2z : (2 : ℤ) • (p • Q.q a) = 0 := by
      change ((2 : ℕ) : ℤ) • (p • Q.q a) = 0; rw [natCast_zsmul]; exact h2p
    have hpz : (p : ℤ) • (p • Q.q a) = 0 := by rw [natCast_zsmul]; exact hp2
    calc p • Q.q a = (1 : ℤ) • (p • Q.q a) := (one_zsmul _).symm
      _ = ((Nat.gcdA 2 p) * 2 + (Nat.gcdB 2 p) * (p : ℤ)) • (p • Q.q a) := by rw [hbez]
      _ = (Nat.gcdA 2 p) • ((2 : ℤ) • (p • Q.q a)) +
          (Nat.gcdB 2 p) • ((p : ℤ) • (p • Q.q a)) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [h2z, hpz, smul_zero, smul_zero, add_zero]
  have hp_B : ∀ a b : A, p • Q.B a b = 0 := fun a b => by
    rw [← Q.B_nsmul_left, h_elem a, Q.B_zero_left]
  choose Qf hQf using fun a => hφ_surj (Q.q a) (hp_q a)
  choose β hβ using fun a b => hφ_surj (Q.B a b) (hp_B a b)
  let smulZ : ZMod p → A → A := fun c a => c.val • a
  have hsmul_add_left : ∀ (c₁ c₂ : ZMod p) (a : A), smulZ (c₁ + c₂) a = smulZ c₁ a + smulZ c₂ a := by
    intro c₁ c₂ a
    dsimp only [smulZ]
    rw [ZMod.val_add]
    have hdiv := Nat.div_add_mod (c₁.val + c₂.val) p
    have : (c₁.val + c₂.val) • a = ((c₁.val + c₂.val) % p) • a := by
      conv_lhs => rw [← hdiv, add_nsmul, mul_nsmul, h_elem a, smul_zero, zero_add]
    rw [← this, add_nsmul]
  have hsmul_mul : ∀ (c₁ c₂ : ZMod p) (a : A), smulZ (c₁ * c₂) a = smulZ c₁ (smulZ c₂ a) := by
    intro c₁ c₂ a
    dsimp only [smulZ]
    rw [ZMod.val_mul, ← mul_nsmul, mul_comm c₂.val c₁.val]
    have hdiv : p * ((c₁.val * c₂.val) / p) + (c₁.val * c₂.val) % p = c₁.val * c₂.val :=
      Nat.div_add_mod (c₁.val * c₂.val) p
    conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, h_elem a, smul_zero, zero_add]
  have hsmul_one : ∀ a : A, smulZ 1 a = a := fun a => by
    dsimp only [smulZ]; rw [ZMod.val_one]; exact one_nsmul a
  have hsmul_zero : ∀ a : A, smulZ 0 a = 0 := fun a => by simp [smulZ]
  have hsmul_add_right : ∀ (c : ZMod p) (a b : A), smulZ c (a + b) = smulZ c a + smulZ c b :=
    fun c a b => smul_add c.val a b
  have hβ_symm : ∀ a b : A, β a b = β b a := fun a b =>
    hφ_inj (by rw [hβ a b, hβ b a, Q.B_symm])
  have hβ_add_right : ∀ a b c : A, β a (b + c) = β a b + β a c := fun a b c =>
    hφ_inj (by rw [map_add, hβ, hβ, hβ, map_add])
  have hβ_smul_right : ∀ (c : ZMod p) (a b : A), β a (smulZ c b) = c * β a b := fun c a b => by
    apply hφ_inj
    rw [hβ, show Q.B a (smulZ c b) = c.val • Q.B a b from map_nsmul _ _ _, ← hβ a b, ← map_nsmul]
    congr 1; simp [nsmul_eq_mul]
  have hQf_add : ∀ a b : A, Qf (a + b) = Qf a + Qf b + β a b := fun a b =>
    hφ_inj (by rw [map_add, map_add, hQf, hQf, hQf, hβ, Q.q_add])
  have hQf_smul : ∀ (c : ZMod p) (a : A), Qf (smulZ c a) = c ^ 2 * Qf a := fun c a => by
    apply hφ_inj
    rw [hQf, show Q.q (smulZ c a) = (c.val ^ 2) • Q.q a from Q.q_nsmul c.val a, ← hQf a, ← map_nsmul]
    congr 1; simp [nsmul_eq_mul]
  have htwo_Qf : ∀ a : A, 2 * Qf a = β a a := fun a => by
    apply hφ_inj
    rw [hβ, ← Q.two_q a, ← hQf a, ← map_nsmul]
    congr 1; simp [two_mul]
  have hQf_aniso : ∀ a : A, Qf a = 0 → a = 0 := fun a ha =>
    Q.q_aniso a (by rw [← hQf a, ha, map_zero])
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := hp_prime.two_le
    obtain ⟨k, hk⟩ := hp_odd; omega
  have hβ_self_ne : ∀ a : A, a ≠ 0 → β a a ≠ 0 := fun a ha h0 => by
    rw [← htwo_Qf a] at h0
    exact ha (hQf_aniso a ((mul_eq_zero.mp h0).resolve_left h2ne))
  -- Step 3: Build orthogonal splitting A ≃ ZMod p × H₁, H₁ ≃ ZMod p × H₂
  have hcard_gt1 : 1 < Fintype.card A := by
    rw [hcard]; exact one_lt_pow₀ hp_prime.one_lt (by omega)
  obtain ⟨e₁, he₁⟩ : ∃ a : A, a ≠ 0 := Fintype.exists_ne_of_one_lt_card hcard_gt1 0
  let H₁ := {a : A // β e₁ a = 0}
  let split1 : ZMod p × H₁ ≃ A :=
    { toFun := fun p => smulZ p.1 e₁ + p.2.1
      invFun := fun a =>
        let c := β e₁ a / β e₁ e₁
        (c, ⟨a - smulZ c e₁, by
          have hsub : β e₁ (a - smulZ c e₁) = β e₁ a - c * β e₁ e₁ := by
            have h := hβ_add_right e₁ (a - smulZ c e₁) (smulZ c e₁)
            rw [sub_add_cancel, hβ_smul_right] at h
            linear_combination -h
          rw [hsub, div_mul_cancel₀ _ (hβ_self_ne e₁ he₁), sub_self]⟩)
      left_inv := fun ⟨c, ⟨h, hh⟩⟩ => by
        apply Prod.ext
        · dsimp only
          rw [hβ_add_right, hβ_smul_right, hh, add_zero, mul_div_cancel_right₀ _ (hβ_self_ne e₁ he₁)]
        · apply Subtype.ext; dsimp only
          rw [hβ_add_right, hβ_smul_right, hh, add_zero, mul_div_cancel_right₀ _ (hβ_self_ne e₁ he₁),
            add_sub_cancel_left]
      right_inv := fun a => by dsimp only; abel }
  have hcard_H1 : Fintype.card H₁ = p ^ (2 * e - 1) := by
    have h1 : p * Fintype.card H₁ = p ^ (2 * e) := by
      have := Fintype.card_congr split1
      rw [Fintype.card_prod, ZMod.card, hcard] at this
      exact this
    have h2 : p ^ (2 * e) = p * p ^ (2 * e - 1) := by
      rw [← pow_succ']; congr 1; omega
    exact Nat.eq_of_mul_eq_mul_left hp_pos (h1.trans h2)
  have hcard_H1_gt1 : 1 < Fintype.card H₁ := by
    rw [hcard_H1]; exact one_lt_pow₀ hp_prime.one_lt (by omega)
  let zeroH1 : H₁ := ⟨0, by apply hφ_inj; rw [hβ, map_zero, map_zero]⟩
  obtain ⟨e₂, he₂⟩ : ∃ x : H₁, x ≠ zeroH1 := Fintype.exists_ne_of_one_lt_card hcard_H1_gt1 zeroH1
  have he₂_ne : e₂.1 ≠ 0 := fun h0 => he₂ (Subtype.ext h0)
  let H₂ := {x : H₁ // β e₂.1 x.1 = 0}
  let split2 : ZMod p × H₂ ≃ H₁ :=
    { toFun := fun q => ⟨smulZ q.1 e₂.1 + q.2.1.1, by
        rw [hβ_add_right, hβ_smul_right, e₂.2, mul_zero, zero_add, q.2.1.2]⟩
      invFun := fun x =>
        let c := β e₂.1 x.1 / β e₂.1 e₂.1
        (c, ⟨⟨x.1 - smulZ c e₂.1, by
          have hsub : β e₁ (x.1 - smulZ c e₂.1) = β e₁ x.1 - c * β e₁ e₂.1 := by
            have h := hβ_add_right e₁ (x.1 - smulZ c e₂.1) (smulZ c e₂.1)
            rw [sub_add_cancel, hβ_smul_right] at h; linear_combination -h
          rw [hsub, x.2, e₂.2, mul_zero, sub_self]⟩, by
          have hsub : β e₂.1 (x.1 - smulZ c e₂.1) = β e₂.1 x.1 - c * β e₂.1 e₂.1 := by
            have h := hβ_add_right e₂.1 (x.1 - smulZ c e₂.1) (smulZ c e₂.1)
            rw [sub_add_cancel, hβ_smul_right] at h; linear_combination -h
          rw [hsub, div_mul_cancel₀ _ (hβ_self_ne e₂.1 he₂_ne), sub_self]⟩)
      left_inv := fun ⟨c, ⟨⟨h, hh1⟩, hh2⟩⟩ => by
        apply Prod.ext
        · dsimp only
          rw [hβ_add_right, hβ_smul_right, hh2, add_zero, mul_div_cancel_right₀ _ (hβ_self_ne e₂.1 he₂_ne)]
        · apply Subtype.ext; apply Subtype.ext; dsimp only
          rw [hβ_add_right, hβ_smul_right, hh2, add_zero, mul_div_cancel_right₀ _ (hβ_self_ne e₂.1 he₂_ne),
            add_sub_cancel_left]
      right_inv := fun x => by apply Subtype.ext; dsimp only; abel }
  have hcard_H2 : Fintype.card H₂ = p ^ (2 * e - 2) := by
    have h1 : p * Fintype.card H₂ = p ^ (2 * e - 1) := by
      have := Fintype.card_congr split2
      rw [Fintype.card_prod, ZMod.card, hcard_H1] at this
      exact this
    have h2 : p ^ (2 * e - 1) = p * p ^ (2 * e - 2) := by
      rw [← pow_succ']; congr 1; omega
    exact Nat.eq_of_mul_eq_mul_left hp_pos (h1.trans h2)
  -- Step 4: Rule out e ≥ 2 using FiniteField.exists_root_sum_quadratic
  have he_eq : e = 1 := by
    by_contra hne
    have he2 : 2 ≤ e := by omega
    have hcard_H2_gt1 : 1 < Fintype.card H₂ := by
      rw [hcard_H2]; exact one_lt_pow₀ hp_prime.one_lt (by omega)
    let zeroH2 : H₂ := ⟨zeroH1, by apply hφ_inj; rw [hβ, map_zero, map_zero]⟩
    obtain ⟨e₃, he₃⟩ : ∃ x : H₂, x ≠ zeroH2 := Fintype.exists_ne_of_one_lt_card hcard_H2_gt1 zeroH2
    have he₃_ne : e₃.1.1 ≠ 0 := fun h0 => he₃ (Subtype.ext (Subtype.ext h0))
    have hu : Qf e₁ ≠ 0 := fun h0 => he₁ (hQf_aniso _ h0)
    have hv : Qf e₂.1 ≠ 0 := fun h0 => he₂_ne (hQf_aniso _ h0)
    have hp_mod2 : Fintype.card (ZMod p) % 2 = 1 := by
      rw [ZMod.card]; obtain ⟨k, rfl⟩ := hp_odd; omega
    let f : Polynomial (ZMod p) := Polynomial.C (Qf e₁) * Polynomial.X ^ 2 + Polynomial.C (Qf e₃.1.1)
    let g : Polynomial (ZMod p) := Polynomial.C (Qf e₂.1) * Polynomial.X ^ 2
    have hf : f.degree = 2 := by
      have h1 : (Polynomial.C (Qf e₁) * Polynomial.X ^ 2).degree = 2 := by
        rw [Polynomial.degree_C_mul_X_pow 2 hu]; rfl
      have h2 : (Polynomial.C (Qf e₃.1.1)).degree < (Polynomial.C (Qf e₁) * Polynomial.X ^ 2).degree := by
        rw [h1]; exact (Polynomial.degree_C_le).trans_lt (by decide)
      rw [Polynomial.degree_add_eq_left_of_degree_lt h2, h1]
    have hg : g.degree = 2 := by
      rw [Polynomial.degree_C_mul_X_pow 2 hv]; rfl
    obtain ⟨x, y, hxy⟩ := FiniteField.exists_root_sum_quadratic hf hg hp_mod2
    simp only [f, g, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at hxy
    let v : A := smulZ x e₁ + smulZ y e₂.1 + e₃.1.1
    have hQv : Qf v = 0 := by
      dsimp only [v]
      rw [hQf_add, hQf_add, hQf_smul, hQf_smul]
      have h12 : β (smulZ x e₁) (smulZ y e₂.1) = 0 := by
        rw [hβ_smul_right, hβ_symm, hβ_smul_right, hβ_symm, e₂.2, mul_zero, mul_zero]
      have h13 : β (smulZ x e₁) e₃.1.1 = 0 := by
        rw [hβ_symm, hβ_smul_right, hβ_symm, e₃.1.2, mul_zero]
      have h23 : β (smulZ y e₂.1) e₃.1.1 = 0 := by
        rw [hβ_symm, hβ_smul_right, hβ_symm, e₃.2, mul_zero]
      have h123 : β (smulZ x e₁ + smulZ y e₂.1) e₃.1.1 = 0 := by
        rw [hβ_symm, hβ_add_right, hβ_symm e₃.1.1, h13, hβ_symm e₃.1.1, h23, add_zero]
      rw [h12, h123]
      linear_combination hxy
    have hv0 : v = 0 := hQf_aniso v hQv
    have hβ3 : β e₃.1.1 v = 0 := by
      rw [hv0]; apply hφ_inj; rw [hβ, map_zero, map_zero]
    have hβ3' : β e₃.1.1 v = β e₃.1.1 e₃.1.1 := by
      dsimp only [v]
      rw [hβ_add_right, hβ_add_right, hβ_smul_right, hβ_smul_right,
        hβ_symm e₃.1.1 e₁, e₃.1.2, hβ_symm e₃.1.1 e₂.1, e₃.2]
      simp
    rw [hβ3'] at hβ3
    exact hβ_self_ne e₃.1.1 he₃_ne hβ3
  -- Step 5: e = 1 ⇒ A ≃ ZMod p × ZMod p and gaussSum = -p!
  refine ⟨h_elem, he_eq, ?_⟩
  have hH2_sub : Subsingleton H₂ := Fintype.card_le_one_iff_subsingleton.mp (by rw [hcard_H2, he_eq]; norm_num)
  let zeroH2 : H₂ := ⟨zeroH1, by apply hφ_inj; rw [hβ, map_zero, map_zero]⟩
  let eA : ZMod p × ZMod p ≃ A :=
    { toFun := fun xy => smulZ xy.1 e₁ + smulZ xy.2 e₂.1
      invFun := fun a =>
        let p1 := split1.symm a
        let p2 := split2.symm p1.2
        (p1.1, p2.1)
      left_inv := fun ⟨x, y⟩ => by
        have h1 : split1.symm (smulZ x e₁ + smulZ y e₂.1) =
            (x, ⟨smulZ y e₂.1, by rw [hβ_smul_right, e₂.2, mul_zero]⟩) := by
          apply split1.injective; rw [split1.apply_symm_apply]; rfl
        have h2 : split2.symm ⟨smulZ y e₂.1, by rw [hβ_smul_right, e₂.2, mul_zero]⟩ = (y, zeroH2) := by
          apply split2.injective; rw [split2.apply_symm_apply]; apply Subtype.ext; simp [split2, zeroH2, zeroH1]
        simp [h1, h2]
      right_inv := fun a => by
        have h2 : (split2.symm (split1.symm a).2).2 = zeroH2 := Subsingleton.elim _ _
        have h2' : (split1.symm a).2.1 = smulZ (split2.symm (split1.symm a).2).1 e₂.1 := by
          have ht := congrArg Subtype.val (split2.apply_symm_apply (split1.symm a).2)
          change smulZ (split2.symm (split1.symm a).2).1 e₂.1 +
            (split2.symm (split1.symm a).2).2.1.1 = (split1.symm a).2.1 at ht
          rw [h2] at ht
          change smulZ (split2.symm (split1.symm a).2).1 e₂.1 + 0 = (split1.symm a).2.1 at ht
          rw [add_zero] at ht
          exact ht.symm
        have h1 := split1.apply_symm_apply a
        change smulZ (split1.symm a).1 e₁ + (split1.symm a).2.1 = a at h1
        change smulZ (split1.symm a).1 e₁ + smulZ (split2.symm (split1.symm a).2).1 e₂.1 = a
        rw [← h2']; exact h1 }
  have hQ_eA : ∀ xy : ZMod p × ZMod p, Qf (eA xy) = Qf e₁ * xy.1 ^ 2 + Qf e₂.1 * xy.2 ^ 2 := fun ⟨x, y⟩ => by
    change Qf (smulZ x e₁ + smulZ y e₂.1) = _
    rw [hQf_add, hQf_smul, hQf_smul, hβ_smul_right, hβ_symm, hβ_smul_right, hβ_symm, e₂.2]
    ring
  have haniso_uv : ∀ x y : ZMod p, Qf e₁ * x ^ 2 + Qf e₂.1 * y ^ 2 = 0 → x = 0 ∧ y = 0 := fun x y h0 => by
    have hQ0 : Qf (eA (x, y)) = 0 := by rw [hQ_eA]; exact h0
    have ha0 : eA (x, y) = 0 := hQf_aniso _ hQ0
    have hxy0 : (x, y) = (0, 0) := eA.injective (by rw [ha0]; simp [eA, hsmul_zero])
    exact Prod.mk.inj hxy0
  unfold AnisoQuadGroup.gaussSum
  rw [← Equiv.sum_comp eA]
  have hterm : ∀ xy : ZMod p × ZMod p,
      e1 (Q.q (eA xy)) = e1 (φ (Qf e₁ * xy.1 ^ 2 + Qf e₂.1 * xy.2 ^ 2)) := fun xy => by
    rw [← hQ_eA xy, hQf]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod p)))
    (g := fun xy : ZMod p × ZMod p => Qf e₁ * xy.1 ^ 2 + Qf e₂.1 * xy.2 ^ 2) (fun _ _ => Finset.mem_univ _)]
  have hfib (c : ZMod p) :
      (∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => Qf e₁ * xy.1 ^ 2 + Qf e₂.1 * xy.2 ^ 2 = c),
        e1 (φ (Qf e₁ * xy.1 ^ 2 + Qf e₂.1 * xy.2 ^ 2))) =
      ((Finset.univ.filter (fun xy : ZMod p × ZMod p => Qf e₁ * xy.1 ^ 2 + Qf e₂.1 * xy.2 ^ 2 = c)).card : ℂ) *
        e1 (φ c) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun xy hxy => by rw [(Finset.mem_filter.mp hxy).2]
  simp_rw [hfib]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  have hcard0 : (Finset.univ.filter (fun xy : ZMod p × ZMod p => Qf e₁ * xy.1 ^ 2 + Qf e₂.1 * xy.2 ^ 2 = 0)).card = 1 := by
    have hset : Finset.univ.filter (fun xy : ZMod p × ZMod p => Qf e₁ * xy.1 ^ 2 + Qf e₂.1 * xy.2 ^ 2 = 0) = {(0, 0)} := by
      ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨haniso_uv x y, fun ⟨hx, hy⟩ => by simp [hx, hy]⟩
    rw [hset, Finset.card_singleton]
  have hcard_nz : ∀ c ∈ Finset.univ.erase (0 : ZMod p),
      ((Finset.univ.filter (fun xy : ZMod p × ZMod p => Qf e₁ * xy.1 ^ 2 + Qf e₂.1 * xy.2 ^ 2 = c)).card : ℂ) * e1 (φ c) =
      ((p + 1 : ℕ) : ℂ) * e1 (φ c) := fun c hc => by
    congr 1
    exact_mod_cast conic_solution_card hp_odd (fun h => he₁ (hQf_aniso _ h))
      (fun h => he₂_ne (hQf_aniso _ h)) (Finset.ne_of_mem_erase hc) haniso_uv
  rw [hcard0, Finset.sum_congr rfl hcard_nz, ← Finset.mul_sum, map_zero, e1_zero, Nat.cast_one, one_mul]
  -- Sum of all p-th roots of unity is 0, so sum over c ≠ 0 is -1
  have hsum_all : (∑ c : ZMod p, e1 (φ c)) = 0 := by
    let ζ : ℂ := e1 (φ 1)
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have hφ1 : φ 1 = 0 := (e1_eq_one_iff _).mp h1
      have h10 : (1 : ZMod p) = 0 := hφ_inj (by rw [hφ1, map_zero])
      exact one_ne_zero h10
    have hmul : ζ * (∑ c : ZMod p, e1 (φ c)) = ∑ c : ZMod p, e1 (φ c) := by
      rw [Finset.mul_sum]
      calc ∑ c : ZMod p, ζ * e1 (φ c)
          = ∑ c : ZMod p, e1 (φ (1 + c)) := Finset.sum_congr rfl fun c _ => by
              change e1 (φ 1) * e1 (φ c) = e1 (φ (1 + c)); rw [map_add, e1_add]
        _ = ∑ c : ZMod p, e1 (φ c) := Equiv.sum_comp (Equiv.addLeft (1 : ZMod p)) (fun c => e1 (φ c))
    have h0 : (ζ - 1) * (∑ c : ZMod p, e1 (φ c)) = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hζ_ne)
  have hsum_nz : (∑ c ∈ Finset.univ.erase (0 : ZMod p), e1 (φ c)) = -1 := by
    have h := Finset.add_sum_erase Finset.univ (fun c : ZMod p => e1 (φ c)) (Finset.mem_univ 0)
    rw [map_zero, e1_zero, hsum_all] at h
    linear_combination h
  rw [hsum_nz]; push_cast; ring

private lemma anisoQuadGroup_two {A : Type*} [AddCommGroup A] [Fintype A]
    (Q : AnisoQuadGroup A) {e : ℕ} (he : 1 ≤ e) (hcard : Fintype.card A = 2 ^ (2 * e))
    (him : Q.gaussSum.im = 0) (hne : Q.gaussSum ≠ 0) :
    e = 1 ∧ Q.gaussSum = -2 := by
  -- Step 1: Every element satisfies 4 • a = 0
  have h4 : ∀ a : A, (4 : ℕ) • a = 0 := by
    intro a
    have hdvd : addOrderOf a ∣ 2 ^ (2 * e) := hcard ▸ addOrderOf_dvd_card
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    by_cases hk2 : k ≤ 2
    · have hd4 : 2 ^ k ∣ 4 := by interval_cases k <;> decide
      obtain ⟨r, hr⟩ := hd4
      rw [hr, mul_nsmul, ← hk, addOrderOf_nsmul_eq_zero, smul_zero]
    · exfalso
      have hk3 : 3 ≤ k := by omega
      have h2k1 : (2 ^ (k + 1)) • Q.q a = 0 := by
        rw [pow_succ', mul_nsmul, Q.two_q a, ← Q.B_nsmul_left, ← hk,
          addOrderOf_nsmul_eq_zero, Q.B_zero_left]
      let x : A := (2 ^ (k - 1)) • a
      have hx_ne : x ≠ 0 := by
        intro hx0
        have hdvd' : addOrderOf a ∣ 2 ^ (k - 1) := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx0
        rw [hk] at hdvd'
        have hle : 2 ^ k ≤ 2 ^ (k - 1) := Nat.le_of_dvd (by positivity) hdvd'
        have hlt : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      have hqx : Q.q x = 0 := by
        dsimp only [x]; rw [Q.q_nsmul]
        have hexp : (2 ^ (k - 1)) ^ 2 = 2 ^ (k + 1) * 2 ^ (k - 3) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [hexp, mul_nsmul, h2k1, smul_zero]
      exact hx_ne (Q.q_aniso x hqx)
  -- Step 2: No element has order 4 (so 2 • a = 0 for all a)
  have h2 : ∀ a : A, (2 : ℕ) • a = 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨v, hv2⟩ := hnot
    -- q(2•v) = 1/2
    have hq2v_2 : (2 : ℕ) • Q.q ((2 : ℕ) • v) = 0 := by
      rw [Q.two_q, Q.B_nsmul_left, map_nsmul, ← mul_nsmul]
      have : (2 * 2 : ℕ) = 4 := rfl
      rw [this, ← Q.B_nsmul_left, h4 v, Q.B_zero_left]
    have hq2v : Q.q ((2 : ℕ) • v) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) :=
      (addCircle_two_torsion hq2v_2).resolve_left fun h0 => hv2 (Q.q_aniso _ h0)
    have h4qv : (4 : ℕ) • Q.q v = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      have := Q.q_nsmul 2 v; norm_num at this; rw [← this, hq2v]
    have h2Bvv : (2 : ℕ) • Q.B v v = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← Q.two_q v, ← mul_nsmul]; exact h4qv
    have h4Bvv : (4 : ℕ) • Q.B v v = 0 := by
      rw [← Q.B_nsmul_left, h4 v, Q.B_zero_left]
    -- B(v, v) generates the 4-torsion of AddCircle 1, so A ≃ Fin 4 × B_orth
    have h4q : (4 : ℕ) • ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [← e1_eq_one_iff, e1_nsmul, e1_coe, ← Complex.exp_natCast_mul]
      have : (4 : ℕ) * (2 * π * Complex.I * ((1 / 4 : ℝ) : ℂ)) = (1 : ℤ) * (2 * π * Complex.I) := by
        push_cast; ring
      rw [this]; exact Complex.exp_int_mul_two_pi_mul_I 1
    have hBvv_4 : ∃ u : Fin 4, Q.B v v = u.val • ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) ∧ (u.val = 1 ∨ u.val = 3) := by
      obtain ⟨u, hu⟩ := addCircle_four_torsion h4Bvv
      refine ⟨u, hu, ?_⟩
      have hu2 : (u.val * 2) • ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
        rw [mul_nsmul, ← hu, h2Bvv]
      have hne0 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := fun h0 => by
        have := congrArg e1 h0; rw [e1_half, e1_zero] at this; norm_num at this
      fin_cases u
      · exfalso; simp only [zero_mul, zero_nsmul] at hu2; exact hne0 hu2.symm
      · left; rfl
      · exfalso; change (2 * 2) • ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) = _ at hu2
        rw [show 2 * 2 = 4 from rfl, h4q] at hu2; exact hne0 hu2.symm
      · right; rfl
    obtain ⟨u, hu_eq, hu_odd⟩ := hBvv_4
    have hB_gen : ∀ a : A, ∃ k : Fin 4, Q.B v a = k.val • Q.B v v := fun a => by
      have h4Ba : (4 : ℕ) • Q.B v a = 0 := by
        rw [← Q.B_nsmul_left, h4 v, Q.B_zero_left]
      obtain ⟨r, hr⟩ := addCircle_four_torsion h4Ba
      rcases hu_odd with hu1 | hu3
      · refine ⟨r, ?_⟩; rw [hu_eq, hu1, one_nsmul, hr]
      · refine ⟨⟨(3 * r.val) % 4, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
        rw [hu_eq, hu3, ← mul_nsmul]
        have hmod : (3 * ((3 * r.val) % 4)) % 4 = r.val := by
          have := r.isLt; omega
        have hdiv : 4 * ((3 * ((3 * r.val) % 4)) / 4) + (3 * ((3 * r.val) % 4)) % 4 =
            3 * ((3 * r.val) % 4) := Nat.div_add_mod _ 4
        rw [hr]
        conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, h4q, smul_zero, zero_add, hmod]
    let Borth := {w : A // Q.B v w = 0}
    have hkv_inj : ∀ k₁ k₂ : Fin 4, k₁.val • Q.B v v = k₂.val • Q.B v v → k₁ = k₂ := by
      intro k₁ k₂ hEq
      have hord : ∀ k : ℕ, 0 < k → k < 4 → k • Q.B v v ≠ 0 := by
        intro k hk0 hk4 h0
        have hne0 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := fun h => by
          have := congrArg e1 h; rw [e1_half, e1_zero] at this; norm_num at this
        interval_cases k
        · rw [one_nsmul] at h0; rw [h0, smul_zero] at h2Bvv; exact hne0 h2Bvv.symm
        · rw [h2Bvv] at h0; exact hne0 h0
        · have : Q.B v v = (4 : ℕ) • Q.B v v - (3 : ℕ) • Q.B v v := by
            have h31 : (3 : ℕ) • Q.B v v + Q.B v v = (4 : ℕ) • Q.B v v := by rw [← succ_nsmul]
            exact eq_sub_of_add_eq' h31
          rw [h4Bvv, h0, sub_self] at this
          rw [this, smul_zero] at h2Bvv; exact hne0 h2Bvv.symm
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h0 : (k₂.val - k₁.val) • Q.B v v = 0 := by
          rw [← natCast_zsmul, Nat.cast_sub hlt.le, sub_zsmul, natCast_zsmul, natCast_zsmul, hEq, add_neg_cancel]
        exact hord (k₂.val - k₁.val) (by omega) (by omega) h0
      · have h0 : (k₁.val - k₂.val) • Q.B v v = 0 := by
          rw [← natCast_zsmul, Nat.cast_sub hgt.le, sub_zsmul, natCast_zsmul, natCast_zsmul, hEq, add_neg_cancel]
        exact hord (k₁.val - k₂.val) (by omega) (by omega) h0
    choose kOf hkOf using hB_gen
    let splitV : Fin 4 × Borth ≃ A :=
      { toFun := fun p => p.1.val • v + p.2.1
        invFun := fun a => (kOf a, ⟨a - (kOf a).val • v, by
          rw [map_sub, map_nsmul, hkOf a, sub_self]⟩)
        left_inv := fun ⟨k, ⟨w, hw⟩⟩ => by
          have hk_eq : kOf (k.val • v + w) = k := hkv_inj _ _ (by
            rw [← hkOf, map_add, map_nsmul, hw, add_zero])
          apply Prod.ext
          · exact hk_eq
          · apply Subtype.ext; dsimp only; rw [hk_eq, add_sub_cancel_left]
        right_inv := fun a => by dsimp only; abel }
    -- Show Borth is trivial!
    have hBorth_no_half : ∀ w : Borth, Q.q w.1 ≠ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := fun w hhalf => by
      have hq0 : Q.q (w.1 + (2 : ℕ) • v) = 0 := by
        rw [Q.q_add, hhalf, hq2v, map_nsmul, Q.B_symm w.1 v, w.2, smul_zero, add_zero]
        rw [← two_nsmul, ← e1_eq_one_iff, e1_nsmul, e1_half]; norm_num
      have hsum0 : w.1 + (2 : ℕ) • v = 0 := Q.q_aniso _ hq0
      have hBw : Q.B v ((2 : ℕ) • v) = 0 := by
        have := congrArg (Q.B v) hsum0
        rw [map_add, w.2, zero_add, map_zero] at this
        exact this
      rw [map_nsmul, h2Bvv] at hBw
      have := congrArg e1 hBw; rw [e1_half, e1_zero] at this; norm_num at this
    have hBorth_2 : ∀ w : Borth, (2 : ℕ) • w.1 = 0 := fun w => by
      by_contra h2w
      have hq2w_2 : (2 : ℕ) • Q.q ((2 : ℕ) • w.1) = 0 := by
        rw [Q.two_q, Q.B_nsmul_left, map_nsmul, ← mul_nsmul]
        have : (2 * 2 : ℕ) = 4 := rfl
        rw [this, ← Q.B_nsmul_left, h4 w.1, Q.B_zero_left]
      have hq2w : Q.q ((2 : ℕ) • w.1) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) :=
        (addCircle_two_torsion hq2w_2).resolve_left fun h0 => h2w (Q.q_aniso _ h0)
      exact hBorth_no_half ⟨(2 : ℕ) • w.1, by rw [map_nsmul, w.2, smul_zero]⟩ hq2w
    have hcard_Borth : Fintype.card Borth = 2 ^ (2 * e - 2) := by
      have h1 : 4 * Fintype.card Borth = 2 ^ (2 * e) := by
        have := Fintype.card_congr splitV
        rw [Fintype.card_prod, Fintype.card_fin, hcard] at this; exact this
      have h2 : 2 ^ (2 * e) = 4 * 2 ^ (2 * e - 2) := by
        have : 4 = 2 ^ 2 := by norm_num
        rw [this, ← pow_add]; congr 1; omega
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 4) (h1.trans h2)
    have hBorth_sub : Subsingleton Borth := by
      by_contra hnot_sub
      have hgt1 : 1 < Fintype.card Borth := Fintype.one_lt_card_iff_nontrivial.mpr (not_subsingleton_iff_nontrivial.mp hnot_sub)
      have hge4 : 4 ≤ Fintype.card Borth := by
        rw [hcard_Borth] at hgt1 ⊢
        have he2 : 2 ≤ e := by
          by_contra h; have he1 : e = 1 := by omega
          rw [he1] at hgt1; norm_num at hgt1
        have : 2 ≤ 2 * e - 2 := by omega
        exact (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) this)
      let zeroB : Borth := ⟨0, map_zero _⟩
      obtain ⟨w₁, hw₁⟩ : ∃ w : Borth, w ≠ zeroB := Fintype.exists_ne_of_one_lt_card hgt1 zeroB
      have hcard_er : 2 ≤ (Finset.univ.erase zeroB |>.erase w₁).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw₁, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        omega
      obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase zeroB |>.erase w₁).card)
      have hw₂_ne1 : w₂ ≠ w₁ := (Finset.mem_erase.mp hw₂).1
      have hw₂_ne0 : w₂ ≠ zeroB := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₂).2).1
      have hsum_ne : w₁.1 + w₂.1 ≠ 0 := by
        intro h0
        have : w₁.1 = w₂.1 := by
          have h2w1 := hBorth_2 w₁
          rw [two_nsmul] at h2w1
          calc w₁.1 = w₁.1 + (w₁.1 + w₂.1) := by rw [h0, add_zero]
            _ = (w₁.1 + w₁.1) + w₂.1 := by abel
            _ = w₂.1 := by rw [h2w1, zero_add]
        exact hw₂_ne1 (Subtype.ext this.symm)
      have h4q : ∀ w : Borth, (4 : ℕ) • Q.q w.1 = 0 := fun w => by
        have : (4 : ℕ) = 2 * 2 := rfl
        rw [this, mul_nsmul, Q.two_q, ← Q.B_nsmul_left, hBorth_2 w, Q.B_zero_left]
      have h2B12 : (2 : ℕ) • Q.B w₁.1 w₂.1 = 0 := by
        rw [← Q.B_nsmul_left, hBorth_2 w₁, Q.B_zero_left]
      have h2qw1 : (2 : ℕ) • Q.q w₁.1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
        have h22 : (2 : ℕ) • ((2 : ℕ) • Q.q w₁.1) = 0 := by rw [← mul_nsmul]; exact h4q w₁
        refine (addCircle_two_torsion h22).resolve_left fun h0 => ?_
        rcases addCircle_two_torsion h0 with hq0 | hqh
        · exact hw₁ (Subtype.ext (Q.q_aniso _ hq0))
        · exact hBorth_no_half w₁ hqh
      have h2qw2 : (2 : ℕ) • Q.q w₂.1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
        have h22 : (2 : ℕ) • ((2 : ℕ) • Q.q w₂.1) = 0 := by rw [← mul_nsmul]; exact h4q w₂
        refine (addCircle_two_torsion h22).resolve_left fun h0 => ?_
        rcases addCircle_two_torsion h0 with hq0 | hqh
        · exact hw₂_ne0 (Subtype.ext (Q.q_aniso _ hq0))
        · exact hBorth_no_half w₂ hqh
      have h2qsum : (2 : ℕ) • Q.q (w₁.1 + w₂.1) = 0 := by
        rw [Q.q_add, smul_add, smul_add, h2qw1, h2qw2, h2B12, add_zero]
        rw [← two_nsmul, ← e1_eq_one_iff, e1_nsmul, e1_half]; norm_num
      rcases addCircle_two_torsion h2qsum with hq0 | hqh
      · exact hsum_ne (Q.q_aniso _ hq0)
      · exact hBorth_no_half ⟨w₁.1 + w₂.1, by rw [map_add, w₁.2, w₂.2, add_zero]⟩ hqh
    -- Therefore A ≃ Fin 4 via k ↦ k • v, and gaussSum = 2 * e1(q(v)) is nonreal!
    let zeroB : Borth := ⟨0, map_zero _⟩
    let e4 : Fin 4 ≃ A :=
      { toFun := fun k => k.val • v
        invFun := fun a => (splitV.symm a).1
        left_inv := fun k => by
          have : splitV.symm (k.val • v) = (k, zeroB) := by
            apply splitV.injective; rw [splitV.apply_symm_apply]; simp [splitV, zeroB]
          dsimp only; rw [this]
        right_inv := fun a => by
          have hsub : (splitV.symm a).2 = zeroB := Subsingleton.elim _ _
          have h := splitV.apply_symm_apply a
          change (splitV.symm a).1.val • v + (splitV.symm a).2.1 = a at h
          rw [hsub] at h; simpa [zeroB] using h }
    have hS : Q.gaussSum = 2 * e1 (Q.q v) := by
      unfold AnisoQuadGroup.gaussSum
      rw [← Equiv.sum_comp e4, Fin.sum_univ_four]
      change e1 (Q.q ((0 : ℕ) • v)) + e1 (Q.q ((1 : ℕ) • v)) + e1 (Q.q ((2 : ℕ) • v)) +
        e1 (Q.q ((3 : ℕ) • v)) = 2 * e1 (Q.q v)
      have h3v : (3 : ℕ) • v = -v := by
        have h4v := h4 v
        have : (3 : ℕ) • v + v = (4 : ℕ) • v := by rw [← succ_nsmul]
        exact eq_neg_of_add_eq_zero_left (this.trans h4v)
      rw [zero_nsmul, Q.q_zero, e1_zero, one_nsmul, hq2v, e1_half, h3v, Q.q_neg]
      ring
    have hev4 : (e1 (Q.q v)) ^ 4 = -1 := by
      rw [← e1_nsmul, h4qv, e1_half]
    have him0 : (e1 (Q.q v)).im = 0 := by
      have := congrArg Complex.im hS
      rw [him] at this
      have h2re : (2 * e1 (Q.q v)).im = 2 * (e1 (Q.q v)).im := by simp
      rw [h2re] at this; linarith
    have hre_pow : ((e1 (Q.q v)).re : ℝ) ^ 4 = -1 := by
      have hreal : e1 (Q.q v) = ((e1 (Q.q v)).re : ℂ) := Complex.ext rfl (by simp [him0])
      rw [hreal] at hev4
      have hpow : ((((e1 (Q.q v)).re : ℝ) ^ 4 : ℝ) : ℂ) = (-1 : ℂ) := by
        rw [Complex.ofReal_pow]; exact hev4
      exact_mod_cast hpow
    have hnn : (0 : ℝ) ≤ ((e1 (Q.q v)).re) ^ 4 := by positivity
    linarith
  -- Step 3: Elementary 2-group (2 • a = 0). Let K = ker(a ↦ 2 • q(a))!
  let f : A →+ AddCircle (1 : ℝ) :=
    { toFun := fun a => (2 : ℕ) • Q.q a
      map_zero' := by simp [Q.q_zero]
      map_add' := fun a b => by
        rw [Q.q_add, smul_add, smul_add]
        have h2B : (2 : ℕ) • Q.B a b = 0 := by
          rw [← Q.B_nsmul_left, h2 a, Q.B_zero_left]
        rw [h2B, add_zero] }
  have hf_vals : ∀ a : A, f a = 0 ∨ f a = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := fun a => by
    apply addCircle_two_torsion
    change (2 : ℕ) • ((2 : ℕ) • Q.q a) = 0
    rw [Q.two_q, ← Q.B_nsmul_left, h2 a, Q.B_zero_left]
  let K := f.ker
  let : Fintype K := Fintype.ofFinite K
  have hK_idx : Fintype.card A ≤ 2 * Fintype.card K := by
    by_cases hall : ∀ a : A, a ∈ K
    · have hcardK : Fintype.card K = Fintype.card A := by
        let eK : K ≃ A :=
          { toFun := Subtype.val
            invFun := fun a => ⟨a, hall a⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Fintype.card_congr eK
      omega
    · push Not at hall
      obtain ⟨u, hu⟩ := hall
      have hfu : f u = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := (hf_vals u).resolve_left hu
      let eAK : Bool × K ≃ A :=
        { toFun := fun p => if p.1 then u + p.2.1 else p.2.1
          invFun := fun a => if ha : a ∈ K then (false, ⟨a, ha⟩)
            else (true, ⟨a - u, by
              change f (a - u) = 0
              rw [map_sub, (hf_vals a).resolve_left ha, hfu, sub_self]⟩)
          left_inv := fun ⟨b, ⟨k, hk⟩⟩ => by
            cases b
            · simp [hk]
            · have hnot : u + k ∉ K := fun hmem => by
                change f (u + k) = 0 at hmem
                rw [map_add, hk, add_zero] at hmem; exact hu hmem
              simp [hnot]
          right_inv := fun a => by
            by_cases ha : a ∈ K <;> simp [ha] }
      have hEq : Fintype.card A = 2 * Fintype.card K := by
        rw [← Fintype.card_congr eAK, Fintype.card_prod, Fintype.card_bool]
      omega
  -- Show |K| ≤ 4 (otherwise 3 independent elements in K give an isotropic sum!)
  have hK_le4 : Fintype.card K ≤ 4 := by
    by_contra hgt4
    push Not at hgt4
    have hK_half : ∀ k : K, k.1 ≠ 0 → Q.q k.1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := fun k hk =>
      (addCircle_two_torsion k.2).resolve_left fun h0 => hk (Q.q_aniso _ h0)
    have hK_gt1 : 1 < Fintype.card K := by omega
    obtain ⟨k₁, hk₁⟩ : ∃ k : K, k ≠ 0 := Fintype.exists_ne_of_one_lt_card hK_gt1 0
    have hcard_s2 : 0 < (Finset.univ \ ({0, k₁} : Finset K)).card := by
      have hle : ({0, k₁} : Finset K).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
    obtain ⟨k₂, hk₂_mem⟩ := Finset.card_pos.mp hcard_s2
    have hk₂_ne0 : k₂ ≠ 0 := fun h => by simp [h] at hk₂_mem
    have hk₂_ne1 : k₂ ≠ k₁ := fun h => by simp [h] at hk₂_mem
    let S4 : Finset K := {0, k₁, k₂, k₁ + k₂}
    have hcard_s3 : 0 < (Finset.univ \ S4).card := by
      have hle : S4.card ≤ 4 := by
        have h1 : S4.card ≤ ({k₁, k₂, k₁ + k₂} : Finset K).card + 1 := Finset.card_insert_le _ _
        have h2 : ({k₁, k₂, k₁ + k₂} : Finset K).card ≤ ({k₂, k₁ + k₂} : Finset K).card + 1 :=
          Finset.card_insert_le _ _
        have h3 : ({k₂, k₁ + k₂} : Finset K).card ≤ 2 := Finset.card_le_two
        omega
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
    obtain ⟨k₃, hk₃_mem⟩ := Finset.card_pos.mp hcard_s3
    have hk₃_notin : k₃ ∉ S4 := (Finset.mem_sdiff.mp hk₃_mem).2
    have h2K : ∀ x : K, x + x = 0 := fun x => Subtype.ext (by rw [← two_nsmul]; exact h2 x.1)
    have hne_pair : ∀ x y : K, x ≠ y → x + y ≠ 0 := fun x y hxy h0 => by
      apply hxy
      calc x = x + (x + y) := by rw [h0, add_zero]
        _ = (x + x) + y := by abel
        _ = y := by rw [h2K x, zero_add]
    have h12_ne : k₁ + k₂ ≠ 0 := hne_pair k₁ k₂ hk₂_ne1.symm
    have h13_ne : k₁ + k₃ ≠ 0 := hne_pair k₁ k₃ fun h => hk₃_notin (by simp [S4, h])
    have h23_ne : k₂ + k₃ ≠ 0 := hne_pair k₂ k₃ fun h => hk₃_notin (by simp [S4, h])
    have h123_ne : k₁ + k₂ + k₃ ≠ 0 := hne_pair (k₁ + k₂) k₃ fun h => hk₃_notin (by simp [S4, h])
    have h3_ne0 : k₃ ≠ 0 := fun h => hk₃_notin (by simp [S4, h])
    have hB_half : ∀ x y : K, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
        Q.B x.1 y.1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := fun x y hx hy hxy => by
      have h := Q.q_add x.1 y.1
      have hxy' : Q.q (x.1 + y.1) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) :=
        hK_half (x + y) (fun h0 => hxy (Subtype.ext h0))
      rw [hxy', hK_half x (fun h0 => hx (Subtype.ext h0)),
        hK_half y (fun h0 => hy (Subtype.ext h0))] at h
      have h2half : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [← two_nsmul, ← e1_eq_one_iff, e1_nsmul, e1_half]; norm_num
      have hadd := congrArg (· + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) h
      rw [h2half, zero_add] at hadd
      have := congrArg (· + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) hadd.symm
      rw [zero_add, add_assoc, h2half, add_zero] at this
      exact this
    have hq123 : Q.q (k₁.1 + k₂.1 + k₃.1) = 0 := by
      rw [Q.q_add, Q.q_add, Q.B_symm (k₁.1 + k₂.1) k₃.1, map_add,
        Q.B_symm k₃.1 k₁.1, Q.B_symm k₃.1 k₂.1,
        hK_half k₁ (fun h0 => hk₁ (Subtype.ext h0)),
        hK_half k₂ (fun h0 => hk₂_ne0 (Subtype.ext h0)),
        hK_half k₃ (fun h0 => h3_ne0 (Subtype.ext h0)),
        hB_half k₁ k₂ hk₁ hk₂_ne0 h12_ne,
        hB_half k₁ k₃ hk₁ h3_ne0 h13_ne,
        hB_half k₂ k₃ hk₂_ne0 h3_ne0 h23_ne]
      have h2half : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [← two_nsmul, ← e1_eq_one_iff, e1_nsmul, e1_half]; norm_num
      calc ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + (1 / 2 : ℝ) + (1 / 2 : ℝ) + (1 / 2 : ℝ) + ((1 / 2 : ℝ) + (1 / 2 : ℝ))
          = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) + ((1 / 2 : ℝ) + (1 / 2 : ℝ)) + ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by abel
        _ = 0 := by rw [h2half, add_zero, add_zero]
    exact h123_ne (Subtype.ext (Q.q_aniso _ hq123))
  -- Therefore 2^(2e) = |A| ≤ 2 * |K| ≤ 8 ⇒ e = 1 and |A| = 4!
  have he_eq : e = 1 := by
    have h8 : 2 ^ (2 * e) ≤ 8 := by linarith
    by_contra hne
    have he2 : 2 ≤ e := by omega
    have h16 : 16 ≤ 2 ^ (2 * e) :=
      (by norm_num : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  refine ⟨he_eq, ?_⟩
  have hcard4 : Fintype.card A = 4 := by rw [hcard, he_eq]; norm_num
  -- Show K = ⊤ (all elements of A have 2 • q(a) = 0), else gaussSum ∈ {0, 2I, -2I}, impossible!
  have hK_top : ∀ a : A, a ∈ K := by
    by_contra hnot
    push Not at hnot
    obtain ⟨u, hu⟩ := hnot
    have hfu : f u = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := (hf_vals u).resolve_left hu
    let eAK : Bool × K ≃ A :=
      { toFun := fun p => if p.1 then u + p.2.1 else p.2.1
        invFun := fun a => if ha : a ∈ K then (false, ⟨a, ha⟩)
          else (true, ⟨a - u, by
            change f (a - u) = 0
            rw [map_sub, (hf_vals a).resolve_left ha, hfu, sub_self]⟩)
        left_inv := fun ⟨b, ⟨k, hk⟩⟩ => by
          cases b
          · simp [hk]
          · have hnot' : u + k ∉ K := fun hmem => by
              change f (u + k) = 0 at hmem
              rw [map_add, hk, add_zero] at hmem; exact hu hmem
            simp [hnot']
        right_inv := fun a => by by_cases ha : a ∈ K <;> simp [ha] }
    have hcardK : Fintype.card K = 2 := by
      have hEq : Fintype.card A = 2 * Fintype.card K := by
        rw [← Fintype.card_congr eAK, Fintype.card_prod, Fintype.card_bool]
      omega
    obtain ⟨k, hk_ne⟩ : ∃ k : K, k ≠ 0 := Fintype.exists_ne_of_one_lt_card (by omega) 0
    have hK_univ : (Finset.univ : Finset K) = {0, k} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, hcardK, Finset.card_pair hk_ne.symm]
    have hqk : Q.q k.1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) :=
      (addCircle_two_torsion k.2).resolve_left fun h0 => hk_ne (Subtype.ext (Q.q_aniso _ h0))
    have hS : Q.gaussSum = e1 (Q.q u) + e1 (Q.q (u + k.1)) := by
      unfold AnisoQuadGroup.gaussSum
      rw [← Equiv.sum_comp eAK, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, eAK, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true, hK_univ]
      rw [Finset.sum_pair hk_ne.symm, Finset.sum_pair hk_ne.symm]
      change (e1 (Q.q (u + 0)) + e1 (Q.q (u + k.1))) + (e1 (Q.q 0) + e1 (Q.q k.1)) = _
      rw [add_zero, Q.q_zero, e1_zero, hqk, e1_half]; ring
    have hpure : ∀ a : A, f a = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) → (e1 (Q.q a)).re = 0 := fun a hfa => by
      have hsq : (e1 (Q.q a)) ^ 2 = -1 := by rw [← e1_nsmul]; exact (congrArg e1 hfa).trans e1_half
      have h1 := congrArg Complex.re hsq
      have h2 := congrArg Complex.im hsq
      simp only [sq, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.one_re,
        Complex.neg_im, Complex.one_im, neg_zero] at h1 h2
      rcases mul_eq_zero.mp (show (e1 (Q.q a)).re * (e1 (Q.q a)).im = 0 by linarith) with hre | him'
      · exact hre
      · rw [him'] at h1; nlinarith [sq_nonneg (e1 (Q.q a)).re]
    have hre0 : Q.gaussSum.re = 0 := by
      rw [hS, Complex.add_re, hpure u hfu, hpure (u + k.1) (by rw [map_add, hfu, k.2, add_zero]), add_zero]
    exact hne (Complex.ext hre0 him)
  -- All 3 nonzero elements of A have q(a) = 1/2, so gaussSum = 1 + 3 * (-1) = -2!
  unfold AnisoQuadGroup.gaussSum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : A)), Q.q_zero, e1_zero]
  have hnz : ∀ a ∈ Finset.univ.erase (0 : A), e1 (Q.q a) = -1 := fun a ha => by
    have hqa : Q.q a = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) :=
      (addCircle_two_torsion (hK_top a)).resolve_left fun h0 => Finset.ne_of_mem_erase ha (Q.q_aniso _ h0)
    rw [hqa, e1_half]
  rw [Finset.sum_congr rfl hnz, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, hcard4]
  norm_num

private lemma anisoQuadGroup_odd_prod : ∀ (n : ℕ), 1 ≤ n → Odd n →
    ∀ (B : Type*) [AddCommGroup B] [Fintype B] (QB : AnisoQuadGroup B),
      Fintype.card B = n ^ 2 →
      (∏ p ∈ n.primeFactors, p) = n ∧
      QB.gaussSum = ∏ p ∈ n.primeFactors, (-(p : ℂ)) ∧
      (Nat.Prime n → ∀ a : B, n • a = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1 hn_odd B _ _ QB hcardB
    by_cases hn_eq1 : n = 1
    · subst hn_eq1
      have hsub : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp (by rw [hcardB]; norm_num)
      refine ⟨by simp, ?_, fun hp => (Nat.not_prime_one hp).elim⟩
      unfold AnisoQuadGroup.gaussSum
      have huniv : (Finset.univ : Finset B) = {0} := by
        ext a; simp [Subsingleton.elim a 0]
      rw [huniv, Finset.sum_singleton, QB.q_zero, e1_zero]
      simp
    · let p : ℕ := n.minFac
      have hp_prime : Nat.Prime p := Nat.minFac_prime hn_eq1
      have : Fact p.Prime := ⟨hp_prime⟩
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_odd : Odd p := by
        rcases hp_prime.eq_two_or_odd' with h2 | hodd
        · exfalso; rw [h2] at hp_dvd
          obtain ⟨k, hk⟩ := hn_odd; obtain ⟨r, hr⟩ := hp_dvd; omega
        · exact hodd
      let e : ℕ := n.factorization p
      have he1 : 1 ≤ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (Nat.support_factorization n ▸ Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩))
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      let m : ℕ := n / p ^ e
      have hm_mul : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm_mul; omega
      have hm_odd : Odd m := by
        by_contra hev
        have h2m : 2 ∣ m := (Nat.not_odd_iff_even.mp hev).two_dvd
        have h2n : 2 ∣ n := hm_mul ▸ dvd_mul_of_dvd_right h2m _
        obtain ⟨k, hk⟩ := hn_odd; obtain ⟨r, hr⟩ := h2n; omega
      have hp_not_dvd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp_prime (by omega : n ≠ 0)
      have hcop_pm : Nat.Coprime (p ^ e) m :=
        (hp_prime.coprime_iff_not_dvd.mpr hp_not_dvd_m).pow_left e
      have hcop_sq : Nat.Coprime (p ^ (2 * e)) (m ^ 2) := by
        have : p ^ (2 * e) = (p ^ e) ^ 2 := by rw [← pow_mul, mul_comm]
        rw [this]; exact hcop_pm.pow 2 2
      have hcard_split : Fintype.card B = p ^ (2 * e) * m ^ 2 := by
        rw [hcardB, ← hm_mul, mul_pow, ← pow_mul, mul_comm e 2]
      obtain ⟨Ap, Am, _, _, Qp, Qm, hcard_Ap, hcard_Am, hsum_split, _, _⟩ :=
        anisoQuadGroup_split QB hcard_split hcop_sq
      obtain ⟨hAp_elem, he_eq, hSp⟩ := anisoQuadGroup_odd_prime Qp hp_odd he1 hcard_Ap
      have hmlt : m < n := by
        have hgt : 1 < p ^ e := one_lt_pow₀ hp_prime.one_lt (by omega)
        nlinarith
      obtain ⟨hm_prod_nat, hm_prod, _⟩ := ih m hmlt hm_pos hm_odd Am Qm hcard_Am
      have hn_eq : n = p * m := by rw [← hm_mul, he_eq, pow_one]
      have hpf : n.primeFactors = insert p m.primeFactors := by
        rw [hn_eq, Nat.primeFactors_mul hp_prime.ne_zero (by omega : m ≠ 0), hp_prime.primeFactors]
        simp
      have hp_notin_m : p ∉ m.primeFactors := fun hmem =>
        hp_not_dvd_m (Nat.dvd_of_mem_primeFactors hmem)
      refine ⟨?_, ?_, ?_⟩
      · rw [hpf, Finset.prod_insert hp_notin_m, hm_prod_nat, ← hn_eq]
      · rw [hsum_split, hSp, hm_prod, hpf, Finset.prod_insert hp_notin_m]
      · intro hn_prime a
        have hp_eq_n : p = n := (Nat.prime_dvd_prime_iff_eq hp_prime hn_prime).mp hp_dvd
        have hcard_eq : Fintype.card Ap = Fintype.card B := by
          rw [hcard_Ap, hcardB, he_eq, mul_one, hp_eq_n]
        have ha_mem : a ∈ Ap := by
          have : (Finset.univ.filter fun x : B => x ∈ Ap).card = Fintype.card B := by
            rw [← Fintype.card_subtype, hcard_eq]
          have hsub : (Finset.univ.filter fun x : B => x ∈ Ap) = Finset.univ :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [this, Finset.card_univ])
          exact (Finset.mem_filter.mp (hsub ▸ Finset.mem_univ a)).2
        have hpa : p • (⟨a, ha_mem⟩ : Ap) = 0 := hAp_elem ⟨a, ha_mem⟩
        rw [← hp_eq_n]
        exact congrArg Subtype.val hpa

private lemma anisoQuadGroup_prime_factor_prod {A : Type*} [AddCommGroup A] [Fintype A]
    (Q : AnisoQuadGroup A) (d : ℕ) (hd_pos : 1 ≤ d) (hcard : Fintype.card A = d ^ 2)
    (hsum : Q.gaussSum = -(d : ℂ)) :
    (∏ p ∈ d.primeFactors, p) = d ∧
    Odd d.primeFactors.card ∧
    (Nat.Prime d → Odd d → ∀ a : A, d • a = 0) := by
  have hd_ne : d ≠ 0 := by omega
  let e : ℕ := d.factorization 2
  have h2e_dvd : 2 ^ e ∣ d := Nat.ordProj_dvd d 2
  let m : ℕ := d / 2 ^ e
  have hm_mul : 2 ^ e * m = d := Nat.mul_div_cancel' h2e_dvd
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm_mul; omega
  have h2_not_dvd_m : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hd_ne
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  have hcop_2m : Nat.Coprime (2 ^ e) m := hm_odd.coprime_two_left.pow_left e
  have hcop_sq : Nat.Coprime (2 ^ (2 * e)) (m ^ 2) := by
    have : 2 ^ (2 * e) = (2 ^ e) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [this]; exact hcop_2m.pow 2 2
  have hcard_split : Fintype.card A = 2 ^ (2 * e) * m ^ 2 := by
    rw [hcard, ← hm_mul, mul_pow, ← pow_mul, mul_comm e 2]
  obtain ⟨A2, Am, _, _, Q2, Qm, hcard_A2, hcard_Am, hsum_split, _, _⟩ :=
    anisoQuadGroup_split Q hcard_split hcop_sq
  obtain ⟨hm_prod_nat, hm_prod, _⟩ := anisoQuadGroup_odd_prod m hm_pos hm_odd Am Qm hcard_Am
  have hprod_both : (∏ p ∈ d.primeFactors, p) = d ∧
      Q.gaussSum = ∏ p ∈ d.primeFactors, (-(p : ℂ)) := by
    by_cases he0 : e = 0
    · have hm_eq_d : m = d := by rw [← hm_mul, he0, pow_zero, one_mul]
      have hsub2 : Subsingleton A2 := Fintype.card_le_one_iff_subsingleton.mp (by rw [hcard_A2, he0]; norm_num)
      have hS2 : Q2.gaussSum = 1 := by
        unfold AnisoQuadGroup.gaussSum
        have huniv : (Finset.univ : Finset A2) = {0} := by ext a; simp [Subsingleton.elim a 0]
        rw [huniv, Finset.sum_singleton, Q2.q_zero, e1_zero]
      rw [hsum_split, hS2, one_mul, ← hm_eq_d]
      exact ⟨hm_prod_nat, hm_prod⟩
    · have he1 : 1 ≤ e := by omega
      have hQm_im : Qm.gaussSum.im = 0 := by
        rw [hm_prod]
        have hreal : (∏ p ∈ m.primeFactors, (-(p : ℂ))) =
            ((∏ p ∈ m.primeFactors, (-(p : ℝ)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun p _ => by simp
        rw [hreal, Complex.ofReal_im]
      have hQm_ne : Qm.gaussSum ≠ 0 := by
        rw [hm_prod, Finset.prod_ne_zero_iff]
        intro p hp
        exact neg_ne_zero.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
      have hQ2_ne : Q2.gaussSum ≠ 0 := fun h0 => by
        rw [hsum_split, h0, zero_mul] at hsum
        have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd_ne
        exact neg_ne_zero.mpr hdC hsum.symm
      have hQ2_im : Q2.gaussSum.im = 0 := by
        have hreal_m : Qm.gaussSum = (Qm.gaussSum.re : ℂ) := Complex.ext rfl (by simp [hQm_im])
        have hre_m_ne : Qm.gaussSum.re ≠ 0 := fun h0 => hQm_ne (by rw [hreal_m, h0]; simp)
        have hprod_im := congrArg Complex.im (hsum_split.symm.trans hsum)
        rw [hreal_m, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at hprod_im
        simp only [Complex.neg_im, Complex.natCast_im, neg_zero] at hprod_im
        exact (mul_eq_zero.mp hprod_im).resolve_right hre_m_ne
      obtain ⟨he_eq, hS2⟩ := anisoQuadGroup_two Q2 he1 hcard_A2 hQ2_im hQ2_ne
      have hd_eq : d = 2 * m := by rw [← hm_mul, he_eq, pow_one]
      have hpf : d.primeFactors = insert 2 m.primeFactors := by
        rw [hd_eq, Nat.primeFactors_mul (by norm_num) (by omega : m ≠ 0), Nat.prime_two.primeFactors]
        simp
      have h2_notin_m : 2 ∉ m.primeFactors := fun hmem =>
        h2_not_dvd_m (Nat.dvd_of_mem_primeFactors hmem)
      refine ⟨?_, ?_⟩
      · rw [hpf, Finset.prod_insert h2_notin_m, hm_prod_nat, ← hd_eq]
      · rw [hsum_split, hS2, hm_prod, hpf, Finset.prod_insert h2_notin_m]
        simp
  obtain ⟨hprod_d, hprod⟩ := hprod_both
  refine ⟨hprod_d, ?_, ?_⟩
  · have hprod_C : (∏ p ∈ d.primeFactors, (-(p : ℂ))) = (-1 : ℂ) ^ d.primeFactors.card * (d : ℂ) := by
      calc ∏ p ∈ d.primeFactors, (-(p : ℂ))
          = ∏ p ∈ d.primeFactors, ((-1 : ℂ) * (p : ℂ)) := Finset.prod_congr rfl fun _ _ => by ring
        _ = (∏ _p ∈ d.primeFactors, (-1 : ℂ)) * (∏ p ∈ d.primeFactors, (p : ℂ)) := Finset.prod_mul_distrib
        _ = (-1 : ℂ) ^ d.primeFactors.card * (d : ℂ) := by
            rw [Finset.prod_const, ← Nat.cast_prod, hprod_d]
    rw [hsum, hprod_C] at hprod
    have hpow_neg1 : (-1 : ℂ) ^ d.primeFactors.card = -1 := by
      have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd_ne
      apply mul_right_cancel₀ hdC
      linear_combination -hprod
    rcases Nat.even_or_odd d.primeFactors.card with hev | hodd
    · exfalso; rw [hev.neg_one_pow] at hpow_neg1; norm_num at hpow_neg1
    · exact hodd
  · intro hd_prime hd_odd a
    exact (anisoQuadGroup_odd_prod d hd_pos hd_odd A Q hcard).2.2 hd_prime a

private lemma not_sq_dvd_of_prod_primeFactors {d q : ℕ} (hd0 : d ≠ 0) (hq : Nat.Prime q)
    (hprod : (∏ p ∈ d.primeFactors, p) = d) (hsq : q ^ 2 ∣ d) : False := by
  have hqdvd : q ∣ d := dvd_trans (dvd_pow_self q (by norm_num : 2 ≠ 0)) hsq
  have hqmem : q ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqdvd, hd0⟩
  rw [← Finset.mul_prod_erase _ _ hqmem] at hprod
  rw [← hprod, sq] at hsq
  have hdvd_rest : q ∣ ∏ p ∈ d.primeFactors.erase q, p :=
    (mul_dvd_mul_iff_left hq.ne_zero).mp hsq
  have hdvd_mem : ∀ (s : Finset ℕ), q ∣ (∏ p ∈ s, p) → ∃ p ∈ s, q ∣ p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro h1; simp only [Finset.prod_empty] at h1
      exact (hq.not_dvd_one h1).elim
    | @insert a t ha ih =>
      intro hmul
      rw [Finset.prod_insert ha] at hmul
      rcases hq.dvd_mul.mp hmul with hqa | hqt
      · exact ⟨a, Finset.mem_insert_self a t, hqa⟩
      · obtain ⟨p, hp, hqp⟩ := ih hqt
        exact ⟨p, Finset.mem_insert_of_mem hp, hqp⟩
  obtain ⟨p, hp_mem, hqp⟩ := hdvd_mem _ hdvd_rest
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp_mem)
  exact Finset.ne_of_mem_erase hp_mem ((Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp).symm

private lemma not_odd_card_of_mul_two_primes {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (hodd : Odd (p * q).primeFactors.card) : False := by
  have hpf : (p * q).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    ext x; simp
  rw [hpf, Finset.card_pair hpq] at hodd
  obtain ⟨k, hk⟩ := hodd; omega

private lemma squarefree_odd_primeFactors_le32 {d : ℕ} (hd1 : 1 ≤ d) (hd32 : d ≤ 32)
    (hprod : (∏ p ∈ d.primeFactors, p) = d)
    (hodd : Odd d.primeFactors.card) :
    d ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 30, 31} : Finset ℕ) := by
  interval_cases d
  · exfalso; rw [Nat.primeFactors_one, Finset.card_empty] at hodd
    obtain ⟨k, hk⟩ := hodd; omega
  · decide
  · decide
  · exfalso; exact not_sq_dvd_of_prod_primeFactors (q := 2) (by norm_num) Nat.prime_two hprod (by norm_num)
  · decide
  · exfalso; exact not_odd_card_of_mul_two_primes (p := 2) (q := 3) (by decide) (by decide) (by decide) hodd
  · decide
  · exfalso; exact not_sq_dvd_of_prod_primeFactors (q := 2) (by norm_num) Nat.prime_two hprod (by norm_num)
  · exfalso; exact not_sq_dvd_of_prod_primeFactors (q := 3) (by norm_num) (by decide) hprod (by norm_num)
  · exfalso; exact not_odd_card_of_mul_two_primes (p := 2) (q := 5) (by decide) (by decide) (by decide) hodd
  · decide
  · exfalso; exact not_sq_dvd_of_prod_primeFactors (q := 2) (by norm_num) Nat.prime_two hprod (by norm_num)
  · decide
  · exfalso; exact not_odd_card_of_mul_two_primes (p := 2) (q := 7) (by decide) (by decide) (by decide) hodd
  · exfalso; exact not_odd_card_of_mul_two_primes (p := 3) (q := 5) (by decide) (by decide) (by decide) hodd
  · exfalso; exact not_sq_dvd_of_prod_primeFactors (q := 2) (by norm_num) Nat.prime_two hprod (by norm_num)
  · decide
  · exfalso; exact not_sq_dvd_of_prod_primeFactors (q := 3) (by norm_num) (by decide) hprod (by norm_num)
  · decide
  · exfalso; exact not_sq_dvd_of_prod_primeFactors (q := 2) (by norm_num) Nat.prime_two hprod (by norm_num)
  · exfalso; exact not_odd_card_of_mul_two_primes (p := 3) (q := 7) (by decide) (by decide) (by decide) hodd
  · exfalso; exact not_odd_card_of_mul_two_primes (p := 2) (q := 11) (by decide) (by decide) (by decide) hodd
  · decide
  · exfalso; exact not_sq_dvd_of_prod_primeFactors (q := 2) (by norm_num) Nat.prime_two hprod (by norm_num)
  · exfalso; exact not_sq_dvd_of_prod_primeFactors (q := 5) (by norm_num) (by decide) hprod (by norm_num)
  · exfalso; exact not_odd_card_of_mul_two_primes (p := 2) (q := 13) (by decide) (by decide) (by decide) hodd
  · exfalso; exact not_sq_dvd_of_prod_primeFactors (q := 3) (by norm_num) (by decide) hprod (by norm_num)
  · exfalso; exact not_sq_dvd_of_prod_primeFactors (q := 2) (by norm_num) Nat.prime_two hprod (by norm_num)
  · decide
  · decide
  · decide
  · exfalso; exact not_sq_dvd_of_prod_primeFactors (q := 2) (by norm_num) Nat.prime_two hprod (by norm_num)

/-! ## §2.2 (Part A): 4D Complex Gaussian Poisson Summation & Discriminant Gauss Sum -/

private lemma pow_mul_exp_neg_sq_le {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |t| ^ m * Real.exp (-c * t ^ 2) ≤ B := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨1, zero_le_one, fun t => ?_⟩
    simp only [pow_zero, one_mul]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    refine ⟨(1 + (m : ℝ) / c) ^ m, by positivity, fun t => ?_⟩
    have h1 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
    have h2 : (c / (m : ℝ)) * t ^ 2 ≤ Real.exp ((c / (m : ℝ)) * t ^ 2) := by
      linarith [Real.add_one_le_exp ((c / (m : ℝ)) * t ^ 2)]
    have hsq : t ^ 2 ≤ ((m : ℝ) / c) * Real.exp ((c / (m : ℝ)) * t ^ 2) := by
      calc t ^ 2 = ((m : ℝ) / c) * ((c / (m : ℝ)) * t ^ 2) := by field_simp [hc.ne', hm_pos.ne']
        _ ≤ ((m : ℝ) / c) * Real.exp ((c / (m : ℝ)) * t ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
    have he1 : 1 ≤ Real.exp ((c / (m : ℝ)) * t ^ 2) := Real.one_le_exp (by positivity)
    have habs : |t| ≤ (1 + (m : ℝ) / c) * Real.exp ((c / (m : ℝ)) * t ^ 2) := by nlinarith
    have hpow : |t| ^ m ≤ (1 + (m : ℝ) / c) ^ m * Real.exp (c * t ^ 2) := by
      calc |t| ^ m ≤ ((1 + (m : ℝ) / c) * Real.exp ((c / (m : ℝ)) * t ^ 2)) ^ m :=
            pow_le_pow_left₀ (abs_nonneg t) habs m
        _ = (1 + (m : ℝ) / c) ^ m * (Real.exp ((c / (m : ℝ)) * t ^ 2)) ^ m := mul_pow _ _ _
        _ = (1 + (m : ℝ) / c) ^ m * Real.exp (c * t ^ 2) := by
            rw [← Real.exp_natCast_mul]; congr 2; field_simp [hm_pos.ne']
    have hexp_cancel : Real.exp (c * t ^ 2) * Real.exp (-c * t ^ 2) = 1 := by
      rw [← Real.exp_add]; simp
    calc |t| ^ m * Real.exp (-c * t ^ 2)
        ≤ ((1 + (m : ℝ) / c) ^ m * Real.exp (c * t ^ 2)) * Real.exp (-c * t ^ 2) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = (1 + (m : ℝ) / c) ^ m := by rw [mul_assoc, hexp_cancel, mul_one]

private lemma polynomial_eval_hasDerivAt_real (P : Polynomial ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => Polynomial.eval (x : ℂ) P) (Polynomial.eval (t : ℂ) P.derivative) t := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add, Polynomial.derivative_add]
    exact ihp.add ihq
  | monomial n a =>
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    have hlin : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    cases n with
    | zero =>
      simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_mul]
      exact hasDerivAt_const t a
    | succ k =>
      have hp := (hlin.pow (k + 1)).const_mul a
      convert hp using 1
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one]
      ring

private def gauss1dFun (β : ℂ) (η : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (-(π : ℂ) * β * (t : ℂ) ^ 2 + 2 * (π : ℂ) * Complex.I * (η : ℂ) * (t : ℂ))

private lemma gauss1dFun_norm (β : ℂ) (η t : ℝ) :
    ‖gauss1dFun β η t‖ = Real.exp (-π * β.re * t ^ 2) := by
  unfold gauss1dFun
  rw [Complex.norm_exp]
  congr 1
  have h1 : (-(π : ℂ) * β * (t : ℂ) ^ 2).re = -π * β.re * t ^ 2 := by
    rw [show -(π : ℂ) * β * (t : ℂ) ^ 2 = ((-(π * t ^ 2) : ℝ) : ℂ) * β by push_cast; ring]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
  have h2 : (2 * (π : ℂ) * Complex.I * (η : ℂ) * (t : ℂ)).re = 0 := by
    rw [show 2 * (π : ℂ) * Complex.I * (η : ℂ) * (t : ℂ) = (((2 * π * η * t : ℝ) : ℂ)) * Complex.I by
      push_cast; ring]
    simp
  rw [Complex.add_re, h1, h2, add_zero]

private lemma gauss1dFun_hasDerivAt (β : ℂ) (η t : ℝ) :
    HasDerivAt (gauss1dFun β η)
      ((-2 * (π : ℂ) * β * (t : ℂ) + 2 * (π : ℂ) * Complex.I * (η : ℂ)) * gauss1dFun β η t) t := by
  have hlin : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun x : ℝ => (-(π : ℂ) * β) * (x : ℂ) ^ 2)
      ((-(π : ℂ) * β) * (2 * (t : ℂ) ^ (2 - 1) * 1)) t := (hlin.pow 2).const_mul _
  have h2 : HasDerivAt (fun x : ℝ => (2 * (π : ℂ) * Complex.I * (η : ℂ)) * (x : ℂ))
      ((2 * (π : ℂ) * Complex.I * (η : ℂ)) * 1) t := hlin.const_mul _
  have hadd : HasDerivAt (fun x : ℝ => -(π : ℂ) * β * (x : ℂ) ^ 2 + 2 * (π : ℂ) * Complex.I * (η : ℂ) * (x : ℂ))
      (-2 * (π : ℂ) * β * (t : ℂ) + 2 * (π : ℂ) * Complex.I * (η : ℂ)) t := by
    have hsum := h1.add h2
    have hval : (-(π : ℂ) * β) * (2 * (t : ℂ) ^ (2 - 1) * 1) + 2 * (π : ℂ) * Complex.I * (η : ℂ) * 1 =
        -2 * (π : ℂ) * β * (t : ℂ) + 2 * (π : ℂ) * Complex.I * (η : ℂ) := by
      simp only [Nat.reduceSub, pow_one, mul_one]; ring
    rw [hval] at hsum
    exact hsum
  have hcexp := hadd.cexp
  rw [mul_comm (Complex.exp _)] at hcexp
  exact hcexp

private lemma gauss1dFun_iteratedDeriv (β : ℂ) (η : ℝ) (n : ℕ) :
    ∃ P : Polynomial ℂ, ∀ t : ℝ,
      iteratedDeriv n (gauss1dFun β η) t = Polynomial.eval (t : ℂ) P * gauss1dFun β η t := by
  induction n with
  | zero =>
    exact ⟨1, fun t => by simp⟩
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    let Q : Polynomial ℂ := Polynomial.C (-2 * (π : ℂ) * β) * Polynomial.X +
      Polynomial.C (2 * (π : ℂ) * Complex.I * (η : ℂ))
    refine ⟨P.derivative + P * Q, fun t => ?_⟩
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (gauss1dFun β η) = fun x : ℝ => Polynomial.eval (x : ℂ) P * gauss1dFun β η x :=
      funext hP
    rw [hfun]
    have hd : HasDerivAt (fun x : ℝ => Polynomial.eval (x : ℂ) P * gauss1dFun β η x)
        (Polynomial.eval (t : ℂ) P.derivative * gauss1dFun β η t +
          Polynomial.eval (t : ℂ) P * ((-2 * (π : ℂ) * β * (t : ℂ) + 2 * (π : ℂ) * Complex.I * (η : ℂ)) *
            gauss1dFun β η t)) t :=
      (polynomial_eval_hasDerivAt_real P t).mul (gauss1dFun_hasDerivAt β η t)
    rw [hd.deriv]
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

private def gauss1dSchwartz (β : ℂ) (hβ : 0 < β.re) (η : ℝ) : 𝓢(ℝ, ℂ) where
  toFun := gauss1dFun β η
  smooth' := by
    unfold gauss1dFun
    have hc : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    exact (((contDiff_const.mul (hc.pow 2)).add (contDiff_const.mul hc))).cexp
  decay' k n := by
    obtain ⟨P, hP⟩ := gauss1dFun_iteratedDeriv β η n
    have hc : 0 < π * β.re := mul_pos Real.pi_pos hβ
    choose B hB_nn hB using fun m : ℕ => pow_mul_exp_neg_sq_le hc m
    refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * B (k + i), fun t => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hP t, norm_mul, gauss1dFun_norm, Real.norm_eq_abs]
    have hPeval : ‖Polynomial.eval (t : ℂ) P‖ ≤
        ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * |t| ^ i := by
      rw [Polynomial.eval_eq_sum_range]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |t| ^ k * (‖Polynomial.eval (t : ℂ) P‖ * Real.exp (-π * β.re * t ^ 2))
        = ‖Polynomial.eval (t : ℂ) P‖ * (|t| ^ k * Real.exp (-(π * β.re) * t ^ 2)) := by
          rw [show -π * β.re * t ^ 2 = -(π * β.re) * t ^ 2 by ring]; ring
      _ ≤ (∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * |t| ^ i) *
            (|t| ^ k * Real.exp (-(π * β.re) * t ^ 2)) :=
          mul_le_mul_of_nonneg_right hPeval (by positivity)
      _ = ∑ i ∈ Finset.range (P.natDegree + 1),
            ‖P.coeff i‖ * (|t| ^ (k + i) * Real.exp (-(π * β.re) * t ^ 2)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_add]; ring
      _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * B (k + i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hB (k + i) t) (norm_nonneg _)

private lemma gauss1dSchwartz_fourier (β : ℂ) (hβ : 0 < β.re) (η w : ℝ) :
    (𝓕 (gauss1dSchwartz β hβ η)) w =
      (1 / β ^ ((1 : ℂ) / 2)) * Complex.exp (-(π : ℂ) / β * (((w - η : ℝ) : ℂ) ^ 2)) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  have hfg := congr_fun (fourier_gaussian_pi hβ) (w - η)
  rw [Real.fourier_eq'] at hfg
  rw [← hfg]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change Complex.exp (((-2 * π * ⟪t, w⟫_ℝ : ℝ) : ℂ) * Complex.I) • gauss1dFun β η t =
    Complex.exp (((-2 * π * ⟪t, w - η⟫_ℝ : ℝ) : ℂ) * Complex.I) • Complex.exp (-(π : ℂ) * β * (t : ℂ) ^ 2)
  unfold gauss1dFun
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma poisson1d_gauss_integral (β : ℂ) (hβ : 0 < β.re) (r η : ℝ) :
    (∑' n : ℤ, Complex.exp (-(π : ℂ) * β * (((n : ℝ) + r : ℝ) : ℂ) ^ 2 +
        2 * (π : ℂ) * Complex.I * (η : ℂ) * (n : ℂ))) =
    ∑' m : ℤ, ∫ t : ℝ,
      Complex.exp (((-2 * π * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(π : ℂ) * β * (((t + r : ℝ) : ℂ) ^ 2) +
          2 * (π : ℂ) * Complex.I * (η : ℂ) * (t : ℂ)) := by
  have hpois := SchwartzMap.tsum_eq_tsum_fourier (gauss1dSchwartz β hβ η) r
  have hfac := congrArg (Complex.exp (-2 * (π : ℂ) * Complex.I * (η : ℂ) * (r : ℂ)) * ·) hpois
  rw [← tsum_mul_left, ← tsum_mul_left] at hfac
  have hLHS : (∑' n : ℤ, Complex.exp (-2 * (π : ℂ) * Complex.I * (η : ℂ) * (r : ℂ)) *
        (gauss1dSchwartz β hβ η) (r + (n : ℝ))) =
      ∑' n : ℤ, Complex.exp (-(π : ℂ) * β * (((n : ℝ) + r : ℝ) : ℂ) ^ 2 +
        2 * (π : ℂ) * Complex.I * (η : ℂ) * (n : ℂ)) := by
    refine tsum_congr fun n => ?_
    change Complex.exp _ * gauss1dFun β η (r + (n : ℝ)) = _
    unfold gauss1dFun
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hRHS : (∑' m : ℤ, Complex.exp (-2 * (π : ℂ) * Complex.I * (η : ℂ) * (r : ℂ)) *
        ((𝓕 (gauss1dSchwartz β hβ η)) (m : ℝ) * AddCircle.fourier m (r : AddCircle (1 : ℝ)))) =
      ∑' m : ℤ, ∫ t : ℝ,
        Complex.exp (((-2 * π * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(π : ℂ) * β * (((t + r : ℝ) : ℂ) ^ 2) +
            2 * (π : ℂ) * Complex.I * (η : ℂ) * (t : ℂ)) := by
    refine tsum_congr fun m => ?_
    rw [AddCircle.fourier_coe_apply, SchwartzMap.fourier_coe, Real.fourier_eq']
    have hshift : (∫ u : ℝ, Complex.exp (((-2 * π * ⟪u, (m : ℝ)⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          gauss1dFun β η u) =
        ∫ t : ℝ, Complex.exp (((-2 * π * ⟪t + r, (m : ℝ)⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          gauss1dFun β η (t + r) :=
      (integral_add_right_eq_self (fun u : ℝ =>
        Complex.exp (((-2 * π * ⟪u, (m : ℝ)⟫_ℝ : ℝ) : ℂ) * Complex.I) • gauss1dFun β η u) r).symm
    change Complex.exp _ * ((∫ u : ℝ, Complex.exp (((-2 * π * ⟪u, (m : ℝ)⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        gauss1dFun β η u) * _) = _
    rw [hshift, mul_comm (∫ t : ℝ, _), ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    unfold gauss1dFun
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, Complex.ofReal_one, div_one,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [← hLHS, ← hRHS]
  exact hfac

private lemma poisson1d_gauss_explicit (β : ℂ) (hβ : 0 < β.re) (r η : ℝ) (m : ℤ) :
    (∫ t : ℝ, Complex.exp (((-2 * π * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-(π : ℂ) * β * (((t + r : ℝ) : ℂ) ^ 2) +
        2 * (π : ℂ) * Complex.I * (η : ℂ) * (t : ℂ))) =
    (1 / β ^ ((1 : ℂ) / 2)) *
      Complex.exp (-(π : ℂ) / β * ((((m : ℝ) - η : ℝ) : ℂ) ^ 2) +
        2 * (π : ℂ) * Complex.I * ((((m : ℝ) - η : ℝ) : ℂ) * (r : ℂ))) := by
  have hshift := integral_add_right_eq_self (μ := volume) (fun u : ℝ =>
    Complex.exp (((-2 * π * ((m : ℝ) * (u - r)) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-(π : ℂ) * β * ((u : ℂ) ^ 2) +
        2 * (π : ℂ) * Complex.I * (η : ℂ) * ((u - r : ℝ) : ℂ))) r
  simp only [add_sub_cancel_right] at hshift
  rw [hshift]
  have hpull : ∀ u : ℝ,
      Complex.exp (((-2 * π * ((m : ℝ) * (u - r)) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(π : ℂ) * β * ((u : ℂ) ^ 2) +
          2 * (π : ℂ) * Complex.I * (η : ℂ) * ((u - r : ℝ) : ℂ)) =
      Complex.exp (2 * (π : ℂ) * Complex.I * ((((m : ℝ) - η : ℝ) : ℂ) * (r : ℂ))) *
        (Complex.exp (((-2 * π * ⟪u, (m : ℝ) - η⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          Complex.exp (-(π : ℂ) * β * ((u : ℂ) ^ 2))) := fun u => by
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hpull]
  rw [integral_const_mul]
  have hfg := congr_fun (fourier_gaussian_pi hβ) ((m : ℝ) - η)
  rw [Real.fourier_eq'] at hfg
  rw [hfg]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2; ring

private lemma exists_pos_norm_sq_le_linearIndep {k : ℕ} {c : Fin k → E4}
    (hc : LinearIndependent ℝ c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin k → ℝ, δ * (∑ j : Fin k, (x j) ^ 2) ≤ ‖∑ j : Fin k, x j • c j‖ ^ 2 := by
  by_cases hk : k = 0
  · subst hk; exact ⟨1, zero_lt_one, fun _ => by simp⟩
  · let f : (Fin k → ℝ) → ℝ := fun x => ‖∑ j : Fin k, x j • c j‖ ^ 2
    have hf_cont : Continuous f := by
      unfold f
      exact (continuous_finset_sum' Finset.univ fun j _ => (continuous_apply j).smul continuous_const).norm.pow 2
    let S : Set (Fin k → ℝ) := {x | ∑ j : Fin k, (x j) ^ 2 = 1}
    have hS_closed : IsClosed S := isClosed_eq
      (continuous_finset_sum' Finset.univ fun j _ => (continuous_apply j).pow 2) continuous_const
    have hS_bdd : Bornology.IsBounded S := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      have hj : (x j) ^ 2 ≤ ∑ i : Fin k, (x i) ^ 2 :=
        Finset.single_le_sum (f := fun i => (x i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      rw [hx] at hj
      rw [Real.norm_eq_abs]; nlinarith [sq_abs (x j), abs_nonneg (x j)]
    have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
    have hS_ne : S.Nonempty := by
      let j₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
      refine ⟨fun j => if j = j₀ then 1 else 0, ?_⟩
      change ∑ j : Fin k, (if j = j₀ then (1 : ℝ) else 0) ^ 2 = 1
      have h1 : ∀ j : Fin k, (if j = j₀ then (1 : ℝ) else 0) ^ 2 = if j = j₀ then 1 else 0 :=
        fun j => by split_ifs <;> norm_num
      simp_rw [h1]
      rw [Finset.sum_ite_eq', ite_eq_left_iff]
      intro h; exact (h (Finset.mem_univ j₀)).elim
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hS_comp.exists_isMinOn hS_ne hf_cont.continuousOn
    have hδ_pos : 0 < f x₀ := by
      refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 => ?_)
      have hx0 : ∀ j, x₀ j = 0 := Fintype.linearIndependent_iff.mp hc x₀ h0
      have hsum0 : ∑ j : Fin k, (x₀ j) ^ 2 = 0 := Finset.sum_eq_zero fun j _ => by simp [hx0 j]
      have hsum1 : ∑ j : Fin k, (x₀ j) ^ 2 = 1 := hx₀_mem
      linarith
    refine ⟨f x₀, hδ_pos, fun x => ?_⟩
    by_cases hx : ∑ j : Fin k, (x j) ^ 2 = 0
    · rw [hx, mul_zero]; exact sq_nonneg _
    · have hsum_pos : 0 < ∑ j : Fin k, (x j) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hx)
      let r : ℝ := Real.sqrt (∑ j : Fin k, (x j) ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
      let y : Fin k → ℝ := fun j => x j / r
      have hy_mem : y ∈ S := by
        change ∑ j : Fin k, (x j / r) ^ 2 = 1
        simp_rw [div_pow]
        rw [← Finset.sum_div, Real.sq_sqrt hsum_pos.le]
        exact div_self hsum_pos.ne'
      have hmin : f x₀ ≤ f y := hx₀_min hy_mem
      have hscale : f y = f x / (∑ j : Fin k, (x j) ^ 2) := by
        dsimp only [f, y]
        have hvec : (∑ j : Fin k, (x j / r) • c j) = r⁻¹ • ∑ j : Fin k, x j • c j := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [div_eq_inv_mul, mul_smul]
        rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), mul_pow, inv_pow,
          Real.sq_sqrt hsum_pos.le, inv_mul_eq_div]
      rw [hscale, le_div_iff₀ hsum_pos] at hmin
      exact hmin

private lemma summable_exp_neg_pi_mul_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * (n : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2)) := by
    obtain ⟨B, _, hB⟩ := pow_mul_exp_neg_sq_le ha 2
    have hsq : Summable (fun n : ℕ => B / (1 + (n : ℝ)) ^ 2) := by
      have hs : Summable (fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2) := by
        simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
      have hs1 : Summable (fun j : ℕ => (1 : ℝ) / (1 + (j : ℝ)) ^ 2) :=
        ((summable_nat_add_iff 1 (f := fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2)).mpr hs).congr fun j => by
          rw [Nat.cast_add, Nat.cast_one, add_comm]
      simpa only [mul_one_div] using hs1.mul_left B
    refine ((summable_nat_add_iff 1 (f := fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2))).mp ?_)
    refine hsq.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n => ?_
    rw [le_div_iff₀ (by positivity)]
    have hle := hB ((n + 1 : ℕ) : ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one] at hle
    rw [Nat.cast_add, Nat.cast_one]
    have hcomm : (1 + (n : ℝ)) ^ 2 = ((n : ℝ) + 1) ^ 2 := by ring
    rw [hcomm, mul_comm]; exact hle
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  have hneg : (fun n : ℕ => Real.exp (-a * ((-(n : ℤ) : ℤ) : ℝ) ^ 2)) =
      fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2) := by
    funext n; simp
  exact hneg ▸ hnat

private lemma summable_exp_neg_sum_sq {k : ℕ} {a : ℝ} (ha : 0 < a) :
    Summable (fun n : Fin k → ℤ => Real.exp (-a * ∑ j : Fin k, (n j : ℝ) ^ 2)) := by
  have hprod : (fun n : Fin k → ℤ => Real.exp (-a * ∑ j : Fin k, (n j : ℝ) ^ 2)) =
      (fun n : Fin k → ℤ => ∏ j : Fin k, Real.exp (-a * (n j : ℝ) ^ 2)) := by
    funext n; rw [← Real.exp_sum, Finset.mul_sum]
  rw [hprod]
  exact summable_fintype_prod_fin k (fun _ n => Real.exp (-a * (n : ℝ) ^ 2))
    (fun _ _ => (Real.exp_pos _).le) (fun _ => summable_exp_neg_pi_mul_sq ha)

private def gaussK {k : ℕ} (β : ℂ) (c : Fin k → E4) (v : E4) (ξ : Fin k → ℝ) (x : Fin k → ℝ) : ℂ :=
  Complex.exp (-(π : ℂ) * β * ((‖v + ∑ j : Fin k, x j • c j‖ ^ 2 : ℝ) : ℂ) +
    2 * (π : ℂ) * Complex.I * ((∑ j : Fin k, ξ j * x j : ℝ) : ℂ))

private lemma gaussK_norm {k : ℕ} (β : ℂ) (c : Fin k → E4) (v : E4) (ξ x : Fin k → ℝ) :
    ‖gaussK β c v ξ x‖ = Real.exp (-π * β.re * ‖v + ∑ j : Fin k, x j • c j‖ ^ 2) := by
  unfold gaussK
  rw [Complex.norm_exp]
  congr 1
  have h1 : (-(π : ℂ) * β * ((‖v + ∑ j : Fin k, x j • c j‖ ^ 2 : ℝ) : ℂ)).re =
      -π * β.re * ‖v + ∑ j : Fin k, x j • c j‖ ^ 2 := by
    rw [show -(π : ℂ) * β * ((‖v + ∑ j : Fin k, x j • c j‖ ^ 2 : ℝ) : ℂ) =
      ((-(π * ‖v + ∑ j : Fin k, x j • c j‖ ^ 2) : ℝ) : ℂ) * β by push_cast; ring]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
  have h2 : (2 * (π : ℂ) * Complex.I * ((∑ j : Fin k, ξ j * x j : ℝ) : ℂ)).re = 0 := by
    rw [show 2 * (π : ℂ) * Complex.I * ((∑ j : Fin k, ξ j * x j : ℝ) : ℂ) =
      (((2 * π * ∑ j : Fin k, ξ j * x j : ℝ) : ℂ)) * Complex.I by push_cast; ring]
    simp
  rw [Complex.add_re, h1, h2, add_zero]

private lemma gaussK_bound {k : ℕ} {β : ℂ} (hβ : 0 < β.re) {c : Fin k → E4}
    (hc : LinearIndependent ℝ c) (v : E4) (ξ : Fin k → ℝ) :
    ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧ ∀ x : Fin k → ℝ,
      ‖gaussK β c v ξ x‖ ≤ C * Real.exp (-δ * ∑ j : Fin k, (x j) ^ 2) := by
  obtain ⟨δ₀, hδ₀, hlin⟩ := exists_pos_norm_sq_le_linearIndep hc
  refine ⟨π * β.re * δ₀ / 2, Real.exp (π * β.re * ‖v‖ ^ 2), by positivity, Real.exp_pos _, fun x => ?_⟩
  rw [gaussK_norm]
  have htri : ‖∑ j : Fin k, x j • c j‖ ^ 2 ≤ 2 * ‖v + ∑ j : Fin k, x j • c j‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    have h1 : ‖∑ j : Fin k, x j • c j‖ ≤ ‖v + ∑ j : Fin k, x j • c j‖ + ‖v‖ := by
      calc ‖∑ j : Fin k, x j • c j‖ = ‖(v + ∑ j : Fin k, x j • c j) - v‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖v + ∑ j : Fin k, x j • c j‖ + ‖v‖ := norm_sub_le _ _
    nlinarith [sq_nonneg (‖v + ∑ j : Fin k, x j • c j‖ - ‖v‖), norm_nonneg (∑ j : Fin k, x j • c j)]
  have hlow : (δ₀ / 2) * (∑ j : Fin k, (x j) ^ 2) - ‖v‖ ^ 2 ≤ ‖v + ∑ j : Fin k, x j • c j‖ ^ 2 := by
    linarith [hlin x]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hpb : 0 < π * β.re := mul_pos Real.pi_pos hβ
  nlinarith

private lemma gaussK_summable {k : ℕ} {β : ℂ} (hβ : 0 < β.re) {c : Fin k → E4}
    (hc : LinearIndependent ℝ c) (v : E4) (ξ : Fin k → ℝ) :
    Summable (fun n : Fin k → ℤ => ‖gaussK β c v ξ (fun j => (n j : ℝ))‖) := by
  obtain ⟨δ, C, hδ, _, hle⟩ := gaussK_bound hβ hc v ξ
  exact ((summable_exp_neg_sum_sq (k := k) hδ).mul_left C).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun n => hle (fun j => (n j : ℝ))

private lemma gaussK_integrable {k : ℕ} {β : ℂ} (hβ : 0 < β.re) {c : Fin k → E4}
    (hc : LinearIndependent ℝ c) (v : E4) (ξ : Fin k → ℝ) (m : Fin k → ℤ) :
    Integrable (fun x : Fin k → ℝ =>
      Complex.exp (((-2 * π * ∑ j : Fin k, (m j : ℝ) * x j : ℝ) : ℂ) * Complex.I) *
        gaussK β c v ξ x) := by
  obtain ⟨δ, C, hδ, _, hle⟩ := gaussK_bound hβ hc v ξ
  have hprod : Integrable (fun x : Fin k → ℝ => C * ∏ j : Fin k, Real.exp (-δ * (x j) ^ 2)) :=
    (Integrable.fintype_prod fun (_ : Fin k) => integrable_exp_neg_mul_sq hδ).const_mul C
  refine hprod.mono' ?_ (Eventually.of_forall fun x => ?_)
  · have hc1 : Continuous (fun x : Fin k → ℝ =>
        Complex.exp (((-2 * π * ∑ j : Fin k, (m j : ℝ) * x j : ℝ) : ℂ) * Complex.I)) :=
      Continuous.cexp (by fun_prop)
    have hc2 : Continuous (gaussK β c v ξ) := by
      unfold gaussK
      have hvec : Continuous (fun x : Fin k → ℝ => v + ∑ j : Fin k, x j • c j) :=
        continuous_const.add (continuous_finset_sum' Finset.univ fun j _ =>
          (continuous_apply j).smul continuous_const)
      exact Continuous.cexp ((continuous_const.mul (Complex.continuous_ofReal.comp (hvec.norm.pow 2))).add
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_finset_sum' Finset.univ fun j _ => continuous_const.mul (continuous_apply j)))))
    exact (hc1.mul hc2).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (hle x).trans (le_of_eq ?_)
    congr 1; rw [← Real.exp_sum, Finset.mul_sum]

private lemma summable_exp_neg_shift_sq {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Summable (fun n : ℤ => Real.exp (-a * ((n : ℝ) - s) ^ 2)) := by
  have hdom : Summable (fun n : ℤ => Real.exp (a * s ^ 2) * Real.exp (-(a / 2) * (n : ℝ) ^ 2)) :=
    (summable_exp_neg_pi_mul_sq (by positivity : 0 < a / 2)).mul_left _
  refine hdom.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n => ?_
  rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
  have hsq : ((n : ℝ) ^ 2) / 2 - s ^ 2 ≤ ((n : ℝ) - s) ^ 2 := by
    nlinarith [sq_nonneg ((n : ℝ) - 2 * s)]
  nlinarith

private lemma gaussK_fourier_decay : ∀ (k : ℕ) (β : ℂ) (_ : 0 < β.re) (c : Fin k → E4)
    (_ : LinearIndependent ℝ c) (v : E4),
    ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧ ∀ (u : Fin k → ℝ),
      ‖∫ x : Fin k → ℝ,
        Complex.exp (((-2 * π * ∑ j : Fin k, u j * x j : ℝ) : ℂ) * Complex.I) *
          gaussK β c v 0 x‖ ≤
      C * Real.exp (-δ * ∑ j : Fin k, (u j) ^ 2) := by
  intro k
  induction k with
  | zero =>
    intro β hβ c _ v
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun u => ?_⟩
    have hfun : (fun x : Fin 0 → ℝ =>
        Complex.exp (((-2 * π * ∑ j : Fin 0, u j * x j : ℝ) : ℂ) * Complex.I) *
          gaussK β c v 0 x) = fun _ => Complex.exp (-(π : ℂ) * β * ((‖v‖ ^ 2 : ℝ) : ℂ)) := by
      funext x; simp [gaussK]
    rw [hfun, integral_const]
    have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      rw [Measure.real]
      change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ).toReal = 1
      have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      rw [huniv, Measure.pi_pi]; simp
    rw [hvol, one_smul, Complex.norm_exp]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero, mul_one]
    have hre : (-(π : ℂ) * β * ((‖v‖ ^ 2 : ℝ) : ℂ)).re = -π * β.re * ‖v‖ ^ 2 := by
      rw [show -(π : ℂ) * β * ((‖v‖ ^ 2 : ℝ) : ℂ) = ((-(π * ‖v‖ ^ 2) : ℝ) : ℂ) * β by push_cast; ring]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
    rw [hre]
    have hpb : 0 ≤ π * β.re := mul_nonneg Real.pi_pos.le hβ.le
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖v‖])
  | succ k ih =>
    intro β hβ c hc v
    let c₀ : E4 := c 0
    have hc₀ : c₀ ≠ 0 := hc.ne_zero 0
    let a : ℝ := ‖c₀‖ ^ 2
    have ha_pos : 0 < a := sq_pos_of_pos (norm_pos_iff.mpr hc₀)
    let α : Fin k → ℝ := fun j => ⟪c j.succ, c₀⟫_ℝ / a
    let c' : Fin k → E4 := fun j => c j.succ - α j • c₀
    let r₀ : ℝ := ⟪v, c₀⟫_ℝ / a
    let v' : E4 := v - r₀ • c₀
    have hc'_orth : ∀ j : Fin k, ⟪c' j, c₀⟫_ℝ = 0 := fun j => by
      dsimp only [c', α]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      change ⟪c j.succ, c₀⟫_ℝ - ⟪c j.succ, c₀⟫_ℝ / a * a = 0
      rw [div_mul_cancel₀ _ ha_pos.ne', sub_self]
    have hv'_orth : ⟪v', c₀⟫_ℝ = 0 := by
      dsimp only [v', r₀]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      change ⟪v, c₀⟫_ℝ - ⟪v, c₀⟫_ℝ / a * a = 0
      rw [div_mul_cancel₀ _ ha_pos.ne', sub_self]
    have hc'_lin : LinearIndependent ℝ c' := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      let gFull : Fin (k + 1) → ℝ := Fin.cons (-(∑ i : Fin k, g i * α i)) g
      have hfull0 : ∑ i : Fin (k + 1), gFull i • c i = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [gFull, Fin.cons_zero, Fin.cons_succ]
        calc (-(∑ i : Fin k, g i * α i)) • c 0 + ∑ i : Fin k, g i • c i.succ
            = ∑ i : Fin k, g i • (c i.succ - α i • c 0) := by
                simp_rw [smul_sub, Finset.sum_sub_distrib, ← mul_smul, ← Finset.sum_smul,
                  neg_smul, sub_eq_add_neg, add_comm]
          _ = 0 := hg
      have := Fintype.linearIndependent_iff.mp hc gFull hfull0 j.succ
      simpa [gFull] using this
    let L : (Fin k → ℝ) → ℝ := fun x' => r₀ + ∑ j : Fin k, α j * x' j
    have hpyth : ∀ (x₀ : ℝ) (x' : Fin k → ℝ),
        ‖v + ∑ j : Fin (k + 1), (Fin.cons x₀ x' : Fin (k + 1) → ℝ) j • c j‖ ^ 2 =
        a * (x₀ + L x') ^ 2 + ‖v' + ∑ j : Fin k, x' j • c' j‖ ^ 2 := by
      intro x₀ x'
      have hdecomp : v + ∑ j : Fin (k + 1), (Fin.cons x₀ x' : Fin (k + 1) → ℝ) j • c j =
          (x₀ + L x') • c₀ + (v' + ∑ j : Fin k, x' j • c' j) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, L, v', c', c₀]
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← mul_smul, add_smul, Finset.sum_smul]
        have hmul : ∀ j : Fin k, (α j * x' j) • c 0 = (x' j * α j) • c 0 := fun j => by rw [mul_comm]
        simp_rw [hmul]; abel
      have horth : ⟪(x₀ + L x') • c₀, v' + ∑ j : Fin k, x' j • c' j⟫_ℝ = 0 := by
        rw [real_inner_smul_left, inner_add_right, inner_sum, real_inner_comm v' c₀, hv'_orth]
        simp only [zero_add, mul_eq_zero]
        right
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [real_inner_smul_right, real_inner_comm (c' j) c₀, hc'_orth j, mul_zero]
      rw [hdecomp, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      change (x₀ + L x') ^ 2 * a + _ = _
      ring
    have hβa : 0 < (β * (a : ℂ)).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_pos hβ ha_pos
    have hinv_re : 0 < ((β * (a : ℂ))⁻¹).re := by
      rw [Complex.inv_re]
      exact div_pos hβa (Complex.normSq_pos.mpr fun h0 => by rw [h0] at hβa; simp at hβa)
    obtain ⟨δ', C', hδ', hC', hbound'⟩ := ih β hβ c' hc'_lin v'
    let δ₁ : ℝ := π * ((β * (a : ℂ))⁻¹).re
    have hδ₁ : 0 < δ₁ := mul_pos Real.pi_pos hinv_re
    let Mα : ℝ := ∑ j : Fin k, (α j) ^ 2
    have hMα : 0 ≤ Mα := Finset.sum_nonneg fun _ _ => sq_nonneg _
    let δ_new : ℝ := min (δ' / 2) (δ₁ / (1 + 2 * Mα))
    have hδ_new : 0 < δ_new := lt_min (by positivity) (by positivity)
    let C₁ : ℝ := ‖(1 / (β * (a : ℂ)) ^ ((1 : ℂ) / 2))‖ + 1
    have hC₁ : 0 < C₁ := by positivity
    refine ⟨δ_new, C₁ * C', hδ_new, mul_pos hC₁ hC', fun u => ?_⟩
    -- Compute the inner x₀ integral via Fubini + fourier_gaussian_pi
    let equ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hint : Integrable (fun x : Fin (k + 1) → ℝ =>
        Complex.exp (((-2 * π * ∑ j : Fin (k + 1), u j * x j : ℝ) : ℂ) * Complex.I) *
          gaussK β c v 0 x) := by
      obtain ⟨δ₀, C₀, hδ₀, _, hle⟩ := gaussK_bound hβ hc v 0
      have hprod : Integrable (fun x : Fin (k + 1) → ℝ => C₀ * ∏ j : Fin (k + 1), Real.exp (-δ₀ * (x j) ^ 2)) :=
        (Integrable.fintype_prod fun (_ : Fin (k + 1)) => integrable_exp_neg_mul_sq hδ₀).const_mul C₀
      refine hprod.mono' ?_ (Eventually.of_forall fun x => ?_)
      · have hc1 : Continuous (fun x : Fin (k + 1) → ℝ =>
            Complex.exp (((-2 * π * ∑ j : Fin (k + 1), u j * x j : ℝ) : ℂ) * Complex.I)) :=
          Continuous.cexp (by fun_prop)
        have hc2 : Continuous (gaussK β c v 0) := by
          unfold gaussK
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero,
            mul_zero, add_zero]
          have hvec : Continuous (fun x : Fin (k + 1) → ℝ => v + ∑ j : Fin (k + 1), x j • c j) :=
            continuous_const.add (continuous_finset_sum' Finset.univ fun j _ =>
              (continuous_apply j).smul continuous_const)
          exact Continuous.cexp (continuous_const.mul (Complex.continuous_ofReal.comp (hvec.norm.pow 2)))
        exact (hc1.mul hc2).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        refine (hle x).trans (le_of_eq ?_)
        congr 1; rw [← Real.exp_sum, Finset.mul_sum]
    have hFub : (∫ x : Fin (k + 1) → ℝ,
        Complex.exp (((-2 * π * ∑ j : Fin (k + 1), u j * x j : ℝ) : ℂ) * Complex.I) *
          gaussK β c v 0 x) =
        ∫ x' : Fin k → ℝ, ∫ x₀ : ℝ,
          Complex.exp (((-2 * π * ∑ j : Fin (k + 1), u j * (Fin.cons (α := fun _ => ℝ) x₀ x' j) : ℝ) : ℂ) * Complex.I) *
            gaussK β c v 0 (Fin.cons x₀ x') := by
      have h1 := hmp.symm.integral_comp equ.symm.measurableEmbedding
        (fun x : Fin (k + 1) → ℝ =>
          Complex.exp (((-2 * π * ∑ j : Fin (k + 1), u j * x j : ℝ) : ℂ) * Complex.I) *
            gaussK β c v 0 x)
      rw [← h1]
      have hint_p : Integrable (fun p : ℝ × (Fin k → ℝ) =>
          Complex.exp (((-2 * π * ∑ j : Fin (k + 1), u j * (equ.symm p j) : ℝ) : ℂ) * Complex.I) *
            gaussK β c v 0 (equ.symm p)) (volume.prod volume) :=
        (hmp.symm.integrable_comp_emb equ.symm.measurableEmbedding).mpr hint
      change (∫ p : ℝ × (Fin k → ℝ),
          Complex.exp (((-2 * π * ∑ j : Fin (k + 1), u j * (equ.symm p j) : ℝ) : ℂ) * Complex.I) *
            gaussK β c v 0 (equ.symm p) ∂(volume.prod volume)) = _
      rw [integral_prod_symm _ hint_p]
      refine integral_congr_ae (Eventually.of_forall fun x' => integral_congr_ae (Eventually.of_forall fun x₀ => ?_))
      have heq_cons : equ.symm (x₀, x') = Fin.cons x₀ x' := by
        ext j; refine Fin.cases ?_ ?_ j <;> simp [equ]
      dsimp only; rw [heq_cons]
    rw [hFub]
    have hinner : ∀ x' : Fin k → ℝ,
        (∫ x₀ : ℝ, Complex.exp (((-2 * π * ∑ j : Fin (k + 1), u j * (Fin.cons (α := fun _ => ℝ) x₀ x' j) : ℝ) : ℂ) * Complex.I) *
          gaussK β c v 0 (Fin.cons x₀ x')) =
        ((1 / (β * (a : ℂ)) ^ ((1 : ℂ) / 2)) *
          Complex.exp (-(π : ℂ) / (β * (a : ℂ)) * ((u 0 : ℂ) ^ 2) +
            2 * (π : ℂ) * Complex.I * ((u 0 : ℂ) * (r₀ : ℂ)))) *
        (Complex.exp (((-2 * π * ∑ j : Fin k, (u j.succ - u 0 * α j) * x' j : ℝ) : ℂ) * Complex.I) *
          gaussK β c' v' 0 x') := fun x' => by
      have hfac : ∀ x₀ : ℝ,
          Complex.exp (((-2 * π * ∑ j : Fin (k + 1), u j * (Fin.cons (α := fun _ => ℝ) x₀ x' j) : ℝ) : ℂ) * Complex.I) *
            gaussK β c v 0 (Fin.cons x₀ x') =
          (Complex.exp (((-2 * π * ∑ j : Fin k, u j.succ * x' j : ℝ) : ℂ) * Complex.I) *
            gaussK β c' v' 0 x') *
          (Complex.exp (((-2 * π * (u 0 * x₀) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(π : ℂ) * (β * (a : ℂ)) * (((x₀ + L x' : ℝ) : ℂ) ^ 2))) := fun x₀ => by
        unfold gaussK
        rw [hpyth x₀ x', Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
          Complex.ofReal_zero, mul_zero, add_zero, ← Complex.exp_add]
        congr 1; push_cast; ring
      simp_rw [hfac]
      rw [integral_const_mul]
      -- Compute ∫ x₀, exp(-2π i u₀ x₀) * exp(-π β a (x₀ + L x')^2)
      have h1d : (∫ x₀ : ℝ, Complex.exp (((-2 * π * (u 0 * x₀) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(π : ℂ) * (β * (a : ℂ)) * (((x₀ + L x' : ℝ) : ℂ) ^ 2))) =
          (1 / (β * (a : ℂ)) ^ ((1 : ℂ) / 2)) *
            Complex.exp (-(π : ℂ) / (β * (a : ℂ)) * ((u 0 : ℂ) ^ 2) +
              2 * (π : ℂ) * Complex.I * ((u 0 : ℂ) * (L x' : ℂ))) := by
        have hshift := integral_add_right_eq_self (μ := volume) (fun t : ℝ =>
          Complex.exp (((-2 * π * (u 0 * (t - L x')) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(π : ℂ) * (β * (a : ℂ)) * ((t : ℂ) ^ 2))) (L x')
        simp only [add_sub_cancel_right] at hshift
        rw [hshift]
        have hpull : ∀ t : ℝ,
            Complex.exp (((-2 * π * (u 0 * (t - L x')) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-(π : ℂ) * (β * (a : ℂ)) * ((t : ℂ) ^ 2)) =
            Complex.exp (2 * (π : ℂ) * Complex.I * ((u 0 : ℂ) * (L x' : ℂ))) *
              (Complex.exp (((-2 * π * ⟪t, u 0⟫_ℝ : ℝ) : ℂ) * Complex.I) •
                Complex.exp (-(π : ℂ) * (β * (a : ℂ)) * ((t : ℂ) ^ 2))) := fun t => by
          simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, ← Complex.exp_add]
          congr 1; push_cast; ring
        simp_rw [hpull]
        rw [integral_const_mul]
        have hfg := congr_fun (fourier_gaussian_pi hβa) (u 0)
        rw [Real.fourier_eq'] at hfg
        rw [hfg, mul_left_comm, ← Complex.exp_add]
        congr 2; ring
      rw [h1d]
      dsimp only [L]
      have hrearr : (Complex.exp (((-2 * π * ∑ j : Fin k, u j.succ * x' j : ℝ) : ℂ) * Complex.I) *
            gaussK β c' v' 0 x') *
          ((1 / (β * (a : ℂ)) ^ ((1 : ℂ) / 2)) *
            Complex.exp (-(π : ℂ) / (β * (a : ℂ)) * ((u 0 : ℂ) ^ 2) +
              2 * (π : ℂ) * Complex.I * ((u 0 : ℂ) * ((r₀ + ∑ j : Fin k, α j * x' j : ℝ) : ℂ)))) =
          (1 / (β * (a : ℂ)) ^ ((1 : ℂ) / 2)) * gaussK β c' v' 0 x' *
            (Complex.exp (((-2 * π * ∑ j : Fin k, u j.succ * x' j : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-(π : ℂ) / (β * (a : ℂ)) * ((u 0 : ℂ) ^ 2) +
                2 * (π : ℂ) * Complex.I * ((u 0 : ℂ) * ((r₀ + ∑ j : Fin k, α j * x' j : ℝ) : ℂ)))) := by ring
      have hrearr2 : (1 / (β * (a : ℂ)) ^ ((1 : ℂ) / 2)) *
            Complex.exp (-(π : ℂ) / (β * (a : ℂ)) * ((u 0 : ℂ) ^ 2) +
              2 * (π : ℂ) * Complex.I * ((u 0 : ℂ) * (r₀ : ℂ))) *
          (Complex.exp (((-2 * π * ∑ j : Fin k, (u j.succ - u 0 * α j) * x' j : ℝ) : ℂ) * Complex.I) *
            gaussK β c' v' 0 x') =
          (1 / (β * (a : ℂ)) ^ ((1 : ℂ) / 2)) * gaussK β c' v' 0 x' *
            (Complex.exp (-(π : ℂ) / (β * (a : ℂ)) * ((u 0 : ℂ) ^ 2) +
                2 * (π : ℂ) * Complex.I * ((u 0 : ℂ) * (r₀ : ℂ))) *
              Complex.exp (((-2 * π * ∑ j : Fin k, (u j.succ - u 0 * α j) * x' j : ℝ) : ℂ) * Complex.I)) := by ring
      rw [hrearr, hrearr2]
      congr 1
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      have hsum_sub : (∑ j : Fin k, ((u j.succ : ℂ) - (u 0 : ℂ) * (α j : ℂ)) * (x' j : ℂ)) =
          (∑ j : Fin k, (u j.succ : ℂ) * (x' j : ℂ)) - (u 0 : ℂ) * (∑ j : Fin k, (α j : ℂ) * (x' j : ℂ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_sub]; ring
    simp_rw [hinner]
    rw [integral_const_mul, norm_mul, norm_mul, Complex.norm_exp]
    have hre0 : (-(π : ℂ) / (β * (a : ℂ)) * ((u 0 : ℂ) ^ 2) +
        2 * (π : ℂ) * Complex.I * ((u 0 : ℂ) * (r₀ : ℂ))).re = -δ₁ * (u 0) ^ 2 := by
      have h1 : (-(π : ℂ) / (β * (a : ℂ)) * ((u 0 : ℂ) ^ 2)).re = -δ₁ * (u 0) ^ 2 := by
        rw [show -(π : ℂ) / (β * (a : ℂ)) * ((u 0 : ℂ) ^ 2) =
          ((-(π * (u 0) ^ 2) : ℝ) : ℂ) * (β * (a : ℂ))⁻¹ by push_cast; ring]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        dsimp only [δ₁]; ring
      have h2 : (2 * (π : ℂ) * Complex.I * ((u 0 : ℂ) * (r₀ : ℂ))).re = 0 := by
        rw [show 2 * (π : ℂ) * Complex.I * ((u 0 : ℂ) * (r₀ : ℂ)) =
          (((2 * π * (u 0 * r₀) : ℝ) : ℂ)) * Complex.I by push_cast; ring]
        simp
      rw [Complex.add_re, h1, h2, add_zero]
    rw [hre0]
    have hle1 : ‖(1 / (β * (a : ℂ)) ^ ((1 : ℂ) / 2))‖ ≤ C₁ := by dsimp only [C₁]; linarith
    have hle2 := hbound' (fun j => u j.succ - u 0 * α j)
    calc ‖(1 / (β * (a : ℂ)) ^ ((1 : ℂ) / 2))‖ * Real.exp (-δ₁ * u 0 ^ 2) *
          ‖∫ x' : Fin k → ℝ,
            Complex.exp (((-2 * π * ∑ j : Fin k, (u j.succ - u 0 * α j) * x' j : ℝ) : ℂ) * Complex.I) *
              gaussK β c' v' 0 x'‖
        ≤ C₁ * Real.exp (-δ₁ * u 0 ^ 2) * (C' * Real.exp (-δ' * ∑ j : Fin k, (u j.succ - u 0 * α j) ^ 2)) := by
          gcongr
      _ = (C₁ * C') * Real.exp (-(δ₁ * u 0 ^ 2 + δ' * ∑ j : Fin k, (u j.succ - u 0 * α j) ^ 2)) := by
          have hr : C₁ * Real.exp (-δ₁ * u 0 ^ 2) * (C' * Real.exp (-δ' * ∑ j : Fin k, (u j.succ - u 0 * α j) ^ 2)) =
              (C₁ * C') * (Real.exp (-δ₁ * u 0 ^ 2) * Real.exp (-δ' * ∑ j : Fin k, (u j.succ - u 0 * α j) ^ 2)) := by ring
          rw [hr, ← Real.exp_add]; congr 2; ring
      _ ≤ (C₁ * C') * Real.exp (-δ_new * ∑ j : Fin (k + 1), (u j) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          rw [Fin.sum_univ_succ]
          have hsum_ineq : ∑ j : Fin k, (u j.succ) ^ 2 ≤
              2 * (∑ j : Fin k, (u j.succ - u 0 * α j) ^ 2) + 2 * Mα * (u 0) ^ 2 := by
            have hpt : ∀ j : Fin k, (u j.succ) ^ 2 ≤ 2 * (u j.succ - u 0 * α j) ^ 2 + 2 * (α j) ^ 2 * (u 0) ^ 2 :=
              fun j => by nlinarith [sq_nonneg (u j.succ - 2 * u 0 * α j)]
            calc ∑ j : Fin k, (u j.succ) ^ 2
                ≤ ∑ j : Fin k, (2 * (u j.succ - u 0 * α j) ^ 2 + 2 * (α j) ^ 2 * (u 0) ^ 2) :=
                  Finset.sum_le_sum fun j _ => hpt j
              _ = 2 * (∑ j : Fin k, (u j.succ - u 0 * α j) ^ 2) + 2 * Mα * (u 0) ^ 2 := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
          have hδ_le1 : δ_new ≤ δ' / 2 := min_le_left _ _
          have hδ_le2 : δ_new * (1 + 2 * Mα) ≤ δ₁ :=
            (le_div_iff₀ (by positivity : 0 < 1 + 2 * Mα)).mp (min_le_right _ _)
          have hnn1 : 0 ≤ ∑ j : Fin k, (u j.succ - u 0 * α j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith [sq_nonneg (u 0)]

private lemma poisson_gaussK : ∀ (k : ℕ) (β : ℂ) (_ : 0 < β.re) (c : Fin k → E4)
    (_ : LinearIndependent ℝ c) (v : E4) (ξ : Fin k → ℝ),
    (∑' n : Fin k → ℤ, gaussK β c v ξ (fun j => (n j : ℝ))) =
    ∑' m : Fin k → ℤ, ∫ x : Fin k → ℝ,
      Complex.exp (((-2 * π * ∑ j : Fin k, (m j : ℝ) * x j : ℝ) : ℂ) * Complex.I) *
        gaussK β c v ξ x := by
  intro k
  induction k with
  | zero =>
    intro β _ c _ v ξ
    rw [tsum_fintype, tsum_fintype, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton]
    symm
    refine (integral_congr_ae (g := fun _ : Fin 0 → ℝ =>
        Complex.exp (-(π : ℂ) * β * ((‖v‖ ^ 2 : ℝ) : ℂ)))
      (Eventually.of_forall fun x => by simp [gaussK])).trans ?_
    rw [integral_const]
    have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      rw [Measure.real]
      change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ).toReal = 1
      have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      rw [huniv, Measure.pi_pi]
      simp
    rw [hvol, one_smul]
    simp [gaussK]
  | succ k ih =>
    intro β hβ c hc v ξ
    let c₀ : E4 := c 0
    have hc₀ : c₀ ≠ 0 := hc.ne_zero 0
    let a : ℝ := ‖c₀‖ ^ 2
    have ha_pos : 0 < a := sq_pos_of_pos (norm_pos_iff.mpr hc₀)
    let α : Fin k → ℝ := fun j => ⟪c j.succ, c₀⟫_ℝ / a
    let c' : Fin k → E4 := fun j => c j.succ - α j • c₀
    let r₀ : ℝ := ⟪v, c₀⟫_ℝ / a
    let v' : E4 := v - r₀ • c₀
    have hc'_orth : ∀ j : Fin k, ⟪c' j, c₀⟫_ℝ = 0 := fun j => by
      dsimp only [c', α]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      change ⟪c j.succ, c₀⟫_ℝ - ⟪c j.succ, c₀⟫_ℝ / a * a = 0
      rw [div_mul_cancel₀ _ ha_pos.ne', sub_self]
    have hv'_orth : ⟪v', c₀⟫_ℝ = 0 := by
      dsimp only [v', r₀]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      change ⟪v, c₀⟫_ℝ - ⟪v, c₀⟫_ℝ / a * a = 0
      rw [div_mul_cancel₀ _ ha_pos.ne', sub_self]
    have hc'_lin : LinearIndependent ℝ c' := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      let gFull : Fin (k + 1) → ℝ := Fin.cons (-(∑ i : Fin k, g i * α i)) g
      have hfull0 : ∑ i : Fin (k + 1), gFull i • c i = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [gFull, Fin.cons_zero, Fin.cons_succ]
        calc (-(∑ i : Fin k, g i * α i)) • c 0 + ∑ i : Fin k, g i • c i.succ
            = ∑ i : Fin k, g i • (c i.succ - α i • c 0) := by
                simp_rw [smul_sub, Finset.sum_sub_distrib, ← mul_smul, ← Finset.sum_smul,
                  neg_smul, sub_eq_add_neg, add_comm]
          _ = 0 := hg
      have := Fintype.linearIndependent_iff.mp hc gFull hfull0 j.succ
      simpa [gFull] using this
    let L : (Fin k → ℝ) → ℝ := fun x' => r₀ + ∑ j : Fin k, α j * x' j
    have hpyth : ∀ (x₀ : ℝ) (x' : Fin k → ℝ),
        ‖v + ∑ j : Fin (k + 1), (Fin.cons x₀ x' : Fin (k + 1) → ℝ) j • c j‖ ^ 2 =
        a * (x₀ + L x') ^ 2 + ‖v' + ∑ j : Fin k, x' j • c' j‖ ^ 2 := by
      intro x₀ x'
      have hdecomp : v + ∑ j : Fin (k + 1), (Fin.cons x₀ x' : Fin (k + 1) → ℝ) j • c j =
          (x₀ + L x') • c₀ + (v' + ∑ j : Fin k, x' j • c' j) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, L, v', c', c₀]
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← mul_smul, add_smul, Finset.sum_smul]
        have hmul : ∀ j : Fin k, (α j * x' j) • c 0 = (x' j * α j) • c 0 := fun j => by rw [mul_comm]
        simp_rw [hmul]
        abel
      have horth : ⟪(x₀ + L x') • c₀, v' + ∑ j : Fin k, x' j • c' j⟫_ℝ = 0 := by
        rw [real_inner_smul_left, inner_add_right, inner_sum, real_inner_comm v' c₀, hv'_orth]
        simp only [zero_add, mul_eq_zero]
        right
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [real_inner_smul_right, real_inner_comm (c' j) c₀, hc'_orth j, mul_zero]
      rw [hdecomp, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      change (x₀ + L x') ^ 2 * a + _ = _
      ring
    have hsplit_g : ∀ (x₀ : ℝ) (x' : Fin k → ℝ),
        gaussK β c v ξ (Fin.cons x₀ x') =
        gaussK β c' v' (ξ ∘ Fin.succ) x' *
          Complex.exp (-(π : ℂ) * (β * (a : ℂ)) * (((x₀ + L x' : ℝ) : ℂ) ^ 2) +
            2 * (π : ℂ) * Complex.I * (ξ 0 : ℂ) * (x₀ : ℂ)) := fun x₀ x' => by
      unfold gaussK
      rw [hpyth x₀ x', Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hβa : 0 < (β * (a : ℂ)).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_pos hβ ha_pos
    let eZ : ℤ × (Fin k → ℤ) ≃ (Fin (k + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun n => (n 0, fun j => n j.succ)
        left_inv := fun ⟨n₀, n'⟩ => by ext <;> simp
        right_inv := fun n => by ext j; refine Fin.cases ?_ ?_ j <;> simp }
    -- LHS: split n into (n₀, n') and apply 1D Poisson summation on n₀
    have hsum_all := (gaussK_summable hβ hc v ξ).comp_injective eZ.injective
    have hLHS1 : (∑' n : Fin (k + 1) → ℤ, gaussK β c v ξ (fun j => (n j : ℝ))) =
        ∑' n' : Fin k → ℤ, ∑' n₀ : ℤ,
          gaussK β c' v' (ξ ∘ Fin.succ) (fun j => (n' j : ℝ)) *
            Complex.exp (-(π : ℂ) * (β * (a : ℂ)) * ((((n₀ : ℝ) + L (fun j => (n' j : ℝ)) : ℝ) : ℂ) ^ 2) +
              2 * (π : ℂ) * Complex.I * (ξ 0 : ℂ) * (n₀ : ℂ)) := by
      rw [← eZ.tsum_eq]
      have hprod_sum : Summable (fun p : ℤ × (Fin k → ℤ) => gaussK β c v ξ (fun j => (eZ p j : ℝ))) :=
        Summable.of_norm hsum_all
      have hcomm : (∑' n₀ : ℤ, ∑' n' : Fin k → ℤ, gaussK β c v ξ (fun j => (eZ (n₀, n') j : ℝ))) =
          ∑' n' : Fin k → ℤ, ∑' n₀ : ℤ, gaussK β c v ξ (fun j => (eZ (n₀, n') j : ℝ)) :=
        (Summable.tsum_comm hprod_sum).symm
      rw [hprod_sum.tsum_prod' (fun n₀ => hprod_sum.comp_injective (Prod.mk_right_injective n₀)), hcomm]
      refine tsum_congr fun n' => tsum_congr fun n₀ => ?_
      have hcons : (fun j : Fin (k + 1) => (eZ (n₀, n') j : ℝ)) =
          Fin.cons (n₀ : ℝ) (fun j => (n' j : ℝ)) := by
        ext j; refine Fin.cases ?_ ?_ j <;> simp [eZ]
      rw [hcons, hsplit_g]; push_cast; rfl
    -- Apply 1D Poisson to inner n₀-sum
    let coeff : ℤ → ℂ := fun m₀ =>
      (1 / (β * (a : ℂ)) ^ ((1 : ℂ) / 2)) *
        Complex.exp (-(π : ℂ) / (β * (a : ℂ)) * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) ^ 2) +
          2 * (π : ℂ) * Complex.I * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) * (r₀ : ℂ)))
    let ξ' : ℤ → Fin k → ℝ := fun m₀ j => ξ j.succ + ((m₀ : ℝ) - ξ 0) * α j
    have hcoeff_norm : ∀ m₀ : ℤ,
        ‖coeff m₀‖ = ‖(1 / (β * (a : ℂ)) ^ ((1 : ℂ) / 2))‖ *
          Real.exp (-π * ((β * (a : ℂ))⁻¹).re * ((m₀ : ℝ) - ξ 0) ^ 2) := fun m₀ => by
      dsimp only [coeff]
      rw [norm_mul, Complex.norm_exp]
      congr 2
      have h1 : (-(π : ℂ) / (β * (a : ℂ)) * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) ^ 2)).re =
          -π * ((β * (a : ℂ))⁻¹).re * ((m₀ : ℝ) - ξ 0) ^ 2 := by
        rw [show -(π : ℂ) / (β * (a : ℂ)) * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) ^ 2) =
          ((-(π * ((m₀ : ℝ) - ξ 0) ^ 2) : ℝ) : ℂ) * (β * (a : ℂ))⁻¹ by push_cast; ring]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
      have h2 : (2 * (π : ℂ) * Complex.I * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) * (r₀ : ℂ))).re = 0 := by
        rw [show 2 * (π : ℂ) * Complex.I * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) * (r₀ : ℂ)) =
          (((2 * π * (((m₀ : ℝ) - ξ 0) * r₀) : ℝ) : ℂ)) * Complex.I by push_cast; ring]
        simp
      rw [Complex.add_re, h1, h2, add_zero]
    have hinv_re : 0 < ((β * (a : ℂ))⁻¹).re := by
      rw [Complex.inv_re]
      exact div_pos hβa (Complex.normSq_pos.mpr fun h0 => by rw [h0] at hβa; simp at hβa)
    have hcoeff_summable : Summable (fun m₀ : ℤ => ‖coeff m₀‖) := by
      simp_rw [hcoeff_norm]
      refine Summable.mul_left _ ?_
      let c_dec := π * ((β * (a : ℂ))⁻¹).re
      have hc_dec : 0 < c_dec := mul_pos Real.pi_pos hinv_re
      have hdom : Summable (fun m₀ : ℤ => Real.exp (c_dec * (ξ 0) ^ 2) *
          Real.exp (-(c_dec / 2) * (m₀ : ℝ) ^ 2)) :=
        (summable_exp_neg_pi_mul_sq (by positivity : 0 < c_dec / 2)).mul_left _
      refine hdom.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun m₀ => ?_
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hsq : ((m₀ : ℝ) ^ 2) / 2 - (ξ 0) ^ 2 ≤ ((m₀ : ℝ) - ξ 0) ^ 2 := by
        nlinarith [sq_nonneg ((m₀ : ℝ) - 2 * ξ 0)]
      nlinarith
    have hLHS2 : (∑' n : Fin (k + 1) → ℤ, gaussK β c v ξ (fun j => (n j : ℝ))) =
        ∑' m₀ : ℤ, coeff m₀ * ∑' n' : Fin k → ℤ, gaussK β c' v' (ξ' m₀) (fun j => (n' j : ℝ)) := by
      rw [hLHS1]
      have hinner : ∀ n' : Fin k → ℤ,
          (∑' n₀ : ℤ, gaussK β c' v' (ξ ∘ Fin.succ) (fun j => (n' j : ℝ)) *
            Complex.exp (-(π : ℂ) * (β * (a : ℂ)) * ((((n₀ : ℝ) + L (fun j => (n' j : ℝ)) : ℝ) : ℂ) ^ 2) +
              2 * (π : ℂ) * Complex.I * (ξ 0 : ℂ) * (n₀ : ℂ))) =
          ∑' m₀ : ℤ, coeff m₀ * gaussK β c' v' (ξ' m₀) (fun j => (n' j : ℝ)) := fun n' => by
        rw [tsum_mul_left, poisson1d_gauss_integral (β * (a : ℂ)) hβa (L (fun j => (n' j : ℝ))) (ξ 0)]
        simp_rw [poisson1d_gauss_explicit (β * (a : ℂ)) hβa (L (fun j => (n' j : ℝ))) (ξ 0)]
        rw [← tsum_mul_left]
        refine tsum_congr fun m₀ => ?_
        dsimp only [coeff, gaussK, ξ', L, Function.comp_apply]
        have hr1 : Complex.exp (-(π : ℂ) * β * ((‖v' + ∑ j : Fin k, (n' j : ℝ) • c' j‖ ^ 2 : ℝ) : ℂ) +
              2 * (π : ℂ) * Complex.I * ((∑ j : Fin k, ξ j.succ * (n' j : ℝ) : ℝ) : ℂ)) *
            ((1 / (β * (a : ℂ)) ^ ((1 : ℂ) / 2)) *
              Complex.exp (-(π : ℂ) / (β * (a : ℂ)) * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) ^ 2) +
                2 * (π : ℂ) * Complex.I * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) * ((r₀ + ∑ j : Fin k, α j * (n' j : ℝ) : ℝ) : ℂ)))) =
            (1 / (β * (a : ℂ)) ^ ((1 : ℂ) / 2)) *
              (Complex.exp (-(π : ℂ) * β * ((‖v' + ∑ j : Fin k, (n' j : ℝ) • c' j‖ ^ 2 : ℝ) : ℂ) +
                2 * (π : ℂ) * Complex.I * ((∑ j : Fin k, ξ j.succ * (n' j : ℝ) : ℝ) : ℂ)) *
              Complex.exp (-(π : ℂ) / (β * (a : ℂ)) * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) ^ 2) +
                2 * (π : ℂ) * Complex.I * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) * ((r₀ + ∑ j : Fin k, α j * (n' j : ℝ) : ℝ) : ℂ)))) := by ring
        have hr2 : (1 / (β * (a : ℂ)) ^ ((1 : ℂ) / 2)) *
              Complex.exp (-(π : ℂ) / (β * (a : ℂ)) * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) ^ 2) +
                2 * (π : ℂ) * Complex.I * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) * (r₀ : ℂ))) *
            Complex.exp (-(π : ℂ) * β * ((‖v' + ∑ j : Fin k, (n' j : ℝ) • c' j‖ ^ 2 : ℝ) : ℂ) +
              2 * (π : ℂ) * Complex.I * ((∑ j : Fin k, (ξ j.succ + ((m₀ : ℝ) - ξ 0) * α j) * (n' j : ℝ) : ℝ) : ℂ)) =
            (1 / (β * (a : ℂ)) ^ ((1 : ℂ) / 2)) *
              (Complex.exp (-(π : ℂ) / (β * (a : ℂ)) * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) ^ 2) +
                2 * (π : ℂ) * Complex.I * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) * (r₀ : ℂ))) *
              Complex.exp (-(π : ℂ) * β * ((‖v' + ∑ j : Fin k, (n' j : ℝ) • c' j‖ ^ 2 : ℝ) : ℂ) +
                2 * (π : ℂ) * Complex.I * ((∑ j : Fin k, (ξ j.succ + ((m₀ : ℝ) - ξ 0) * α j) * (n' j : ℝ) : ℝ) : ℂ))) := by ring
        rw [hr1, hr2]; congr 1
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        have hsum_add : (∑ j : Fin k, ((ξ j.succ : ℂ) + ((m₀ : ℂ) - (ξ 0 : ℂ)) * (α j : ℂ)) * (n' j : ℂ)) =
            (∑ j : Fin k, (ξ j.succ : ℂ) * (n' j : ℂ)) +
            ((m₀ : ℂ) - (ξ 0 : ℂ)) * (∑ j : Fin k, (α j : ℂ) * (n' j : ℂ)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum_add]; ring
      simp_rw [hinner]
      have hcomm_sum : Summable (fun p : (Fin k → ℤ) × ℤ =>
          coeff p.2 * gaussK β c' v' (ξ' p.2) (fun j => (p.1 j : ℝ))) := by
        refine Summable.of_norm ?_
        have hnorm_eq : ∀ p : (Fin k → ℤ) × ℤ,
            ‖coeff p.2 * gaussK β c' v' (ξ' p.2) (fun j => (p.1 j : ℝ))‖ =
            ‖gaussK β c' v' 0 (fun j => (p.1 j : ℝ))‖ * ‖coeff p.2‖ := fun p => by
          rw [norm_mul, mul_comm, gaussK_norm, gaussK_norm]
        simp_rw [hnorm_eq]
        exact (gaussK_summable hβ hc'_lin v' 0).mul_of_nonneg hcoeff_summable
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hcomm2 : (∑' n' : Fin k → ℤ, ∑' m₀ : ℤ, coeff m₀ * gaussK β c' v' (ξ' m₀) (fun j => (n' j : ℝ))) =
          ∑' m₀ : ℤ, ∑' n' : Fin k → ℤ, coeff m₀ * gaussK β c' v' (ξ' m₀) (fun j => (n' j : ℝ)) :=
        (Summable.tsum_comm hcomm_sum).symm
      rw [hcomm2]
      refine tsum_congr fun m₀ => tsum_mul_left
    -- Apply induction hypothesis ih to each m₀, then combine integrals by Fubini!
    rw [hLHS2]
    have hstep_ih : ∀ m₀ : ℤ,
        coeff m₀ * (∑' n' : Fin k → ℤ, gaussK β c' v' (ξ' m₀) (fun j => (n' j : ℝ))) =
        ∑' m' : Fin k → ℤ, ∫ x : Fin (k + 1) → ℝ,
          Complex.exp (((-2 * π * ∑ j : Fin (k + 1), (eZ (m₀, m') j : ℝ) * x j : ℝ) : ℂ) * Complex.I) *
            gaussK β c v ξ x := fun m₀ => by
      rw [ih β hβ c' hc'_lin v' (ξ' m₀), ← tsum_mul_left]
      refine tsum_congr fun m' => ?_
      rw [← integral_const_mul]
      have hFub : (∫ x : Fin (k + 1) → ℝ,
          Complex.exp (((-2 * π * ∑ j : Fin (k + 1), (eZ (m₀, m') j : ℝ) * x j : ℝ) : ℂ) * Complex.I) *
            gaussK β c v ξ x) =
          ∫ x' : Fin k → ℝ, ∫ x₀ : ℝ,
            Complex.exp (((-2 * π * ∑ j : Fin (k + 1), (eZ (m₀, m') j : ℝ) * (Fin.cons (α := fun _ => ℝ) x₀ x' j) : ℝ) : ℂ) * Complex.I) *
              gaussK β c v ξ (Fin.cons x₀ x') := by
        let equ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
        have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
        have hint : Integrable (fun x : Fin (k + 1) → ℝ =>
            Complex.exp (((-2 * π * ∑ j : Fin (k + 1), (eZ (m₀, m') j : ℝ) * x j : ℝ) : ℂ) * Complex.I) *
              gaussK β c v ξ x) := gaussK_integrable hβ hc v ξ (eZ (m₀, m'))
        have h1 := hmp.symm.integral_comp equ.symm.measurableEmbedding
          (fun x : Fin (k + 1) → ℝ =>
            Complex.exp (((-2 * π * ∑ j : Fin (k + 1), (eZ (m₀, m') j : ℝ) * x j : ℝ) : ℂ) * Complex.I) *
              gaussK β c v ξ x)
        rw [← h1]
        have hint_p : Integrable (fun p : ℝ × (Fin k → ℝ) =>
            Complex.exp (((-2 * π * ∑ j : Fin (k + 1), (eZ (m₀, m') j : ℝ) * (equ.symm p j) : ℝ) : ℂ) * Complex.I) *
              gaussK β c v ξ (equ.symm p)) (volume.prod volume) :=
          (hmp.symm.integrable_comp_emb equ.symm.measurableEmbedding).mpr hint
        change (∫ p : ℝ × (Fin k → ℝ),
            Complex.exp (((-2 * π * ∑ j : Fin (k + 1), (eZ (m₀, m') j : ℝ) * (equ.symm p j) : ℝ) : ℂ) * Complex.I) *
              gaussK β c v ξ (equ.symm p) ∂(volume.prod volume)) = _
        rw [integral_prod_symm _ hint_p]
        refine integral_congr_ae (Eventually.of_forall fun x' => integral_congr_ae (Eventually.of_forall fun x₀ => ?_))
        have heq_cons : equ.symm (x₀, x') = Fin.cons x₀ x' := by
          ext j; refine Fin.cases ?_ ?_ j <;> simp [equ]
        dsimp only; rw [heq_cons]
      rw [hFub]
      refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
      have hfactor_x0 : ∀ x₀ : ℝ,
          Complex.exp (((-2 * π * ∑ j : Fin (k + 1), (eZ (m₀, m') j : ℝ) * (Fin.cons (α := fun _ => ℝ) x₀ x' j) : ℝ) : ℂ) * Complex.I) *
            gaussK β c v ξ (Fin.cons x₀ x') =
          (Complex.exp (((-2 * π * ∑ j : Fin k, (m' j : ℝ) * x' j : ℝ) : ℂ) * Complex.I) *
            gaussK β c' v' (ξ ∘ Fin.succ) x') *
          (Complex.exp (((-2 * π * ((m₀ : ℝ) * x₀) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(π : ℂ) * (β * (a : ℂ)) * (((x₀ + L x' : ℝ) : ℂ) ^ 2) +
              2 * (π : ℂ) * Complex.I * (ξ 0 : ℂ) * (x₀ : ℂ))) := fun x₀ => by
        rw [hsplit_g x₀ x', Fin.sum_univ_succ]
        simp only [eZ, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
        have hexp_sum : Complex.exp (((-2 * π * ((m₀ : ℝ) * x₀ + ∑ j : Fin k, (m' j : ℝ) * x' j) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((-2 * π * ((m₀ : ℝ) * x₀) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-2 * π * ∑ j : Fin k, (m' j : ℝ) * x' j : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp_sum]; ring
      simp_rw [hfactor_x0]
      rw [integral_const_mul, poisson1d_gauss_explicit (β * (a : ℂ)) hβa (L x') (ξ 0) m₀]
      dsimp only [coeff, gaussK, ξ', L, Function.comp_apply]
      have hr1 : (1 / (β * (a : ℂ)) ^ ((1 : ℂ) / 2)) *
            Complex.exp (-(π : ℂ) / (β * (a : ℂ)) * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) ^ 2) +
              2 * (π : ℂ) * Complex.I * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) * (r₀ : ℂ))) *
          (Complex.exp (((-2 * π * ∑ j : Fin k, (m' j : ℝ) * x' j : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(π : ℂ) * β * ((‖v' + ∑ j : Fin k, x' j • c' j‖ ^ 2 : ℝ) : ℂ) +
              2 * (π : ℂ) * Complex.I * ((∑ j : Fin k, (ξ j.succ + ((m₀ : ℝ) - ξ 0) * α j) * x' j : ℝ) : ℂ))) =
          (1 / (β * (a : ℂ)) ^ ((1 : ℂ) / 2)) *
            Complex.exp (((-2 * π * ∑ j : Fin k, (m' j : ℝ) * x' j : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (-(π : ℂ) / (β * (a : ℂ)) * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) ^ 2) +
                2 * (π : ℂ) * Complex.I * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) * (r₀ : ℂ))) *
              Complex.exp (-(π : ℂ) * β * ((‖v' + ∑ j : Fin k, x' j • c' j‖ ^ 2 : ℝ) : ℂ) +
                2 * (π : ℂ) * Complex.I * ((∑ j : Fin k, (ξ j.succ + ((m₀ : ℝ) - ξ 0) * α j) * x' j : ℝ) : ℂ))) := by ring
      have hr2 : (Complex.exp (((-2 * π * ∑ j : Fin k, (m' j : ℝ) * x' j : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(π : ℂ) * β * ((‖v' + ∑ j : Fin k, x' j • c' j‖ ^ 2 : ℝ) : ℂ) +
              2 * (π : ℂ) * Complex.I * ((∑ j : Fin k, ξ j.succ * x' j : ℝ) : ℂ))) *
          ((1 / (β * (a : ℂ)) ^ ((1 : ℂ) / 2)) *
            Complex.exp (-(π : ℂ) / (β * (a : ℂ)) * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) ^ 2) +
              2 * (π : ℂ) * Complex.I * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) * ((r₀ + ∑ j : Fin k, α j * x' j : ℝ) : ℂ)))) =
          (1 / (β * (a : ℂ)) ^ ((1 : ℂ) / 2)) *
            Complex.exp (((-2 * π * ∑ j : Fin k, (m' j : ℝ) * x' j : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (-(π : ℂ) * β * ((‖v' + ∑ j : Fin k, x' j • c' j‖ ^ 2 : ℝ) : ℂ) +
                2 * (π : ℂ) * Complex.I * ((∑ j : Fin k, ξ j.succ * x' j : ℝ) : ℂ)) *
              Complex.exp (-(π : ℂ) / (β * (a : ℂ)) * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) ^ 2) +
                2 * (π : ℂ) * Complex.I * ((((m₀ : ℝ) - ξ 0 : ℝ) : ℂ) * ((r₀ + ∑ j : Fin k, α j * x' j : ℝ) : ℂ)))) := by ring
      rw [hr1, hr2]; congr 1
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      have hsum_add : (∑ j : Fin k, ((ξ j.succ : ℂ) + ((m₀ : ℂ) - (ξ 0 : ℂ)) * (α j : ℂ)) * (x' j : ℂ)) =
          (∑ j : Fin k, (ξ j.succ : ℂ) * (x' j : ℂ)) +
          ((m₀ : ℂ) - (ξ 0 : ℂ)) * (∑ j : Fin k, (α j : ℂ) * (x' j : ℂ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_add]; ring
    simp_rw [hstep_ih]
    -- Finally, pack ∑'_{m₀} ∑'_{m'} into ∑'_{m : Fin (k+1) → ℤ}
    have hRHS_summable : Summable (fun p : ℤ × (Fin k → ℤ) =>
        ∫ x : Fin (k + 1) → ℝ,
          Complex.exp (((-2 * π * ∑ j : Fin (k + 1), (eZ p j : ℝ) * x j : ℝ) : ℂ) * Complex.I) *
            gaussK β c v ξ x) := by
      obtain ⟨δ, C, hδ, _, hdec⟩ := gaussK_fourier_decay (k + 1) β hβ c hc v
      have hdom : Summable (fun m : Fin (k + 1) → ℤ =>
          C * ∏ j : Fin (k + 1), Real.exp (-δ * ((m j : ℝ) - ξ j) ^ 2)) :=
        (summable_fintype_prod_fin (k + 1) (fun j n => Real.exp (-δ * ((n : ℝ) - ξ j) ^ 2))
          (fun _ _ => (Real.exp_pos _).le) (fun j => summable_exp_neg_shift_sq hδ (ξ j))).mul_left C
      have hsum_m : Summable (fun m : Fin (k + 1) → ℤ =>
          ∫ x : Fin (k + 1) → ℝ,
            Complex.exp (((-2 * π * ∑ j : Fin (k + 1), (m j : ℝ) * x j : ℝ) : ℂ) * Complex.I) *
              gaussK β c v ξ x) := by
        refine Summable.of_norm (hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_)
        have heq_int : (∫ x : Fin (k + 1) → ℝ,
            Complex.exp (((-2 * π * ∑ j : Fin (k + 1), (m j : ℝ) * x j : ℝ) : ℂ) * Complex.I) *
              gaussK β c v ξ x) =
            ∫ x : Fin (k + 1) → ℝ,
              Complex.exp (((-2 * π * ∑ j : Fin (k + 1), ((m j : ℝ) - ξ j) * x j : ℝ) : ℂ) * Complex.I) *
                gaussK β c v 0 x := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          unfold gaussK
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero,
            mul_zero, add_zero, ← Complex.exp_add]
          congr 1
          have hsub : (∑ j : Fin (k + 1), ((m j : ℝ) - ξ j) * x j) =
              (∑ j : Fin (k + 1), (m j : ℝ) * x j) - ∑ j : Fin (k + 1), ξ j * x j := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [hsub]; push_cast; ring
        rw [heq_int]
        refine (hdec (fun j => (m j : ℝ) - ξ j)).trans (le_of_eq ?_)
        congr 1; rw [← Real.exp_sum, Finset.mul_sum]
      exact hsum_m.comp_injective eZ.injective
    rw [← hRHS_summable.tsum_prod' (fun m₀ => hRHS_summable.comp_injective (Prod.mk_right_injective m₀))]
    exact eZ.tsum_eq (fun m => ∫ x : Fin (k + 1) → ℝ,
      Complex.exp (((-2 * π * ∑ j : Fin (k + 1), (m j : ℝ) * x j : ℝ) : ℂ) * Complex.I) *
        gaussK β c v ξ x)

private lemma linearEquiv_integral_comp (L : E4 ≃ₗ[ℝ] E4) (f : E4 → ℂ) :
    (∫ x : E4, f (L x)) = (|(LinearMap.det L.toLinearMap)⁻¹| : ℝ) • ∫ y : E4, f y := by
  have hdet : LinearMap.det L.toLinearMap ≠ 0 := by
    intro h0
    have h1 := LinearMap.det_comp L.symm.toLinearMap L.toLinearMap
    rw [h0, mul_zero] at h1
    have h2 : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [h2, LinearMap.det_id] at h1
    exact one_ne_zero h1
  have hmeas : Measurable L.toLinearMap := L.toContinuousLinearEquiv.continuous.measurable
  have hmap : Measure.map L.toLinearMap volume =
      ENNReal.ofReal |(LinearMap.det L.toLinearMap)⁻¹| • (volume : Measure E4) := by
    ext s hs
    rw [Measure.map_apply hmeas hs, Measure.addHaar_preimage_linearMap volume hdet s,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hemb : MeasurableEmbedding L.toLinearMap :=
    L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  change ∫ x : E4, f (L.toLinearMap x) = _
  rw [← hemb.integral_map, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma fourier_4d_complex_gaussian {β : ℂ} (hβ : 0 < β.re) (w : E4) :
    (∫ y : E4, Complex.exp (((-2 * π * ⟪w, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-(π : ℂ) * β * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
    (1 / β) ^ 2 * Complex.exp (-(π : ℂ) / β * ((‖w‖ ^ 2 : ℝ) : ℂ)) := by
  have hfac : ∀ y : E4,
      Complex.exp (((-2 * π * ⟪w, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(π : ℂ) * β * ((‖y‖ ^ 2 : ℝ) : ℂ)) =
      ∏ k : Fin 4,
        (Complex.exp (((-2 * π * (y k * w k) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(π : ℂ) * β * ((y k : ℂ) ^ 2))) := fun y => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, star_trivial, Real.norm_eq_abs, sq_abs]
    simp_rw [← Complex.exp_add]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [hfac]
  rw [e4_integral_prod (fun k t => Complex.exp (((-2 * π * (t * w k) : ℝ) : ℂ) * Complex.I) *
    Complex.exp (-(π : ℂ) * β * ((t : ℂ) ^ 2)))]
  have h1d : ∀ k : Fin 4,
      (∫ t : ℝ, Complex.exp (((-2 * π * (t * w k) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(π : ℂ) * β * ((t : ℂ) ^ 2))) =
      (1 / β ^ ((1 : ℂ) / 2)) * Complex.exp (-(π : ℂ) / β * ((w k : ℂ) ^ 2)) := fun k => by
    have hfg := congr_fun (fourier_gaussian_pi hβ) (w k)
    rw [Real.fourier_eq'] at hfg
    rw [← hfg]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only; rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    have harg : -2 * π * (w k * t) = -2 * π * (t * w k) := by ring
    rw [harg]
  simp_rw [h1d]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.exp_sum, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hβ_ne : β ≠ 0 := fun h0 => by rw [h0] at hβ; simp at hβ
  have hpow4 : (1 / β ^ ((1 : ℂ) / 2)) ^ 4 = (1 / β) ^ 2 := by
    have hsq : (β ^ ((1 : ℂ) / 2)) ^ 2 = β := by
      rw [sq, ← Complex.cpow_add _ _ hβ_ne]
      norm_num
    rw [div_pow, one_pow, div_pow, one_pow]
    congr 1
    calc (β ^ ((1 : ℂ) / 2)) ^ 4 = ((β ^ ((1 : ℂ) / 2)) ^ 2) ^ 2 := by ring
      _ = β ^ 2 := by rw [hsq]
  rw [hpow4]
  congr 2; push_cast; rw [Finset.mul_sum]

private lemma master_poisson_4d {c : Fin 4 → E4} (hc : LinearIndependent ℝ c)
    {β : ℂ} (hβ : 0 < β.re) (v : E4) :
    (∑' n : Fin 4 → ℤ, Complex.exp (-(π : ℂ) * β * ((‖v + latticeShift c n‖ ^ 2 : ℝ) : ℂ))) =
    ((1 / β) ^ 2 / ((|(basisMatrix c).det| : ℝ) : ℂ)) *
      ∑' m : Fin 4 → ℤ,
        Complex.exp (2 * (π : ℂ) * Complex.I * (⟪v, latticeShift (dualBasis c hc) m⟫_ℝ : ℂ)) *
        Complex.exp (-(π : ℂ) / β * ((‖latticeShift (dualBasis c hc) m‖ ^ 2 : ℝ) : ℂ)) := by
  have hpois := poisson_gaussK 4 β hβ c hc v 0
  have hLHS : (∑' n : Fin 4 → ℤ, gaussK β c v 0 (fun j => (n j : ℝ))) =
      ∑' n : Fin 4 → ℤ, Complex.exp (-(π : ℂ) * β * ((‖v + latticeShift c n‖ ^ 2 : ℝ) : ℂ)) := by
    refine tsum_congr fun n => ?_
    simp [gaussK, latticeShift]
  rw [← hLHS, hpois, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  let w : E4 := latticeShift (dualBasis c hc) m
  -- Transfer integral from (Fin 4 → ℝ) to E4, then linear change of variables y = L x + v
  let bLin : E4 →ₗ[ℝ] E4 :=
    { toFun := fun x => ∑ j : Fin 4, x j • c j
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [mul_smul, Finset.smul_sum] }
  have hbLin_inj : Function.Injective bLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    ext j
    exact Fintype.linearIndependent_iff.mp hc (fun i => x i) hx j
  let L : E4 ≃ₗ[ℝ] E4 := LinearEquiv.ofBijective bLin
    ⟨hbLin_inj, LinearMap.injective_iff_surjective.mp hbLin_inj⟩
  have hL_mat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap = basisMatrix c := by
    ext i j
    simp only [LinearMap.toMatrix_apply, basisMatrix, Matrix.of_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    change (∑ k : Fin 4, (EuclideanSpace.single j (1 : ℝ) k) • c k) i = c j i
    have hsingle : ∀ k : Fin 4, EuclideanSpace.single j (1 : ℝ) k = if k = j then 1 else 0 := fun k => by
      simp [EuclideanSpace.single]
    simp only [hsingle, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hL_det : LinearMap.det L.toLinearMap = (basisMatrix c).det := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, hL_mat]
  have hinner_m : ∀ x : E4, ∑ j : Fin 4, (m j : ℝ) * x j = ⟪w, L x⟫_ℝ := fun x => by
    change _ = ⟪latticeShift (dualBasis c hc) m, ∑ j : Fin 4, x j • c j⟫_ℝ
    unfold latticeShift
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum]
    simp only [real_inner_smul_left, real_inner_smul_right, dualBasis_inner, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have htoE4 : (∫ x : Fin 4 → ℝ,
      Complex.exp (((-2 * π * ∑ j : Fin 4, (m j : ℝ) * x j : ℝ) : ℂ) * Complex.I) *
        gaussK β c v 0 x) =
      ∫ x : E4,
        Complex.exp (((-2 * π * ⟪w, L x⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(π : ℂ) * β * ((‖v + L x‖ ^ 2 : ℝ) : ℂ)) := by
    have hmp := PiLp.volume_preserving_toLp (Fin 4)
    rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hLx : L (WithLp.toLp 2 x) = ∑ j : Fin 4, x j • c j := rfl
    have hdot : ⟪w, L (WithLp.toLp 2 x)⟫_ℝ = ∑ j : Fin 4, (m j : ℝ) * x j :=
      (hinner_m (WithLp.toLp 2 x)).symm
    dsimp only
    rw [hdot]
    simp only [gaussK, hLx, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      Complex.ofReal_zero, mul_zero, add_zero]
  rw [htoE4, linearEquiv_integral_comp L (fun y : E4 =>
      Complex.exp (((-2 * π * ⟪w, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(π : ℂ) * β * ((‖v + y‖ ^ 2 : ℝ) : ℂ))),
    hL_det]
  have hshift := integral_add_right_eq_self (μ := volume) (fun y : E4 =>
    Complex.exp (((-2 * π * ⟪w, y - v⟫_ℝ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-(π : ℂ) * β * ((‖y‖ ^ 2 : ℝ) : ℂ))) v
  simp only [add_sub_cancel_right] at hshift
  have hshift' : (∫ y : E4, Complex.exp (((-2 * π * ⟪w, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(π : ℂ) * β * ((‖v + y‖ ^ 2 : ℝ) : ℂ))) =
      ∫ y : E4, Complex.exp (((-2 * π * ⟪w, y - v⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(π : ℂ) * β * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← hshift]; refine integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [add_comm v y])
  rw [hshift']
  have hpull : ∀ y : E4,
      Complex.exp (((-2 * π * ⟪w, y - v⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(π : ℂ) * β * ((‖y‖ ^ 2 : ℝ) : ℂ)) =
      Complex.exp (2 * (π : ℂ) * Complex.I * (⟪v, w⟫_ℝ : ℂ)) *
        (Complex.exp (((-2 * π * ⟪w, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(π : ℂ) * β * ((‖y‖ ^ 2 : ℝ) : ℂ))) := fun y => by
    rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      inner_sub_right, real_inner_comm v w]
    congr 1; push_cast; ring
  simp_rw [hpull]
  rw [integral_const_mul, fourier_4d_complex_gaussian hβ w, Complex.real_smul, abs_inv]
  push_cast
  rw [div_eq_mul_inv]
  ring

private lemma theta_limit_zero {c : Fin 4 → E4} (hc : LinearIndependent ℝ c)
    (φ : (Fin 4 → ℤ) → ℂ) (hφ0 : φ 0 = 1) (hφ_le : ∀ m, ‖φ m‖ ≤ 1) :
    Tendsto (fun t : ℝ => ∑' m : Fin 4 → ℤ,
      φ m * Complex.exp (-(π : ℂ) * ((1 / t : ℝ) : ℂ) * ((‖latticeShift c m‖ ^ 2 : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨δ, hδ, hlin⟩ := exists_pos_norm_sq_le_linearIndep hc
  have hsum_base : Summable (fun m : Fin 4 → ℤ => Real.exp (-π * δ * ∑ j : Fin 4, (m j : ℝ) ^ 2)) := by
    have h := summable_exp_neg_sum_sq (k := 4) (mul_pos Real.pi_pos hδ)
    exact h.congr fun m => by congr 1; ring
  let M : ℝ := ∑' m : Fin 4 → ℤ, Real.exp (-π * δ * ∑ j : Fin 4, (m j : ℝ) ^ 2)
  have hM_nn : 0 ≤ M := tsum_nonneg fun _ => (Real.exp_pos _).le
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- For t ∈ (0, 1), dist ≤ M * exp(-π * δ * (1/t - 1)) → 0!
  have hlim_exp : Tendsto (fun t : ℝ => M * Real.exp (-π * δ * (1 / t - 1))) (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun t : ℝ => (1 : ℝ) / t) (𝓝[>] 0) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    have hsub : Tendsto (fun t : ℝ => 1 / t - 1) (𝓝[>] 0) atTop :=
      hinv.atTop_add tendsto_const_nhds
    have hneg : Tendsto (fun t : ℝ => -π * δ * (1 / t - 1)) (𝓝[>] 0) atBot := by
      have hm := hsub.const_mul_atTop (mul_pos Real.pi_pos hδ)
      simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hm
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul M
  have hev1 : ∀ᶠ t : ℝ in 𝓝[>] 0, M * Real.exp (-π * δ * (1 / t - 1)) < ε :=
    (Metric.tendsto_nhds.mp hlim_exp ε hε).mono fun t ht => by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hM_nn (Real.exp_pos _).le)] at ht
      exact ht
  have hev2 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds zero_lt_one)).and self_mem_nhdsWithin
      |>.mono fun t ⟨h1, h2⟩ => ⟨h2, h1⟩
  filter_upwards [hev1, hev2] with t ht_eps ⟨ht_pos, ht_lt1⟩
  have h1t_gt1 : 1 < 1 / t := (one_lt_div ht_pos).mpr ht_lt1
  have hterm_norm : ∀ m : Fin 4 → ℤ,
      ‖φ m * Complex.exp (-(π : ℂ) * ((1 / t : ℝ) : ℂ) * ((‖latticeShift c m‖ ^ 2 : ℝ) : ℂ))‖ ≤
      Real.exp (-π * δ * (1 / t) * ∑ j : Fin 4, (m j : ℝ) ^ 2) := fun m => by
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(π : ℂ) * ((1 / t : ℝ) : ℂ) * ((‖latticeShift c m‖ ^ 2 : ℝ) : ℂ)).re =
        -π * (1 / t) * ‖latticeShift c m‖ ^ 2 := by
      have : (-(π : ℂ) * ((1 / t : ℝ) : ℂ) * ((‖latticeShift c m‖ ^ 2 : ℝ) : ℂ)) =
          ((-π * (1 / t) * ‖latticeShift c m‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hre]
    calc ‖φ m‖ * Real.exp (-π * (1 / t) * ‖latticeShift c m‖ ^ 2)
        ≤ 1 * Real.exp (-π * (1 / t) * ‖latticeShift c m‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (hφ_le m) (Real.exp_pos _).le
      _ = Real.exp (-π * (1 / t) * ‖latticeShift c m‖ ^ 2) := one_mul _
      _ ≤ Real.exp (-π * δ * (1 / t) * ∑ j : Fin 4, (m j : ℝ) ^ 2) := by
          apply Real.exp_le_exp.mpr
          have hpi_t : 0 < π * (1 / t) := mul_pos Real.pi_pos (by positivity)
          have hlm := hlin (fun j => (m j : ℝ))
          change δ * ∑ j : Fin 4, (m j : ℝ) ^ 2 ≤ ‖latticeShift c m‖ ^ 2 at hlm
          nlinarith
  have hsum_t : Summable (fun m : Fin 4 → ℤ =>
      φ m * Complex.exp (-(π : ℂ) * ((1 / t : ℝ) : ℂ) * ((‖latticeShift c m‖ ^ 2 : ℝ) : ℂ))) := by
    refine Summable.of_norm ?_
    have hdom : Summable (fun m : Fin 4 → ℤ => Real.exp (-π * δ * (1 / t) * ∑ j : Fin 4, (m j : ℝ) ^ 2)) :=
      (summable_exp_neg_sum_sq (k := 4) (by positivity : 0 < π * δ * (1 / t))).congr fun m => by
        congr 1; ring
    exact hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_norm
  -- Split off m = 0
  have hsplit : (∑' m : Fin 4 → ℤ,
      φ m * Complex.exp (-(π : ℂ) * ((1 / t : ℝ) : ℂ) * ((‖latticeShift c m‖ ^ 2 : ℝ) : ℂ))) - 1 =
      ∑' m : Fin 4 → ℤ, if m = 0 then 0 else
        φ m * Complex.exp (-(π : ℂ) * ((1 / t : ℝ) : ℂ) * ((‖latticeShift c m‖ ^ 2 : ℝ) : ℂ)) := by
    have h0_term : φ 0 * Complex.exp (-(π : ℂ) * ((1 / t : ℝ) : ℂ) * ((‖latticeShift c 0‖ ^ 2 : ℝ) : ℂ)) = 1 := by
      simp [hφ0, latticeShift]
    have h1 : ∀ m : Fin 4 → ℤ,
        φ m * Complex.exp (-(π : ℂ) * ((1 / t : ℝ) : ℂ) * ((‖latticeShift c m‖ ^ 2 : ℝ) : ℂ)) =
        (if m = 0 then (1 : ℂ) else 0) +
        (if m = 0 then 0 else
          φ m * Complex.exp (-(π : ℂ) * ((1 / t : ℝ) : ℂ) * ((‖latticeShift c m‖ ^ 2 : ℝ) : ℂ))) := fun m => by
      by_cases hm : m = 0
      · subst hm; simp only [↓reduceIte, add_zero]; exact h0_term
      · simp [hm]
    have hs1 : Summable (fun m : Fin 4 → ℤ => if m = 0 then (1 : ℂ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun m hm => by
        have hne : m ≠ 0 := Finset.mem_singleton.not.mp hm
        simp [hne]
    have hs2 : Summable (fun m : Fin 4 → ℤ => if m = 0 then 0 else
        φ m * Complex.exp (-(π : ℂ) * ((1 / t : ℝ) : ℂ) * ((‖latticeShift c m‖ ^ 2 : ℝ) : ℂ))) :=
      Summable.of_norm (hsum_t.norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
        by_cases hm : m = 0 <;> simp [hm, norm_nonneg])
    have hsum_eq : (∑' m : Fin 4 → ℤ,
        φ m * Complex.exp (-(π : ℂ) * ((1 / t : ℝ) : ℂ) * ((‖latticeShift c m‖ ^ 2 : ℝ) : ℂ))) =
        1 + ∑' m : Fin 4 → ℤ, if m = 0 then 0 else
          φ m * Complex.exp (-(π : ℂ) * ((1 / t : ℝ) : ℂ) * ((‖latticeShift c m‖ ^ 2 : ℝ) : ℂ)) := by
      conv_lhs => arg 1; ext m; rw [h1 m]
      rw [hs1.tsum_add hs2]
      simp [tsum_ite_eq]
    rw [hsum_eq, add_sub_cancel_left]
  rw [dist_eq_norm, hsplit]
  have hs_tail : Summable (fun m : Fin 4 → ℤ =>
      ‖if m = 0 then (0 : ℂ) else
        φ m * Complex.exp (-(π : ℂ) * ((1 / t : ℝ) : ℂ) * ((‖latticeShift c m‖ ^ 2 : ℝ) : ℂ))‖) :=
    hsum_t.norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
      by_cases hm : m = 0 <;> simp [hm, norm_nonneg]
  have hle_M : ‖∑' m : Fin 4 → ℤ, if m = 0 then (0 : ℂ) else
        φ m * Complex.exp (-(π : ℂ) * ((1 / t : ℝ) : ℂ) * ((‖latticeShift c m‖ ^ 2 : ℝ) : ℂ))‖ ≤
      M * Real.exp (-π * δ * (1 / t - 1)) := by
    refine (norm_tsum_le_tsum_norm hs_tail).trans ?_
    have htsum_M : (∑' m : Fin 4 → ℤ, Real.exp (-π * δ * (1 / t - 1)) *
        Real.exp (-π * δ * ∑ j : Fin 4, (m j : ℝ) ^ 2)) = M * Real.exp (-π * δ * (1 / t - 1)) := by
      rw [tsum_mul_left, mul_comm]
    rw [← htsum_M]
    refine hs_tail.tsum_le_tsum (fun m => ?_) (hsum_base.mul_left _)
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte, norm_zero]; positivity
    · simp only [hm, ↓reduceIte]
      refine (hterm_norm m).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hge1 : (1 : ℝ) ≤ ∑ j : Fin 4, (m j : ℝ) ^ 2 := by
        have hex : ∃ j : Fin 4, m j ≠ 0 := by
          by_contra hall; push Not at hall; exact hm (funext hall)
        obtain ⟨j₀, hj₀⟩ := hex
        have h1 : (1 : ℝ) ≤ (m j₀ : ℝ) ^ 2 := by
          have habs : (1 : ℤ) ≤ |m j₀| := Int.one_le_abs hj₀
          have : (1 : ℤ) ≤ (m j₀) ^ 2 := by nlinarith [sq_abs (m j₀)]
          exact_mod_cast this
        exact h1.trans (Finset.single_le_sum (f := fun j => (m j : ℝ) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ j₀))
      have hpd : 0 < π * δ := mul_pos Real.pi_pos hδ
      have hmul_ge : (1 / t - 1) * 1 ≤ (1 / t - 1) * ∑ j : Fin 4, (m j : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hge1 (by linarith)
      nlinarith
  exact lt_of_le_of_lt hle_M ht_eps

/-- **§2.2 Finite quadratic form & Gauss sum classification:** A maximal even integral
rank-4 lattice of integer covolume `1 ≤ d ≤ 32` has `d` a product of an odd number of
distinct primes `≤ 32`, and for odd prime `d = p`, `p M* ⊆ M`. -/
theorem sec2_finite_quad_classification
    (b : Fin 4 → E4) (hM : MaximalEvenLattice b)
    (d : ℕ) (hd_pos : 1 ≤ d) (hd_le : d ≤ 32)
    (hdet : (gramMatrix b).det = (d : ℝ) ^ 2) :
    (d ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 30, 31} : Finset ℕ)) ∧
    (Nat.Prime d → Odd d → ∀ w ∈ dualLattice b, (d : ℝ) • w ∈ latticeSpan b) := by
  have hb_lin : LinearIndependent ℝ b := hM.1.1
  let bstar : Fin 4 → E4 := dualBasis b hb_lin
  have hbstar_lin : LinearIndependent ℝ bstar := dualBasis_linearIndependent b hb_lin
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hvol_b : |(basisMatrix b).det| = (d : ℝ) := by
    have hsq : |(basisMatrix b).det| ^ 2 = (d : ℝ) ^ 2 := by
      rw [sq_abs, ← hdet, gramMatrix_eq_transpose_mul, Matrix.det_mul, Matrix.det_transpose, sq]
    nlinarith [abs_nonneg (basisMatrix b).det]
  have hvol_bstar : |(basisMatrix bstar).det| = (d : ℝ)⁻¹ := by
    have hdet_inv : (gramMatrix bstar).det = (gramMatrix b).det⁻¹ := by
      rw [gramMatrix_dualBasis b hb_lin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have hsq : |(basisMatrix bstar).det| ^ 2 = ((d : ℝ)⁻¹) ^ 2 := by
      rw [sq_abs, inv_pow, ← hdet, ← hdet_inv, gramMatrix_eq_transpose_mul, Matrix.det_mul,
        Matrix.det_transpose, sq]
    nlinarith [abs_nonneg (basisMatrix bstar).det, inv_nonneg.mpr hd_posR.le]
  have hdual_bstar : dualBasis bstar hbstar_lin = b := by
    ext i k
    have h0 : dualBasis bstar hbstar_lin i - b i = 0 := by
      have horth : ∀ j : Fin 4, ⟪dualBasis bstar hbstar_lin i - b i, bstar j⟫_ℝ = 0 := fun j => by
        rw [inner_sub_left, dualBasis_inner bstar hbstar_lin i j, real_inner_comm (bstar j) (b i)]
        change (if i = j then 1 else 0) - ⟪dualBasis b hb_lin j, b i⟫_ℝ = 0
        rw [dualBasis_inner b hb_lin j i]
        by_cases hij : i = j <;> simp [hij, eq_comm]
      have hspan : Submodule.span ℝ (Set.range bstar) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hbstar_lin, Fintype.card_fin, finrank_euclideanSpace_fin]
      have hmem : dualBasis bstar hbstar_lin i - b i ∈ Submodule.span ℝ (Set.range bstar) :=
        hspan ▸ Submodule.mem_top
      have hnorm0 : ⟪dualBasis bstar hbstar_lin i - b i, dualBasis bstar hbstar_lin i - b i⟫_ℝ = 0 := by
        refine Submodule.span_induction
          (p := fun x _ => ⟪dualBasis bstar hbstar_lin i - b i, x⟫_ℝ = 0) ?_ ?_ ?_ ?_ hmem
        · rintro _ ⟨j, rfl⟩; exact horth j
        · exact inner_zero_right _
        · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
        · intro r x _ hx; rw [real_inner_smul_right, hx, mul_zero]
      exact inner_self_eq_zero.mp hnorm0
    have := sub_eq_zero.mp h0
    exact congr_fun (congrArg WithLp.ofLp this) k
  -- Step 1: Integer Gram matrix G_Z and finite discriminant group A = ℤ⁴ / G_Z ℤ⁴
  choose gZ hgZ using hM.1.2.2
  let GZ : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of gZ
  have hGZ_cast : GZ.map (Int.cast : ℤ → ℝ) = gramMatrix b := by
    ext i j; simp [GZ, gramMatrix, hgZ i j]
  have hGZ_det : GZ.det = (d : ℤ) ^ 2 := by
    have hR : ((GZ.det : ℤ) : ℝ) = ((d : ℤ) ^ 2 : ℝ) := by
      have hmap := RingHom.map_det (Int.castRingHom ℝ) GZ
      have hmap' : ((GZ.det : ℤ) : ℝ) = (GZ.map (Int.cast : ℤ → ℝ)).det := hmap
      rw [hmap', hGZ_cast, hdet]; push_cast; rfl
    exact_mod_cast hR
  let LG : (Fin 4 → ℤ) →ₗ[ℤ] (Fin 4 → ℤ) := Matrix.mulVecLin GZ
  have hLG_shift : ∀ m : Fin 4 → ℤ, latticeShift bstar (LG m) = latticeShift b m := fun m => by
    have hdiff0 : latticeShift bstar (LG m) - latticeShift b m = 0 := by
      have horth : ∀ i : Fin 4, ⟪latticeShift bstar (LG m) - latticeShift b m, b i⟫_ℝ = 0 := fun i => by
        rw [inner_sub_left]
        have h1 : ⟪latticeShift bstar (LG m), b i⟫_ℝ = ((LG m i : ℤ) : ℝ) := by
          unfold latticeShift; rw [sum_inner]
          simp only [real_inner_smul_left, bstar, dualBasis_inner, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have h2 : ⟪latticeShift b m, b i⟫_ℝ = ((LG m i : ℤ) : ℝ) := by
          unfold latticeShift; rw [sum_inner]
          change _ = (((∑ j : Fin 4, gZ i j * m j : ℤ) : ℝ))
          rw [Int.cast_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [real_inner_smul_left, real_inner_comm, hgZ i j, Int.cast_mul]; ring
        rw [h1, h2, sub_self]
      have hspan : Submodule.span ℝ (Set.range b) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hb_lin, Fintype.card_fin, finrank_euclideanSpace_fin]
      have hmem : latticeShift bstar (LG m) - latticeShift b m ∈ Submodule.span ℝ (Set.range b) :=
        hspan ▸ Submodule.mem_top
      have hnorm0 : ⟪latticeShift bstar (LG m) - latticeShift b m,
          latticeShift bstar (LG m) - latticeShift b m⟫_ℝ = 0 := by
        refine Submodule.span_induction
          (p := fun x _ => ⟪latticeShift bstar (LG m) - latticeShift b m, x⟫_ℝ = 0) ?_ ?_ ?_ ?_ hmem
        · rintro _ ⟨j, rfl⟩; exact horth j
        · exact inner_zero_right _
        · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
        · intro r x _ hx; rw [real_inner_smul_right, hx, mul_zero]
      exact inner_self_eq_zero.mp hnorm0
    exact sub_eq_zero.mp hdiff0
  let Msub : AddSubgroup (Fin 4 → ℤ) := (LinearMap.range LG).toAddSubgroup
  let A := (Fin 4 → ℤ) ⧸ Msub
  -- Show A is finite since (d^2) • n ∈ Msub for all n (via adjugate)
  have hd2_ann : ∀ n : Fin 4 → ℤ, ((d ^ 2 : ℕ) : ℤ) • n ∈ Msub := fun n => by
    refine ⟨GZ.adjugate.mulVec n, ?_⟩
    change GZ.mulVec (GZ.adjugate.mulVec n) = ((d ^ 2 : ℕ) : ℤ) • n
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hGZ_det]
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hA_fin : Finite A := by
    have : NeZero (d ^ 2) := ⟨by positivity⟩
    let toA : (Fin 4 → ZMod (d ^ 2)) → A := fun f =>
      QuotientAddGroup.mk (fun i => (f i).val : Fin 4 → ℤ)
    have hsurj : Function.Surjective toA := by
      intro a
      induction a using QuotientAddGroup.induction_on with
      | H n =>
        refine ⟨fun i => (n i : ZMod (d ^ 2)), ?_⟩
        dsimp only [toA]
        rw [QuotientAddGroup.eq]
        have hdiff : ∃ k : Fin 4 → ℤ, (-(fun i => ((n i : ZMod (d ^ 2)).val : ℤ)) + n) =
            ((d ^ 2 : ℕ) : ℤ) • k := by
          have hi : ∀ i : Fin 4, ((d ^ 2 : ℕ) : ℤ) ∣ (n i - ((n i : ZMod (d ^ 2)).val : ℤ)) := fun i => by
            apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (d ^ 2)).mp
            simp
          choose k hk using hi
          refine ⟨k, funext fun i => ?_⟩
          have hki := hk i
          simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
          linarith
        obtain ⟨k, hk⟩ := hdiff
        rw [hk]
        exact hd2_ann k
    exact Finite.of_surjective toA hsurj
  let : Fintype A := Fintype.ofFinite A
  -- Step 2: Construct AnisoQuadGroup A
  have hshift_add : ∀ n₁ n₂ : Fin 4 → ℤ,
      latticeShift bstar (n₁ + n₂) = latticeShift bstar n₁ + latticeShift bstar n₂ := fun n₁ n₂ => by
    unfold latticeShift; simp [add_smul, Finset.sum_add_distrib]
  have hshift_neg : ∀ n : Fin 4 → ℤ, latticeShift bstar (-n) = -latticeShift bstar n := fun n => by
    unfold latticeShift; simp [Finset.sum_neg_distrib]
  have hshift_nsmul : ∀ (k : ℕ) (n : Fin 4 → ℤ),
      latticeShift bstar (k • n) = (k : ℝ) • latticeShift bstar n := fun k n => by
    unfold latticeShift; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp [smul_smul]
  have hdual_mem : ∀ n : Fin 4 → ℤ, latticeShift bstar n ∈ dualLattice b := fun n => by
    rw [← dualBasis_span_eq_dualLattice b hb_lin]; exact ⟨n, rfl⟩
  have hmem_Msub_iff : ∀ n : Fin 4 → ℤ, n ∈ Msub ↔ latticeShift bstar n ∈ latticeSpan b := fun n => by
    constructor
    · rintro ⟨m, hm⟩
      have hm' : LG m = n := hm
      exact ⟨m, by rw [← hm', hLG_shift m]⟩
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have h0 : latticeShift bstar (LG m - n) = 0 := by
        rw [sub_eq_add_neg, hshift_add, hshift_neg, hLG_shift m, ← hm, add_neg_cancel]
      have hdiff0 : LG m - n = 0 := by
        by_contra hne; exact latticeShift_ne_zero hbstar_lin hne h0
      exact sub_eq_zero.mp hdiff0
  let qA : A → AddCircle (1 : ℝ) := fun a =>
    Quotient.liftOn' a (fun n : Fin 4 → ℤ => ((‖latticeShift bstar n‖ ^ 2 / 2 : ℝ) : AddCircle (1 : ℝ)))
      fun n₁ n₂ h => by
        rw [QuotientAddGroup.leftRel_apply] at h
        have hM_diff : latticeShift bstar (-n₁ + n₂) ∈ latticeSpan b := (hmem_Msub_iff _).mp h
        obtain ⟨k, hk⟩ := evenIntegral_norm_sq b hM.1 hM_diff
        have hinner_int : ∃ r : ℤ, ⟪latticeShift bstar n₁, latticeShift bstar (-n₁ + n₂)⟫_ℝ = (r : ℝ) := by
          obtain ⟨m, hm⟩ := hM_diff
          choose s hs using hdual_mem n₁
          refine ⟨∑ i : Fin 4, m i * s i, ?_⟩
          rw [hm, Int.cast_sum]
          change ⟪latticeShift bstar n₁, ∑ i : Fin 4, (m i : ℝ) • b i⟫_ℝ = _
          rw [inner_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right, hs i, Int.cast_mul]
        obtain ⟨r, hr⟩ := hinner_int
        have hn2 : latticeShift bstar n₂ = latticeShift bstar n₁ + latticeShift bstar (-n₁ + n₂) := by
          rw [← hshift_add]; congr 1; ext i; simp
        apply sub_eq_zero.mp
        change (((‖latticeShift bstar n₁‖ ^ 2 / 2 - ‖latticeShift bstar n₂‖ ^ 2 / 2 : ℝ) : AddCircle (1 : ℝ))) = 0
        rw [← e1_eq_one_iff, e1_coe, Complex.exp_eq_one_iff]
        refine ⟨-(r + k), ?_⟩
        rw [hn2, norm_add_sq_real, hr, hk]
        push_cast; ring
  let BA_fun : A → A → AddCircle (1 : ℝ) := fun a₁ a₂ =>
    Quotient.liftOn₂' a₁ a₂
      (fun n₁ n₂ : Fin 4 → ℤ => ((⟪latticeShift bstar n₁, latticeShift bstar n₂⟫_ℝ : ℝ) : AddCircle (1 : ℝ)))
      fun n₁ n₂ m₁ m₂ h₁ h₂ => by
        rw [QuotientAddGroup.leftRel_apply] at h₁ h₂
        have hm₁ : latticeShift bstar (-n₁ + m₁) ∈ latticeSpan b := (hmem_Msub_iff _).mp h₁
        have hm₂ : latticeShift bstar (-n₂ + m₂) ∈ latticeSpan b := (hmem_Msub_iff _).mp h₂
        have hint : ∀ (u v : E4), u ∈ dualLattice b → v ∈ latticeSpan b → ∃ k : ℤ, ⟪u, v⟫_ℝ = (k : ℝ) := by
          intro u v hu ⟨m, hm⟩
          choose s hs using hu
          refine ⟨∑ i : Fin 4, m i * s i, ?_⟩
          rw [hm, Int.cast_sum]
          change ⟪u, ∑ i : Fin 4, (m i : ℝ) • b i⟫_ℝ = _
          rw [inner_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right, hs i, Int.cast_mul]
        obtain ⟨k₁, hk₁⟩ := hint _ _ (hdual_mem n₂) hm₁
        obtain ⟨k₂, hk₂⟩ := hint _ _ (hdual_mem n₁) hm₂
        obtain ⟨k₃, hk₃⟩ := evenIntegral_inner b hM.1 hm₁ hm₂
        have heq1 : latticeShift bstar m₁ = latticeShift bstar n₁ + latticeShift bstar (-n₁ + m₁) := by
          rw [← hshift_add]; congr 1; ext i; simp
        have heq2 : latticeShift bstar m₂ = latticeShift bstar n₂ + latticeShift bstar (-n₂ + m₂) := by
          rw [← hshift_add]; congr 1; ext i; simp
        apply sub_eq_zero.mp
        change (((⟪latticeShift bstar n₁, latticeShift bstar n₂⟫_ℝ -
          ⟪latticeShift bstar m₁, latticeShift bstar m₂⟫_ℝ : ℝ) : AddCircle (1 : ℝ))) = 0
        rw [← e1_eq_one_iff, e1_coe, Complex.exp_eq_one_iff]
        refine ⟨-(k₁ + k₂ + k₃), ?_⟩
        rw [heq1, heq2, inner_add_left, inner_add_right, inner_add_right,
          real_inner_comm (latticeShift bstar n₂) (latticeShift bstar (-n₁ + m₁)), hk₁, hk₂, hk₃]
        push_cast; ring
  let BA : A →+ A →+ AddCircle (1 : ℝ) :=
    { toFun := fun a₁ =>
        { toFun := fun a₂ => BA_fun a₁ a₂
          map_zero' := by
            induction a₁ using QuotientAddGroup.induction_on with
            | H n₁ =>
              change ((⟪latticeShift bstar n₁, latticeShift bstar 0⟫_ℝ : ℝ) : AddCircle (1 : ℝ)) = 0
              simp [latticeShift]
          map_add' := fun a₂ a₃ => by
            induction a₁ using QuotientAddGroup.induction_on with
            | H n₁ =>
              induction a₂ using QuotientAddGroup.induction_on with
              | H n₂ =>
                induction a₃ using QuotientAddGroup.induction_on with
                | H n₃ =>
                  change ((⟪latticeShift bstar n₁, latticeShift bstar (n₂ + n₃)⟫_ℝ : ℝ) : AddCircle (1 : ℝ)) =
                    ((⟪latticeShift bstar n₁, latticeShift bstar n₂⟫_ℝ : ℝ) : AddCircle (1 : ℝ)) +
                    ((⟪latticeShift bstar n₁, latticeShift bstar n₃⟫_ℝ : ℝ) : AddCircle (1 : ℝ))
                  rw [hshift_add, inner_add_right, QuotientAddGroup.mk_add] }
      map_zero' := AddMonoidHom.ext fun a₂ => by
        induction a₂ using QuotientAddGroup.induction_on with
        | H n₂ =>
          change ((⟪latticeShift bstar 0, latticeShift bstar n₂⟫_ℝ : ℝ) : AddCircle (1 : ℝ)) = 0
          simp [latticeShift]
      map_add' := fun a₁ a₂ => AddMonoidHom.ext fun a₃ => by
        induction a₁ using QuotientAddGroup.induction_on with
        | H n₁ =>
          induction a₂ using QuotientAddGroup.induction_on with
          | H n₂ =>
            induction a₃ using QuotientAddGroup.induction_on with
            | H n₃ =>
              change ((⟪latticeShift bstar (n₁ + n₂), latticeShift bstar n₃⟫_ℝ : ℝ) : AddCircle (1 : ℝ)) =
                ((⟪latticeShift bstar n₁, latticeShift bstar n₃⟫_ℝ : ℝ) : AddCircle (1 : ℝ)) +
                ((⟪latticeShift bstar n₂, latticeShift bstar n₃⟫_ℝ : ℝ) : AddCircle (1 : ℝ))
              rw [hshift_add, inner_add_left, QuotientAddGroup.mk_add] }
  let Q : AnisoQuadGroup A :=
    { q := qA
      B := BA
      B_symm := fun a₁ a₂ => by
        induction a₁ using QuotientAddGroup.induction_on with
        | H n₁ =>
          induction a₂ using QuotientAddGroup.induction_on with
          | H n₂ =>
            change ((⟪latticeShift bstar n₁, latticeShift bstar n₂⟫_ℝ : ℝ) : AddCircle (1 : ℝ)) =
              ((⟪latticeShift bstar n₂, latticeShift bstar n₁⟫_ℝ : ℝ) : AddCircle (1 : ℝ))
            rw [real_inner_comm]
      q_add := fun a₁ a₂ => by
        induction a₁ using QuotientAddGroup.induction_on with
        | H n₁ =>
          induction a₂ using QuotientAddGroup.induction_on with
          | H n₂ =>
            change ((‖latticeShift bstar (n₁ + n₂)‖ ^ 2 / 2 : ℝ) : AddCircle (1 : ℝ)) =
              ((‖latticeShift bstar n₁‖ ^ 2 / 2 : ℝ) : AddCircle (1 : ℝ)) +
              ((‖latticeShift bstar n₂‖ ^ 2 / 2 : ℝ) : AddCircle (1 : ℝ)) +
              ((⟪latticeShift bstar n₁, latticeShift bstar n₂⟫_ℝ : ℝ) : AddCircle (1 : ℝ))
            rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, hshift_add, norm_add_sq_real]
            congr 1; ring
      q_nsmul := fun k a => by
        induction a using QuotientAddGroup.induction_on with
        | H n =>
          have hmk : k • (QuotientAddGroup.mk n : A) = QuotientAddGroup.mk (k • n) :=
            ((QuotientAddGroup.mk' Msub).map_nsmul k n).symm
          rw [hmk]
          change ((‖latticeShift bstar (k • n)‖ ^ 2 / 2 : ℝ) : AddCircle (1 : ℝ)) =
            (k ^ 2) • ((‖latticeShift bstar n‖ ^ 2 / 2 : ℝ) : AddCircle (1 : ℝ))
          have hmk2 := ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).map_nsmul
            (k ^ 2) (‖latticeShift bstar n‖ ^ 2 / 2)).symm
          change ((‖latticeShift bstar (k • n)‖ ^ 2 / 2 : ℝ) : AddCircle (1 : ℝ)) =
            (k ^ 2) • (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (‖latticeShift bstar n‖ ^ 2 / 2)
          rw [hshift_nsmul, hmk2, nsmul_eq_mul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k), mul_pow]
          congr 1; push_cast; ring
      two_q := fun a => by
        induction a using QuotientAddGroup.induction_on with
        | H n =>
          change (2 : ℕ) • ((‖latticeShift bstar n‖ ^ 2 / 2 : ℝ) : AddCircle (1 : ℝ)) =
            ((⟪latticeShift bstar n, latticeShift bstar n⟫_ℝ : ℝ) : AddCircle (1 : ℝ))
          rw [two_nsmul, ← QuotientAddGroup.mk_add, real_inner_self_eq_norm_sq]
          congr 1; ring
      B_nondeg := fun a ha => by
        induction a using QuotientAddGroup.induction_on with
        | H n =>
          have hmem : latticeShift bstar n ∈ latticeSpan b := by
            -- For each j, ⟪w, bstar j⟫ ∈ ℤ, hence w ∈ dualLattice bstar = latticeSpan (dualBasis bstar) = latticeSpan b!
            have hw_dual : latticeShift bstar n ∈ dualLattice bstar := fun j => by
              have h0 := ha (QuotientAddGroup.mk (fun i => if i = j then 1 else 0))
              change ((⟪latticeShift bstar n, latticeShift bstar (fun i => if i = j then 1 else 0)⟫_ℝ : ℝ) :
                AddCircle (1 : ℝ)) = 0 at h0
              have hbstar_j : latticeShift bstar (fun i => if i = j then 1 else 0) = bstar j := by
                unfold latticeShift; simp
              rw [hbstar_j, ← e1_eq_one_iff, e1_coe, Complex.exp_eq_one_iff] at h0
              obtain ⟨k, hk⟩ := h0
              have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
              have hC : (⟪latticeShift bstar n, bstar j⟫_ℝ : ℂ) = (k : ℂ) :=
                mul_left_cancel₀ hpi (by linear_combination hk)
              exact ⟨k, by exact_mod_cast hC⟩
            rw [← dualBasis_span_eq_dualLattice bstar hbstar_lin, hdual_bstar] at hw_dual
            exact hw_dual
          exact (QuotientAddGroup.eq_zero_iff n).mpr ((hmem_Msub_iff n).mpr hmem)
      q_aniso := fun a ha => by
        induction a using QuotientAddGroup.induction_on with
        | H n =>
          change ((‖latticeShift bstar n‖ ^ 2 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 at ha
          rw [← e1_eq_one_iff, e1_coe, Complex.exp_eq_one_iff] at ha
          obtain ⟨k, hk⟩ := ha
          have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hC : ((‖latticeShift bstar n‖ ^ 2 / 2 : ℝ) : ℂ) = (k : ℂ) :=
            mul_left_cancel₀ hpi (by linear_combination hk)
          have hR : ‖latticeShift bstar n‖ ^ 2 / 2 = (k : ℝ) := by exact_mod_cast hC
          have hmem : latticeShift bstar n ∈ latticeSpan b :=
            hM.2 (latticeShift bstar n) (hdual_mem n) ⟨k, by linarith⟩
          exact (QuotientAddGroup.eq_zero_iff n).mpr ((hmem_Msub_iff n).mpr hmem) }
  -- Step 3: Coset bijection A × (Fin 4 → ℤ) ≃ (Fin 4 → ℤ)
  let rep : A → Fin 4 → ℤ := fun a => Quotient.out a
  have hrep_mk : ∀ a : A, QuotientAddGroup.mk (rep a) = a := fun a => Quotient.out_eq a
  have hLG_inj : Function.Injective LG := fun m₁ m₂ hm => by
    have h0 : latticeShift b (m₁ - m₂) = 0 := by
      have : latticeShift b (m₁ - m₂) = latticeShift b m₁ - latticeShift b m₂ := by
        unfold latticeShift; simp [sub_smul, Finset.sum_sub_distrib]
      rw [this, ← hLG_shift m₁, ← hLG_shift m₂, hm, sub_self]
    by_contra hne
    exact latticeShift_ne_zero hb_lin (sub_ne_zero.mpr hne) h0
  have hcoset_sub : ∀ n : Fin 4 → ℤ, ∃! m : Fin 4 → ℤ, n = rep (QuotientAddGroup.mk n) + LG m := fun n => by
    have hmem : n - rep (QuotientAddGroup.mk n) ∈ Msub := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hrep_mk, sub_self]
    obtain ⟨m, hm⟩ := hmem
    have hm' : LG m = n - rep (QuotientAddGroup.mk n) := hm
    refine ⟨m, by dsimp only; rw [hm']; abel, fun m' hm'' => ?_⟩
    exact hLG_inj (by rw [hm']; exact (eq_sub_of_add_eq' hm''.symm))
  choose mOf hmOf _ using hcoset_sub
  let eCoset : A × (Fin 4 → ℤ) ≃ (Fin 4 → ℤ) :=
    { toFun := fun p => rep p.1 + LG p.2
      invFun := fun n => (QuotientAddGroup.mk n, mOf n)
      left_inv := fun ⟨a, m⟩ => by
        have hLG_mem : LG m ∈ Msub := ⟨m, rfl⟩
        have hmk : QuotientAddGroup.mk (rep a + LG m) = a := by
          rw [QuotientAddGroup.mk_add, hrep_mk, (QuotientAddGroup.eq_zero_iff (LG m)).mpr hLG_mem, add_zero]
        apply Prod.ext
        · exact hmk
        · have hm' := hmOf (rep a + LG m)
          rw [hmk] at hm'
          exact hLG_inj (add_left_cancel hm'.symm)
      right_inv := fun n => (hmOf n).symm }
  -- Step 4: Prove Fintype.card A = d^2 via Poisson summation at β = t ↓ 0
  have hcoset_lim : ∀ a : A,
      Tendsto (fun t : ℝ => ((t : ℂ) ^ 2) * ∑' m : Fin 4 → ℤ,
        Complex.exp (-(π : ℂ) * (t : ℂ) * ((‖latticeShift bstar (rep a) + latticeShift b m‖ ^ 2 : ℝ) : ℂ)))
        (𝓝[>] 0) (𝓝 (1 / (d : ℂ))) := fun a => by
    have hpois_eq : ∀ t : ℝ, 0 < t →
        ((t : ℂ) ^ 2) * (∑' m : Fin 4 → ℤ,
          Complex.exp (-(π : ℂ) * (t : ℂ) * ((‖latticeShift bstar (rep a) + latticeShift b m‖ ^ 2 : ℝ) : ℂ))) =
        (1 / (d : ℂ)) * ∑' m : Fin 4 → ℤ,
          Complex.exp (2 * (π : ℂ) * Complex.I * (⟪latticeShift bstar (rep a), latticeShift bstar m⟫_ℝ : ℂ)) *
          Complex.exp (-(π : ℂ) * ((1 / t : ℝ) : ℂ) * ((‖latticeShift bstar m‖ ^ 2 : ℝ) : ℂ)) := fun t ht => by
      have hp := master_poisson_4d hb_lin (β := (t : ℂ)) (by simp [ht]) (latticeShift bstar (rep a))
      rw [hp, hvol_b]
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hfactor : ((t : ℂ) ^ 2) * ((1 / (t : ℂ)) ^ 2 / ((d : ℝ) : ℂ)) = 1 / (d : ℂ) := by
        push_cast; field_simp [htC, hdC]
      rw [← mul_assoc, hfactor]
      congr 1; refine tsum_congr fun m => ?_
      congr 2; congr 1; push_cast; field_simp [htC]
    refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun t ht => (hpois_eq t ht).symm) ?_
    have hlim := theta_limit_zero hbstar_lin
      (fun m => Complex.exp (2 * (π : ℂ) * Complex.I * (⟪latticeShift bstar (rep a), latticeShift bstar m⟫_ℝ : ℂ)))
      (by simp [latticeShift])
      (fun m => by
        have : 2 * (π : ℂ) * Complex.I * (⟪latticeShift bstar (rep a), latticeShift bstar m⟫_ℝ : ℂ) =
            (((2 * π * ⟪latticeShift bstar (rep a), latticeShift bstar m⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I])
    simpa only [mul_one] using hlim.const_mul (1 / (d : ℂ))
  have hcard_A : Fintype.card A = d ^ 2 := by
    let F : ℝ → ℂ := fun t => ((t : ℂ) ^ 2) * ∑' n : Fin 4 → ℤ,
      Complex.exp (-(π : ℂ) * (t : ℂ) * ((‖latticeShift bstar n‖ ^ 2 : ℝ) : ℂ))
    have hlim1 : Tendsto F (𝓝[>] 0) (𝓝 ((Fintype.card A : ℂ) / (d : ℂ))) := by
      have hsplitF : ∀ t : ℝ, 0 < t → F t = ∑ a : A, ((t : ℂ) ^ 2) * ∑' m : Fin 4 → ℤ,
          Complex.exp (-(π : ℂ) * (t : ℂ) * ((‖latticeShift bstar (rep a) + latticeShift b m‖ ^ 2 : ℝ) : ℂ)) := by
        intro t ht
        dsimp only [F]
        rw [← Finset.mul_sum]; congr 1
        rw [← eCoset.tsum_eq]
        have hsum : Summable (fun p : A × (Fin 4 → ℤ) =>
            Complex.exp (-(π : ℂ) * (t : ℂ) * ((‖latticeShift bstar (eCoset p)‖ ^ 2 : ℝ) : ℂ))) := by
          have hs := (gaussK_summable (β := (t : ℂ)) (by simp [ht]) hbstar_lin 0 0).comp_injective eCoset.injective
          refine Summable.of_norm (hs.congr fun p => ?_)
          simp [gaussK, latticeShift]
        rw [hsum.tsum_prod' (fun a => hsum.comp_injective (Prod.mk_right_injective a)), tsum_fintype]
        refine Finset.sum_congr rfl fun a _ => tsum_congr fun m => ?_
        have hvec : latticeShift bstar (eCoset (a, m)) = latticeShift bstar (rep a) + latticeShift b m := by
          change latticeShift bstar (rep a + LG m) = _
          rw [hshift_add, hLG_shift m]
        rw [hvec]
      refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun t ht => (hsplitF t ht).symm) ?_
      have hsum_lim : Tendsto (fun t : ℝ => ∑ a : A, ((t : ℂ) ^ 2) * ∑' m : Fin 4 → ℤ,
          Complex.exp (-(π : ℂ) * (t : ℂ) * ((‖latticeShift bstar (rep a) + latticeShift b m‖ ^ 2 : ℝ) : ℂ)))
          (𝓝[>] 0) (𝓝 (∑ _a : A, (1 / (d : ℂ)))) :=
        tendsto_finset_sum' Finset.univ fun a _ => hcoset_lim a
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div] using hsum_lim
    have hlim2 : Tendsto F (𝓝[>] 0) (𝓝 (d : ℂ)) := by
      have hpoisF : ∀ t : ℝ, 0 < t → F t = (d : ℂ) * ∑' m : Fin 4 → ℤ,
          (1 : ℂ) * Complex.exp (-(π : ℂ) * ((1 / t : ℝ) : ℂ) * ((‖latticeShift b m‖ ^ 2 : ℝ) : ℂ)) := by
        intro t ht
        dsimp only [F]
        have hp := master_poisson_4d hbstar_lin (β := (t : ℂ)) (by simp [ht]) 0
        simp only [zero_add, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
          hdual_bstar] at hp
        rw [hp, hvol_bstar]
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        have hfac : ((t : ℂ) ^ 2) * ((1 / (t : ℂ)) ^ 2 / (((d : ℝ)⁻¹ : ℝ) : ℂ)) = (d : ℂ) := by
          push_cast; field_simp [htC, hdC]
        rw [← mul_assoc, hfac]
        congr 1; refine tsum_congr fun m => ?_
        congr 2; push_cast; field_simp [htC]
      refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun t ht => (hpoisF t ht).symm) ?_
      have hlim := theta_limit_zero hb_lin (fun _ => 1) rfl (fun _ => by simp)
      simpa only [mul_one] using hlim.const_mul (d : ℂ)
    have heqC : (Fintype.card A : ℂ) / (d : ℂ) = (d : ℂ) := tendsto_nhds_unique hlim1 hlim2
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hmul : (Fintype.card A : ℂ) = ((d ^ 2 : ℕ) : ℂ) := by
      rw [div_eq_iff hdC] at heqC; push_cast; linear_combination heqC
    exact_mod_cast hmul
  -- Step 5: Prove Q.gaussSum = -(d : ℂ) via Poisson summation at β = t - I as t ↓ 0
  have hgauss : Q.gaussSum = -(d : ℂ) := by
    let G : ℝ → ℂ := fun t => ((t : ℂ) ^ 2) * ∑' n : Fin 4 → ℤ,
      Complex.exp (-(π : ℂ) * ((t : ℂ) - Complex.I) * ((‖latticeShift bstar n‖ ^ 2 : ℝ) : ℂ))
    -- Limit 1: split into cosets → Q.gaussSum / d
    have hlim1 : Tendsto G (𝓝[>] 0) (𝓝 (Q.gaussSum / (d : ℂ))) := by
      have hsplitG : ∀ t : ℝ, 0 < t → G t = ∑ a : A, e1 (Q.q a) *
          (((t : ℂ) ^ 2) * ∑' m : Fin 4 → ℤ,
            Complex.exp (-(π : ℂ) * (t : ℂ) * ((‖latticeShift bstar (rep a) + latticeShift b m‖ ^ 2 : ℝ) : ℂ))) := by
        intro t ht
        dsimp only [G]
        have hsum : Summable (fun p : A × (Fin 4 → ℤ) =>
            Complex.exp (-(π : ℂ) * ((t : ℂ) - Complex.I) * ((‖latticeShift bstar (eCoset p)‖ ^ 2 : ℝ) : ℂ))) := by
          have hs := (gaussK_summable (β := (t : ℂ) - Complex.I) (by simp [ht]) hbstar_lin 0 0).comp_injective
            eCoset.injective
          refine Summable.of_norm (hs.congr fun p => ?_)
          simp [gaussK, latticeShift]
        rw [← eCoset.tsum_eq,
          hsum.tsum_prod' (fun a => hsum.comp_injective (Prod.mk_right_injective a)),
          tsum_fintype, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_left_comm (e1 (Q.q a)) ((t : ℂ) ^ 2)]
        congr 1
        rw [← tsum_mul_left]
        refine tsum_congr fun m => ?_
        have hvec : latticeShift bstar (eCoset (a, m)) = latticeShift bstar (rep a) + latticeShift b m := by
          change latticeShift bstar (rep a + LG m) = _
          rw [hshift_add, hLG_shift m]
        have hqa_eq : e1 (Q.q a) =
            Complex.exp ((π : ℂ) * Complex.I * ((‖latticeShift bstar (rep a) + latticeShift b m‖ ^ 2 : ℝ) : ℂ)) := by
          have hLG_mem : LG m ∈ Msub := ⟨m, rfl⟩
          have hq_same : Q.q a = Q.q (QuotientAddGroup.mk (rep a + LG m)) := by
            rw [QuotientAddGroup.mk_add, hrep_mk, (QuotientAddGroup.eq_zero_iff (LG m)).mpr hLG_mem, add_zero]
          rw [hq_same]
          change e1 ((‖latticeShift bstar (rep a + LG m)‖ ^ 2 / 2 : ℝ) : AddCircle (1 : ℝ)) = _
          rw [e1_coe, hshift_add, hLG_shift m]
          congr 1; push_cast; ring
        rw [hvec, hqa_eq, ← Complex.exp_add]
        congr 1; ring
      refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun t ht => (hsplitG t ht).symm) ?_
      have hsum_lim : Tendsto (fun t : ℝ => ∑ a : A, e1 (Q.q a) *
          (((t : ℂ) ^ 2) * ∑' m : Fin 4 → ℤ,
            Complex.exp (-(π : ℂ) * (t : ℂ) * ((‖latticeShift bstar (rep a) + latticeShift b m‖ ^ 2 : ℝ) : ℂ))))
          (𝓝[>] 0) (𝓝 (∑ a : A, e1 (Q.q a) * (1 / (d : ℂ)))) :=
        tendsto_finset_sum' Finset.univ fun a _ => (hcoset_lim a).const_mul (e1 (Q.q a))
      have hlim_eq : (∑ a : A, e1 (Q.q a) * (1 / (d : ℂ))) = Q.gaussSum / (d : ℂ) := by
        rw [← Finset.sum_mul, mul_one_div]; rfl
      rwa [hlim_eq] at hsum_lim
    -- Limit 2: double Poisson summation → -1
    have hlim2 : Tendsto G (𝓝[>] 0) (𝓝 (-1 : ℂ)) := by
      have hpoisG : ∀ t : ℝ, 0 < t → G t = (-1 : ℂ) * ∑' m : Fin 4 → ℤ,
          Complex.exp (-(π : ℂ) * Complex.I * ((‖latticeShift bstar m‖ ^ 2 : ℝ) : ℂ)) *
          Complex.exp (-(π : ℂ) * ((1 / t : ℝ) : ℂ) * ((‖latticeShift bstar m‖ ^ 2 : ℝ) : ℂ)) := by
        intro t ht
        dsimp only [G]
        have hβ1 : 0 < ((t : ℂ) - Complex.I).re := by simp [ht]
        have hp1 := master_poisson_4d hbstar_lin hβ1 0
        simp only [zero_add, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
          one_mul, hdual_bstar] at hp1
        rw [hp1, hvol_bstar]
        -- Shift β₂ = 1 / (t - I) by -I to β₃ = t / (1 + I t), since ‖latticeShift b m‖^2 ∈ 2ℤ
        let β₃ : ℂ := (t : ℂ) / (1 + Complex.I * (t : ℂ))
        have h1it_ne : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
          intro h0; have := congrArg Complex.re h0; simp at this
        have hti_ne : (t : ℂ) - Complex.I ≠ 0 := by
          intro h0; have := congrArg Complex.im h0; simp at this
        have hβ2_eq : 1 / ((t : ℂ) - Complex.I) = β₃ + Complex.I := by
          dsimp only [β₃]
          have h1 : (t : ℂ) + Complex.I * (1 + Complex.I * (t : ℂ)) = Complex.I := by
            linear_combination (t : ℂ) * Complex.I_sq
          have h2 : Complex.I * ((t : ℂ) - Complex.I) = 1 + Complex.I * (t : ℂ) := by
            linear_combination -Complex.I_sq
          rw [div_add' _ _ _ h1it_ne, h1, div_eq_div_iff hti_ne h1it_ne, one_mul]
          exact h2.symm
        have hβ3_re : 0 < β₃.re := by
          dsimp only [β₃]
          rw [Complex.div_re]
          have hnorm_pos : 0 < Complex.normSq (1 + Complex.I * (t : ℂ)) :=
            Complex.normSq_pos.mpr h1it_ne
          have hre1 : (1 + Complex.I * (t : ℂ)).re = 1 := by simp
          have him1 : (1 + Complex.I * (t : ℂ)).im = t := by simp
          rw [hre1, him1]; simp only [Complex.ofReal_re, Complex.ofReal_im, mul_one, zero_mul,
            zero_div, add_zero]
          exact div_pos ht hnorm_pos
        have hshift_even : (∑' m : Fin 4 → ℤ,
            Complex.exp (-(π : ℂ) / ((t : ℂ) - Complex.I) * ((‖latticeShift b m‖ ^ 2 : ℝ) : ℂ))) =
            ∑' m : Fin 4 → ℤ, Complex.exp (-(π : ℂ) * β₃ * ((‖latticeShift b m‖ ^ 2 : ℝ) : ℂ)) := by
          refine tsum_congr fun m => ?_
          obtain ⟨k, hk⟩ := evenIntegral_norm_sq b hM.1 ⟨m, rfl⟩
          have h1 : -(π : ℂ) / ((t : ℂ) - Complex.I) * ((‖latticeShift b m‖ ^ 2 : ℝ) : ℂ) =
              -(π : ℂ) * β₃ * ((‖latticeShift b m‖ ^ 2 : ℝ) : ℂ) + (-k : ℤ) * (2 * π * Complex.I) := by
            rw [div_eq_mul_inv, show ((t : ℂ) - Complex.I)⁻¹ = 1 / ((t : ℂ) - Complex.I) from (one_div _).symm,
              hβ2_eq, hk]
            push_cast; ring
          rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [hshift_even]
        have hp2 := master_poisson_4d hb_lin hβ3_re 0
        simp only [zero_add, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
          one_mul] at hp2
        rw [hp2, hvol_b]
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        have h1β3 : 1 / β₃ = ((1 / t : ℝ) : ℂ) + Complex.I := by
          dsimp only [β₃]; push_cast; field_simp [htC, h1it_ne]
        have hpref : ((t : ℂ) ^ 2) * (((1 / ((t : ℂ) - Complex.I)) ^ 2 / (((d : ℝ)⁻¹ : ℝ) : ℂ)) *
            ((1 / β₃) ^ 2 / ((d : ℝ) : ℂ))) = (-1 : ℂ) := by
          rw [h1β3]; push_cast
          have hnum : (1 + (t : ℂ) * Complex.I) ^ 2 = -((t : ℂ) - Complex.I) ^ 2 := by
            linear_combination ((t : ℂ) ^ 2 + 1) * Complex.I_sq
          field_simp [htC, hdC, hti_ne]
          linear_combination hnum
        rw [← mul_assoc, ← mul_assoc, mul_assoc ((t : ℂ) ^ 2), hpref]
        congr 1; refine tsum_congr fun m => ?_
        rw [← Complex.exp_add, show -(π : ℂ) / β₃ = -(π : ℂ) * (1 / β₃) by ring, h1β3]
        congr 1; ring
      refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun t ht => (hpoisG t ht).symm) ?_
      have hlim := theta_limit_zero hbstar_lin
        (fun m => Complex.exp (-(π : ℂ) * Complex.I * ((‖latticeShift bstar m‖ ^ 2 : ℝ) : ℂ)))
        (by simp [latticeShift])
        (fun m => by
          have : -(π : ℂ) * Complex.I * ((‖latticeShift bstar m‖ ^ 2 : ℝ) : ℂ) =
              (((-π * ‖latticeShift bstar m‖ ^ 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I])
      simpa only [mul_one] using hlim.const_mul (-1 : ℂ)
    have heqC : Q.gaussSum / (d : ℂ) = (-1 : ℂ) := tendsto_nhds_unique hlim1 hlim2
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    rw [div_eq_iff hdC] at heqC
    linear_combination heqC
  -- Step 6: Apply Stage 3B classification!
  obtain ⟨hprod_d, hodd_card, hprime_ann⟩ := anisoQuadGroup_prime_factor_prod Q d hd_pos hcard_A hgauss
  refine ⟨squarefree_odd_primeFactors_le32 hd_pos hd_le hprod_d hodd_card, ?_⟩
  intro hd_prime hd_odd w hw
  rw [← dualBasis_span_eq_dualLattice b hb_lin] at hw
  obtain ⟨n, rfl⟩ := hw
  have hann : d • (QuotientAddGroup.mk' Msub) n = 0 := hprime_ann hd_prime hd_odd _
  have hmk : QuotientAddGroup.mk (d • n) = (0 : A) := by
    rw [← (QuotientAddGroup.mk' Msub).map_nsmul d n] at hann
    exact hann
  have hmem : d • n ∈ Msub := (QuotientAddGroup.eq_zero_iff _).mp hmk
  rw [← hshift_nsmul d n]
  exact (hmem_Msub_iff _).mp hmem

private lemma odd_scaled_dual_even_norm_sq
    (b : Fin 4 → E4) (hb : EvenIntegralBasis b)
    (p : ℕ) (hp_odd : Odd p)
    (hp_dual : ∀ w ∈ dualLattice b, (p : ℝ) • w ∈ latticeSpan b)
    (w : E4) (hw : w ∈ dualLattice b) :
    ∃ m : ℤ, ‖Real.sqrt p • w‖ ^ 2 = 2 * (m : ℝ) := by
  have hv : (p : ℝ) • w ∈ latticeSpan b := hp_dual w hw
  obtain ⟨m, hm⟩ := evenIntegral_norm_sq b hb hv
  have hinner : ∃ k : ℤ, ⟪(p : ℝ) • w, w⟫_ℝ = (k : ℝ) := by
    obtain ⟨n, hn⟩ := hv
    choose r hr using hw
    refine ⟨∑ i : Fin 4, n i * r i, ?_⟩
    rw [hn, latticeShift, sum_inner]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_comm, hr i]
  obtain ⟨k, hk⟩ := hinner
  have hpw : (p : ℝ) * ‖w‖ ^ 2 = (k : ℝ) := by
    rwa [real_inner_smul_left, real_inner_self_eq_norm_sq] at hk
  have hpk : (p : ℤ) * k = 2 * m := by
    have hR : ((p : ℤ) * k : ℝ) = (2 * m : ℝ) := by
      push_cast
      rw [← hpw, ← hm, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg p), mul_pow]
      ring
    exact_mod_cast hR
  have h2dvd : (2 : ℤ) ∣ k := by
    have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
      obtain ⟨t, ht⟩ := hp_odd
      exact ⟨-(t : ℤ), 1, by push_cast [ht]; ring⟩
    exact hcop.dvd_of_dvd_mul_left ⟨m, hpk⟩
  obtain ⟨m', rfl⟩ := h2dvd
  refine ⟨m', ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg p), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg p), hpw]
  push_cast; ring

/-- **§2.3 Hermite bounds on prime covolumes:** Under `min(2M*) ≥ 1`:
- `p = 17` is impossible;
- `d = 2` forces `M ≅ D₄`;
- `p ∈ {11, 13}` forces `min(√p M*) = 4`. -/
theorem sec2_hermite_primes
    (hG : G_LatticeMinBounds)
    (b : Fin 4 → E4) (hM : MaximalEvenLattice b)
    (hdual : ∀ w ∈ dualLattice b, w ≠ 0 → (1 : ℝ) ≤ ‖(2 : ℝ) • w‖ ^ 2) :
    ((gramMatrix b).det = 289 → (∀ w ∈ dualLattice b, (17 : ℝ) • w ∈ latticeSpan b) → False) ∧
    ((gramMatrix b).det = 4 → ∃ O : E4 ≃ₗᵢ[ℝ] E4, latticeSpan b = O '' D4) ∧
    (∀ p : ℕ, (p = 11 ∨ p = 13) → (gramMatrix b).det = (p : ℝ) ^ 2 →
      (∀ w ∈ dualLattice b, (p : ℝ) • w ∈ latticeSpan b) →
      ∀ w ∈ dualLattice b, w ≠ 0 → (4 : ℝ) ≤ ‖Real.sqrt p • w‖ ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hdet17 hp17
    let bstar : Fin 4 → E4 := dualBasis b hM.1.1
    let bH : Fin 4 → E4 := fun i => Real.sqrt 17 • bstar i
    have hbstar_lin : LinearIndependent ℝ bstar := dualBasis_linearIndependent b hM.1.1
    have hbH_lin : LinearIndependent ℝ bH := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 : Real.sqrt 17 • ∑ j : Fin 4, c j • bstar j = 0 := by
        rw [Finset.smul_sum]
        simpa only [bH, smul_comm (Real.sqrt 17)] using hc
      have hsum0 : ∑ j : Fin 4, c j • bstar j = 0 :=
        (smul_eq_zero.mp h0).resolve_left (Real.sqrt_ne_zero'.mpr (by norm_num))
      exact Fintype.linearIndependent_iff.mp hbstar_lin c hsum0 i
    have hgramH : gramMatrix bH = (17 : ℝ) • (gramMatrix b)⁻¹ := by
      ext i j
      simp only [gramMatrix, bH, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 17)]
      have hgd := congr_fun (congr_fun (gramMatrix_dualBasis b hM.1.1) i) j
      simpa only [gramMatrix, Matrix.of_apply] using congrArg ((17 : ℝ) * ·) hgd
    have hdetH : (gramMatrix bH).det = 289 := by
      rw [hgramH, Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, hdet17]
      norm_num
    obtain ⟨c, hc_ne, hbound⟩ := hG.2.2.1 bH hbH_lin
    let w : E4 := latticeShift bstar c
    have hw_mem : w ∈ dualLattice b := by
      rw [← dualBasis_span_eq_dualLattice b hM.1.1]
      exact ⟨c, rfl⟩
    have hw_ne : w ≠ 0 := latticeShift_ne_zero hbstar_lin hc_ne
    have hvec : ∑ i : Fin 4, (c i : ℝ) • bH i = Real.sqrt 17 • w := by
      unfold w latticeShift bH
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    rw [hvec, hdetH] at hbound
    have hlow : (17 : ℝ) / 4 ≤ ‖Real.sqrt 17 • w‖ ^ 2 := by
      have hd := hdual w hw_mem hw_ne
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow] at hd
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 17), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)]
      linarith
    obtain ⟨m, hm⟩ := odd_scaled_dual_even_norm_sq b hM.1 17 ⟨8, by norm_num⟩
      (by simpa using hp17) w hw_mem
    simp only [Nat.cast_ofNat] at hm
    have hm_ge : (3 : ℤ) ≤ m := by
      have : (2 : ℤ) < m := by
        have hR : (4 : ℝ) < 2 * (m : ℝ) := by linarith
        have : (2 : ℝ) < (m : ℝ) := by linarith
        exact_mod_cast this
      omega
    have h6 : (6 : ℝ) ≤ ‖Real.sqrt 17 • w‖ ^ 2 := by
      rw [hm]
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      linarith
    have hpow : (6 : ℝ) ^ 4 ≤ (‖Real.sqrt 17 • w‖ ^ 2) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) h6 4
    linarith [show (6 : ℝ) ^ 4 = 1296 by norm_num]
  · intro hdet4
    refine hG.2.2.2 b hM.1.1 hdet4 fun c hc_ne => ?_
    obtain ⟨m, hm⟩ := evenIntegral_norm_sq b hM.1 ⟨c, rfl⟩
    have hpos : (0 : ℝ) < ‖latticeShift b c‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (latticeShift_ne_zero hM.1.1 hc_ne))
    have hm_pos : (1 : ℤ) ≤ m := by
      have : (0 : ℤ) < m := by
        have : (0 : ℝ) < (m : ℝ) := by linarith
        exact_mod_cast this
      omega
    rw [hm]
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    linarith
  · intro p hp _hdet hp_dual w hw hw_ne
    have hp_odd : Odd p := by rcases hp with rfl | rfl <;> [exact ⟨5, rfl⟩; exact ⟨6, rfl⟩]
    obtain ⟨m, hm⟩ := odd_scaled_dual_even_norm_sq b hM.1 p hp_odd hp_dual w hw
    have hlow : (p : ℝ) / 4 ≤ ‖Real.sqrt p • w‖ ^ 2 := by
      have hd := hdual w hw hw_ne
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow] at hd
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg p), mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg p)]
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      nlinarith
    have hp11 : (11 : ℝ) ≤ (p : ℝ) := by rcases hp with rfl | rfl <;> norm_num
    have hm_ge : (2 : ℤ) ≤ m := by
      have : (1 : ℤ) < m := by
        have : (1 : ℝ) < (m : ℝ) := by linarith
        exact_mod_cast this
      omega
    rw [hm]
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    linarith

open MeasureTheory Filter in
private lemma scaledUnitGap_translate {Z : Config} {σ : ℝ} (h : ScaledUnitGap Z σ) (t : E4) :
    ScaledUnitGap (Z.translate t) σ := by
  intro f hc hs
  let m : E4 → ℂ := fun y =>
    Complex.exp (((-2 * π * ⟪t, y⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hm : ContDiff ℝ ∞ m := by
    have hi : ContDiff ℝ ∞ (fun y : E4 => ⟪t, y⟫_ℝ) := (innerSL ℝ t).contDiff
    have hp : ContDiff ℝ ∞ (fun y : E4 => -2 * π * ⟪t, y⟫_ℝ) := contDiff_const.mul hi
    have hz : ContDiff ℝ ∞ (fun y : E4 => ((-2 * π * ⟪t, y⟫_ℝ : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hp
    exact (hz.mul contDiff_const).cexp
  let g : E4 → ℂ := fun y => m y * f y
  have hg : tsupport g ⊆ tsupport f := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro y hy
    change m y * f y ≠ 0 at hy
    exact subset_tsupport f (right_ne_zero_of_mul hy)
  have hk : HasCompactSupport g :=
    IsCompact.of_isClosed_subset hc.isCompact (isClosed_tsupport g) hg
  let ψ : 𝓢(E4, ℂ) :=
    HasCompactSupport.toSchwartzMap (f := g) hk (hm.mul (f.smooth ⊤))
  have hψ (y : E4) : ψ y = m y * f y := rfl
  have hzero : ψ 0 = f 0 := by simp [hψ, m]
  have hshift (x : E4) : (𝓕 ψ) x = (𝓕 f) (x + t) := by
    rw [SchwartzMap.fourier_coe ψ, SchwartzMap.fourier_coe f, Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hty : ⟪t, y⟫_ℝ = ⟪y, t⟫_ℝ := real_inner_comm _ _
    simp only [hψ, m, smul_eq_mul, inner_add_right, hty]
    rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add,
      mul_assoc (Complex.exp _) (Complex.exp _)]
  have hsum := h ψ hk (hg.trans hs)
  change HasSum (fun i : Z.Site => (𝓕 f) (Z.pos i + t)) ((σ : ℂ) * f 0)
  simpa only [hshift, hzero] using hsum

open MeasureTheory Filter in
private lemma gaussian1d_fourier {α : ℝ} (hα : 0 < α) (w : ℝ) :
    (𝓕 (fun t : ℝ => Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2))) w =
      ((Real.sqrt (π / α) * Real.exp (-π ^ 2 * w ^ 2 / α) : ℝ) : ℂ) := by
  have hb : (0 : ℝ) < ((α / π : ℝ) : ℂ).re := by simp [div_pos hα Real.pi_pos]
  have hfg := congr_fun (fourier_gaussian_pi hb) w
  have heq : (fun t : ℝ => Complex.exp (-↑π * ((α / π : ℝ) : ℂ) * (t : ℂ) ^ 2)) =
      (fun t : ℝ => Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2)) := by
    funext t; congr 1
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]
  rw [heq] at hfg
  rw [hfg]
  have hcpow : ((α / π : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = ((Real.sqrt (α / π) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow]
    have hnn : (0 : ℝ) ≤ α / π := by positivity
    have hhalf : ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num
    rw [hhalf, ← Complex.ofReal_cpow hnn]
  rw [hcpow]
  have hsqrt : (1 : ℝ) / Real.sqrt (α / π) = Real.sqrt (π / α) := by
    rw [Real.sqrt_div hα.le, Real.sqrt_div Real.pi_pos.le, one_div_div]
  have hexp : (-↑π / ((α / π : ℝ) : ℂ) * (w : ℂ) ^ 2) = ((-π ^ 2 * w ^ 2 / α : ℝ) : ℂ) := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have ha : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    push_cast; field_simp [hpi, ha]
  rw [hexp, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_div, hsqrt,
    ← Complex.ofReal_mul]

open MeasureTheory Filter in
private lemma integrable_poly_exp_neg_mul_sq {α : ℝ} (hα : 0 < α) (k : ℕ) (hk : k ≤ 2) :
    Integrable (fun t : ℝ => |t| ^ k * Real.exp (-α * t ^ 2)) := by
  have hhalf : 0 < α / 2 := by positivity
  have hint := (integrable_exp_neg_mul_sq hhalf).const_mul (1 + 2 / α)
  refine hint.mono' ?_ (Eventually.of_forall fun t => ?_)
  · exact ((continuous_abs.pow k).mul (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    have hpow : |t| ^ k ≤ 1 + t ^ 2 := by
      interval_cases k
      · simp; positivity
      · simp; nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
      · simp [sq_abs]
    have hsq : t ^ 2 ≤ (2 / α) * Real.exp ((α / 2) * t ^ 2) := by
      have hle := Real.add_one_le_exp ((α / 2) * t ^ 2)
      calc t ^ 2 = (2 / α) * ((α / 2) * t ^ 2) := by field_simp [hα.ne']
        _ ≤ (2 / α) * Real.exp ((α / 2) * t ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h1 : 1 ≤ Real.exp ((α / 2) * t ^ 2) := Real.one_le_exp (by positivity)
    have hmul : (1 + t ^ 2) * Real.exp (-α * t ^ 2) ≤ (1 + 2 / α) * Real.exp (-(α / 2) * t ^ 2) := by
      have hexp : Real.exp ((α / 2) * t ^ 2) * Real.exp (-α * t ^ 2) = Real.exp (-(α / 2) * t ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (1 + t ^ 2) * Real.exp (-α * t ^ 2)
          ≤ ((1 + 2 / α) * Real.exp ((α / 2) * t ^ 2)) * Real.exp (-α * t ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = (1 + 2 / α) * Real.exp (-(α / 2) * t ^ 2) := by rw [mul_assoc, hexp]
    exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans hmul

open MeasureTheory Filter in
private lemma gaussian1d_sq_fourier {α : ℝ} (hα : 0 < α) (w : ℝ) :
    (𝓕 (fun t : ℝ => ((t ^ 2 : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2))) w =
      (((1 / (2 * α) - π ^ 2 * w ^ 2 / α ^ 2) * Real.sqrt (π / α) *
        Real.exp (-π ^ 2 * w ^ 2 / α) : ℝ) : ℂ) := by
  let E : ℝ → ℂ := fun t =>
    Complex.exp (((-2 * π * t * w : ℝ) : ℂ) * Complex.I - (α : ℂ) * (t : ℂ) ^ 2)
  have hE_split (t : ℝ) :
      E t = Complex.exp (((-2 * π * t * w : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2) := by
    simp only [E, sub_eq_add_neg, Complex.exp_add, neg_mul]
  have hE_norm (t : ℝ) : ‖E t‖ = Real.exp (-α * t ^ 2) := by
    rw [hE_split, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hre : (-(α : ℂ) * (t : ℂ) ^ 2) = ((-α * t ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hre, Complex.norm_exp_ofReal]
  have hE_int : Integrable E := by
    refine (integrable_exp_neg_mul_sq hα).mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact (Continuous.cexp (by fun_prop)).aestronglyMeasurable
    · rw [hE_norm]
  have htE_int : Integrable (fun t : ℝ => (t : ℂ) * E t) := by
    refine (integrable_poly_exp_neg_mul_sq hα 1 (by norm_num)).mono' ?_
      (Eventually.of_forall fun t => ?_)
    · exact (Complex.continuous_ofReal.mul (Continuous.cexp (by fun_prop))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hE_norm, pow_one]
  have ht2E_int : Integrable (fun t : ℝ => (t : ℂ) ^ 2 * E t) := by
    refine (integrable_poly_exp_neg_mul_sq hα 2 (by norm_num)).mono' ?_
      (Eventually.of_forall fun t => ?_)
    · exact ((Complex.continuous_ofReal.pow 2).mul (Continuous.cexp (by fun_prop))).aestronglyMeasurable
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hE_norm]
  have hE_deriv (t : ℝ) :
      HasDerivAt E ((((-2 * π * w : ℝ) : ℂ) * Complex.I - 2 * (α : ℂ) * (t : ℂ)) * E t) t := by
    have h1 : HasDerivAt (fun x : ℝ => (((-2 * π * x * w : ℝ) : ℂ) * Complex.I - (α : ℂ) * (x : ℂ) ^ 2))
        ((((-2 * π * w : ℝ) : ℂ) * Complex.I - 2 * (α : ℂ) * (t : ℂ))) t := by
      have hlin : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h_a : HasDerivAt (fun x : ℝ => (((-2 * π * w : ℝ) : ℂ) * Complex.I) * (x : ℂ))
          (((((-2 * π * w : ℝ) : ℂ) * Complex.I)) * 1) t := hlin.const_mul _
      have h_b : HasDerivAt (fun x : ℝ => (α : ℂ) * (x : ℂ) ^ 2)
          ((α : ℂ) * (2 * (t : ℂ) ^ (2 - 1) * 1)) t := (hlin.pow 2).const_mul _
      have hsub := h_a.sub h_b
      convert hsub using 1
      · funext x; change _ = (((-2 * π * w : ℝ) : ℂ) * Complex.I) * (x : ℂ) - (α : ℂ) * (x : ℂ) ^ 2
        push_cast; ring
      · simp; ring
    have hcexp := h1.cexp
    simpa only [E, mul_comm (E t)] using hcexp
  have hE_lim_top : Tendsto E atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hE_norm]
    have hsq : Tendsto (fun t : ℝ => -α * t ^ 2) atTop atBot := by
      have ht2 : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      simpa only [Function.comp_def, neg_mul] using
        tendsto_neg_atTop_atBot.comp (ht2.const_mul_atTop hα)
    exact Real.tendsto_exp_atBot.comp hsq
  have hE_lim_bot : Tendsto E atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hE_norm]
    have hsq : Tendsto (fun t : ℝ => -α * t ^ 2) atBot atBot := by
      have ht2 : Tendsto (fun t : ℝ => t ^ 2) atBot atTop :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop).congr
          fun t => neg_sq t
      simpa only [Function.comp_def, neg_mul] using
        tendsto_neg_atTop_atBot.comp (ht2.const_mul_atTop hα)
    exact Real.tendsto_exp_atBot.comp hsq
  have htE_lim_top : Tendsto (fun t : ℝ => (t : ℂ) * E t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ t : ℝ, ‖(t : ℂ) * E t‖ ≤ (1 + 2 / α) * Real.exp (-(α / 2) * t ^ 2) := fun t => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hE_norm]
      have h1 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
      have hsq : t ^ 2 ≤ (2 / α) * Real.exp ((α / 2) * t ^ 2) := by
        have hle := Real.add_one_le_exp ((α / 2) * t ^ 2)
        calc t ^ 2 = (2 / α) * ((α / 2) * t ^ 2) := by field_simp [hα.ne']
          _ ≤ (2 / α) * Real.exp ((α / 2) * t ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have he1 : 1 ≤ Real.exp ((α / 2) * t ^ 2) := Real.one_le_exp (by positivity)
      have hexp : Real.exp ((α / 2) * t ^ 2) * Real.exp (-α * t ^ 2) = Real.exp (-(α / 2) * t ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc |t| * Real.exp (-α * t ^ 2)
          ≤ ((1 + 2 / α) * Real.exp ((α / 2) * t ^ 2)) * Real.exp (-α * t ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = (1 + 2 / α) * Real.exp (-(α / 2) * t ^ 2) := by rw [mul_assoc, hexp]
    refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
    have hlim : Tendsto (fun t : ℝ => Real.exp (-(α / 2) * t ^ 2)) atTop (𝓝 0) := by
      have ht2 : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      exact Real.tendsto_exp_atBot.comp (by
        simpa only [Function.comp_def, neg_mul] using
          tendsto_neg_atTop_atBot.comp (ht2.const_mul_atTop (by positivity : 0 < α / 2)))
    simpa only [mul_zero] using hlim.const_mul (1 + 2 / α)
  have htE_lim_bot : Tendsto (fun t : ℝ => (t : ℂ) * E t) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ t : ℝ, ‖(t : ℂ) * E t‖ ≤ (1 + 2 / α) * Real.exp (-(α / 2) * t ^ 2) := fun t => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hE_norm]
      have h1 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
      have hsq : t ^ 2 ≤ (2 / α) * Real.exp ((α / 2) * t ^ 2) := by
        have hle := Real.add_one_le_exp ((α / 2) * t ^ 2)
        calc t ^ 2 = (2 / α) * ((α / 2) * t ^ 2) := by field_simp [hα.ne']
          _ ≤ (2 / α) * Real.exp ((α / 2) * t ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have he1 : 1 ≤ Real.exp ((α / 2) * t ^ 2) := Real.one_le_exp (by positivity)
      have hexp : Real.exp ((α / 2) * t ^ 2) * Real.exp (-α * t ^ 2) = Real.exp (-(α / 2) * t ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc |t| * Real.exp (-α * t ^ 2)
          ≤ ((1 + 2 / α) * Real.exp ((α / 2) * t ^ 2)) * Real.exp (-α * t ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = (1 + 2 / α) * Real.exp (-(α / 2) * t ^ 2) := by rw [mul_assoc, hexp]
    refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
    have hlim : Tendsto (fun t : ℝ => Real.exp (-(α / 2) * t ^ 2)) atBot (𝓝 0) := by
      have ht2 : Tendsto (fun t : ℝ => t ^ 2) atBot atTop :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop).congr
          fun t => neg_sq t
      exact Real.tendsto_exp_atBot.comp (by
        simpa only [Function.comp_def, neg_mul] using
          tendsto_neg_atTop_atBot.comp (ht2.const_mul_atTop (by positivity : 0 < α / 2)))
    simpa only [mul_zero] using hlim.const_mul (1 + 2 / α)
  -- First FTC: ∫ E' = 0
  have hftc1 : ∫ t : ℝ, ((((-2 * π * w : ℝ) : ℂ) * Complex.I) * E t -
      (2 * (α : ℂ)) * ((t : ℂ) * E t)) = 0 := by
    have hint1 : Integrable (fun t : ℝ => ((((-2 * π * w : ℝ) : ℂ) * Complex.I) * E t -
        (2 * (α : ℂ)) * ((t : ℂ) * E t))) :=
      (hE_int.const_mul _).sub (htE_int.const_mul _)
    have h0 := integral_of_hasDerivAt_of_tendsto
      (f := E) (f' := fun t => ((((-2 * π * w : ℝ) : ℂ) * Complex.I) * E t -
        (2 * (α : ℂ)) * ((t : ℂ) * E t)))
      (fun t => by convert hE_deriv t using 1; ring) hint1 hE_lim_bot hE_lim_top
    simpa only [sub_self] using h0
  rw [integral_sub (hE_int.const_mul _) (htE_int.const_mul _),
    integral_const_mul, integral_const_mul, sub_eq_zero] at hftc1
  -- Second FTC: ∫ (t * E)' = 0
  have htE_deriv (t : ℝ) :
      HasDerivAt (fun x : ℝ => (x : ℂ) * E x)
        (E t + (((-2 * π * w : ℝ) : ℂ) * Complex.I) * ((t : ℂ) * E t) -
          (2 * (α : ℂ)) * ((t : ℂ) ^ 2 * E t)) t := by
    have hlin : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h1 := hlin.mul (hE_deriv t)
    convert h1 using 1; ring
  have hftc2 : ∫ t : ℝ, (E t + (((-2 * π * w : ℝ) : ℂ) * Complex.I) * ((t : ℂ) * E t) -
      (2 * (α : ℂ)) * ((t : ℂ) ^ 2 * E t)) = 0 := by
    have hint2 : Integrable (fun t : ℝ => (E t + (((-2 * π * w : ℝ) : ℂ) * Complex.I) * ((t : ℂ) * E t)) -
        (2 * (α : ℂ)) * ((t : ℂ) ^ 2 * E t)) :=
      (hE_int.add (htE_int.const_mul _)).sub (ht2E_int.const_mul _)
    have h0 := integral_of_hasDerivAt_of_tendsto htE_deriv hint2 htE_lim_bot htE_lim_top
    simpa only [sub_self] using h0
  rw [integral_sub (f := fun t => E t + (((-2 * π * w : ℝ) : ℂ) * Complex.I) * ((t : ℂ) * E t))
      (g := fun t => (2 * (α : ℂ)) * ((t : ℂ) ^ 2 * E t))
      (hE_int.add (htE_int.const_mul _)) (ht2E_int.const_mul _),
    integral_add hE_int (htE_int.const_mul _), integral_const_mul, integral_const_mul,
    sub_eq_zero] at hftc2
  -- Now solve for ∫ t^2 E t in terms of ∫ E t
  have hI0 : (∫ t : ℝ, E t) = ((Real.sqrt (π / α) * Real.exp (-π ^ 2 * w ^ 2 / α) : ℝ) : ℂ) := by
    have hgf := gaussian1d_fourier hα w
    rw [Real.fourier_eq'] at hgf
    rw [← hgf]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [hE_split, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; ring
  have hI2 : (𝓕 (fun t : ℝ => ((t ^ 2 : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2))) w =
      ∫ t : ℝ, (t : ℂ) ^ 2 * E t := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [hE_split, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    have harg : -2 * π * (w * t) = -2 * π * t * w := by ring
    rw [harg]; push_cast; ring
  rw [hI2]
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have h2αC : (2 * (α : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hαC
  have hI1 : (∫ t : ℝ, (t : ℂ) * E t) =
      (((((-2 * π * w : ℝ) : ℂ) * Complex.I) / (2 * (α : ℂ))) * (∫ t : ℝ, E t)) := by
    rw [div_mul_eq_mul_div, eq_div_iff h2αC, mul_comm]
    exact hftc1.symm
  have hI2_eq : (∫ t : ℝ, (t : ℂ) ^ 2 * E t) =
      ((1 + (((-2 * π * w : ℝ) : ℂ) * Complex.I) ^ 2 / (2 * (α : ℂ))) / (2 * (α : ℂ))) *
        (∫ t : ℝ, E t) := by
    rw [div_mul_eq_mul_div, eq_div_iff h2αC, mul_comm, ← hftc2, hI1]
    ring
  rw [hI2_eq, hI0]
  push_cast
  rw [mul_pow, Complex.I_sq]
  field_simp [hαC]
  ring

private lemma integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha' : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have ht' : Integrable (fun x => ∑ i ∈ t, f i x) μ :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (ha'.add ht').congr (Eventually.of_forall fun x => by
      simp [Finset.sum_insert ha])

private lemma integral_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha' : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have ht' : Integrable (fun x => ∑ i ∈ t, f i x) μ :=
      integrable_finset_sum' t fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha' ht', ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma e4_integrable_prod {f : Fin 4 → ℝ → ℂ} (hf : ∀ k, Integrable (f k)) :
    Integrable (fun x : E4 => ∏ k : Fin 4, f k (x k)) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)
  have hpi : Integrable (fun x : Fin 4 → ℝ => ∏ k : Fin 4, f k (x k)) :=
    Integrable.fintype_prod hf
  exact (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurableEmbedding).mpr hpi

private lemma gaussian4d_fourier {α : ℝ} (hα : 0 < α) (z : E4) :
    (𝓕 (fun x : E4 => Complex.exp (-(α : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)))) z =
      (((π / α) ^ 2 * Real.exp (-π ^ 2 * ‖z‖ ^ 2 / α) : ℝ) : ℂ) := by
  rw [Real.fourier_eq']
  have hfactor : ∀ x : E4,
      Complex.exp (((-2 * π * ⟪x, z⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        Complex.exp (-(α : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) =
      ∏ k : Fin 4,
        (Complex.exp (((-2 * π * (x k * z k) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(α : ℂ) * ((x k : ℂ) ^ 2))) := fun x => by
    rw [smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, star_trivial, Real.norm_eq_abs, sq_abs]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum]
    congr 1
    · congr 1; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    · congr 1; push_cast; rw [Finset.mul_sum]
  simp_rw [hfactor]
  rw [e4_integral_prod (fun k t => Complex.exp (((-2 * π * (t * z k) : ℝ) : ℂ) * Complex.I) *
    Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2))]
  have hterm (k : Fin 4) :
      (∫ t : ℝ, Complex.exp (((-2 * π * (t * z k) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2)) =
      ((Real.sqrt (π / α) * Real.exp (-π ^ 2 * (z k) ^ 2 / α) : ℝ) : ℂ) := by
    have hg := gaussian1d_fourier hα (z k)
    rw [Real.fourier_eq'] at hg
    rw [← hg]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; ring
  simp_rw [hterm, ← Complex.ofReal_prod]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hsqrt4 : Real.sqrt (π / α) ^ 4 = (π / α) ^ 2 := by
    have hnn : 0 ≤ π / α := by positivity
    calc Real.sqrt (π / α) ^ 4 = (Real.sqrt (π / α) ^ 2) ^ 2 := by ring
      _ = (π / α) ^ 2 := by rw [Real.sq_sqrt hnn]
  rw [hsqrt4]
  congr 2
  rw [Finset.mul_sum, Finset.sum_div]

private lemma integrable_1d_cexp {α : ℝ} (hα : 0 < α) (w : ℝ) :
    Integrable (fun t : ℝ =>
      Complex.exp (((-2 * π * (t * w) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2)) := by
  refine (integrable_exp_neg_mul_sq hα).mono' ?_ (Eventually.of_forall fun t => ?_)
  · exact ((Continuous.cexp (by fun_prop)).mul (Continuous.cexp (by fun_prop))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hre : (-(α : ℂ) * (t : ℂ) ^ 2) = ((-α * t ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hre, Complex.norm_exp_ofReal]

private lemma integrable_1d_sq_cexp {α : ℝ} (hα : 0 < α) (w : ℝ) :
    Integrable (fun t : ℝ =>
      ((t ^ 2 : ℝ) : ℂ) *
        (Complex.exp (((-2 * π * (t * w) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2))) := by
  refine (integrable_poly_exp_neg_mul_sq hα 2 (by norm_num)).mono' ?_
    (Eventually.of_forall fun t => ?_)
  · exact ((Complex.continuous_ofReal.comp (by fun_prop)).mul
      ((Continuous.cexp (by fun_prop)).mul (Continuous.cexp (by fun_prop)))).aestronglyMeasurable
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t),
      ← sq_abs, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hre : (-(α : ℂ) * (t : ℂ) ^ 2) = ((-α * t ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hre, Complex.norm_exp_ofReal, sq_abs]

private lemma gaussian4d_norm_sq_fourier_term {α : ℝ} (hα : 0 < α) (z : E4) (j : Fin 4) :
    (∫ x : E4, ∏ k : Fin 4,
      (if k = j then ((x k ^ 2 : ℝ) : ℂ) *
          (Complex.exp (((-2 * π * (x k * z k) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(α : ℂ) * (x k : ℂ) ^ 2))
       else Complex.exp (((-2 * π * (x k * z k) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(α : ℂ) * (x k : ℂ) ^ 2))) =
    (((1 / (2 * α) - π ^ 2 * (z j) ^ 2 / α ^ 2) * (π / α) ^ 2 *
      Real.exp (-π ^ 2 * ‖z‖ ^ 2 / α) : ℝ) : ℂ) := by
  have hg_val (k : Fin 4) :
      (∫ t : ℝ, Complex.exp (((-2 * π * (t * z k) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2)) =
      ((Real.sqrt (π / α) * Real.exp (-π ^ 2 * (z k) ^ 2 / α) : ℝ) : ℂ) := by
    have hg := gaussian1d_fourier hα (z k)
    rw [Real.fourier_eq'] at hg; rw [← hg]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only; rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    have harg : -2 * π * (z k * t) = -2 * π * (t * z k) := by ring
    rw [harg]
  have hh_val (k : Fin 4) :
      (∫ t : ℝ, ((t ^ 2 : ℝ) : ℂ) *
        (Complex.exp (((-2 * π * (t * z k) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2))) =
      (((1 / (2 * α) - π ^ 2 * (z k) ^ 2 / α ^ 2) * Real.sqrt (π / α) *
        Real.exp (-π ^ 2 * (z k) ^ 2 / α) : ℝ) : ℂ) := by
    have hh := gaussian1d_sq_fourier hα (z k)
    rw [Real.fourier_eq'] at hh; rw [← hh]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only; rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    have harg : -2 * π * (z k * t) = -2 * π * (t * z k) := by ring
    rw [harg]; ring
  rw [e4_integral_prod (fun k t =>
    if k = j then ((t ^ 2 : ℝ) : ℂ) *
        (Complex.exp (((-2 * π * (t * z k) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2))
    else Complex.exp (((-2 * π * (t * z k) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2))]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [↓reduceIte, hh_val]
  have herase : ∏ k ∈ Finset.univ.erase j,
      (∫ t : ℝ, if k = j then ((t ^ 2 : ℝ) : ℂ) *
          (Complex.exp (((-2 * π * (t * z k) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2))
        else Complex.exp (((-2 * π * (t * z k) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2)) =
      ∏ k ∈ Finset.univ.erase j, ((Real.sqrt (π / α) * Real.exp (-π ^ 2 * (z k) ^ 2 / α) : ℝ) : ℂ) :=
    Finset.prod_congr rfl fun k hk => by
      simp only [Finset.ne_of_mem_erase hk, ↓reduceIte]
      exact hg_val k
  rw [herase, ← Complex.ofReal_prod, ← Complex.ofReal_mul]
  congr 1
  have hprod_all : (Real.sqrt (π / α) * Real.exp (-π ^ 2 * (z j) ^ 2 / α)) *
      (∏ k ∈ Finset.univ.erase j, Real.sqrt (π / α) * Real.exp (-π ^ 2 * (z k) ^ 2 / α)) =
      (π / α) ^ 2 * Real.exp (-π ^ 2 * ‖z‖ ^ 2 / α) := by
    rw [Finset.mul_prod_erase _ (fun k => Real.sqrt (π / α) * Real.exp (-π ^ 2 * (z k) ^ 2 / α))
      (Finset.mem_univ j), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Real.exp_sum, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hsqrt4 : Real.sqrt (π / α) ^ 4 = (π / α) ^ 2 := by
      calc Real.sqrt (π / α) ^ 4 = (Real.sqrt (π / α) ^ 2) ^ 2 := by ring
        _ = (π / α) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    rw [hsqrt4]; congr 2; rw [Finset.mul_sum, Finset.sum_div]
  calc (1 / (2 * α) - π ^ 2 * z j ^ 2 / α ^ 2) * Real.sqrt (π / α) *
        Real.exp (-π ^ 2 * z j ^ 2 / α) *
        ∏ k ∈ Finset.univ.erase j, Real.sqrt (π / α) * Real.exp (-π ^ 2 * z k ^ 2 / α)
      = (1 / (2 * α) - π ^ 2 * z j ^ 2 / α ^ 2) *
        ((Real.sqrt (π / α) * Real.exp (-π ^ 2 * z j ^ 2 / α)) *
          ∏ k ∈ Finset.univ.erase j, Real.sqrt (π / α) * Real.exp (-π ^ 2 * z k ^ 2 / α)) := by ring
    _ = (1 / (2 * α) - π ^ 2 * z j ^ 2 / α ^ 2) *
        ((π / α) ^ 2 * Real.exp (-π ^ 2 * ‖z‖ ^ 2 / α)) := by rw [hprod_all]
    _ = _ := by ring

private lemma gaussian4d_norm_sq_fourier {α : ℝ} (hα : 0 < α) (z : E4) :
    (𝓕 (fun x : E4 => ((‖x‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)))) z =
      (((2 / α - π ^ 2 * ‖z‖ ^ 2 / α ^ 2) * (π / α) ^ 2 *
        Real.exp (-π ^ 2 * ‖z‖ ^ 2 / α) : ℝ) : ℂ) := by
  rw [Real.fourier_eq']
  have hrewrite : ∀ x : E4,
      Complex.exp (((-2 * π * ⟪x, z⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        (((‖x‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))) =
      ∑ j : Fin 4, ∏ k : Fin 4,
        (if k = j then ((x k ^ 2 : ℝ) : ℂ) *
            (Complex.exp (((-2 * π * (x k * z k) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-(α : ℂ) * (x k : ℂ) ^ 2))
         else Complex.exp (((-2 * π * (x k * z k) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(α : ℂ) * (x k : ℂ) ^ 2)) := fun x => by
    rw [smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, star_trivial, Real.norm_eq_abs, sq_abs]
    have hprod_g : Complex.exp (((-2 * π * ∑ k : Fin 4, z k * x k : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(α : ℂ) * ((∑ k : Fin 4, x k ^ 2 : ℝ) : ℂ)) =
        ∏ k : Fin 4, (Complex.exp (((-2 * π * (x k * z k) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(α : ℂ) * (x k : ℂ) ^ 2)) := by
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum]
      congr 1
      · congr 1; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      · congr 1; push_cast; rw [Finset.mul_sum]
    rw [mul_left_comm, hprod_g, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    rw [← mul_assoc]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by simp only [Finset.ne_of_mem_erase hk, ↓reduceIte]
  simp_rw [hrewrite]
  have hint_j (j : Fin 4) : Integrable (fun x : E4 => ∏ k : Fin 4,
      if k = j then ((x k ^ 2 : ℝ) : ℂ) *
          (Complex.exp (((-2 * π * (x k * z k) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(α : ℂ) * (x k : ℂ) ^ 2))
      else Complex.exp (((-2 * π * (x k * z k) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(α : ℂ) * (x k : ℂ) ^ 2)) :=
    e4_integrable_prod (f := fun k t =>
      if k = j then ((t ^ 2 : ℝ) : ℂ) *
          (Complex.exp (((-2 * π * (t * z k) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2))
      else Complex.exp (((-2 * π * (t * z k) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2))
      (fun k => by split_ifs; exact integrable_1d_sq_cexp hα (z k); exact integrable_1d_cexp hα (z k))
  rw [integral_finset_sum' Finset.univ (fun j _ => hint_j j)]
  simp_rw [gaussian4d_norm_sq_fourier_term hα z, ← Complex.ofReal_sum]
  congr 1
  rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum,
    EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  field_simp [hα.ne']
  ring

private def densityFHat (s : ℝ) (ξ : E4) : ℂ :=
  (((1 - ‖ξ‖ ^ 2 / s ^ 2) * Real.exp (-(3 / s ^ 2) * ‖ξ‖ ^ 2) : ℝ) : ℂ)

private def densityFPhys (s : ℝ) (z : E4) : ℝ :=
  (π * s ^ 2 / 3) ^ 2 * (1 / 3 + π ^ 2 * s ^ 2 * ‖z‖ ^ 2 / 9) *
    Real.exp (-π ^ 2 * s ^ 2 * ‖z‖ ^ 2 / 3)

private lemma densityFHat_integrable {s : ℝ} (hs : 0 < s) : Integrable (densityFHat s) := by
  let α : ℝ := 3 / s ^ 2
  have hα : 0 < α := by positivity
  have hg1 : Integrable (fun x : E4 => Complex.exp (-(α : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))) := by
    have h1 := e4_integrable_prod (f := fun (_ : Fin 4) (t : ℝ) => Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2))
      (fun _ => (integrable_exp_neg_mul_sq hα).mono' (Continuous.cexp (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          have hre : (-(α : ℂ) * (t : ℂ) ^ 2) = ((-α * t ^ 2 : ℝ) : ℂ) := by push_cast; ring
          rw [hre, Complex.norm_exp_ofReal]))
    refine h1.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← Complex.exp_sum, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    congr 1; push_cast; rw [Finset.mul_sum]
  have hg2 : Integrable (fun x : E4 => ((‖x‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))) := by
    have hsum : Integrable (fun x : E4 =>
        ∑ j : Fin 4, ∏ k : Fin 4,
          (if k = j then ((x k ^ 2 : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * (x k : ℂ) ^ 2)
           else Complex.exp (-(α : ℂ) * (x k : ℂ) ^ 2))) := by
      refine integrable_finset_sum' Finset.univ fun j _ =>
        e4_integrable_prod (f := fun k t =>
          if k = j then ((t ^ 2 : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2)
          else Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2)) fun k => ?_
      split_ifs
      · refine (integrable_poly_exp_neg_mul_sq hα 2 (by norm_num)).mono'
          ((Complex.continuous_ofReal.comp (by fun_prop)).mul (Continuous.cexp (by fun_prop))).aestronglyMeasurable
          (Eventually.of_forall fun t => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t), ← sq_abs]
        have hre : (-(α : ℂ) * (t : ℂ) ^ 2) = ((-α * t ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hre, Complex.norm_exp_ofReal, sq_abs]
      · refine (integrable_exp_neg_mul_sq hα).mono' (Continuous.cexp (by fun_prop)).aestronglyMeasurable
          (Eventually.of_forall fun t => ?_)
        have hre : (-(α : ℂ) * (t : ℂ) ^ 2) = ((-α * t ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hre, Complex.norm_exp_ofReal]
    refine hsum.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
    have hprod : Complex.exp (-(α : ℂ) * ((∑ k : Fin 4, x k ^ 2 : ℝ) : ℂ)) =
        ∏ k : Fin 4, Complex.exp (-(α : ℂ) * (x k : ℂ) ^ 2) := by
      rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum]
    rw [hprod, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [↓reduceIte, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
  refine (hg1.sub (hg2.const_mul ((1 / s ^ 2 : ℝ) : ℂ))).congr (Eventually.of_forall fun x => ?_)
  simp only [densityFHat, α, Pi.sub_apply]
  have hexp : Complex.exp (-((3 / s ^ 2 : ℝ) : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) =
      ((Real.exp (-(3 / s ^ 2) * ‖x‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hexp]; push_cast; ring

private lemma densityFHat_fourier {s : ℝ} (hs : 0 < s) (z : E4) :
    (𝓕 (densityFHat s)) z = (densityFPhys s z : ℂ) := by
  let α : ℝ := 3 / s ^ 2
  have hα : 0 < α := by positivity
  have hsplit : densityFHat s =
      (fun x : E4 => Complex.exp (-(α : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))) -
      (fun x : E4 => ((1 / s ^ 2 : ℝ) : ℂ) * (((‖x‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)))) := by
    funext x; simp only [densityFHat, α, Pi.sub_apply]
    have hexp : Complex.exp (-((3 / s ^ 2 : ℝ) : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) =
        ((Real.exp (-(3 / s ^ 2) * ‖x‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp]; push_cast; ring
  have hg1_int : Integrable (fun x : E4 =>
      Complex.exp (((-2 * π * ⟪x, z⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(α : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))) := by
    have h1 := e4_integrable_prod (f := fun (k : Fin 4) (t : ℝ) =>
        Complex.exp (((-2 * π * (t * z k) : ℝ) : ℂ) * Complex.I) * Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2))
      (fun k => integrable_1d_cexp hα (z k))
    refine h1.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, star_trivial, Real.norm_eq_abs, sq_abs]
    simp_rw [← Complex.exp_add]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hg2_int : Integrable (fun x : E4 =>
      Complex.exp (((-2 * π * ⟪x, z⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        (((‖x‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)))) := by
    have hsum : Integrable (fun x : E4 =>
        ∑ j : Fin 4, ∏ k : Fin 4,
          (if k = j then ((x k ^ 2 : ℝ) : ℂ) * (Complex.exp (((-2 * π * (x k * z k) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-(α : ℂ) * (x k : ℂ) ^ 2))
           else Complex.exp (((-2 * π * (x k * z k) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-(α : ℂ) * (x k : ℂ) ^ 2))) := by
      refine integrable_finset_sum' Finset.univ fun j _ =>
        e4_integrable_prod (f := fun k t =>
          if k = j then ((t ^ 2 : ℝ) : ℂ) * (Complex.exp (((-2 * π * (t * z k) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2))
          else Complex.exp (((-2 * π * (t * z k) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2)) fun k => by
          split_ifs
          · exact integrable_1d_sq_cexp hα (z k)
          · exact integrable_1d_cexp hα (z k)
    refine hsum.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, star_trivial, Real.norm_eq_abs, sq_abs]
    have hprod : Complex.exp (((-2 * π * ∑ k : Fin 4, z k * x k : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(α : ℂ) * ((∑ k : Fin 4, x k ^ 2 : ℝ) : ℂ)) =
        ∏ k : Fin 4, (Complex.exp (((-2 * π * (x k * z k) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(α : ℂ) * (x k : ℂ) ^ 2)) := by
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum]
      congr 1
      · congr 1; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      · congr 1; push_cast; rw [Finset.mul_sum]
    rw [mul_left_comm, hprod, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    rw [mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
  rw [hsplit, Real.fourier_eq']
  have hsub : (∫ x : E4, Complex.exp (((-2 * π * ⟪x, z⟫_ℝ : ℝ) : ℂ) * Complex.I) •
      ((Complex.exp (-(α : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))) -
        ((1 / s ^ 2 : ℝ) : ℂ) * (((‖x‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))))) =
      (𝓕 (fun x : E4 => Complex.exp (-(α : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)))) z -
      ((1 / s ^ 2 : ℝ) : ℂ) *
        (𝓕 (fun x : E4 => ((‖x‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)))) z := by
    simp_rw [smul_sub, smul_eq_mul, mul_left_comm (Complex.exp _) ((1 / s ^ 2 : ℝ) : ℂ)]
    rw [integral_sub hg1_int (hg2_int.const_mul _),
      integral_const_mul, Real.fourier_eq', Real.fourier_eq']
    simp only [smul_eq_mul]
  change (∫ x : E4, Complex.exp (((-2 * π * ⟪x, z⟫_ℝ : ℝ) : ℂ) * Complex.I) •
      ((Complex.exp (-(α : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))) -
        ((1 / s ^ 2 : ℝ) : ℂ) * (((‖x‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))))) = _
  rw [hsub, gaussian4d_fourier hα z, gaussian4d_norm_sq_fourier hα z,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  congr 1
  simp only [densityFPhys, α]
  have hs0 : s ≠ 0 := hs.ne'
  have hexp_eq : -π ^ 2 * ‖z‖ ^ 2 / (3 / s ^ 2) = -π ^ 2 * s ^ 2 * ‖z‖ ^ 2 / 3 := by
    field_simp [hs0]
  rw [hexp_eq]
  field_simp [hs0]
  ring

private def radialBumpSchwartz_sec2 (b : ContDiffBump (0 : ℝ)) : 𝓢(E4, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ : E4 => ((b (‖ξ‖ ^ 2) : ℝ) : ℂ))
    (by
      rw [HasCompactSupport]
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) (Real.sqrt b.rOut))
        (isClosed_tsupport _) ?_
      refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
      simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hξ
      have hlt : ‖ξ‖ ^ 2 < b.rOut := by
        by_contra hge; push Not at hge
        exact hξ (b.zero_of_le_dist (by simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg ‖ξ‖)] using hge))
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le hlt.le)
    (Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (Function.hasTemperateGrowth_norm_sq E4).1))

private lemma radialBumpSchwartz_sec2_apply (b : ContDiffBump (0 : ℝ)) (ξ : E4) :
    radialBumpSchwartz_sec2 b ξ = ((b (‖ξ‖ ^ 2) : ℝ) : ℂ) := rfl

private lemma mem_translate_window_sec2 {X : Config} {t : E4} {r : ℝ} {i : X.Site} :
    i ∈ (X.translate t).window r ↔ ‖X.pos i + t‖ < r :=
  Set.Finite.mem_toFinset ((X.translate t).finite r)

private def cubeWindow (Z : Config) (R : ℝ) : Finset Z.Site :=
  (Z.window (2 * max R 0 + 1)).filter fun i => ∀ k : Fin 4, |Z.pos i k| < R

private lemma mem_cubeWindow {Z : Config} {R : ℝ} (hR : 0 < R) {i : Z.Site} :
    i ∈ cubeWindow Z R ↔ ∀ k : Fin 4, |Z.pos i k| < R := by
  simp only [cubeWindow, Finset.mem_filter, Config.window, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    and_iff_right_iff_imp]
  intro hk
  have hsq : ‖Z.pos i‖ ^ 2 < (2 * R) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ k : Fin 4, ‖Z.pos i k‖ ^ 2
        < ∑ _k : Fin 4, R ^ 2 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => by
          rw [Real.norm_eq_abs]
          exact pow_lt_pow_left₀ (hk k) (abs_nonneg _) (by norm_num)
      _ = (2 * R) ^ 2 := by simp; ring
  have hlt : ‖Z.pos i‖ < 2 * R := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hmax : max R 0 = R := max_eq_left hR.le
  linarith

private lemma window_card_le_of_tb {Z : Config} {N : ℕ}
    (hN : ∀ t : E4, ((Z.translate t).window 1).card ≤ N) (t : E4) (j : ℕ) :
    (((Z.translate t).window j).card : ℝ) ≤ (6 ^ 4 * ((N : ℝ) + 1)) * (1 + (j : ℝ)) ^ 4 := by
  let bins : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(3 * (j : ℤ))) (3 * (j : ℤ))
  let W : (Fin 4 → ℤ) → Finset Z.Site :=
    fun z => (Z.translate (t - (1 / 3 : ℝ) • intVec z)).window 1
  have hbins : bins.card = (6 * j + 1) ^ 4 := by
    unfold bins; rw [Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; omega
  have hcover : (Z.translate t).window j ⊆ bins.biUnion W := by
    intro a ha
    have ha' : ‖Z.pos a + t‖ < (j : ℝ) := mem_translate_window_sec2.mp ha
    let z : Fin 4 → ℤ := fun k => ⌊3 * (Z.pos a + t) k⌋
    have hz : z ∈ bins := by
      simp only [bins, Fintype.mem_piFinset, Finset.mem_Icc]
      intro k
      have hcoord : |(Z.pos a + t) k| ≤ ‖Z.pos a + t‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z.pos a + t) k
      obtain ⟨hlo, hhi⟩ := abs_lt.mp (hcoord.trans_lt ha')
      exact ⟨Int.le_floor.mpr (by push_cast; linarith),
        le_of_lt (Int.floor_lt.mpr (by push_cast; linarith))⟩
    have hdist : ‖Z.pos a + (t - (1 / 3 : ℝ) • intVec z)‖ < 1 := by
      have hsq : ‖Z.pos a + (t - (1 / 3 : ℝ) • intVec z)‖ ^ 2 ≤ 4 / 9 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ k : Fin 4, ‖(Z.pos a + (t - (1 / 3 : ℝ) • intVec z)) k‖ ^ 2
            ≤ ∑ _k : Fin 4, (1 / 3 : ℝ) ^ 2 := Finset.sum_le_sum fun k _ => by
              rw [Real.norm_eq_abs, sq_abs]
              have h0 : 0 ≤ 3 * (Z.pos a + t) k - (z k : ℝ) := sub_nonneg.mpr (Int.floor_le _)
              have h1 : 3 * (Z.pos a + t) k - (z k : ℝ) ≤ 1 := by
                linarith [Int.lt_floor_add_one (3 * (Z.pos a + t) k)]
              have hval : (Z.pos a + (t - (1 / 3 : ℝ) • intVec z)) k =
                  (3 * (Z.pos a + t) k - (z k : ℝ)) / 3 := by
                simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, intVec]
                ring
              rw [hval]; nlinarith
          _ = 4 / 9 := by simp; norm_num
      nlinarith [norm_nonneg (Z.pos a + (t - (1 / 3 : ℝ) • intVec z))]
    exact Finset.mem_biUnion.mpr ⟨z, hz, mem_translate_window_sec2.mpr hdist⟩
  have hcount : ((Z.translate t).window j).card ≤ ∑ z ∈ bins, (W z).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hbins_le : (bins.card : ℝ) ≤ (6 * (1 + (j : ℝ))) ^ 4 := by
    rw [hbins]; push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith) 4
  calc (((Z.translate t).window j).card : ℝ)
      ≤ ∑ z ∈ bins, ((W z).card : ℝ) := by rw [← Nat.cast_sum]; exact_mod_cast hcount
    _ ≤ ∑ _z ∈ bins, ((N : ℝ) + 1) := Finset.sum_le_sum fun z _ => by
        exact_mod_cast (hN (t - (1 / 3 : ℝ) • intVec z)).trans (Nat.le_succ N)
    _ = (bins.card : ℝ) * ((N : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (6 * (1 + (j : ℝ))) ^ 4 * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_right hbins_le (by positivity)
    _ = (6 ^ 4 * ((N : ℝ) + 1)) * (1 + (j : ℝ)) ^ 4 := by ring

open MeasureTheory Filter in
private lemma schwartz_tail_bound_of_tb {Z : Config} (hTB : Z.TranslationBounded)
    (f : 𝓢(E4, ℂ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : E4) (L : ℕ),
      Summable (fun i : Z.Site => ‖f (Z.pos i + t)‖) ∧
      (∑' i : Z.Site, if (L : ℝ) ≤ ‖Z.pos i + t‖ then ‖f (Z.pos i + t)‖ else 0) ≤
        M / (1 + (L : ℝ)) := by
  obtain ⟨N, hN⟩ := hTB
  let C : ℝ := 6 ^ 4 * ((N : ℝ) + 1)
  have hC : 0 < C := by positivity
  let B : ℝ := (2 : ℝ) ^ 7 *
    ((Finset.Iic (7, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  have hdec (x : E4) : (1 + ‖x‖) ^ 7 * ‖f x‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (7, 0)) (k := 7) (n := 0)
        le_rfl le_rfl f x)
  have hB : 0 ≤ B := le_trans (by positivity) (hdec 0)
  have hsq : Summable (fun j : ℕ => (1 : ℝ) / (1 + (j : ℝ)) ^ 2) := by
    have hs : Summable (fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2) := by
      simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    exact ((summable_nat_add_iff 1 (f := fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2)).mpr hs).congr fun j => by
      simp only [Nat.cast_add, Nat.cast_one, add_comm]
  let M : ℝ := (C * 16 * B) * (∑' j : ℕ, (1 : ℝ) / (1 + (j : ℝ)) ^ 2)
  have hM : 0 ≤ M := mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  refine ⟨M, hM, fun t L => ?_⟩
  have hfin : ∀ (L' : ℕ) (s : Finset Z.Site),
      (∑ i ∈ s, if (L' : ℝ) ≤ ‖Z.pos i + t‖ then ‖f (Z.pos i + t)‖ else 0) ≤
        M / (1 + (L' : ℝ)) := by
    intro L' s
    let k : Z.Site → ℕ := fun i => ⌊‖Z.pos i + t‖⌋₊
    rw [← Finset.sum_fiberwise_of_maps_to (g := k) (fun i hi => Finset.mem_image_of_mem k hi)]
    let q : ℕ → ℝ := fun j => ((C * 16 * B) / (1 + (L' : ℝ))) * (1 / (1 + (j : ℝ)) ^ 2)
    have hq : Summable q := hsq.mul_left _
    have htsum_q : (∑' j : ℕ, q j) = M / (1 + (L' : ℝ)) := by
      simp only [q, M, tsum_mul_left]; ring
    rw [← htsum_q]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_)
      (hq.sum_le_tsum (s.image k) fun j _ => by unfold q; positivity)
    let sf := s.filter (fun i => k i = j)
    by_cases hjL : j < L'
    · have hzero : ∀ i ∈ sf, ¬ ((L' : ℝ) ≤ ‖Z.pos i + t‖) := fun i hi hge => by
        have hlt : ‖Z.pos i + t‖ < ((j + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one, ← (Finset.mem_filter.mp hi).2]
          exact Nat.lt_floor_add_one ‖Z.pos i + t‖
        have hle : ((j + 1 : ℕ) : ℝ) ≤ (L' : ℝ) := by exact_mod_cast hjL
        linarith
      have h0 : (∑ i ∈ sf, if (L' : ℝ) ≤ ‖Z.pos i + t‖ then ‖f (Z.pos i + t)‖ else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => ite_eq_right_iff.mpr fun h => (hzero i hi h).elim
      rw [h0]; unfold q; positivity
    · have hjge : (L' : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_of_not_gt hjL
      have hsub : sf ⊆ (Z.translate t).window ((j + 1 : ℕ) : ℝ) := fun i hi => by
        refine mem_translate_window_sec2.mpr ?_
        rw [Nat.cast_add, Nat.cast_one, ← (Finset.mem_filter.mp hi).2]
        exact Nat.lt_floor_add_one ‖Z.pos i + t‖
      have hcard : (sf.card : ℝ) ≤ C * 16 * (1 + (j : ℝ)) ^ 4 := by
        have h1 : (sf.card : ℝ) ≤ (((Z.translate t).window ((j + 1 : ℕ) : ℝ)).card : ℝ) :=
          by exact_mod_cast Finset.card_le_card hsub
        have h2 := window_card_le_of_tb hN t (j + 1)
        refine (h1.trans h2).trans ?_
        push_cast
        have hpow : (1 + ((j : ℝ) + 1)) ^ 4 ≤ (2 * (1 + (j : ℝ))) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 4
        rw [mul_pow] at hpow
        have : (2 : ℝ) ^ 4 = 16 := by norm_num
        nlinarith [hC]
      calc (∑ i ∈ sf, if (L' : ℝ) ≤ ‖Z.pos i + t‖ then ‖f (Z.pos i + t)‖ else 0)
          ≤ ∑ i ∈ sf, ‖f (Z.pos i + t)‖ := Finset.sum_le_sum fun i _ => by
            split_ifs <;> [exact le_rfl; exact norm_nonneg _]
        _ ≤ ∑ _i ∈ sf, B / (1 + (j : ℝ)) ^ 7 := Finset.sum_le_sum fun i hi => by
            have hj : (j : ℝ) ≤ ‖Z.pos i + t‖ := by
              rw [← (Finset.mem_filter.mp hi).2]; exact Nat.floor_le (norm_nonneg _)
            have hp : (1 + (j : ℝ)) ^ 7 ≤ (1 + ‖Z.pos i + t‖) ^ 7 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 7
            rw [le_div_iff₀ (by positivity), mul_comm]
            exact le_trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (hdec _)
        _ = (sf.card : ℝ) * (B / (1 + (j : ℝ)) ^ 7) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C * 16 * (1 + (j : ℝ)) ^ 4) * (B / (1 + (j : ℝ)) ^ 7) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (C * 16 * B) / (1 + (j : ℝ)) ^ 3 := by
            have hp : (0 : ℝ) < 1 + (j : ℝ) := by positivity
            field_simp [hp.ne']
        _ ≤ ((C * 16 * B) / (1 + (L' : ℝ))) * (1 / (1 + (j : ℝ)) ^ 2) := by
            have hL1 : (0 : ℝ) < 1 + (L' : ℝ) := by positivity
            have hj1 : (0 : ℝ) < 1 + (j : ℝ) := by positivity
            have hle : 1 + (L' : ℝ) ≤ 1 + (j : ℝ) := by linarith
            rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have : (1 + (L' : ℝ)) * (1 + (j : ℝ)) ^ 2 ≤ (1 + (j : ℝ)) ^ 3 := by nlinarith
            nlinarith [mul_nonneg (by positivity : 0 ≤ C * 16) hB]
  have hsum_all : Summable (fun i : Z.Site => ‖f (Z.pos i + t)‖) := by
    refine summable_of_sum_le (fun _ => norm_nonneg _) (c := M / (1 + (0 : ℕ))) fun s => ?_
    simpa only [Nat.cast_zero, norm_nonneg, ↓reduceIte] using hfin 0 s
  have hsum_tail : Summable (fun i : Z.Site => if (L : ℝ) ≤ ‖Z.pos i + t‖ then ‖f (Z.pos i + t)‖ else 0) :=
    summable_of_sum_le (fun i => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
      (c := M / (1 + (L : ℝ))) (hfin L)
  exact ⟨hsum_all, hsum_tail.tsum_le_of_sum_le (hfin L)⟩

private lemma cube_boundary_card_le {Z : Config} {N : ℕ}
    (hN : ∀ t : E4, ((Z.translate t).window 1).card ≤ N) (L R : ℕ) (hLR : L < R) :
    ((cubeWindow Z R \ cubeWindow Z ((R - L : ℕ) : ℝ)).card : ℝ) ≤
      (8 * 3 * 6 ^ 3 * ((N : ℝ) + 1)) * ((L : ℝ) + 1) * ((R : ℝ) + 1) ^ 3 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hLR)
  have hRL_pos : (0 : ℝ) < ((R - L : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hLR)
  let box : Fin 4 → Bool → Finset (Fin 4 → ℤ) := fun k₀ pos =>
    Fintype.piFinset fun k : Fin 4 =>
      if k = k₀ then
        if pos then Finset.Icc (3 * ((R - L : ℕ) : ℤ) - 1) (3 * (R : ℤ))
        else Finset.Icc (-(3 * (R : ℤ))) (-(3 * ((R - L : ℕ) : ℤ)))
      else Finset.Icc (-(3 * (R : ℤ))) (3 * (R : ℤ))
  let allBins : Finset (Fin 4 → ℤ) :=
    Finset.univ.biUnion fun k₀ : Fin 4 => (box k₀ true) ∪ (box k₀ false)
  let W : (Fin 4 → ℤ) → Finset Z.Site := fun z => (Z.translate (-((1 / 3 : ℝ) • intVec z))).window 1
  have hcover : cubeWindow Z R \ cubeWindow Z ((R - L : ℕ) : ℝ) ⊆ allBins.biUnion W := by
    intro a ha
    rw [Finset.mem_sdiff, mem_cubeWindow hR_pos, mem_cubeWindow hRL_pos] at ha
    obtain ⟨h_in, h_out⟩ := ha
    push Not at h_out
    obtain ⟨k₀, hk₀⟩ := h_out
    let z : Fin 4 → ℤ := fun k => ⌊3 * Z.pos a k⌋
    have hz_all : ∀ k : Fin 4, -(3 * (R : ℤ)) ≤ z k ∧ z k ≤ 3 * (R : ℤ) := fun k => by
      obtain ⟨hlo, hhi⟩ := abs_lt.mp (h_in k)
      exact ⟨Int.le_floor.mpr (by push_cast; linarith),
        le_of_lt (Int.floor_lt.mpr (by push_cast; linarith))⟩
    have hz_mem : z ∈ allBins := by
      refine Finset.mem_biUnion.mpr ⟨k₀, Finset.mem_univ _, ?_⟩
      rcases le_or_gt 0 (Z.pos a k₀) with hnn | hneg
      · refine Finset.mem_union_left _ ?_
        simp only [box, Fintype.mem_piFinset]
        intro k
        by_cases hk : k = k₀
        · subst hk; simp only [↓reduceIte, Finset.mem_Icc]
          rw [abs_of_nonneg hnn] at hk₀
          exact ⟨Int.le_floor.mpr (by push_cast; linarith), (hz_all k).2⟩
        · simp only [hk, ↓reduceIte, Finset.mem_Icc]; exact hz_all k
      · refine Finset.mem_union_right _ ?_
        simp only [box, Fintype.mem_piFinset]
        intro k
        by_cases hk : k = k₀
        · subst hk; simp only [↓reduceIte, Bool.false_eq_true, Finset.mem_Icc]
          rw [abs_of_neg hneg] at hk₀
          exact ⟨(hz_all k).1, Int.floor_le_iff.mpr (by push_cast; linarith)⟩
        · simp only [hk, ↓reduceIte, Finset.mem_Icc]; exact hz_all k
    have hdist : ‖Z.pos a + -((1 / 3 : ℝ) • intVec z)‖ < 1 := by
      have hsq : ‖Z.pos a + -((1 / 3 : ℝ) • intVec z)‖ ^ 2 ≤ 4 / 9 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ k : Fin 4, ‖(Z.pos a + -((1 / 3 : ℝ) • intVec z)) k‖ ^ 2
            ≤ ∑ _k : Fin 4, (1 / 3 : ℝ) ^ 2 := Finset.sum_le_sum fun k _ => by
              rw [Real.norm_eq_abs, sq_abs]
              have h0 : 0 ≤ 3 * Z.pos a k - (z k : ℝ) := sub_nonneg.mpr (Int.floor_le _)
              have h1 : 3 * Z.pos a k - (z k : ℝ) ≤ 1 := by
                linarith [Int.lt_floor_add_one (3 * Z.pos a k)]
              have hval : (Z.pos a + -((1 / 3 : ℝ) • intVec z)) k =
                  (3 * Z.pos a k - (z k : ℝ)) / 3 := by
                simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, intVec]
                ring
              rw [hval]; nlinarith
          _ = 4 / 9 := by simp; norm_num
      nlinarith [norm_nonneg (Z.pos a + -((1 / 3 : ℝ) • intVec z))]
    exact Finset.mem_biUnion.mpr ⟨z, hz_mem, mem_translate_window_sec2.mpr hdist⟩
  have hbox_card (k₀ : Fin 4) (pos : Bool) : (box k₀ pos).card ≤ (3 * L + 2) * (6 * R + 1) ^ 3 := by
    unfold box; rw [Fintype.card_piFinset]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
    have hk0 : (if k₀ = k₀ then
        if pos then Finset.Icc (3 * ((R - L : ℕ) : ℤ) - 1) (3 * (R : ℤ))
        else Finset.Icc (-(3 * (R : ℤ))) (-(3 * ((R - L : ℕ) : ℤ)))
      else Finset.Icc (-(3 * (R : ℤ))) (3 * (R : ℤ))).card ≤ 3 * L + 2 := by
      cases pos <;> simp only [↓reduceIte, Bool.false_eq_true, Int.card_Icc] <;> omega
    have hrest : (∏ k ∈ Finset.univ.erase k₀,
        (if k = k₀ then
          if pos then Finset.Icc (3 * ((R - L : ℕ) : ℤ) - 1) (3 * (R : ℤ))
          else Finset.Icc (-(3 * (R : ℤ))) (-(3 * ((R - L : ℕ) : ℤ)))
        else Finset.Icc (-(3 * (R : ℤ))) (3 * (R : ℤ))).card) = (6 * R + 1) ^ 3 := by
      have h1 : ∀ k ∈ Finset.univ.erase k₀,
          (if k = k₀ then
            if pos then Finset.Icc (3 * ((R - L : ℕ) : ℤ) - 1) (3 * (R : ℤ))
            else Finset.Icc (-(3 * (R : ℤ))) (-(3 * ((R - L : ℕ) : ℤ)))
          else Finset.Icc (-(3 * (R : ℤ))) (3 * (R : ℤ))).card = 6 * R + 1 := fun k hk => by
        simp only [Finset.ne_of_mem_erase hk, ↓reduceIte, Int.card_Icc]; omega
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k₀),
        Finset.card_univ, Fintype.card_fin]
    rw [hrest]
    exact Nat.mul_le_mul_right _ hk0
  have hall_card : allBins.card ≤ 8 * (3 * L + 2) * (6 * R + 1) ^ 3 := by
    unfold allBins
    calc (Finset.univ.biUnion fun k₀ : Fin 4 => box k₀ true ∪ box k₀ false).card
        ≤ ∑ k₀ : Fin 4, (box k₀ true ∪ box k₀ false).card := Finset.card_biUnion_le
      _ ≤ ∑ k₀ : Fin 4, ((box k₀ true).card + (box k₀ false).card) :=
          Finset.sum_le_sum fun k₀ _ => Finset.card_union_le _ _
      _ ≤ ∑ _k₀ : Fin 4, (2 * ((3 * L + 2) * (6 * R + 1) ^ 3)) :=
          Finset.sum_le_sum fun k₀ _ => by linarith [hbox_card k₀ true, hbox_card k₀ false]
      _ = 8 * (3 * L + 2) * (6 * R + 1) ^ 3 := by simp; ring
  have hcount : (cubeWindow Z R \ cubeWindow Z ((R - L : ℕ) : ℝ)).card ≤
      ∑ z ∈ allBins, (W z).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hall_le : (allBins.card : ℝ) ≤ 8 * 3 * 6 ^ 3 * ((L : ℝ) + 1) * ((R : ℝ) + 1) ^ 3 := by
    have h1 : (allBins.card : ℝ) ≤ (8 * (3 * (L : ℝ) + 2) * (6 * (R : ℝ) + 1) ^ 3) := by
      exact_mod_cast hall_card
    have h2 : 3 * (L : ℝ) + 2 ≤ 3 * ((L : ℝ) + 1) := by linarith
    have h3 : (6 * (R : ℝ) + 1) ^ 3 ≤ (6 * ((R : ℝ) + 1)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    rw [mul_pow] at h3
    calc (allBins.card : ℝ)
        ≤ 8 * (3 * (L : ℝ) + 2) * (6 * (R : ℝ) + 1) ^ 3 := h1
      _ ≤ 8 * (3 * ((L : ℝ) + 1)) * (6 ^ 3 * ((R : ℝ) + 1) ^ 3) := by
          gcongr
      _ = 8 * 3 * 6 ^ 3 * ((L : ℝ) + 1) * ((R : ℝ) + 1) ^ 3 := by ring
  calc ((cubeWindow Z R \ cubeWindow Z ((R - L : ℕ) : ℝ)).card : ℝ)
      ≤ ∑ z ∈ allBins, ((W z).card : ℝ) := by rw [← Nat.cast_sum]; exact_mod_cast hcount
    _ ≤ ∑ _z ∈ allBins, ((N : ℝ) + 1) := Finset.sum_le_sum fun z _ => by
        exact_mod_cast (hN (-((1 / 3 : ℝ) • intVec z))).trans (Nat.le_succ N)
    _ = (allBins.card : ℝ) * ((N : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (8 * 3 * 6 ^ 3 * ((L : ℝ) + 1) * ((R : ℝ) + 1) ^ 3) * ((N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hall_le (by positivity)
    _ = (8 * 3 * 6 ^ 3 * ((N : ℝ) + 1)) * ((L : ℝ) + 1) * ((R : ℝ) + 1) ^ 3 := by ring

open MeasureTheory Filter in
private lemma cube_card_lower_of_gap {Z : Config} {σ : ℝ} (hσ : 0 < σ)
    (hTB : Z.TranslationBounded) (hGap : ScaledUnitGap Z σ) :
    ∃ (c : ℝ) (R₀ : ℕ), 0 < c ∧ ∀ R : ℕ, R₀ ≤ R →
      c * (R : ℝ) ^ 4 ≤ ((cubeWindow Z R).card : ℝ) := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := (1 / 4 : ℝ) ^ 2
      rOut := (1 / 2 : ℝ) ^ 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let φ : 𝓢(E4, ℂ) := radialBumpSchwartz_sec2 b
  have hφ_supp : tsupport φ ⊆ Metric.closedBall (0 : E4) (1 / 2) := by
    refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
    simp only [φ, Function.mem_support, ne_eq, radialBumpSchwartz_sec2_apply,
      Complex.ofReal_eq_zero] at hξ
    have hlt : ‖ξ‖ ^ 2 < b.rOut := by
      by_contra hge; push Not at hge
      exact hξ (b.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖ξ‖)]; exact hge))
    simp only [Metric.mem_closedBall, dist_zero_right]
    have : ‖ξ‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := hlt.le
    nlinarith [norm_nonneg ξ]
  have hφ_compact : HasCompactSupport φ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) (1 / 2))
      (isClosed_tsupport _) hφ_supp
  have hφ_ball : tsupport φ ⊆ Metric.ball (0 : E4) 1 :=
    hφ_supp.trans (Metric.closedBall_subset_ball (by norm_num))
  have hφ_zero : φ 0 = 1 := by
    have h1 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    rw [show φ 0 = ((b (‖(0 : E4)‖ ^ 2) : ℝ) : ℂ) from radialBumpSchwartz_sec2_apply b 0]
    simp [h1]
  obtain ⟨Mφ, hMφ_nn, hMφ⟩ := schwartz_tail_bound_of_tb hTB (𝓕 φ)
  let Iφ : ℝ := ∫ y : E4, ‖(𝓕 φ) y‖
  have hIφ_nn : 0 ≤ Iφ := integral_nonneg fun _ => norm_nonneg _
  have hIφ_int : Integrable (fun y : E4 => ‖(𝓕 φ) y‖) := ((𝓕 φ).integrable (μ := volume)).norm
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (2 * (2 * Mφ / σ) + 4)
  refine ⟨(σ / 2) / (Iφ + 1), max R₀ 2, by positivity, fun R hR => ?_⟩
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    have : 2 ≤ R := (le_max_right R₀ 2).trans hR
    exact_mod_cast (by omega : 0 < R)
  have htail_small : Mφ / (1 + ((R / 2 : ℕ) : ℝ)) ≤ σ / 2 := by
    have hRge : (R₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast (le_max_left R₀ 2).trans hR
    have hdiv : (R : ℝ) / 2 - 1 ≤ ((R / 2 : ℕ) : ℝ) := by
      have : 2 * (R / 2) + 1 ≥ R := by omega
      have hR2 : (R : ℝ) ≤ 2 * ((R / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hden : 2 * Mφ / σ < 1 + ((R / 2 : ℕ) : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)]
    have : Mφ = (σ / 2) * (2 * Mφ / σ) := by field_simp [hσ.ne']
    nlinarith
  let Q : Set E4 := {x : E4 | ∀ k : Fin 4, x k ∈ Set.Ioo (-(R : ℝ) / 2) ((R : ℝ) / 2)}
  have hQ_meas : MeasurableSet Q := by
    have heq : Q = (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin 4 => Set.Ioo (-(R : ℝ) / 2) ((R : ℝ) / 2)) := by
      ext x; simp [Q, Set.mem_pi]
    rw [heq]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).preimage
      (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurable
  have hQ_vol : volume.real Q = (R : ℝ) ^ 4 := by
    have heq : Q = (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin 4 => Set.Ioo (-(R : ℝ) / 2) ((R : ℝ) / 2)) := by
      ext x; simp [Q, Set.mem_pi]
    rw [Measure.real, heq,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).measure_preimage
        (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet]
    change (Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ))
      (Set.univ.pi fun _ : Fin 4 => Set.Ioo (-(R : ℝ) / 2) ((R : ℝ) / 2))).toReal = (R : ℝ) ^ 4
    rw [Measure.pi_pi]
    simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsub : (R : ℝ) / 2 - -(R : ℝ) / 2 = (R : ℝ) := by ring
    rw [hsub, ← ENNReal.ofReal_pow hR_pos.le, ENNReal.toReal_ofReal (by positivity)]
  have hpt : ∀ x ∈ Q, σ / 2 ≤ ∑ i ∈ cubeWindow Z R, ‖(𝓕 φ) (Z.pos i - x)‖ := by
    intro x hx
    have hgap_x := (scaledUnitGap_translate hGap (-x)) φ hφ_compact hφ_ball
    rw [hφ_zero, mul_one] at hgap_x
    have htsum_eq : (∑' i : Z.Site, (𝓕 φ) (Z.pos i + -x)) = (σ : ℂ) := hgap_x.tsum_eq
    obtain ⟨hsum_norm, htail_le⟩ := hMφ (-x) (R / 2)
    have hsum_c : Summable (fun i : Z.Site => (𝓕 φ) (Z.pos i + -x)) := Summable.of_norm hsum_norm
    have hsplit_s : (σ : ℂ) = (∑ i ∈ cubeWindow Z R, (𝓕 φ) (Z.pos i + -x)) +
        ∑' i : Z.Site, (if i ∉ cubeWindow Z R then (𝓕 φ) (Z.pos i + -x) else 0) := by
      rw [← htsum_eq]
      have h1 : ∀ i : Z.Site, (𝓕 φ) (Z.pos i + -x) =
          (if i ∈ cubeWindow Z R then (𝓕 φ) (Z.pos i + -x) else 0) +
          (if i ∉ cubeWindow Z R then (𝓕 φ) (Z.pos i + -x) else 0) := fun i => by
        by_cases hi : i ∈ cubeWindow Z R <;> simp [hi]
      have hs1 : Summable (fun i : Z.Site => if i ∈ cubeWindow Z R then (𝓕 φ) (Z.pos i + -x) else 0) :=
        summable_of_ne_finset_zero (s := cubeWindow Z R) fun i hi => by simp [hi]
      have hs2 : Summable (fun i : Z.Site => if i ∉ cubeWindow Z R then (𝓕 φ) (Z.pos i + -x) else 0) := by
        refine Summable.of_norm (hsum_norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_)
        by_cases hi : i ∉ cubeWindow Z R <;> simp [hi, norm_nonneg]
      conv_lhs => arg 1; ext i; rw [h1 i]
      rw [hs1.tsum_add hs2]
      congr 1
      rw [tsum_eq_sum (s := cubeWindow Z R) fun i hi => by simp [hi]]
      exact Finset.sum_congr rfl fun i hi => by simp [hi]
    have hnorm_le : σ ≤ (∑ i ∈ cubeWindow Z R, ‖(𝓕 φ) (Z.pos i + -x)‖) +
        ∑' i : Z.Site, (if i ∉ cubeWindow Z R then ‖(𝓕 φ) (Z.pos i + -x)‖ else 0) := by
      have hσnorm : σ = ‖(σ : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hσ.le]
      rw [hσnorm, hsplit_s]
      refine (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) ?_)
      have hs_t : Summable (fun i : Z.Site => ‖if i ∉ cubeWindow Z R then (𝓕 φ) (Z.pos i + -x) else 0‖) := by
        refine hsum_norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
        by_cases hi : i ∉ cubeWindow Z R <;> simp [hi, norm_nonneg]
      refine (norm_tsum_le_tsum_norm hs_t).trans (le_of_eq ?_)
      refine tsum_congr fun i => by by_cases hi : i ∉ cubeWindow Z R <;> simp [hi]
    have htail_out : (∑' i : Z.Site, if i ∉ cubeWindow Z R then ‖(𝓕 φ) (Z.pos i + -x)‖ else 0) ≤
        Mφ / (1 + ((R / 2 : ℕ) : ℝ)) := by
      refine le_trans ?_ htail_le
      have hsA : Summable (fun i : Z.Site => if i ∉ cubeWindow Z R then ‖(𝓕 φ) (Z.pos i + -x)‖ else 0) :=
        hsum_norm.of_nonneg_of_le
          (fun i => by by_cases hi : i ∉ cubeWindow Z R <;> simp [hi, norm_nonneg])
          (fun i => by by_cases hi : i ∉ cubeWindow Z R <;> simp [hi, norm_nonneg])
      have hsB : Summable (fun i : Z.Site =>
          if ((R / 2 : ℕ) : ℝ) ≤ ‖Z.pos i + -x‖ then ‖(𝓕 φ) (Z.pos i + -x)‖ else 0) :=
        hsum_norm.of_nonneg_of_le
          (fun i => by by_cases hi : ((R / 2 : ℕ) : ℝ) ≤ ‖Z.pos i + -x‖ <;> simp [hi, norm_nonneg])
          (fun i => by by_cases hi : ((R / 2 : ℕ) : ℝ) ≤ ‖Z.pos i + -x‖ <;> simp [hi, norm_nonneg])
      refine hsA.tsum_le_tsum (fun i => ?_) hsB
      by_cases hi : i ∈ cubeWindow Z R
      · simp only [hi, not_true_eq_false, ↓reduceIte]; split_ifs <;> [exact norm_nonneg _; exact le_rfl]
      · simp only [hi, not_false_eq_true, ↓reduceIte]
        rw [mem_cubeWindow hR_pos] at hi
        push Not at hi
        obtain ⟨k, hk⟩ := hi
        have hxk : |x k| < (R : ℝ) / 2 := abs_lt.mpr (by simpa [neg_div] using hx k)
        have hdiff : (R : ℝ) / 2 ≤ |(Z.pos i + -x) k| := by
          have htri : |Z.pos i k| ≤ |Z.pos i k - x k| + |x k| := by
            simpa only [sub_add_cancel] using abs_add_le (Z.pos i k - x k) (x k)
          have hval : (Z.pos i + -x) k = Z.pos i k - x k := by simp [sub_eq_add_neg]
          rw [hval]; linarith
        have hnorm : (R : ℝ) / 2 ≤ ‖Z.pos i + -x‖ :=
          hdiff.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z.pos i + -x) k)
        have hdiv_le : ((R / 2 : ℕ) : ℝ) ≤ (R : ℝ) / 2 := by
          have : 2 * (R / 2) ≤ R := Nat.mul_div_le R 2
          have : 2 * ((R / 2 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast this
          linarith
        simp only [hdiv_le.trans hnorm, ↓reduceIte, le_rfl]
    have hsum_eq_sub : (∑ i ∈ cubeWindow Z R, ‖(𝓕 φ) (Z.pos i + -x)‖) =
        ∑ i ∈ cubeWindow Z R, ‖(𝓕 φ) (Z.pos i - x)‖ :=
      Finset.sum_congr rfl fun i _ => by rw [sub_eq_add_neg]
    rw [hsum_eq_sub] at hnorm_le
    linarith
  have hQ_fin : volume Q < ⊤ := by
    have heq : Q = (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin 4 => Set.Ioo (-(R : ℝ) / 2) ((R : ℝ) / 2)) := by
      ext x; simp [Q, Set.mem_pi]
    rw [heq, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet]
    change Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ))
      (Set.univ.pi fun _ : Fin 4 => Set.Ioo (-(R : ℝ) / 2) ((R : ℝ) / 2)) < ⊤
    rw [Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => by simp
  have hint_Q : IntegrableOn (fun x : E4 => ∑ i ∈ cubeWindow Z R, ‖(𝓕 φ) (Z.pos i - x)‖) Q :=
    integrable_finset_sum' _ fun i _ => (hIφ_int.comp_sub_left (Z.pos i)).integrableOn
  have hLHS : (σ / 2) * (R : ℝ) ^ 4 ≤ ∫ x in Q, ∑ i ∈ cubeWindow Z R, ‖(𝓕 φ) (Z.pos i - x)‖ := by
    have hconst : (∫ _x in Q, (σ / 2 : ℝ)) = (σ / 2) * (R : ℝ) ^ 4 := by
      rw [setIntegral_const, smul_eq_mul, hQ_vol, mul_comm]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const hQ_fin.ne) hint_Q hQ_meas hpt
  have hRHS : (∫ x in Q, ∑ i ∈ cubeWindow Z R, ‖(𝓕 φ) (Z.pos i - x)‖) ≤
      ((cubeWindow Z R).card : ℝ) * (Iφ + 1) := by
    rw [integral_finset_sum' _ fun i _ => (hIφ_int.comp_sub_left (Z.pos i)).integrableOn]
    calc ∑ i ∈ cubeWindow Z R, ∫ x in Q, ‖(𝓕 φ) (Z.pos i - x)‖
        ≤ ∑ i ∈ cubeWindow Z R, ∫ x : E4, ‖(𝓕 φ) (Z.pos i - x)‖ := Finset.sum_le_sum fun i _ =>
          setIntegral_le_integral (hIφ_int.comp_sub_left (Z.pos i))
            (Eventually.of_forall fun _ => norm_nonneg _)
      _ = ∑ _i ∈ cubeWindow Z R, Iφ := Finset.sum_congr rfl fun i _ =>
          integral_sub_left_eq_self (fun y => ‖(𝓕 φ) y‖) volume (Z.pos i)
      _ = ((cubeWindow Z R).card : ℝ) * Iφ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((cubeWindow Z R).card : ℝ) * (Iφ + 1) := by
          gcongr; linarith
  have hcomb : (σ / 2) * (R : ℝ) ^ 4 ≤ ((cubeWindow Z R).card : ℝ) * (Iφ + 1) := hLHS.trans hRHS
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact hcomb

private lemma density_pos_def_bound {Z : Config} {s : ℝ} (hs_pos : 0 < s)
    (hHat : 𝓢(E4, ℂ)) (hge_hat : ∀ ξ : E4, (densityFHat s ξ).re ≤ (hHat ξ).re)
    (S : Finset Z.Site) :
    (S.card : ℝ) * (Real.pi ^ 2 * s ^ 4 / 27) ≤
      ∑ i ∈ S, ∑ j ∈ S, ((𝓕 hHat) (Z.pos j - Z.pos i)).re := by
  have hdiag : (S.card : ℝ) * (Real.pi ^ 2 * s ^ 4 / 27) ≤
      ∑ i ∈ S, ∑ j ∈ S, densityFPhys s (Z.pos j - Z.pos i) := by
    have h0 : densityFPhys s 0 = Real.pi ^ 2 * s ^ 4 / 27 := by
      simp [densityFPhys]; ring
    have hnn : ∀ z : E4, 0 ≤ densityFPhys s z := fun z => by
      unfold densityFPhys; positivity
    calc (S.card : ℝ) * (Real.pi ^ 2 * s ^ 4 / 27)
        = ∑ i ∈ S, densityFPhys s (Z.pos i - Z.pos i) := by
            simp only [sub_self, h0, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, densityFPhys s (Z.pos j - Z.pos i) :=
            Finset.sum_le_sum fun i hi =>
              Finset.single_le_sum (f := fun j => densityFPhys s (Z.pos j - Z.pos i))
                (fun j _ => hnn _) hi
  refine hdiag.trans ?_
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  have hsub_sum : (∑ i ∈ S, ((∑ j ∈ S, ((𝓕 hHat) (Z.pos j - Z.pos i)).re) -
      ∑ j ∈ S, densityFPhys s (Z.pos j - Z.pos i))) =
      (∑ i ∈ S, ∑ j ∈ S, ((𝓕 hHat) (Z.pos j - Z.pos i) - (densityFPhys s (Z.pos j - Z.pos i) : ℂ))).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => by simp
  rw [hsub_sum]
  let diff : E4 → ℂ := fun ξ => hHat ξ - densityFHat s ξ
  have hdiff_int : Integrable diff := (hHat.integrable (μ := volume)).sub (densityFHat_integrable hs_pos)
  have hdiff_re_nn (ξ : E4) : 0 ≤ (diff ξ).re := by
    simp only [diff, Complex.sub_re, sub_nonneg]; exact hge_hat ξ
  have hterm_int (i j : Z.Site) :
      ((𝓕 hHat) (Z.pos j - Z.pos i) - (densityFPhys s (Z.pos j - Z.pos i) : ℂ)) =
      ∫ ξ : E4, Complex.exp (((-2 * π * ⟪ξ, Z.pos j - Z.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I) * diff ξ := by
    rw [← densityFHat_fourier hs_pos, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    have hint1 : Integrable (fun ξ : E4 =>
        Complex.exp (((-2 * π * ⟪ξ, Z.pos j - Z.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I) • hHat ξ) :=
      (hHat.integrable (μ := volume)).norm.mono'
        (((Continuous.cexp (by fun_prop)).mul hHat.continuous).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    have hint2 : Integrable (fun ξ : E4 =>
        Complex.exp (((-2 * π * ⟪ξ, Z.pos j - Z.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I) • densityFHat s ξ) :=
      (densityFHat_integrable hs_pos).norm.mono'
        (((Continuous.cexp (by fun_prop)).mul
          (Complex.continuous_ofReal.comp (by fun_prop))).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun ξ => by simp [diff, mul_sub])
  simp_rw [hterm_int]
  have hdiff_cont : Continuous diff :=
    hHat.continuous.sub (Complex.continuous_ofReal.comp
      ((continuous_const.sub ((continuous_norm.pow 2).div_const _)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))))
  have hint_ij (i j : Z.Site) : Integrable (fun ξ : E4 =>
      Complex.exp (((-2 * π * ⟪ξ, Z.pos j - Z.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I) * diff ξ) :=
    hdiff_int.norm.mono'
      (((Continuous.cexp (by fun_prop)).mul hdiff_cont).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hsum_int :
      (∑ i ∈ S, ∑ j ∈ S, ∫ ξ : E4,
        Complex.exp (((-2 * π * ⟪ξ, Z.pos j - Z.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I) * diff ξ) =
      ∫ ξ : E4, (∑ i ∈ S, ∑ j ∈ S,
        Complex.exp (((-2 * π * ⟪ξ, Z.pos j - Z.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I) * diff ξ) := by
    have h1 : ∀ i ∈ S,
        (∑ j ∈ S, ∫ ξ : E4,
          Complex.exp (((-2 * π * ⟪ξ, Z.pos j - Z.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I) * diff ξ) =
        ∫ ξ : E4, ∑ j ∈ S,
          Complex.exp (((-2 * π * ⟪ξ, Z.pos j - Z.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I) * diff ξ :=
      fun i _ => (integral_finset_sum' S fun j _ => hint_ij i j).symm
    rw [Finset.sum_congr rfl h1, ← integral_finset_sum' S fun i _ =>
      integrable_finset_sum' S fun j _ => hint_ij i j]
  rw [hsum_int]
  have hint_tot : Integrable (fun ξ : E4 => ∑ i ∈ S, ∑ j ∈ S,
      Complex.exp (((-2 * π * ⟪ξ, Z.pos j - Z.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I) * diff ξ) :=
    integrable_finset_sum' S fun i _ => integrable_finset_sum' S fun j _ => hint_ij i j
  rw [show (∫ ξ : E4, ∑ i ∈ S, ∑ j ∈ S,
      Complex.exp (((-2 * π * ⟪ξ, Z.pos j - Z.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I) * diff ξ).re =
      ∫ ξ : E4, (∑ i ∈ S, ∑ j ∈ S,
        Complex.exp (((-2 * π * ⟪ξ, Z.pos j - Z.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I) * diff ξ).re from
    (ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_tot).symm]
  refine integral_nonneg fun ξ => ?_
  let w : ℂ := ∑ j ∈ S, Complex.exp (((-2 * π * ⟪ξ, Z.pos j⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hsq : (∑ i ∈ S, ∑ j ∈ S,
      Complex.exp (((-2 * π * ⟪ξ, Z.pos j - Z.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I) * diff ξ) =
      ((Complex.normSq w : ℝ) : ℂ) * diff ξ := by
    have hfactor : (∑ i ∈ S, ∑ j ∈ S,
        Complex.exp (((-2 * π * ⟪ξ, Z.pos j - Z.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I)) =
        starRingEnd ℂ w * w := by
      dsimp only [w]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      congr 1
      rw [inner_sub_right]
      push_cast; ring
    have hpull : (∑ i ∈ S, ∑ j ∈ S,
        Complex.exp (((-2 * π * ⟪ξ, Z.pos j - Z.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I) * diff ξ) =
        (∑ i ∈ S, ∑ j ∈ S,
          Complex.exp (((-2 * π * ⟪ξ, Z.pos j - Z.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I)) * diff ξ := by
      simp_rw [← Finset.sum_mul]
    rw [hpull, hfactor, mul_comm (starRingEnd ℂ w) w, Complex.mul_conj]
  rw [hsq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (Complex.normSq_nonneg w) (hdiff_re_nn ξ)

private lemma density_limit_of_bump {Z : Config} {σ c₀ : ℝ} (hσ : 0 < σ)
    (hTB : Z.TranslationBounded) (hGap : ScaledUnitGap Z σ)
    (hHat : 𝓢(E4, ℂ)) (hh_compact : HasCompactSupport hHat)
    (hh_ball : tsupport hHat ⊆ Metric.ball (0 : E4) 1) (hh_zero : hHat 0 = 1)
    (hposdef : ∀ S : Finset Z.Site,
      (S.card : ℝ) * c₀ ≤ ∑ i ∈ S, ∑ j ∈ S, ((𝓕 hHat) (Z.pos j - Z.pos i)).re) :
    c₀ ≤ σ := by
  obtain ⟨Mh, hMh_nn, hMh⟩ := schwartz_tail_bound_of_tb hTB (𝓕 hHat)
  obtain ⟨c, R₀, hc_pos, hcard_lo⟩ := cube_card_lower_of_gap hσ hTB hGap
  obtain ⟨N, hN⟩ := hTB
  suffices hL_bound : ∀ L : ℕ, 1 ≤ L → c₀ ≤ σ + Mh / (1 + (L : ℝ)) by
    have htend : Tendsto (fun L : ℕ => σ + Mh / (1 + (L : ℝ))) atTop (𝓝 (σ + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop))
    rw [add_zero] at htend
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    exact hL_bound L hL
  intro L _hL1
  let Cbdry : ℝ := 8 * 3 * 6 ^ 3 * ((N : ℝ) + 1)
  have hR_bound : ∀ R : ℕ, max R₀ (L + 1) ≤ R →
      c₀ ≤ σ + Mh / (1 + (L : ℝ)) +
          (Cbdry * ((L : ℝ) + 1) * Mh / c) * (((R : ℝ) + 1) ^ 3 / (R : ℝ) ^ 4) := by
    intro R hR
    have hLR : L < R := Nat.lt_of_succ_le ((le_max_right R₀ (L + 1)).trans hR)
    have hR0 : R₀ ≤ R := (le_max_left R₀ (L + 1)).trans hR
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hLR)
    have hRL_pos : (0 : ℝ) < ((R - L : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hLR)
    let S := cubeWindow Z R
    let S_int := cubeWindow Z ((R - L : ℕ) : ℝ)
    have hsub_int : S_int ⊆ S := fun i hi => by
      rw [mem_cubeWindow hR_pos]; rw [mem_cubeWindow hRL_pos] at hi
      intro k
      have hle : ((R - L : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.sub_le R L
      exact (hi k).trans_le hle
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) :=
      lt_of_lt_of_le (by positivity) (hcard_lo R hR0)
    have hint_site : ∀ i ∈ S_int,
        (∑ j ∈ S, ((𝓕 hHat) (Z.pos j - Z.pos i)).re) ≤ σ + Mh / (1 + (L : ℝ)) := by
      intro i hi
      have hgap_i := (scaledUnitGap_translate hGap (-Z.pos i)) hHat hh_compact hh_ball
      rw [hh_zero, mul_one] at hgap_i
      have htsum_eq : (∑' j : Z.Site, (𝓕 hHat) (Z.pos j + -Z.pos i)) = (σ : ℂ) := hgap_i.tsum_eq
      obtain ⟨hsum_norm, htail_le⟩ := hMh (-Z.pos i) L
      have hsplit : (σ : ℂ) = (∑ j ∈ S, (𝓕 hHat) (Z.pos j + -Z.pos i)) +
          ∑' j : Z.Site, (if j ∉ S then (𝓕 hHat) (Z.pos j + -Z.pos i) else 0) := by
        rw [← htsum_eq]
        have h1 : ∀ j : Z.Site, (𝓕 hHat) (Z.pos j + -Z.pos i) =
            (if j ∈ S then (𝓕 hHat) (Z.pos j + -Z.pos i) else 0) +
            (if j ∉ S then (𝓕 hHat) (Z.pos j + -Z.pos i) else 0) := fun j => by
          by_cases hj : j ∈ S <;> simp [hj]
        have hs1 : Summable (fun j : Z.Site => if j ∈ S then (𝓕 hHat) (Z.pos j + -Z.pos i) else 0) :=
          summable_of_ne_finset_zero (s := S) fun j hj => by simp [hj]
        have hs2 : Summable (fun j : Z.Site => if j ∉ S then (𝓕 hHat) (Z.pos j + -Z.pos i) else 0) :=
          Summable.of_norm (hsum_norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by
            by_cases hj : j ∉ S <;> simp [hj, norm_nonneg])
        conv_lhs => arg 1; ext j; rw [h1 j]
        rw [hs1.tsum_add hs2]
        congr 1
        rw [tsum_eq_sum (s := S) fun j hj => by simp [hj]]
        exact Finset.sum_congr rfl fun j hj => by simp [hj]
      have hre_split : σ = (∑ j ∈ S, ((𝓕 hHat) (Z.pos j - Z.pos i)).re) +
          (∑' j : Z.Site, if j ∉ S then (𝓕 hHat) (Z.pos j + -Z.pos i) else 0).re := by
        have hre := congrArg Complex.re hsplit
        simp only [Complex.ofReal_re, Complex.add_re, Complex.re_sum] at hre
        have hsum_eq : (∑ j ∈ S, ((𝓕 hHat) (Z.pos j + -Z.pos i)).re) =
            ∑ j ∈ S, ((𝓕 hHat) (Z.pos j - Z.pos i)).re :=
          Finset.sum_congr rfl fun j _ => by rw [sub_eq_add_neg]
        linarith
      have htail_norm : -(∑' j : Z.Site, if j ∉ S then (𝓕 hHat) (Z.pos j + -Z.pos i) else 0).re ≤
          Mh / (1 + (L : ℝ)) := by
        have h1 : -(∑' j : Z.Site, if j ∉ S then (𝓕 hHat) (Z.pos j + -Z.pos i) else 0).re ≤
            ‖∑' j : Z.Site, if j ∉ S then (𝓕 hHat) (Z.pos j + -Z.pos i) else 0‖ :=
          (neg_le_abs _).trans (Complex.abs_re_le_norm _)
        refine h1.trans (le_trans ?_ htail_le)
        have hs_t : Summable (fun j : Z.Site => ‖if j ∉ S then (𝓕 hHat) (Z.pos j + -Z.pos i) else 0‖) :=
          hsum_norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by
            by_cases hj : j ∉ S <;> simp [hj, norm_nonneg]
        refine (norm_tsum_le_tsum_norm hs_t).trans ?_
        have hsB : Summable (fun j : Z.Site =>
            if (L : ℝ) ≤ ‖Z.pos j + -Z.pos i‖ then ‖(𝓕 hHat) (Z.pos j + -Z.pos i)‖ else 0) :=
          hsum_norm.of_nonneg_of_le
            (fun j => by by_cases hj : (L : ℝ) ≤ ‖Z.pos j + -Z.pos i‖ <;> simp [hj, norm_nonneg])
            (fun j => by by_cases hj : (L : ℝ) ≤ ‖Z.pos j + -Z.pos i‖ <;> simp [hj, norm_nonneg])
        refine hs_t.tsum_le_tsum (fun j => ?_) hsB
        by_cases hj : j ∈ S
        · simp only [hj, not_true_eq_false, ↓reduceIte, norm_zero]
          split_ifs <;> [exact norm_nonneg _; exact le_rfl]
        · simp only [hj, not_false_eq_true, ↓reduceIte]
          rw [mem_cubeWindow hR_pos] at hj
          push Not at hj
          obtain ⟨k, hk⟩ := hj
          have hik : |Z.pos i k| < ((R - L : ℕ) : ℝ) := (mem_cubeWindow hRL_pos).mp hi k
          have htri : |Z.pos j k| ≤ |Z.pos j k - Z.pos i k| + |Z.pos i k| := by
            simpa only [sub_add_cancel] using abs_add_le (Z.pos j k - Z.pos i k) (Z.pos i k)
          have hsub_cast : ((R - L : ℕ) : ℝ) = (R : ℝ) - (L : ℝ) := by
            exact_mod_cast Nat.cast_sub hLR.le
          have hdiff : (L : ℝ) ≤ |(Z.pos j + -Z.pos i) k| := by
            have hval : (Z.pos j + -Z.pos i) k = Z.pos j k - Z.pos i k := by simp [sub_eq_add_neg]
            rw [hval]; linarith
          have hnorm : (L : ℝ) ≤ ‖Z.pos j + -Z.pos i‖ :=
            hdiff.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z.pos j + -Z.pos i) k)
          simp only [hnorm, ↓reduceIte, le_rfl]
      linarith
    have hbdry_site : ∀ i ∈ S \ S_int, (∑ j ∈ S, ((𝓕 hHat) (Z.pos j - Z.pos i)).re) ≤ Mh := by
      intro i _
      obtain ⟨hsum_norm, htail0⟩ := hMh (-Z.pos i) 0
      simp only [Nat.cast_zero, norm_nonneg, ↓reduceIte, add_zero, div_one] at htail0
      have h1 : (∑ j ∈ S, ((𝓕 hHat) (Z.pos j - Z.pos i)).re) ≤
          ∑ j ∈ S, ‖(𝓕 hHat) (Z.pos j + -Z.pos i)‖ :=
        Finset.sum_le_sum fun j _ => by
          rw [← sub_eq_add_neg]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
      have h2 : (∑ j ∈ S, ‖(𝓕 hHat) (Z.pos j + -Z.pos i)‖) ≤
          ∑' j : Z.Site, ‖(𝓕 hHat) (Z.pos j + -Z.pos i)‖ :=
        hsum_norm.sum_le_tsum S (fun _ _ => norm_nonneg _)
      exact (h1.trans h2).trans htail0
    have hsplit_S : (∑ i ∈ S, ∑ j ∈ S, ((𝓕 hHat) (Z.pos j - Z.pos i)).re) =
        (∑ i ∈ S_int, ∑ j ∈ S, ((𝓕 hHat) (Z.pos j - Z.pos i)).re) +
        (∑ i ∈ S \ S_int, ∑ j ∈ S, ((𝓕 hHat) (Z.pos j - Z.pos i)).re) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub_int]
    have htotal : (S.card : ℝ) * c₀ ≤
        (S.card : ℝ) * (σ + Mh / (1 + (L : ℝ))) +
          Cbdry * ((L : ℝ) + 1) * ((R : ℝ) + 1) ^ 3 * Mh := by
      refine (hposdef S).trans ?_
      rw [hsplit_S]
      have h1 : (∑ i ∈ S_int, ∑ j ∈ S, ((𝓕 hHat) (Z.pos j - Z.pos i)).re) ≤
          (S.card : ℝ) * (σ + Mh / (1 + (L : ℝ))) := by
        calc ∑ i ∈ S_int, ∑ j ∈ S, ((𝓕 hHat) (Z.pos j - Z.pos i)).re
            ≤ ∑ _i ∈ S_int, (σ + Mh / (1 + (L : ℝ))) := Finset.sum_le_sum hint_site
          _ = (S_int.card : ℝ) * (σ + Mh / (1 + (L : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (S.card : ℝ) * (σ + Mh / (1 + (L : ℝ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast Finset.card_le_card hsub_int
      have h2 : (∑ i ∈ S \ S_int, ∑ j ∈ S, ((𝓕 hHat) (Z.pos j - Z.pos i)).re) ≤
          Cbdry * ((L : ℝ) + 1) * ((R : ℝ) + 1) ^ 3 * Mh := by
        calc ∑ i ∈ S \ S_int, ∑ j ∈ S, ((𝓕 hHat) (Z.pos j - Z.pos i)).re
            ≤ ∑ _i ∈ S \ S_int, Mh := Finset.sum_le_sum hbdry_site
          _ = ((S \ S_int).card : ℝ) * Mh := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Cbdry * ((L : ℝ) + 1) * ((R : ℝ) + 1) ^ 3) * Mh :=
              mul_le_mul_of_nonneg_right (cube_boundary_card_le hN L R hLR) hMh_nn
      linarith
    have hdiv : c₀ ≤
        ((S.card : ℝ) * (σ + Mh / (1 + (L : ℝ))) +
          Cbdry * ((L : ℝ) + 1) * ((R : ℝ) + 1) ^ 3 * Mh) / (S.card : ℝ) :=
      (le_div_iff₀ hcard_pos).mpr (by linarith)
    refine hdiv.trans ?_
    rw [add_div, mul_div_cancel_left₀ _ hcard_pos.ne']
    have hlast : Cbdry * ((L : ℝ) + 1) * ((R : ℝ) + 1) ^ 3 * Mh / (S.card : ℝ) ≤
        (Cbdry * ((L : ℝ) + 1) * Mh / c) * (((R : ℝ) + 1) ^ 3 / (R : ℝ) ^ 4) := by
      have hlo : c * (R : ℝ) ^ 4 ≤ (S.card : ℝ) := hcard_lo R hR0
      have hnum_nn : 0 ≤ Cbdry * ((L : ℝ) + 1) * ((R : ℝ) + 1) ^ 3 * Mh := by positivity
      calc Cbdry * ((L : ℝ) + 1) * ((R : ℝ) + 1) ^ 3 * Mh / (S.card : ℝ)
          ≤ Cbdry * ((L : ℝ) + 1) * ((R : ℝ) + 1) ^ 3 * Mh / (c * (R : ℝ) ^ 4) :=
            div_le_div_of_nonneg_left hnum_nn (by positivity) hlo
        _ = (Cbdry * ((L : ℝ) + 1) * Mh / c) * (((R : ℝ) + 1) ^ 3 / (R : ℝ) ^ 4) := by ring
    linarith
  have htend_R : Tendsto (fun R : ℕ =>
      σ + Mh / (1 + (L : ℝ)) + (Cbdry * ((L : ℝ) + 1) * Mh / c) * (((R : ℝ) + 1) ^ 3 / (R : ℝ) ^ 4))
      atTop (𝓝 (σ + Mh / (1 + (L : ℝ)) + 0)) := by
    refine tendsto_const_nhds.add ?_
    have hrat : Tendsto (fun R : ℕ => ((R : ℝ) + 1) ^ 3 / (R : ℝ) ^ 4) atTop (𝓝 0) := by
      have h1 : ∀ᶠ R : ℕ in atTop,
          ((R : ℝ) + 1) ^ 3 / (R : ℝ) ^ 4 = (1 + 1 / (R : ℝ)) ^ 3 * (1 / (R : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with R hR
        have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
        field_simp [hR0]
      refine Tendsto.congr' (h1.mono fun _ h => h.symm) ?_
      have hinv : Tendsto (fun R : ℕ => (1 : ℝ) / (R : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [add_zero, one_pow, mul_zero] using ((tendsto_const_nhds.add hinv).pow 3).mul hinv
    simpa only [mul_zero] using hrat.const_mul (Cbdry * ((L : ℝ) + 1) * Mh / c)
  rw [add_zero] at htend_R
  refine ge_of_tendsto htend_R ?_
  filter_upwards [eventually_ge_atTop (max R₀ (L + 1))] with R hR
  exact hR_bound R hR

/-- **§2.3 Unoccupied-sites density lower bound:** Any translation-bounded counting measure
with `Ẑ = σ δ₀` on the open unit ball (`σ > 0`) satisfies `π² / 27 ≤ σ`, which exceeds
`16 / d - 1 / 2` for every `d ≥ 19`. -/
theorem sec2_unoccupied_density_bound
    (Z : Config) (σ : ℝ) (hσ : 0 < σ)
    (hTB : Z.TranslationBounded) (hGap : ScaledUnitGap Z σ) :
    Real.pi ^ 2 / 27 ≤ σ := by
  -- Prove π² s⁴ / 27 ≤ σ for every s ∈ (0, 1), then let s ↑ 1
  suffices hforall : ∀ s : ℝ, 0 < s → s < 1 → Real.pi ^ 2 * s ^ 4 / 27 ≤ σ by
    have htend : Tendsto (fun n : ℕ => Real.pi ^ 2 * (1 - 1 / ((n : ℝ) + 2)) ^ 4 / 27)
        atTop (𝓝 (Real.pi ^ 2 / 27)) := by
      have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [sub_zero] at h1
      simpa only [one_pow, mul_one] using ((h1.pow 4).const_mul (Real.pi ^ 2)).div_const 27
    refine le_of_tendsto htend (Eventually.of_forall fun n => ?_)
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hs_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
      rw [sub_pos, div_lt_one hn]; linarith
    have hs_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      rw [sub_lt_self_iff]; positivity
    exact hforall _ hs_pos hs_lt
  intro s hs_pos hs_lt
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := s ^ 2
      rOut := ((1 + s) / 2) ^ 2
      rIn_pos := pow_pos hs_pos 2
      rIn_lt_rOut := pow_lt_pow_left₀ (by linarith) hs_pos.le (by norm_num) }
  let hHat : 𝓢(E4, ℂ) := radialBumpSchwartz_sec2 b
  have hh_supp : tsupport hHat ⊆ Metric.closedBall (0 : E4) ((1 + s) / 2) := by
    refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
    simp only [hHat, Function.mem_support, ne_eq, radialBumpSchwartz_sec2_apply,
      Complex.ofReal_eq_zero] at hξ
    have hlt : ‖ξ‖ ^ 2 < b.rOut := by
      by_contra hge; push Not at hge
      exact hξ (b.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖ξ‖)]; exact hge))
    simp only [Metric.mem_closedBall, dist_zero_right]
    have h1 : 0 ≤ (1 + s) / 2 := by linarith
    exact le_of_sq_le_sq hlt.le h1
  have hh_compact : HasCompactSupport hHat :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) ((1 + s) / 2))
      (isClosed_tsupport _) hh_supp
  have hh_ball : tsupport hHat ⊆ Metric.ball (0 : E4) 1 :=
    hh_supp.trans (Metric.closedBall_subset_ball (by linarith))
  have hh_zero : hHat 0 = 1 := by
    have h1 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    rw [show hHat 0 = ((b (‖(0 : E4)‖ ^ 2) : ℝ) : ℂ) from radialBumpSchwartz_sec2_apply b 0]
    simp [h1]
  have hge_hat : ∀ ξ : E4, (densityFHat s ξ).re ≤ (hHat ξ).re := fun ξ => by
    simp only [densityFHat, hHat, radialBumpSchwartz_sec2_apply, Complex.ofReal_re]
    by_cases hξ : ‖ξ‖ ≤ s
    · have h1 : b (‖ξ‖ ^ 2) = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖ξ‖)]
        exact pow_le_pow_left₀ (norm_nonneg _) hξ 2)
      rw [h1]
      have hexp : Real.exp (-(3 / s ^ 2) * ‖ξ‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg s), sq_nonneg ‖ξ‖])
      have hsub : 1 - ‖ξ‖ ^ 2 / s ^ 2 ≤ 1 := by linarith [div_nonneg (sq_nonneg ‖ξ‖) (sq_nonneg s)]
      have hsub_nn : 0 ≤ 1 - ‖ξ‖ ^ 2 / s ^ 2 := by
        rw [sub_nonneg, div_le_one (pow_pos hs_pos 2)]
        exact pow_le_pow_left₀ (norm_nonneg _) hξ 2
      nlinarith [Real.exp_pos (-(3 / s ^ 2) * ‖ξ‖ ^ 2)]
    · push Not at hξ
      have hsub_neg : 1 - ‖ξ‖ ^ 2 / s ^ 2 ≤ 0 := by
        rw [sub_nonpos, one_le_div (pow_pos hs_pos 2)]
        exact pow_le_pow_left₀ hs_pos.le hξ.le 2
      have hprod_le : (1 - ‖ξ‖ ^ 2 / s ^ 2) * Real.exp (-(3 / s ^ 2) * ‖ξ‖ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hsub_neg (Real.exp_pos _).le
      exact hprod_le.trans b.nonneg
  exact density_limit_of_bump hσ hTB hGap hHat hh_compact hh_ball hh_zero
    (density_pos_def_bound hs_pos hHat hge_hat)

lemma pi_sq_div_27_gt (d : ℕ) (hd : 19 ≤ d) :
    (16 : ℝ) / (d : ℝ) - 1 / 2 < Real.pi ^ 2 / 27 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd19 : (19 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : (16 : ℝ) / (d : ℝ) ≤ 16 / 19 := by
    rw [div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 19)]; linarith
  nlinarith

end HalfIntegralGap.Sec2Discriminant
