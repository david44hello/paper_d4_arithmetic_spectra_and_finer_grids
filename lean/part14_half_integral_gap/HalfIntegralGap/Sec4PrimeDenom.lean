-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HalfIntegralGap.Statements
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Section 4 (Part 1): The Prime Denominator Lemma (`PrimeDenomLemmaStmt`)

Proves `prime_denominator_lemma : PrimeDenomLemmaStmt` (§4) via the single-power
Wiener-algebra `‖f χ_ε‖_A = O(ε)` cutoff proof and Mathlib's `Polynomial.eval_one_cyclotomic_*`,
plus `isolated_origin_rational` (used in §2.1 to show `vol(K) / 32 ∈ ℚ`).
-/

@[expose] public section
noncomputable section

namespace HalfIntegralGap.Sec4PrimeDenom

open Real MeasureTheory Filter
open scoped Topology ContDiff Classical BigOperators

/-! ## Section 1: Characters and Unit Cube Integration -/

/-- Complex character `x ↦ exp(2π i v · x)` on `ℝ^d`. -/
def eTerm {d : ℕ} (v : Fin d → ℤ) (x : Fin d → ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (v i : ℂ) * (x i : ℂ))

lemma eTerm_zero {d : ℕ} (x : Fin d → ℝ) : eTerm (0 : Fin d → ℤ) x = 1 := by
  simp [eTerm]

lemma eTerm_apply_zero {d : ℕ} (v : Fin d → ℤ) : eTerm v 0 = 1 := by
  simp [eTerm]

lemma eTerm_add {d : ℕ} (v w : Fin d → ℤ) (x : Fin d → ℝ) :
    eTerm (v + w) x = eTerm v x * eTerm w x := by
  simp only [eTerm, ← Complex.exp_add, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
    mul_add]

lemma eTerm_sub {d : ℕ} (v w : Fin d → ℤ) (x : Fin d → ℝ) :
    eTerm (v - w) x = eTerm v x * eTerm (-w) x := by
  rw [sub_eq_add_neg, eTerm_add]

lemma eTerm_neg {d : ℕ} (v : Fin d → ℤ) (x : Fin d → ℝ) :
    eTerm (-v) x = (eTerm v x)⁻¹ := by
  simp only [eTerm, ← Complex.exp_neg, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
    mul_neg]

lemma eTerm_smul_nat {d : ℕ} (k : ℕ) (v : Fin d → ℤ) (x : Fin d → ℝ) :
    eTerm (k • v) x = (eTerm v x) ^ k := by
  induction k with
  | zero => simp [eTerm_zero]
  | succ k ih =>
    rw [succ_nsmul, eTerm_add, ih, pow_succ]

lemma eTerm_zsmul {d : ℕ} (k : ℤ) (v : Fin d → ℤ) (x : Fin d → ℝ) :
    eTerm (k • v) x = (eTerm v x) ^ k := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, eTerm_smul_nat, zpow_natCast]
  | negSucc n =>
    have h1 : (Int.negSucc n) • v = -((n + 1) • v) := by
      ext i; simp [Int.negSucc_eq]; ring
    rw [h1, eTerm_neg, eTerm_smul_nat, zpow_negSucc]

lemma norm_eTerm {d : ℕ} (v : Fin d → ℤ) (x : Fin d → ℝ) : ‖eTerm v x‖ = 1 := by
  unfold eTerm
  have h : 2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin d, (v i : ℂ) * (x i : ℂ) =
      ((2 * Real.pi * ∑ i : Fin d, (v i : ℝ) * x i : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

lemma eTerm_periodic {d : ℕ} (v : Fin d → ℤ) (x : Fin d → ℝ) (m : Fin d → ℤ) :
    eTerm v (fun i => x i + (m i : ℝ)) = eTerm v x := by
  have hsum : (∑ i : Fin d, (v i : ℂ) * ((x i : ℂ) + (m i : ℂ))) =
      (∑ i : Fin d, (v i : ℂ) * (x i : ℂ)) + ((∑ i : Fin d, v i * m i : ℤ) : ℂ) := by
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  unfold eTerm
  simp only [Complex.ofReal_add, Complex.ofReal_intCast]
  rw [hsum, mul_add, Complex.exp_add]
  have h1 : Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin d, v i * m i : ℤ) : ℂ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((∑ i : Fin d, v i * m i : ℤ) : ℂ) =
        ((∑ i : Fin d, v i * m i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [h1, mul_one]

lemma eTerm_smoothPeriodic {d : ℕ} (v : Fin d → ℤ) : SmoothPeriodic (eTerm v) := by
  refine ⟨?_, fun x m => eTerm_periodic v x m⟩
  unfold eTerm
  refine ContDiff.cexp ?_
  refine ContDiff.mul contDiff_const ?_
  refine ContDiff.sum fun i _ => ?_
  exact ContDiff.mul contDiff_const
    (Complex.ofRealCLM.contDiff.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contDiff)

lemma torusFourierCoeff_eq_eTerm {d : ℕ} (φ : (Fin d → ℝ) → ℂ) (v : Fin d → ℤ) :
    torusFourierCoeff φ v = ∫ x in unitCube d, φ x * eTerm (-v) x := by
  unfold torusFourierCoeff eTerm
  congr 1; ext x; congr 2
  simp [Finset.sum_neg_distrib]

lemma isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  unfold unitCube
  change Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) = 1
  rw [Measure.pi_pi]
  simp [Real.volume_Icc]

lemma volume_real_unitCube (d : ℕ) : volume.real (unitCube d) = 1 := by
  simp [Measure.real, volume_unitCube]

lemma setIntegral_unitCube_piFinSuccAbove {n : ℕ} (i : Fin (n + 1))
    (F : (Fin (n + 1) → ℝ) → ℂ) (hF : IntegrableOn F (unitCube (n + 1)) volume) :
    ∫ x in unitCube (n + 1), F x =
      ∫ y in unitCube n, ∫ t in (0 : ℝ)..1, F (i.insertNth t y) := by
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hpre : e ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ unitCube n) = unitCube (n + 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, unitCube, Set.mem_univ_pi, e,
      MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · rintro ⟨h1, h2⟩ j
      by_cases hji : j = i
      · subst hji; exact h1
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        exact h2 k
    · intro hx
      exact ⟨hx i, fun k => hx (i.succAbove k)⟩
  have h1 : ∫ x in unitCube (n + 1), F x =
      ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ unitCube n, F (e.symm p) := by
    have hemb : MeasurableEmbedding e := e.measurableEmbedding
    have h := hmp.setIntegral_preimage_emb hemb (fun p => F (e.symm p))
      (Set.Icc (0 : ℝ) 1 ×ˢ unitCube n)
    rw [hpre] at h
    simpa [e] using h
  rw [h1]
  have hInt : IntegrableOn (fun p : ℝ × (Fin n → ℝ) => F (e.symm p))
      (Set.Icc (0 : ℝ) 1 ×ˢ unitCube n) (volume.prod volume) := by
    have hmp_symm := hmp.symm
    have hpre_symm : e.symm ⁻¹' unitCube (n + 1) = Set.Icc (0 : ℝ) 1 ×ˢ unitCube n := by
      rw [← hpre]; ext p; simp
    rw [← hpre_symm]
    exact (hmp_symm.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF
  have hswap : ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ unitCube n, F (e.symm p) =
      ∫ y in unitCube n, ∫ t in Set.Icc (0 : ℝ) 1, F (e.symm (t, y)) := by
    have hInt' : Integrable (fun p : ℝ × (Fin n → ℝ) => F (e.symm p))
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (unitCube n))) := by
      rwa [Measure.prod_restrict]
    have hs := MeasureTheory.integral_prod_symm (fun p : ℝ × (Fin n → ℝ) => F (e.symm p)) hInt'
    rwa [Measure.prod_restrict] at hs
  rw [hswap]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_unitCube n) fun y _ => ?_
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  rfl

lemma integral_exp_two_pi_I_int (n : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) =
      if n = 0 then 1 else 0 := by
  split_ifs with hn
  · simp [hn]
  · have hne : (2 * Real.pi * Complex.I * (n : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hn]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ)) /
          (2 * Real.pi * Complex.I * (n : ℂ)))
          (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => (2 * Real.pi * Complex.I * (n : ℂ)) * (s : ℂ))
          (2 * Real.pi * Complex.I * (n : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
          (2 * Real.pi * Complex.I * (n : ℂ))
      have h2 := h1.cexp.div_const (2 * Real.pi * Complex.I * (n : ℂ))
      simpa [mul_div_cancel_right₀ _ hne] using h2
    have hcont : Continuous fun t : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) =
          (n : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    simp [hexp1]

lemma setIntegral_unitCube_prod {d : ℕ} (f : Fin d → ℝ → ℂ)
    (hf : ∀ i, Continuous (f i)) :
    ∫ x in unitCube d, ∏ i : Fin d, f i (x i) =
      ∏ i : Fin d, ∫ t in (0 : ℝ)..1, f i t := by
  induction d with
  | zero =>
    simp [volume_real_unitCube]
  | succ n ih =>
    have hcont : Continuous (fun x : Fin (n + 1) → ℝ => ∏ i : Fin (n + 1), f i (x i)) := by
      fun_prop
    rw [setIntegral_unitCube_piFinSuccAbove 0 _
      (hcont.continuousOn.integrableOn_compact (isCompact_unitCube (n + 1)))]
    have hsplit : ∀ (y : Fin n → ℝ) (t : ℝ),
        (∏ i : Fin (n + 1), f i ((0 : Fin (n + 1)).insertNth (α := fun _ => ℝ) t y i)) =
          f 0 t * ∏ j : Fin n, f j.succ (y j) := by
      intro y t
      rw [Fin.prod_univ_succ]
      simp [Fin.insertNth_apply_same]
    simp_rw [hsplit, intervalIntegral.integral_mul_const]
    rw [MeasureTheory.integral_const_mul, ih (fun j => f j.succ) (fun j => hf j.succ),
      Fin.prod_univ_succ]

lemma torusFourierCoeff_eTerm {d : ℕ} (w v : Fin d → ℤ) :
    torusFourierCoeff (eTerm w) v = if w = v then 1 else 0 := by
  rw [torusFourierCoeff_eq_eTerm]
  have hprod : ∀ x : Fin d → ℝ,
      eTerm w x * eTerm (-v) x =
        ∏ i : Fin d, Complex.exp (2 * Real.pi * Complex.I * ((w i - v i : ℤ) : ℂ) * (x i : ℂ)) := by
    intro x
    rw [← eTerm_add]
    unfold eTerm
    rw [← Complex.exp_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.neg_apply, Int.cast_add, Int.cast_neg, Int.cast_sub]
    ring
  simp_rw [hprod]
  rw [setIntegral_unitCube_prod (fun i t =>
    Complex.exp (2 * Real.pi * Complex.I * ((w i - v i : ℤ) : ℂ) * (t : ℂ))) (fun i => by fun_prop)]
  simp_rw [integral_exp_two_pi_I_int]
  by_cases h : w = v
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun heq => absurd heq h)]
    have hex : ∃ i, w i - v i ≠ 0 := by
      by_contra hall
      exact h (funext fun i => sub_eq_zero.mp (by by_contra hne; exact hall ⟨i, hne⟩))
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h0 => absurd h0 hi)

/-! ## Section 2: Smooth Periodic Functions, Partial Derivative IBP, and Wiener Norm -/

/-- Partial derivative of `φ : (Fin d → ℝ) → ℂ` along coordinate `i`. -/
def partialDeriv {d : ℕ} (i : Fin d) (φ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  fderiv ℝ φ x (Pi.single i 1)

lemma smoothPeriodic_continuous {d : ℕ} {φ : (Fin d → ℝ) → ℂ} (h : SmoothPeriodic φ) :
    Continuous φ :=
  h.1.continuous

lemma smoothPeriodic_add {d : ℕ} {φ ψ : (Fin d → ℝ) → ℂ}
    (hφ : SmoothPeriodic φ) (hψ : SmoothPeriodic ψ) : SmoothPeriodic (φ + ψ) :=
  ⟨hφ.1.add hψ.1, fun x m => by simp [hφ.2 x m, hψ.2 x m]⟩

lemma smoothPeriodic_sub {d : ℕ} {φ ψ : (Fin d → ℝ) → ℂ}
    (hφ : SmoothPeriodic φ) (hψ : SmoothPeriodic ψ) : SmoothPeriodic (φ - ψ) :=
  ⟨hφ.1.sub hψ.1, fun x m => by simp [hφ.2 x m, hψ.2 x m]⟩

lemma smoothPeriodic_mul {d : ℕ} {φ ψ : (Fin d → ℝ) → ℂ}
    (hφ : SmoothPeriodic φ) (hψ : SmoothPeriodic ψ) : SmoothPeriodic (φ * ψ) :=
  ⟨hφ.1.mul hψ.1, fun x m => by simp [hφ.2 x m, hψ.2 x m]⟩

lemma smoothPeriodic_const_mul {d : ℕ} {φ : (Fin d → ℝ) → ℂ} (c : ℂ)
    (hφ : SmoothPeriodic φ) : SmoothPeriodic (fun x => c * φ x) :=
  ⟨contDiff_const.mul hφ.1, fun x m => by simp [hφ.2 x m]⟩

lemma smoothPeriodic_const {d : ℕ} (c : ℂ) : SmoothPeriodic (fun _ : Fin d → ℝ => c) :=
  ⟨contDiff_const, fun _ _ => rfl⟩

lemma smoothPeriodic_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin d → ℝ) → ℂ) (hf : ∀ i ∈ s, SmoothPeriodic (f i)) :
    SmoothPeriodic (fun x => ∑ i ∈ s, f i x) :=
  ⟨ContDiff.sum fun i hi => (hf i hi).1, fun x m => by
    refine Finset.sum_congr rfl fun i hi => (hf i hi).2 x m⟩

lemma smoothPeriodic_finset_prod {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin d → ℝ) → ℂ) (hf : ∀ i ∈ s, SmoothPeriodic (f i)) :
    SmoothPeriodic (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using smoothPeriodic_const (1 : ℂ)
  | @insert j s hj ih =>
    have hprod : (fun x => ∏ i ∈ insert j s, f i x) = f j * (fun x => ∏ i ∈ s, f i x) := by
      ext x; simp [Finset.prod_insert hj]
    rw [hprod]
    exact smoothPeriodic_mul (hf j (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma smoothPeriodic_partialDeriv {d : ℕ} {φ : (Fin d → ℝ) → ℂ} (hφ : SmoothPeriodic φ)
    (i : Fin d) : SmoothPeriodic (partialDeriv i φ) := by
  constructor
  · have hfd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.1.fderiv_right (by simp)
    exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single i (1 : ℝ))).contDiff.comp hfd
  · intro x m
    change fderiv ℝ φ (fun j => x j + (m j : ℝ)) (Pi.single i 1) = fderiv ℝ φ x (Pi.single i 1)
    let shift : (Fin d → ℝ) → (Fin d → ℝ) := fun y => fun j => y j + (m j : ℝ)
    have hcomp : φ ∘ shift = φ := funext fun y => hφ.2 y m
    have hshift : HasFDerivAt shift (ContinuousLinearMap.id ℝ (Fin d → ℝ)) x := by
      have : shift = fun y => y + (fun j => (m j : ℝ)) := rfl
      rw [this]
      exact (hasFDerivAt_id x).add_const (fun j => (m j : ℝ))
    have hφdiff : HasFDerivAt φ (fderiv ℝ φ (shift x)) (shift x) :=
      (hφ.1.differentiable (by simp) (shift x)).hasFDerivAt
    have h1 := hφdiff.comp x hshift
    rw [hcomp] at h1
    have heq : fderiv ℝ φ (shift x) = fderiv ℝ φ x := (by simpa using h1.fderiv : fderiv ℝ φ x = _).symm
    exact congrArg (fun L => L (Pi.single i (1 : ℝ))) heq

lemma insertNth_eq_add_smul {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    i.insertNth (α := fun _ => ℝ) t y =
      i.insertNth (α := fun _ => ℝ) 0 y + t • Pi.single (M := fun _ => ℝ) i (1 : ℝ) := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [Fin.insertNth_apply_same, Pi.single_eq_same]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    simp [Fin.insertNth_apply_succAbove]

lemma torusFourierCoeff_partialDeriv {d : ℕ} {φ : (Fin d → ℝ) → ℂ} (hφ : SmoothPeriodic φ)
    (i : Fin d) (v : Fin d → ℤ) :
    torusFourierCoeff (partialDeriv i φ) v =
      (2 * Real.pi * Complex.I * (v i : ℂ)) * torusFourierCoeff φ v := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [torusFourierCoeff_eq_eTerm, torusFourierCoeff_eq_eTerm]
    have hInt1 : IntegrableOn (fun x => partialDeriv i φ x * eTerm (-v) x)
        (unitCube (n + 1)) volume :=
      ((smoothPeriodic_continuous (smoothPeriodic_partialDeriv hφ i)).mul
        (smoothPeriodic_continuous (eTerm_smoothPeriodic (-v)))).continuousOn.integrableOn_compact
        (isCompact_unitCube (n + 1))
    have hInt2 : IntegrableOn (fun x => φ x * eTerm (-v) x)
        (unitCube (n + 1)) volume :=
      ((smoothPeriodic_continuous hφ).mul
        (smoothPeriodic_continuous (eTerm_smoothPeriodic (-v)))).continuousOn.integrableOn_compact
        (isCompact_unitCube (n + 1))
    rw [setIntegral_unitCube_piFinSuccAbove i _ hInt1,
      setIntegral_unitCube_piFinSuccAbove i _ hInt2,
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_unitCube n) fun y _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    let u : ℝ → ℂ := fun t => φ (i.insertNth t y)
    let w : ℝ → ℂ := fun t => eTerm (-v) (i.insertNth t y)
    have hdu : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt u (partialDeriv i φ (i.insertNth t y)) t := by
      intro t _
      have hins : HasDerivAt (fun s : ℝ => i.insertNth (α := fun _ => ℝ) s y)
          (Pi.single (M := fun _ : Fin (n + 1) => ℝ) i (1 : ℝ)) t := by
        have hfun : (fun s : ℝ => i.insertNth (α := fun _ => ℝ) s y) =
            fun s => i.insertNth (α := fun _ => ℝ) 0 y + s • Pi.single (M := fun _ => ℝ) i (1 : ℝ) :=
          funext (insertNth_eq_add_smul i y)
        rw [hfun]
        simpa using ((hasDerivAt_id t).smul_const
          (Pi.single (M := fun _ : Fin (n + 1) => ℝ) i (1 : ℝ))).const_add
          (i.insertNth (α := fun _ => ℝ) 0 y)
      have hφt := (hφ.1.differentiable (by simp) (i.insertNth t y)).hasFDerivAt
      exact hφt.comp_hasDerivAt t hins
    have hdw : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt w (-(2 * Real.pi * Complex.I * (v i : ℂ)) * w t) t := by
      intro t _
      have hw_eq : w = fun s : ℝ =>
          Complex.exp (-2 * Real.pi * Complex.I * (v i : ℂ) * (s : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ k : Fin n, (v (i.succAbove k) : ℂ) * (y k : ℂ)) := by
        ext s
        simp only [w, eTerm, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
          ← Complex.exp_add]
        congr 1
        rw [Fin.sum_univ_succAbove _ i]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        ring
      rw [hw_eq]
      have h1 : HasDerivAt (fun s : ℝ => (-2 * Real.pi * Complex.I * (v i : ℂ)) * (s : ℂ))
          (-2 * Real.pi * Complex.I * (v i : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
          (-2 * Real.pi * Complex.I * (v i : ℂ))
      have h2 := h1.cexp.mul_const
        (Complex.exp (-2 * Real.pi * Complex.I *
          ∑ k : Fin n, (v (i.succAbove k) : ℂ) * (y k : ℂ)))
      convert h2 using 1
      ring
    have hins_cont : Continuous (fun t : ℝ => i.insertNth (α := fun _ => ℝ) t y) := by
      have hfun : (fun t : ℝ => i.insertNth (α := fun _ => ℝ) t y) =
          fun t => i.insertNth (α := fun _ => ℝ) 0 y + t • Pi.single (M := fun _ => ℝ) i (1 : ℝ) :=
        funext (insertNth_eq_add_smul i y)
      rw [hfun]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hu'_cont : Continuous (fun t : ℝ => partialDeriv i φ (i.insertNth t y)) :=
      (smoothPeriodic_continuous (smoothPeriodic_partialDeriv hφ i)).comp hins_cont
    have hw'_cont : Continuous (fun t : ℝ => -(2 * Real.pi * Complex.I * (v i : ℂ)) * w t) :=
      continuous_const.mul ((smoothPeriodic_continuous (eTerm_smoothPeriodic (-v))).comp hins_cont)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1) hdu hdw
      (hu'_cont.intervalIntegrable 0 1) (hw'_cont.intervalIntegrable 0 1)
    have hper : u 1 * w 1 - u 0 * w 0 = 0 := by
      have hins1 : i.insertNth (α := fun _ => ℝ) (1 : ℝ) y = fun j =>
          i.insertNth (α := fun _ => ℝ) (0 : ℝ) y j +
          ((Pi.single (M := fun _ : Fin (n + 1) => ℤ) i (1 : ℤ) j : ℤ) : ℝ) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [Fin.insertNth_apply_same, Pi.single_eq_same]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          simp [Fin.insertNth_apply_succAbove]
      have hu1 : u 1 = u 0 := by
        change φ (i.insertNth 1 y) = φ (i.insertNth 0 y)
        rw [hins1]; exact hφ.2 _ _
      have hw1 : w 1 = w 0 := by
        change eTerm (-v) (i.insertNth 1 y) = eTerm (-v) (i.insertNth 0 y)
        rw [hins1]; exact eTerm_periodic (-v) _ _
      rw [hu1, hw1, sub_self]
    rw [hper, zero_sub] at hibp
    have hsym : ∫ t in (0 : ℝ)..1, partialDeriv i φ (i.insertNth t y) * w t =
        -(∫ t in (0 : ℝ)..1, u t * (-(2 * Real.pi * Complex.I * (v i : ℂ)) * w t)) := by
      rw [hibp, neg_neg]
    rw [hsym, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [u, w]
    ring

/-- The differential operator `L_i φ = φ - (1 / (4π²)) ∂_i² φ`, which multiplies the
`v`-th Fourier coefficient by `1 + (v i)²`. -/
def coordEllipticOp {d : ℕ} (i : Fin d) (φ : (Fin d → ℝ) → ℂ) : (Fin d → ℝ) → ℂ :=
  fun x => φ x - ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * partialDeriv i (partialDeriv i φ) x

lemma smoothPeriodic_coordEllipticOp {d : ℕ} {φ : (Fin d → ℝ) → ℂ} (hφ : SmoothPeriodic φ)
    (i : Fin d) : SmoothPeriodic (coordEllipticOp i φ) :=
  smoothPeriodic_sub hφ (smoothPeriodic_const_mul _
    (smoothPeriodic_partialDeriv (smoothPeriodic_partialDeriv hφ i) i))

lemma torusFourierCoeff_add {d : ℕ} {φ ψ : (Fin d → ℝ) → ℂ}
    (hφ : SmoothPeriodic φ) (hψ : SmoothPeriodic ψ) (v : Fin d → ℤ) :
    torusFourierCoeff (φ + ψ) v = torusFourierCoeff φ v + torusFourierCoeff ψ v := by
  simp only [torusFourierCoeff_eq_eTerm, Pi.add_apply, add_mul]
  exact MeasureTheory.integral_add
    (((smoothPeriodic_continuous hφ).mul
      (smoothPeriodic_continuous (eTerm_smoothPeriodic (-v)))).continuousOn.integrableOn_compact
      (isCompact_unitCube d))
    (((smoothPeriodic_continuous hψ).mul
      (smoothPeriodic_continuous (eTerm_smoothPeriodic (-v)))).continuousOn.integrableOn_compact
      (isCompact_unitCube d))

lemma torusFourierCoeff_sub {d : ℕ} {φ ψ : (Fin d → ℝ) → ℂ}
    (hφ : SmoothPeriodic φ) (hψ : SmoothPeriodic ψ) (v : Fin d → ℤ) :
    torusFourierCoeff (φ - ψ) v = torusFourierCoeff φ v - torusFourierCoeff ψ v := by
  simp only [torusFourierCoeff_eq_eTerm, Pi.sub_apply, sub_mul]
  exact MeasureTheory.integral_sub
    (((smoothPeriodic_continuous hφ).mul
      (smoothPeriodic_continuous (eTerm_smoothPeriodic (-v)))).continuousOn.integrableOn_compact
      (isCompact_unitCube d))
    (((smoothPeriodic_continuous hψ).mul
      (smoothPeriodic_continuous (eTerm_smoothPeriodic (-v)))).continuousOn.integrableOn_compact
      (isCompact_unitCube d))

lemma torusFourierCoeff_const_mul {d : ℕ} (c : ℂ) (φ : (Fin d → ℝ) → ℂ) (v : Fin d → ℤ) :
    torusFourierCoeff (fun x => c * φ x) v = c * torusFourierCoeff φ v := by
  simp only [torusFourierCoeff_eq_eTerm, mul_assoc]
  exact MeasureTheory.integral_const_mul c _

lemma torusFourierCoeff_coordEllipticOp {d : ℕ} {φ : (Fin d → ℝ) → ℂ} (hφ : SmoothPeriodic φ)
    (i : Fin d) (v : Fin d → ℤ) :
    torusFourierCoeff (coordEllipticOp i φ) v =
      (1 + ((v i : ℝ) : ℂ) ^ 2) * torusFourierCoeff φ v := by
  have h1 : coordEllipticOp i φ =
      φ - (fun x => ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * partialDeriv i (partialDeriv i φ) x) := rfl
  rw [h1, torusFourierCoeff_sub hφ (smoothPeriodic_const_mul _
      (smoothPeriodic_partialDeriv (smoothPeriodic_partialDeriv hφ i) i)),
    torusFourierCoeff_const_mul, torusFourierCoeff_partialDeriv (smoothPeriodic_partialDeriv hφ i) i v,
    torusFourierCoeff_partialDeriv hφ i v]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  have hsq : (2 * (Real.pi : ℂ) * Complex.I * (v i : ℂ)) * (2 * Real.pi * Complex.I * (v i : ℂ)) =
      -(4 * Real.pi ^ 2 * (v i : ℂ) ^ 2) := by
    have hI : Complex.I * Complex.I = -1 := by simp
    calc (2 * (Real.pi : ℂ) * Complex.I * (v i : ℂ)) * (2 * Real.pi * Complex.I * (v i : ℂ))
        = (Complex.I * Complex.I) * (4 * Real.pi ^ 2 * (v i : ℂ) ^ 2) := by ring
      _ = -(4 * Real.pi ^ 2 * (v i : ℂ) ^ 2) := by rw [hI]; ring
  rw [← mul_assoc (2 * (Real.pi : ℂ) * Complex.I * (v i : ℂ)), hsq]
  field_simp [hpi]
  ring

lemma exists_smoothPeriodic_elliptic_prod {d : ℕ} {φ : (Fin d → ℝ) → ℂ} (hφ : SmoothPeriodic φ) :
    ∃ ψ : (Fin d → ℝ) → ℂ, SmoothPeriodic ψ ∧
      ∀ v : Fin d → ℤ, torusFourierCoeff ψ v =
        (∏ i : Fin d, (1 + ((v i : ℝ) : ℂ) ^ 2)) * torusFourierCoeff φ v := by
  suffices h : ∀ (s : Finset (Fin d)),
      ∃ ψ : (Fin d → ℝ) → ℂ, SmoothPeriodic ψ ∧
        ∀ v : Fin d → ℤ, torusFourierCoeff ψ v =
          (∏ i ∈ s, (1 + ((v i : ℝ) : ℂ) ^ 2)) * torusFourierCoeff φ v from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨φ, hφ, fun v => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨ψ, hψ, hcoeff⟩ := ih
    refine ⟨coordEllipticOp i ψ, smoothPeriodic_coordEllipticOp hψ i, fun v => ?_⟩
    rw [torusFourierCoeff_coordEllipticOp hψ i v, hcoeff v, Finset.prod_insert hi, mul_assoc]

lemma summable_inv_one_add_sq_int : Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ => (1 + (n : ℝ) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
      have := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
      simp at this ⊢
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (h2.add (summable_of_ne_finset_zero (s := {0}) (f := fun n : ℕ => if n = 0 then (1 : ℝ) else 0)
        (fun b hb => ite_eq_right_iff.mpr fun h => absurd (by simpa using h) hb)))
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte, add_zero]
      gcongr
      linarith
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by simp [hnat]⟩

lemma summable_prod_inv_one_add_sq (d : ℕ) :
    Summable (fun v : Fin d → ℤ => ∏ i : Fin d, (1 + (v i : ℝ) ^ 2)⁻¹) := by
  induction d with
  | zero =>
    exact (hasSum_fintype _).summable
  | succ n ih =>
    have hmul : Summable (fun p : ℤ × (Fin n → ℤ) =>
        (1 + (p.1 : ℝ) ^ 2)⁻¹ * ∏ j : Fin n, (1 + (p.2 j : ℝ) ^ 2)⁻¹) :=
      Summable.mul_of_nonneg summable_inv_one_add_sq_int ih
        (fun _ => by positivity) (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
    let e : (Fin (n + 1) → ℤ) ≃ ℤ × (Fin n → ℤ) :=
      { toFun := fun v => (v 0, fun j => v j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun v => by
          ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p => by
          ext <;> simp }
    rw [← e.symm.summable_iff]
    refine hmul.congr fun p => ?_
    simp only [e, Equiv.coe_fn_symm_mk, Function.comp_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]

lemma smoothPeriodic_summable_norm_torusFourierCoeff {d : ℕ} {φ : (Fin d → ℝ) → ℂ}
    (hφ : SmoothPeriodic φ) :
    Summable (fun v : Fin d → ℤ => ‖torusFourierCoeff φ v‖) := by
  obtain ⟨ψ, hψ, hcoeff⟩ := exists_smoothPeriodic_elliptic_prod hφ
  obtain ⟨M, hM⟩ := (isCompact_unitCube d).exists_bound_of_continuousOn
    (smoothPeriodic_continuous hψ).continuousOn
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_)
    ((summable_prod_inv_one_add_sq d).mul_left (max M 0))
  have hψv : ‖torusFourierCoeff ψ v‖ ≤ max M 0 := by
    rw [torusFourierCoeff_eq_eTerm]
    calc ‖∫ x in unitCube d, ψ x * eTerm (-v) x‖
        ≤ ∫ x in unitCube d, ‖ψ x * eTerm (-v) x‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _ in unitCube d, max M 0 := by
          refine MeasureTheory.setIntegral_mono_on ?_
            (integrableOn_const (hs := by rw [volume_unitCube]; exact ENNReal.one_ne_top))
            (measurableSet_unitCube d) fun x hx => ?_
          · exact ((smoothPeriodic_continuous hψ).mul
              (smoothPeriodic_continuous (eTerm_smoothPeriodic (-v)))).norm.continuousOn.integrableOn_compact
              (isCompact_unitCube d)
          · rw [norm_mul, norm_eTerm, mul_one]
            exact (hM x hx).trans (le_max_left _ _)
      _ = max M 0 := by simp [volume_real_unitCube]
  have hprod_pos : 0 < ∏ i : Fin d, (1 + (v i : ℝ) ^ 2) :=
    Finset.prod_pos fun i _ => by positivity
  have hnorm_prod : ‖∏ i : Fin d, (1 + ((v i : ℝ) : ℂ) ^ 2)‖ =
      ∏ i : Fin d, (1 + (v i : ℝ) ^ 2) := by
    rw [norm_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : (1 + ((v i : ℝ) : ℂ) ^ 2) = ((1 + (v i : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hrel : ‖torusFourierCoeff ψ v‖ =
      (∏ i : Fin d, (1 + (v i : ℝ) ^ 2)) * ‖torusFourierCoeff φ v‖ := by
    rw [hcoeff v, norm_mul, hnorm_prod]
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ hprod_pos, mul_comm, ← hrel]
  exact hψv

/-- The Wiener algebra norm `‖φ‖_A = ∑_{v ∈ ℤ^d} |φ̂(v)|`. -/
def wienerNorm {d : ℕ} (φ : (Fin d → ℝ) → ℂ) : ℝ :=
  ∑' v : Fin d → ℤ, ‖torusFourierCoeff φ v‖

lemma summable_arrayPairing_term {d : ℕ} {a : (Fin d → ℤ) → ℤ} {B : ℕ}
    (hB : ∀ v, |a v| ≤ (B : ℤ)) {φ : (Fin d → ℝ) → ℂ} (hφ : SmoothPeriodic φ) :
    Summable (fun v : Fin d → ℤ => (a v : ℂ) * torusFourierCoeff φ (-v)) := by
  refine Summable.of_norm ?_
  have hneg : Summable (fun v : Fin d → ℤ => ‖torusFourierCoeff φ (-v)‖) :=
    (Equiv.neg (Fin d → ℤ)).summable_iff.mpr (smoothPeriodic_summable_norm_torusFourierCoeff hφ)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_) (hneg.mul_left (B : ℝ))
  rw [norm_mul]
  have ha : ‖(a v : ℂ)‖ ≤ (B : ℝ) := by
    rw [Complex.norm_intCast]
    exact_mod_cast hB v
  gcongr

lemma norm_arrayPairing_le {d : ℕ} {a : (Fin d → ℤ) → ℤ} {B : ℕ}
    (hB : ∀ v, |a v| ≤ (B : ℤ)) {φ : (Fin d → ℝ) → ℂ} (hφ : SmoothPeriodic φ) :
    ‖arrayPairing a φ‖ ≤ (B : ℝ) * wienerNorm φ := by
  unfold arrayPairing wienerNorm
  have hneg : Summable (fun v : Fin d → ℤ => ‖torusFourierCoeff φ (-v)‖) :=
    (Equiv.neg (Fin d → ℤ)).summable_iff.mpr (smoothPeriodic_summable_norm_torusFourierCoeff hφ)
  have hterm : Summable (fun v : Fin d → ℤ => ‖(a v : ℂ) * torusFourierCoeff φ (-v)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_) (hneg.mul_left (B : ℝ))
    rw [norm_mul, Complex.norm_intCast]
    have ha : (|a v| : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB v
    gcongr
  calc ‖∑' v : Fin d → ℤ, (a v : ℂ) * torusFourierCoeff φ (-v)‖
      ≤ ∑' v : Fin d → ℤ, ‖(a v : ℂ) * torusFourierCoeff φ (-v)‖ :=
        norm_tsum_le_tsum_norm hterm
    _ ≤ ∑' v : Fin d → ℤ, (B : ℝ) * ‖torusFourierCoeff φ (-v)‖ := by
        refine hterm.tsum_le_tsum (fun v => ?_) (hneg.mul_left (B : ℝ))
        rw [norm_mul, Complex.norm_intCast]
        have ha : (|a v| : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB v
        gcongr
    _ = (B : ℝ) * ∑' v : Fin d → ℤ, ‖torusFourierCoeff φ (-v)‖ := tsum_mul_left
    _ = (B : ℝ) * ∑' v : Fin d → ℤ, ‖torusFourierCoeff φ v‖ := by
        congr 1
        exact Equiv.tsum_eq (Equiv.neg (Fin d → ℤ)) (fun v => ‖torusFourierCoeff φ v‖)

lemma arrayPairing_add {d : ℕ} {a : (Fin d → ℤ) → ℤ} {B : ℕ}
    (hB : ∀ v, |a v| ≤ (B : ℤ)) {φ ψ : (Fin d → ℝ) → ℂ}
    (hφ : SmoothPeriodic φ) (hψ : SmoothPeriodic ψ) :
    arrayPairing a (φ + ψ) = arrayPairing a φ + arrayPairing a ψ := by
  unfold arrayPairing
  simp_rw [torusFourierCoeff_add hφ hψ, mul_add]
  exact (summable_arrayPairing_term hB hφ).tsum_add (summable_arrayPairing_term hB hψ)

lemma arrayPairing_const_mul {d : ℕ} (a : (Fin d → ℤ) → ℤ) (c : ℂ) (φ : (Fin d → ℝ) → ℂ) :
    arrayPairing a (fun x => c * φ x) = c * arrayPairing a φ := by
  unfold arrayPairing
  simp_rw [torusFourierCoeff_const_mul, mul_left_comm (a _ : ℂ) c]
  exact tsum_mul_left

lemma arrayPairing_finset_sum {d : ℕ} {ι : Type*} {a : (Fin d → ℤ) → ℤ} {B : ℕ}
    (hB : ∀ v, |a v| ≤ (B : ℤ)) (s : Finset ι) (f : ι → (Fin d → ℝ) → ℂ)
    (hf : ∀ i ∈ s, SmoothPeriodic (f i)) :
    arrayPairing a (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, arrayPairing a (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [arrayPairing, torusFourierCoeff]
  | @insert j s hj ih =>
    have hsum : (fun x => ∑ i ∈ insert j s, f i x) = f j + (fun x => ∑ i ∈ s, f i x) := by
      ext x; simp [Finset.sum_insert hj]
    rw [hsum, arrayPairing_add hB (hf j (Finset.mem_insert_self _ _))
      (smoothPeriodic_finset_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hj]

lemma arrayPairing_eTerm {d : ℕ} (a : (Fin d → ℤ) → ℤ) (w : Fin d → ℤ) :
    arrayPairing a (eTerm w) = (a (-w) : ℂ) := by
  unfold arrayPairing
  simp_rw [torusFourierCoeff_eTerm]
  have : ∀ v : Fin d → ℤ, (a v : ℂ) * (if w = -v then (1 : ℂ) else 0) =
      if v = -w then (a (-w) : ℂ) else 0 := by
    intro v
    by_cases h : v = -w
    · subst h; simp
    · have h' : w ≠ -v := fun heq => h (by rw [heq, neg_neg])
      simp [h, h']
  simp_rw [this]
  simp

/-! ## Section 3: 1D Periodic Cutoff `perBump`, 1D Wiener Bounds, and 1D Fourier Inversion -/

/-- Fixed `C^∞` bump on `ℝ` equal to `1` on `[-1/8, 1/8]` and `0` outside `(-1/4, 1/4)`. -/
def stdBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

lemma stdBump_one_of_abs_le {u : ℝ} (hu : |u| ≤ 1 / 8) : stdBump u = 1 :=
  stdBump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, stdBump] using hu)

lemma stdBump_zero_of_abs_ge {u : ℝ} (hu : 1 / 4 ≤ |u|) : stdBump u = 0 :=
  stdBump.zero_of_le_dist (by simpa [Real.dist_eq, stdBump] using hu)

/-- `1`-periodic scaled bump `t ↦ stdBump ((t - round t) / ε)`. -/
def perBump (ε : ℝ) (t : ℝ) : ℂ :=
  ((stdBump ((t - (round t : ℝ)) / ε) : ℝ) : ℂ)

/-- Real-valued `1`-periodic scaled bump. -/
def perBumpReal (ε : ℝ) (t : ℝ) : ℝ :=
  stdBump ((t - (round t : ℝ)) / ε)

lemma perBump_eq_ofReal (ε t : ℝ) : perBump ε t = (perBumpReal ε t : ℂ) := rfl

lemma perBump_periodic (ε : ℝ) (t : ℝ) (m : ℤ) : perBump ε (t + (m : ℝ)) = perBump ε t := by
  unfold perBump
  rw [round_add_intCast]
  push_cast
  ring_nf

lemma perBumpReal_periodic (ε : ℝ) (t : ℝ) (m : ℤ) : perBumpReal ε (t + (m : ℝ)) = perBumpReal ε t := by
  unfold perBumpReal
  rw [round_add_intCast]
  push_cast
  ring_nf

lemma perBump_periodic_one (ε : ℝ) : Function.Periodic (perBump ε) 1 := by
  intro t
  simpa using perBump_periodic ε t 1

lemma round_eq_of_abs_sub_lt_half {t : ℝ} {m : ℤ} (h : |t - (m : ℝ)| < 1 / 2) :
    round t = m := by
  have h1 : |t - (round t : ℝ)| ≤ 1 / 2 := abs_sub_round t
  have h2 : |((round t : ℝ) - (m : ℝ))| < 1 := by
    calc |((round t : ℝ) - (m : ℝ))|
        = |(t - (m : ℝ)) - (t - (round t : ℝ))| := by ring_nf
      _ ≤ |t - (m : ℝ)| + |t - (round t : ℝ)| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := by linarith
      _ = 1 := by norm_num
  have h3 : |round t - m| < (1 : ℤ) := by
    have : ((|round t - m| : ℤ) : ℝ) < 1 := by
      simpa [Int.cast_abs, Int.cast_sub] using h2
    exact_mod_cast this
  rw [abs_lt] at h3
  omega

lemma perBump_one_of_near_int {ε t : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {m : ℤ}
    (ht : |t - (m : ℝ)| ≤ ε / 8) : perBump ε t = 1 := by
  have hm : round t = m := round_eq_of_abs_sub_lt_half (by linarith)
  unfold perBump
  rw [hm]
  have habs : |(t - (m : ℝ)) / ε| ≤ 1 / 8 := by
    rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
    linarith
  simp [stdBump_one_of_abs_le habs]

lemma perBumpReal_one_of_near_int {ε t : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {m : ℤ}
    (ht : |t - (m : ℝ)| ≤ ε / 8) : perBumpReal ε t = 1 :=
  Complex.ofReal_injective (by simpa [perBump_eq_ofReal] using perBump_one_of_near_int hε hε1 ht)

lemma perBump_ne_zero_imp {ε t : ℝ} (hε : 0 < ε) (ht : perBump ε t ≠ 0) :
    |t - (round t : ℝ)| < ε / 4 := by
  by_contra hle
  have hge : ε / 4 ≤ |t - (round t : ℝ)| := not_lt.mp hle
  have habs : 1 / 4 ≤ |(t - (round t : ℝ)) / ε| := by
    rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]
    linarith
  apply ht
  unfold perBump
  simp [stdBump_zero_of_abs_ge habs]

lemma perBumpReal_ne_zero_imp {ε t : ℝ} (hε : 0 < ε) (ht : perBumpReal ε t ≠ 0) :
    |t - (round t : ℝ)| < ε / 4 :=
  perBump_ne_zero_imp hε (by simpa [perBump_eq_ofReal] using ht)

lemma perBump_eq_stdBump_on_Ioo {ε t : ℝ} (ht1 : -(1 / 2 : ℝ) < t) (ht2 : t < 1 / 2) :
    perBump ε t = ((stdBump (t / ε) : ℝ) : ℂ) := by
  have hm : round t = 0 := round_eq_of_abs_sub_lt_half (by rw [Int.cast_zero, sub_zero, abs_lt]; exact ⟨ht1, ht2⟩)
  unfold perBump
  simp [hm]

lemma perBumpReal_contDiff {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ContDiff ℝ ∞ (perBumpReal ε) := by
  rw [contDiff_iff_contDiffAt]
  intro t₀
  have hle := abs_sub_round t₀
  by_cases hlt : |t₀ - (round t₀ : ℝ)| < 1 / 2
  · have hev : perBumpReal ε =ᶠ[𝓝 t₀] fun t => stdBump ((t - (round t₀ : ℝ)) / ε) := by
      have hopen : IsOpen {t : ℝ | |t - (round t₀ : ℝ)| < 1 / 2} :=
        isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
      filter_upwards [hopen.mem_nhds hlt] with t ht
      unfold perBumpReal
      rw [round_eq_of_abs_sub_lt_half ht]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hcd : ContDiff ℝ ∞ (fun t : ℝ => stdBump ((t - (round t₀ : ℝ)) / ε)) :=
      stdBump.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)
    exact hcd.contDiffAt
  · have heq : |t₀ - (round t₀ : ℝ)| = 1 / 2 := le_antisymm hle (not_lt.mp hlt)
    have hhalf : ∀ m : ℤ, 1 / 2 ≤ |t₀ - (m : ℝ)| := by
      intro m
      rcases eq_or_eq_neg_of_abs_eq heq with hpos | hneg
      · have hdiff : t₀ - (m : ℝ) = ((round t₀ - m : ℤ) : ℝ) + 1 / 2 := by
          push_cast; linarith
        rw [hdiff]
        by_cases hk : (0 : ℤ) ≤ round t₀ - m
        · have : (0 : ℝ) ≤ ((round t₀ - m : ℤ) : ℝ) := by exact_mod_cast hk
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : ((round t₀ - m : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hk)
          rw [abs_of_nonpos (by linarith)]; linarith
      · have hdiff : t₀ - (m : ℝ) = ((round t₀ - m : ℤ) : ℝ) - 1 / 2 := by
          push_cast; linarith
        rw [hdiff]
        by_cases hk : (1 : ℤ) ≤ round t₀ - m
        · have : (1 : ℝ) ≤ ((round t₀ - m : ℤ) : ℝ) := by exact_mod_cast hk
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : ((round t₀ - m : ℤ) : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one (by omega)
          rw [abs_of_nonpos (by linarith)]; linarith
    have hev : perBumpReal ε =ᶠ[𝓝 t₀] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds t₀ (by norm_num : (0 : ℝ) < 1 / 8)] with t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have hdist : 3 / 8 < |t - (round t : ℝ)| := by
        have h1 := hhalf (round t)
        have h2 : |t₀ - (round t : ℝ)| ≤ |t₀ - t| + |t - (round t : ℝ)| := by
          simpa [sub_add_sub_cancel] using abs_add_le (t₀ - t) (t - (round t : ℝ))
        rw [abs_sub_comm] at ht
        linarith
      have habs : 1 / 4 ≤ |(t - (round t : ℝ)) / ε| := by
        rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]
        linarith
      unfold perBumpReal
      exact stdBump_zero_of_abs_ge habs
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma perBump_contDiff {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ContDiff ℝ ∞ (perBump ε) :=
  Complex.ofRealCLM.contDiff.comp (perBumpReal_contDiff hε hε1)

/-- 1D Fourier coefficient `c_n(f) = ∫_0^1 f(t) e^{-2π i n t} dt`. -/
def fourierCoeff1D (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1, f t * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))

lemma fourierCoeff1D_eq_Icc_neg_half {f : ℝ → ℂ} (hf : Function.Periodic f 1) (n : ℤ) :
    fourierCoeff1D f n =
      ∫ t in (-(1 / 2 : ℝ))..(1 / 2), f t * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
  unfold fourierCoeff1D
  have hper : Function.Periodic
      (fun t : ℝ => f t * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) 1 := by
    intro t
    dsimp only
    have he : Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * ((t + 1 : ℝ) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
      have h1 : -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((t + 1 : ℝ) : ℂ) =
          -2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hf t, he]
  have h := hper.intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
  have ha : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  have hb : (0 : ℝ) + 1 = 1 := by norm_num
  rw [ha, hb] at h
  exact h.symm

lemma fourier_ibp_bound {h : ℝ → ℂ} (hh : ContDiff ℝ 2 h)
    (hsupp : ∀ u : ℝ, 1 / 4 ≤ |u| → h u = 0)
    {C0 C2 : ℝ} (hC0_nn : 0 ≤ C0) (_hC2_nn : 0 ≤ C2)
    (hC0 : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ‖h u‖ ≤ C0)
    (hC2 : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ‖deriv (deriv h) u‖ ≤ C2)
    (ξ : ℝ) :
    ‖∫ u in (-(1 / 2 : ℝ))..(1 / 2), h u * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ))‖ ≤
      2 * max C0 (C2 / (2 * Real.pi) ^ 2) / (1 + ξ ^ 2) := by
  have hb0 : ‖∫ u in (-(1 / 2 : ℝ))..(1 / 2),
      h u * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ))‖ ≤ C0 := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(1 / 2 : ℝ)) (b := 1 / 2)
      (C := C0) (f := fun u : ℝ => h u * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ)))
      fun u hu => by
        rw [Set.uIoc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)] at hu
        rw [norm_mul]
        have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ))‖ = 1 := by
          rw [show -2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (u : ℂ) =
              ((-2 * Real.pi * ξ * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hexp, mul_one]
        exact hC0 u ⟨le_of_lt hu.1, hu.2⟩
    have hlen : |(1 / 2 : ℝ) - -(1 / 2 : ℝ)| = 1 := by norm_num
    rw [hlen, mul_one] at hnorm
    exact hnorm
  by_cases hξ1 : |ξ| ≤ 1
  · have hden : 1 + ξ ^ 2 ≤ 2 := by
      have : ξ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hξ1]
      linarith
    calc ‖∫ u in (-(1 / 2 : ℝ))..(1 / 2), h u * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ))‖
        ≤ C0 := hb0
      _ ≤ max C0 (C2 / (2 * Real.pi) ^ 2) := le_max_left _ _
      _ = 2 * max C0 (C2 / (2 * Real.pi) ^ 2) / 2 := by ring
      _ ≤ 2 * max C0 (C2 / (2 * Real.pi) ^ 2) / (1 + ξ ^ 2) := by
          gcongr
  · have hξgt : 1 < |ξ| := not_le.mp hξ1
    have hξne : ξ ≠ 0 := by intro h0; subst h0; simp at hξgt; linarith
    set c : ℂ := 2 * Real.pi * Complex.I * (ξ : ℂ)
    have hcne : c ≠ 0 := by
      simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hξne]
    have hzero_end : ∀ u : ℝ, 1 / 4 < |u| → h u = 0 ∧ deriv h u = 0 := by
      intro u hu
      have hopen : IsOpen {x : ℝ | 1 / 4 < |x|} := isOpen_lt continuous_const continuous_abs
      have hev : h =ᶠ[𝓝 u] 0 := by
        filter_upwards [hopen.mem_nhds hu] with x hx
        exact hsupp x (le_of_lt hx)
      exact ⟨hsupp u (le_of_lt hu), by rw [hev.deriv_eq]; simp⟩
    have h1 : h (1 / 2) = 0 ∧ deriv h (1 / 2) = 0 := hzero_end (1 / 2) (by norm_num)
    have h2 : h (-(1 / 2)) = 0 ∧ deriv h (-(1 / 2)) = 0 := hzero_end (-(1 / 2)) (by norm_num)
    have ⟨hdiff1, _, hcd1⟩ := (contDiff_succ_iff_deriv (n := 1)).mp hh
    have ⟨hdiff2, _, hcd2⟩ := (contDiff_succ_iff_deriv (n := 0)).mp hcd1
    have hcont2 : Continuous (deriv (deriv h)) := hcd2.continuous
    have hexp_deriv : ∀ u : ℝ,
        HasDerivAt (fun s : ℝ => -Complex.exp (-c * (s : ℂ)) / c)
          (Complex.exp (-c * (u : ℂ))) u := by
      intro u
      have ha : HasDerivAt (fun s : ℝ => (-c) * (s : ℂ)) (-c) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-c)
      have hb := ha.cexp.neg.div_const c
      convert hb using 1
      field_simp [hcne]
    have hibp1 : ∫ u in (-(1 / 2 : ℝ))..(1 / 2), h u * Complex.exp (-c * (u : ℂ)) =
        (1 / c) * ∫ u in (-(1 / 2 : ℝ))..(1 / 2), deriv h u * Complex.exp (-c * (u : ℂ)) := by
      have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -(1 / 2 : ℝ)) (b := 1 / 2)
        (fun u _ => (hdiff1 u).hasDerivAt)
        (fun u _ => hexp_deriv u)
        (hcd1.continuous.intervalIntegrable (-(1 / 2 : ℝ)) (1 / 2))
        ((by fun_prop : Continuous fun u : ℝ => Complex.exp (-c * (u : ℂ))).intervalIntegrable
          (-(1 / 2 : ℝ)) (1 / 2))
      rw [h1.1, h2.1] at hi
      simp only [zero_mul, sub_zero, zero_sub] at hi
      rw [hi, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ => ?_
      ring
    have hibp2 : ∫ u in (-(1 / 2 : ℝ))..(1 / 2), deriv h u * Complex.exp (-c * (u : ℂ)) =
        (1 / c) * ∫ u in (-(1 / 2 : ℝ))..(1 / 2), deriv (deriv h) u * Complex.exp (-c * (u : ℂ)) := by
      have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -(1 / 2 : ℝ)) (b := 1 / 2)
        (fun u _ => (hdiff2 u).hasDerivAt)
        (fun u _ => hexp_deriv u)
        (hcont2.intervalIntegrable (-(1 / 2 : ℝ)) (1 / 2))
        ((by fun_prop : Continuous fun u : ℝ => Complex.exp (-c * (u : ℂ))).intervalIntegrable
          (-(1 / 2 : ℝ)) (1 / 2))
      rw [h1.2, h2.2] at hi
      simp only [zero_mul, sub_zero, zero_sub] at hi
      rw [hi, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ => ?_
      ring
    have heq_int : ∫ u in (-(1 / 2 : ℝ))..(1 / 2),
        h u * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ)) =
        (1 / c) * ((1 / c) * ∫ u in (-(1 / 2 : ℝ))..(1 / 2),
          deriv (deriv h) u * Complex.exp (-c * (u : ℂ))) := by
      have harg : ∀ u : ℝ, -2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (u : ℂ) = -c * (u : ℂ) := by
        intro u; simp only [c]; ring
      simp_rw [harg]
      rw [hibp1, hibp2]
    have hb2 : ‖∫ u in (-(1 / 2 : ℝ))..(1 / 2),
        deriv (deriv h) u * Complex.exp (-c * (u : ℂ))‖ ≤ C2 := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(1 / 2 : ℝ)) (b := 1 / 2)
        (C := C2) (f := fun u : ℝ => deriv (deriv h) u * Complex.exp (-c * (u : ℂ)))
        fun u hu => by
          rw [Set.uIoc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)] at hu
          rw [norm_mul]
          have hexp : ‖Complex.exp (-c * (u : ℂ))‖ = 1 := by
            rw [show -c * (u : ℂ) = ((-2 * Real.pi * ξ * u : ℝ) : ℂ) * Complex.I by
                simp only [c]; push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          rw [hexp, mul_one]
          exact hC2 u ⟨le_of_lt hu.1, hu.2⟩
      have hlen : |(1 / 2 : ℝ) - -(1 / 2 : ℝ)| = 1 := by norm_num
      rw [hlen, mul_one] at hnorm
      exact hnorm
    have hnormc : ‖c‖ = 2 * Real.pi * |ξ| := by
      simp only [c, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one, Real.norm_eq_abs]
    have hnorm_bound : ‖∫ u in (-(1 / 2 : ℝ))..(1 / 2),
        h u * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ))‖ ≤
        (C2 / (2 * Real.pi) ^ 2) / ξ ^ 2 := by
      rw [heq_int, norm_mul, norm_mul, norm_div, norm_one, hnormc]
      have hsq : (2 * Real.pi * |ξ|) * (2 * Real.pi * |ξ|) = (2 * Real.pi) ^ 2 * ξ ^ 2 := by
        rw [mul_mul_mul_comm, ← sq, ← sq, sq_abs]
      calc 1 / (2 * Real.pi * |ξ|) * (1 / (2 * Real.pi * |ξ|) *
              ‖∫ u in (-(1 / 2 : ℝ))..(1 / 2), deriv (deriv h) u * Complex.exp (-c * (u : ℂ))‖)
          ≤ 1 / (2 * Real.pi * |ξ|) * (1 / (2 * Real.pi * |ξ|) * C2) := by gcongr
        _ = C2 / ((2 * Real.pi * |ξ|) * (2 * Real.pi * |ξ|)) := by ring
        _ = (C2 / (2 * Real.pi) ^ 2) / ξ ^ 2 := by rw [hsq]; ring
    have hξsq : 1 ≤ ξ ^ 2 := by
      have : 1 < |ξ| ^ 2 := by nlinarith
      simpa [sq_abs] using this.le
    calc ‖∫ u in (-(1 / 2 : ℝ))..(1 / 2), h u * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ))‖
        ≤ (C2 / (2 * Real.pi) ^ 2) / ξ ^ 2 := hnorm_bound
      _ ≤ max C0 (C2 / (2 * Real.pi) ^ 2) / ξ ^ 2 := by gcongr; exact le_max_right _ _
      _ = 2 * max C0 (C2 / (2 * Real.pi) ^ 2) / (2 * ξ ^ 2) := by ring
      _ ≤ 2 * max C0 (C2 / (2 * Real.pi) ^ 2) / (1 + ξ ^ 2) := by
          gcongr
          linarith

lemma summable_and_tsum_scaled_lorentzian {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Summable (fun n : ℤ => ε / (1 + (ε * (n : ℝ)) ^ 2)) ∧
      (∑' n : ℤ, ε / (1 + (ε * (n : ℝ)) ^ 2)) ≤ 8 := by
  have hnat_part : ∀ N : ℕ, (∑ n ∈ Finset.range N, ε / (1 + (ε * (n : ℝ)) ^ 2)) ≤ 4 := by
    intro N
    set K : ℕ := ⌊1 / ε⌋₊ + 1
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hK_gt : 1 / ε < (K : ℝ) := by
      simpa [K] using Nat.lt_floor_add_one (1 / ε)
    have hK_le : (K : ℝ) ≤ 1 / ε + 1 := by
      have : (⌊1 / ε⌋₊ : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
      simp only [K, Nat.cast_add, Nat.cast_one]
      linarith
    have hsub : Finset.range N ⊆ Finset.range (K + 1) ∪ Finset.Ico (K + 1) (max (K + 1) N) := by
      intro n hn
      rw [Finset.mem_range] at hn
      by_cases h : n < K + 1
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
      · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨not_lt.mp h, lt_of_lt_of_le hn (le_max_right _ _)⟩)
    have hdisj : Disjoint (Finset.range (K + 1)) (Finset.Ico (K + 1) (max (K + 1) N)) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    have hle1 : ∑ n ∈ Finset.range N, ε / (1 + (ε * (n : ℝ)) ^ 2) ≤
        (∑ n ∈ Finset.range (K + 1), ε / (1 + (ε * (n : ℝ)) ^ 2)) +
        (∑ n ∈ Finset.Ico (K + 1) (max (K + 1) N), ε / (1 + (ε * (n : ℝ)) ^ 2)) := by
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hpart1 : ∑ n ∈ Finset.range (K + 1), ε / (1 + (ε * (n : ℝ)) ^ 2) ≤ 3 := by
      calc ∑ n ∈ Finset.range (K + 1), ε / (1 + (ε * (n : ℝ)) ^ 2)
          ≤ ∑ _ ∈ Finset.range (K + 1), ε := by
            refine Finset.sum_le_sum fun n _ => ?_
            exact div_le_self hε.le (by nlinarith)
        _ = ((K : ℝ) + 1) * ε := by simp [Finset.sum_const]
        _ ≤ (1 / ε + 2) * ε := by nlinarith
        _ = 1 + 2 * ε := by field_simp [hε.ne']
        _ ≤ 3 := by linarith
    have hpart2 : ∑ n ∈ Finset.Ico (K + 1) (max (K + 1) N), ε / (1 + (ε * (n : ℝ)) ^ 2) ≤ 1 := by
      have hterm : ∀ n ∈ Finset.Ico (K + 1) (max (K + 1) N),
          ε / (1 + (ε * (n : ℝ)) ^ 2) ≤
            (1 / ε) * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hn1 : 1 ≤ n := by omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
          have : 1 ≤ n - 1 := by omega
          positivity
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub hn1
        have h1 : ε / (1 + (ε * (n : ℝ)) ^ 2) ≤ ε / (ε * (n : ℝ)) ^ 2 := by
          gcongr; linarith
        have h2 : ε / (ε * (n : ℝ)) ^ 2 = (1 / ε) * (1 / (n : ℝ) ^ 2) := by
          field_simp [hε.ne', hn_pos.ne']
        have h3 : 1 / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
          rw [hcast]
          have : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
            field_simp [(by linarith : (n : ℝ) - 1 ≠ 0), hn_pos.ne']
            ring
          rw [this]
          exact div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
        calc ε / (1 + (ε * (n : ℝ)) ^ 2)
            ≤ (1 / ε) * (1 / (n : ℝ) ^ 2) := by rw [← h2]; exact h1
          _ ≤ (1 / ε) * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by gcongr
      calc ∑ n ∈ Finset.Ico (K + 1) (max (K + 1) N), ε / (1 + (ε * (n : ℝ)) ^ 2)
          ≤ ∑ n ∈ Finset.Ico (K + 1) (max (K + 1) N),
              (1 / ε) * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := Finset.sum_le_sum hterm
        _ = (1 / ε) * ∑ n ∈ Finset.Ico (K + 1) (max (K + 1) N),
              (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ (1 / ε) * (1 / (K : ℝ)) := by
            gcongr
            have htel : ∀ M : ℕ, K + 1 ≤ M →
                ∑ n ∈ Finset.Ico (K + 1) M, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
                  1 / (K : ℝ) - 1 / ((M - 1 : ℕ) : ℝ) := by
              intro M hM
              induction M with
              | zero => omega
              | succ m ih =>
                by_cases hm : K + 1 ≤ m
                · rw [Finset.sum_Ico_succ_top hm, ih hm]
                  simp only [Nat.add_sub_cancel]
                  ring
                · have hmeq : m = K := by omega
                  subst hmeq
                  simp
            rw [htel (max (K + 1) N) (le_max_left _ _)]
            have : (0 : ℝ) ≤ 1 / ((max (K + 1) N - 1 : ℕ) : ℝ) := by positivity
            linarith
        _ = 1 / (ε * (K : ℝ)) := by ring
        _ ≤ 1 := by
            rw [div_le_one (by positivity)]
            have := (div_lt_iff₀ hε).mp hK_gt
            linarith
    linarith
  have hnat_sum : Summable (fun n : ℕ => ε / (1 + (ε * (n : ℝ)) ^ 2)) :=
    summable_of_sum_range_le (fun _ => by positivity) hnat_part
  have hneg_sum : Summable (fun n : ℕ => ε / (1 + (ε * ((-(n : ℤ) : ℤ) : ℝ)) ^ 2)) := by
    simpa using hnat_sum
  have hint_sum : Summable (fun n : ℤ => ε / (1 + (ε * (n : ℝ)) ^ 2)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hnat_sum, hneg_sum⟩
  refine ⟨hint_sum, ?_⟩
  refine Real.tsum_le_of_sum_le (fun _ => by positivity) fun s => ?_
  set N : ℕ := s.sup Int.natAbs + 1
  set A : Finset ℤ := (Finset.range N).image (fun k : ℕ => (k : ℤ))
  set B : Finset ℤ := (Finset.range N).image (fun k : ℕ => -(k : ℤ))
  have hsplit : s ⊆ A ∪ B := by
    intro n hn
    have hlt : n.natAbs < N := Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) hn)
    by_cases h0 : 0 ≤ n
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n.natAbs, Finset.mem_range.mpr hlt,
        Int.natAbs_of_nonneg h0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n.natAbs, Finset.mem_range.mpr hlt, by
        have hlt0 : n < 0 := not_le.mp h0
        omega⟩)
  have hunion : (∑ n ∈ A ∪ B, ε / (1 + (ε * (n : ℝ)) ^ 2)) ≤
      (∑ n ∈ A, ε / (1 + (ε * (n : ℝ)) ^ 2)) + (∑ n ∈ B, ε / (1 + (ε * (n : ℝ)) ^ 2)) := by
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun n : ℤ => ε / (1 + (ε * (n : ℝ)) ^ 2))
    have hinter : 0 ≤ ∑ n ∈ A ∩ B, ε / (1 + (ε * (n : ℝ)) ^ 2) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  calc ∑ n ∈ s, ε / (1 + (ε * (n : ℝ)) ^ 2)
      ≤ ∑ n ∈ A ∪ B, ε / (1 + (ε * (n : ℝ)) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ => by positivity
    _ ≤ (∑ n ∈ A, ε / (1 + (ε * (n : ℝ)) ^ 2)) + (∑ n ∈ B, ε / (1 + (ε * (n : ℝ)) ^ 2)) := hunion
    _ = (∑ k ∈ Finset.range N, ε / (1 + (ε * (k : ℝ)) ^ 2)) +
        (∑ k ∈ Finset.range N, ε / (1 + (ε * (k : ℝ)) ^ 2)) := by
        simp only [A, B]
        rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
          Finset.sum_image (fun a _ b _ h => by omega)]
        simp
    _ ≤ 4 + 4 := add_le_add (hnat_part N) (hnat_part N)
    _ = 8 := by norm_num

lemma perBump_fourierCoeff1D_bound :
    ∃ M1 : ℝ, 1 ≤ M1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Summable (fun n : ℤ => ‖fourierCoeff1D (perBump ε) n‖) ∧
        (∑' n : ℤ, ‖fourierCoeff1D (perBump ε) n‖) ≤ M1 := by
  let h : ℝ → ℂ := fun u => (stdBump u : ℂ)
  have hh : ContDiff ℝ 2 h :=
    Complex.ofRealCLM.contDiff.comp (stdBump.contDiff (n := (2 : ℕ)))
  have hsupp : ∀ u : ℝ, 1 / 4 ≤ |u| → h u = 0 := fun u hu => by
    simp [h, stdBump_zero_of_abs_ge hu]
  have ⟨_, _, hcd1⟩ := (contDiff_succ_iff_deriv (n := 1)).mp hh
  have ⟨_, _, hcd2⟩ := (contDiff_succ_iff_deriv (n := 0)).mp hcd1
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn hcd2.continuous.continuousOn
  set C2' : ℝ := max C2 0
  set K : ℝ := 2 * max 1 (C2' / (2 * Real.pi) ^ 2)
  refine ⟨max (8 * K) 1, le_max_right _ _, fun ε hε hε1 => ?_⟩
  have hpt : ∀ n : ℤ, ‖fourierCoeff1D (perBump ε) n‖ ≤ K * (ε / (1 + (ε * (n : ℝ)) ^ 2)) := by
    intro n
    rw [fourierCoeff1D_eq_Icc_neg_half (perBump_periodic_one ε) n]
    have hcongr : ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
        perBump ε t * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) =
        ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
        h (t / ε) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ t ∂volume, t ∉ ({-(1 / 2 : ℝ), 1 / 2} : Set ℝ) := by
        rw [ae_iff]
        have hset : {t : ℝ | ¬ t ∉ ({-(1 / 2 : ℝ), 1 / 2} : Set ℝ)} = {-(1 / 2 : ℝ), 1 / 2} := by
          ext t; simp; tauto
        rw [hset]
        exact (Set.toFinite _).countable.measure_zero volume
      filter_upwards [hae] with t ht hmem
      rw [Set.uIoc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)] at hmem
      have hne : t ≠ 1 / 2 := fun heq => ht (by simp [heq])
      rw [perBump_eq_stdBump_on_Ioo hmem.1 (lt_of_le_of_ne hmem.2 hne)]
    rw [hcongr]
    have hshrink : ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
        h (t / ε) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) =
        ∫ t in (-(ε / 2))..(ε / 2),
        h (t / ε) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
      have hcont : Continuous (fun t : ℝ =>
          h (t / ε) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) :=
        (hh.continuous.comp (continuous_id.div_const ε)).mul (by fun_prop)
      have h1 := (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) (-(ε / 2)))
        (hcont.intervalIntegrable (μ := volume) (-(ε / 2)) (1 / 2))).symm
      have h2 := (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) (-(ε / 2)) (ε / 2))
        (hcont.intervalIntegrable (μ := volume) (ε / 2) (1 / 2))).symm
      have hleft : ∫ t in (-(1 / 2 : ℝ))..(-(ε / 2)),
          h (t / ε) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun t ht => ?_,
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le (by linarith : -(1 / 2 : ℝ) ≤ -(ε / 2))] at ht
        have habs : 1 / 4 ≤ |t / ε| := by
          rw [abs_div, abs_of_pos hε, le_div_iff₀ hε, abs_of_nonpos (by linarith [ht.2])]
          linarith [ht.2]
        simp [hsupp _ habs]
      have hright : ∫ t in (ε / 2)..(1 / 2 : ℝ),
          h (t / ε) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun t ht => ?_,
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le (by linarith : ε / 2 ≤ 1 / 2)] at ht
        have habs : 1 / 4 ≤ |t / ε| := by
          rw [abs_div, abs_of_pos hε, le_div_iff₀ hε, abs_of_nonneg (by linarith [ht.1])]
          linarith [ht.1]
        simp [hsupp _ habs]
      rw [h1, hleft, zero_add, h2, hright, add_zero]
    rw [hshrink]
    have hsub : ∫ t in (-(ε / 2))..(ε / 2),
        h (t / ε) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) =
        (ε : ℂ) * ∫ u in (-(1 / 2 : ℝ))..(1 / 2),
          h u * Complex.exp (-2 * Real.pi * Complex.I * ((ε * (n : ℝ) : ℝ) : ℂ) * (u : ℂ)) := by
      have := intervalIntegral.integral_comp_mul_left
        (f := fun t : ℝ => h (t / ε) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)))
        (a := -(1 / 2 : ℝ)) (b := 1 / 2) (c := ε) hε.ne'
      have hbounds : ε * (-(1 / 2 : ℝ)) = -(ε / 2) ∧ ε * (1 / 2 : ℝ) = ε / 2 := by
        constructor <;> ring
      rw [hbounds.1, hbounds.2] at this
      have h2 := congrArg ((ε : ℂ) * ·) this
      have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
      have hmul : (ε : ℂ) * ((ε⁻¹ : ℝ) • ∫ t in (-(ε / 2))..(ε / 2),
          h (t / ε) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) =
          ∫ t in (-(ε / 2))..(ε / 2),
            h (t / ε) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
        rw [Complex.real_smul, ← mul_assoc]
        push_cast
        rw [mul_inv_cancel₀ hεc, one_mul]
      rw [hmul] at h2
      rw [← h2]
      congr 1
      refine intervalIntegral.integral_congr fun u _ => ?_
      have hdiv : ε * u / ε = u := mul_div_cancel_left₀ u hε.ne'
      rw [hdiv]
      congr 2
      push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    have hibp := fourier_ibp_bound hh hsupp (by norm_num : (0 : ℝ) ≤ 1) (le_max_right _ _)
      (fun u _ => by
        simp only [h, Complex.norm_real, Real.norm_of_nonneg (stdBump.nonneg' u)]
        exact stdBump.le_one)
      (fun u hu => (hC2 u hu).trans (le_max_left _ _))
      (ε * (n : ℝ))
    calc ε * ‖∫ u in (-(1 / 2 : ℝ))..(1 / 2),
            h u * Complex.exp (-2 * Real.pi * Complex.I * ((ε * (n : ℝ) : ℝ) : ℂ) * (u : ℂ))‖
        ≤ ε * (K / (1 + (ε * (n : ℝ)) ^ 2)) := by gcongr
      _ = K * (ε / (1 + (ε * (n : ℝ)) ^ 2)) := by ring
  obtain ⟨hsum, htsum⟩ := summable_and_tsum_scaled_lorentzian hε hε1
  have hK_nn : 0 ≤ K := by
    have : (0 : ℝ) ≤ max 1 (C2' / (2 * Real.pi) ^ 2) := le_trans (by norm_num) (le_max_left _ _)
    positivity
  have hsum_f : Summable (fun n : ℤ => ‖fourierCoeff1D (perBump ε) n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt (hsum.mul_left K)
  refine ⟨hsum_f, ?_⟩
  calc ∑' n : ℤ, ‖fourierCoeff1D (perBump ε) n‖
      ≤ ∑' n : ℤ, K * (ε / (1 + (ε * (n : ℝ)) ^ 2)) :=
        hsum_f.tsum_le_tsum hpt (hsum.mul_left K)
    _ = K * ∑' n : ℤ, ε / (1 + (ε * (n : ℝ)) ^ 2) := tsum_mul_left
    _ ≤ K * 8 := by gcongr
    _ = 8 * K := by ring
    _ ≤ max (8 * K) 1 := le_max_left _ _

lemma norm_cexp_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      ∫ s in (0 : ℝ)..θ, Complex.I * Complex.exp ((s : ℂ) * Complex.I) := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) θ,
        HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
          (Complex.I * Complex.exp ((s : ℂ) * Complex.I)) s := by
      intro s _
      have ha : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
      simpa [mul_comm] using ha.cexp
    have hc : Continuous (fun s : ℝ => Complex.I * Complex.exp ((s : ℂ) * Complex.I)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 θ)]
    simp
  rw [h1]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := θ) (C := 1)
    (f := fun s : ℝ => Complex.I * Complex.exp ((s : ℂ) * Complex.I)) fun s _ => by
      rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa using hnorm

lemma perBump_diff_fourierCoeff1D_bound :
    ∃ M2 : ℝ, 0 ≤ M2 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Summable (fun n : ℤ => ‖fourierCoeff1D (fun t => (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1) * perBump ε t) n‖) ∧
        (∑' n : ℤ, ‖fourierCoeff1D (fun t => (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1) * perBump ε t) n‖) ≤ M2 * ε := by
  let b : ℝ → ℂ := fun u => (stdBump u : ℂ)
  have hb_cd : ContDiff ℝ 2 b :=
    Complex.ofRealCLM.contDiff.comp (stdBump.contDiff (n := (2 : ℕ)))
  have ⟨hb_diff, _, hb1_cd⟩ := (contDiff_succ_iff_deriv (n := 1)).mp hb_cd
  have ⟨hb1_diff, _, hb2_cd⟩ := (contDiff_succ_iff_deriv (n := 0)).mp hb1_cd
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn hb1_cd.continuous.continuousOn
  obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn hb2_cd.continuous.continuousOn
  set B1' : ℝ := max B1 0
  set B2' : ℝ := max B2 0
  set C0 : ℝ := Real.pi
  set C2 : ℝ := 4 * Real.pi ^ 2 + 4 * Real.pi * B1' + Real.pi * B2'
  set K : ℝ := 2 * max C0 (C2 / (2 * Real.pi) ^ 2)
  have hC0_nn : 0 ≤ C0 := Real.pi_pos.le
  have hC2_nn : 0 ≤ C2 := by positivity
  have hK_nn : 0 ≤ K := by
    have : 0 ≤ max C0 (C2 / (2 * Real.pi) ^ 2) := le_trans hC0_nn (le_max_left _ _)
    positivity
  refine ⟨8 * K, by positivity, fun ε hε hε1 => ?_⟩
  let aε : ℝ → ℂ := fun u => (Complex.exp (2 * Real.pi * Complex.I * (ε : ℂ) * (u : ℂ)) - 1) / (ε : ℂ)
  let hεf : ℝ → ℂ := fun u => aε u * b u
  have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have ha_cd : ContDiff ℝ 2 aε := by
    unfold aε
    refine (ContDiff.sub ?_ contDiff_const).div_const _
    exact (ContDiff.mul contDiff_const Complex.ofRealCLM.contDiff).cexp
  have hh_cd : ContDiff ℝ 2 hεf := ha_cd.mul hb_cd
  have hsupp : ∀ u : ℝ, 1 / 4 ≤ |u| → hεf u = 0 := fun u hu => by
    simp [hεf, b, stdBump_zero_of_abs_ge hu]
  have ha_d1 : ∀ u : ℝ, HasDerivAt aε
      (2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (ε : ℂ) * (u : ℂ))) u := by
    intro u
    have h1 : HasDerivAt (fun s : ℝ => (2 * Real.pi * Complex.I * (ε : ℂ)) * (s : ℂ))
        (2 * Real.pi * Complex.I * (ε : ℂ)) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (2 * Real.pi * Complex.I * (ε : ℂ))
    have h2 := (h1.cexp.sub_const 1).div_const (ε : ℂ)
    convert h2 using 1
    field_simp [hεc]
  have ha_deriv1 : deriv aε = fun u : ℝ =>
      2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (ε : ℂ) * (u : ℂ)) :=
    funext fun u => (ha_d1 u).deriv
  have ha_d2 : ∀ u : ℝ, HasDerivAt (deriv aε)
      ((2 * Real.pi * Complex.I) ^ 2 * (ε : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (ε : ℂ) * (u : ℂ))) u := by
    intro u
    rw [ha_deriv1]
    have h1 : HasDerivAt (fun s : ℝ => (2 * Real.pi * Complex.I * (ε : ℂ)) * (s : ℂ))
        (2 * Real.pi * Complex.I * (ε : ℂ)) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (2 * Real.pi * Complex.I * (ε : ℂ))
    have h2 := h1.cexp.const_mul (2 * Real.pi * Complex.I)
    convert h2 using 1
    ring
  have ha_bound : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ‖aε u‖ ≤ Real.pi := by
    intro u hu
    simp only [aε, norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (ε : ℂ) * (u : ℂ) =
        ((2 * Real.pi * ε * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg]
    have hle := norm_cexp_I_sub_one_le (2 * Real.pi * ε * u)
    have habsu : |u| ≤ 1 / 2 := abs_le.mpr hu
    have hprod : |2 * Real.pi * ε * u| ≤ Real.pi * ε := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, abs_of_pos hε]
      have hpe : 0 ≤ Real.pi * ε := by positivity
      calc 2 * Real.pi * ε * |u| = (2 * |u|) * (Real.pi * ε) := by ring
        _ ≤ 1 * (Real.pi * ε) := mul_le_mul_of_nonneg_right (by linarith) hpe
        _ = Real.pi * ε := one_mul _
    rw [div_le_iff₀ hε]
    exact hle.trans hprod
  have hC0_bound : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ‖hεf u‖ ≤ C0 := by
    intro u hu
    simp only [hεf, norm_mul, b, Complex.norm_real, Real.norm_of_nonneg (stdBump.nonneg' u)]
    calc ‖aε u‖ * stdBump u ≤ ‖aε u‖ * 1 := by gcongr; exact stdBump.le_one
      _ = ‖aε u‖ := mul_one _
      _ ≤ C0 := ha_bound u hu
  have hC2_bound : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ‖deriv (deriv hεf) u‖ ≤ C2 := by
    intro u hu
    have hd1 : deriv hεf = fun s => deriv aε s * b s + aε s * deriv b s := by
      ext s
      exact (HasDerivAt.mul (ha_d1 s) (hb_diff s).hasDerivAt).deriv.trans
        (by rw [(ha_d1 s).deriv])
    have hd2 : HasDerivAt (deriv hεf)
        (deriv (deriv aε) u * b u + 2 * deriv aε u * deriv b u + aε u * deriv (deriv b) u) u := by
      rw [hd1]
      have hda := ha_d2 u
      have hdb := (hb_diff u).hasDerivAt
      have hdb2 := (hb1_diff u).hasDerivAt
      have hterm1 := hda.mul hdb
      have hterm2 := (ha_d1 u).mul hdb2
      convert hterm1.add hterm2 using 1
      rw [(ha_d2 u).deriv, (ha_d1 u).deriv]
      ring
    rw [hd2.deriv]
    have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (ε : ℂ) * (u : ℂ))‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (ε : ℂ) * (u : ℂ) =
          ((2 * Real.pi * ε * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hna1 : ‖deriv aε u‖ = 2 * Real.pi := by
      rw [ha_deriv1, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, hexp_norm, mul_one, mul_one]
    have hna2 : ‖deriv (deriv aε) u‖ ≤ 4 * Real.pi ^ 2 := by
      rw [(ha_d2 u).deriv, norm_mul, norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hε.le, hexp_norm, mul_one]
      nlinarith [Real.pi_pos]
    have hnb0 : ‖b u‖ ≤ 1 := by
      simp only [b, Complex.norm_real, Real.norm_of_nonneg (stdBump.nonneg' u)]
      exact stdBump.le_one
    have hnb1 : ‖deriv b u‖ ≤ B1' := (hB1 u hu).trans (le_max_left _ _)
    have hnb2 : ‖deriv (deriv b) u‖ ≤ B2' := (hB2 u hu).trans (le_max_left _ _)
    calc ‖deriv (deriv aε) u * b u + 2 * deriv aε u * deriv b u + aε u * deriv (deriv b) u‖
        ≤ ‖deriv (deriv aε) u * b u + 2 * deriv aε u * deriv b u‖ + ‖aε u * deriv (deriv b) u‖ :=
          norm_add_le _ _
      _ ≤ ‖deriv (deriv aε) u * b u‖ + ‖2 * deriv aε u * deriv b u‖ + ‖aε u * deriv (deriv b) u‖ := by
          gcongr; exact norm_add_le _ _
      _ = ‖deriv (deriv aε) u‖ * ‖b u‖ + 2 * ‖deriv aε u‖ * ‖deriv b u‖ + ‖aε u‖ * ‖deriv (deriv b) u‖ := by
          simp only [norm_mul, Complex.norm_ofNat]
      _ ≤ (4 * Real.pi ^ 2) * 1 + 2 * (2 * Real.pi) * B1' + Real.pi * B2' := by
          rw [hna1]
          gcongr
          exact ha_bound u hu
      _ = C2 := by simp only [C2]; ring
  have hper_f : Function.Periodic
      (fun t : ℝ => (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1) * perBump ε t) 1 := by
    intro t
    dsimp only
    have he : Complex.exp (2 * Real.pi * Complex.I * ((t + 1 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := by
      have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((t + 1 : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * (t : ℂ) + (1 : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [he, perBump_periodic_one ε t]
  have hpt : ∀ n : ℤ,
      ‖fourierCoeff1D (fun t => (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1) * perBump ε t) n‖ ≤
        (K * ε) * (ε / (1 + (ε * (n : ℝ)) ^ 2)) := by
    intro n
    rw [fourierCoeff1D_eq_Icc_neg_half hper_f n]
    have hcongr : ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
        ((Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1) * perBump ε t) *
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) =
        ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
        ((ε : ℂ) * hεf (t / ε)) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ t ∂volume, t ∉ ({-(1 / 2 : ℝ), 1 / 2} : Set ℝ) := by
        rw [ae_iff]
        have hset : {t : ℝ | ¬ t ∉ ({-(1 / 2 : ℝ), 1 / 2} : Set ℝ)} = {-(1 / 2 : ℝ), 1 / 2} := by
          ext t; simp; tauto
        rw [hset]
        exact (Set.toFinite _).countable.measure_zero volume
      filter_upwards [hae] with t ht hmem
      rw [Set.uIoc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)] at hmem
      have hne : t ≠ 1 / 2 := fun heq => ht (by simp [heq])
      rw [perBump_eq_stdBump_on_Ioo hmem.1 (lt_of_le_of_ne hmem.2 hne)]
      have hmul_div : (ε : ℂ) * ((t / ε : ℝ) : ℂ) = (t : ℂ) := by
        push_cast; field_simp [hεc]
      simp only [hεf, aε, b]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (ε : ℂ) * ((t / ε : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * (t : ℂ) := by
        rw [mul_assoc (2 * (Real.pi : ℂ) * Complex.I), hmul_div]
      rw [harg]
      field_simp [hεc]
    rw [hcongr]
    have hshrink : ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
        ((ε : ℂ) * hεf (t / ε)) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) =
        ∫ t in (-(ε / 2))..(ε / 2),
        ((ε : ℂ) * hεf (t / ε)) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
      have hcont : Continuous (fun t : ℝ =>
          ((ε : ℂ) * hεf (t / ε)) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) :=
        (continuous_const.mul (hh_cd.continuous.comp (continuous_id.div_const ε))).mul (by fun_prop)
      have h1 := (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) (-(ε / 2)))
        (hcont.intervalIntegrable (μ := volume) (-(ε / 2)) (1 / 2))).symm
      have h2 := (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) (-(ε / 2)) (ε / 2))
        (hcont.intervalIntegrable (μ := volume) (ε / 2) (1 / 2))).symm
      have hleft : ∫ t in (-(1 / 2 : ℝ))..(-(ε / 2)),
          ((ε : ℂ) * hεf (t / ε)) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun t ht => ?_,
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le (by linarith : -(1 / 2 : ℝ) ≤ -(ε / 2))] at ht
        have habs : 1 / 4 ≤ |t / ε| := by
          rw [abs_div, abs_of_pos hε, le_div_iff₀ hε, abs_of_nonpos (by linarith [ht.2])]
          linarith [ht.2]
        simp [hsupp _ habs]
      have hright : ∫ t in (ε / 2)..(1 / 2 : ℝ),
          ((ε : ℂ) * hεf (t / ε)) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun t ht => ?_,
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le (by linarith : ε / 2 ≤ 1 / 2)] at ht
        have habs : 1 / 4 ≤ |t / ε| := by
          rw [abs_div, abs_of_pos hε, le_div_iff₀ hε, abs_of_nonneg (by linarith [ht.1])]
          linarith [ht.1]
        simp [hsupp _ habs]
      rw [h1, hleft, zero_add, h2, hright, add_zero]
    rw [hshrink]
    have hsub : ∫ t in (-(ε / 2))..(ε / 2),
        ((ε : ℂ) * hεf (t / ε)) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) =
        (ε : ℂ) * ((ε : ℂ) * ∫ u in (-(1 / 2 : ℝ))..(1 / 2),
          hεf u * Complex.exp (-2 * Real.pi * Complex.I * ((ε * (n : ℝ) : ℝ) : ℂ) * (u : ℂ))) := by
      have hpull_eps : ∀ t : ℝ,
          ((ε : ℂ) * hεf (t / ε)) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) =
          (ε : ℂ) * (hεf (t / ε) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) :=
        fun _ => mul_assoc _ _ _
      simp_rw [hpull_eps]
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have := intervalIntegral.integral_comp_mul_left
        (f := fun t : ℝ => hεf (t / ε) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)))
        (a := -(1 / 2 : ℝ)) (b := 1 / 2) (c := ε) hε.ne'
      have hbounds : ε * (-(1 / 2 : ℝ)) = -(ε / 2) ∧ ε * (1 / 2 : ℝ) = ε / 2 := by
        constructor <;> ring
      rw [hbounds.1, hbounds.2] at this
      have h2 := congrArg ((ε : ℂ) * ·) this
      have hmul : (ε : ℂ) * ((ε⁻¹ : ℝ) • ∫ t in (-(ε / 2))..(ε / 2),
          hεf (t / ε) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) =
          ∫ t in (-(ε / 2))..(ε / 2),
            hεf (t / ε) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
        rw [Complex.real_smul, ← mul_assoc]
        push_cast
        rw [mul_inv_cancel₀ hεc, one_mul]
      rw [hmul] at h2
      rw [← h2]
      congr 1
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [mul_div_cancel_left₀ u hε.ne']
      congr 2
      push_cast; ring
    rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    have hibp := fourier_ibp_bound hh_cd hsupp hC0_nn hC2_nn hC0_bound hC2_bound (ε * (n : ℝ))
    calc ε * (ε * ‖∫ u in (-(1 / 2 : ℝ))..(1 / 2),
            hεf u * Complex.exp (-2 * Real.pi * Complex.I * ((ε * (n : ℝ) : ℝ) : ℂ) * (u : ℂ))‖)
        ≤ ε * (ε * (K / (1 + (ε * (n : ℝ)) ^ 2))) := by gcongr
      _ = (K * ε) * (ε / (1 + (ε * (n : ℝ)) ^ 2)) := by ring
  obtain ⟨hsum, htsum⟩ := summable_and_tsum_scaled_lorentzian hε hε1
  have hsum_f : Summable (fun n : ℤ =>
      ‖fourierCoeff1D (fun t => (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1) * perBump ε t) n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt (hsum.mul_left (K * ε))
  refine ⟨hsum_f, ?_⟩
  calc ∑' n : ℤ, ‖fourierCoeff1D (fun t => (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1) * perBump ε t) n‖
      ≤ ∑' n : ℤ, (K * ε) * (ε / (1 + (ε * (n : ℝ)) ^ 2)) :=
        hsum_f.tsum_le_tsum hpt (hsum.mul_left (K * ε))
    _ = (K * ε) * ∑' n : ℤ, ε / (1 + (ε * (n : ℝ)) ^ 2) := tsum_mul_left
    _ ≤ (K * ε) * 8 := by gcongr
    _ = 8 * K * ε := by ring

lemma hasSum_fourierCoeff1D {f : ℝ → ℂ} (hper : Function.Periodic f 1) (hcont : Continuous f)
    (hsum : Summable (fun n : ℤ => ‖fourierCoeff1D f n‖)) (t : ℝ) :
    HasSum (fun n : ℤ => fourierCoeff1D f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) (f t) := by
  have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  have hcont_lift : Continuous hper.lift :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr hcont
  let g : C(AddCircle (1 : ℝ), ℂ) := ⟨hper.lift, hcont_lift⟩
  have hcoeff : ∀ n : ℤ, AddCircle.fourierCoeff g n = fourierCoeff1D f n := by
    intro n
    rw [AddCircle.fourierCoeff_eq_intervalIntegral g n 0]
    unfold fourierCoeff1D
    simp only [one_div, inv_one, one_smul, zero_add]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [g, ContinuousMap.coe_mk, Function.Periodic.lift_coe, AddCircle.fourier_coe_apply,
      smul_eq_mul]
    rw [mul_comm]
    congr 2
    push_cast; ring
  have hsum_g : Summable (AddCircle.fourierCoeff g) := by
    refine Summable.of_norm ?_
    simpa [hcoeff] using hsum
  have hinv := AddCircle.hasSum_fourier_series_of_summable hsum_g
  have heval := (ContinuousMap.evalCLM ℂ (t : AddCircle (1 : ℝ))).hasSum hinv
  have hgt : g (t : AddCircle (1 : ℝ)) = f t := Function.Periodic.lift_coe hper t
  rw [ContinuousMap.evalCLM_apply, hgt] at heval
  refine heval.congr_fun fun n => ?_
  simp only [ContinuousMap.evalCLM_apply, smul_apply, hcoeff n,
    AddCircle.fourier_coe_apply, smul_eq_mul]
  congr 1
  congr 1; push_cast; ring

/-! ## Section 4: Wiener Algebra Bounds, Coset Cutoffs, Partition of Unity, and Annihilation -/

/-- `φ` has an absolutely convergent Fourier series on `ℝ^d / ℤ^d` with `ℓ¹` norm `≤ M`. -/
def HasAbsFourierBound {d : ℕ} (φ : (Fin d → ℝ) → ℂ) (M : ℝ) : Prop :=
  ∃ c : (Fin d → ℤ) → ℂ,
    Summable (fun v => ‖c v‖) ∧
    (∑' v, ‖c v‖) ≤ M ∧
    ∀ x : Fin d → ℝ, HasSum (fun v => c v * eTerm v x) (φ x)

lemma HasAbsFourierBound.wienerNorm_le {d : ℕ} {φ : (Fin d → ℝ) → ℂ} {M : ℝ}
    (h : HasAbsFourierBound φ M) : wienerNorm φ ≤ M := by
  obtain ⟨c, hsum, hle, hhas⟩ := h
  have hcoeff : ∀ v : Fin d → ℤ, torusFourierCoeff φ v = c v := by
    intro v
    rw [torusFourierCoeff_eq_eTerm]
    have htsum_eq : ∀ x : Fin d → ℝ, φ x * eTerm (-v) x = ∑' w : Fin d → ℤ, c w * eTerm (w - v) x := by
      intro x
      have hx := (hhas x).mul_right (eTerm (-v) x)
      rw [← hx.tsum_eq]
      congr 1; ext w
      rw [mul_assoc, ← eTerm_sub]
    simp_rw [htsum_eq]
    have haesm : ∀ w : Fin d → ℤ, AEStronglyMeasurable (fun x => c w * eTerm (w - v) x)
        (volume.restrict (unitCube d)) := fun w =>
      (continuous_const.mul (smoothPeriodic_continuous (eTerm_smoothPeriodic (w - v)))).aestronglyMeasurable
    have hfin : (∑' w : Fin d → ℤ, ∫⁻ x in unitCube d, ‖c w * eTerm (w - v) x‖ₑ) ≠ ⊤ := by
      have hterm : ∀ w : Fin d → ℤ, ∫⁻ x in unitCube d, ‖c w * eTerm (w - v) x‖ₑ = ENNReal.ofReal ‖c w‖ := by
        intro w
        have hnorm : ∀ x : Fin d → ℝ, ‖c w * eTerm (w - v) x‖ₑ = ENNReal.ofReal ‖c w‖ := by
          intro x
          rw [eNorm_eq_nnNorm, ENNReal.ofReal, ENNReal.coe_inj]
          ext
          simp [norm_eTerm]
        simp_rw [hnorm, setLIntegral_const, volume_unitCube, mul_one]
      simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum]
      exact ENNReal.ofReal_ne_top
    rw [MeasureTheory.integral_tsum haesm hfin]
    have heval : ∀ w : Fin d → ℤ, ∫ x in unitCube d, c w * eTerm (w - v) x =
        if w = v then c v else 0 := by
      intro w
      have h1 : (fun x : Fin d → ℝ => c w * eTerm (w - v) x) =
          fun x => c w * (eTerm w x * eTerm (-v) x) := by
        ext x; rw [eTerm_sub]
      rw [h1, MeasureTheory.integral_const_mul, ← torusFourierCoeff_eq_eTerm, torusFourierCoeff_eTerm]
      by_cases hwv : w = v
      · subst hwv; simp
      · simp [hwv]
    simp_rw [heval]
    simp
  unfold wienerNorm
  simp_rw [hcoeff]
  exact hle

lemma hasAbsFourierBound_zero {d : ℕ} : HasAbsFourierBound (fun _ : Fin d → ℝ => (0 : ℂ)) 0 :=
  ⟨fun _ => 0, by simp, by simp, fun _ => by simp⟩

lemma hasAbsFourierBound_const {d : ℕ} (α : ℂ) :
    HasAbsFourierBound (fun _ : Fin d → ℝ => α) ‖α‖ := by
  refine ⟨Pi.single 0 α, ?_, ?_, fun x => ?_⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun v hv => ?_
    simp [Pi.single_eq_of_ne (by simpa using hv)]
  · have : (fun v : Fin d → ℤ => ‖Pi.single (M := fun _ => ℂ) 0 α v‖) =
        fun v => if v = 0 then ‖α‖ else 0 := by
      ext v; by_cases h : v = 0 <;> simp [h]
    rw [this]; simp
  · have : (fun v : Fin d → ℤ => Pi.single (M := fun _ => ℂ) 0 α v * eTerm v x) =
        fun v => if v = 0 then α else 0 := by
      ext v; by_cases h : v = 0
      · subst h; simp [eTerm_zero]
      · simp [h]
    rw [this]; exact hasSum_ite_eq 0 α

lemma hasAbsFourierBound_eTerm {d : ℕ} (w : Fin d → ℤ) : HasAbsFourierBound (eTerm w) 1 := by
  refine ⟨Pi.single w 1, ?_, ?_, fun x => ?_⟩
  · refine summable_of_ne_finset_zero (s := {w}) fun v hv => ?_
    simp [Pi.single_eq_of_ne (by simpa using hv)]
  · have : (fun v : Fin d → ℤ => ‖Pi.single (M := fun _ => ℂ) w (1 : ℂ) v‖) =
        fun v => if v = w then (1 : ℝ) else 0 := by
      ext v; by_cases h : v = w <;> simp [h]
    rw [this]; simp
  · have : (fun v : Fin d → ℤ => Pi.single (M := fun _ => ℂ) w (1 : ℂ) v * eTerm v x) =
        fun v => if v = w then eTerm w x else 0 := by
      ext v; by_cases h : v = w
      · subst h; simp
      · simp [h]
    rw [this]; exact hasSum_ite_eq w (eTerm w x)

lemma HasAbsFourierBound.mono {d : ℕ} {φ : (Fin d → ℝ) → ℂ} {M₁ M₂ : ℝ}
    (h : HasAbsFourierBound φ M₁) (hle : M₁ ≤ M₂) : HasAbsFourierBound φ M₂ := by
  obtain ⟨c, hs, hb, hh⟩ := h
  exact ⟨c, hs, hb.trans hle, hh⟩

lemma HasAbsFourierBound.add {d : ℕ} {φ ψ : (Fin d → ℝ) → ℂ} {M₁ M₂ : ℝ}
    (h1 : HasAbsFourierBound φ M₁) (h2 : HasAbsFourierBound ψ M₂) :
    HasAbsFourierBound (φ + ψ) (M₁ + M₂) := by
  obtain ⟨c1, hs1, hb1, hh1⟩ := h1
  obtain ⟨c2, hs2, hb2, hh2⟩ := h2
  refine ⟨c1 + c2, ?_, ?_, fun x => ?_⟩
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => norm_add_le (c1 v) (c2 v))
      (hs1.add hs2)
  · calc ∑' v, ‖(c1 + c2) v‖
        ≤ ∑' v, (‖c1 v‖ + ‖c2 v‖) :=
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => norm_add_le (c1 v) (c2 v))
            (hs1.add hs2)).tsum_le_tsum (fun v => norm_add_le (c1 v) (c2 v)) (hs1.add hs2)
      _ = (∑' v, ‖c1 v‖) + (∑' v, ‖c2 v‖) := hs1.tsum_add hs2
      _ ≤ M₁ + M₂ := add_le_add hb1 hb2
  · simpa [Pi.add_apply, add_mul] using (hh1 x).add (hh2 x)

lemma HasAbsFourierBound.sub {d : ℕ} {φ ψ : (Fin d → ℝ) → ℂ} {M₁ M₂ : ℝ}
    (h1 : HasAbsFourierBound φ M₁) (h2 : HasAbsFourierBound ψ M₂) :
    HasAbsFourierBound (φ - ψ) (M₁ + M₂) := by
  obtain ⟨c1, hs1, hb1, hh1⟩ := h1
  obtain ⟨c2, hs2, hb2, hh2⟩ := h2
  refine ⟨c1 - c2, ?_, ?_, fun x => ?_⟩
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => norm_sub_le (c1 v) (c2 v))
      (hs1.add hs2)
  · calc ∑' v, ‖(c1 - c2) v‖
        ≤ ∑' v, (‖c1 v‖ + ‖c2 v‖) :=
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => norm_sub_le (c1 v) (c2 v))
            (hs1.add hs2)).tsum_le_tsum (fun v => norm_sub_le (c1 v) (c2 v)) (hs1.add hs2)
      _ = (∑' v, ‖c1 v‖) + (∑' v, ‖c2 v‖) := hs1.tsum_add hs2
      _ ≤ M₁ + M₂ := add_le_add hb1 hb2
  · simpa [Pi.sub_apply, sub_mul] using (hh1 x).sub (hh2 x)

lemma HasAbsFourierBound.const_mul {d : ℕ} {φ : (Fin d → ℝ) → ℂ} {M : ℝ} (α : ℂ)
    (h : HasAbsFourierBound φ M) : HasAbsFourierBound (fun x => α * φ x) (‖α‖ * M) := by
  obtain ⟨c, hs, hb, hh⟩ := h
  refine ⟨fun v => α * c v, ?_, ?_, fun x => ?_⟩
  · simpa [norm_mul] using hs.mul_left ‖α‖
  · simp_rw [norm_mul, tsum_mul_left]
    gcongr
  · simpa [mul_assoc] using (hh x).mul_left α

lemma HasAbsFourierBound.mul {d : ℕ} {φ ψ : (Fin d → ℝ) → ℂ} {M₁ M₂ : ℝ}
    (h1 : HasAbsFourierBound φ M₁) (h2 : HasAbsFourierBound ψ M₂) :
    HasAbsFourierBound (φ * ψ) (M₁ * M₂) := by
  obtain ⟨c1, hs1, hb1, hh1⟩ := h1
  obtain ⟨c2, hs2, hb2, hh2⟩ := h2
  have hM1_nn : 0 ≤ M₁ := le_trans (tsum_nonneg fun _ => norm_nonneg _) hb1
  have hprod_norm : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) => ‖c1 p.1‖ * ‖c2 p.2‖) :=
    Summable.mul_of_nonneg hs1 hs2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  let e : (Fin d → ℤ) × (Fin d → ℤ) ≃ (Fin d → ℤ) × (Fin d → ℤ) :=
    { toFun := fun p => (p.2, p.1 - p.2)
      invFun := fun p => (p.1 + p.2, p.1)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  have hprod_e : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) => ‖c1 p.2 * c2 (p.1 - p.2)‖) := by
    have hcomp := e.summable_iff.mpr hprod_norm
    refine hcomp.congr fun p => ?_
    change ‖c1 p.2‖ * ‖c2 (p.1 - p.2)‖ = ‖c1 p.2 * c2 (p.1 - p.2)‖
    exact (norm_mul _ _).symm
  have hrow_norm : ∀ v : Fin d → ℤ, Summable (fun w : Fin d → ℤ => ‖c1 w * c2 (v - w)‖) :=
    hprod_e.prod_factor
  let c : (Fin d → ℤ) → ℂ := fun v => ∑' w : Fin d → ℤ, c1 w * c2 (v - w)
  have houter_norm : Summable (fun v : Fin d → ℤ => ∑' w : Fin d → ℤ, ‖c1 w * c2 (v - w)‖) := by
    refine summable_of_sum_le (c := ∑' p : (Fin d → ℤ) × (Fin d → ℤ), ‖c1 p.2 * c2 (p.1 - p.2)‖)
      (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun s => ?_
    rw [← Summable.tsum_finsetSum fun v _ => hrow_norm v]
    refine Real.tsum_le_of_sum_le (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun t => ?_
    rw [Finset.sum_comm]
    have hst : ∑ v ∈ s, ∑ w ∈ t, ‖c1 w * c2 (v - w)‖ =
        ∑ p ∈ s ×ˢ t, ‖c1 p.2 * c2 (p.1 - p.2)‖ :=
      (Finset.sum_product s t fun p => ‖c1 p.2 * c2 (p.1 - p.2)‖).symm
    rw [hst]
    exact hprod_e.sum_le_tsum (s ×ˢ t) fun _ _ => norm_nonneg _
  have hsum_c : Summable (fun v : Fin d → ℤ => ‖c v‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun v => norm_tsum_le_tsum_norm (hrow_norm v)) houter_norm
  refine ⟨c, hsum_c, ?_, fun x => ?_⟩
  · have hs1_nn : Summable (fun w : Fin d → ℤ => ‖‖c1 w‖‖) := by simpa only [norm_norm] using hs1
    have hs2_nn : Summable (fun u : Fin d → ℤ => ‖‖c2 u‖‖) := by simpa only [norm_norm] using hs2
    have hprod_tsum : ∑' p : (Fin d → ℤ) × (Fin d → ℤ), ‖c1 p.1‖ * ‖c2 p.2‖ =
        (∑' w, ‖c1 w‖) * (∑' u, ‖c2 u‖) :=
      (tsum_mul_tsum_of_summable_norm hs1_nn hs2_nn).symm
    have hreidx : ∑' p : (Fin d → ℤ) × (Fin d → ℤ), ‖c1 p.2 * c2 (p.1 - p.2)‖ =
        ∑' p : (Fin d → ℤ) × (Fin d → ℤ), ‖c1 p.1‖ * ‖c2 p.2‖ := by
      rw [← Equiv.tsum_eq e (fun p : (Fin d → ℤ) × (Fin d → ℤ) => ‖c1 p.1‖ * ‖c2 p.2‖)]
      congr 1; ext p
      change ‖c1 p.2 * c2 (p.1 - p.2)‖ = ‖c1 p.2‖ * ‖c2 (p.1 - p.2)‖
      exact norm_mul _ _
    calc ∑' v, ‖c v‖
        ≤ ∑' v, ∑' w, ‖c1 w * c2 (v - w)‖ :=
          hsum_c.tsum_le_tsum (fun v => norm_tsum_le_tsum_norm (hrow_norm v)) houter_norm
      _ = ∑' p : (Fin d → ℤ) × (Fin d → ℤ), ‖c1 p.2 * c2 (p.1 - p.2)‖ :=
          (hprod_e.tsum_prod' hrow_norm).symm
      _ = ∑' p : (Fin d → ℤ) × (Fin d → ℤ), ‖c1 p.1‖ * ‖c2 p.2‖ := hreidx
      _ = (∑' w, ‖c1 w‖) * (∑' u, ‖c2 u‖) := hprod_tsum
      _ ≤ M₁ * M₂ := mul_le_mul hb1 hb2 (tsum_nonneg fun _ => norm_nonneg _) hM1_nn
  · have h1s_norm : Summable (fun w : Fin d → ℤ => ‖c1 w * eTerm w x‖) := by
      simpa only [norm_mul, norm_eTerm, mul_one] using hs1
    have h2s_norm : Summable (fun u : Fin d → ℤ => ‖c2 u * eTerm u x‖) := by
      simpa only [norm_mul, norm_eTerm, mul_one] using hs2
    have hmul_eq : ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
        (c1 p.1 * eTerm p.1 x) * (c2 p.2 * eTerm p.2 x) = φ x * ψ x := by
      rw [← (hh1 x).tsum_eq, ← (hh2 x).tsum_eq]
      exact (tsum_mul_tsum_of_summable_norm h1s_norm h2s_norm).symm
    have hpx_e : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) =>
        (c1 p.2 * c2 (p.1 - p.2)) * eTerm p.1 x) := by
      refine Summable.of_norm ?_
      refine hprod_e.congr fun p => ?_
      simp [norm_eTerm]
    have htsum_c : ∑' v : Fin d → ℤ, c v * eTerm v x = φ x * ψ x := by
      have hpull : ∀ v : Fin d → ℤ, c v * eTerm v x =
          ∑' w : Fin d → ℤ, (c1 w * c2 (v - w)) * eTerm v x := fun v => tsum_mul_right.symm
      simp_rw [hpull]
      rw [← hpx_e.tsum_prod' hpx_e.prod_factor, ← hmul_eq,
        ← Equiv.tsum_eq e (fun p : (Fin d → ℤ) × (Fin d → ℤ) =>
          (c1 p.1 * eTerm p.1 x) * (c2 p.2 * eTerm p.2 x))]
      congr 1; ext p
      change (c1 p.2 * c2 (p.1 - p.2)) * eTerm p.1 x =
        (c1 p.2 * eTerm p.2 x) * (c2 (p.1 - p.2) * eTerm (p.1 - p.2) x)
      have hadd : p.2 + (p.1 - p.2) = p.1 := add_sub_cancel _ _
      conv_lhs => arg 2; rw [← hadd, eTerm_add]
      ring
    have hsum_cx : Summable (fun v : Fin d → ℤ => c v * eTerm v x) := by
      refine Summable.of_norm ?_
      simpa [norm_mul, norm_eTerm] using hsum_c
    change HasSum (fun v => c v * eTerm v x) (φ x * ψ x)
    rw [← htsum_c]
    exact hsum_cx.hasSum

lemma hasAbsFourierBound_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin d → ℝ) → ℂ) (M : ι → ℝ) (hf : ∀ i ∈ s, HasAbsFourierBound (f i) (M i)) :
    HasAbsFourierBound (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, M i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasAbsFourierBound_zero
  | @insert j s hj ih =>
    have hsum : (fun x => ∑ i ∈ insert j s, f i x) = f j + (fun x => ∑ i ∈ s, f i x) := by
      ext x; simp [Finset.sum_insert hj]
    rw [hsum, Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma hasAbsFourierBound_finset_prod {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin d → ℝ) → ℂ) (M : ι → ℝ) (hf : ∀ i ∈ s, HasAbsFourierBound (f i) (M i)) :
    HasAbsFourierBound (fun x => ∏ i ∈ s, f i x) (∏ i ∈ s, M i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasAbsFourierBound_const (1 : ℂ)
  | @insert j s hj ih =>
    have hprod : (fun x => ∏ i ∈ insert j s, f i x) = f j * (fun x => ∏ i ∈ s, f i x) := by
      ext x; simp [Finset.prod_insert hj]
    rw [hprod, Finset.prod_insert hj]
    exact (hf j (Finset.mem_insert_self _ _)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma hasAbsFourierBound_of_1D {d : ℕ} {f : ℝ → ℂ} {c1 : ℤ → ℂ} {M : ℝ}
    (hsum : Summable (fun n : ℤ => ‖c1 n‖)) (hle : (∑' n : ℤ, ‖c1 n‖) ≤ M)
    (hhas : ∀ t : ℝ, HasSum (fun n : ℤ => c1 n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) (f t))
    (u : Fin d → ℤ) (s : ℝ) :
    HasAbsFourierBound (fun x : Fin d → ℝ => f ((∑ i : Fin d, (u i : ℝ) * x i) - s)) M := by
  by_cases hu : u = 0
  · subst hu
    have hconst : (fun x : Fin d → ℝ => f ((∑ i : Fin d, ((0 : Fin d → ℤ) i : ℝ) * x i) - s)) =
        fun _ => f (-s) := by ext x; simp
    rw [hconst]
    refine (hasAbsFourierBound_const (f (-s))).mono ?_
    have hnorm : ‖f (-s)‖ ≤ ∑' n : ℤ, ‖c1 n‖ := by
      rw [← (hhas (-s)).tsum_eq]
      have hterm : Summable (fun n : ℤ => ‖c1 n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((-s : ℝ) : ℂ))‖) := by
        refine hsum.congr fun n => ?_
        rw [norm_mul]
        have : ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((-s : ℝ) : ℂ))‖ = 1 := by
          rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((-s : ℝ) : ℂ) =
              ((2 * Real.pi * (n : ℝ) * (-s) : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [this, mul_one]
      calc ‖∑' n : ℤ, c1 n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((-s : ℝ) : ℂ))‖
          ≤ ∑' n : ℤ, ‖c1 n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((-s : ℝ) : ℂ))‖ :=
            norm_tsum_le_tsum_norm hterm
        _ = ∑' n : ℤ, ‖c1 n‖ := by
            congr 1; ext n
            rw [norm_mul]
            have : ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((-s : ℝ) : ℂ))‖ = 1 := by
              rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((-s : ℝ) : ℂ) =
                  ((2 * Real.pi * (n : ℝ) * (-s) : ℝ) : ℂ) * Complex.I by push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I _
            rw [this, mul_one]
    exact hnorm.trans hle
  · let emb : ℤ → (Fin d → ℤ) := fun n => n • u
    have hinj : Function.Injective emb := by
      have hex : ∃ i : Fin d, u i ≠ 0 := by
        by_contra hall
        exact hu (funext fun i => by by_contra hne; exact hall ⟨i, hne⟩)
      obtain ⟨i, hi⟩ := hex
      intro m n hmn
      have hmi : m * u i = n * u i := by
        simpa [emb, Pi.smul_apply, smul_eq_mul] using congrFun hmn i
      exact mul_right_cancel₀ hi hmi
    let g : ℤ → ℂ := fun n => c1 n * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ))
    let c : (Fin d → ℤ) → ℂ := Function.extend emb g (0 : (Fin d → ℤ) → ℂ)
    have hgnorm : ∀ n : ℤ, ‖g n‖ = ‖c1 n‖ := by
      intro n
      simp only [g, norm_mul]
      have : ‖Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ))‖ = 1 := by
        rw [show -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (s : ℂ) =
            ((-2 * Real.pi * (n : ℝ) * s : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [this, mul_one]
    have hnorm_ext : (fun v : Fin d → ℤ => ‖c v‖) =
        Function.extend emb (fun n => ‖c1 n‖) (0 : (Fin d → ℤ) → ℝ) := by
      ext v
      by_cases hv : ∃ n : ℤ, emb n = v
      · obtain ⟨n, rfl⟩ := hv
        simp only [c]
        rw [hinj.extend_apply g (0 : (Fin d → ℤ) → ℂ) n,
          hinj.extend_apply (fun n => ‖c1 n‖) (0 : (Fin d → ℤ) → ℝ) n, hgnorm n]
      · simp only [c]
        rw [Function.extend_apply' g (0 : (Fin d → ℤ) → ℂ) v hv,
          Function.extend_apply' (fun n => ‖c1 n‖) (0 : (Fin d → ℤ) → ℝ) v hv,
          Pi.zero_apply, Pi.zero_apply, norm_zero]
    have hhas_ext : HasSum (Function.extend emb (fun n => ‖c1 n‖) (0 : (Fin d → ℤ) → ℝ)) (∑' n : ℤ, ‖c1 n‖) := by
      refine (hinj.hasSum_iff (f := Function.extend emb (fun n => ‖c1 n‖) (0 : (Fin d → ℤ) → ℝ)) (fun v hv =>
        Function.extend_apply' (fun n => ‖c1 n‖) (0 : (Fin d → ℤ) → ℝ) v
          (by simpa [Set.mem_range] using hv))).mp ?_
      refine hsum.hasSum.congr_fun fun n => ?_
      exact hinj.extend_apply (fun n => ‖c1 n‖) (0 : (Fin d → ℤ) → ℝ) n
    have hsum_c : Summable (fun v : Fin d → ℤ => ‖c v‖) := by
      rw [hnorm_ext]
      exact hhas_ext.summable
    refine ⟨c, hsum_c, ?_, fun x => ?_⟩
    · rw [hnorm_ext, hhas_ext.tsum_eq]
      exact hle
    · refine (hinj.hasSum_iff (f := fun v => c v * eTerm v x) (fun v hv => by
        have hcv : c v = 0 := Function.extend_apply' g (0 : (Fin d → ℤ) → ℂ) v
          (by simpa [Set.mem_range] using hv)
        simp [hcv])).mp ?_
      refine (hhas ((∑ i : Fin d, (u i : ℝ) * x i) - s)).congr_fun fun n => ?_
      simp only [Function.comp_apply, c]
      rw [hinj.extend_apply g (0 : (Fin d → ℤ) → ℂ) n]
      simp only [g, eTerm, emb, Pi.smul_apply, smul_eq_mul]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      have hsum_n : ∑ i : Fin d, ((n * u i : ℤ) : ℂ) * (x i : ℂ) =
          (n : ℂ) * ∑ i : Fin d, (u i : ℂ) * (x i : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast; ring
      rw [hsum_n]
      simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
      ring

/-! ### Unimodular Matrix Inverse and Torsion Coset Characterization -/

/-- The integer inverse `det(U) • adjugate(U)` of the unimodular coordinate matrix `U = C.coord`. -/
def cosetInvCoord {d : ℕ} (C : TorsionCoset d) : Matrix (Fin d) (Fin d) ℤ :=
  C.coord.det • C.coord.adjugate

/-- The `j`-th row of `cosetInvCoord C`. -/
def cosetInvRow {d : ℕ} (C : TorsionCoset d) (j : Fin d) : Fin d → ℤ :=
  fun i => cosetInvCoord C j i

lemma coset_det_mul_det {d : ℕ} (C : TorsionCoset d) : C.coord.det * C.coord.det = 1 := by
  rcases C.unimodular with h | h <;> simp [h]

lemma coset_coord_mul_invCoord {d : ℕ} (C : TorsionCoset d) :
    C.coord * cosetInvCoord C = 1 := by
  unfold cosetInvCoord
  rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, coset_det_mul_det C, one_smul]

lemma coset_invCoord_mul_coord {d : ℕ} (C : TorsionCoset d) :
    cosetInvCoord C * C.coord = 1 := by
  unfold cosetInvCoord
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, coset_det_mul_det C, one_smul]

lemma coset_invCoord_coord_sum {d : ℕ} (C : TorsionCoset d) (j k : Fin d) :
    ∑ i : Fin d, (cosetInvCoord C j i : ℝ) * (C.coord i k : ℝ) = if j = k then 1 else 0 := by
  have h : (cosetInvCoord C * C.coord) j k = (1 : Matrix (Fin d) (Fin d) ℤ) j k := by
    rw [coset_invCoord_mul_coord C]
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  have hcast : ((∑ i : Fin d, cosetInvCoord C j i * C.coord i k : ℤ) : ℝ) =
      ((if j = k then (1 : ℤ) else 0) : ℝ) := by
    exact_mod_cast h
  simpa [Int.cast_sum, Int.cast_mul, apply_ite] using hcast

lemma coset_coord_invCoord_sum {d : ℕ} (C : TorsionCoset d) (i k : Fin d) :
    ∑ j : Fin d, (C.coord i j : ℝ) * (cosetInvCoord C j k : ℝ) = if i = k then 1 else 0 := by
  have h : (C.coord * cosetInvCoord C) i k = (1 : Matrix (Fin d) (Fin d) ℤ) i k := by
    rw [coset_coord_mul_invCoord C]
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  have hcast : ((∑ j : Fin d, C.coord i j * cosetInvCoord C j k : ℤ) : ℝ) =
      ((if i = k then (1 : ℤ) else 0) : ℝ) := by
    exact_mod_cast h
  simpa [Int.cast_sum, Int.cast_mul, apply_ite] using hcast

lemma coset_mem_toSet_iff {d : ℕ} (C : TorsionCoset d) (x : Fin d → ℝ) :
    x ∈ C.toSet ↔ ∀ j : Fin d, C.rank ≤ j.val →
      ∃ m : ℤ, (∑ i : Fin d, (cosetInvRow C j i : ℝ) * x i) - (C.shift j : ℝ) = (m : ℝ) := by
  constructor
  · rintro ⟨y, m, hy, hx⟩ j hj
    refine ⟨∑ i : Fin d, cosetInvCoord C j i * m i, ?_⟩
    have hcalc : ∑ i : Fin d, (cosetInvRow C j i : ℝ) * x i =
        y j + ((∑ i : Fin d, cosetInvCoord C j i * m i : ℤ) : ℝ) := by
      simp only [cosetInvRow, hx, mul_add, Finset.sum_add_distrib, Int.cast_sum, Int.cast_mul]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ k : Fin d, ∑ i : Fin d, (cosetInvCoord C j i : ℝ) * ((C.coord i k : ℝ) * y k) =
          (if j = k then 1 else 0) * y k := by
        intro k
        simp_rw [← mul_assoc, ← Finset.sum_mul, coset_invCoord_coord_sum C]
      simp_rw [hterm]
      simp
    rw [hcalc, hy j hj, add_sub_cancel_left]
  · intro h
    choose m' hm' using h
    let y : Fin d → ℝ := fun j =>
      if hlt : j.val < C.rank then ∑ i : Fin d, (cosetInvRow C j i : ℝ) * x i else (C.shift j : ℝ)
    let n : Fin d → ℤ := fun j =>
      if hlt : j.val < C.rank then 0 else m' j (not_lt.mp hlt)
    refine ⟨y, fun i => ∑ j : Fin d, C.coord i j * n j, ?_, ?_⟩
    · intro j hj
      simp [y, not_lt.mpr hj]
    · intro i
      have hyn : ∀ j : Fin d, y j + (n j : ℝ) = ∑ k : Fin d, (cosetInvCoord C j k : ℝ) * x k := by
        intro j
        by_cases hlt : j.val < C.rank
        · simp [y, n, hlt, cosetInvRow]
        · have hj : C.rank ≤ j.val := not_lt.mp hlt
          simp only [y, n, hlt, ↓reduceDIte]
          have := hm' j hj
          simp only [cosetInvRow] at this
          linarith
      have hsum : (∑ j : Fin d, (C.coord i j : ℝ) * y j) + ((∑ j : Fin d, C.coord i j * n j : ℤ) : ℝ) =
          ∑ j : Fin d, (C.coord i j : ℝ) * (y j + (n j : ℝ)) := by
        simp only [Int.cast_sum, Int.cast_mul, mul_add, Finset.sum_add_distrib]
      rw [hsum]
      simp_rw [hyn, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ k : Fin d, ∑ j : Fin d, (C.coord i j : ℝ) * ((cosetInvCoord C j k : ℝ) * x k) =
          (if i = k then 1 else 0) * x k := by
        intro k
        simp_rw [← mul_assoc, ← Finset.sum_mul, coset_coord_invCoord_sum C]
      simp_rw [hterm]
      simp

/-! ### Integer Trigonometric Polynomials and Single-Coset Cutoff Annihilation -/

/-- A trigonometric polynomial with integer Fourier coefficients. -/
def IsIntTrigPoly {d : ℕ} (φ : (Fin d → ℝ) → ℂ) : Prop :=
  ∃ (F : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℤ),
    ∀ x : Fin d → ℝ, φ x = ∑ w ∈ F, (c w : ℂ) * eTerm w x

lemma isIntTrigPoly_smoothPeriodic {d : ℕ} {φ : (Fin d → ℝ) → ℂ} (h : IsIntTrigPoly φ) :
    SmoothPeriodic φ := by
  obtain ⟨F, c, hφ⟩ := h
  have heq : φ = fun x => ∑ w ∈ F, (c w : ℂ) * eTerm w x := funext hφ
  rw [heq]
  exact smoothPeriodic_finset_sum F _ fun w _ => smoothPeriodic_const_mul _ (eTerm_smoothPeriodic w)

lemma isIntTrigPoly_arrayPairing_int {d : ℕ} {a : (Fin d → ℤ) → ℤ} {B : ℕ}
    (hB : ∀ v, |a v| ≤ (B : ℤ)) {φ : (Fin d → ℝ) → ℂ} (h : IsIntTrigPoly φ) :
    ∃ N : ℤ, arrayPairing a φ = (N : ℂ) := by
  obtain ⟨F, c, hφ⟩ := h
  have heq : φ = fun x => ∑ w ∈ F, (c w : ℂ) * eTerm w x := funext hφ
  refine ⟨∑ w ∈ F, c w * a (-w), ?_⟩
  rw [heq, arrayPairing_finset_sum hB F _ (fun w _ => smoothPeriodic_const_mul _ (eTerm_smoothPeriodic w))]
  simp_rw [arrayPairing_const_mul, arrayPairing_eTerm]
  push_cast
  rfl

lemma isIntTrigPoly_one {d : ℕ} : IsIntTrigPoly (fun _ : Fin d → ℝ => (1 : ℂ)) :=
  ⟨{0}, fun _ => 1, fun x => by simp [eTerm_zero]⟩

lemma isIntTrigPoly_mul {d : ℕ} {φ ψ : (Fin d → ℝ) → ℂ}
    (hφ : IsIntTrigPoly φ) (hψ : IsIntTrigPoly ψ) : IsIntTrigPoly (φ * ψ) := by
  obtain ⟨F1, c1, h1⟩ := hφ
  obtain ⟨F2, c2, h2⟩ := hψ
  let F : Finset (Fin d → ℤ) := (F1 ×ˢ F2).image fun p => p.1 + p.2
  let c : (Fin d → ℤ) → ℤ := fun w =>
    ∑ p ∈ (F1 ×ˢ F2).filter (fun p => p.1 + p.2 = w), c1 p.1 * c2 p.2
  refine ⟨F, c, fun x => ?_⟩
  simp only [Pi.mul_apply, h1 x, h2 x, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hprod_sum : ∑ p ∈ F1 ×ˢ F2, (c1 p.1 : ℂ) * eTerm p.1 x * ((c2 p.2 : ℂ) * eTerm p.2 x) =
      ∑ y ∈ F1, ∑ z ∈ F2, (c1 y : ℂ) * eTerm y x * ((c2 z : ℂ) * eTerm z x) :=
    Finset.sum_product F1 F2 fun p => (c1 p.1 : ℂ) * eTerm p.1 x * ((c2 p.2 : ℂ) * eTerm p.2 x)
  rw [← hprod_sum]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := F1 ×ˢ F2) (t := F) (g := fun p => p.1 + p.2)
    (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    (f := fun p => (c1 p.1 : ℂ) * eTerm p.1 x * ((c2 p.2 : ℂ) * eTerm p.2 x))
  rw [← hfib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [c, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpw : p.1 + p.2 = w := (Finset.mem_filter.mp hp).2
  rw [← hpw, eTerm_add]
  ring

lemma isIntTrigPoly_finset_prod {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin d → ℝ) → ℂ) (hf : ∀ i ∈ s, IsIntTrigPoly (f i)) :
    IsIntTrigPoly (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using isIntTrigPoly_one
  | @insert j s hj ih =>
    have hprod : (fun x => ∏ i ∈ insert j s, f i x) = f j * (fun x => ∏ i ∈ s, f i x) := by
      ext x; simp [Finset.prod_insert hj]
    rw [hprod]
    exact isIntTrigPoly_mul (hf j (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isIntTrigPoly_aeval_poly {d : ℕ} (P : Polynomial ℤ) (χ : Fin d → ℤ) :
    IsIntTrigPoly (fun x : Fin d → ℝ => Polynomial.aeval (eTerm χ x) P) := by
  let F : Finset (Fin d → ℤ) := P.support.image fun k => k • χ
  let c : (Fin d → ℤ) → ℤ := fun w => ∑ k ∈ P.support.filter (fun k => k • χ = w), P.coeff k
  refine ⟨F, c, fun x => ?_⟩
  dsimp only
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp only [eq_intCast]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := P.support) (t := F) (g := fun k => k • χ)
    (fun k hk => Finset.mem_image.mpr ⟨k, hk, rfl⟩)
    (f := fun k => (P.coeff k : ℂ) * (eTerm χ x) ^ k)
  rw [← hfib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [c, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkw : k • χ = w := (Finset.mem_filter.mp hk).2
  rw [← hkw, eTerm_smul_nat]

/-- The transverse coordinate index set `{j : Fin d | C.rank ≤ j.val}`. -/
def cosetTransFinset {d : ℕ} (C : TorsionCoset d) : Finset (Fin d) :=
  Finset.univ.filter fun j : Fin d => C.rank ≤ j.val

/-- Single-coset smooth periodic cutoff `χ_{C, ε}(x) = ∏_{j ≥ r} perBump ε (row_j · x - t_j)`. -/
def cosetCutoff {d : ℕ} (C : TorsionCoset d) (ε : ℝ) (x : Fin d → ℝ) : ℂ :=
  ∏ j ∈ cosetTransFinset C, perBump ε ((∑ i : Fin d, (cosetInvRow C j i : ℝ) * x i) - (C.shift j : ℝ))

lemma cosetCutoff_smoothPeriodic {d : ℕ} (C : TorsionCoset d) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    SmoothPeriodic (cosetCutoff C ε) := by
  refine smoothPeriodic_finset_prod (cosetTransFinset C) _ fun j _ => ?_
  constructor
  · refine (perBump_contDiff hε hε1).comp ?_
    refine ContDiff.sub ?_ contDiff_const
    refine ContDiff.sum fun i _ => ?_
    exact ContDiff.mul contDiff_const (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contDiff
  · intro x m
    dsimp only
    have hshift : (∑ i : Fin d, (cosetInvRow C j i : ℝ) * (x i + (m i : ℝ))) - (C.shift j : ℝ) =
        ((∑ i : Fin d, (cosetInvRow C j i : ℝ) * x i) - (C.shift j : ℝ)) +
          ((∑ i : Fin d, cosetInvRow C j i * m i : ℤ) : ℝ) := by
      simp only [mul_add, Finset.sum_add_distrib, Int.cast_sum, Int.cast_mul]
      ring
    rw [hshift, perBump_periodic]

lemma cosetCutoff_one_near {d : ℕ} (C : TorsionCoset d) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {x : Fin d → ℝ} (hx : x ∈ C.toSet) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : Fin d → ℝ, (∀ i : Fin d, |y i - x i| < r) → cosetCutoff C ε y = 1 := by
  have hmem := (coset_mem_toSet_iff C x).mp hx
  let L : ℝ := 1 + ∑ j : Fin d, ∑ i : Fin d, |(cosetInvRow C j i : ℝ)|
  have hL_pos : 0 < L := by
    have : 0 ≤ ∑ j : Fin d, ∑ i : Fin d, |(cosetInvRow C j i : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  refine ⟨ε / (8 * L), by positivity, fun y hy => ?_⟩
  unfold cosetCutoff
  refine Finset.prod_eq_one fun j hj => ?_
  obtain ⟨m, hm⟩ := hmem j (Finset.mem_filter.mp hj).2
  refine perBump_one_of_near_int hε hε1 (m := m) ?_
  have hdiff : ((∑ i : Fin d, (cosetInvRow C j i : ℝ) * y i) - (C.shift j : ℝ)) - (m : ℝ) =
      ∑ i : Fin d, (cosetInvRow C j i : ℝ) * (y i - x i) := by
    rw [← hm]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  have hsum_le : ∑ i : Fin d, |(cosetInvRow C j i : ℝ)| ≤ L := by
    have h1 : ∑ i : Fin d, |(cosetInvRow C j i : ℝ)| ≤
        ∑ j' : Fin d, ∑ i : Fin d, |(cosetInvRow C j' i : ℝ)| :=
      Finset.single_le_sum (f := fun j' : Fin d => ∑ i : Fin d, |(cosetInvRow C j' i : ℝ)|)
        (fun j' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    linarith
  calc |∑ i : Fin d, (cosetInvRow C j i : ℝ) * (y i - x i)|
      ≤ ∑ i : Fin d, |(cosetInvRow C j i : ℝ) * (y i - x i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, |(cosetInvRow C j i : ℝ)| * |y i - x i| := by simp_rw [abs_mul]
    _ ≤ ∑ i : Fin d, |(cosetInvRow C j i : ℝ)| * (ε / (8 * L)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_of_lt (hy i)) (abs_nonneg _)
    _ = (∑ i : Fin d, |(cosetInvRow C j i : ℝ)|) * (ε / (8 * L)) := by rw [← Finset.sum_mul]
    _ ≤ L * (ε / (8 * L)) := by gcongr
    _ = ε / 8 := by field_simp [hL_pos.ne']

lemma cosetCutoff_zero_at_origin {d : ℕ} (C : TorsionCoset d) (h0 : (0 : Fin d → ℝ) ∉ C.toSet) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → cosetCutoff C ε 0 = 0 := by
  have hnot := mt (coset_mem_toSet_iff C 0).mpr h0
  have hex : ∃ j : Fin d, C.rank ≤ j.val ∧ ∀ m : ℤ, -(C.shift j : ℝ) ≠ (m : ℝ) := by
    by_contra hall
    apply hnot
    intro j hj
    by_contra hno
    exact hall ⟨j, hj, fun m hm => hno ⟨m, by simpa using hm⟩⟩
  obtain ⟨j₀, hj₀, hnotint⟩ := hex
  have hdist_pos : 0 < |-(C.shift j₀ : ℝ) - (round (-(C.shift j₀ : ℝ)) : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (hnotint _))
  refine ⟨|-(C.shift j₀ : ℝ) - (round (-(C.shift j₀ : ℝ)) : ℝ)|, hdist_pos, fun ε hε hεle => ?_⟩
  unfold cosetCutoff
  refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩) ?_
  have hzero : (∑ i : Fin d, (cosetInvRow C j₀ i : ℝ) * (0 : Fin d → ℝ) i) - (C.shift j₀ : ℝ) =
      -(C.shift j₀ : ℝ) := by simp
  rw [hzero]
  unfold perBump
  have habs : 1 / 4 ≤ |(-(C.shift j₀ : ℝ) - (round (-(C.shift j₀ : ℝ)) : ℝ)) / ε| := by
    rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]
    linarith
  simp [stdBump_zero_of_abs_ge habs]

lemma exists_uniform_eps_zero_at_origin {d : ℕ} (S' : Finset (TorsionCoset d))
    (hS' : ∀ C ∈ S', (0 : Fin d → ℝ) ∉ C.toSet) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ C ∈ S', ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → cosetCutoff C ε 0 = 0 := by
  induction S' using Finset.induction_on with
  | empty =>
    exact ⟨1, zero_lt_one, le_rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert C₀ T hC₀ ih =>
    obtain ⟨εT, hεT_pos, hεT_le, hT⟩ := ih (fun C hC => hS' C (Finset.mem_insert_of_mem hC))
    obtain ⟨ε₀, hε₀_pos, hC₀_z⟩ := cosetCutoff_zero_at_origin C₀ (hS' C₀ (Finset.mem_insert_self _ _))
    refine ⟨min εT ε₀, lt_min hεT_pos hε₀_pos, (min_le_left _ _).trans hεT_le, fun C hC ε hε hεle => ?_⟩
    rcases Finset.mem_insert.mp hC with rfl | hCT
    · exact hC₀_z ε hε (hεle.trans (min_le_right _ _))
    · exact hT C hCT ε hε (hεle.trans (min_le_left _ _))

lemma zpow_sub_one_factor {d : ℕ} (u : Fin d → ℤ) (s : ℝ) (m : ℤ) :
    ∃ (R : (Fin d → ℝ) → ℂ) (M : ℝ), HasAbsFourierBound R M ∧
      ∀ x : Fin d → ℝ,
        (Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin d, (u i : ℝ) * x i) - s))) ^ m - 1 =
          R x * (Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin d, (u i : ℝ) * x i) - s)) - 1) := by
  let z : (Fin d → ℝ) → ℂ := fun x =>
    Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin d, (u i : ℝ) * x i) - s))
  have hz_eq : ∀ x : Fin d → ℝ, z x = Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ)) * eTerm u x := by
    intro x
    simp only [z, eTerm, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hz_pow : ∀ (k : ℤ), ∃ M : ℝ, HasAbsFourierBound (fun x => (z x) ^ k) M := by
    intro k
    refine ⟨‖(Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ))) ^ k‖ * 1, ?_⟩
    have hfun : (fun x : Fin d → ℝ => (z x) ^ k) =
        fun x => (Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ))) ^ k * eTerm (k • u) x := by
      ext x; rw [hz_eq, mul_zpow, eTerm_zsmul]
    rw [hfun]
    exact (hasAbsFourierBound_eTerm (k • u)).const_mul _
  cases m with
  | ofNat n =>
    refine ⟨fun x => ∑ k ∈ Finset.range n, (z x) ^ k, ?_, ?_, fun x => ?_⟩
    · exact ∑ k ∈ Finset.range n, (hz_pow (k : ℤ)).choose
    · refine hasAbsFourierBound_finset_sum (Finset.range n) (fun k x => (z x) ^ k)
        (fun k => (hz_pow (k : ℤ)).choose) fun k _ => ?_
      simpa using (hz_pow (k : ℤ)).choose_spec
    · change (z x) ^ (Int.ofNat n) - 1 = (∑ k ∈ Finset.range n, (z x) ^ k) * (z x - 1)
      rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact (geom_sum_mul (z x) n).symm
  | negSucc n =>
    let R : (Fin d → ℝ) → ℂ := fun x =>
      -(z x) ^ (-(n + 1 : ℤ)) * ∑ k ∈ Finset.range (n + 1), (z x) ^ k
    obtain ⟨M0, hM0⟩ := hz_pow (-(n + 1 : ℤ))
    have hsum_R : HasAbsFourierBound (fun x => ∑ k ∈ Finset.range (n + 1), (z x) ^ k)
        (∑ k ∈ Finset.range (n + 1), (hz_pow (k : ℤ)).choose) :=
      hasAbsFourierBound_finset_sum (Finset.range (n + 1)) (fun k x => (z x) ^ k)
        (fun k => (hz_pow (k : ℤ)).choose) fun k _ => by simpa using (hz_pow (k : ℤ)).choose_spec
    refine ⟨R, (‖(-1 : ℂ)‖ * M0) * (∑ k ∈ Finset.range (n + 1), (hz_pow (k : ℤ)).choose), ?_, fun x => ?_⟩
    · have hR_eq : R = (fun x => (-1 : ℂ) * (z x) ^ (-(n + 1 : ℤ))) *
          (fun x => ∑ k ∈ Finset.range (n + 1), (z x) ^ k) := by
        ext x; simp [R]
      rw [hR_eq]
      exact (hM0.const_mul (-1 : ℂ)).mul hsum_R
    · change (z x) ^ (Int.negSucc n) - 1 = R x * (z x - 1)
      have hzne : z x ≠ 0 := Complex.exp_ne_zero _
      have hgeom := geom_sum_mul (z x) (n + 1)
      have hzneg : (z x) ^ (-(n + 1 : ℤ)) = ((z x) ^ (n + 1))⁻¹ := by
        rw [show -(n + 1 : ℤ) = -(((n + 1 : ℕ) : ℤ)) by push_cast; ring, zpow_neg, zpow_natCast]
      dsimp only [R]
      rw [zpow_negSucc, mul_assoc, hgeom, hzneg]
      field_simp [pow_ne_zero (n + 1) hzne]
      ring

lemma prod_sub_one_telescope {d : ℕ} {ι : Type*} (s : Finset ι)
    (a : ι → (Fin d → ℝ) → ℂ) (ha : ∀ j ∈ s, ∃ M : ℝ, HasAbsFourierBound (a j) M) :
    ∃ (G : ι → (Fin d → ℝ) → ℂ) (M : ι → ℝ),
      (∀ j ∈ s, HasAbsFourierBound (G j) (M j)) ∧
      ∀ x : Fin d → ℝ, (∏ j ∈ s, a j x) - 1 = ∑ j ∈ s, G j x * (a j x - 1) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ => 0, fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), fun _ => by simp⟩
  | @insert j₀ s hj₀ ih =>
    obtain ⟨G, M, hGM, heq⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    let P : (Fin d → ℝ) → ℂ := fun x => ∏ j ∈ s, a j x
    let Ma : ι → ℝ := fun j => if h : j ∈ s then (ha j (Finset.mem_insert_of_mem h)).choose else 1
    have hP_bound : HasAbsFourierBound P (∏ j ∈ s, Ma j) :=
      hasAbsFourierBound_finset_prod s a Ma fun j hj => by
        simp only [Ma, hj, ↓reduceDIte]
        exact (ha j (Finset.mem_insert_of_mem hj)).choose_spec
    refine ⟨fun j => if j = j₀ then P else G j,
            fun j => if j = j₀ then ∏ i ∈ s, Ma i else M j, ?_, fun x => ?_⟩
    · intro j hj
      by_cases hjj : j = j₀
      · subst hjj; simpa using hP_bound
      · have hjs : j ∈ s := (Finset.mem_insert.mp hj).resolve_left hjj
        simpa [hjj] using hGM j hjs
    · rw [Finset.prod_insert hj₀, Finset.sum_insert hj₀]
      simp only [↓reduceIte]
      have hsum_congr : ∑ j ∈ s, (if j = j₀ then P else G j) x * (a j x - 1) =
          ∑ j ∈ s, G j x * (a j x - 1) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
        simp [hne]
      rw [hsum_congr, ← heq x]
      dsimp only [P]
      ring

lemma isIntTrigPoly_factor_on_coset {d : ℕ} (C : TorsionCoset d) {Q : (Fin d → ℝ) → ℂ}
    (hQ : IsIntTrigPoly Q) (hvan : ∀ x ∈ C.toSet, Q x = 0) :
    ∃ (G : Fin d → (Fin d → ℝ) → ℂ) (M : Fin d → ℝ),
      (∀ j ∈ cosetTransFinset C, HasAbsFourierBound (G j) (M j)) ∧
      ∀ x : Fin d → ℝ, Q x = ∑ j ∈ cosetTransFinset C,
        G j x * (Complex.exp (2 * Real.pi * Complex.I *
          ((∑ i : Fin d, (cosetInvRow C j i : ℝ) * x i) - (C.shift j : ℝ))) - 1) := by
  obtain ⟨F, c, hQeq⟩ := hQ
  let z : Fin d → (Fin d → ℝ) → ℂ := fun j x =>
    Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin d, (cosetInvRow C j i : ℝ) * x i) - (C.shift j : ℝ)))
  have hsingle : ∀ w : Fin d → ℤ,
      ∃ (Gw : Fin d → (Fin d → ℝ) → ℂ) (Mw : Fin d → ℝ),
        (∀ j ∈ cosetTransFinset C, HasAbsFourierBound (Gw j) (Mw j)) ∧
        ∀ x : Fin d → ℝ,
          let y : Fin d → ℝ := fun j => ∑ i : Fin d, (cosetInvRow C j i : ℝ) * x i
          let ybase : Fin d → ℝ := fun j => if j.val < C.rank then y j else (C.shift j : ℝ)
          let xbase : Fin d → ℝ := fun i => ∑ j : Fin d, (C.coord i j : ℝ) * ybase j
          eTerm w x - eTerm w xbase = ∑ j ∈ cosetTransFinset C, Gw j x * (z j x - 1) := by
    intro w
    let w' : Fin d → ℤ := fun j => ∑ i : Fin d, C.coord i j * w i
    let vfree : Fin d → ℤ := fun i =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < C.rank), w' j * cosetInvRow C j i
    let α : ℂ := Complex.exp (2 * Real.pi * Complex.I *
      ∑ j ∈ cosetTransFinset C, (w' j : ℂ) * ((C.shift j : ℝ) : ℂ))
    have hxbase_eTerm : ∀ x : Fin d → ℝ,
        let y : Fin d → ℝ := fun j => ∑ i : Fin d, (cosetInvRow C j i : ℝ) * x i
        let ybase : Fin d → ℝ := fun j => if j.val < C.rank then y j else (C.shift j : ℝ)
        let xbase : Fin d → ℝ := fun i => ∑ j : Fin d, (C.coord i j : ℝ) * ybase j
        eTerm w xbase = α * eTerm vfree x := by
      intro x
      dsimp only [eTerm, α, vfree]
      rw [← Complex.exp_add]
      congr 1
      have hdot : ∑ i : Fin d, (w i : ℂ) * ((∑ j : Fin d, (C.coord i j : ℝ) *
            (if j.val < C.rank then ∑ k : Fin d, (cosetInvRow C j k : ℝ) * x k else (C.shift j : ℝ)) : ℝ) : ℂ) =
          (∑ j ∈ cosetTransFinset C, (w' j : ℂ) * ((C.shift j : ℝ) : ℂ)) +
          (∑ i : Fin d, ((∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < C.rank),
            w' j * cosetInvRow C j i : ℤ) : ℂ) * (x i : ℂ)) := by
        simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hstep1 : ∑ j : Fin d, ∑ i : Fin d, (w i : ℂ) * ((C.coord i j : ℂ) *
            ((if j.val < C.rank then ∑ k : Fin d, (cosetInvRow C j k : ℝ) * x k else (C.shift j : ℝ) : ℝ) : ℂ)) =
            ∑ j : Fin d, (w' j : ℂ) *
            ((if j.val < C.rank then ∑ k : Fin d, (cosetInvRow C j k : ℝ) * x k else (C.shift j : ℝ) : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [w', Int.cast_sum, Int.cast_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hstep1]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => C.rank ≤ j.val)]
        have hcomp_filt : Finset.univ.filter (fun j : Fin d => ¬ C.rank ≤ j.val) =
            Finset.univ.filter (fun j : Fin d => j.val < C.rank) := by
          ext j; simp
        rw [hcomp_filt]
        congr 1
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hnotlt : ¬ j.val < C.rank := Nat.not_lt.mpr (Finset.mem_filter.mp hj).2
          simp [hnotlt]
        · have hleft : ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < C.rank),
              (w' j : ℂ) * ((if j.val < C.rank then ∑ k : Fin d, (cosetInvRow C j k : ℝ) * x k else (C.shift j : ℝ) : ℝ) : ℂ) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < C.rank),
                ∑ k : Fin d, (w' j : ℂ) * (cosetInvRow C j k : ℂ) * (x k : ℂ) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hlt : j.val < C.rank := (Finset.mem_filter.mp hj).2
            simp only [hlt, ↓reduceIte, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
              Finset.mul_sum, mul_assoc]
          rw [hleft, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
      rw [hdot, mul_add]
    have hx_ratio : ∀ x : Fin d → ℝ,
        let y : Fin d → ℝ := fun j => ∑ i : Fin d, (cosetInvRow C j i : ℝ) * x i
        let ybase : Fin d → ℝ := fun j => if j.val < C.rank then y j else (C.shift j : ℝ)
        let xbase : Fin d → ℝ := fun i => ∑ j : Fin d, (C.coord i j : ℝ) * ybase j
        eTerm w x = eTerm w xbase * ∏ j ∈ cosetTransFinset C, (z j x) ^ (w' j) := by
      intro x
      dsimp only [eTerm, z]
      have hprod : ∏ j ∈ cosetTransFinset C,
          (Complex.exp (2 * Real.pi * Complex.I *
            ((∑ i : Fin d, (cosetInvRow C j i : ℝ) * x i) - (C.shift j : ℝ)))) ^ (w' j) =
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ j ∈ cosetTransFinset C, (w' j : ℂ) *
              (((∑ i : Fin d, (cosetInvRow C j i : ℝ) * x i) - (C.shift j : ℝ) : ℝ) : ℂ)) := by
        rw [Finset.mul_sum, Complex.exp_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Complex.exp_intCast_mul]
        congr 1; push_cast; ring
      rw [hprod, ← Complex.exp_add]
      congr 1
      rw [← mul_add]
      congr 1
      let yv : Fin d → ℝ := fun j => ∑ k : Fin d, (cosetInvRow C j k : ℝ) * x k
      have hxy : ∀ i : Fin d, x i = ∑ j : Fin d, (C.coord i j : ℝ) * yv j := by
        intro i
        dsimp only [yv]
        simp_rw [cosetInvRow, Finset.mul_sum]
        rw [Finset.sum_comm]
        have ht : ∀ k : Fin d, ∑ j : Fin d, (C.coord i j : ℝ) * ((cosetInvCoord C j k : ℝ) * x k) =
            (if i = k then 1 else 0) * x k := by
          intro k
          simp_rw [← mul_assoc, ← Finset.sum_mul, coset_coord_invCoord_sum C]
        simp_rw [ht]
        simp
      have hdot_full : ∑ i : Fin d, (w i : ℂ) * (x i : ℂ) =
          ∑ j : Fin d, (w' j : ℂ) * (yv j : ℂ) := by
        conv_lhs =>
          arg 2; ext i; rw [hxy i]
        simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [w', Int.cast_sum, Int.cast_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hdot_base : ∑ i : Fin d, (w i : ℂ) * ((∑ j : Fin d, (C.coord i j : ℝ) *
            (if j.val < C.rank then yv j else (C.shift j : ℝ)) : ℝ) : ℂ) =
          ∑ j : Fin d, (w' j : ℂ) *
            ((if j.val < C.rank then yv j else (C.shift j : ℝ) : ℝ) : ℂ) := by
        simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [w', Int.cast_sum, Int.cast_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      change ∑ i : Fin d, (w i : ℂ) * (x i : ℂ) =
        (∑ i : Fin d, (w i : ℂ) * ((∑ j : Fin d, (C.coord i j : ℝ) *
          (if j.val < C.rank then yv j else (C.shift j : ℝ)) : ℝ) : ℂ)) +
        ∑ j ∈ cosetTransFinset C, (w' j : ℂ) * ((yv j - (C.shift j : ℝ) : ℝ) : ℂ)
      rw [hdot_full, hdot_base]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => C.rank ≤ j.val)]
      conv_rhs =>
        arg 1
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => C.rank ≤ j.val)]
      have hfree_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ C.rank ≤ j.val),
          (w' j : ℂ) * ((if j.val < C.rank then yv j else (C.shift j : ℝ) : ℝ) : ℂ) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ C.rank ≤ j.val),
            (w' j : ℂ) * (yv j : ℂ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : j.val < C.rank := Nat.lt_of_not_ge (Finset.mem_filter.mp hj).2
        simp [hlt]
      rw [hfree_eq, add_right_comm]
      congr 1
      change ∑ j ∈ cosetTransFinset C, _ = (∑ j ∈ cosetTransFinset C, _) + (∑ j ∈ cosetTransFinset C, _)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hnotlt : ¬ j.val < C.rank := Nat.not_lt.mpr (Finset.mem_filter.mp hj).2
      simp only [hnotlt, ↓reduceIte, Complex.ofReal_sub]
      ring
    have ha_bound : ∀ j ∈ cosetTransFinset C, ∃ M : ℝ, HasAbsFourierBound (fun x => (z j x) ^ (w' j)) M := by
      intro j _
      refine ⟨‖(Complex.exp (-2 * Real.pi * Complex.I * ((C.shift j : ℝ) : ℂ))) ^ (w' j)‖ * 1, ?_⟩
      have hfun : (fun x : Fin d → ℝ => (z j x) ^ (w' j)) =
          fun x => (Complex.exp (-2 * Real.pi * Complex.I * ((C.shift j : ℝ) : ℂ))) ^ (w' j) *
            eTerm (w' j • cosetInvRow C j) x := by
        ext x
        have hz1 : z j x = Complex.exp (-2 * Real.pi * Complex.I * ((C.shift j : ℝ) : ℂ)) *
            eTerm (cosetInvRow C j) x := by
          simp only [z, eTerm, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hz1, mul_zpow, eTerm_zsmul]
      rw [hfun]
      exact (hasAbsFourierBound_eTerm (w' j • cosetInvRow C j)).const_mul _
    obtain ⟨Gt, Mt, hGt, htel⟩ := prod_sub_one_telescope (cosetTransFinset C)
      (fun j x => (z j x) ^ (w' j)) ha_bound
    have hfac : ∀ j : Fin d, ∃ (R : (Fin d → ℝ) → ℂ) (M : ℝ), HasAbsFourierBound R M ∧
        ∀ x : Fin d → ℝ, (z j x) ^ (w' j) - 1 = R x * (z j x - 1) :=
      fun j => zpow_sub_one_factor (cosetInvRow C j) (C.shift j : ℝ) (w' j)
    choose R MR hR hReq using hfac
    have hbase_bound : HasAbsFourierBound (fun x => α * eTerm vfree x) (‖α‖ * 1) :=
      (hasAbsFourierBound_eTerm vfree).const_mul α
    refine ⟨fun j x => (α * eTerm vfree x) * (Gt j x * R j x),
            fun j => (‖α‖ * 1) * (Mt j * MR j), ?_, fun x => ?_⟩
    · intro j hj
      exact hbase_bound.mul ((hGt j hj).mul (hR j))
    · dsimp only
      rw [hx_ratio x, hxbase_eTerm x]
      have h1 : α * eTerm vfree x * ∏ j ∈ cosetTransFinset C, z j x ^ w' j - α * eTerm vfree x =
          (α * eTerm vfree x) * ((∏ j ∈ cosetTransFinset C, z j x ^ w' j) - 1) := by ring
      rw [h1, htel x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hReq j x]
      ring
  choose Gw Mw hGw hGweq using hsingle
  refine ⟨fun j x => ∑ w ∈ F, (c w : ℂ) * Gw w j x,
          fun j => ∑ w ∈ F, ‖(c w : ℂ)‖ * Mw w j, ?_, fun x => ?_⟩
  · intro j hj
    exact hasAbsFourierBound_finset_sum F (fun w x => (c w : ℂ) * Gw w j x)
      (fun w => ‖(c w : ℂ)‖ * Mw w j) fun w _ => (hGw w j hj).const_mul (c w : ℂ)
  · let y : Fin d → ℝ := fun j => ∑ i : Fin d, (cosetInvRow C j i : ℝ) * x i
    let ybase : Fin d → ℝ := fun j => if j.val < C.rank then y j else (C.shift j : ℝ)
    let xbase : Fin d → ℝ := fun i => ∑ j : Fin d, (C.coord i j : ℝ) * ybase j
    have hxbase_mem : xbase ∈ C.toSet :=
      ⟨ybase, 0, fun j hj => by simp [ybase, Nat.not_lt.mpr hj], fun i => by simp [xbase]⟩
    have hQbase : Q xbase = 0 := hvan xbase hxbase_mem
    have hdiff : Q x = Q x - Q xbase := by rw [hQbase, sub_zero]
    rw [hdiff, hQeq x, hQeq xbase, ← Finset.sum_sub_distrib]
    have hterm : ∀ w ∈ F, (c w : ℂ) * eTerm w x - (c w : ℂ) * eTerm w xbase =
        ∑ j ∈ cosetTransFinset C, ((c w : ℂ) * Gw w j x) * (z j x - 1) := by
      intro w _
      rw [← mul_sub, hGweq w x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]

lemma cosetCutoff_hasAbsFourierBound {d : ℕ} (C : TorsionCoset d) :
    ∃ M_cut : ℝ, 1 ≤ M_cut ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      HasAbsFourierBound (cosetCutoff C ε) M_cut := by
  obtain ⟨M1, hM1, hbound⟩ := perBump_fourierCoeff1D_bound
  refine ⟨M1 ^ (cosetTransFinset C).card, one_le_pow₀ hM1, fun ε hε hε1 => ?_⟩
  obtain ⟨hsum, hle⟩ := hbound ε hε hε1
  have h1D : ∀ j ∈ cosetTransFinset C,
      HasAbsFourierBound (fun x : Fin d → ℝ =>
        perBump ε ((∑ i : Fin d, (cosetInvRow C j i : ℝ) * x i) - (C.shift j : ℝ))) M1 := fun j _ =>
    hasAbsFourierBound_of_1D hsum hle
      (fun t => hasSum_fourierCoeff1D (perBump_periodic_one ε) (perBump_contDiff hε hε1).continuous hsum t)
      (cosetInvRow C j) (C.shift j : ℝ)
  unfold cosetCutoff
  simpa [Finset.prod_const] using hasAbsFourierBound_finset_prod (cosetTransFinset C) _ (fun _ => M1) h1D

lemma isIntTrigPoly_mul_cosetCutoff_bound {d : ℕ} (C : TorsionCoset d) {Q : (Fin d → ℝ) → ℂ}
    (hQ : IsIntTrigPoly Q) (hvan : ∀ x ∈ C.toSet, Q x = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      HasAbsFourierBound (Q * cosetCutoff C ε) (K * ε) := by
  obtain ⟨G, MG, hG, hQeq⟩ := isIntTrigPoly_factor_on_coset C hQ hvan
  obtain ⟨M1, hM1, hbound1⟩ := perBump_fourierCoeff1D_bound
  obtain ⟨M2, hM2, hbound2⟩ := perBump_diff_fourierCoeff1D_bound
  have hMG_nn : ∀ j ∈ cosetTransFinset C, 0 ≤ MG j := fun j hj => by
    obtain ⟨c, _, hle, _⟩ := hG j hj
    exact le_trans (tsum_nonneg fun _ => norm_nonneg _) hle
  set K : ℝ := ∑ j ∈ cosetTransFinset C, MG j * (M2 * M1 ^ ((cosetTransFinset C).erase j).card)
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun j hj =>
    mul_nonneg (hMG_nn j hj) (mul_nonneg hM2 (pow_nonneg (by linarith) _))
  refine ⟨K, hK_nn, fun ε hε hε1 => ?_⟩
  obtain ⟨hsum1, hle1⟩ := hbound1 ε hε hε1
  obtain ⟨hsum2, hle2⟩ := hbound2 ε hε hε1
  have hper_diff : Function.Periodic
      (fun t : ℝ => (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1) * perBump ε t) 1 := by
    intro t; dsimp only
    have he : Complex.exp (2 * Real.pi * Complex.I * ((t + 1 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((t + 1 : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * (t : ℂ) + (1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [he, perBump_periodic_one ε t]
  have hcont_diff : Continuous
      (fun t : ℝ => (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1) * perBump ε t) :=
    ((by fun_prop : Continuous fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))).sub
      continuous_const).mul (perBump_contDiff hε hε1).continuous
  let term : Fin d → (Fin d → ℝ) → ℂ := fun j x =>
    G j x *
      (((Complex.exp (2 * Real.pi * Complex.I *
          ((∑ i : Fin d, (cosetInvRow C j i : ℝ) * x i) - (C.shift j : ℝ))) - 1) *
        perBump ε ((∑ i : Fin d, (cosetInvRow C j i : ℝ) * x i) - (C.shift j : ℝ))) *
      ∏ k ∈ (cosetTransFinset C).erase j,
        perBump ε ((∑ i : Fin d, (cosetInvRow C k i : ℝ) * x i) - (C.shift k : ℝ)))
  have hprod_eq : Q * cosetCutoff C ε = fun x => ∑ j ∈ cosetTransFinset C, term j x := by
    ext x
    simp only [Pi.mul_apply, hQeq x, Finset.sum_mul, cosetCutoff]
    refine Finset.sum_congr rfl fun j hj => ?_
    dsimp only [term]
    rw [← Finset.mul_prod_erase (cosetTransFinset C) _ hj]
    ring
  rw [hprod_eq]
  have hsum_bound := hasAbsFourierBound_finset_sum (cosetTransFinset C) term
    (fun j => MG j * ((M2 * ε) * M1 ^ ((cosetTransFinset C).erase j).card)) fun j hj => by
      have hdiff_b : HasAbsFourierBound
          (fun x : Fin d → ℝ =>
            (Complex.exp (2 * Real.pi * Complex.I *
              ((∑ i : Fin d, (cosetInvRow C j i : ℝ) * x i) - (C.shift j : ℝ))) - 1) *
            perBump ε ((∑ i : Fin d, (cosetInvRow C j i : ℝ) * x i) - (C.shift j : ℝ))) (M2 * ε) := by
        simpa [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul] using
          hasAbsFourierBound_of_1D hsum2 hle2
            (fun t => hasSum_fourierCoeff1D hper_diff hcont_diff hsum2 t)
            (cosetInvRow C j) (C.shift j : ℝ)
      have hrest_b : HasAbsFourierBound
          (fun x : Fin d → ℝ => ∏ k ∈ (cosetTransFinset C).erase j,
            perBump ε ((∑ i : Fin d, (cosetInvRow C k i : ℝ) * x i) - (C.shift k : ℝ)))
          (M1 ^ ((cosetTransFinset C).erase j).card) := by
        simpa [Finset.prod_const] using hasAbsFourierBound_finset_prod ((cosetTransFinset C).erase j)
          (fun k x => perBump ε ((∑ i : Fin d, (cosetInvRow C k i : ℝ) * x i) - (C.shift k : ℝ)))
          (fun _ => M1) fun k _ =>
            hasAbsFourierBound_of_1D hsum1 hle1
              (fun t => hasSum_fourierCoeff1D (perBump_periodic_one ε) (perBump_contDiff hε hε1).continuous hsum1 t)
              (cosetInvRow C k) (C.shift k : ℝ)
      exact (hG j hj).mul (hdiff_b.mul hrest_b)
  have hKeq : ∑ j ∈ cosetTransFinset C, MG j * ((M2 * ε) * M1 ^ ((cosetTransFinset C).erase j).card) = K * ε := by
    simp only [K, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rwa [hKeq] at hsum_bound

/-- Combined cutoff `Φ_{S, ε} = 1 - ∏_{C ∈ S} (1 - χ_{C, ε})` for a finite family of cosets. -/
def unionCutoff {d : ℕ} (S : Finset (TorsionCoset d)) (ε : ℝ) (x : Fin d → ℝ) : ℂ :=
  1 - ∏ C ∈ S, (1 - cosetCutoff C ε x)

lemma unionCutoff_smoothPeriodic {d : ℕ} (S : Finset (TorsionCoset d))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : SmoothPeriodic (unionCutoff S ε) := by
  unfold unionCutoff
  refine smoothPeriodic_sub (smoothPeriodic_const 1) ?_
  exact smoothPeriodic_finset_prod S _ fun C _ =>
    smoothPeriodic_sub (smoothPeriodic_const 1) (cosetCutoff_smoothPeriodic C hε hε1)

lemma isIntTrigPoly_mul_unionCutoff_bound {d : ℕ} (S : Finset (TorsionCoset d))
    {Q : (Fin d → ℝ) → ℂ} (hQ : IsIntTrigPoly Q)
    (hvan : ∀ C ∈ S, ∀ x ∈ C.toSet, Q x = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      HasAbsFourierBound (Q * unionCutoff S ε) (K * ε) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, le_rfl, fun ε _ _ => ?_⟩
    have h0 : Q * unionCutoff (∅ : Finset (TorsionCoset d)) ε = fun _ => 0 := by
      ext x; simp [unionCutoff]
    rw [h0, zero_mul]
    exact hasAbsFourierBound_zero
  | @insert C₀ T hC₀ ih =>
    obtain ⟨K_T, hK_T_nn, hT_bound⟩ := ih (fun C hC => hvan C (Finset.mem_insert_of_mem hC))
    obtain ⟨K₀, hK₀_nn, hC₀_bound⟩ := isIntTrigPoly_mul_cosetCutoff_bound C₀ hQ
      (hvan C₀ (Finset.mem_insert_self _ _))
    have hcut_all : ∀ C : TorsionCoset d, ∃ M : ℝ, 1 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        HasAbsFourierBound (cosetCutoff C ε) M := fun C => cosetCutoff_hasAbsFourierBound C
    choose Mcut hMcut1 hMcut_b using hcut_all
    set MT : ℝ := ∏ C ∈ T, (1 + Mcut C)
    have hMT_nn : 0 ≤ MT := Finset.prod_nonneg fun C _ => by linarith [hMcut1 C]
    refine ⟨K₀ * MT + K_T, by positivity, fun ε hε hε1 => ?_⟩
    have hdecomp : Q * unionCutoff (insert C₀ T) ε =
        (Q * cosetCutoff C₀ ε) * (fun x => ∏ C ∈ T, (1 - cosetCutoff C ε x)) +
        (Q * unionCutoff T ε) := by
      ext x
      simp only [Pi.mul_apply, Pi.add_apply, unionCutoff, Finset.prod_insert hC₀]
      ring
    rw [hdecomp]
    have hprod_b : HasAbsFourierBound (fun x => ∏ C ∈ T, (1 - cosetCutoff C ε x)) MT :=
      hasAbsFourierBound_finset_prod T (fun C x => 1 - cosetCutoff C ε x)
        (fun C => 1 + Mcut C) fun C _ => by
          have hsub : (fun x => 1 - cosetCutoff C ε x) = (fun _ => (1 : ℂ)) - cosetCutoff C ε := rfl
          rw [hsub]
          simpa using (hasAbsFourierBound_const (1 : ℂ)).sub (hMcut_b C ε hε hε1)
    have hcomb := ((hC₀_bound ε hε hε1).mul hprod_b).add (hT_bound ε hε hε1)
    have hMeq : K₀ * ε * MT + K_T * ε = (K₀ * MT + K_T) * ε := by ring
    rwa [hMeq] at hcomb

/-! ### Partition of Unity and Local-to-Global Vanishing -/

/-- The origin-subtracted linear functional `L(φ) = ⟨T_a, φ⟩ - ρ φ(0)`. -/
def originSubPairing {d : ℕ} (a : (Fin d → ℤ) → ℤ) (ρ : ℝ) (φ : (Fin d → ℝ) → ℂ) : ℂ :=
  arrayPairing a φ - (ρ : ℂ) * φ 0

lemma originSubPairing_finset_sum {d : ℕ} {ι : Type*} {a : (Fin d → ℤ) → ℤ} {B : ℕ}
    (hB : ∀ v, |a v| ≤ (B : ℤ)) (ρ : ℝ) (s : Finset ι) (f : ι → (Fin d → ℝ) → ℂ)
    (hf : ∀ i ∈ s, SmoothPeriodic (f i)) :
    originSubPairing a ρ (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, originSubPairing a ρ (f i) := by
  unfold originSubPairing
  rw [arrayPairing_finset_sum hB s f hf, Finset.mul_sum, ← Finset.sum_sub_distrib]

lemma originSubPairing_zero_of_local {d : ℕ} {a : (Fin d → ℤ) → ℤ} {B : ℕ}
    (hB : ∀ v, |a v| ≤ (B : ℤ)) (ρ : ℝ) {g : (Fin d → ℝ) → ℂ} (hg : SmoothPeriodic g)
    (hloc : ∀ x ∈ unitCube d, ∃ r : ℝ, 0 < r ∧ ∀ φ : (Fin d → ℝ) → ℂ, SmoothPeriodic φ →
      (∀ y : Fin d → ℝ, φ y ≠ 0 → ∃ m : Fin d → ℤ, ∀ i : Fin d, |y i - (x i + (m i : ℝ))| < r) →
      originSubPairing a ρ (g * φ) = 0) :
    originSubPairing a ρ g = 0 := by
  have hcov : ∀ x ∈ unitCube d, ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧
      ∀ φ : (Fin d → ℝ) → ℂ, SmoothPeriodic φ →
        (∀ y : Fin d → ℝ, φ y ≠ 0 → ∃ m : Fin d → ℤ, ∀ i : Fin d, |y i - (x i + (m i : ℝ))| < r) →
        originSubPairing a ρ (g * φ) = 0 := by
    intro x hx
    obtain ⟨r, hr, hvanish⟩ := hloc x hx
    refine ⟨min r (1 / 4), lt_min hr (by norm_num), min_le_right _ _, fun φ hφ hsupp => ?_⟩
    exact hvanish φ hφ fun y hy => by
      obtain ⟨m, hm⟩ := hsupp y hy
      exact ⟨m, fun i => lt_of_lt_of_le (hm i) (min_le_left _ _)⟩
  let rad : (Fin d → ℝ) → ℝ := fun x =>
    if hx : x ∈ unitCube d then (hcov x hx).choose else 1 / 4
  have hrad_pos : ∀ x, 0 < rad x := fun x => by
    by_cases hx : x ∈ unitCube d
    · simp only [rad, hx, ↓reduceDIte]; exact (hcov x hx).choose_spec.1
    · simp only [rad, hx, ↓reduceDIte]; norm_num
  have hrad_le : ∀ x, rad x ≤ 1 / 4 := fun x => by
    by_cases hx : x ∈ unitCube d
    · simp only [rad, hx, ↓reduceDIte]; exact (hcov x hx).choose_spec.2.1
    · simp only [rad, hx, ↓reduceDIte]; norm_num
  let U : (Fin d → ℝ) → Set (Fin d → ℝ) := fun x =>
    {y | ∀ i : Fin d, |y i - x i| < rad x / 2}
  have hU_open : ∀ x, IsOpen (U x) := fun x => by
    have : U x = ⋂ i : Fin d, {y : Fin d → ℝ | |y i - x i| < rad x / 2} := by
      ext y; simp [U]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
  have hU_mem : ∀ x, x ∈ U x := fun x i => by
    simp; linarith [hrad_pos x]
  obtain ⟨T, hTcov⟩ := (isCompact_unitCube d).elim_finite_subcover
    (fun x : unitCube d => U x.1) (fun x => hU_open x.1)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hU_mem x⟩)
  let bump : unitCube d → (Fin d → ℝ) → ℝ := fun x y =>
    ∏ i : Fin d, perBumpReal (4 * rad x.1) (y i - x.1 i)
  have h4rad_pos : ∀ x : unitCube d, 0 < 4 * rad x.1 := fun x => by linarith [hrad_pos x.1]
  have h4rad_le : ∀ x : unitCube d, 4 * rad x.1 ≤ 1 := fun x => by linarith [hrad_le x.1]
  have hbump_cd : ∀ x : unitCube d, ContDiff ℝ ∞ (bump x) := fun x => by
    have hprod_cd : ∀ (s : Finset (Fin d)),
        ContDiff ℝ ∞ (fun y : Fin d → ℝ => ∏ i ∈ s, perBumpReal (4 * rad x.1) (y i - x.1 i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using contDiff_const
      | @insert j s hj ih =>
        have h1 : (fun y : Fin d → ℝ => ∏ i ∈ insert j s, perBumpReal (4 * rad x.1) (y i - x.1 i)) =
            (fun y => perBumpReal (4 * rad x.1) (y j - x.1 j)) *
            (fun y => ∏ i ∈ s, perBumpReal (4 * rad x.1) (y i - x.1 i)) := by
          ext y; simp [Finset.prod_insert hj]
        rw [h1]
        exact ((perBumpReal_contDiff (h4rad_pos x) (h4rad_le x)).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).contDiff.sub contDiff_const)).mul ih
    exact hprod_cd Finset.univ
  have hbump_per : ∀ (x : unitCube d) (y : Fin d → ℝ) (m : Fin d → ℤ),
      bump x (fun i => y i + (m i : ℝ)) = bump x y := fun x y m => by
    unfold bump
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show y i + (m i : ℝ) - x.1 i = (y i - x.1 i) + (m i : ℝ) by ring, perBumpReal_periodic]
  have hbump_nn : ∀ (x : unitCube d) (y : Fin d → ℝ), 0 ≤ bump x y := fun x y =>
    Finset.prod_nonneg fun i _ => stdBump.nonneg' _
  have hbump_one : ∀ (x : unitCube d) (y : Fin d → ℝ), y ∈ U x.1 → bump x y = 1 := fun x y hy => by
    unfold bump
    refine Finset.prod_eq_one fun i _ => ?_
    refine perBumpReal_one_of_near_int (h4rad_pos x) (h4rad_le x) (m := 0) ?_
    have hi := hy i
    simp only [Int.cast_zero, sub_zero]
    linarith
  have hbump_supp : ∀ (x : unitCube d) (y : Fin d → ℝ), bump x y ≠ 0 →
      ∃ m : Fin d → ℤ, ∀ i : Fin d, |y i - (x.1 i + (m i : ℝ))| < rad x.1 := by
    intro x y hy
    refine ⟨fun i => round (y i - x.1 i), fun i => ?_⟩
    have hfac : perBumpReal (4 * rad x.1) (y i - x.1 i) ≠ 0 := by
      intro h0
      exact hy (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hlt := perBumpReal_ne_zero_imp (h4rad_pos x) hfac
    have heq : y i - (x.1 i + (round (y i - x.1 i) : ℝ)) =
        (y i - x.1 i) - (round (y i - x.1 i) : ℝ) := by ring
    rw [heq]
    linarith
  let denom : (Fin d → ℝ) → ℝ := fun y => ∑ x ∈ T, bump x y
  have hdenom_pos : ∀ y : Fin d → ℝ, 1 ≤ denom y := by
    intro y
    let y0 : Fin d → ℝ := fun i => y i - (⌊y i⌋ : ℝ)
    have hy0_mem : y0 ∈ unitCube d := fun i _ =>
      ⟨Int.fract_nonneg (y i), (Int.fract_lt_one (y i)).le⟩
    have hcov_y0 := hTcov hy0_mem
    simp only [Set.mem_iUnion] at hcov_y0
    obtain ⟨x, hxT, hy0U⟩ := hcov_y0
    have hper_y0 : denom y = denom y0 := by
      have hy_eq : y = fun i => y0 i + (⌊y i⌋ : ℝ) := by ext i; simp [y0]
      conv_lhs => rw [hy_eq]
      exact Finset.sum_congr rfl fun z _ => hbump_per z y0 (fun i => ⌊y i⌋)
    rw [hper_y0]
    have hle : bump x y0 ≤ ∑ z ∈ T, bump z y0 :=
      Finset.single_le_sum (fun z _ => hbump_nn z y0) hxT
    rw [hbump_one x y0 hy0U] at hle
    exact hle
  have hdenom_cd : ContDiff ℝ ∞ denom := ContDiff.sum fun x _ => hbump_cd x
  let part : unitCube d → (Fin d → ℝ) → ℂ := fun x y => ((bump x y / denom y : ℝ) : ℂ)
  have hpart_sp : ∀ x ∈ T, SmoothPeriodic (part x) := fun x _ => by
    constructor
    · exact Complex.ofRealCLM.contDiff.comp
        ((hbump_cd x).div hdenom_cd fun y => ne_of_gt (lt_of_lt_of_le zero_lt_one (hdenom_pos y)))
    · intro y m
      have hden_per : denom (fun i => y i + (m i : ℝ)) = denom y :=
        Finset.sum_congr rfl fun z _ => hbump_per z y m
      simp [part, hbump_per x y m, hden_per]
  have hpart_sum : ∀ y : Fin d → ℝ, ∑ x ∈ T, part x y = 1 := by
    intro y
    have hne : denom y ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hdenom_pos y))
    simp only [part, ← Complex.ofReal_sum, ← Finset.sum_div]
    change ((denom y / denom y : ℝ) : ℂ) = 1
    rw [div_self hne, Complex.ofReal_one]
  have hg_decomp : g = fun y => ∑ x ∈ T, (g * part x) y := by
    ext y
    simp only [Pi.mul_apply, ← Finset.mul_sum, hpart_sum y, mul_one]
  conv_lhs => rw [hg_decomp]
  rw [originSubPairing_finset_sum hB ρ T (fun x => g * part x)
    (fun x hx => smoothPeriodic_mul hg (hpart_sp x hx))]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hspec := (hcov x.1 x.2).choose_spec.2.2
  refine hspec (part x) (hpart_sp x hx) fun y hy => ?_
  have hbne : bump x y ≠ 0 := by
    intro h0
    apply hy
    simp [part, h0]
  have hsupp := hbump_supp x y hbne
  simpa [rad, x.2] using hsupp

/-- **Part A Main Theorem:** If `a` is a bounded integer array with `ArraySupp a = ⋃ C ∈ S, C.toSet`
and `HasIsolatedOriginMass a ρ`, and `Q` is an integer trigonometric polynomial vanishing on every
coset `C ∈ S` not containing `0`, then `arrayPairing a Q = (ρ : ℂ) * Q 0`. -/
theorem originSubPairing_eq_zero_of_isIntTrigPoly
    {d : ℕ} {a : (Fin d → ℤ) → ℤ} {B : ℕ} (hB : ∀ v, |a v| ≤ (B : ℤ))
    {ρ : ℝ} (hIso : HasIsolatedOriginMass a ρ)
    {S : Finset (TorsionCoset d)} (hSupp : ArraySupp a = ⋃ C ∈ S, C.toSet)
    {Q : (Fin d → ℝ) → ℂ} (hQ : IsIntTrigPoly Q)
    (hvan : ∀ C ∈ S, (0 : Fin d → ℝ) ∉ C.toSet → ∀ x ∈ C.toSet, Q x = 0) :
    arrayPairing a Q = (ρ : ℂ) * Q 0 := by
  suffices hL : originSubPairing a ρ Q = 0 from sub_eq_zero.mp hL
  let S' : Finset (TorsionCoset d) := S.filter fun C => (0 : Fin d → ℝ) ∉ C.toSet
  obtain ⟨r₀, hr₀, hIso_eq⟩ := hIso
  -- Step 1: Every coset C ∈ S containing 0 has rank 0 and C.toSet ⊆ ℤ^d
  have hcoset_zero_sub_int : ∀ C ∈ S, (0 : Fin d → ℝ) ∈ C.toSet →
      ∀ x ∈ C.toSet, ∀ i : Fin d, ∃ m : ℤ, x i = (m : ℝ) := by
    intro C hCS h0C x hxC
    have hrank0 : C.rank = 0 := by
      by_contra hne
      have hpos : 0 < C.rank := Nat.pos_of_ne_zero hne
      have hd_pos : 0 < d := lt_of_lt_of_le hpos C.rank_le
      let j₀ : Fin d := ⟨0, hd_pos⟩
      obtain ⟨y₀, m₀, hy₀, hx₀⟩ := h0C
      have hcol_ne : ∃ i₀ : Fin d, C.coord i₀ j₀ ≠ 0 := by
        by_contra hall
        have hcol0 : ∀ i : Fin d, C.coord i j₀ = 0 := fun i => by
          by_contra h; exact hall ⟨i, h⟩
        have h1 := coset_invCoord_coord_sum C j₀ j₀
        simp only [↓reduceIte] at h1
        have h0 : ∑ i : Fin d, (cosetInvCoord C j₀ i : ℝ) * (C.coord i j₀ : ℝ) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [hcol0 i]
        linarith
      obtain ⟨i₀, hi₀⟩ := hcol_ne
      let Mcol : ℝ := 1 + ∑ i : Fin d, |(C.coord i j₀ : ℝ)|
      have hMcol_pos : 0 < Mcol := by
        have : 0 ≤ ∑ i : Fin d, |(C.coord i j₀ : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      let t : ℝ := min (r₀ / (2 * Mcol)) (1 / (2 * Mcol))
      have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
      let y1 : Fin d → ℝ := fun j => if j = j₀ then y₀ j + t else y₀ j
      let x1 : Fin d → ℝ := fun i => (∑ j : Fin d, (C.coord i j : ℝ) * y1 j) + (m₀ i : ℝ)
      have hx1_mem : x1 ∈ C.toSet := by
        refine ⟨y1, m₀, fun j hj => ?_, fun _ => rfl⟩
        have hnej : j ≠ j₀ := fun h => by
          have : j.val = 0 := by simp [h, j₀]
          omega
        simp [y1, hnej, hy₀ j hj]
      have hx1_val : ∀ i : Fin d, x1 i = (C.coord i j₀ : ℝ) * t := by
        intro i
        have h0i : (∑ j : Fin d, (C.coord i j : ℝ) * y₀ j) + (m₀ i : ℝ) = 0 := by
          simpa using (hx₀ i).symm
        have hsplit : ∑ j : Fin d, (C.coord i j : ℝ) * y1 j =
            (∑ j : Fin d, (C.coord i j : ℝ) * y₀ j) + (C.coord i j₀ : ℝ) * t := by
          have : ∑ j : Fin d, (C.coord i j : ℝ) * (y1 j - y₀ j) = (C.coord i j₀ : ℝ) * t := by
            have hterm : ∀ j : Fin d, (C.coord i j : ℝ) * (y1 j - y₀ j) =
                if j = j₀ then (C.coord i j₀ : ℝ) * t else 0 := by
              intro j; by_cases h : j = j₀ <;> simp [y1, h]
            simp_rw [hterm]; simp
          simp only [mul_sub, Finset.sum_sub_distrib] at this
          linarith
        dsimp only [x1]
        linarith
      have hx1_small : ∀ i : Fin d, |x1 i| < min (r₀ / 2) (1 / 2) := by
        intro i
        rw [hx1_val i, abs_mul, abs_of_pos ht_pos]
        have hci : |(C.coord i j₀ : ℝ)| < Mcol := by
          have : |(C.coord i j₀ : ℝ)| ≤ ∑ k : Fin d, |(C.coord k j₀ : ℝ)| :=
            Finset.single_le_sum (f := fun k : Fin d => |(C.coord k j₀ : ℝ)|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          linarith
        have ht_le : t ≤ min (r₀ / 2) (1 / 2) / Mcol := by
          rw [le_div_iff₀ hMcol_pos, le_min_iff]
          constructor
          · calc t * Mcol ≤ (r₀ / (2 * Mcol)) * Mcol := mul_le_mul_of_nonneg_right (min_le_left _ _) hMcol_pos.le
              _ = r₀ / 2 := by field_simp [hMcol_pos.ne']
          · calc t * Mcol ≤ (1 / (2 * Mcol)) * Mcol := mul_le_mul_of_nonneg_right (min_le_right _ _) hMcol_pos.le
              _ = 1 / 2 := by field_simp [hMcol_pos.ne']
        calc |(C.coord i j₀ : ℝ)| * t
            < Mcol * t := mul_lt_mul_of_pos_right hci ht_pos
          _ ≤ Mcol * (min (r₀ / 2) (1 / 2) / Mcol) := mul_le_mul_of_nonneg_left ht_le hMcol_pos.le
          _ = min (r₀ / 2) (1 / 2) := mul_div_cancel₀ _ hMcol_pos.ne'
      have hx1_ne0 : x1 i₀ ≠ 0 := by
        rw [hx1_val i₀]
        exact mul_ne_zero (by exact_mod_cast hi₀) ht_pos.ne'
      have hx1_notin : NotInArraySupp a x1 := by
        let δ : ℝ := min (r₀ / 2) (|x1 i₀| / 2)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
        refine ⟨δ, hδ_pos, fun φ hφ hφsupp => ?_⟩
        have hnear0 : ∀ y : Fin d → ℝ, φ y ≠ 0 → ∃ m : Fin d → ℤ, ∀ i : Fin d, |y i - (m i : ℝ)| < r₀ := by
          intro y hy
          obtain ⟨m, hm⟩ := hφsupp y hy
          refine ⟨m, fun i => ?_⟩
          have h1 := hm i
          have h2 : |x1 i| < r₀ / 2 := lt_of_lt_of_le (hx1_small i) (min_le_left _ _)
          have h3 : δ ≤ r₀ / 2 := min_le_left _ _
          have htri : |y i - (m i : ℝ)| ≤ |y i - (x1 i + (m i : ℝ))| + |x1 i| := by
            convert abs_add_le (y i - (x1 i + (m i : ℝ))) (x1 i) using 2
            ring
          linarith
        have hφ0 : φ 0 = 0 := by
          by_contra hne0
          obtain ⟨m, hm⟩ := hφsupp 0 hne0
          have hm0 : |0 - (x1 i₀ + (m i₀ : ℝ))| < δ := by simpa using hm i₀
          have hδle : δ ≤ |x1 i₀| / 2 := min_le_right _ _
          have hx1lt : |x1 i₀| < 1 / 2 := lt_of_lt_of_le (hx1_small i₀) (min_le_right _ _)
          have hmi0 : |x1 i₀ + (m i₀ : ℝ)| < |x1 i₀| / 2 := by
            rw [zero_sub, abs_neg] at hm0
            linarith
          by_cases hm_zero : m i₀ = 0
          · rw [hm_zero, Int.cast_zero, add_zero] at hmi0
            have : 0 < |x1 i₀| := abs_pos.mpr hx1_ne0
            linarith
          · have hge1 : (1 : ℝ) ≤ |(m i₀ : ℝ)| := by
              have : (1 : ℤ) ≤ |m i₀| := Int.one_le_abs hm_zero
              exact_mod_cast this
            have htri : |(m i₀ : ℝ)| ≤ |x1 i₀ + (m i₀ : ℝ)| + |x1 i₀| := by
              have : (m i₀ : ℝ) = (x1 i₀ + (m i₀ : ℝ)) - x1 i₀ := by ring
              conv_lhs => rw [this]
              exact abs_sub _ _
            linarith
        rw [hIso_eq φ hφ hnear0, hφ0, mul_zero]
      have hx1_in : x1 ∈ ArraySupp a := by
        rw [hSupp]; exact Set.mem_biUnion hCS hx1_mem
      exact hx1_in hx1_notin
    obtain ⟨y₀, m₀, hy₀, hx₀⟩ := h0C
    obtain ⟨y, m, hy, hx⟩ := hxC
    have hy_eq : y = y₀ := funext fun j => by
      rw [hy j (by rw [hrank0]; exact Nat.zero_le _), hy₀ j (by rw [hrank0]; exact Nat.zero_le _)]
    intro i
    refine ⟨m i - m₀ i, ?_⟩
    have h0i : (0 : ℝ) = (∑ j : Fin d, (C.coord i j : ℝ) * y₀ j) + (m₀ i : ℝ) := by
      simpa using hx₀ i
    have hxi := hx i
    rw [hy_eq] at hxi
    push_cast
    linarith
  -- Step 2: Uniform ε₀ > 0 such that all C ∈ S' have cosetCutoff C ε 0 = 0 for 0 < ε ≤ ε₀
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hcut0⟩ :=
    exists_uniform_eps_zero_at_origin S' fun C hC => (Finset.mem_filter.mp hC).2
  -- Step 3: Wiener-norm O(ε) bound on Q * unionCutoff S' ε
  obtain ⟨K, hK_nn, hK_bound⟩ := isIntTrigPoly_mul_unionCutoff_bound S' hQ
    (fun C hC => hvan C (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hC).2)
  -- Step 4: Show ‖originSubPairing a ρ Q‖ ≤ B * K * ε for all 0 < ε ≤ ε₀
  have hnorm_le : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ‖originSubPairing a ρ Q‖ ≤ (B : ℝ) * K * ε := by
    intro ε hε hεle
    have hε1 : ε ≤ 1 := hεle.trans hε₀_le
    let Φ : (Fin d → ℝ) → ℂ := unionCutoff S' ε
    have hΦ_sp : SmoothPeriodic Φ := unionCutoff_smoothPeriodic S' hε hε1
    have hQ_sp : SmoothPeriodic Q := isIntTrigPoly_smoothPeriodic hQ
    let g : (Fin d → ℝ) → ℂ := Q * (fun x => 1 - Φ x)
    have hg_sp : SmoothPeriodic g := smoothPeriodic_mul hQ_sp (smoothPeriodic_sub (smoothPeriodic_const 1) hΦ_sp)
    have hLg : originSubPairing a ρ g = 0 := by
      refine originSubPairing_zero_of_local hB ρ hg_sp fun x _ => ?_
      by_cases hx_int : ∀ i : Fin d, ∃ m : ℤ, x i = (m : ℝ)
      · choose mx hmx using hx_int
        refine ⟨r₀, hr₀, fun φ hφ hφsupp => ?_⟩
        unfold originSubPairing
        have hnear0 : ∀ y : Fin d → ℝ, (g * φ) y ≠ 0 →
            ∃ m : Fin d → ℤ, ∀ i : Fin d, |y i - (m i : ℝ)| < r₀ := by
          intro y hy
          have hφy : φ y ≠ 0 := fun h0 => hy (by simp [h0])
          obtain ⟨m, hm⟩ := hφsupp y hφy
          refine ⟨fun i => mx i + m i, fun i => ?_⟩
          have hi := hm i
          rw [hmx i] at hi
          simpa [Int.cast_add] using hi
        rw [hIso_eq (g * φ) (smoothPeriodic_mul hg_sp hφ) hnear0, sub_self]
      · by_cases hx_supp : x ∈ ArraySupp a
        · rw [hSupp] at hx_supp
          simp only [Set.mem_iUnion] at hx_supp
          obtain ⟨C, hCS, hxC⟩ := hx_supp
          have h0_notin : (0 : Fin d → ℝ) ∉ C.toSet := fun h0C =>
            hx_int (hcoset_zero_sub_int C hCS h0C x hxC)
          have hCS' : C ∈ S' := Finset.mem_filter.mpr ⟨hCS, h0_notin⟩
          obtain ⟨rC, hrC, hcut1⟩ := cosetCutoff_one_near C hε hε1 hxC
          refine ⟨rC, hrC, fun φ hφ hφsupp => ?_⟩
          have hzero_fun : g * φ = 0 := by
            ext y
            by_cases hφy : φ y = 0
            · simp [hφy]
            · obtain ⟨m, hm⟩ := hφsupp y hφy
              let y' : Fin d → ℝ := fun i => y i - (m i : ℝ)
              have hy' : ∀ i : Fin d, |y' i - x i| < rC := fun i => by
                have := hm i
                have heq : y' i - x i = y i - (x i + (m i : ℝ)) := by simp [y']; ring
                rwa [heq]
              have hcut_y' : cosetCutoff C ε y' = 1 := hcut1 y' hy'
              have hcut_y : cosetCutoff C ε y = 1 := by
                have hyeq : y = fun i => y' i + (m i : ℝ) := by ext i; simp [y']
                rw [hyeq, (cosetCutoff_smoothPeriodic C hε hε1).2 y' m, hcut_y']
              have hΦy : Φ y = 1 := by
                simp only [Φ, unionCutoff]
                have hprod0 : ∏ C' ∈ S', (1 - cosetCutoff C' ε y) = 0 :=
                  Finset.prod_eq_zero hCS' (by rw [hcut_y, sub_self])
                rw [hprod0, sub_zero]
              simp [g, hΦy]
          rw [hzero_fun]
          simp [originSubPairing, arrayPairing, torusFourierCoeff]
        · have hnotin : NotInArraySupp a x := by
            simpa [ArraySupp] using hx_supp
          obtain ⟨rx, hrx, hvan_x⟩ := hnotin
          have hex : ∃ i₀ : Fin d, ∀ m : ℤ, x i₀ ≠ (m : ℝ) := by
            by_contra hall
            apply hx_int
            intro i
            by_contra hno
            exact hall ⟨i, fun m hm => hno ⟨m, hm⟩⟩
          obtain ⟨i₀, hi₀⟩ := hex
          have hdist_pos : 0 < |x i₀ - (round (x i₀) : ℝ)| :=
            abs_pos.mpr (sub_ne_zero.mpr (hi₀ _))
          refine ⟨min rx |x i₀ - (round (x i₀) : ℝ)|, lt_min hrx hdist_pos, fun φ hφ hφsupp => ?_⟩
          unfold originSubPairing
          have hpair0 : arrayPairing a (g * φ) = 0 := by
            refine hvan_x (g * φ) (smoothPeriodic_mul hg_sp hφ) fun y hy => ?_
            have hφy : φ y ≠ 0 := fun h0 => hy (by simp [h0])
            obtain ⟨m, hm⟩ := hφsupp y hφy
            exact ⟨m, fun i => lt_of_lt_of_le (hm i) (min_le_left _ _)⟩
          have hφ0 : φ 0 = 0 := by
            by_contra hne0
            obtain ⟨m, hm⟩ := hφsupp 0 hne0
            have hm0 : |0 - (x i₀ + (m i₀ : ℝ))| < |x i₀ - (round (x i₀) : ℝ)| := by
              simpa using lt_of_lt_of_le (hm i₀) (min_le_right _ _)
            have h1 : |x i₀ - ((-(m i₀) : ℤ) : ℝ)| < |x i₀ - (round (x i₀) : ℝ)| := by
              have : |0 - (x i₀ + (m i₀ : ℝ))| = |x i₀ - ((-(m i₀) : ℤ) : ℝ)| := by
                push_cast; rw [zero_sub, abs_neg]; ring_nf
              linarith
            have hle_round : |x i₀ - (round (x i₀) : ℝ)| ≤ |x i₀ - ((-(m i₀) : ℤ) : ℝ)| := by
              have hhalf : |x i₀ - (round (x i₀) : ℝ)| ≤ 1 / 2 := abs_sub_round (x i₀)
              by_cases hlt : |x i₀ - ((-(m i₀) : ℤ) : ℝ)| < 1 / 2
              · rw [round_eq_of_abs_sub_lt_half hlt]
              · linarith
            linarith
          rw [hpair0, Pi.mul_apply, hφ0, mul_zero, mul_zero, sub_self]
    have hQsplit : Q = Q * Φ + g := by
      ext x; simp [g]; ring
    have hLQ : originSubPairing a ρ Q = originSubPairing a ρ (Q * Φ) := by
      have hsum : originSubPairing a ρ (Q * Φ + g) =
          originSubPairing a ρ (Q * Φ) + originSubPairing a ρ g := by
        unfold originSubPairing
        rw [arrayPairing_add hB (smoothPeriodic_mul hQ_sp hΦ_sp) hg_sp, Pi.add_apply, mul_add]
        ring
      conv_lhs => rw [hQsplit]
      rw [hsum, hLg, add_zero]
    have hΦ0 : Φ 0 = 0 := by
      simp only [Φ, unionCutoff]
      have hprod1 : ∏ C ∈ S', (1 - cosetCutoff C ε 0) = 1 :=
        Finset.prod_eq_one fun C hC => by rw [hcut0 C hC ε hε hεle, sub_zero]
      rw [hprod1, sub_self]
    rw [hLQ]
    unfold originSubPairing
    rw [Pi.mul_apply, hΦ0, mul_zero, mul_zero, sub_zero]
    calc ‖arrayPairing a (Q * Φ)‖
        ≤ (B : ℝ) * wienerNorm (Q * Φ) := norm_arrayPairing_le hB (smoothPeriodic_mul hQ_sp hΦ_sp)
      _ ≤ (B : ℝ) * (K * ε) := by
          gcongr
          exact (hK_bound ε hε hε1).wienerNorm_le
      _ = (B : ℝ) * K * ε := by ring
  by_contra hne
  have hpos : 0 < ‖originSubPairing a ρ Q‖ := norm_pos_iff.mpr hne
  let ε : ℝ := min ε₀ (‖originSubPairing a ρ Q‖ / (2 * ((B : ℝ) * K + 1)))
  have hden_pos : 0 < (B : ℝ) * K + 1 := by positivity
  have hε_pos : 0 < ε := lt_min hε₀_pos (by positivity)
  have hbound := hnorm_le ε hε_pos (min_le_left _ _)
  have hε_le2 : ε ≤ ‖originSubPairing a ρ Q‖ / (2 * ((B : ℝ) * K + 1)) := min_le_right _ _
  have hBK_lt : (B : ℝ) * K * ε ≤ ‖originSubPairing a ρ Q‖ / 2 := by
    calc (B : ℝ) * K * ε
        ≤ ((B : ℝ) * K + 1) * ε := by nlinarith
      _ ≤ ((B : ℝ) * K + 1) * (‖originSubPairing a ρ Q‖ / (2 * ((B : ℝ) * K + 1))) :=
          mul_le_mul_of_nonneg_left hε_le2 hden_pos.le
      _ = ‖originSubPairing a ρ Q‖ / 2 := by field_simp [hden_pos.ne']
  linarith

/-! ## Section 5: Cyclotomic Evaluation, Rationality, and Prime Denominator Lemma -/

lemma hasScalarOrder_rat (q : ℚ) : HasScalarOrder (q : ℝ) q.den := by
  refine ⟨q.pos, ⟨q.num, ?_⟩, fun k hk0 hklt => ?_⟩
  · have hq : (q.den : ℚ) * q = (q.num : ℚ) := by
      rw [mul_comm]; exact_mod_cast Rat.mul_den_eq_num q
    exact_mod_cast hq
  · rintro ⟨m, hm⟩
    have hq : (k : ℚ) * q = (m : ℚ) := by exact_mod_cast hm
    have hz : (k : ℤ) * q.num = m * (q.den : ℤ) := by
      have h1 : (k : ℚ) * (q.num : ℚ) = (m : ℚ) * (q.den : ℚ) := by
        have hqn : q * (q.den : ℚ) = (q.num : ℚ) := by exact_mod_cast Rat.mul_den_eq_num q
        calc (k : ℚ) * (q.num : ℚ) = (k : ℚ) * (q * (q.den : ℚ)) := by rw [hqn]
          _ = ((k : ℚ) * q) * (q.den : ℚ) := by ring
          _ = (m : ℚ) * (q.den : ℚ) := by rw [hq]
      exact_mod_cast h1
    have hdvd_int : (q.den : ℤ) ∣ (k : ℤ) * q.num := ⟨m, by linarith⟩
    have hdvd_nat : q.den ∣ k * q.num.natAbs := by
      have : ((q.den : ℤ)).natAbs ∣ ((k : ℤ) * q.num).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd_int
      simpa [Int.natAbs_mul] using this
    have hcop : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
    have hdvd_k : q.den ∣ k := hcop.dvd_of_dvd_mul_right hdvd_nat
    have hle : q.den ≤ k := Nat.le_of_dvd hk0 hdvd_k
    omega

lemma isPrimitiveRoot_exp_of_hasScalarOrder {θ : ℝ} {n : ℕ} (h : HasScalarOrder θ n) :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) n := by
  obtain ⟨hn_pos, ⟨m, hm⟩, hmin⟩ := h
  rw [IsPrimitiveRoot.iff_def]
  constructor
  · rw [← Complex.exp_natCast_mul]
    have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (θ : ℂ)) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      have hmc : ((n : ℝ) * θ : ℂ) = (m : ℂ) := by exact_mod_cast hm
      push_cast at hmc
      calc (n : ℂ) * (2 * Real.pi * Complex.I * (θ : ℂ))
          = ((n : ℂ) * (θ : ℂ)) * (2 * Real.pi * Complex.I) := by ring
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) := by rw [hmc]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I m
  · intro l hl
    rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff] at hl
    obtain ⟨k, hk⟩ := hl
    have hlθ : (l : ℝ) * θ = (k : ℝ) := by
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h1 : ((l : ℂ) * (θ : ℂ)) * (2 * Real.pi * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        linear_combination hk
      have h2 : (l : ℂ) * (θ : ℂ) = (k : ℂ) := mul_right_cancel₀ h2pi h1
      exact_mod_cast h2
    set r : ℕ := l % n
    by_cases hr : r = 0
    · exact Nat.dvd_of_mod_eq_zero hr
    · exfalso
      have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
      have hr_lt : r < n := Nat.mod_lt l hn_pos
      apply hmin r hr_pos hr_lt
      refine ⟨k - ((l / n : ℕ) : ℤ) * m, ?_⟩
      have hdiv : (l : ℝ) = (n : ℝ) * ((l / n : ℕ) : ℝ) + (r : ℝ) := by
        have := Nat.div_add_mod l n
        exact_mod_cast this.symm
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      linear_combination hlθ - ((l / n : ℕ) : ℝ) * hm - θ * hdiv

lemma aeval_cyclotomic_eq_zero_of_hasScalarOrder {θ : ℝ} {n : ℕ} (h : HasScalarOrder θ n) :
    Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) (Polynomial.cyclotomic n ℤ) = 0 := by
  have hprim := isPrimitiveRoot_exp_of_hasScalarOrder h
  have hroot := hprim.isRoot_cyclotomic h.1
  rw [Polynomial.IsRoot.def] at hroot
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
  exact hroot

lemma aeval_one_int_poly (P : Polynomial ℤ) :
    Polynomial.aeval (1 : ℂ) P = ((Polynomial.eval (1 : ℤ) P : ℤ) : ℂ) := by
  rw [show (1 : ℂ) = algebraMap ℤ ℂ 1 from by simp, Polynomial.aeval_algebraMap_apply]
  simp

lemma int_one_le_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have h1 : 1 ≤ f j := hf j (Finset.mem_insert_self _ _)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

lemma eval_one_cyclotomic_prime_pow_int {q m : ℕ} (hq : q.Prime) :
    Polynomial.eval (1 : ℤ) (Polynomial.cyclotomic (q ^ (m + 1)) ℤ) = (q : ℤ) := by
  have : Fact q.Prime := ⟨hq⟩
  simp [Polynomial.eval_one_cyclotomic_prime_pow]

lemma eval_one_cyclotomic_pos {n : ℕ} (hn : 1 < n) :
    1 ≤ Polynomial.eval (1 : ℤ) (Polynomial.cyclotomic n ℤ) := by
  by_cases hpp : IsPrimePow n
  · rw [isPrimePow_nat_iff] at hpp
    obtain ⟨q, k, hq, hk, rfl⟩ := hpp
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [eval_one_cyclotomic_prime_pow_int hq]
    have : 2 ≤ q := hq.two_le
    omega
  · rw [Polynomial.eval_one_cyclotomic_of_not_isPrimePow (by omega) hpp]

lemma not_dvd_eval_one_cyclotomic_of_not_prime_pow {p n : ℕ} (hp : p.Prime)
    (hnot : ∀ a : ℕ, n ≠ p ^ a) :
    ¬ ((p : ℤ) ∣ Polynomial.eval (1 : ℤ) (Polynomial.cyclotomic n ℤ)) := by
  have hn1 : n ≠ 1 := fun h => hnot 0 (by simpa using h)
  by_cases hpp : IsPrimePow n
  · rw [isPrimePow_nat_iff] at hpp
    obtain ⟨q, k, hq, hk, rfl⟩ := hpp
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [eval_one_cyclotomic_prime_pow_int hq]
    intro hdvd
    have hdvd_nat : p ∣ q := by exact_mod_cast hdvd
    have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd_nat
    exact hnot (m + 1) (by rw [hpeq])
  · rw [Polynomial.eval_one_cyclotomic_of_not_isPrimePow hn1 hpp]
    intro hdvd
    have : p ∣ 1 := by exact_mod_cast hdvd
    exact hp.not_dvd_one this

lemma hasTorusOrder_p_primary_of_p_pow_den {d p : ℕ} (hp : p.Prime)
    (C : TorsionCoset d) (h0 : (0 : Fin d → ℝ) ∉ C.toSet)
    (hpden : ∀ j : Fin d, C.rank ≤ j.val → ∃ a : ℕ, (C.shift j).den = p ^ a)
    (b : ℕ) (nfree : Fin d → ℤ) (m : Fin d → ℤ) :
    let y : Fin d → ℝ := fun j =>
      if j.val < C.rank then (nfree j : ℝ) / ((p ^ b : ℕ) : ℝ) else (C.shift j : ℝ)
    let x : Fin d → ℝ := fun i => (∑ j : Fin d, (C.coord i j : ℝ) * y j) + (m i : ℝ)
    ∃ e : ℕ, 1 ≤ e ∧ HasTorusOrder x (p ^ e) := by
  intro y x
  choose a ha using hpden
  let A : ℕ := max b (Finset.univ.sup fun j : Fin d => if h : C.rank ≤ j.val then a j h else 0)
  have hpow_y : ∀ j : Fin d, ∃ k : ℤ, ((p ^ A : ℕ) : ℝ) * y j = (k : ℝ) := by
    intro j
    by_cases hlt : j.val < C.rank
    · have hbA : b ≤ A := le_max_left _ _
      refine ⟨(p ^ (A - b) : ℕ) * nfree j, ?_⟩
      simp only [y, hlt, ↓reduceIte]
      have hpne : (p : ℝ) ^ b ≠ 0 := pow_ne_zero b (by exact_mod_cast hp.ne_zero)
      have hpow : (p ^ A : ℕ) = p ^ (A - b) * p ^ b := by rw [← pow_add, Nat.sub_add_cancel hbA]
      rw [hpow]
      push_cast
      field_simp [hpne]
    · have hj : C.rank ≤ j.val := not_lt.mp hlt
      have haA : a j hj ≤ A := le_trans (by
        have hle := Finset.le_sup (f := fun j' : Fin d => if h : C.rank ≤ j'.val then a j' h else 0)
          (Finset.mem_univ j)
        simpa [hj] using hle) (le_max_right _ _)
      refine ⟨(p ^ (A - a j hj) : ℕ) * (C.shift j).num, ?_⟩
      simp only [y, hlt, ↓reduceIte]
      have hpow : (p ^ A : ℕ) = p ^ (A - a j hj) * (C.shift j).den := by
        rw [ha j hj, ← pow_add, Nat.sub_add_cancel haA]
      have hrat : ((C.shift j).den : ℝ) * (C.shift j : ℝ) = ((C.shift j).num : ℝ) := by
        exact_mod_cast (by rw [mul_comm]; exact_mod_cast Rat.mul_den_eq_num (C.shift j) :
          ((C.shift j).den : ℚ) * C.shift j = (C.shift j).num)
      rw [hpow]
      push_cast
      rw [mul_assoc, hrat]
  have hpow_x : ∀ i : Fin d, ∃ k : ℤ, ((p ^ A : ℕ) : ℝ) * x i = (k : ℝ) := by
    choose ky hky using hpow_y
    intro i
    refine ⟨(∑ j : Fin d, C.coord i j * ky j) + (p ^ A : ℕ) * m i, ?_⟩
    simp only [x, mul_add, Finset.mul_sum, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hky j]; ring
  let P : ℕ → Prop := fun n => 0 < n ∧ ∀ i : Fin d, ∃ k : ℤ, (n : ℝ) * x i = (k : ℝ)
  have hPA : P (p ^ A) := ⟨pow_pos hp.pos A, hpow_x⟩
  let n : ℕ := Nat.find ⟨p ^ A, hPA⟩
  have hnP : P n := Nat.find_spec ⟨p ^ A, hPA⟩
  have hn_min : ∀ k : ℕ, 0 < k → k < n → ¬ (∀ i : Fin d, ∃ z : ℤ, (k : ℝ) * x i = (z : ℝ)) := by
    intro k hk0 hklt hkx
    exact Nat.find_min ⟨p ^ A, hPA⟩ hklt ⟨hk0, hkx⟩
  have horder : HasTorusOrder x n := ⟨hnP.1, hnP.2, hn_min⟩
  have hdvd : n ∣ p ^ A := by
    by_contra hndvd
    set r : ℕ := (p ^ A) % n
    have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    have hrlt : r < n := Nat.mod_lt (p ^ A) hnP.1
    apply hn_min r hr0 hrlt
    choose kx hkx using hnP.2
    choose kA hkA using hpow_x
    intro i
    refine ⟨kA i - (((p ^ A) / n : ℕ) : ℤ) * kx i, ?_⟩
    have hdiv : ((p ^ A : ℕ) : ℝ) = (n : ℝ) * (((p ^ A) / n : ℕ) : ℝ) + (r : ℝ) := by
      have := Nat.div_add_mod (p ^ A) n
      exact_mod_cast this.symm
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    linear_combination hkA i - (((p ^ A) / n : ℕ) : ℝ) * hkx i - x i * hdiv
  rw [Nat.dvd_prime_pow hp] at hdvd
  obtain ⟨e, _, heq⟩ := hdvd
  have he1 : 1 ≤ e := by
    by_contra hlt
    have he0 : e = 0 := by omega
    rw [he0, pow_zero] at heq
    have hx_int : ∀ i : Fin d, ∃ z : ℤ, x i = (z : ℝ) := by
      intro i
      obtain ⟨z, hz⟩ := hnP.2 i
      rw [heq, Nat.cast_one, one_mul] at hz
      exact ⟨z, hz⟩
    choose zx hzx using hx_int
    have h0_mem : (0 : Fin d → ℝ) ∈ C.toSet := by
      refine ⟨y, fun i => m i - zx i, fun j hj => by simp [y, Nat.not_lt.mpr hj], fun i => ?_⟩
      have hxi : (∑ j : Fin d, (C.coord i j : ℝ) * y j) + (m i : ℝ) = (zx i : ℝ) := hzx i
      simp only [Pi.zero_apply, Int.cast_sub]
      linarith
    exact h0 h0_mem
  exact ⟨e, he1, heq ▸ horder⟩

/-- **§2.1 Rationality of isolated origin mass:** For any bounded integer array whose
support is a finite union of torsion cosets with isolated origin mass `ρ`, `ρ` is rational. -/
theorem isolated_origin_rational
    (d : ℕ) (a : (Fin d → ℤ) → ℤ) (ρ : ℝ)
    (hB : ∃ B : ℕ, ∀ v, |a v| ≤ (B : ℤ))
    (hSupp : ∃ S : Finset (TorsionCoset d), ArraySupp a = ⋃ C ∈ S, C.toSet)
    (hIso : HasIsolatedOriginMass a ρ) :
    ∃ q : ℚ, (q : ℝ) = ρ := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨S, hSupp⟩ := hSupp
  let S' : Finset (TorsionCoset d) := S.filter fun C => (0 : Fin d → ℝ) ∉ C.toSet
  have hpick : ∀ C : TorsionCoset d, C ∈ S' →
      ∃ j : Fin d, C.rank ≤ j.val ∧ 1 < (C.shift j).den := by
    intro C hC
    have h0 : (0 : Fin d → ℝ) ∉ C.toSet := (Finset.mem_filter.mp hC).2
    by_contra hall
    apply h0
    rw [coset_mem_toSet_iff]
    intro j hj
    have hden1 : (C.shift j).den = 1 := by
      have hle : (C.shift j).den ≤ 1 := by
        by_contra hgt; exact hall ⟨j, hj, not_le.mp hgt⟩
      have hpos : 0 < (C.shift j).den := (C.shift j).pos
      omega
    refine ⟨-(C.shift j).num, ?_⟩
    have hq : (C.shift j : ℝ) = ((C.shift j).num : ℝ) := by
      have h1 : (C.shift j) * ((C.shift j).den : ℚ) = ((C.shift j).num : ℚ) := by
        exact_mod_cast Rat.mul_den_eq_num (C.shift j)
      rw [hden1, Nat.cast_one, mul_one] at h1
      exact_mod_cast h1
    simp [hq]
  let fac : {C // C ∈ S'} → (Fin d → ℝ) → ℂ := fun C x =>
    let j := (hpick C.1 C.2).choose
    Polynomial.aeval (eTerm (cosetInvRow C.1 j) x) (Polynomial.cyclotomic (C.1.shift j).den ℤ)
  let Q : (Fin d → ℝ) → ℂ := fun x => ∏ C ∈ S'.attach, fac C x
  have hQ_int : IsIntTrigPoly Q :=
    isIntTrigPoly_finset_prod S'.attach fac fun C _ =>
      isIntTrigPoly_aeval_poly _ _
  have hQ_van : ∀ C ∈ S, (0 : Fin d → ℝ) ∉ C.toSet → ∀ x ∈ C.toSet, Q x = 0 := by
    intro C hCS h0C x hxC
    have hCS' : C ∈ S' := Finset.mem_filter.mpr ⟨hCS, h0C⟩
    refine Finset.prod_eq_zero (Finset.mem_attach S' ⟨C, hCS'⟩) ?_
    dsimp only [fac]
    set j := (hpick C hCS').choose
    have hj : C.rank ≤ j.val := (hpick C hCS').choose_spec.1
    obtain ⟨m, hm⟩ := (coset_mem_toSet_iff C x).mp hxC j hj
    have heterm_eq : eTerm (cosetInvRow C j) x =
        Complex.exp (2 * Real.pi * Complex.I * ((C.shift j : ℝ) : ℂ)) := by
      unfold eTerm
      have hsum : (∑ i : Fin d, (cosetInvRow C j i : ℂ) * (x i : ℂ)) =
          ((C.shift j : ℝ) : ℂ) + (m : ℂ) := by
        have h1 : (∑ i : Fin d, (cosetInvRow C j i : ℝ) * x i) = (C.shift j : ℝ) + (m : ℝ) := by
          linarith
        exact_mod_cast h1
      rw [hsum, mul_add, Complex.exp_add]
      have h1 : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I m
      rw [h1, mul_one]
    rw [heterm_eq]
    exact aeval_cyclotomic_eq_zero_of_hasScalarOrder (hasScalarOrder_rat (C.shift j))
  have hpair_eq := originSubPairing_eq_zero_of_isIntTrigPoly hB hIso hSupp hQ_int hQ_van
  obtain ⟨N, hN⟩ := isIntTrigPoly_arrayPairing_int hB hQ_int
  let M : ℤ := ∏ C ∈ S'.attach, Polynomial.eval (1 : ℤ) (Polynomial.cyclotomic (C.1.shift (hpick C.1 C.2).choose).den ℤ)
  have hQ0 : Q 0 = (M : ℂ) := by
    simp only [Q, fac, M, Int.cast_prod]
    refine Finset.prod_congr rfl fun C _ => ?_
    rw [eTerm_apply_zero, aeval_one_int_poly]
  have hM_pos : 1 ≤ M := int_one_le_finset_prod S'.attach _ fun C _ =>
    eval_one_cyclotomic_pos (hpick C.1 C.2).choose_spec.2
  have hM_ne : (M : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    linarith
  have hreal : (N : ℝ) = ρ * (M : ℝ) := by
    have hc : (N : ℂ) = ((ρ * (M : ℝ) : ℝ) : ℂ) := by
      push_cast
      rw [← hN, hpair_eq, hQ0]
    exact Complex.ofReal_injective hc
  refine ⟨(N : ℚ) / (M : ℚ), ?_⟩
  push_cast
  exact (div_eq_iff hM_ne).mpr hreal

/-- **Key Lemma 2 (§4 Prime Denominator Lemma):** If `k` prime-power tests
`(χ_r, p^{j_r})` cover all nonzero `p`-primary torsion points in `supp(T_a)`, then the
isolated origin mass `ρ` is rational and `v_p(denom(ρ)) ≤ k`. -/
theorem prime_denominator_lemma : PrimeDenomLemmaStmt := by
  intro d a ρ p k χ j hp hj hB hSupp _h0Supp hIso hcover
  obtain ⟨B, hB⟩ := hB
  obtain ⟨S, hSupp⟩ := hSupp
  let S' : Finset (TorsionCoset d) := S.filter fun C => (0 : Fin d → ℝ) ∉ C.toSet
  let S'_nonp : Finset (TorsionCoset d) := S'.filter fun C =>
    ∃ i : Fin d, C.rank ≤ i.val ∧ ∀ e : ℕ, (C.shift i).den ≠ p ^ e
  have hpick_nonp : ∀ C : TorsionCoset d, C ∈ S'_nonp →
      ∃ i : Fin d, C.rank ≤ i.val ∧ ∀ e : ℕ, (C.shift i).den ≠ p ^ e :=
    fun C hC => (Finset.mem_filter.mp hC).2
  let P_tests : (Fin d → ℝ) → ℂ := fun x =>
    ∏ r : Fin k, Polynomial.aeval (eTerm (χ r) x) (Polynomial.cyclotomic (p ^ j r) ℤ)
  let fac_nonp : {C // C ∈ S'_nonp} → (Fin d → ℝ) → ℂ := fun C x =>
    let i := (hpick_nonp C.1 C.2).choose
    Polynomial.aeval (eTerm (cosetInvRow C.1 i) x) (Polynomial.cyclotomic (C.1.shift i).den ℤ)
  let P_nonp : (Fin d → ℝ) → ℂ := fun x => ∏ C ∈ S'_nonp.attach, fac_nonp C x
  let Q : (Fin d → ℝ) → ℂ := P_tests * P_nonp
  have hP_tests_int : IsIntTrigPoly P_tests :=
    isIntTrigPoly_finset_prod Finset.univ _ fun r _ => isIntTrigPoly_aeval_poly _ _
  have hP_nonp_int : IsIntTrigPoly P_nonp :=
    isIntTrigPoly_finset_prod S'_nonp.attach fac_nonp fun C _ => isIntTrigPoly_aeval_poly _ _
  have hQ_int : IsIntTrigPoly Q := isIntTrigPoly_mul hP_tests_int hP_nonp_int
  have hQ_van : ∀ C ∈ S, (0 : Fin d → ℝ) ∉ C.toSet → ∀ x ∈ C.toSet, Q x = 0 := by
    intro C hCS h0C x hxC
    have hCS' : C ∈ S' := Finset.mem_filter.mpr ⟨hCS, h0C⟩
    by_cases hnonp : C ∈ S'_nonp
    · have hPnonp0 : P_nonp x = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_attach S'_nonp ⟨C, hnonp⟩) ?_
        dsimp only [fac_nonp]
        set i := (hpick_nonp C hnonp).choose
        have hi : C.rank ≤ i.val := (hpick_nonp C hnonp).choose_spec.1
        obtain ⟨m, hm⟩ := (coset_mem_toSet_iff C x).mp hxC i hi
        have heterm_eq : eTerm (cosetInvRow C i) x =
            Complex.exp (2 * Real.pi * Complex.I * ((C.shift i : ℝ) : ℂ)) := by
          unfold eTerm
          have hsum : (∑ l : Fin d, (cosetInvRow C i l : ℂ) * (x l : ℂ)) =
              ((C.shift i : ℝ) : ℂ) + (m : ℂ) := by
            have h1 : (∑ l : Fin d, (cosetInvRow C i l : ℝ) * x l) = (C.shift i : ℝ) + (m : ℝ) := by
              linarith
            exact_mod_cast h1
          rw [hsum, mul_add, Complex.exp_add]
          have h1 : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
            rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring]
            exact Complex.exp_int_mul_two_pi_mul_I m
          rw [h1, mul_one]
        rw [heterm_eq]
        exact aeval_cyclotomic_eq_zero_of_hasScalarOrder (hasScalarOrder_rat (C.shift i))
      simp [Q, hPnonp0]
    · have hpden : ∀ i : Fin d, C.rank ≤ i.val → ∃ e : ℕ, (C.shift i).den = p ^ e := by
        intro i hi
        by_contra hno
        apply hnonp
        exact Finset.mem_filter.mpr ⟨hCS', ⟨i, hi, fun e he => hno ⟨e, he⟩⟩⟩
      obtain ⟨y, m, hy, hx⟩ := hxC
      let yb : ℕ → Fin d → ℝ := fun b l =>
        if l.val < C.rank then (⌊((p ^ b : ℕ) : ℝ) * y l⌋ : ℝ) / ((p ^ b : ℕ) : ℝ) else (C.shift l : ℝ)
      let xb : ℕ → Fin d → ℝ := fun b l =>
        (∑ l' : Fin d, (C.coord l l' : ℝ) * yb b l') + (m l : ℝ)
      have hxb_van : ∀ b : ℕ, P_tests (xb b) = 0 := by
        intro b
        have hxb_mem : xb b ∈ C.toSet :=
          ⟨yb b, m, fun l hl => by simp [yb, Nat.not_lt.mpr hl], fun _ => rfl⟩
        have hxb_supp : xb b ∈ ArraySupp a := by
          rw [hSupp]; exact Set.mem_biUnion hCS hxb_mem
        obtain ⟨e, he1, hord⟩ := hasTorusOrder_p_primary_of_p_pow_den hp C h0C hpden b
          (fun l => ⌊((p ^ b : ℕ) : ℝ) * y l⌋) m
        obtain ⟨r, _, hsc⟩ := hcover (xb b) e he1 hxb_supp hord
        refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        have heterm : eTerm (χ r) (xb b) =
            Complex.exp (2 * Real.pi * Complex.I * ((∑ l : Fin d, (χ r l : ℝ) * xb b l : ℝ) : ℂ)) := by
          unfold eTerm
          congr 1; push_cast; ring
        rw [heterm]
        exact aeval_cyclotomic_eq_zero_of_hasScalarOrder hsc
      have hyb_tendsto : Tendsto yb atTop (𝓝 y) := by
        rw [tendsto_pi_nhds]
        intro l
        by_cases hlt : l.val < C.rank
        · simp only [yb, hlt, ↓reduceIte]
          have hinv : Tendsto (fun b : ℕ => (((p ^ b : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
            have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
            have hpow : Tendsto (fun b : ℕ => ((p : ℝ) ^ b)⁻¹) atTop (𝓝 0) := by
              simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
                (inv_lt_one_of_one_lt₀ hp1)
            exact hpow.congr fun b => by push_cast; rfl
          rw [Metric.tendsto_atTop] at hinv ⊢
          intro ε hε
          obtain ⟨N, hN⟩ := hinv ε hε
          refine ⟨N, fun b hb => ?_⟩
          have hpb_pos : (0 : ℝ) < ((p ^ b : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos b
          have hfloor1 : (⌊((p ^ b : ℕ) : ℝ) * y l⌋ : ℝ) ≤ ((p ^ b : ℕ) : ℝ) * y l := Int.floor_le _
          have hfloor2 : ((p ^ b : ℕ) : ℝ) * y l - 1 < (⌊((p ^ b : ℕ) : ℝ) * y l⌋ : ℝ) := by
            linarith [Int.lt_floor_add_one (((p ^ b : ℕ) : ℝ) * y l)]
          rw [Real.dist_eq]
          have hdiff : |(⌊((p ^ b : ℕ) : ℝ) * y l⌋ : ℝ) / ((p ^ b : ℕ) : ℝ) - y l| ≤
              (((p ^ b : ℕ) : ℝ))⁻¹ := by
            rw [abs_le]
            constructor
            · have : -1 / ((p ^ b : ℕ) : ℝ) <
                  ((⌊((p ^ b : ℕ) : ℝ) * y l⌋ : ℝ) - ((p ^ b : ℕ) : ℝ) * y l) / ((p ^ b : ℕ) : ℝ) :=
                div_lt_div_of_pos_right (by linarith) hpb_pos
              rw [sub_div, mul_div_cancel_left₀ _ hpb_pos.ne'] at this
              linarith [show -1 / ((p ^ b : ℕ) : ℝ) = -(((p ^ b : ℕ) : ℝ))⁻¹ by ring]
            · have : (⌊((p ^ b : ℕ) : ℝ) * y l⌋ : ℝ) / ((p ^ b : ℕ) : ℝ) ≤ y l :=
                (div_le_iff₀ hpb_pos).mpr (by linarith)
              have : 0 ≤ (((p ^ b : ℕ) : ℝ))⁻¹ := by positivity
              linarith
          have hltε := hN b hb
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hltε
          linarith
        · simp only [yb, hlt, ↓reduceIte, hy l (not_lt.mp hlt)]
          exact tendsto_const_nhds
      have hxb_tendsto : Tendsto xb atTop (𝓝 x) := by
        have hcont_x : Continuous (fun y' : Fin d → ℝ => fun l : Fin d =>
            (∑ l' : Fin d, (C.coord l l' : ℝ) * y' l') + (m l : ℝ)) := by
          fun_prop
        have hx_eq : x = fun l : Fin d => (∑ l' : Fin d, (C.coord l l' : ℝ) * y l') + (m l : ℝ) :=
          funext hx
        rw [hx_eq]
        exact (hcont_x.tendsto y).comp hyb_tendsto
      have hPcont : Continuous P_tests := (isIntTrigPoly_smoothPeriodic hP_tests_int).1.continuous
      have hlim : Tendsto (fun b => P_tests (xb b)) atTop (𝓝 (P_tests x)) :=
        (hPcont.tendsto x).comp hxb_tendsto
      have hlim0 : Tendsto (fun b => P_tests (xb b)) atTop (𝓝 0) := by
        simp [hxb_van]
      have hPtests0 : P_tests x = 0 := tendsto_nhds_unique hlim hlim0
      simp [Q, hPtests0]
  have hpair_eq := originSubPairing_eq_zero_of_isIntTrigPoly hB hIso hSupp hQ_int hQ_van
  obtain ⟨N, hN⟩ := isIntTrigPoly_arrayPairing_int hB hQ_int
  let M : ℤ := ∏ C ∈ S'_nonp.attach,
    Polynomial.eval (1 : ℤ) (Polynomial.cyclotomic (C.1.shift (hpick_nonp C.1 C.2).choose).den ℤ)
  have hPtests0 : P_tests 0 = ((p : ℤ) ^ k : ℂ) := by
    simp only [P_tests, eTerm_apply_zero]
    have hfac : ∀ r : Fin k, Polynomial.aeval (1 : ℂ) (Polynomial.cyclotomic (p ^ j r) ℤ) = (p : ℂ) := by
      intro r
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (hj r)
      rw [hm, aeval_one_int_poly, eval_one_cyclotomic_prime_pow_int (m := m) hp]
      simp
    simp_rw [hfac]
    simp
  have hPnonp0 : P_nonp 0 = (M : ℂ) := by
    simp only [P_nonp, fac_nonp, M, Int.cast_prod]
    refine Finset.prod_congr rfl fun C _ => ?_
    rw [eTerm_apply_zero, aeval_one_int_poly]
  have hQ0 : Q 0 = (((p : ℤ) ^ k * M : ℤ) : ℂ) := by
    simp [Q, hPtests0, hPnonp0]
  have hM_pos : 1 ≤ M := int_one_le_finset_prod S'_nonp.attach _ fun C _ => by
    have hnot := (hpick_nonp C.1 C.2).choose_spec.2
    have hgt1 : 1 < (C.1.shift (hpick_nonp C.1 C.2).choose).den := by
      have hpos := (C.1.shift (hpick_nonp C.1 C.2).choose).pos
      have hne1 : (C.1.shift (hpick_nonp C.1 C.2).choose).den ≠ 1 := fun h => hnot 0 (by simpa using h)
      omega
    exact eval_one_cyclotomic_pos hgt1
  have hnot_dvd_M : ¬ ((p : ℤ) ∣ M) := by
    have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hprod_not_dvd : ∀ (s : Finset {C // C ∈ S'_nonp}),
        ¬ ((p : ℤ) ∣ ∏ C ∈ s, Polynomial.eval (1 : ℤ)
          (Polynomial.cyclotomic (C.1.shift (hpick_nonp C.1 C.2).choose).den ℤ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty]
        intro hdvd
        have : p ∣ 1 := by exact_mod_cast hdvd
        exact hp.not_dvd_one this
      | @insert C s hC ih =>
        rw [Finset.prod_insert hC]
        intro hdvd
        rcases hp_prime_int.dvd_or_dvd hdvd with h1 | h2
        · exact not_dvd_eval_one_cyclotomic_of_not_prime_pow hp (hpick_nonp C.1 C.2).choose_spec.2 h1
        · exact ih h2
    exact hprod_not_dvd S'_nonp.attach
  have hden_ne : (((p : ℤ) ^ k * M : ℤ) : ℝ) ≠ 0 := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    have h2 : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
    push_cast
    nlinarith
  have hreal : (N : ℝ) = ρ * (((p : ℤ) ^ k * M : ℤ) : ℝ) := by
    have hc : (N : ℂ) = ((ρ * (((p : ℤ) ^ k * M : ℤ) : ℝ) : ℝ) : ℂ) := by
      push_cast
      rw [← hN, hpair_eq, hQ0]
      push_cast; ring
    exact Complex.ofReal_injective hc
  let q : ℚ := (N : ℚ) / (((p : ℤ) ^ k * M : ℤ) : ℚ)
  refine ⟨q, ?_, ?_⟩
  · simp only [q]
    push_cast
    exact (div_eq_iff (by simpa using hden_ne)).mpr (by simpa using hreal)
  · have hq_mul : q * (((p : ℤ) ^ k * M : ℤ) : ℚ) = (N : ℚ) := by
      simp only [q]
      have hne_q : (((p : ℤ) ^ k * M : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hden_ne
      exact div_mul_cancel₀ _ hne_q
    have hz : q.num * ((p : ℤ) ^ k * M) = N * (q.den : ℤ) := by
      have h1 : (q.num : ℚ) * (((p : ℤ) ^ k * M : ℤ) : ℚ) = (N : ℚ) * (q.den : ℚ) := by
        have hqn : q * (q.den : ℚ) = (q.num : ℚ) := by exact_mod_cast Rat.mul_den_eq_num q
        calc (q.num : ℚ) * (((p : ℤ) ^ k * M : ℤ) : ℚ)
            = (q * (q.den : ℚ)) * (((p : ℤ) ^ k * M : ℤ) : ℚ) := by rw [hqn]
          _ = (q * (((p : ℤ) ^ k * M : ℤ) : ℚ)) * (q.den : ℚ) := by ring
          _ = (N : ℚ) * (q.den : ℚ) := by rw [hq_mul]
      exact_mod_cast h1
    have hdvd_int : (q.den : ℤ) ∣ q.num * ((p : ℤ) ^ k * M) := ⟨N, by linarith⟩
    have hdvd_nat : q.den ∣ q.num.natAbs * (p ^ k * M.natAbs) := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd_int
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hdvd_prod : q.den ∣ p ^ k * M.natAbs := q.reduced.symm.dvd_of_dvd_mul_left hdvd_nat
    have hnot_dvd_Mnat : ¬ (p ∣ M.natAbs) := fun h =>
      hnot_dvd_M (by
        have h1 : (p : ℤ) ∣ (M.natAbs : ℤ) := by exact_mod_cast h
        rw [Int.natAbs_of_nonneg (by omega : 0 ≤ M)] at h1
        exact h1)
    have hpow_dvd_den : p ^ padicValNat p q.den ∣ q.den := by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd p q.den
    have hpow_dvd : p ^ padicValNat p q.den ∣ p ^ k * M.natAbs :=
      dvd_trans hpow_dvd_den hdvd_prod
    have hcop : Nat.Coprime (p ^ padicValNat p q.den) M.natAbs :=
      (hp.coprime_iff_not_dvd.mpr hnot_dvd_Mnat).pow_left _
    have hpow_dvd_pk : p ^ padicValNat p q.den ∣ p ^ k :=
      hcop.dvd_of_dvd_mul_right hpow_dvd
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpow_dvd_pk

end HalfIntegralGap.Sec4PrimeDenom
