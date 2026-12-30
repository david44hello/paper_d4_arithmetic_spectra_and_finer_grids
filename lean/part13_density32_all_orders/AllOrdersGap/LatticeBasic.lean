-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Statements
public import AllOrdersGap.Sec5RootGcd

/-!
# Isometry of the target lattice and the Ramanujan sum identity

The map `O0Lin` is `M₀ / √2`. It identifies `4P / √8` with `D₄` and
converts `X.IsFourPScaledTranslate` to `X.Rigid`.

For a positive modulus and any integral phase numerator,
`sum_cos_coprime_eq_ramanujanSum` expresses the primitive cosine sum as
an integer divisor sum. The proof uses Möbius inversion.

See `Symmetry.lean` for the Hadamard and signed permutation actions
and `Sec5Theorem1.lean` for the final numerator formula.
-/

@[expose] public section
noncomputable section

namespace AllOrdersGap.LatticeBasic

open Real AllOrdersGap.Sec5RootGcd
open scoped InnerProductSpace BigOperators

/-! ## 1. Rigid Isometry `4P / √8 ≃ D₄` -/

/-- Orthogonal linear map `O₀ = (1/√2) M₀` sending `4P / √8 = √2 P` onto `D₄`. -/
def O0Lin : E4 ≃ₗᵢ[ℝ] E4 where
  toFun x := (1 / Real.sqrt 2 : ℝ) • M0Real x
  invFun x := (1 / Real.sqrt 2 : ℝ) • M0Real x
  map_add' x y := by ext i; fin_cases i <;> simp [M0Real] <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp [M0Real] <;> ring
  left_inv x := by
    have hsne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i
    fin_cases i <;> simp [M0Real] <;> field_simp [hsne] <;> rw [Real.sq_sqrt (by norm_num)] <;> ring
  right_inv x := by
    have hsne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i
    fin_cases i <;> simp [M0Real] <;> field_simp [hsne] <;> rw [Real.sq_sqrt (by norm_num)] <;> ring
  norm_map' x := by
    change ‖(1 / Real.sqrt 2 : ℝ) • M0Real x‖ = ‖x‖
    have hsq : ‖(1 / Real.sqrt 2 : ℝ) • M0Real x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by positivity), div_pow, one_pow,
        Real.sq_sqrt (by norm_num), M0Real_norm_sq]
      ring
    nlinarith [norm_nonneg ((1 / Real.sqrt 2 : ℝ) • M0Real x), norm_nonneg x]

lemma four_div_sqrt8 : (4 / Real.sqrt 8 : ℝ) = Real.sqrt 2 := by
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    have : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h8]
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

lemma O0Lin_maps_FourPScaled_iff (x : E4) : O0Lin x ∈ D4 ↔ x ∈ FourPScaled := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  constructor
  · intro hD
    have hP : ((1 / 2 : ℝ) • M0Real (O0Lin x)) ∈ P4 := M0Real_maps_D4_to_2P4 hD
    refine ⟨(1 / 2 : ℝ) • M0Real (O0Lin x), hP, ?_⟩
    rw [four_div_sqrt8]
    ext i
    fin_cases i <;> simp [O0Lin, M0Real] <;> field_simp [hs2] <;> nlinarith
  · rintro ⟨w, hw, rfl⟩
    rw [four_div_sqrt8]
    have heq : O0Lin (Real.sqrt 2 • w) = M0Real w := by
      ext i
      fin_cases i <;> simp [O0Lin, M0Real]
    rw [heq]
    exact M0Real_maps_P4_to_D4 hw

/-- Any translate of `4P / √8` (simple occupation) is rigidly isometric to `D₄`. -/
theorem rigid_of_isFourPScaledTranslate {X : Config} (h : X.IsFourPScaledTranslate) :
    X.Rigid := by
  obtain ⟨s, e, he⟩ := h
  let g : E4 ≃ᵢ E4 :=
    O0Lin.symm.toIsometryEquiv.trans (IsometryEquiv.addLeft s)
  let eD : FourPScaled ≃ D4 :=
    { toFun := fun v => ⟨O0Lin v.1, (O0Lin_maps_FourPScaled_iff v.1).mpr v.2⟩
      invFun := fun v => ⟨O0Lin.symm v.1, (O0Lin_maps_FourPScaled_iff _).mp (by simp)⟩
      left_inv := fun v => by ext; simp
      right_inv := fun v => by ext; simp }
  refine ⟨g, e.trans eD, fun i => ?_⟩
  change X.pos i = s + O0Lin.symm (O0Lin (e i : E4))
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact he i

/-! ## 2. Ramanujan Sum Trigonometric Identity -/

/-- Sum of `exp(2π i k t / d)` over all `k ∈ {1, ..., d}` equals `d` if `d ∣ t` and `0` otherwise. -/
lemma sum_exp_full (d : ℕ) (hd : 0 < d) (t : ℤ) :
    ∑ k ∈ Finset.Icc 1 d, Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) * t : ℂ) / (d : ℂ)) =
    if (d : ℤ) ∣ t then (d : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (d : ℂ))
  have hterm : ∀ k : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) * t : ℂ) / (d : ℂ)) = ζ ^ k := by
    intro k
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast; ring
  simp_rw [hterm]
  have hshift : ∑ k ∈ Finset.Icc 1 d, ζ ^ k = ζ * ∑ j ∈ Finset.range d, ζ ^ j := by
    have hbij : Finset.Icc 1 d = (Finset.range d).image (· + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [hbij, Finset.sum_image (fun _ _ _ _ h => by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
  rw [hshift]
  by_cases hdiv : (d : ℤ) ∣ t
  · simp only [hdiv, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hdiv
    have hζ1 : ζ = 1 := by
      simp only [ζ]
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have heq : 2 * ↑Real.pi * Complex.I * ↑((d : ℤ) * m) / (d : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · simp only [hdiv, ↓reduceIte]
    have hζne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have htm : (t : ℂ) = (m : ℂ) * (d : ℂ) := by
        have h2 : (t : ℂ) / (d : ℂ) = (m : ℂ) := by
          apply mul_left_cancel₀ hpi
          have : 2 * ↑Real.pi * Complex.I * ((t : ℂ) / (d : ℂ)) =
              2 * ↑Real.pi * Complex.I * (t : ℂ) / (d : ℂ) := by ring
          rw [this, hm]; ring
        exact (div_eq_iff hdC).mp h2
      have htz : t = m * (d : ℤ) := by exact_mod_cast htm
      exact hdiv ⟨m, by rw [htz, mul_comm]⟩
    have hζd : ζ ^ d = 1 := by
      rw [← Complex.exp_natCast_mul]
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have heq : (d : ℂ) * (2 * ↑Real.pi * Complex.I * (t : ℂ) / (d : ℂ)) =
          (t : ℂ) * (2 * ↑Real.pi * Complex.I) := by field_simp
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : (∑ j ∈ Finset.range d, ζ ^ j) * (ζ - 1) = ζ ^ d - 1 := by
      rw [geom_sum_mul]
    rw [hζd, sub_self] at hgeom
    have hsum0 : ∑ j ∈ Finset.range d, ζ ^ j = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζne1)
    rw [hsum0, mul_zero]

/-- **Ramanujan sum identity:** For `d ≥ 1` and `t : ℤ`,
`∑_{1 ≤ k ≤ d, (k, d) = 1} cos(2π k t / d) = R_d(t)`. -/
theorem sum_cos_coprime_eq_ramanujanSum (d : ℕ) (hd : 0 < d) (t : ℤ) :
    ∑ k ∈ (Finset.Icc 1 d).filter (fun k => Nat.Coprime k d),
      Real.cos (2 * Real.pi * ((k : ℤ) * t : ℝ) / (d : ℝ)) =
    (ramanujanSum d t : ℝ) := by
  -- Prove the complex exponential version via Möbius inversion, then take real parts
  suffices hC :
      ∑ k ∈ (Finset.Icc 1 d).filter (fun k => Nat.Coprime k d),
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) * t : ℂ) / (d : ℂ)) =
      (ramanujanSum d t : ℂ) by
    have hre := congr_arg Complex.re hC
    rw [Complex.re_sum, Complex.intCast_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun k _ => ?_
    have heq : 2 * ↑Real.pi * Complex.I * ((k : ℤ) * t : ℂ) / (d : ℂ) =
        ((2 * Real.pi * ((k : ℤ) * t : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.exp_ofReal_mul_I_re]
  -- Möbius inversion: ∑_{g | gcd(k, d)} μ(g) = [gcd(k, d) = 1]
  have hmob : ∀ k ∈ Finset.Icc 1 d,
      (if Nat.Coprime k d then (1 : ℂ) else 0) =
        ∑ g ∈ (Nat.gcd k d).divisors, (ArithmeticFunction.moebius g : ℂ) := by
    intro k _
    have hsum : ∑ g ∈ (Nat.gcd k d).divisors, (ArithmeticFunction.moebius g : ℤ) =
        if Nat.gcd k d = 1 then 1 else 0 := by
      have h2 := congr_arg (fun f : ArithmeticFunction ℤ => f (Nat.gcd k d))
        ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h2
      simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h2
      rw [← h2, Nat.sum_divisorsAntidiagonal (f := fun x y => (ArithmeticFunction.moebius x : ℤ) *
        (if y = 0 then 0 else 1))]
      refine Finset.sum_congr rfl fun g hg => ?_
      have hg0 : Nat.gcd k d / g ≠ 0 := by
        have hpos : 0 < Nat.gcd k d := Nat.gcd_pos_of_pos_right k hd
        exact (Nat.div_pos (Nat.le_of_dvd hpos (Nat.dvd_of_mem_divisors hg)) (Nat.pos_of_mem_divisors hg)).ne'
      simp [hg0]
    have hC' := congr_arg ((↑) : ℤ → ℂ) hsum
    push_cast at hC'
    have hiff : Nat.Coprime k d ↔ Nat.gcd k d = 1 := Iff.rfl
    simp only [hiff, ← hC']
  -- Rewrite LHS using indicator sum
  rw [Finset.sum_filter]
  have hlhs :
      ∑ k ∈ Finset.Icc 1 d, (if Nat.Coprime k d then
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) * t : ℂ) / (d : ℂ)) else 0) =
      ∑ k ∈ Finset.Icc 1 d,
        (∑ g ∈ (Nat.gcd k d).divisors, (ArithmeticFunction.moebius g : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) * t : ℂ) / (d : ℂ)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← hmob k hk]; split_ifs <;> simp
  rw [hlhs]
  -- Swap sum over k and g | d (with g | k)
  have hswap :
      ∑ k ∈ Finset.Icc 1 d,
        (∑ g ∈ (Nat.gcd k d).divisors, (ArithmeticFunction.moebius g : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) * t : ℂ) / (d : ℂ)) =
      ∑ g ∈ d.divisors, (ArithmeticFunction.moebius g : ℂ) *
        ∑ j ∈ Finset.Icc 1 (d / g),
          Complex.exp (2 * Real.pi * Complex.I * ((j : ℤ) * t : ℂ) / ((d / g : ℕ) : ℂ)) := by
    have hinner : ∀ k ∈ Finset.Icc 1 d,
        (∑ g ∈ (Nat.gcd k d).divisors, (ArithmeticFunction.moebius g : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) * t : ℂ) / (d : ℂ)) =
        ∑ g ∈ d.divisors, if g ∣ k then
          (ArithmeticFunction.moebius g : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) * t : ℂ) / (d : ℂ)) else 0 := by
      intro k _
      rw [Finset.sum_mul, ← Finset.sum_filter]
      have hfilt : d.divisors.filter (fun g => g ∣ k) = (Nat.gcd k d).divisors := by
        ext g
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        have hg0 : Nat.gcd k d ≠ 0 := (Nat.gcd_pos_of_pos_right k hd).ne'
        have hd0 : d ≠ 0 := hd.ne'
        exact ⟨fun ⟨⟨hgd, _⟩, hgk⟩ => ⟨⟨hgk, hgd⟩, hg0⟩, fun ⟨⟨hgk, hgd⟩, _⟩ => ⟨⟨hgd, hd0⟩, hgk⟩⟩
      rw [hfilt]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hg_dvd : g ∣ d := Nat.dvd_of_mem_divisors hg
    have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
    have hbij : (Finset.Icc 1 d).filter (fun k => g ∣ k) =
        (Finset.Icc 1 (d / g)).image (fun j => g * j) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hk1, hkd⟩, ⟨j, rfl⟩⟩
        refine ⟨j, ⟨?_, ?_⟩, rfl⟩
        · by_contra hj0; push Not at hj0
          have : j = 0 := by omega
          subst this; omega
        · exact (Nat.le_div_iff_mul_le hg_pos).mpr (by linarith)
      · rintro ⟨j, ⟨hj1, hjd⟩, rfl⟩
        refine ⟨⟨by nlinarith, ?_⟩, ⟨j, rfl⟩⟩
        calc g * j ≤ g * (d / g) := Nat.mul_le_mul_left g hjd
          _ = d := Nat.mul_div_cancel' hg_dvd
    rw [hbij, Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hg_pos h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    have hdg : ((d : ℂ)) = (g : ℂ) * ((d / g : ℕ) : ℂ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg_dvd).symm
    have hgC : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    rw [hdg]
    push_cast
    field_simp
  rw [hswap]
  -- Evaluate each inner sum via sum_exp_full and reindex b = d / g
  have heval :
      ∑ g ∈ d.divisors, (ArithmeticFunction.moebius g : ℂ) *
        ∑ j ∈ Finset.Icc 1 (d / g),
          Complex.exp (2 * Real.pi * Complex.I * ((j : ℤ) * t : ℂ) / ((d / g : ℕ) : ℂ)) =
      ∑ g ∈ d.divisors, (ArithmeticFunction.moebius g : ℂ) *
        (if ((d / g : ℕ) : ℤ) ∣ t then ((d / g : ℕ) : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun g hg => ?_
    have hdg_pos : 0 < d / g :=
      Nat.div_pos (Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hg)) (Nat.pos_of_mem_divisors hg)
    rw [sum_exp_full (d / g) hdg_pos t]
  rw [heval]
  -- Reindex by b = d / g using involution g ↦ d / g
  unfold ramanujanSum
  have hbij2 : ∑ g ∈ d.divisors, (ArithmeticFunction.moebius g : ℂ) *
        (if ((d / g : ℕ) : ℤ) ∣ t then ((d / g : ℕ) : ℂ) else 0) =
      ∑ b ∈ d.divisors, (if (b : ℤ) ∣ t then (b : ℂ) * (ArithmeticFunction.moebius (d / b) : ℂ) else 0) := by
    refine Finset.sum_nbij (fun g => d / g) ?_ ?_ ?_ ?_
    · intro g hg
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hg), hd.ne'⟩
    · intro g₁ hg₁ g₂ hg₂ h
      dsimp only at h
      have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg₁)
      have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg₂)
      have hdg_pos : 0 < d / g₁ :=
        Nat.div_pos (Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hg₁)) (Nat.pos_of_mem_divisors hg₁)
      rw [h] at h1
      exact Nat.eq_of_mul_eq_mul_right (h ▸ hdg_pos) (h1.trans h2.symm)
    · intro b hb
      refine ⟨d / b, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hb), hd.ne'⟩, ?_⟩
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hb) hd.ne'
    · intro g hg
      have heq : d / (d / g) = g := Nat.div_div_self (Nat.dvd_of_mem_divisors hg) hd.ne'
      rw [heq]; split_ifs <;> ring
  rw [hbij2, ← Finset.sum_filter]
  push_cast
  congr 1
  ext b
  simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, Int.natCast_dvd]
  have hgcd0 : Nat.gcd d t.natAbs ≠ 0 := (Nat.gcd_pos_of_pos_left t.natAbs hd).ne'
  have hd0 : d ≠ 0 := hd.ne'
  exact ⟨fun ⟨⟨hbd, _⟩, hbt⟩ => ⟨⟨hbd, hbt⟩, hgcd0⟩, fun ⟨⟨hbd, hbt⟩, _⟩ => ⟨⟨hbd, hd0⟩, hbt⟩⟩

end AllOrdersGap.LatticeBasic
