-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Quantize
public import Periodic.Parity

@[expose] public section
noncomputable section
namespace Periodic
open scoped RealInnerProductSpace

/-- The dual checkerboard as an additive subgroup. -/
def P : AddSubgroup E4 :=
  have h0 : InP 0 := Or.inl fun _ => ⟨0, by simp⟩
  { carrier := {x | InP x}
    zero_mem' := h0
    add_mem' := by
      intro x y hx hy
      change InP (x + y)
      simpa only [zero_sub, sub_neg_eq_add] using InP.sub hx (h0.sub hy)
    neg_mem' := by
      intro x hx
      change InP (-x)
      simpa only [zero_sub] using h0.sub hx }

@[simp]
theorem mem_P {x : E4} : x ∈ P ↔ InP x := Iff.rfl

private def pAxis (i : Fin 4) : P :=
  ⟨EuclideanSpace.single i 1, mem_P.mpr <| Or.inl fun j =>
    ⟨if j = i then 1 else 0, by
      simp only [EuclideanSpace.single, PiLp.single_apply, Int.cast_ite,
        Int.cast_one, Int.cast_zero]⟩⟩

private def pHalf : P :=
  ⟨WithLp.toLp 2 (fun _ : Fin 4 => (1 : ℝ) / 2),
    mem_P.mpr <| Or.inr fun _ => ⟨0, by simp [PiLp.toLp_apply]⟩⟩

/-- The first three coordinate vectors and the half-vector generate P over ℤ. -/
private theorem p_decomp (p : P) :
    ∃ a b c d : ℤ,
      p = a • pAxis 0 + b • pAxis 1 + c • pAxis 2 + d • pHalf := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ i, ∃ m : ℤ,
      p.val i = (m : ℝ) + (k : ℝ) / 2 := by
    rcases mem_P.mp p.property with hp | hp
    · exact ⟨0, by simpa using hp⟩
    · exact ⟨1, by simpa using hp⟩
  choose n hn using hk
  refine ⟨n 0 - n 3, n 1 - n 3, n 2 - n 3, 2 * n 3 + k, ?_⟩
  apply P.subtype_injective
  simp only [map_add, map_zsmul]
  ext i
  simp only [AddSubgroup.subtype_apply, PiLp.add_apply, PiLp.smul_apply,
    zsmul_eq_mul, hn, Int.cast_sub, Int.cast_add, Int.cast_mul]
  fin_cases i <;>
    simp +decide [pAxis, pHalf, EuclideanSpace.single, PiLp.toLp_apply] <;>
    ring

private theorem pChar_ext (φ ψ : AddChar P ℂ)
    (h0 : φ (pAxis 0) = ψ (pAxis 0))
    (h1 : φ (pAxis 1) = ψ (pAxis 1))
    (h2 : φ (pAxis 2) = ψ (pAxis 2))
    (hh : φ pHalf = ψ pHalf) :
    ∀ p : P, φ p = ψ p := by
  intro p
  obtain ⟨a, b, c, d, hp⟩ := p_decomp p
  rw [hp]
  simp only [AddChar.map_add_eq_mul, AddChar.map_zsmul_eq_zpow,
    h0, h1, h2, hh]

/-- The ambient character with cycle frequency ξ. -/
def cycleChar (ξ : E4) : AddChar E4 ℂ where
  toFun x := Complex.exp (Complex.ofReal (2 * Real.pi * ⟪x, ξ⟫) * Complex.I)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [inner_add_left, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Every unit-modulus character of P extends to an ambient cycle character. -/
theorem exists_cycleChar_extension (φ : AddChar P ℂ)
    (hφ : ∀ p : P, ‖φ p‖ = 1) :
    ∃ ξ : E4, ∀ p : P, φ p = cycleChar ξ p.val := by
  let t (p : P) := Complex.arg (φ p) / (2 * Real.pi)
  let ξ : E4 := !₂[t (pAxis 0), t (pAxis 1), t (pAxis 2),
    2 * t pHalf - t (pAxis 0) - t (pAxis 1) - t (pAxis 2)]
  let ψ := (cycleChar ξ).compAddMonoidHom P.subtype
  have agree (p : P) (hp : ⟪p.val, ξ⟫ = t p) : φ p = ψ p := by
    change φ p = Complex.exp (Complex.ofReal (2 * Real.pi * ⟪p.val, ξ⟫) * Complex.I)
    rw [hp]
    dsimp only [t]
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
    simpa only [hφ, Complex.ofReal_one, one_mul] using
      (Complex.norm_mul_exp_arg_mul_I (φ p)).symm
  have he (i : Fin 4) : ⟪(pAxis i).val, ξ⟫ = ξ i := by
    change ⟪EuclideanSpace.single i (1 : ℝ), ξ⟫ = ξ i
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  have hh : ⟪pHalf.val, ξ⟫ = t pHalf := by
    simp only [pHalf, ξ, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_four,
      PiLp.toLp_apply, Matrix.cons_val]
    ring
  refine ⟨ξ, ?_⟩
  change ∀ p : P, φ p = ψ p
  exact pChar_ext φ ψ (agree (pAxis 0) (he 0)) (agree (pAxis 1) (he 1))
    (agree (pAxis 2) (he 2)) (agree pHalf hh)

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Characters pulled back from a finite group have cycle frequencies.
Surjectivity of the homomorphism is unnecessary. -/
theorem exists_character_lift (π : P →+ G) (χ : AddChar G ℂ) :
    ∃ ξ : E4, ∀ p : P, χ (π p) =
      Complex.exp (Complex.ofReal (2 * Real.pi * ⟪p.val, ξ⟫) * Complex.I) :=
  exists_cycleChar_extension (χ.compAddMonoidHom π)
    (fun p => χ.norm_apply (π p))

theorem exists_character_lift_of_add (π : {p : E4 // InP p} → G)
    (hπ : ∀ p q : P, π (p + q : P) = π p + π q) (χ : AddChar G ℂ) :
    ∃ ξ : E4, ∀ p : {p : E4 // InP p}, χ (π p) =
      Complex.exp (Complex.ofReal (2 * Real.pi * ⟪p.val, ξ⟫) * Complex.I) :=
  exists_character_lift (AddMonoidHom.mk' (fun p : P => π p) hπ) χ

/-- The cosine identity used by `Cell.periodizedGaussian_lift`. -/
theorem exists_character_lift_re (π : P →+ G)
    (e : (G × Index) ≃ {v : E4 // InP v})
    (he : ∀ g n, π (e (g, n)) = g) (χ : AddChar G ℂ) :
    ∃ ξ : E4, ∀ g n, (χ g).re =
      Real.cos (2 * Real.pi * ⟪(e (g, n)).val, ξ⟫) := by
  obtain ⟨ξ, hξ⟩ := exists_character_lift π χ
  refine ⟨ξ, fun g n => ?_⟩
  have h := hξ (e (g, n))
  rw [he g n] at h
  rw [h, Complex.exp_ofReal_mul_I_re]

end Periodic

end
