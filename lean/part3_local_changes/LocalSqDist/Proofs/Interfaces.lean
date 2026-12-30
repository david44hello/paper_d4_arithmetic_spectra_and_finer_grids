-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalSqDist.Defs
public import LocalSqDist.Witnesses

@[expose] public section

/-!
# Shared Interfaces Between the paper Proof Modules

Provides:
1. `P4Submodule`: the dual checkerboard lattice `P₄ = D₄*` as a `Submodule ℤ E4` together with
   its `DiscreteTopology`, `IsZLattice ℝ`, and exact covolume `ZLattice.covolume P4Submodule = 1/2`.
2. `rotateConfig`: orthogonal rotation of a `CountingConfig`.
3. `VPos` and `isolatedCountInBall`: the positive-probability difference set `𝒱` and the count
   of mutually `0.85`-separated sites in `B_R`.
4. `CompetitiveVagueLimit`: §2 limiting-law data consumed by §3 (`CommonLattice`).
5. `StationaryLatticeData`: §4 stationary lattice-array identities `(5)` consumed by
   `RootSystemExclusion` and `DualGridOccupation`, plus rotation transport `StationaryLatticeData.rotate`.
-/

namespace LocalSqDist

open Filter MeasureTheory Topology
open scoped ENNReal

/-! ## Dual Checkerboard Lattice `P₄` as a Full `ℤ`-Lattice -/

/-- `P₄ = ℤ⁴ ∪ (ℤ + 1/2)⁴` as a `ℤ`-submodule of `E4`. -/
def P4Submodule : Submodule ℤ E4 where
  carrier := P4
  zero_mem' := Or.inl fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy
    rcases hx with hxI | hxH <;> rcases hy with hyI | hyH
    · refine Or.inl fun i => ?_
      obtain ⟨kx, hkx⟩ := hxI i
      obtain ⟨ky, hky⟩ := hyI i
      exact ⟨kx + ky, by push_cast; simp [hkx, hky]⟩
    · refine Or.inr fun i => ?_
      obtain ⟨kx, hkx⟩ := hxI i
      obtain ⟨ky, hky⟩ := hyH i
      exact ⟨kx + ky, by push_cast; simp [hkx, hky]; ring⟩
    · refine Or.inr fun i => ?_
      obtain ⟨kx, hkx⟩ := hxH i
      obtain ⟨ky, hky⟩ := hyI i
      exact ⟨kx + ky, by push_cast; simp [hkx, hky]; ring⟩
    · refine Or.inl fun i => ?_
      obtain ⟨kx, hkx⟩ := hxH i
      obtain ⟨ky, hky⟩ := hyH i
      exact ⟨kx + ky + 1, by push_cast; simp [hkx, hky]; ring⟩
  smul_mem' := by
    intro c x hx
    rcases hx with hxI | hxH
    · refine Or.inl fun i => ?_
      obtain ⟨k, hk⟩ := hxI i
      exact ⟨c * k, by push_cast; simp [hk]⟩
    · rcases Int.even_or_odd c with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine Or.inl fun i => ?_
        obtain ⟨k, hk⟩ := hxH i
        refine ⟨c * k + m, ?_⟩
        have hc : (c : ℝ) = 2 * (m : ℝ) := by rw [hm]; push_cast; ring
        push_cast
        simp only [PiLp.smul_apply, zsmul_eq_mul, hk]
        nlinarith
      · refine Or.inr fun i => ?_
        obtain ⟨k, hk⟩ := hxH i
        refine ⟨c * k + m, ?_⟩
        have hc : (c : ℝ) = 2 * (m : ℝ) + 1 := by rw [hm]; push_cast; ring
        push_cast
        simp only [PiLp.smul_apply, zsmul_eq_mul, hk]
        nlinarith

@[simp]
theorem mem_P4Submodule_iff (x : E4) : x ∈ P4Submodule ↔ x ∈ P4 := Iff.rfl

/-- Every nonzero element of `P₄` has norm at least `1`. -/
theorem norm_ge_one_of_mem_P4 {x : E4} (hx : x ∈ P4) (hne : x ≠ 0) : (1 : ℝ) ≤ ‖x‖ := by
  have hsq : (1 : ℝ) ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rcases hx with hI | hH
    · have hex : ∃ i : Fin 4, x i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (by ext i; exact hall i)
      obtain ⟨i₀, hi₀⟩ := hex
      obtain ⟨k, hk⟩ := hI i₀
      have hk0 : k ≠ 0 := by
        intro h0
        apply hi₀
        rw [hk, h0]
        simp
      have hge1 : (1 : ℝ) ≤ ‖x i₀‖ ^ 2 := by
        rw [hk, Real.norm_eq_abs, sq_abs]
        have habs : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
        have habsR : (1 : ℝ) ≤ |(k : ℝ)| := by
          have h1 : (1 : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast habs
          simpa [Int.cast_abs] using h1
        nlinarith [sq_abs (k : ℝ)]
      have hle : ‖x i₀‖ ^ 2 ≤ ∑ i : Fin 4, ‖x i‖ ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin 4 => ‖x i‖ ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
      linarith
    · have hterm : ∀ i : Fin 4, (1 / 4 : ℝ) ≤ ‖x i‖ ^ 2 := by
        intro i
        obtain ⟨k, hk⟩ := hH i
        rw [hk, Real.norm_eq_abs, sq_abs]
        have h2k : (1 : ℤ) ≤ |2 * k + 1| := by
          apply Int.one_le_abs
          omega
        have h2kR : (1 : ℝ) ≤ |(2 * (k : ℝ) + 1)| := by
          have : (1 : ℝ) ≤ ((|2 * k + 1| : ℤ) : ℝ) := by exact_mod_cast h2k
          simpa [Int.cast_abs] using this
        have hsq2 : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by
          nlinarith [sq_abs (2 * (k : ℝ) + 1)]
        nlinarith
      have hsum : ∑ _i : Fin 4, (1 / 4 : ℝ) ≤ ∑ i : Fin 4, ‖x i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hterm i
      have h1 : (∑ _i : Fin 4, (1 / 4 : ℝ)) = 1 := by norm_num
      linarith
  nlinarith [norm_nonneg x]

instance instDiscreteTopologyP4Submodule : DiscreteTopology P4Submodule := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have heq : ({(0 : P4Submodule)} : Set P4Submodule) = Metric.ball (0 : P4Submodule) 1 := by
    ext ⟨x, hx⟩
    simp only [Set.mem_singleton_iff, Metric.mem_ball, dist_zero_right]
    constructor
    · intro h0
      rw [h0]
      simp
    · intro hlt
      by_contra hne
      have hxne : x ≠ 0 := fun h => hne (Subtype.ext h)
      have hge := norm_ge_one_of_mem_P4 hx hxne
      change ‖x‖ < 1 at hlt
      linarith
  rw [heq]
  exact Metric.isOpen_ball

/-- Explicit `ℝ`-basis `(e₀, e₁, e₂, h)` of `E4` generating `P₄` over `ℤ` with covolume `1/2`. -/
noncomputable def p4BasisVec : Fin 4 → E4
  | ⟨0, _⟩ => stdBasis4 0
  | ⟨1, _⟩ => stdBasis4 1
  | ⟨2, _⟩ => stdBasis4 2
  | ⟨3, _⟩ => halfVec

/-- Matrix of `p4BasisVec` in standard coordinates (upper triangular with diagonal `1, 1, 1, 1/2`). -/
noncomputable def p4BasisMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (p4BasisVec j) i

theorem det_p4BasisMatrix : p4BasisMatrix.det = (1 / 2 : ℝ) := by
  have htri : p4BasisMatrix.BlockTriangular id := by
    intro i j hij
    change (p4BasisVec j) i = 0
    fin_cases i <;> fin_cases j <;> simp_all [p4BasisVec, stdBasis4]
  rw [htri.det]
  simp [Fin.prod_univ_four, p4BasisMatrix, p4BasisVec, stdBasis4, halfVec]

/-- `p4BasisVec` is an `ℝ`-basis of `E4`. -/
noncomputable def p4Basis : Module.Basis (Fin 4) ℝ E4 := by
  have hli : LinearIndependent ℝ p4BasisVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcoord : ∀ i : Fin 4, (∑ j : Fin 4, c j • p4BasisVec j) i = 0 := fun i => by
      rw [hc]; simp
    have h3 := hcoord 3
    have h0 := hcoord 0
    have h1 := hcoord 1
    have h2 := hcoord 2
    simp [Fin.sum_univ_four, p4BasisVec, stdBasis4, halfVec] at h0 h1 h2 h3
    intro i
    fin_cases i
    · change c 0 = 0; linarith
    · change c 1 = 0; linarith
    · change c 2 = 0; linarith
    · change c 3 = 0; linarith
  exact basisOfLinearIndependentOfCardEqFinrank hli (by simp)

theorem p4Basis_apply (j : Fin 4) : p4Basis j = p4BasisVec j := by
  simp [p4Basis]

theorem p4BasisVec_mem_P4 (j : Fin 4) : p4BasisVec j ∈ P4 := by
  fin_cases j
  · exact Or.inl fun i => by
      fin_cases i
      · exact ⟨1, by simp [p4BasisVec, stdBasis4]⟩
      · exact ⟨0, by simp [p4BasisVec, stdBasis4]⟩
      · exact ⟨0, by simp [p4BasisVec, stdBasis4]⟩
      · exact ⟨0, by simp [p4BasisVec, stdBasis4]⟩
  · exact Or.inl fun i => by
      fin_cases i
      · exact ⟨0, by simp [p4BasisVec, stdBasis4]⟩
      · exact ⟨1, by simp [p4BasisVec, stdBasis4]⟩
      · exact ⟨0, by simp [p4BasisVec, stdBasis4]⟩
      · exact ⟨0, by simp [p4BasisVec, stdBasis4]⟩
  · exact Or.inl fun i => by
      fin_cases i
      · exact ⟨0, by simp [p4BasisVec, stdBasis4]⟩
      · exact ⟨0, by simp [p4BasisVec, stdBasis4]⟩
      · exact ⟨1, by simp [p4BasisVec, stdBasis4]⟩
      · exact ⟨0, by simp [p4BasisVec, stdBasis4]⟩
  · exact halfVec_mem_P4

theorem p4Basis_span_eq_P4Submodule :
    Submodule.span ℤ (Set.range p4Basis) = P4Submodule := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [p4Basis_apply]
    exact p4BasisVec_mem_P4 j
  · intro x hx
    change x ∈ P4 at hx
    rcases hx with hI | hH
    · choose k hk using hI
      have hcomb : x = (k 0 - k 3) • p4Basis 0 + (k 1 - k 3) • p4Basis 1 +
          (k 2 - k 3) • p4Basis 2 + (2 * k 3) • p4Basis 3 := by
        ext i
        fin_cases i <;>
          (simp [p4Basis_apply, p4BasisVec, stdBasis4, halfVec, hk]; ring)
      rw [hcomb]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · choose k hk using hH
      have hcomb : x = (k 0 - k 3) • p4Basis 0 + (k 1 - k 3) • p4Basis 1 +
          (k 2 - k 3) • p4Basis 2 + (2 * k 3 + 1) • p4Basis 3 := by
        ext i
        fin_cases i <;>
          (simp [p4Basis_apply, p4BasisVec, stdBasis4, halfVec, hk]; ring)
      rw [hcomb]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

instance instIsZLatticeP4Submodule : IsZLattice ℝ P4Submodule where
  span_top := by
    have hsp := p4Basis_span_eq_P4Submodule
    rw [← hsp, Submodule.span_span_of_tower]
    exact p4Basis.span_eq

/-- Explicit `ℤ`-basis of `P4Submodule` given by `(e₀, e₁, e₂, h)`. -/
noncomputable def p4ZBasis : Module.Basis (Fin 4) ℤ P4Submodule :=
  Module.Basis.mk
    (v := fun j => ⟨p4BasisVec j, p4BasisVec_mem_P4 j⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : ∑ j : Fin 4, (c j : ℝ) • p4BasisVec j = 0 := by
        have := congrArg Subtype.val hc
        simpa [Int.cast_smul_eq_zsmul ℝ] using this
      have hli := p4Basis.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      have hc0 := hli (fun j => (c j : ℝ)) (by simpa [p4Basis_apply] using hc')
      intro j
      exact_mod_cast hc0 j)
    (by
      rintro ⟨x, hx⟩ _
      have hx' : x ∈ Submodule.span ℤ (Set.range p4Basis) := by
        rw [p4Basis_span_eq_P4Submodule]; exact hx
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx'
      obtain ⟨f, hf⟩ := hx'
      rw [Finsupp.mem_span_range_iff_exists_finsupp]
      refine ⟨f, Subtype.ext ?_⟩
      simpa [p4Basis_apply] using hf)

theorem covolume_P4Submodule : ZLattice.covolume P4Submodule = (1 / 2 : ℝ) := by
  let b0 : Module.Basis (Fin 4) ℝ E4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [ZLattice.covolume_eq_det_mul_measureReal P4Submodule volume p4ZBasis b0]
  have hdet : b0.det ((↑) ∘ p4ZBasis) = (1 / 2 : ℝ) := by
    rw [Module.Basis.det_apply]
    have hmat : b0.toMatrix ((↑) ∘ p4ZBasis) = p4BasisMatrix := by
      ext i j
      simp [b0, p4ZBasis, p4BasisMatrix, Matrix.of_apply, Module.Basis.toMatrix_apply]
    rw [hmat, det_p4BasisMatrix]
  have hvol : volume.real (ZSpan.fundamentalDomain b0) = 1 := by
    have hpre : (@WithLp.toLp 2 (Fin 4 → ℝ)) ⁻¹' (ZSpan.fundamentalDomain b0) =
        Set.univ.pi (fun _ : Fin 4 => Set.Ico (0 : ℝ) 1) := by
      ext t
      simp [ZSpan.fundamentalDomain, b0]
    have hmeas : MeasurableSet (ZSpan.fundamentalDomain b0) :=
      ZSpan.fundamentalDomain_measurableSet b0
    unfold Measure.real
    rw [← (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage hmeas.nullMeasurableSet, hpre,
      MeasureTheory.volume_pi_pi]
    simp
  rw [hdet, hvol]
  norm_num

/-! ## Orthogonal Rotation of Counting Configurations -/

/-- Orthogonal rotation of a counting configuration: `(rotateConfig U X).mult x = X.mult (U.symm x)`. -/
noncomputable def rotateConfig (U : E4 ≃ₗᵢ[ℝ] E4) (X : CountingConfig) : CountingConfig where
  mult x := X.mult (U.symm x)
  locallyFinite R := by
    refine ((X.locallyFinite R).image U).subset fun x hx => ?_
    refine ⟨U.symm x, ⟨?_, hx.2⟩, U.apply_symm_apply x⟩
    rw [Metric.mem_ball, dist_zero_right, U.symm.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hx.1

theorem continuous_rotateConfig (U : E4 ≃ₗᵢ[ℝ] E4) : Continuous (rotateConfig U) := by
  rw [continuous_induced_rng]
  refine continuous_pi fun f => ?_
  let fU : CcE4 :=
    ⟨fun x => f.1 (U x), f.2.1.comp U.continuous,
      f.2.2.comp_homeomorph U.toHomeomorph⟩
  have heq : (fun X : CountingConfig => (rotateConfig U X).pairTest f.1) =
      fun X : CountingConfig => X.pairTest fU.1 := by
    funext X
    unfold CountingConfig.pairTest rotateConfig
    dsimp only [fU]
    have h1 := Equiv.tsum_eq U.symm.toEquiv (fun x : E4 => (X.mult x : ℝ) * f.1 (U x))
    refine Eq.trans ?_ h1
    congr 1
    funext x
    simp
  change Continuous (fun X : CountingConfig => (rotateConfig U X).pairTest f.1)
  rw [heq]
  have hproj : Continuous (fun X : CountingConfig => (fun g : CcE4 => X.pairTest g.1) fU) :=
    (continuous_apply fU).comp (continuous_induced_dom (f := fun X : CountingConfig => fun g : CcE4 => X.pairTest g.1))
  exact hproj

/-! ## §2–§3 Interface: Positive-Probability Difference Set and Competitive Vague Limit -/

/-- The set `𝒱` of differences occurring with positive local probability under `μ` (including `0`).
In §3 this replaces topological-support bookkeeping cleanly: for `μ`-a.e. `X`, every pair
difference of `X.support` lies in `VPos μ`, and every `u ∈ VPos μ` has positive-probability
witnessing windows. -/
def VPos (μ : Measure CountingConfig) : Set E4 :=
  {0} ∪ {u : E4 | ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
    0 < μ {X : CountingConfig | ∃ x y : E4,
      X.mult x ≠ 0 ∧ X.mult y ≠ 0 ∧ ‖x‖ < M ∧ ‖y‖ < M ∧ ‖(x - y) - u‖ < ε}}

/-- Number of multiplicity-`1` sites in `X ∩ B_R` having no other site of `X` within `< 0.85`. -/
noncomputable def isolatedCountInBall (X : CountingConfig) (R : ℝ) : ℕ := by
  classical
  exact ((X.locallyFinite R).toFinset.filter fun x =>
    X.mult x = 1 ∧ ∀ y : E4, y ≠ x → X.mult y ≠ 0 → (85 / 100 : ℝ) ≤ ‖y - x‖).card

/-- Summary of §2 for a vague subsequential weak limit `μ` of a competitive sequence satisfying
`(1)`, used as the exact input to §3 (`CommonLattice`). -/
structure CompetitiveVagueLimit
    (Y : ℕ → List E4) (R : ℕ → ℝ) (a : ℝ) (φ : ℕ → ℕ)
    (μ : Measure CountingConfig) (q : ℝ) : Prop where
  hq : (1 / 2 : ℝ) ≤ q
  hdens : Tendsto
    (fun k => ((Y (φ k)).length : ℝ) / volume.real (Metric.ball (0 : E4) (R (φ k))))
    atTop (nhds q)
  hweak : WeaklyConverges (fun k => recenteredLaw (Y (φ k)) (R (φ k))) μ
  hstat : ∀ v : E4, μ.map (CountingConfig.translate v) = μ
  hisolated_list : ∀ᶠ k in atTop,
    (7 / 10 : ℝ) * ((Y (φ k)).length : ℝ) ≤
      ((Finset.univ.filter fun i : Fin (Y (φ k)).length =>
        ∀ j : Fin (Y (φ k)).length, j ≠ i →
          (85 / 100 : ℝ) < ‖(Y (φ k))[i] - (Y (φ k))[j]‖).card : ℝ)
  hintegrable_iso : ∀ R' : ℝ, 0 < R' →
    Integrable (fun X : CountingConfig => (isolatedCountInBall X R' : ℝ)) μ
  hisolated_stat : ∀ R' : ℝ, 0 < R' →
    (35 / 100 : ℝ) * volume.real (Metric.ball (0 : E4) R') ≤
      ∫ X, (isolatedCountInBall X R' : ℝ) ∂μ

/-! ## §4 Interface: Stationary Lattice Array Data (`(5)`) -/

/-- Stationary lattice representation `(5)` of a limiting law `μ` supported on cosets of a full
lattice `L ⊂ ℝ⁴`. -/
structure StationaryLatticeData
    (L : Submodule ℤ E4) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure CountingConfig) (a q C U A_ka : ℝ) where
  hprob : IsProbabilityMeasure μ
  ha : 0 < a
  hq : (1 / 2 : ℝ) ≤ q
  hC : 0 ≤ C
  hU : 0 ≤ U
  hA : 0 ≤ A_ka
  hboost : 9 * C + 2 * U ≤ 18 / 10
  shift : CountingConfig → E4
  ae_supported : ∀ᵐ X ∂μ, ∀ x : E4, X.mult x ≠ 0 → x - shift X ∈ L
  measurable_n : ∀ v : E4, Measurable (fun X : CountingConfig => (X.mult (shift X + v) : ℝ))
  integrable_sq_n : ∀ v ∈ L,
    Integrable (fun X : CountingConfig => ((X.mult (shift X + v) : ℝ)) ^ 2) μ
  mean_eq : ∀ v ∈ L, ∫ X, (X.mult (shift X + v) : ℝ) ∂μ = q * ZLattice.covolume L
  pair_stationary : ∀ u ∈ L, ∀ v ∈ L,
    ∫ X, (X.mult (shift X + (u + v)) : ℝ) * (X.mult (shift X + u) : ℝ) ∂μ =
      ∫ X, (X.mult (shift X + v) : ℝ) * (X.mult (shift X) : ℝ) ∂μ
  eq_C :
    ∫ X, (X.mult (shift X) : ℝ) * ((X.mult (shift X) : ℝ) - 1) ∂μ =
      (q * ZLattice.covolume L) * C
  eq_U :
    ∑' v : {v : E4 // v ∈ L ∧ ‖v‖ = 1},
      (∫ X, (X.mult (shift X) : ℝ) * (X.mult (shift X + v.1) : ℝ) ∂μ) =
        (q * ZLattice.covolume L) * U
  eq_A :
    ∑' v : L, gaussianKernel a v.1 *
      (∫ X, (X.mult (shift X) : ℝ) * (X.mult (shift X + v.1) : ℝ) ∂μ) =
        (q * ZLattice.covolume L) * (1 + A_ka)

end LocalSqDist
