-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalSqDist.Defs
public import LocalSqDist.Witnesses

@[expose] public section

/-!
# §4 Sharp Second Covolume Lemma

Proves that every full discrete lattice `L ⊂ ℝ⁴` of integral squared norms, minimum length
at least `√2`, and covolume `V ≤ √5` is either an orthogonal copy of `D₄` at `V = 2` or an
isometric copy of the sum-zero integer lattice `A₄ ⊂ ℝ⁵` at `V = √5`.
-/

namespace LocalSqDist

open MeasureTheory Topology
open scoped RealInnerProductSpace

/-! ## General Lattice and Orthonormal-Basis Helpers -/

private theorem volume_real_fundamentalDomain_basisFun (n : ℕ) :
    volume.real (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) = 1 := by
  let b0 : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hpre : (@WithLp.toLp 2 (Fin n → ℝ)) ⁻¹' (ZSpan.fundamentalDomain b0) =
      Set.univ.pi (fun _ : Fin n => Set.Ico (0 : ℝ) 1) := by
    ext t
    simp [ZSpan.fundamentalDomain, b0]
  have hmeas : MeasurableSet (ZSpan.fundamentalDomain b0) :=
    ZSpan.fundamentalDomain_measurableSet b0
  unfold Measure.real
  rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage hmeas.nullMeasurableSet, hpre,
    MeasureTheory.volume_pi_pi]
  simp

private theorem abs_det_toMatrix_orthonormalBasis (n : ℕ)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    |((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix e.toBasis).det| = 1 := by
  let b0 : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let M : Matrix (Fin n) (Fin n) ℝ := b0.toMatrix e.toBasis
  have hM : M.transpose * M = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, M,
      Module.Basis.toMatrix_apply, b0, OrthonormalBasis.coe_toBasis]
    have hrepr : ∀ k v, (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.repr v k = v k := by
      intro k v
      simp
    simp_rw [hrepr]
    have hinner : ∑ k : Fin n, e i k * e j k = inner ℝ (e i) (e j) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [mul_comm]
    rw [hinner, orthonormal_iff_ite.mp e.orthonormal]
  have hdet_sq : M.det * M.det = 1 := by
    have h1 := congrArg Matrix.det hM
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    exact h1
  have habs_sq : |M.det| ^ 2 = 1 := by
    rw [sq_abs]
    linarith
  nlinarith [abs_nonneg M.det]

private theorem covolume_eq_abs_det_orthonormalBasis (n : ℕ)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin n) ℤ L)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    ZLattice.covolume L =
      |(Matrix.of fun i j : Fin n => inner ℝ (e i) (b j : EuclideanSpace ℝ (Fin n))).det| := by
  let b0 : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume b b0,
    volume_real_fundamentalDomain_basisFun n, mul_one, Module.Basis.det_apply]
  let A : Matrix (Fin n) (Fin n) ℝ := b0.toMatrix e.toBasis
  let B : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j : Fin n => inner ℝ (e i) (b j : EuclideanSpace ℝ (Fin n))
  have hprod : b0.toMatrix ((↑) ∘ b) = A * B := by
    ext i j
    simp only [Module.Basis.toMatrix_apply, Function.comp_apply, Matrix.mul_apply, A, B,
      Matrix.of_apply, OrthonormalBasis.coe_toBasis]
    have hrepr : ∀ k v, b0.repr v k = v k := by
      intro k v
      simp [b0]
    simp_rw [hrepr]
    have hexp : (b j : EuclideanSpace ℝ (Fin n)) =
        ∑ k : Fin n, inner ℝ (e k) (b j : EuclideanSpace ℝ (Fin n)) • e k :=
      (e.sum_repr' (b j : EuclideanSpace ℝ (Fin n))).symm
    conv_lhs => rw [hexp]
    simp [Finset.sum_apply, mul_comm]
  rw [hprod, Matrix.det_mul, abs_mul, abs_det_toMatrix_orthonormalBasis n e, one_mul]

private theorem covolume_eq_abs_det_std (n : ℕ)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin n) ℤ L) :
    ZLattice.covolume L =
      |(Matrix.of fun i j : Fin n => (b j : EuclideanSpace ℝ (Fin n)) i).det| := by
  rw [covolume_eq_abs_det_orthonormalBasis n L b (EuclideanSpace.basisFun (Fin n) ℝ)]
  congr 2
  ext i j
  simp [PiLp.inner_apply]

private theorem two_inner_int_of_hasIntegralSqNorms {L : Submodule ℤ E4}
    (hint : HasIntegralSqNorms L) {x y : E4} (hx : x ∈ L) (hy : y ∈ L) :
    ∃ k : ℤ, 2 * inner ℝ x y = (k : ℝ) := by
  obtain ⟨nx, hnx⟩ := hint x hx
  obtain ⟨ny, hny⟩ := hint y hy
  obtain ⟨nxy, hnxy⟩ := hint (x + y) (L.add_mem hx hy)
  refine ⟨nxy - nx - ny, ?_⟩
  have h := norm_add_sq_real x y
  push_cast
  linarith

private theorem discreteTopology_of_norm_ge (n : ℕ)
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) {ε : ℝ} (hε : 0 < ε)
    (hmin : ∀ v ∈ M, v ≠ 0 → ε ≤ ‖v‖) :
    DiscreteTopology M := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have heq : ({(0 : M)} : Set M) = Metric.ball (0 : M) ε := by
    ext ⟨x, hx⟩
    simp only [Set.mem_singleton_iff, Metric.mem_ball, dist_zero_right]
    constructor
    · intro h0
      rw [h0]
      simpa using hε
    · intro hlt
      by_contra hne
      have hxne : x ≠ 0 := fun h => hne (Subtype.ext h)
      have hge := hmin x hx hxne
      change ‖x‖ < ε at hlt
      linarith
  rw [heq]
  exact Metric.isOpen_ball

private theorem nonempty_zbasis_fin (n : ℕ)
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology M] [IsZLattice ℝ M] :
    Nonempty (Module.Basis (Fin n) ℤ M) := by
  have : Module.Free ℤ M := ZLattice.module_free ℝ M
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ M) = Fintype.card (Fin n) := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ M]
    simp
  exact ⟨(Module.Free.chooseBasis ℤ M).reindex (Fintype.equivOfCardEq hcard)⟩

private theorem norm_sq_eq_sum_sq_inner (e : OrthonormalBasis (Fin 4) ℝ E4) (v : E4) :
    ‖v‖ ^ 2 = ∑ i : Fin 4, inner ℝ (e i) v ^ 2 := by
  have h1 : ‖e.repr v‖ = ‖v‖ := e.repr.norm_map v
  rw [← h1, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e.repr_apply_apply, Real.norm_eq_abs, sq_abs]

private theorem inner_eq_sum_inner_mul (e : OrthonormalBasis (Fin 4) ℝ E4) (u v : E4) :
    inner ℝ u v = ∑ i : Fin 4, inner ℝ (e i) u * inner ℝ (e i) v := by
  have h1 : inner ℝ (e.repr u) (e.repr v) = inner ℝ u v := e.repr.inner_map_map u v
  rw [← h1, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e.repr_apply_apply, e.repr_apply_apply, RCLike.inner_apply]
  simp [mul_comm]

private theorem inner_zsmul_right (x y : E4) (k : ℤ) :
    inner ℝ x (k • y) = (k : ℝ) * inner ℝ x y := by
  rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_right]

private theorem basis_sum_repr_coe {n : ℕ} {M : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    (b : Module.Basis (Fin n) ℤ M) (x : M) :
    ∑ i : Fin n, b.repr x i • (b i : EuclideanSpace ℝ (Fin n)) = (x : EuclideanSpace ℝ (Fin n)) := by
  have h := congrArg Subtype.val (b.sum_repr x)
  rw [Submodule.coe_sum] at h
  simpa using h

/-! ## Step 3: Shortest Vector `a ∈ L` of Squared Norm `2` -/

private theorem exists_vec_sq_norm_two
    (hG : InputG)
    (L : Submodule ℤ E4) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : HasIntegralSqNorms L)
    (hmin : ∀ v ∈ L, v ≠ 0 → Real.sqrt 2 ≤ ‖v‖)
    (hcov : ZLattice.covolume L ≤ Real.sqrt 5) :
    ∃ a ∈ L, ‖a‖ ^ 2 = 2 := by
  by_contra hno
  push Not at hno
  have hmin3 : ∀ v ∈ L, v ≠ 0 → Real.sqrt 3 ≤ ‖v‖ := by
    intro v hv hne
    obtain ⟨n, hn⟩ := hint v hv
    have hge2 : (2 : ℝ) ≤ ‖v‖ ^ 2 := by
      have h1 := hmin v hv hne
      have h2 : (Real.sqrt 2) ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [Real.sqrt_nonneg 2, norm_nonneg v]
      rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
    have hn2 : (2 : ℤ) ≤ n := by
      have : (2 : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    have hnne2 : n ≠ 2 := by
      intro h2
      apply hno v hv
      rw [hn, h2]
      norm_num
    have hn3 : (3 : ℤ) ≤ n := by omega
    have hge3 : (3 : ℝ) ≤ ‖v‖ ^ 2 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    have hsq3 : (Real.sqrt 3) ^ 2 ≤ ‖v‖ ^ 2 := by
      rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith [Real.sqrt_nonneg 3, norm_nonneg v]
  have h4 := hG.hermite_dim4 L (Real.sqrt 3) (by positivity) hmin3
  have hpow : (Real.sqrt 3) ^ 4 = 9 := by
    have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (Real.sqrt 3) ^ 4 = ((Real.sqrt 3) ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hsq]; norm_num
  rw [hpow] at h4
  have h5 : (9 / 2 : ℝ) ≤ Real.sqrt 5 := by linarith
  have h5sq : (9 / 2 : ℝ) ^ 2 ≤ (Real.sqrt 5) ^ 2 := by
    nlinarith [Real.sqrt_nonneg 5]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at h5sq
  norm_num at h5sq

/-! ## Step 4: First Projection and an `A₂` Pair `(a, b)` -/

private theorem exists_A2_pair
    (hG : InputG)
    (L : Submodule ℤ E4) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : HasIntegralSqNorms L)
    (hmin : ∀ v ∈ L, v ≠ 0 → Real.sqrt 2 ≤ ‖v‖)
    (hcov : ZLattice.covolume L ≤ Real.sqrt 5)
    {a : E4} (ha : a ∈ L) (ha2 : ‖a‖ ^ 2 = 2) :
    ∃ b ∈ L, ‖b‖ ^ 2 = 2 ∧ inner ℝ a b = 1 := by
  have ha_norm : ‖a‖ = Real.sqrt 2 := by
    nlinarith [norm_nonneg a, Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
  -- Extend `(1/√2) • a` to an orthonormal basis `e` of `E4`
  let u0 : E4 := (1 / Real.sqrt 2) • a
  have hu0_norm : ‖u0‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ha_norm]
    field_simp
  let v0 : Fin 4 → E4 := fun _ => u0
  have hv0_orth : Orthonormal ℝ (({(0 : Fin 4)} : Set (Fin 4)).domRestrict v0) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    subst hi; subst hj
    simp only [Set.domRestrict_apply, v0, ↓reduceIte, real_inner_self_eq_norm_sq, hu0_norm, one_pow]
  obtain ⟨e, he⟩ := hv0_orth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have he0 : e 0 = u0 := he 0 (Set.mem_singleton 0)
  have he0_inner : ∀ v : E4, inner ℝ (e 0) v = inner ℝ a v / Real.sqrt 2 := by
    intro v
    rw [he0, inner_smul_left]
    simp [div_eq_inv_mul]
  -- Orthogonal projection `π₁ : E4 →ₗ[ℝ] E3`
  let π₁ : E4 →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin 3 => inner ℝ (e i.succ) v)
      map_add' := fun x y => by ext i; simp [inner_add_right]
      map_smul' := fun r x => by ext i; simp [inner_smul_right] }
  have hπ₁_sq : ∀ v : E4, ‖π₁ v‖ ^ 2 = ‖v‖ ^ 2 - inner ℝ a v ^ 2 / 2 := by
    intro v
    have hpars := norm_sq_eq_sum_sq_inner e v
    rw [Fin.sum_univ_succ, he0_inner v] at hpars
    have hπ : ‖π₁ v‖ ^ 2 = ∑ i : Fin 3, inner ℝ (e i.succ) v ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [π₁, Real.norm_eq_abs, sq_abs]
    have hsq : (inner ℝ a v / Real.sqrt 2) ^ 2 = inner ℝ a v ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hπ₁_a : π₁ a = 0 := by
    have hsq := hπ₁_sq a
    rw [real_inner_self_eq_norm_sq, ha2] at hsq
    have h0 : ‖π₁ a‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hπ₁_surj : Function.Surjective π₁ := by
    intro y
    refine ⟨∑ j : Fin 3, y j • e j.succ, ?_⟩
    ext i
    simp only [π₁, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i.succ]
      simp
    · intro j _ hji
      have hne : i.succ ≠ j.succ := fun h => hji (Fin.succ_injective _ h).symm
      rw [e.orthonormal.2 hne, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  -- Projected lattice `L₁` in `E3`
  let L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) := L.map (π₁.restrictScalars ℤ)
  have hL₁_int : ∀ w ∈ L₁, ∃ k : ℤ, 8 * ‖w‖ ^ 2 = (k : ℝ) := by
    rintro w ⟨v, hv, rfl⟩
    obtain ⟨nv, hnv⟩ := hint v hv
    obtain ⟨ka, hka⟩ := two_inner_int_of_hasIntegralSqNorms hint ha hv
    refine ⟨8 * nv - ka ^ 2, ?_⟩
    change 8 * ‖π₁ v‖ ^ 2 = ((8 * nv - ka ^ 2 : ℤ) : ℝ)
    push_cast
    rw [hπ₁_sq v, hnv, ← hka]
    ring
  have hL₁_disc : DiscreteTopology L₁ := by
    refine discreteTopology_of_norm_ge 3 L₁ (ε := 1 / Real.sqrt 8) (by positivity) fun w hw hne => ?_
    obtain ⟨k, hk⟩ := hL₁_int w hw
    have hpos : (0 : ℝ) < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hkpos : (0 : ℤ) < k := by
      have : (0 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this
    have hk1 : (1 : ℤ) ≤ k := by omega
    have hge : (1 / 8 : ℝ) ≤ ‖w‖ ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    have hsq : (1 / Real.sqrt 8) ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
      exact hge
    nlinarith [norm_nonneg w, Real.sqrt_nonneg 8, div_nonneg zero_le_one (Real.sqrt_nonneg 8)]
  have hL₁_lat : IsZLattice ℝ L₁ := by
    refine ⟨?_⟩
    have htop : Submodule.span ℝ (L : Set E4) = ⊤ := IsZLattice.span_top
    have hmap : (Submodule.span ℝ (L : Set E4)).map π₁ = Submodule.span ℝ (L₁ : Set _) := by
      rw [Submodule.map_span]
      congr 1
    rw [← hmap, htop, Submodule.map_top, LinearMap.range_eq_top.mpr hπ₁_surj]
  -- Relate covolumes: `ZLattice.covolume L = √2 * ZLattice.covolume L₁`
  obtain ⟨b₁⟩ := nonempty_zbasis_fin 3 L₁
  have hlift : ∀ i : Fin 3, ∃ v ∈ L, π₁ v = (b₁ i : EuclideanSpace ℝ (Fin 3)) := fun i =>
    (b₁ i).2
  choose v hvL hvπ using hlift
  let bL_vec : Fin 4 → L := Fin.cons ⟨a, ha⟩ (fun i => ⟨v i, hvL i⟩)
  have hbL_li : LinearIndependent ℤ bL_vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_val : c 0 • a + ∑ i : Fin 3, c i.succ • v i = 0 := by
      have h1 := congrArg Subtype.val hc
      simpa [Fin.sum_univ_succ, bL_vec] using h1
    have hc_π : ∑ i : Fin 3, c i.succ • (b₁ i : EuclideanSpace ℝ (Fin 3)) = 0 := by
      have h1 := congrArg π₁ hc_val
      simp only [map_add, map_zsmul, map_sum, hπ₁_a, smul_zero, zero_add, hvπ, map_zero] at h1
      exact h1
    have hc_sub : ∑ i : Fin 3, c i.succ • b₁ i = 0 := by
      apply Subtype.ext
      simpa using hc_π
    have hci : ∀ i : Fin 3, c i.succ = 0 :=
      Fintype.linearIndependent_iff.mp b₁.linearIndependent (fun i => c i.succ) hc_sub
    have hc0 : c 0 = 0 := by
      have h0 : c 0 • a = 0 := by
        simpa [hci] using hc_val
      have h0R : (c 0 : ℝ) • a = 0 := by simpa [Int.cast_smul_eq_zsmul ℝ] using h0
      rcases smul_eq_zero.mp h0R with hcR | ha0
      · exact_mod_cast hcR
      · exfalso
        rw [ha0, norm_zero, zero_pow two_ne_zero] at ha2
        norm_num at ha2
    intro j
    refine Fin.cases hc0 hci j
  have hbL_span : ⊤ ≤ Submodule.span ℤ (Set.range bL_vec) := by
    rintro ⟨x, hx⟩ _
    have hx1 : π₁ x ∈ L₁ := ⟨x, hx, rfl⟩
    let c := b₁.repr ⟨π₁ x, hx1⟩
    have hc_eq : ∑ i : Fin 3, c i • (b₁ i : EuclideanSpace ℝ (Fin 3)) = π₁ x :=
      basis_sum_repr_coe b₁ ⟨π₁ x, hx1⟩
    let y : E4 := x - ∑ i : Fin 3, c i • v i
    have hyL : y ∈ L := L.sub_mem hx (L.sum_mem fun i _ => L.smul_mem (c i) (hvL i))
    have hyπ : π₁ y = 0 := by
      simp [y, map_sub, map_sum, map_zsmul, hvπ, hc_eq]
    -- Since `π₁ y = 0`, `y` is a real multiple of `a`; primitivity of `a` forces `y ∈ ℤa`
    let t : ℝ := inner ℝ a y / 2
    have hy_eq : y = t • a := by
      have hexp := (e.sum_repr' y).symm
      rw [Fin.sum_univ_succ] at hexp
      have htail : ∀ i : Fin 3, inner ℝ (e i.succ) y = 0 := fun i => by
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i) hyπ
        simpa [π₁] using this
      simp only [htail, zero_smul, Finset.sum_const_zero, add_zero, he0_inner] at hexp
      rw [hexp, he0, smul_smul]
      congr 1
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [t]
      rw [hsq]
      simp only [t]
      ring
    let k : ℤ := round t
    let z : E4 := y - k • a
    have hzL : z ∈ L := L.sub_mem hyL (L.smul_mem k ha)
    have hz_eq : z = (t - (k : ℝ)) • a := by
      rw [show z = t • a - (k : ℝ) • a by simp [z, hy_eq, Int.cast_smul_eq_zsmul ℝ], sub_smul]
    have hz0 : z = 0 := by
      by_contra hzne
      have hge := hmin z hzL hzne
      have hnorm : ‖z‖ = |t - (k : ℝ)| * Real.sqrt 2 := by
        rw [hz_eq, norm_smul, Real.norm_eq_abs, ha_norm]
      have hle : |t - (k : ℝ)| ≤ 1 / 2 := abs_sub_round t
      nlinarith [hsqrt2_pos]
    have hy_ka : y = k • a := sub_eq_zero.mp hz0
    have hx_decomp : (⟨x, hx⟩ : L) = k • bL_vec 0 + ∑ i : Fin 3, c i • bL_vec i.succ := by
      apply Subtype.ext
      change x = ((k • bL_vec 0 + ∑ i : Fin 3, c i • bL_vec i.succ : L) : E4)
      have hxy : x = y + ∑ i : Fin 3, c i • v i := by simp [y]
      rw [hxy, hy_ka]
      simp [bL_vec]
    rw [hx_decomp]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) ?_
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.succ, rfl⟩)
  let bL : Module.Basis (Fin 4) ℤ L := Module.Basis.mk hbL_li hbL_span
  have hcov_rel : ZLattice.covolume L = Real.sqrt 2 * ZLattice.covolume L₁ := by
    rw [covolume_eq_abs_det_orthonormalBasis 4 L bL e, covolume_eq_abs_det_std 3 L₁ b₁]
    let M4 : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j : Fin 4 => inner ℝ (e i) (bL j : E4)
    let M3 : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j : Fin 3 => (b₁ j : EuclideanSpace ℝ (Fin 3)) i
    have hM4_col0 : ∀ i : Fin 4, M4 i 0 = if i = 0 then Real.sqrt 2 else 0 := by
      intro i
      simp only [M4, Matrix.of_apply, bL, Module.Basis.coe_mk, bL_vec, Fin.cons_zero]
      cases i using Fin.cases with
      | zero =>
        rw [he0_inner, real_inner_self_eq_norm_sq, ha2]
        simp only [↓reduceIte]
        have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp
        rw [hsq]
      | succ j =>
        simp only [Fin.succ_ne_zero, ↓reduceIte]
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z j) hπ₁_a
        simpa [π₁] using this
    have hM4_sub : M4.submatrix Fin.succ Fin.succ = M3 := by
      ext i j
      simp only [Matrix.submatrix_apply, M4, M3, Matrix.of_apply, bL, Module.Basis.coe_mk, bL_vec,
        Fin.cons_succ]
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i) (hvπ j)
      simpa [π₁] using this
    have hdet : M4.det = Real.sqrt 2 * M3.det := by
      rw [Matrix.det_succ_column_zero M4, Fin.sum_univ_succ]
      have htail : ∑ i : Fin 3,
          (-1 : ℝ) ^ (i.succ : ℕ) * M4 i.succ 0 * (M4.submatrix i.succ.succAbove Fin.succ).det = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hM4_col0 i.succ]
        simp
      rw [htail, add_zero, hM4_col0 0]
      simp [hM4_sub]
    change |M4.det| = Real.sqrt 2 * |M3.det|
    rw [hdet, abs_mul, abs_of_pos hsqrt2_pos]
  -- By 3D Hermite bound, `L₁` has a nonzero vector with squared norm `< 15/8`
  have hex_short : ∃ w ∈ L₁, w ≠ 0 ∧ ‖w‖ ^ 2 < 15 / 8 := by
    by_contra hno
    push Not at hno
    have hmin1 : ∀ w ∈ L₁, w ≠ 0 → Real.sqrt (15 / 8) ≤ ‖w‖ := by
      intro w hw hne
      have hge := hno w hw hne
      have hsq : (Real.sqrt (15 / 8)) ^ 2 ≤ ‖w‖ ^ 2 := by
        rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15 / 8)]
      nlinarith [Real.sqrt_nonneg (15 / 8), norm_nonneg w]
    have h3 := hG.hermite_dim3 L₁ (Real.sqrt (15 / 8)) (by positivity) hmin1
    have hV : (Real.sqrt (15 / 8)) ^ 3 ≤ Real.sqrt 5 := by
      have h1 : (Real.sqrt (15 / 8)) ^ 3 ≤ Real.sqrt 2 * ZLattice.covolume L₁ := by
        have := mul_le_mul_of_nonneg_left h3 hsqrt2_pos.le
        have hcancel : Real.sqrt 2 * (1 / Real.sqrt 2 * (Real.sqrt (15 / 8)) ^ 3) =
            (Real.sqrt (15 / 8)) ^ 3 := by
          field_simp
        linarith
      linarith
    have hVsq : ((Real.sqrt (15 / 8)) ^ 3) ^ 2 ≤ (Real.sqrt 5) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (15 / 8), Real.sqrt_nonneg 5,
        pow_nonneg (Real.sqrt_nonneg (15 / 8)) 3]
    have hpow : ((Real.sqrt (15 / 8)) ^ 3) ^ 2 = (15 / 8 : ℝ) ^ 3 := by
      calc ((Real.sqrt (15 / 8)) ^ 3) ^ 2 = ((Real.sqrt (15 / 8)) ^ 2) ^ 3 := by ring
        _ = (15 / 8 : ℝ) ^ 3 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15 / 8)]
    rw [hpow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hVsq
    norm_num at hVsq
  obtain ⟨w, ⟨b0, hb0, rfl⟩, hwne, hwlt⟩ := hex_short
  change π₁ b0 ≠ 0 at hwne
  change ‖π₁ b0‖ ^ 2 < 15 / 8 at hwlt
  -- Reduce `b0` modulo `ℤa` so `|⟪a, b1⟫| ≤ 1`
  let k : ℤ := round (inner ℝ a b0 / 2)
  let b1 : E4 := b0 - k • a
  have hb1L : b1 ∈ L := L.sub_mem hb0 (L.smul_mem k ha)
  have hb1π : π₁ b1 = π₁ b0 := by
    simp [b1, map_sub, map_zsmul, hπ₁_a]
  have hb1ne : b1 ≠ 0 := by
    intro h0
    apply hwne
    rw [← hb1π, h0, map_zero]
  have hab1 : inner ℝ a b1 = 2 * (inner ℝ a b0 / 2 - (k : ℝ)) := by
    have h1 : inner ℝ a b1 = inner ℝ a b0 - (k : ℝ) * inner ℝ a a := by
      rw [show b1 = b0 - k • a from rfl, inner_sub_right, inner_zsmul_right]
    rw [h1, real_inner_self_eq_norm_sq, ha2]
    ring
  have hab1_le : |inner ℝ a b1| ≤ 1 := by
    rw [hab1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := abs_sub_round (inner ℝ a b0 / 2)
    linarith
  have hb1_sq_lt : ‖b1‖ ^ 2 < 3 := by
    have hsq := hπ₁_sq b1
    rw [hb1π] at hsq
    have hab1_sq : inner ℝ a b1 ^ 2 ≤ 1 := by
      nlinarith [sq_abs (inner ℝ a b1), abs_nonneg (inner ℝ a b1)]
    linarith
  have hb1_sq_eq : ‖b1‖ ^ 2 = 2 := by
    obtain ⟨n, hn⟩ := hint b1 hb1L
    have hge2 : (2 : ℝ) ≤ ‖b1‖ ^ 2 := by
      have h1 := hmin b1 hb1L hb1ne
      have h2 : (Real.sqrt 2) ^ 2 ≤ ‖b1‖ ^ 2 := by nlinarith [Real.sqrt_nonneg 2, norm_nonneg b1]
      rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
    have hn2 : (2 : ℤ) ≤ n := by
      have : (2 : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    have hn3 : n < 3 := by
      have : (n : ℝ) < 3 := by linarith
      exact_mod_cast this
    have hneq : n = 2 := by omega
    rw [hn, hneq]
    norm_num
  -- Now `⟪a, b1⟫² / 2 = 2 - ‖π₁ b1‖² > 1/8`, so `(2⟪a, b1⟫)² > 1`, forcing `⟪a, b1⟫ = ±1`
  obtain ⟨m, hm⟩ := two_inner_int_of_hasIntegralSqNorms hint ha hb1L
  have hm_sq : (1 : ℝ) < (m : ℝ) ^ 2 := by
    have hsq := hπ₁_sq b1
    rw [hb1π, hb1_sq_eq] at hsq
    have hm2 : (m : ℝ) ^ 2 = 4 * inner ℝ a b1 ^ 2 := by rw [← hm]; ring
    linarith
  have hm_le : |(m : ℝ)| ≤ 2 := by
    rw [← hm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hm_int_le : |m| ≤ 2 := by
    have : ((|m| : ℤ) : ℝ) ≤ 2 := by simpa [Int.cast_abs] using hm_le
    exact_mod_cast this
  have hm_int_gt : 1 < m ^ 2 := by
    have : (1 : ℝ) < ((m ^ 2 : ℤ) : ℝ) := by push_cast; exact hm_sq
    exact_mod_cast this
  have hm_cases : m = 2 ∨ m = -2 := by
    have hlo : -2 ≤ m := by linarith [neg_abs_le m]
    have hhi : m ≤ 2 := by linarith [le_abs_self m]
    interval_cases m <;> omega
  rcases hm_cases with rfl | rfl
  · refine ⟨b1, hb1L, hb1_sq_eq, ?_⟩
    push_cast at hm
    linarith
  · refine ⟨-b1, L.neg_mem hb1L, by simp [hb1_sq_eq], ?_⟩
    rw [inner_neg_right]
    push_cast at hm
    linarith

/-! ## Step 5: Second Projection and a `D₃` Triple `(a, b, c)` -/

private theorem exists_A2_shift_le_two_thirds_unit {α β : ℝ}
    (hα : |α| ≤ 1 / 2) (hβ : |β| ≤ 1 / 2) :
    ∃ m n : ℤ,
      2 * (α - (m : ℝ)) ^ 2 + 2 * (α - (m : ℝ)) * (β - (n : ℝ)) + 2 * (β - (n : ℝ)) ^ 2 ≤ 2 / 3 := by
  have hα_lo : -1 / 2 ≤ α := by linarith [neg_abs_le α]
  have hα_hi : α ≤ 1 / 2 := by linarith [le_abs_self α]
  have hβ_lo : -1 / 2 ≤ β := by linarith [neg_abs_le β]
  have hβ_hi : β ≤ 1 / 2 := by linarith [le_abs_self β]
  have hwedge : ∀ x y : ℝ, 0 ≤ y → y ≤ x → x ≤ 1 / 2 →
      2 * x ^ 2 + 2 * x * y + 2 * y ^ 2 ≤ 2 / 3 ∨
      2 * (x - 1) ^ 2 + 2 * (x - 1) * y + 2 * y ^ 2 ≤ 2 / 3 := by
    intro x y hy hyx hx
    by_cases hsum : 2 * x + y ≤ 1
    · left
      have hy3 : y ≤ 1 / 3 := by linarith
      nlinarith
    · right
      push Not at hsum
      have h1 : 0 ≤ 1 / 2 - x := by linarith
      have h2 : 0 ≤ 2 * x + y - 1 := by linarith
      have h3 : 3 * (1 / 2 - x) + (2 * x + y - 1) ≤ 1 / 2 := by linarith
      nlinarith [sq_nonneg (1 / 2 - x), sq_nonneg (2 * x + y - 1),
        mul_nonneg h1 h2, mul_nonneg h2 (sub_nonneg.mpr h3)]
  by_cases hα0 : 0 ≤ α
  · by_cases hβ0 : 0 ≤ β
    · by_cases hle : β ≤ α
      · rcases hwedge α β hβ0 hle hα_hi with h | h
        · exact ⟨0, 0, by simpa using h⟩
        · exact ⟨1, 0, by simpa using h⟩
      · rcases hwedge β α hα0 (le_of_not_ge hle) hβ_hi with h | h
        · exact ⟨0, 0, by simp; linarith⟩
        · exact ⟨0, 1, by simp; linarith⟩
    · refine ⟨0, 0, ?_⟩
      simp only [Int.cast_zero, sub_zero]
      have h1 : 0 ≤ -β := by linarith
      have h2 : 0 ≤ 1 / 2 - α := by linarith
      have h3 : 0 ≤ 1 / 2 - (-β) := by linarith
      nlinarith [mul_nonneg h2 h3, mul_nonneg hα0 h2, mul_nonneg h1 h3]
  · by_cases hβ0 : 0 ≤ β
    · refine ⟨0, 0, ?_⟩
      simp only [Int.cast_zero, sub_zero]
      have h1 : 0 ≤ -α := by linarith
      have h2 : 0 ≤ 1 / 2 - (-α) := by linarith
      have h3 : 0 ≤ 1 / 2 - β := by linarith
      nlinarith [mul_nonneg h2 h3, mul_nonneg h1 h2, mul_nonneg hβ0 h3]
    · have hα' : 0 ≤ -α := by linarith
      have hβ' : 0 ≤ -β := by linarith
      by_cases hle : -β ≤ -α
      · rcases hwedge (-α) (-β) hβ' hle (by linarith) with h | h
        · exact ⟨0, 0, by simp; linarith⟩
        · exact ⟨-1, 0, by push_cast; linarith⟩
      · rcases hwedge (-β) (-α) hα' (le_of_not_ge hle) (by linarith) with h | h
        · exact ⟨0, 0, by simp; linarith⟩
        · exact ⟨0, -1, by push_cast; linarith⟩

private theorem exists_A2_shift_le_two_thirds (s t : ℝ) :
    ∃ m n : ℤ,
      2 * (s - (m : ℝ)) ^ 2 + 2 * (s - (m : ℝ)) * (t - (n : ℝ)) + 2 * (t - (n : ℝ)) ^ 2 ≤ 2 / 3 := by
  let ks : ℤ := round s
  let kt : ℤ := round t
  obtain ⟨m, n, hmn⟩ := exists_A2_shift_le_two_thirds_unit (abs_sub_round s) (abs_sub_round t)
  refine ⟨ks + m, kt + n, ?_⟩
  push_cast
  have hs : s - ((ks : ℝ) + (m : ℝ)) = (s - (ks : ℝ)) - (m : ℝ) := by ring
  have ht : t - ((kt : ℝ) + (n : ℝ)) = (t - (kt : ℝ)) - (n : ℝ) := by ring
  rw [hs, ht]
  exact hmn

private theorem int_A2_norm_four_cases {U W : ℤ} (h : U ^ 2 - U * W + W ^ 2 = 4) :
    (U = 2 ∧ W = 2) ∨ (U = -2 ∧ W = -2) ∨ (U = 2 ∧ W = 0) ∨
    (U = -2 ∧ W = 0) ∨ (U = 0 ∧ W = 2) ∨ (U = 0 ∧ W = -2) := by
  have hW_bd : 3 * W ^ 2 ≤ 16 := by nlinarith [sq_nonneg (2 * U - W)]
  have hU_bd : 3 * U ^ 2 ≤ 16 := by nlinarith [sq_nonneg (2 * W - U)]
  have hW_lo : -2 ≤ W := by nlinarith
  have hW_hi : W ≤ 2 := by nlinarith
  have hU_lo : -2 ≤ U := by nlinarith
  have hU_hi : U ≤ 2 := by nlinarith
  interval_cases W <;> interval_cases U <;> omega

private theorem exists_A2_orthonormalBasis {a b : E4}
    (ha2 : ‖a‖ ^ 2 = 2) (hb2 : ‖b‖ ^ 2 = 2) (hab : inner ℝ a b = 1) :
    ∃ e : OrthonormalBasis (Fin 4) ℝ E4,
      e 0 = (1 / Real.sqrt 2) • a ∧
      e 1 = (1 / Real.sqrt 6) • ((2 : ℝ) • b - a) := by
  have hba : inner ℝ b a = 1 := by rw [real_inner_comm]; exact hab
  have haa : inner ℝ a a = 2 := by rw [real_inner_self_eq_norm_sq, ha2]
  have hbb : inner ℝ b b = 2 := by rw [real_inner_self_eq_norm_sq, hb2]
  let u0 : E4 := (1 / Real.sqrt 2) • a
  let u1 : E4 := (1 / Real.sqrt 6) • ((2 : ℝ) • b - a)
  have hu0_sq : inner ℝ u0 u0 = 1 := by
    simp only [u0, inner_smul_left, inner_smul_right, RCLike.conj_to_real, haa]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [h2]
  have hu1_sq : inner ℝ u1 u1 = 1 := by
    simp only [u1, inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_sub_left,
      inner_sub_right, haa, hbb, hab, hba]
    have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith
  have hu01 : inner ℝ u0 u1 = 0 := by
    simp only [u0, u1, inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_sub_right,
      haa, hab]
    ring
  let v01 : Fin 4 → E4 := fun i => if i = 0 then u0 else u1
  have hv01_orth : Orthonormal ℝ (({(0 : Fin 4), 1} : Set (Fin 4)).domRestrict v01) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp only [Set.domRestrict_apply, v01, ↓reduceIte, hu0_sq]
    · simp only [Set.domRestrict_apply, v01, ↓reduceIte, Fin.reduceEq, Subtype.mk.injEq, hu01]
    · simp only [Set.domRestrict_apply, v01, ↓reduceIte, Fin.reduceEq, Subtype.mk.injEq]
      rw [real_inner_comm, hu01]
    · simp only [Set.domRestrict_apply, v01, ↓reduceIte, Fin.reduceEq, hu1_sq]
  obtain ⟨e, he⟩ := hv01_orth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨e, (he 0 (by simp)).trans (by simp [v01, u0]), (he 1 (by simp)).trans (by simp [v01, u1])⟩

private theorem exists_short_A2_proj
    (hG : InputG)
    (L : Submodule ℤ E4) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : HasIntegralSqNorms L)
    (hmin : ∀ v ∈ L, v ≠ 0 → Real.sqrt 2 ≤ ‖v‖)
    (hcov : ZLattice.covolume L ≤ Real.sqrt 5)
    {a b : E4} (ha : a ∈ L) (hb : b ∈ L)
    (ha2 : ‖a‖ ^ 2 = 2) (hb2 : ‖b‖ ^ 2 = 2) (hab : inner ℝ a b = 1) :
    ∃ c0 ∈ L,
      0 < ‖c0‖ ^ 2 - (2 / 3 : ℝ) * (inner ℝ a c0 ^ 2 - inner ℝ a c0 * inner ℝ b c0 + inner ℝ b c0 ^ 2) ∧
      ‖c0‖ ^ 2 - (2 / 3 : ℝ) * (inner ℝ a c0 ^ 2 - inner ℝ a c0 * inner ℝ b c0 + inner ℝ b c0 ^ 2) < 3 / 2 := by
  have hba : inner ℝ b a = 1 := by rw [real_inner_comm]; exact hab
  have haa : inner ℝ a a = 2 := by rw [real_inner_self_eq_norm_sq, ha2]
  have hbb : inner ℝ b b = 2 := by rw [real_inner_self_eq_norm_sq, hb2]
  have hsqrt3_pos : 0 < Real.sqrt 3 := by positivity
  obtain ⟨e, he0, he1⟩ := exists_A2_orthonormalBasis ha2 hb2 hab
  have he0_inner : ∀ v : E4, inner ℝ (e 0) v = inner ℝ a v / Real.sqrt 2 := by
    intro v
    rw [he0, inner_smul_left]
    simp [div_eq_inv_mul]
  have he1_inner : ∀ v : E4, inner ℝ (e 1) v = (2 * inner ℝ b v - inner ℝ a v) / Real.sqrt 6 := by
    intro v
    rw [he1, inner_smul_left, inner_sub_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    ring
  -- Orthogonal projection `π₂ : E4 →ₗ[ℝ] E2`
  let idx2 : Fin 2 → Fin 4 := fun i => ⟨i.1 + 2, by omega⟩
  have hidx2_inj : Function.Injective idx2 := by
    intro i j h
    ext
    have := congrArg Fin.val h
    simp only [idx2] at this
    omega
  let π₂ : E4 →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin 2 => inner ℝ (e (idx2 i)) v)
      map_add' := fun x y => by ext i; simp [inner_add_right]
      map_smul' := fun r x => by ext i; simp [inner_smul_right] }
  have hπ₂_sq : ∀ v : E4,
      ‖π₂ v‖ ^ 2 = ‖v‖ ^ 2 - (2 / 3 : ℝ) * (inner ℝ a v ^ 2 - inner ℝ a v * inner ℝ b v + inner ℝ b v ^ 2) := by
    intro v
    have hpars := norm_sq_eq_sum_sq_inner e v
    rw [Fin.sum_univ_four, he0_inner v, he1_inner v] at hpars
    have hπ : ‖π₂ v‖ ^ 2 = inner ℝ (e 2) v ^ 2 + inner ℝ (e 3) v ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [π₂, idx2, Real.norm_eq_abs, sq_abs]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hpar : (inner ℝ a v / Real.sqrt 2) ^ 2 + ((2 * inner ℝ b v - inner ℝ a v) / Real.sqrt 6) ^ 2 =
        (2 / 3 : ℝ) * (inner ℝ a v ^ 2 - inner ℝ a v * inner ℝ b v + inner ℝ b v ^ 2) := by
      rw [div_pow, div_pow, h2, h6]
      ring
    linarith
  have hπ₂_a : π₂ a = 0 := by
    have hsq := hπ₂_sq a
    rw [haa, hba, ha2] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hπ₂_b : π₂ b = 0 := by
    have hsq := hπ₂_sq b
    rw [hab, hbb, hb2] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hπ₂_surj : Function.Surjective π₂ := by
    intro y
    refine ⟨∑ j : Fin 2, y j • e (idx2 j), ?_⟩
    ext i
    simp only [π₂, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, e.orthonormal.1 (idx2 i)]
      simp
    · intro j _ hji
      have hne : idx2 i ≠ idx2 j := fun h => hji (hidx2_inj h).symm
      rw [e.orthonormal.2 hne, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  -- Projected lattice `L₂` in `E2`
  let L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := L.map (π₂.restrictScalars ℤ)
  have hL₂_int : ∀ w ∈ L₂, ∃ k : ℤ, 6 * ‖w‖ ^ 2 = (k : ℝ) := by
    rintro w ⟨v, hv, rfl⟩
    obtain ⟨nv, hnv⟩ := hint v hv
    obtain ⟨ka, hka⟩ := two_inner_int_of_hasIntegralSqNorms hint ha hv
    obtain ⟨kb, hkb⟩ := two_inner_int_of_hasIntegralSqNorms hint hb hv
    refine ⟨6 * nv - (ka ^ 2 - ka * kb + kb ^ 2), ?_⟩
    change 6 * ‖π₂ v‖ ^ 2 = ((6 * nv - (ka ^ 2 - ka * kb + kb ^ 2) : ℤ) : ℝ)
    push_cast
    rw [hπ₂_sq v, hnv, ← hka, ← hkb]
    ring
  have hL₂_disc : DiscreteTopology L₂ := by
    refine discreteTopology_of_norm_ge 2 L₂ (ε := 1 / Real.sqrt 6) (by positivity) fun w hw hne => ?_
    obtain ⟨k, hk⟩ := hL₂_int w hw
    have hpos : (0 : ℝ) < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hkpos : (0 : ℤ) < k := by
      have : (0 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this
    have hk1 : (1 : ℤ) ≤ k := by omega
    have hge : (1 / 6 : ℝ) ≤ ‖w‖ ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    have hsq : (1 / Real.sqrt 6) ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      exact hge
    nlinarith [norm_nonneg w, Real.sqrt_nonneg 6, div_nonneg zero_le_one (Real.sqrt_nonneg 6)]
  have hL₂_lat : IsZLattice ℝ L₂ := by
    refine ⟨?_⟩
    have htop : Submodule.span ℝ (L : Set E4) = ⊤ := IsZLattice.span_top
    have hmap : (Submodule.span ℝ (L : Set E4)).map π₂ = Submodule.span ℝ (L₂ : Set _) := by
      rw [Submodule.map_span]
      congr 1
    rw [← hmap, htop, Submodule.map_top, LinearMap.range_eq_top.mpr hπ₂_surj]
  have hab_norm_sq : ∀ s t : ℝ, ‖s • a + t • b‖ ^ 2 = 2 * s ^ 2 + 2 * s * t + 2 * t ^ 2 := by
    intro s t
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, haa, hbb, hab, hba]
    ring
  have hproj_formula : ∀ y : E4, π₂ y = 0 →
      y = ((2 * inner ℝ a y - inner ℝ b y) / 3) • a + ((2 * inner ℝ b y - inner ℝ a y) / 3) • b := by
    intro y hyπ
    have hexp := (e.sum_repr' y).symm
    rw [Fin.sum_univ_four] at hexp
    have h2 : inner ℝ (e 2) y = 0 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hyπ
      simpa [π₂, idx2] using this
    have h3 : inner ℝ (e 3) y = 0 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hyπ
      simpa [π₂, idx2] using this
    rw [h2, h3, zero_smul, zero_smul, add_zero, add_zero, he0_inner, he1_inner, he0, he1] at hexp
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hc1 : inner ℝ a y / Real.sqrt 2 * (1 / Real.sqrt 2) -
        (2 * inner ℝ b y - inner ℝ a y) / Real.sqrt 6 * (1 / Real.sqrt 6) =
        (2 * inner ℝ a y - inner ℝ b y) / 3 := by
      field_simp
      rw [hsq2, hsq6]
      ring
    have hc2 : (2 * inner ℝ b y - inner ℝ a y) / Real.sqrt 6 * (1 / Real.sqrt 6 * 2) =
        (2 * inner ℝ b y - inner ℝ a y) / 3 := by
      field_simp
      rw [hsq6]
      ring
    conv_lhs => rw [hexp]
    simp only [smul_sub, smul_smul]
    rw [← hc1, ← hc2]
    module
  -- Relate covolumes: `ZLattice.covolume L = √3 * ZLattice.covolume L₂`
  obtain ⟨b₂⟩ := nonempty_zbasis_fin 2 L₂
  have hlift : ∀ i : Fin 2, ∃ v ∈ L, π₂ v = (b₂ i : EuclideanSpace ℝ (Fin 2)) := fun i => (b₂ i).2
  choose v hvL hvπ using hlift
  let bL_vec : Fin 4 → L
    | ⟨0, _⟩ => ⟨a, ha⟩
    | ⟨1, _⟩ => ⟨b, hb⟩
    | ⟨2, _⟩ => ⟨v 0, hvL 0⟩
    | ⟨3, _⟩ => ⟨v 1, hvL 1⟩
  have hbL_li : LinearIndependent ℤ bL_vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_val : c 0 • a + c 1 • b + c 2 • v 0 + c 3 • v 1 = 0 := by
      have h1 := congrArg Subtype.val hc
      simpa [Fin.sum_univ_four, bL_vec, add_assoc] using h1
    have hc_π : c 2 • (b₂ 0 : EuclideanSpace ℝ (Fin 2)) +
        c 3 • (b₂ 1 : EuclideanSpace ℝ (Fin 2)) = 0 := by
      have h1 := congrArg π₂ hc_val
      simp only [map_add, map_zsmul, hπ₂_a, hπ₂_b, hvπ, smul_zero, zero_add, map_zero] at h1
      exact h1
    have hc_sub : ∑ i : Fin 2, (if i = 0 then c 2 else c 3) • b₂ i = 0 := by
      apply Subtype.ext
      simpa [Fin.sum_univ_two] using hc_π
    have hci := Fintype.linearIndependent_iff.mp b₂.linearIndependent _ hc_sub
    have hc2 : c 2 = 0 := by simpa using hci 0
    have hc3 : c 3 = 0 := by simpa using hci 1
    have hc01 : (c 0 : ℝ) • a + (c 1 : ℝ) • b = 0 := by
      have h0 : c 0 • a + c 1 • b = 0 := by simpa [hc2, hc3] using hc_val
      simpa [Int.cast_smul_eq_zsmul ℝ] using h0
    have hsq0 : 2 * (c 0 : ℝ) ^ 2 + 2 * (c 0 : ℝ) * (c 1 : ℝ) + 2 * (c 1 : ℝ) ^ 2 = 0 := by
      rw [← hab_norm_sq, hc01, norm_zero, zero_pow two_ne_zero]
    have hc0R : (c 0 : ℝ) = 0 := by nlinarith [sq_nonneg ((c 0 : ℝ) + (c 1 : ℝ))]
    have hc1R : (c 1 : ℝ) = 0 := by nlinarith [sq_nonneg ((c 0 : ℝ) + (c 1 : ℝ))]
    have hc0 : c 0 = 0 := by exact_mod_cast hc0R
    have hc1 : c 1 = 0 := by exact_mod_cast hc1R
    intro i
    fin_cases i <;> assumption
  have hbL_span : ⊤ ≤ Submodule.span ℤ (Set.range bL_vec) := by
    rintro ⟨x, hx⟩ _
    have hx2 : π₂ x ∈ L₂ := ⟨x, hx, rfl⟩
    let c := b₂.repr ⟨π₂ x, hx2⟩
    have hc_eq : c 0 • (b₂ 0 : EuclideanSpace ℝ (Fin 2)) +
        c 1 • (b₂ 1 : EuclideanSpace ℝ (Fin 2)) = π₂ x := by
      have h := basis_sum_repr_coe b₂ ⟨π₂ x, hx2⟩
      simpa [c, Fin.sum_univ_two] using h
    let y : E4 := x - (c 0 • v 0 + c 1 • v 1)
    have hyL : y ∈ L := L.sub_mem hx (L.add_mem (L.smul_mem _ (hvL 0)) (L.smul_mem _ (hvL 1)))
    have hyπ : π₂ y = 0 := by
      simp [y, map_sub, map_add, map_zsmul, hvπ, hc_eq]
    let s : ℝ := (2 * inner ℝ a y - inner ℝ b y) / 3
    let t : ℝ := (2 * inner ℝ b y - inner ℝ a y) / 3
    have hy_eq : y = s • a + t • b := hproj_formula y hyπ
    let ks : ℤ := round s
    let kt : ℤ := round t
    let z : E4 := y - (ks • a + kt • b)
    have hzL : z ∈ L := L.sub_mem hyL (L.add_mem (L.smul_mem _ ha) (L.smul_mem _ hb))
    have hz_eq : z = (s - (ks : ℝ)) • a + (t - (kt : ℝ)) • b := by
      have h1 : z = s • a + t • b - ((ks : ℝ) • a + (kt : ℝ) • b) := by
        simp [z, hy_eq, Int.cast_smul_eq_zsmul ℝ]
      rw [h1]
      module
    have hz0 : z = 0 := by
      by_contra hzne
      have hge2 : (2 : ℝ) ≤ ‖z‖ ^ 2 := by
        have h1 := hmin z hzL hzne
        have h2 : (Real.sqrt 2) ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [Real.sqrt_nonneg 2, norm_nonneg z]
        rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
      have hα := abs_sub_round s
      have hβ := abs_sub_round t
      have hα_sq : (s - (ks : ℝ)) ^ 2 ≤ 1 / 4 := by
        nlinarith [sq_abs (s - (ks : ℝ)), abs_nonneg (s - (ks : ℝ))]
      have hβ_sq : (t - (kt : ℝ)) ^ 2 ≤ 1 / 4 := by
        nlinarith [sq_abs (t - (kt : ℝ)), abs_nonneg (t - (kt : ℝ))]
      have hmul : (s - (ks : ℝ)) * (t - (kt : ℝ)) ≤ 1 / 4 := by
        nlinarith [sq_nonneg ((s - (ks : ℝ)) - (t - (kt : ℝ)))]
      rw [hz_eq, hab_norm_sq] at hge2
      linarith
    have hy_comb : y = ks • a + kt • b := sub_eq_zero.mp hz0
    have hx_decomp : (⟨x, hx⟩ : L) =
        ks • bL_vec 0 + kt • bL_vec 1 + c 0 • bL_vec 2 + c 1 • bL_vec 3 := by
      apply Subtype.ext
      change x = ((ks • bL_vec 0 + kt • bL_vec 1 + c 0 • bL_vec 2 + c 1 • bL_vec 3 : L) : E4)
      have hxy : x = y + (c 0 • v 0 + c 1 • v 1) := by simp [y]
      rw [hxy, hy_comb]
      simp only [bL_vec, Submodule.coe_add, SetLike.val_smul]
      abel
    rw [hx_decomp]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))
  let bL : Module.Basis (Fin 4) ℤ L := Module.Basis.mk hbL_li hbL_span
  have hcov_rel : ZLattice.covolume L = Real.sqrt 3 * ZLattice.covolume L₂ := by
    rw [covolume_eq_abs_det_orthonormalBasis 4 L bL e, covolume_eq_abs_det_std 2 L₂ b₂]
    let M4 : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j : Fin 4 => inner ℝ (e i) (bL j : E4)
    let M2 : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 => (b₂ j : EuclideanSpace ℝ (Fin 2)) i
    have hM4_00 : M4 0 0 = Real.sqrt 2 := by
      simp only [M4, Matrix.of_apply, bL, Module.Basis.coe_mk, bL_vec, he0_inner, haa]
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp; rw [h2]
    have hM4_10 : M4 1 0 = 0 := by
      simp only [M4, Matrix.of_apply, bL, Module.Basis.coe_mk, bL_vec, he1_inner, haa, hba]
      ring
    have hM4_20 : M4 2 0 = 0 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hπ₂_a
      simpa [M4, bL, bL_vec, π₂, idx2] using this
    have hM4_30 : M4 3 0 = 0 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hπ₂_a
      simpa [M4, bL, bL_vec, π₂, idx2] using this
    have hM4_11 : M4 1 1 = Real.sqrt 6 / 2 := by
      simp only [M4, Matrix.of_apply, bL, Module.Basis.coe_mk, bL_vec, he1_inner, hbb, hab]
      have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      field_simp; nlinarith
    have hM4_21 : M4 2 1 = 0 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hπ₂_b
      simpa [M4, bL, bL_vec, π₂, idx2] using this
    have hM4_31 : M4 3 1 = 0 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hπ₂_b
      simpa [M4, bL, bL_vec, π₂, idx2] using this
    let M3 : Matrix (Fin 3) (Fin 3) ℝ := M4.submatrix Fin.succ Fin.succ
    have hM3_sub : M3.submatrix Fin.succ Fin.succ = M2 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [M3, Matrix.submatrix_apply, M4, M2, Matrix.of_apply, bL, Module.Basis.coe_mk,
          bL_vec]
         first
         | (have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) (hvπ 0); simpa [π₂, idx2] using this)
         | (have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) (hvπ 1); simpa [π₂, idx2] using this)
         | (have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) (hvπ 0); simpa [π₂, idx2] using this)
         | (have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) (hvπ 1); simpa [π₂, idx2] using this))
    have hdet3 : M3.det = (Real.sqrt 6 / 2) * M2.det := by
      rw [Matrix.det_succ_column_zero M3, Fin.sum_univ_three]
      have h0 : M3 0 0 = Real.sqrt 6 / 2 := hM4_11
      have h1 : M3 1 0 = 0 := hM4_21
      have h2 : M3 2 0 = 0 := hM4_31
      simp [h0, h1, h2, hM3_sub]
    have hdet4 : M4.det = Real.sqrt 3 * M2.det := by
      rw [Matrix.det_succ_column_zero M4, Fin.sum_univ_four]
      have h0sub : (M4.submatrix (0 : Fin 4).succAbove Fin.succ).det = M3.det := by rfl
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, Fin.val_two,
        hM4_00, hM4_10, hM4_20, hM4_30, mul_zero, zero_mul, add_zero, h0sub, hdet3]
      have hprod : Real.sqrt 2 * (Real.sqrt 6 / 2) = Real.sqrt 3 := by
        have h1 : Real.sqrt 2 * Real.sqrt 6 = Real.sqrt 12 := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        have h2 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
          have : (12 : ℝ) = 2 ^ 2 * 3 := by norm_num
          rw [this, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      rw [← mul_assoc, hprod]
    change |M4.det| = Real.sqrt 3 * |M2.det|
    rw [hdet4, abs_mul, abs_of_pos hsqrt3_pos]
  -- By 2D Hermite bound, `L₂` has a nonzero vector with squared norm `< 3/2`
  have hex_short : ∃ w ∈ L₂, w ≠ 0 ∧ ‖w‖ ^ 2 < 3 / 2 := by
    by_contra hno
    push Not at hno
    have hmin2 : ∀ w ∈ L₂, w ≠ 0 → Real.sqrt (3 / 2) ≤ ‖w‖ := by
      intro w hw hne
      exact Real.sqrt_le_iff.mpr ⟨norm_nonneg w, hno w hw hne⟩
    have h2 := hG.hermite_dim2 L₂ (Real.sqrt (3 / 2)) (by positivity) hmin2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)] at h2
    have hV : (9 / 4 : ℝ) ≤ Real.sqrt 5 := by
      have hmul := mul_le_mul_of_nonneg_left h2 hsqrt3_pos.le
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have h1 : Real.sqrt 3 * (Real.sqrt 3 / 2 * (3 / 2)) = 9 / 4 := by
        calc Real.sqrt 3 * (Real.sqrt 3 / 2 * (3 / 2))
            = (Real.sqrt 3 * Real.sqrt 3) * (3 / 4) := by ring
          _ = 9 / 4 := by rw [hsq3]; norm_num
      linarith
    have hVsq : (9 / 4 : ℝ) ^ 2 ≤ (Real.sqrt 5) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hV 2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hVsq
    norm_num at hVsq
  obtain ⟨w, ⟨c0, hc0, rfl⟩, hwne, hwlt⟩ := hex_short
  change π₂ c0 ≠ 0 at hwne
  change ‖π₂ c0‖ ^ 2 < 3 / 2 at hwlt
  refine ⟨c0, hc0, ?_, ?_⟩
  · rw [← hπ₂_sq c0]
    exact sq_pos_of_pos (norm_pos_iff.mpr hwne)
  · rw [← hπ₂_sq c0]
    exact hwlt

private theorem exists_D3_triple
    (hG : InputG)
    (L : Submodule ℤ E4) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : HasIntegralSqNorms L)
    (hmin : ∀ v ∈ L, v ≠ 0 → Real.sqrt 2 ≤ ‖v‖)
    (hcov : ZLattice.covolume L ≤ Real.sqrt 5)
    {a b : E4} (ha : a ∈ L) (hb : b ∈ L)
    (ha2 : ‖a‖ ^ 2 = 2) (hb2 : ‖b‖ ^ 2 = 2) (hab : inner ℝ a b = 1) :
    ∃ a' ∈ L, ∃ b' ∈ L, ∃ c' ∈ L,
      ‖a'‖ ^ 2 = 2 ∧ ‖b'‖ ^ 2 = 2 ∧ ‖c'‖ ^ 2 = 2 ∧
      inner ℝ a' b' = 1 ∧ inner ℝ a' c' = 1 ∧ inner ℝ b' c' = 1 := by
  have hba : inner ℝ b a = 1 := by rw [real_inner_comm]; exact hab
  have haa : inner ℝ a a = 2 := by rw [real_inner_self_eq_norm_sq, ha2]
  have hbb : inner ℝ b b = 2 := by rw [real_inner_self_eq_norm_sq, hb2]
  obtain ⟨c0, hc0, hperp_pos, hperp_lt⟩ :=
    exists_short_A2_proj hG L hint hmin hcov ha hb ha2 hb2 hab
  -- Reduce `c0` modulo `ℤa + ℤb` so its parallel component has squared norm `≤ 2/3`
  let s0 : ℝ := (2 * inner ℝ a c0 - inner ℝ b c0) / 3
  let t0 : ℝ := (2 * inner ℝ b c0 - inner ℝ a c0) / 3
  obtain ⟨m, n, hmn⟩ := exists_A2_shift_le_two_thirds s0 t0
  let c : E4 := c0 - (m • a + n • b)
  have hcL : c ∈ L := L.sub_mem hc0 (L.add_mem (L.smul_mem _ ha) (L.smul_mem _ hb))
  have hac : inner ℝ a c = 2 * (s0 - (m : ℝ)) + (t0 - (n : ℝ)) := by
    have h1 : inner ℝ a c = inner ℝ a c0 - (m : ℝ) * inner ℝ a a - (n : ℝ) * inner ℝ a b := by
      rw [show c = c0 - (m • a + n • b) from rfl, inner_sub_right, inner_add_right,
        inner_zsmul_right, inner_zsmul_right]
      ring
    rw [h1, haa, hab]
    simp only [s0, t0]
    ring
  have hbc : inner ℝ b c = (s0 - (m : ℝ)) + 2 * (t0 - (n : ℝ)) := by
    have h1 : inner ℝ b c = inner ℝ b c0 - (m : ℝ) * inner ℝ b a - (n : ℝ) * inner ℝ b b := by
      rw [show c = c0 - (m • a + n • b) from rfl, inner_sub_right, inner_add_right,
        inner_zsmul_right, inner_zsmul_right]
      ring
    rw [h1, hba, hbb]
    simp only [s0, t0]
    ring
  have hc_norm_eq : ‖c‖ ^ 2 =
      ‖c0‖ ^ 2 - 2 * (m : ℝ) * inner ℝ a c0 - 2 * (n : ℝ) * inner ℝ b c0 +
        2 * (m : ℝ) ^ 2 + 2 * (m : ℝ) * (n : ℝ) + 2 * (n : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, show c = c0 - (m • a + n • b) from rfl]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_self_eq_norm_sq, ← Int.cast_smul_eq_zsmul ℝ,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      haa, hbb, hab, hba, real_inner_comm c0 a, real_inner_comm c0 b]
    ring
  have hperp_inv :
      ‖c‖ ^ 2 - (2 / 3 : ℝ) * (inner ℝ a c ^ 2 - inner ℝ a c * inner ℝ b c + inner ℝ b c ^ 2) =
      ‖c0‖ ^ 2 - (2 / 3 : ℝ) * (inner ℝ a c0 ^ 2 - inner ℝ a c0 * inner ℝ b c0 + inner ℝ b c0 ^ 2) := by
    rw [hc_norm_eq, hac, hbc]
    simp only [s0, t0]
    ring
  have hcne : c ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero, inner_zero_right, inner_zero_right] at hperp_inv
    linarith
  have hpar_eq :
      (2 / 3 : ℝ) * (inner ℝ a c ^ 2 - inner ℝ a c * inner ℝ b c + inner ℝ b c ^ 2) =
        2 * (s0 - (m : ℝ)) ^ 2 + 2 * (s0 - (m : ℝ)) * (t0 - (n : ℝ)) + 2 * (t0 - (n : ℝ)) ^ 2 := by
    rw [hac, hbc]
    ring
  have hc_sq_lt : ‖c‖ ^ 2 < 3 := by
    linarith
  have hc_sq_eq : ‖c‖ ^ 2 = 2 := by
    obtain ⟨nc, hnc⟩ := hint c hcL
    have hge2 : (2 : ℝ) ≤ ‖c‖ ^ 2 := by
      have h1 := hmin c hcL hcne
      have h2 : (Real.sqrt 2) ^ 2 ≤ ‖c‖ ^ 2 := by nlinarith [Real.sqrt_nonneg 2, norm_nonneg c]
      rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
    have hnc2 : (2 : ℤ) ≤ nc := by
      have : (2 : ℝ) ≤ (nc : ℝ) := by linarith
      exact_mod_cast this
    have hnc3 : nc < 3 := by
      have : (nc : ℝ) < 3 := by linarith
      exact_mod_cast this
    have hnceq : nc = 2 := by omega
    rw [hnc, hnceq]
    norm_num
  -- Force `U² - U*W + W² = 4` where `U = 2⟪a, c⟫, W = 2⟪b, c⟫ ∈ ℤ`
  obtain ⟨U, hU⟩ := two_inner_int_of_hasIntegralSqNorms hint ha hcL
  obtain ⟨W, hW⟩ := two_inner_int_of_hasIntegralSqNorms hint hb hcL
  have hUW_id : (U : ℝ) ^ 2 - (U : ℝ) * (W : ℝ) + (W : ℝ) ^ 2 =
      4 * (inner ℝ a c ^ 2 - inner ℝ a c * inner ℝ b c + inner ℝ b c ^ 2) := by
    rw [← hU, ← hW]; ring
  have hUW_gt : (3 : ℝ) < (U : ℝ) ^ 2 - (U : ℝ) * (W : ℝ) + (W : ℝ) ^ 2 := by
    linarith
  have hUW_le : (U : ℝ) ^ 2 - (U : ℝ) * (W : ℝ) + (W : ℝ) ^ 2 ≤ 4 := by
    linarith
  have hUW_int_gt : 3 < U ^ 2 - U * W + W ^ 2 := by
    have : (3 : ℝ) < ((U ^ 2 - U * W + W ^ 2 : ℤ) : ℝ) := by push_cast; exact hUW_gt
    exact_mod_cast this
  have hUW_int_le : U ^ 2 - U * W + W ^ 2 ≤ 4 := by
    have : ((U ^ 2 - U * W + W ^ 2 : ℤ) : ℝ) ≤ 4 := by push_cast; exact hUW_le
    exact_mod_cast this
  have hUW_eq : U ^ 2 - U * W + W ^ 2 = 4 := by omega
  rcases int_A2_norm_four_cases hUW_eq with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨a, ha, b, hb, c, hcL, ha2, hb2, hc_sq_eq, hab, ?_, ?_⟩
    · push_cast at hU; linarith
    · push_cast at hW; linarith
  · refine ⟨a, ha, b, hb, -c, L.neg_mem hcL, ha2, hb2, by simp [hc_sq_eq], hab, ?_, ?_⟩
    · rw [inner_neg_right]; push_cast at hU; linarith
    · rw [inner_neg_right]; push_cast at hW; linarith
  · refine ⟨a, ha, a - b, L.sub_mem ha hb, c, hcL, ha2, ?_, hc_sq_eq, ?_, ?_, ?_⟩
    · rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, haa, hbb, hab, hba]; ring
    · rw [inner_sub_right, haa, hab]; ring
    · push_cast at hU; linarith
    · rw [inner_sub_left]; push_cast at hU hW; linarith
  · refine ⟨a, ha, a - b, L.sub_mem ha hb, -c, L.neg_mem hcL, ha2, ?_, by simp [hc_sq_eq], ?_, ?_, ?_⟩
    · rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, haa, hbb, hab, hba]; ring
    · rw [inner_sub_right, haa, hab]; ring
    · rw [inner_neg_right]; push_cast at hU; linarith
    · rw [inner_neg_right, inner_sub_left]; push_cast at hU hW; linarith
  · refine ⟨b, hb, b - a, L.sub_mem hb ha, c, hcL, hb2, ?_, hc_sq_eq, ?_, ?_, ?_⟩
    · rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, haa, hbb, hab, hba]; ring
    · rw [inner_sub_right, hbb, hba]; ring
    · push_cast at hW; linarith
    · rw [inner_sub_left]; push_cast at hU hW; linarith
  · refine ⟨b, hb, b - a, L.sub_mem hb ha, -c, L.neg_mem hcL, hb2, ?_, by simp [hc_sq_eq], ?_, ?_, ?_⟩
    · rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, haa, hbb, hab, hba]; ring
    · rw [inner_sub_right, hbb, hba]; ring
    · rw [inner_neg_right]; push_cast at hW; linarith
    · rw [inner_neg_right, inner_sub_left]; push_cast at hU hW; linarith

/-! ## Step 6: Reduction Modulo `D₃`, Fourth Generator, and `D₄`/`A₄` Classification -/

private theorem int_triple_same_parity_cases {q0 q1 q2 : ℤ}
    (h0 : -2 ≤ q0 ∧ q0 ≤ 2) (h1 : -2 ≤ q1 ∧ q1 ≤ 2) (h2 : -2 ≤ q2 ∧ q2 ≤ 2)
    (hn0 : ¬(q0 = 2 ∨ q0 = -2)) (hn1 : ¬(q1 = 2 ∨ q1 = -2)) (hn2 : ¬(q2 = 2 ∨ q2 = -2))
    (hp01 : Even (q0 - q1)) (hp02 : Even (q0 - q2)) :
    (q0 = 0 ∧ q1 = 0 ∧ q2 = 0) ∨
    ((q0 = 1 ∨ q0 = -1) ∧ (q1 = 1 ∨ q1 = -1) ∧ (q2 = 1 ∨ q2 = -1)) := by
  rcases hp01 with ⟨d1, hd1⟩
  rcases hp02 with ⟨d2, hd2⟩
  omega

private theorem half_box_sq_sum {a b c : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) (hc : |c| ≤ 1 / 2) :
    a ^ 2 + b ^ 2 + c ^ 2 ≤ 3 / 4 ∧
      (a ^ 2 + b ^ 2 + c ^ 2 = 3 / 4 → |a| = 1 / 2 ∧ |b| = 1 / 2 ∧ |c| = 1 / 2) := by
  have ha2 : a ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs a, abs_nonneg a]
  have hb2 : b ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs b, abs_nonneg b]
  have hc2 : c ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs c, abs_nonneg c]
  refine ⟨by linarith, fun heq => ?_⟩
  have haeq : a ^ 2 = 1 / 4 := by linarith
  have hbeq : b ^ 2 = 1 / 4 := by linarith
  have hceq : c ^ 2 = 1 / 4 := by linarith
  exact ⟨by nlinarith [abs_nonneg a, sq_abs a],
    by nlinarith [abs_nonneg b, sq_abs b],
    by nlinarith [abs_nonneg c, sq_abs c]⟩

private theorem reduce_mod_D3_coords (z0 z1 z2 : ℝ)
    (h01 : ∃ p : ℤ, 2 * (z0 + z1) = (p : ℝ))
    (h02 : ∃ p : ℤ, 2 * (z0 + z2) = (p : ℝ))
    (h12 : ∃ p : ℤ, 2 * (z1 + z2) = (p : ℝ)) :
    ∃ k0 k1 k2 : ℤ, Even (k0 + k1 + k2) ∧
      let r0 := z0 - (k0 : ℝ)
      let r1 := z1 - (k1 : ℝ)
      let r2 := z2 - (k2 : ℝ)
      (r0 ^ 2 + r1 ^ 2 + r2 ^ 2 = 1) ∨
      (r0 ^ 2 + r1 ^ 2 + r2 ^ 2 ≤ 3 / 4 ∧
        (r0 ^ 2 + r1 ^ 2 + r2 ^ 2 = 3 / 4 → |r0| = 1 / 2 ∧ |r1| = 1 / 2 ∧ |r2| = 1 / 2)) := by
  obtain ⟨p01, hp01⟩ := h01
  obtain ⟨p02, hp02⟩ := h02
  obtain ⟨p12, hp12⟩ := h12
  let k0 : ℤ := round z0
  let k1 : ℤ := round z1
  let k2 : ℤ := round z2
  let r0 : ℝ := z0 - (k0 : ℝ)
  let r1 : ℝ := z1 - (k1 : ℝ)
  let r2 : ℝ := z2 - (k2 : ℝ)
  have hr0 : |r0| ≤ 1 / 2 := abs_sub_round z0
  have hr1 : |r1| ≤ 1 / 2 := abs_sub_round z1
  have hr2 : |r2| ≤ 1 / 2 := abs_sub_round z2
  by_cases heven : Even (k0 + k1 + k2)
  · exact ⟨k0, k1, k2, heven, Or.inr (half_box_sq_sum hr0 hr1 hr2)⟩
  · have hodd : Odd (k0 + k1 + k2) := Int.not_even_iff_odd.mp heven
    let q0 : ℤ := p01 + p02 - p12 - 4 * k0
    let q1 : ℤ := p01 - p02 + p12 - 4 * k1
    let q2 : ℤ := -p01 + p02 + p12 - 4 * k2
    have hq0 : 4 * r0 = (q0 : ℝ) := by simp only [r0, q0]; push_cast; linarith
    have hq1 : 4 * r1 = (q1 : ℝ) := by simp only [r1, q1]; push_cast; linarith
    have hq2 : 4 * r2 = (q2 : ℝ) := by simp only [r2, q2]; push_cast; linarith
    have hq0_bd : -2 ≤ q0 ∧ q0 ≤ 2 := by
      have h1 : (-2 : ℝ) ≤ (q0 : ℝ) := by linarith [neg_abs_le r0]
      have h2 : (q0 : ℝ) ≤ 2 := by linarith [le_abs_self r0]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hq1_bd : -2 ≤ q1 ∧ q1 ≤ 2 := by
      have h1 : (-2 : ℝ) ≤ (q1 : ℝ) := by linarith [neg_abs_le r1]
      have h2 : (q1 : ℝ) ≤ 2 := by linarith [le_abs_self r1]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hq2_bd : -2 ≤ q2 ∧ q2 ≤ 2 := by
      have h1 : (-2 : ℝ) ≤ (q2 : ℝ) := by linarith [neg_abs_le r2]
      have h2 : (q2 : ℝ) ≤ 2 := by linarith [le_abs_self r2]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hpar01 : Even (q0 - q1) := ⟨p02 - p12 - 2 * k0 + 2 * k1, by simp only [q0, q1]; ring⟩
    have hpar02 : Even (q0 - q2) := ⟨p01 - p12 - 2 * k0 + 2 * k2, by simp only [q0, q2]; ring⟩
    obtain ⟨m, hm⟩ := hodd
    have hshift0 : ∀ d : ℤ, d = 1 ∨ d = -1 → Even ((k0 + d) + k1 + k2) := by
      rintro d (rfl | rfl)
      · exact ⟨m + 1, by omega⟩
      · exact ⟨m, by omega⟩
    have hshift1 : ∀ d : ℤ, d = 1 ∨ d = -1 → Even (k0 + (k1 + d) + k2) := by
      rintro d (rfl | rfl)
      · exact ⟨m + 1, by omega⟩
      · exact ⟨m, by omega⟩
    have hshift2 : ∀ d : ℤ, d = 1 ∨ d = -1 → Even (k0 + k1 + (k2 + d)) := by
      rintro d (rfl | rfl)
      · exact ⟨m + 1, by omega⟩
      · exact ⟨m, by omega⟩
    by_cases hq0_half : q0 = 2 ∨ q0 = -2
    · rcases hq0_half with h2 | h2
      · refine ⟨k0 + 1, k1, k2, hshift0 1 (Or.inl rfl), Or.inr (half_box_sq_sum ?_ hr1 hr2)⟩
        have : z0 - ((k0 + 1 : ℤ) : ℝ) = -1 / 2 := by push_cast; rw [h2] at hq0; norm_num at hq0; linarith
        rw [this]; norm_num
      · refine ⟨k0 - 1, k1, k2, hshift0 (-1) (Or.inr rfl), Or.inr (half_box_sq_sum ?_ hr1 hr2)⟩
        have : z0 - ((k0 - 1 : ℤ) : ℝ) = 1 / 2 := by push_cast; rw [h2] at hq0; norm_num at hq0; linarith
        rw [this]; norm_num
    · by_cases hq1_half : q1 = 2 ∨ q1 = -2
      · rcases hq1_half with h2 | h2
        · refine ⟨k0, k1 + 1, k2, hshift1 1 (Or.inl rfl), Or.inr (half_box_sq_sum hr0 ?_ hr2)⟩
          have : z1 - ((k1 + 1 : ℤ) : ℝ) = -1 / 2 := by push_cast; rw [h2] at hq1; norm_num at hq1; linarith
          rw [this]; norm_num
        · refine ⟨k0, k1 - 1, k2, hshift1 (-1) (Or.inr rfl), Or.inr (half_box_sq_sum hr0 ?_ hr2)⟩
          have : z1 - ((k1 - 1 : ℤ) : ℝ) = 1 / 2 := by push_cast; rw [h2] at hq1; norm_num at hq1; linarith
          rw [this]; norm_num
      · by_cases hq2_half : q2 = 2 ∨ q2 = -2
        · rcases hq2_half with h2 | h2
          · refine ⟨k0, k1, k2 + 1, hshift2 1 (Or.inl rfl), Or.inr (half_box_sq_sum hr0 hr1 ?_)⟩
            have : z2 - ((k2 + 1 : ℤ) : ℝ) = -1 / 2 := by push_cast; rw [h2] at hq2; norm_num at hq2; linarith
            rw [this]; norm_num
          · refine ⟨k0, k1, k2 - 1, hshift2 (-1) (Or.inr rfl), Or.inr (half_box_sq_sum hr0 hr1 ?_)⟩
            have : z2 - ((k2 - 1 : ℤ) : ℝ) = 1 / 2 := by push_cast; rw [h2] at hq2; norm_num at hq2; linarith
            rw [this]; norm_num
        · rcases int_triple_same_parity_cases hq0_bd hq1_bd hq2_bd hq0_half hq1_half hq2_half
            hpar01 hpar02 with ⟨hq00, hq10, hq20⟩ | ⟨hq01, hq11, hq21⟩
          · refine ⟨k0 + 1, k1, k2, hshift0 1 (Or.inl rfl), Or.inl ?_⟩
            have h0 : z0 - ((k0 + 1 : ℤ) : ℝ) = -1 := by push_cast; rw [hq00] at hq0; norm_num at hq0; linarith
            have h1 : z1 - (k1 : ℝ) = 0 := by rw [hq10] at hq1; norm_num at hq1; linarith
            have h2 : z2 - (k2 : ℝ) = 0 := by rw [hq20] at hq2; norm_num at hq2; linarith
            rw [h0, h1, h2]
            norm_num
          · have hsq1 : r1 ^ 2 = 1 / 16 := by
              rcases hq11 with h | h <;> (rw [h] at hq1; push_cast at hq1; nlinarith)
            have hsq2 : r2 ^ 2 = 1 / 16 := by
              rcases hq21 with h | h <;> (rw [h] at hq2; push_cast at hq2; nlinarith)
            rcases hq01 with h | h
            · refine ⟨k0 + 1, k1, k2, hshift0 1 (Or.inl rfl), Or.inr ?_⟩
              have h0 : z0 - ((k0 + 1 : ℤ) : ℝ) = -3 / 4 := by
                push_cast; rw [h] at hq0; norm_num at hq0; linarith
              have hsum : (z0 - ((k0 + 1 : ℤ) : ℝ)) ^ 2 + r1 ^ 2 + r2 ^ 2 = 11 / 16 := by
                rw [h0, hsq1, hsq2]; norm_num
              exact ⟨by linarith, fun heq => by linarith⟩
            · refine ⟨k0 - 1, k1, k2, hshift0 (-1) (Or.inr rfl), Or.inr ?_⟩
              have h0 : z0 - ((k0 - 1 : ℤ) : ℝ) = 3 / 4 := by
                push_cast; rw [h] at hq0; norm_num at hq0; linarith
              have hsum : (z0 - ((k0 - 1 : ℤ) : ℝ)) ^ 2 + r1 ^ 2 + r2 ^ 2 = 11 / 16 := by
                rw [h0, hsq1, hsq2]; norm_num
              exact ⟨by linarith, fun heq => by linarith⟩

private theorem exists_D3_orthonormalBasis {a b c : E4}
    (ha2 : ‖a‖ ^ 2 = 2) (hb2 : ‖b‖ ^ 2 = 2) (hc2 : ‖c‖ ^ 2 = 2)
    (hab : inner ℝ a b = 1) (hac : inner ℝ a c = 1) (hbc : inner ℝ b c = 1) :
    ∃ e : OrthonormalBasis (Fin 4) ℝ E4,
      a = e 0 + e 1 ∧ b = e 0 + e 2 ∧ c = e 1 + e 2 := by
  have haa : inner ℝ a a = 2 := by rw [real_inner_self_eq_norm_sq, ha2]
  have hbb : inner ℝ b b = 2 := by rw [real_inner_self_eq_norm_sq, hb2]
  have hcc : inner ℝ c c = 2 := by rw [real_inner_self_eq_norm_sq, hc2]
  have hba : inner ℝ b a = 1 := by rw [real_inner_comm]; exact hab
  have hca : inner ℝ c a = 1 := by rw [real_inner_comm]; exact hac
  have hcb : inner ℝ c b = 1 := by rw [real_inner_comm]; exact hbc
  let f0 : E4 := (1 / 2 : ℝ) • (a + b - c)
  let f1 : E4 := (1 / 2 : ℝ) • (a - b + c)
  let f2 : E4 := (1 / 2 : ℝ) • (-a + b + c)
  have hf00 : inner ℝ f0 f0 = 1 := by
    simp only [f0, inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right, haa, hbb, hcc, hab, hba, hac, hca, hbc, hcb]
    norm_num
  have hf11 : inner ℝ f1 f1 = 1 := by
    simp only [f1, inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right, haa, hbb, hcc, hab, hba, hac, hca, hbc, hcb]
    norm_num
  have hf22 : inner ℝ f2 f2 = 1 := by
    simp only [f2, inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_add_left,
      inner_add_right, inner_neg_left, inner_neg_right, haa, hbb, hcc, hab, hba, hac, hca, hbc, hcb]
    norm_num
  have hf01 : inner ℝ f0 f1 = 0 := by
    simp only [f0, f1, inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right, haa, hbb, hcc, hab, hba, hac, hca, hbc, hcb]
    norm_num
  have hf02 : inner ℝ f0 f2 = 0 := by
    simp only [f0, f2, inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_add_left,
      inner_add_right, inner_sub_left, inner_neg_right, haa, hbb, hcc, hab, hba, hac, hca, hbc, hcb]
    norm_num
  have hf12 : inner ℝ f1 f2 = 0 := by
    simp only [f1, f2, inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_add_left,
      inner_add_right, inner_sub_left, inner_neg_right, haa, hbb, hcc, hab, hba, hac, hca, hbc, hcb]
    norm_num
  let fvec : Fin 4 → E4
    | ⟨0, _⟩ => f0
    | ⟨1, _⟩ => f1
    | ⟨2, _⟩ => f2
    | ⟨3, _⟩ => 0
  have hf_orth : Orthonormal ℝ (({(0 : Fin 4), 1, 2} : Set (Fin 4)).domRestrict fvec) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · simp only [Set.domRestrict_apply, fvec, ↓reduceIte, hf00]
    · simp only [Set.domRestrict_apply, fvec, ↓reduceIte, Fin.reduceEq, Subtype.mk.injEq, hf01]
    · simp only [Set.domRestrict_apply, fvec, ↓reduceIte, Fin.reduceEq, Subtype.mk.injEq, hf02]
    · simp only [Set.domRestrict_apply, fvec, ↓reduceIte, Fin.reduceEq, Subtype.mk.injEq]
      rw [real_inner_comm, hf01]
    · simp only [Set.domRestrict_apply, fvec, ↓reduceIte, hf11]
    · simp only [Set.domRestrict_apply, fvec, ↓reduceIte, Fin.reduceEq, Subtype.mk.injEq, hf12]
    · simp only [Set.domRestrict_apply, fvec, ↓reduceIte, Fin.reduceEq, Subtype.mk.injEq]
      rw [real_inner_comm, hf02]
    · simp only [Set.domRestrict_apply, fvec, ↓reduceIte, Fin.reduceEq, Subtype.mk.injEq]
      rw [real_inner_comm, hf12]
    · simp only [Set.domRestrict_apply, fvec, ↓reduceIte, hf22]
  obtain ⟨e, he⟩ := hf_orth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have he0 : e 0 = f0 := by simpa [fvec] using he 0 (by simp)
  have he1 : e 1 = f1 := by simpa [fvec] using he 1 (by simp)
  have he2 : e 2 = f2 := by simpa [fvec] using he 2 (by simp)
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [he0, he1]; simp only [f0, f1]; module
  · rw [he0, he2]; simp only [f0, f2]; module
  · rw [he1, he2]; simp only [f1, f2]; module

private theorem isIsometricCopyOfA4_of_gram_basis
    (L : Submodule ℤ E4) [DiscreteTopology L] [IsZLattice ℝ L]
    (bA4 : Module.Basis (Fin 4) ℤ L)
    (hGram : ∀ i j : Fin 4, inner ℝ (bA4 i : E4) (bA4 j : E4) = if i = j then 2 else 1) :
    IsIsometricCopyOfA4 L := by
  let bR : Module.Basis (Fin 4) ℝ E4 := bA4.ofZLatticeBasis ℝ L
  have hbR_apply : ∀ i : Fin 4, bR i = (bA4 i : E4) := fun i =>
    bA4.ofZLatticeBasis_apply ℝ L i
  let w : Fin 4 → E5 := fun i =>
    EuclideanSpace.single (0 : Fin 5) (1 : ℝ) - EuclideanSpace.single i.succ (1 : ℝ)
  have hw0 : ∀ i : Fin 4, w i 0 = 1 := fun i => by simp [w]
  have hw_succ : ∀ i k : Fin 4, w i k.succ = if k = i then -1 else 0 := fun i k => by
    by_cases hki : k = i
    · subst hki; simp [w]
    · have hne : k.succ ≠ i.succ := fun h => hki (Fin.succ_injective _ h)
      simp [w, hne, hki]
  have hw_Gram : ∀ i j : Fin 4, inner ℝ (w i) (w j) = if i = j then 2 else 1 := by
    intro i j
    rw [PiLp.inner_apply, Fin.sum_univ_succ]
    have h0 : inner ℝ (w i 0) (w j 0) = 1 := by simp [hw0]
    have htail : ∑ k : Fin 4, inner ℝ (w i k.succ) (w j k.succ) = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · simp [hw_succ]
        · intro k _ hki
          simp [hw_succ, hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hki : k = i
        · subst hki; simp [hw_succ, hij]
        · simp [hw_succ, hki]
    rw [h0, htail]
    split_ifs <;> norm_num
  let g : E4 →ₗ[ℝ] E5 := bR.constr ℝ w
  have hg_basis : ∀ i : Fin 4, g (bA4 i : E4) = w i := fun i => by
    rw [← hbR_apply i]
    exact Module.Basis.constr_basis bR ℝ w i
  have hg_norm : ∀ x : E4, ‖g x‖ = ‖x‖ := by
    intro x
    have hsq : ‖g x‖ ^ 2 = ‖x‖ ^ 2 := by
      let c := bR.repr x
      have hx : x = ∑ i : Fin 4, c i • (bA4 i : E4) := by
        conv_lhs => rw [← bR.sum_repr x]
        refine Finset.sum_congr rfl fun i _ => by rw [hbR_apply]
      have hgx : g x = ∑ i : Fin 4, c i • w i := by
        conv_lhs => rw [hx]
        simp [map_sum, map_smul, hg_basis]
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hgx, hx]
      simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        hGram, hw_Gram]
    nlinarith [norm_nonneg (g x), norm_nonneg x]
  let f : E4 →ₗᵢ[ℝ] E5 := { toLinearMap := g, norm_map' := hg_norm }
  have hsum_apply : ∀ (u : Fin 4 → E5) (j : Fin 5), (∑ i : Fin 4, u i) j = ∑ i : Fin 4, u i j :=
    fun u j => by simp [Finset.sum_apply]
  refine ⟨f, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hxL, rfl⟩
    let coeff := bA4.repr ⟨x, hxL⟩
    have hx : x = ∑ i : Fin 4, (coeff i : ℝ) • (bA4 i : E4) := by
      have h := basis_sum_repr_coe bA4 ⟨x, hxL⟩
      simpa [coeff, Int.cast_smul_eq_zsmul ℝ] using h.symm
    have hfx : f x = ∑ i : Fin 4, (coeff i : ℝ) • w i := by
      change g x = _
      rw [hx]
      simp [map_sum, map_smul, hg_basis]
    have hcoord0 : (∑ i : Fin 4, (coeff i : ℝ) • w i) 0 = ∑ i : Fin 4, (coeff i : ℝ) := by
      rw [hsum_apply]
      simp [hw0]
    have hcoord_succ : ∀ k : Fin 4, (∑ i : Fin 4, (coeff i : ℝ) • w i) k.succ = -(coeff k : ℝ) := by
      intro k
      rw [hsum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, hw_succ]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        have hne : k ≠ i := hik.symm
        simp [hne]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hfx]
    constructor
    · intro j
      cases j using Fin.cases with
      | zero =>
        refine ⟨∑ i : Fin 4, coeff i, ?_⟩
        rw [hcoord0]
        push_cast
        rfl
      | succ k =>
        refine ⟨-coeff k, ?_⟩
        rw [hcoord_succ k]
        push_cast
        rfl
    · rw [Fin.sum_univ_succ, hcoord0]
      simp [hcoord_succ]
  · intro hy
    choose m hm using hy.1
    have hsum : (∑ j : Fin 5, m j) = 0 := by
      have h1 : (∑ j : Fin 5, (m j : ℝ)) = 0 := by simpa [hm] using hy.2
      exact_mod_cast h1
    let x : E4 := ∑ i : Fin 4, (-m i.succ) • (bA4 i : E4)
    have hxL : x ∈ L := L.sum_mem fun i _ => L.smul_mem _ (bA4 i).2
    refine ⟨x, hxL, ?_⟩
    have hfx : f x = ∑ i : Fin 4, (-(m i.succ : ℝ)) • w i := by
      change g x = _
      simp only [x, ← Int.cast_smul_eq_zsmul ℝ, map_sum, map_smul, hg_basis, Int.cast_neg]
    rw [hfx]
    ext j
    cases j using Fin.cases with
    | zero =>
      rw [hsum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, hw0, mul_one, hm 0]
      rw [Fin.sum_univ_succ] at hsum
      have hm0 : (m 0 : ℝ) = -∑ i : Fin 4, (m i.succ : ℝ) := by
        have : (m 0 : ℝ) + ∑ i : Fin 4, (m i.succ : ℝ) = 0 := by exact_mod_cast hsum
        linarith
      simp [hm0]
    | succ k =>
      rw [hsum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, hw_succ, hm k.succ]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        have hne : k ≠ i := hik.symm
        simp [hne]
      · intro hk; exact absurd (Finset.mem_univ k) hk

private theorem isIsometricCopyOfA4_of_half_shift
    (L : Submodule ℤ E4) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : OrthonormalBasis (Fin 4) ℝ E4)
    {a b c d : E4} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hd : d ∈ L)
    (ha_e : a = e 0 + e 1) (hb_e : b = e 0 + e 2) (hc_e : c = e 1 + e 2)
    (hspan : ∀ x ∈ L, ∃ l0 l1 l2 l3 : ℤ, x = l0 • a + l1 • b + l2 • c + l3 • d)
    (hz0 : |inner ℝ (e 0) d| = 1 / 2)
    (hz1 : |inner ℝ (e 1) d| = 1 / 2)
    (hz2 : |inner ℝ (e 2) d| = 1 / 2)
    (hh_sq : inner ℝ (e 3) d ^ 2 = 5 / 4) :
    IsIsometricCopyOfA4 L := by
  let z0 : ℝ := inner ℝ (e 0) d
  let z1 : ℝ := inner ℝ (e 1) d
  let z2 : ℝ := inner ℝ (e 2) d
  let s0 : ℤ := if 0 ≤ z0 then 1 else -1
  let s1 : ℤ := if 0 ≤ z1 then 1 else -1
  let s2 : ℤ := if 0 ≤ z2 then 1 else -1
  have hs0_sq : (s0 : ℝ) * (s0 : ℝ) = 1 := by by_cases h0 : 0 ≤ z0 <;> simp [s0, h0]
  have hs1_sq : (s1 : ℝ) * (s1 : ℝ) = 1 := by by_cases h1 : 0 ≤ z1 <;> simp [s1, h1]
  have hs2_sq : (s2 : ℝ) * (s2 : ℝ) = 1 := by by_cases h2 : 0 ≤ z2 <;> simp [s2, h2]
  have hs0_z : (s0 : ℝ) * z0 = 1 / 2 := by
    by_cases h0 : 0 ≤ z0
    · simp only [s0, h0, ↓reduceIte, Int.cast_one, one_mul]; rwa [abs_of_nonneg h0] at hz0
    · simp only [s0, h0, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      rw [abs_of_neg (lt_of_not_ge h0)] at hz0; exact hz0
  have hs1_z : (s1 : ℝ) * z1 = 1 / 2 := by
    by_cases h1 : 0 ≤ z1
    · simp only [s1, h1, ↓reduceIte, Int.cast_one, one_mul]; rwa [abs_of_nonneg h1] at hz1
    · simp only [s1, h1, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      rw [abs_of_neg (lt_of_not_ge h1)] at hz1; exact hz1
  have hs2_z : (s2 : ℝ) * z2 = 1 / 2 := by
    by_cases h2 : 0 ≤ z2
    · simp only [s2, h2, ↓reduceIte, Int.cast_one, one_mul]; rwa [abs_of_nonneg h2] at hz2
    · simp only [s2, h2, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      rw [abs_of_neg (lt_of_not_ge h2)] at hz2; exact hz2
  have hz_eq : z0 ^ 2 + z1 ^ 2 + z2 ^ 2 = 3 / 4 := by
    have h0 : z0 ^ 2 = 1 / 4 := by nlinarith [sq_abs z0]
    have h1 : z1 ^ 2 = 1 / 4 := by nlinarith [sq_abs z1]
    have h2 : z2 ^ 2 = 1 / 4 := by nlinarith [sq_abs z2]
    linarith
  have hD3_comb : ∀ k0 k1 k2 : ℤ, Even (k0 + k1 + k2) →
      ∃ m0 m1 m2 : ℤ,
        (k0 : ℝ) • e 0 + (k1 : ℝ) • e 1 + (k2 : ℝ) • e 2 = m0 • a + m1 • b + m2 • c := by
    rintro k0 k1 k2 ⟨m, hm⟩
    refine ⟨m - k2, m - k1, m - k0, ?_⟩
    rw [ha_e, hb_e, hc_e]
    simp only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_sub]
    have hmR : (k0 : ℝ) + (k1 : ℝ) + (k2 : ℝ) = (m : ℝ) + (m : ℝ) := by exact_mod_cast hm
    have h0 : ((m : ℝ) - (k2 : ℝ)) + ((m : ℝ) - (k1 : ℝ)) = (k0 : ℝ) := by linarith
    have h1 : ((m : ℝ) - (k2 : ℝ)) + ((m : ℝ) - (k0 : ℝ)) = (k1 : ℝ) := by linarith
    have h2 : ((m : ℝ) - (k1 : ℝ)) + ((m : ℝ) - (k0 : ℝ)) = (k2 : ℝ) := by linarith
    rw [← h0, ← h1, ← h2]
    module
  let a' : E4 := (s0 : ℝ) • e 0 + (s1 : ℝ) • e 1
  let b' : E4 := (s0 : ℝ) • e 0 + (s2 : ℝ) • e 2
  let c' : E4 := (s1 : ℝ) • e 1 + (s2 : ℝ) • e 2
  have ha'L : a' ∈ L := by
    have hev : Even (s0 + s1 + 0) := by
      by_cases h0 : 0 ≤ z0 <;> by_cases h1 : 0 ≤ z1 <;>
        (simp only [s0, s1, h0, h1, ↓reduceIte]; decide)
    obtain ⟨p0, p1, p2, hp⟩ := hD3_comb s0 s1 0 hev
    have heq : a' = p0 • a + p1 • b + p2 • c := by simpa [a'] using hp
    rw [heq]
    exact L.add_mem (L.add_mem (L.smul_mem _ ha) (L.smul_mem _ hb)) (L.smul_mem _ hc)
  have hb'L : b' ∈ L := by
    have hev : Even (s0 + 0 + s2) := by
      by_cases h0 : 0 ≤ z0 <;> by_cases h2 : 0 ≤ z2 <;>
        (simp only [s0, s2, h0, h2, ↓reduceIte]; decide)
    obtain ⟨p0, p1, p2, hp⟩ := hD3_comb s0 0 s2 hev
    have heq : b' = p0 • a + p1 • b + p2 • c := by simpa [b'] using hp
    rw [heq]
    exact L.add_mem (L.add_mem (L.smul_mem _ ha) (L.smul_mem _ hb)) (L.smul_mem _ hc)
  have hc'L : c' ∈ L := by
    have hev : Even (0 + s1 + s2) := by
      by_cases h1 : 0 ≤ z1 <;> by_cases h2 : 0 ≤ z2 <;>
        (simp only [s1, s2, h1, h2, ↓reduceIte]; decide)
    obtain ⟨p0, p1, p2, hp⟩ := hD3_comb 0 s1 s2 hev
    have heq : c' = p0 • a + p1 • b + p2 • c := by simpa [c'] using hp
    rw [heq]
    exact L.add_mem (L.add_mem (L.smul_mem _ ha) (L.smul_mem _ hb)) (L.smul_mem _ hc)
  let vL : Fin 4 → L
    | ⟨0, _⟩ => ⟨a', ha'L⟩
    | ⟨1, _⟩ => ⟨b', hb'L⟩
    | ⟨2, _⟩ => ⟨c', hc'L⟩
    | ⟨3, _⟩ => ⟨d, hd⟩
  have hGram : ∀ i j : Fin 4, inner ℝ (vL i : E4) (vL j : E4) = if i = j then 2 else 1 := by
    intro i j
    rw [inner_eq_sum_inner_mul e, Fin.sum_univ_four]
    have ha'_e : ∀ k : Fin 4, inner ℝ (e k) a' =
        match k with | ⟨0, _⟩ => (s0 : ℝ) | ⟨1, _⟩ => (s1 : ℝ) | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 0 := by
      intro k; simp only [a', inner_add_right, inner_smul_right]
      fin_cases k <;> simp [orthonormal_iff_ite.mp e.orthonormal]
    have hb'_e : ∀ k : Fin 4, inner ℝ (e k) b' =
        match k with | ⟨0, _⟩ => (s0 : ℝ) | ⟨1, _⟩ => 0 | ⟨2, _⟩ => (s2 : ℝ) | ⟨3, _⟩ => 0 := by
      intro k; simp only [b', inner_add_right, inner_smul_right]
      fin_cases k <;> simp [orthonormal_iff_ite.mp e.orthonormal]
    have hc'_e : ∀ k : Fin 4, inner ℝ (e k) c' =
        match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => (s1 : ℝ) | ⟨2, _⟩ => (s2 : ℝ) | ⟨3, _⟩ => 0 := by
      intro k; simp only [c', inner_add_right, inner_smul_right]
      fin_cases k <;> simp [orthonormal_iff_ite.mp e.orthonormal]
    have hz0_s : z0 * (s0 : ℝ) = 1 / 2 := by rw [mul_comm]; exact hs0_z
    have hz1_s : z1 * (s1 : ℝ) = 1 / 2 := by rw [mul_comm]; exact hs1_z
    have hz2_s : z2 * (s2 : ℝ) = 1 / 2 := by rw [mul_comm]; exact hs2_z
    fin_cases i <;> fin_cases j <;>
      (simp only [vL, ha'_e, hb'_e, hc'_e, mul_zero, zero_mul, add_zero, zero_add,
        Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte]
       linarith)
  have hvL_li : LinearIndependent ℤ vL := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hcoeff
    have hval : ∑ i : Fin 4, (coeff i : ℝ) • (vL i : E4) = 0 := by
      have h1 := congrArg Subtype.val hcoeff
      simpa [Int.cast_smul_eq_zsmul ℝ] using h1
    have hsq : inner ℝ (∑ i : Fin 4, (coeff i : ℝ) • (vL i : E4))
        (∑ j : Fin 4, (coeff j : ℝ) • (vL j : E4)) = 0 := by
      rw [hval, inner_zero_left]
    simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      hGram] at hsq
    simp only [Fin.sum_univ_four, ↓reduceIte, Fin.reduceEq] at hsq
    have hsum_sq : ((coeff 0 : ℝ) + (coeff 1 : ℝ) + (coeff 2 : ℝ) + (coeff 3 : ℝ)) ^ 2 +
        (coeff 0 : ℝ) ^ 2 + (coeff 1 : ℝ) ^ 2 + (coeff 2 : ℝ) ^ 2 + (coeff 3 : ℝ) ^ 2 = 0 := by
      linarith
    have h0R : (coeff 0 : ℝ) = 0 := by
      have : (coeff 0 : ℝ) ^ 2 = 0 := by
        linarith [sq_nonneg ((coeff 0 : ℝ) + (coeff 1 : ℝ) + (coeff 2 : ℝ) + (coeff 3 : ℝ)),
          sq_nonneg (coeff 0 : ℝ), sq_nonneg (coeff 1 : ℝ), sq_nonneg (coeff 2 : ℝ),
          sq_nonneg (coeff 3 : ℝ)]
      exact sq_eq_zero_iff.mp this
    have h1R : (coeff 1 : ℝ) = 0 := by
      have : (coeff 1 : ℝ) ^ 2 = 0 := by
        linarith [sq_nonneg ((coeff 0 : ℝ) + (coeff 1 : ℝ) + (coeff 2 : ℝ) + (coeff 3 : ℝ)),
          sq_nonneg (coeff 0 : ℝ), sq_nonneg (coeff 1 : ℝ), sq_nonneg (coeff 2 : ℝ),
          sq_nonneg (coeff 3 : ℝ)]
      exact sq_eq_zero_iff.mp this
    have h2R : (coeff 2 : ℝ) = 0 := by
      have : (coeff 2 : ℝ) ^ 2 = 0 := by
        linarith [sq_nonneg ((coeff 0 : ℝ) + (coeff 1 : ℝ) + (coeff 2 : ℝ) + (coeff 3 : ℝ)),
          sq_nonneg (coeff 0 : ℝ), sq_nonneg (coeff 1 : ℝ), sq_nonneg (coeff 2 : ℝ),
          sq_nonneg (coeff 3 : ℝ)]
      exact sq_eq_zero_iff.mp this
    have h3R : (coeff 3 : ℝ) = 0 := by
      have : (coeff 3 : ℝ) ^ 2 = 0 := by
        linarith [sq_nonneg ((coeff 0 : ℝ) + (coeff 1 : ℝ) + (coeff 2 : ℝ) + (coeff 3 : ℝ)),
          sq_nonneg (coeff 0 : ℝ), sq_nonneg (coeff 1 : ℝ), sq_nonneg (coeff 2 : ℝ),
          sq_nonneg (coeff 3 : ℝ)]
      exact sq_eq_zero_iff.mp this
    have h0 : coeff 0 = 0 := by exact_mod_cast h0R
    have h1 : coeff 1 = 0 := by exact_mod_cast h1R
    have h2 : coeff 2 = 0 := by exact_mod_cast h2R
    have h3 : coeff 3 = 0 := by exact_mod_cast h3R
    intro i; fin_cases i <;> assumption
  have hvL_span : ⊤ ≤ Submodule.span ℤ (Set.range vL) := by
    have hD3_in : ∀ k0 k1 k2 : ℤ, Even (k0 + k1 + k2) →
        ∃ p0 p1 p2 : ℤ, (k0 : ℝ) • e 0 + (k1 : ℝ) • e 1 + (k2 : ℝ) • e 2 =
          p0 • a' + p1 • b' + p2 • c' := by
      intro k0 k1 k2 hev
      have hev' : Even (s0 * k0 + s1 * k1 + s2 * k2) := by
        rcases hev with ⟨m, hm⟩
        refine ⟨m + (if 0 ≤ z0 then 0 else -k0) + (if 0 ≤ z1 then 0 else -k1) +
          (if 0 ≤ z2 then 0 else -k2), ?_⟩
        by_cases h0 : 0 ≤ z0 <;> by_cases h1 : 0 ≤ z1 <;> by_cases h2 : 0 ≤ z2 <;>
          (simp only [s0, s1, s2, h0, h1, h2, ↓reduceIte]; omega)
      rcases hev' with ⟨m, hm⟩
      refine ⟨m - s2 * k2, m - s1 * k1, m - s0 * k0, ?_⟩
      simp only [a', b', c', ← Int.cast_smul_eq_zsmul ℝ, Int.cast_sub, Int.cast_mul]
      have hmR : (s0 : ℝ) * (k0 : ℝ) + (s1 : ℝ) * (k1 : ℝ) + (s2 : ℝ) * (k2 : ℝ) =
          (m : ℝ) + (m : ℝ) := by exact_mod_cast hm
      have h0 : ((m : ℝ) - (s2 : ℝ) * (k2 : ℝ) + ((m : ℝ) - (s1 : ℝ) * (k1 : ℝ))) * (s0 : ℝ) =
          (k0 : ℝ) := by
        have hlin : (m : ℝ) - (s2 : ℝ) * (k2 : ℝ) + ((m : ℝ) - (s1 : ℝ) * (k1 : ℝ)) =
            (s0 : ℝ) * (k0 : ℝ) := by linarith
        rw [hlin]
        calc (s0 : ℝ) * (k0 : ℝ) * (s0 : ℝ) = ((s0 : ℝ) * (s0 : ℝ)) * (k0 : ℝ) := by ring
          _ = (k0 : ℝ) := by rw [hs0_sq, one_mul]
      have h1 : ((m : ℝ) - (s2 : ℝ) * (k2 : ℝ) + ((m : ℝ) - (s0 : ℝ) * (k0 : ℝ))) * (s1 : ℝ) =
          (k1 : ℝ) := by
        have hlin : (m : ℝ) - (s2 : ℝ) * (k2 : ℝ) + ((m : ℝ) - (s0 : ℝ) * (k0 : ℝ)) =
            (s1 : ℝ) * (k1 : ℝ) := by linarith
        rw [hlin]
        calc (s1 : ℝ) * (k1 : ℝ) * (s1 : ℝ) = ((s1 : ℝ) * (s1 : ℝ)) * (k1 : ℝ) := by ring
          _ = (k1 : ℝ) := by rw [hs1_sq, one_mul]
      have h2 : ((m : ℝ) - (s1 : ℝ) * (k1 : ℝ) + ((m : ℝ) - (s0 : ℝ) * (k0 : ℝ))) * (s2 : ℝ) =
          (k2 : ℝ) := by
        have hlin : (m : ℝ) - (s1 : ℝ) * (k1 : ℝ) + ((m : ℝ) - (s0 : ℝ) * (k0 : ℝ)) =
            (s2 : ℝ) * (k2 : ℝ) := by linarith
        rw [hlin]
        calc (s2 : ℝ) * (k2 : ℝ) * (s2 : ℝ) = ((s2 : ℝ) * (s2 : ℝ)) * (k2 : ℝ) := by ring
          _ = (k2 : ℝ) := by rw [hs2_sq, one_mul]
      calc (k0 : ℝ) • e 0 + (k1 : ℝ) • e 1 + (k2 : ℝ) • e 2
          = (((m : ℝ) - (s2 : ℝ) * (k2 : ℝ) + ((m : ℝ) - (s1 : ℝ) * (k1 : ℝ))) * (s0 : ℝ)) • e 0 +
            (((m : ℝ) - (s2 : ℝ) * (k2 : ℝ) + ((m : ℝ) - (s0 : ℝ) * (k0 : ℝ))) * (s1 : ℝ)) • e 1 +
            (((m : ℝ) - (s1 : ℝ) * (k1 : ℝ) + ((m : ℝ) - (s0 : ℝ) * (k0 : ℝ))) * (s2 : ℝ)) • e 2 := by
              rw [h0, h1, h2]
        _ = ((m : ℝ) - (s2 : ℝ) * (k2 : ℝ)) • ((s0 : ℝ) • e 0 + (s1 : ℝ) • e 1) +
            ((m : ℝ) - (s1 : ℝ) * (k1 : ℝ)) • ((s0 : ℝ) • e 0 + (s2 : ℝ) • e 2) +
            ((m : ℝ) - (s0 : ℝ) * (k0 : ℝ)) • ((s1 : ℝ) • e 1 + (s2 : ℝ) • e 2) := by
              module
    have hmem_a : (⟨a, ha⟩ : L) ∈ Submodule.span ℤ (Set.range vL) := by
      obtain ⟨p0, p1, p2, hp⟩ := hD3_in 1 1 0 ⟨1, by omega⟩
      have heq : (⟨a, ha⟩ : L) = p0 • vL 0 + p1 • vL 1 + p2 • vL 2 := by
        apply Subtype.ext; simpa [ha_e, vL] using hp
      rw [heq]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
    have hmem_b : (⟨b, hb⟩ : L) ∈ Submodule.span ℤ (Set.range vL) := by
      obtain ⟨p0, p1, p2, hp⟩ := hD3_in 1 0 1 ⟨1, by omega⟩
      have heq : (⟨b, hb⟩ : L) = p0 • vL 0 + p1 • vL 1 + p2 • vL 2 := by
        apply Subtype.ext; simpa [hb_e, vL] using hp
      rw [heq]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
    have hmem_c : (⟨c, hc⟩ : L) ∈ Submodule.span ℤ (Set.range vL) := by
      obtain ⟨p0, p1, p2, hp⟩ := hD3_in 0 1 1 ⟨1, by omega⟩
      have heq : (⟨c, hc⟩ : L) = p0 • vL 0 + p1 • vL 1 + p2 • vL 2 := by
        apply Subtype.ext; simpa [hc_e, vL] using hp
      rw [heq]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
    have hmem_d : (⟨d, hd⟩ : L) ∈ Submodule.span ℤ (Set.range vL) :=
      Submodule.subset_span ⟨3, rfl⟩
    rintro ⟨x, hx⟩ _
    obtain ⟨l0, l1, l2, l3, hx_eq⟩ := hspan x hx
    have hsub : (⟨x, hx⟩ : L) = l0 • ⟨a, ha⟩ + l1 • ⟨b, hb⟩ + l2 • ⟨c, hc⟩ + l3 • ⟨d, hd⟩ :=
      Subtype.ext hx_eq
    rw [hsub]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ hmem_a) (Submodule.smul_mem _ _ hmem_b))
      (Submodule.smul_mem _ _ hmem_c)) (Submodule.smul_mem _ _ hmem_d)
  let bA4 : Module.Basis (Fin 4) ℤ L := Module.Basis.mk hvL_li hvL_span
  exact isIsometricCopyOfA4_of_gram_basis L bA4 (fun i j => by simpa [bA4] using hGram i j)

private theorem exists_min_height_of_D3
    (L : Submodule ℤ E4) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : HasIntegralSqNorms L)
    (e : OrthonormalBasis (Fin 4) ℝ E4)
    {a b c : E4} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (ha_e : a = e 0 + e 1) (hb_e : b = e 0 + e 2) (hc_e : c = e 1 + e 2) :
    ∃ d0 ∈ L, 0 < inner ℝ (e 3) d0 ∧
      ∀ v ∈ L, ∃ k : ℤ, inner ℝ (e 3) v = (k : ℝ) * inner ℝ (e 3) d0 := by
  have hinner_ab : ∀ v : E4, inner ℝ (e 0) v + inner ℝ (e 1) v = inner ℝ a v := by
    intro v; rw [ha_e, inner_add_left]
  have hinner_ac : ∀ v : E4, inner ℝ (e 0) v + inner ℝ (e 2) v = inner ℝ b v := by
    intro v; rw [hb_e, inner_add_left]
  have hinner_bc : ∀ v : E4, inner ℝ (e 1) v + inner ℝ (e 2) v = inner ℝ c v := by
    intro v; rw [hc_e, inner_add_left]
  have hheight_nat : ∀ v ∈ L, ∃ n : ℕ, 16 * inner ℝ (e 3) v ^ 2 = (n : ℝ) := by
    intro v hv
    obtain ⟨nv, hnv⟩ := hint v hv
    obtain ⟨p01, hp01⟩ := two_inner_int_of_hasIntegralSqNorms hint ha hv
    obtain ⟨p02, hp02⟩ := two_inner_int_of_hasIntegralSqNorms hint hb hv
    obtain ⟨p12, hp12⟩ := two_inner_int_of_hasIntegralSqNorms hint hc hv
    have hpars := norm_sq_eq_sum_sq_inner e v
    rw [Fin.sum_univ_four] at hpars
    have h4z0 : 4 * inner ℝ (e 0) v = (p01 : ℝ) + (p02 : ℝ) - (p12 : ℝ) := by
      linarith [hinner_ab v, hinner_ac v, hinner_bc v]
    have h4z1 : 4 * inner ℝ (e 1) v = (p01 : ℝ) - (p02 : ℝ) + (p12 : ℝ) := by
      linarith [hinner_ab v, hinner_ac v, hinner_bc v]
    have h4z2 : 4 * inner ℝ (e 2) v = -(p01 : ℝ) + (p02 : ℝ) + (p12 : ℝ) := by
      linarith [hinner_ab v, hinner_ac v, hinner_bc v]
    let N : ℤ := 16 * nv - (p01 + p02 - p12) ^ 2 - (p01 - p02 + p12) ^ 2 - (-p01 + p02 + p12) ^ 2
    have hN : 16 * inner ℝ (e 3) v ^ 2 = (N : ℝ) := by
      simp only [N]; push_cast
      rw [← h4z0, ← h4z1, ← h4z2, ← hnv, hpars]
      ring
    have hN0 : 0 ≤ N := by
      have : (0 : ℝ) ≤ (N : ℝ) := by linarith [sq_nonneg (inner ℝ (e 3) v)]
      exact_mod_cast this
    refine ⟨N.toNat, ?_⟩
    rw [hN]
    exact_mod_cast (Int.toNat_of_nonneg hN0).symm
  have hex_pos_height : ∃ n : ℕ, 0 < n ∧ ∃ v ∈ L, 16 * inner ℝ (e 3) v ^ 2 = (n : ℝ) := by
    have hnot : ¬ ∀ v ∈ L, inner ℝ (e 3) v = 0 := by
      intro hall
      have hsub : (L : Set E4) ⊆ (Submodule.span ℝ ({e 3} : Set E4))ᗮ := by
        intro v hv
        change v ∈ (Submodule.span ℝ ({e 3} : Set E4))ᗮ
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
        exact hall v hv
      have htop : (⊤ : Submodule ℝ E4) ≤ (Submodule.span ℝ ({e 3} : Set E4))ᗮ := by
        rw [← IsZLattice.span_top (K := ℝ) (L := L), Submodule.span_le]
        exact hsub
      have he3_mem : e 3 ∈ (Submodule.span ℝ ({e 3} : Set E4))ᗮ := htop Submodule.mem_top
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq,
        e.orthonormal.1 3] at he3_mem
      norm_num at he3_mem
    push Not at hnot
    obtain ⟨v, hv, hne⟩ := hnot
    obtain ⟨n, hn⟩ := hheight_nat v hv
    have hn0 : 0 < n := by
      have : (0 : ℝ) < (n : ℝ) := by rw [← hn]; positivity
      exact_mod_cast this
    exact ⟨n, hn0, v, hv, hn⟩
  classical
  let n0 : ℕ := Nat.find hex_pos_height
  have hn0_spec : 0 < n0 ∧ ∃ v ∈ L, 16 * inner ℝ (e 3) v ^ 2 = (n0 : ℝ) :=
    Nat.find_spec hex_pos_height
  obtain ⟨d_raw, hd_rawL, hd_raw_eq⟩ := hn0_spec.2
  have hd_raw_ne : inner ℝ (e 3) d_raw ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero] at hd_raw_eq
    have : n0 = 0 := by exact_mod_cast hd_raw_eq.symm
    omega
  let d0 : E4 := if 0 < inner ℝ (e 3) d_raw then d_raw else -d_raw
  have hd0L : d0 ∈ L := by
    by_cases h : 0 < inner ℝ (e 3) d_raw
    · simpa [d0, h] using hd_rawL
    · simpa [d0, h] using L.neg_mem hd_rawL
  let h : ℝ := inner ℝ (e 3) d0
  have hh_pos : 0 < h := by
    by_cases hp : 0 < inner ℝ (e 3) d_raw
    · simp [h, d0, hp]
    · simp only [h, d0, hp, ↓reduceIte, inner_neg_right]
      have : inner ℝ (e 3) d_raw < 0 := lt_of_le_of_ne (le_of_not_gt hp) hd_raw_ne
      linarith
  have hh_sq : 16 * h ^ 2 = (n0 : ℝ) := by
    by_cases hp : 0 < inner ℝ (e 3) d_raw
    · simpa [h, d0, hp] using hd_raw_eq
    · simpa [h, d0, hp, inner_neg_right] using hd_raw_eq
  refine ⟨d0, hd0L, hh_pos, fun v hv => ?_⟩
  let k : ℤ := Int.floor (inner ℝ (e 3) v / h)
  let r : E4 := v - k • d0
  have hrL : r ∈ L := L.sub_mem hv (L.smul_mem k hd0L)
  have hre3 : inner ℝ (e 3) r = inner ℝ (e 3) v - (k : ℝ) * h := by
    rw [show r = v - k • d0 from rfl, inner_sub_right, inner_zsmul_right]
  have hr_nonneg : 0 ≤ inner ℝ (e 3) r := by
    have := (le_div_iff₀ hh_pos).mp (Int.floor_le (inner ℝ (e 3) v / h))
    linarith
  have hr_lt : inner ℝ (e 3) r < h := by
    have := (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one (inner ℝ (e 3) v / h))
    linarith
  obtain ⟨nr, hnr⟩ := hheight_nat r hrL
  have hnr_lt : nr < n0 := by
    have : (nr : ℝ) < (n0 : ℝ) := by rw [← hnr, ← hh_sq]; nlinarith
    exact_mod_cast this
  have hnr0 : nr = 0 := by
    by_contra hne
    exact Nat.find_min hex_pos_height hnr_lt ⟨Nat.pos_of_ne_zero hne, r, hrL, hnr⟩
  have hre3_0 : inner ℝ (e 3) r = 0 := by
    rw [hnr0, Nat.cast_zero] at hnr
    nlinarith
  exact ⟨k, by linarith⟩

private theorem exists_D3_fourth_gen
    (L : Submodule ℤ E4) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : HasIntegralSqNorms L)
    (hmin : ∀ v ∈ L, v ≠ 0 → Real.sqrt 2 ≤ ‖v‖)
    (e : OrthonormalBasis (Fin 4) ℝ E4)
    {a b c : E4} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (ha_e : a = e 0 + e 1) (hb_e : b = e 0 + e 2) (hc_e : c = e 1 + e 2) :
    ∃ d ∈ L, 0 < inner ℝ (e 3) d ∧
      ZLattice.covolume L = 2 * inner ℝ (e 3) d ∧
      (∀ x ∈ L, ∃ l0 l1 l2 l3 : ℤ, x = l0 • a + l1 • b + l2 • c + l3 • d) ∧
      ((inner ℝ (e 0) d ^ 2 + inner ℝ (e 1) d ^ 2 + inner ℝ (e 2) d ^ 2 = 1) ∨
       (inner ℝ (e 0) d ^ 2 + inner ℝ (e 1) d ^ 2 + inner ℝ (e 2) d ^ 2 ≤ 3 / 4 ∧
        (inner ℝ (e 0) d ^ 2 + inner ℝ (e 1) d ^ 2 + inner ℝ (e 2) d ^ 2 = 3 / 4 →
          |inner ℝ (e 0) d| = 1 / 2 ∧ |inner ℝ (e 1) d| = 1 / 2 ∧ |inner ℝ (e 2) d| = 1 / 2))) := by
  have hD3_comb : ∀ k0 k1 k2 : ℤ, Even (k0 + k1 + k2) →
      ∃ m0 m1 m2 : ℤ,
        (k0 : ℝ) • e 0 + (k1 : ℝ) • e 1 + (k2 : ℝ) • e 2 = m0 • a + m1 • b + m2 • c := by
    rintro k0 k1 k2 ⟨m, hm⟩
    refine ⟨m - k2, m - k1, m - k0, ?_⟩
    rw [ha_e, hb_e, hc_e]
    simp only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_sub]
    have hmR : (k0 : ℝ) + (k1 : ℝ) + (k2 : ℝ) = (m : ℝ) + (m : ℝ) := by exact_mod_cast hm
    have h0 : ((m : ℝ) - (k2 : ℝ)) + ((m : ℝ) - (k1 : ℝ)) = (k0 : ℝ) := by linarith
    have h1 : ((m : ℝ) - (k2 : ℝ)) + ((m : ℝ) - (k0 : ℝ)) = (k1 : ℝ) := by linarith
    have h2 : ((m : ℝ) - (k1 : ℝ)) + ((m : ℝ) - (k0 : ℝ)) = (k2 : ℝ) := by linarith
    rw [← h0, ← h1, ← h2]
    module
  have hinner_ab : ∀ v : E4, inner ℝ (e 0) v + inner ℝ (e 1) v = inner ℝ a v := by
    intro v; rw [ha_e, inner_add_left]
  have hinner_ac : ∀ v : E4, inner ℝ (e 0) v + inner ℝ (e 2) v = inner ℝ b v := by
    intro v; rw [hb_e, inner_add_left]
  have hinner_bc : ∀ v : E4, inner ℝ (e 1) v + inner ℝ (e 2) v = inner ℝ c v := by
    intro v; rw [hc_e, inner_add_left]
  obtain ⟨d0, hd0L, hh_pos, hheight_mult⟩ :=
    exists_min_height_of_D3 L hint e ha hb hc ha_e hb_e hc_e
  let h : ℝ := inner ℝ (e 3) d0
  -- Step 6c: Any `y ∈ L` with `⟪e 3, y⟫ = 0` lies in `ℤa + ℤb + ℤc`
  have hker_D3 : ∀ y ∈ L, inner ℝ (e 3) y = 0 →
      ∃ m0 m1 m2 : ℤ, y = m0 • a + m1 • b + m2 • c := by
    intro y hyL hye3
    have h01 : ∃ p : ℤ, 2 * (inner ℝ (e 0) y + inner ℝ (e 1) y) = (p : ℝ) := by
      rw [hinner_ab y]; exact two_inner_int_of_hasIntegralSqNorms hint ha hyL
    have h02 : ∃ p : ℤ, 2 * (inner ℝ (e 0) y + inner ℝ (e 2) y) = (p : ℝ) := by
      rw [hinner_ac y]; exact two_inner_int_of_hasIntegralSqNorms hint hb hyL
    have h12 : ∃ p : ℤ, 2 * (inner ℝ (e 1) y + inner ℝ (e 2) y) = (p : ℝ) := by
      rw [hinner_bc y]; exact two_inner_int_of_hasIntegralSqNorms hint hc hyL
    obtain ⟨k0, k1, k2, heven, hred⟩ := reduce_mod_D3_coords _ _ _ h01 h02 h12
    obtain ⟨m0, m1, m2, hm⟩ := hD3_comb k0 k1 k2 heven
    let u : E4 := m0 • a + m1 • b + m2 • c
    have huL : u ∈ L := L.add_mem (L.add_mem (L.smul_mem _ ha) (L.smul_mem _ hb)) (L.smul_mem _ hc)
    let y' : E4 := y - u
    have hy'L : y' ∈ L := L.sub_mem hyL huL
    have hu_inner : ∀ i : Fin 4, inner ℝ (e i) u =
        match i with | ⟨0, _⟩ => (k0 : ℝ) | ⟨1, _⟩ => (k1 : ℝ) | ⟨2, _⟩ => (k2 : ℝ) | ⟨3, _⟩ => 0 := by
      intro i
      rw [show u = (k0 : ℝ) • e 0 + (k1 : ℝ) • e 1 + (k2 : ℝ) • e 2 from hm.symm]
      simp only [inner_add_right, inner_smul_right]
      fin_cases i <;> simp [orthonormal_iff_ite.mp e.orthonormal]
    have hy'_sq : ‖y'‖ ^ 2 = (inner ℝ (e 0) y - (k0 : ℝ)) ^ 2 +
        (inner ℝ (e 1) y - (k1 : ℝ)) ^ 2 + (inner ℝ (e 2) y - (k2 : ℝ)) ^ 2 := by
      rw [norm_sq_eq_sum_sq_inner e y', Fin.sum_univ_four]
      simp only [y', inner_sub_right, hu_inner 0, hu_inner 1, hu_inner 2, hu_inner 3, hye3, sub_zero,
        zero_pow two_ne_zero, add_zero]
    have hy'_le1 : ‖y'‖ ^ 2 ≤ 1 := by
      rw [hy'_sq]
      rcases hred with h1 | ⟨h34, _⟩ <;> linarith
    have hy'0 : y' = 0 := by
      by_contra hne
      have h1 := hmin y' hy'L hne
      have hge2 : (2 : ℝ) ≤ ‖y'‖ ^ 2 := by
        have h2 : (Real.sqrt 2) ^ 2 ≤ ‖y'‖ ^ 2 := by nlinarith [Real.sqrt_nonneg 2, norm_nonneg y']
        rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
      linarith
    exact ⟨m0, m1, m2, sub_eq_zero.mp hy'0⟩
  -- Step 6d: Reduce `d0` modulo `ℤa + ℤb + ℤc` to get `d ∈ L`
  have hd0_01 : ∃ p : ℤ, 2 * (inner ℝ (e 0) d0 + inner ℝ (e 1) d0) = (p : ℝ) := by
    rw [hinner_ab d0]; exact two_inner_int_of_hasIntegralSqNorms hint ha hd0L
  have hd0_02 : ∃ p : ℤ, 2 * (inner ℝ (e 0) d0 + inner ℝ (e 2) d0) = (p : ℝ) := by
    rw [hinner_ac d0]; exact two_inner_int_of_hasIntegralSqNorms hint hb hd0L
  have hd0_12 : ∃ p : ℤ, 2 * (inner ℝ (e 1) d0 + inner ℝ (e 2) d0) = (p : ℝ) := by
    rw [hinner_bc d0]; exact two_inner_int_of_hasIntegralSqNorms hint hc hd0L
  obtain ⟨k0, k1, k2, heven, hd_red⟩ := reduce_mod_D3_coords _ _ _ hd0_01 hd0_02 hd0_12
  obtain ⟨m0, m1, m2, hm⟩ := hD3_comb k0 k1 k2 heven
  let u_shift : E4 := m0 • a + m1 • b + m2 • c
  have hu_shiftL : u_shift ∈ L :=
    L.add_mem (L.add_mem (L.smul_mem _ ha) (L.smul_mem _ hb)) (L.smul_mem _ hc)
  let d : E4 := d0 - u_shift
  have hdL : d ∈ L := L.sub_mem hd0L hu_shiftL
  have hu_shift_inner : ∀ i : Fin 4, inner ℝ (e i) u_shift =
      match i with | ⟨0, _⟩ => (k0 : ℝ) | ⟨1, _⟩ => (k1 : ℝ) | ⟨2, _⟩ => (k2 : ℝ) | ⟨3, _⟩ => 0 := by
    intro i
    rw [show u_shift = (k0 : ℝ) • e 0 + (k1 : ℝ) • e 1 + (k2 : ℝ) • e 2 from hm.symm]
    simp only [inner_add_right, inner_smul_right]
    fin_cases i <;> simp [orthonormal_iff_ite.mp e.orthonormal]
  have hd_e0 : inner ℝ (e 0) d = inner ℝ (e 0) d0 - (k0 : ℝ) := by
    simp [d, inner_sub_right, hu_shift_inner 0]
  have hd_e1 : inner ℝ (e 1) d = inner ℝ (e 1) d0 - (k1 : ℝ) := by
    simp [d, inner_sub_right, hu_shift_inner 1]
  have hd_e2 : inner ℝ (e 2) d = inner ℝ (e 2) d0 - (k2 : ℝ) := by
    simp [d, inner_sub_right, hu_shift_inner 2]
  have hd_e3 : inner ℝ (e 3) d = h := by
    simp [d, inner_sub_right, hu_shift_inner 3, h]
  -- Step 6e: `(a, b, c, d)` is a `ℤ`-basis of `L`, giving `ZLattice.covolume L = 2 * h`
  let bL_vec : Fin 4 → L
    | ⟨0, _⟩ => ⟨a, ha⟩
    | ⟨1, _⟩ => ⟨b, hb⟩
    | ⟨2, _⟩ => ⟨c, hc⟩
    | ⟨3, _⟩ => ⟨d, hdL⟩
  have ha_ei : ∀ i : Fin 4, inner ℝ (e i) a =
      match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 0 := by
    intro i; rw [ha_e, inner_add_right]
    fin_cases i <;> simp [orthonormal_iff_ite.mp e.orthonormal]
  have hb_ei : ∀ i : Fin 4, inner ℝ (e i) b =
      match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 0 := by
    intro i; rw [hb_e, inner_add_right]
    fin_cases i <;> simp [orthonormal_iff_ite.mp e.orthonormal]
  have hc_ei : ∀ i : Fin 4, inner ℝ (e i) c =
      match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 0 := by
    intro i; rw [hc_e, inner_add_right]
    fin_cases i <;> simp [orthonormal_iff_ite.mp e.orthonormal]
  have hbL_li : LinearIndependent ℤ bL_vec := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hcoeff
    have hval : (coeff 0 : ℝ) • a + (coeff 1 : ℝ) • b + (coeff 2 : ℝ) • c + (coeff 3 : ℝ) • d = 0 := by
      have h1 := congrArg Subtype.val hcoeff
      simpa [Fin.sum_univ_four, bL_vec, Int.cast_smul_eq_zsmul ℝ, add_assoc] using h1
    have hi3 : (coeff 3 : ℝ) * h = 0 := by
      have := congrArg (fun v => inner ℝ (e 3) v) hval
      simp only [inner_add_right, inner_smul_right, ha_ei 3, hb_ei 3, hc_ei 3, hd_e3, inner_zero_right,
        mul_zero, zero_add] at this
      exact this
    have hc3R : (coeff 3 : ℝ) = 0 := (mul_eq_zero.mp hi3).resolve_right hh_pos.ne'
    have hi0 : (coeff 0 : ℝ) + (coeff 1 : ℝ) = 0 := by
      have := congrArg (fun v => inner ℝ (e 0) v) hval
      simp only [hc3R, zero_smul, add_zero, inner_add_right, inner_smul_right, ha_ei 0, hb_ei 0,
        hc_ei 0, inner_zero_right, mul_one, mul_zero] at this
      exact this
    have hi1 : (coeff 0 : ℝ) + (coeff 2 : ℝ) = 0 := by
      have := congrArg (fun v => inner ℝ (e 1) v) hval
      simp only [hc3R, zero_smul, add_zero, inner_add_right, inner_smul_right, ha_ei 1, hb_ei 1,
        hc_ei 1, inner_zero_right, mul_one, mul_zero, add_zero] at this
      exact this
    have hi2 : (coeff 1 : ℝ) + (coeff 2 : ℝ) = 0 := by
      have := congrArg (fun v => inner ℝ (e 2) v) hval
      simp only [hc3R, zero_smul, add_zero, inner_add_right, inner_smul_right, ha_ei 2, hb_ei 2,
        hc_ei 2, inner_zero_right, mul_one, mul_zero, zero_add] at this
      exact this
    have hc0 : coeff 0 = 0 := by exact_mod_cast (by linarith : (coeff 0 : ℝ) = 0)
    have hc1 : coeff 1 = 0 := by exact_mod_cast (by linarith : (coeff 1 : ℝ) = 0)
    have hc2 : coeff 2 = 0 := by exact_mod_cast (by linarith : (coeff 2 : ℝ) = 0)
    have hc3 : coeff 3 = 0 := by exact_mod_cast hc3R
    intro i
    fin_cases i <;> assumption
  have hspan_L : ∀ x ∈ L, ∃ l0 l1 l2 l3 : ℤ, x = l0 • a + l1 • b + l2 • c + l3 • d := by
    intro x hx
    obtain ⟨k3, hk3⟩ := hheight_mult x hx
    let y : E4 := x - k3 • d
    have hyL : y ∈ L := L.sub_mem hx (L.smul_mem k3 hdL)
    have hye3 : inner ℝ (e 3) y = 0 := by
      rw [show y = x - k3 • d from rfl, inner_sub_right, inner_zsmul_right, hd_e3, hk3, sub_self]
    obtain ⟨l0, l1, l2, hy_eq⟩ := hker_D3 y hyL hye3
    refine ⟨l0, l1, l2, k3, ?_⟩
    have : x = y + k3 • d := by simp [y]
    rw [this, hy_eq]
  have hbL_span : ⊤ ≤ Submodule.span ℤ (Set.range bL_vec) := by
    rintro ⟨x, hx⟩ _
    obtain ⟨l0, l1, l2, l3, hx_eq⟩ := hspan_L x hx
    have hx_decomp : (⟨x, hx⟩ : L) =
        l0 • bL_vec 0 + l1 • bL_vec 1 + l2 • bL_vec 2 + l3 • bL_vec 3 :=
      Subtype.ext hx_eq
    rw [hx_decomp]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))
  let bL : Module.Basis (Fin 4) ℤ L := Module.Basis.mk hbL_li hbL_span
  have hcov_2h : ZLattice.covolume L = 2 * h := by
    rw [covolume_eq_abs_det_orthonormalBasis 4 L bL e]
    let M4 : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j : Fin 4 => inner ℝ (e i) (bL j : E4)
    have hdet : M4.det = -2 * h := by
      rw [Matrix.det_succ_row M4 3, Fin.sum_univ_four]
      have hr0 : M4 3 0 = 0 := by simp [M4, bL, bL_vec, ha_ei 3]
      have hr1 : M4 3 1 = 0 := by simp [M4, bL, bL_vec, hb_ei 3]
      have hr2 : M4 3 2 = 0 := by simp [M4, bL, bL_vec, hc_ei 3]
      have hr3 : M4 3 3 = h := by simp [M4, bL, bL_vec, hd_e3]
      have hs0 : (3 : Fin 4).succAbove 0 = 0 := by decide
      have hs1 : (3 : Fin 4).succAbove 1 = 1 := by decide
      have hs2 : (3 : Fin 4).succAbove 2 = 2 := by decide
      have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      simp only [hr0, hr1, hr2, hr3, mul_zero, zero_mul, zero_add]
      rw [Matrix.det_fin_three]
      simp only [Matrix.submatrix_apply, hs0, hs1, hs2, hv3, M4, Matrix.of_apply, bL,
        Module.Basis.coe_mk, bL_vec, ha_ei, hb_ei, hc_ei]
      norm_num
      ring
    change |M4.det| = 2 * h
    rw [hdet, show -2 * h = -(2 * h) by ring, abs_neg, abs_of_pos (by linarith)]
  refine ⟨d, hdL, by rwa [hd_e3], by rwa [hd_e3], hspan_L, ?_⟩
  simpa only [hd_e0, hd_e1, hd_e2] using hd_red

/-- §4 Lemma (Sharp second covolume): every full discrete lattice `L ⊂ ℝ⁴` of integral squared
norms, minimum length at least `√2`, and covolume `V ≤ √5` is either an orthogonal copy of `D₄`
at `V = 2` or an isometric copy of the sum-zero integer lattice `A₄ ⊂ ℝ⁵` at `V = √5`. -/
theorem sec4_second_covolume_lemma_proof
    (hG : InputG)
    (L : Submodule ℤ E4) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : HasIntegralSqNorms L)
    (hmin : ∀ v ∈ L, v ≠ 0 → Real.sqrt 2 ≤ ‖v‖)
    (hcov : ZLattice.covolume L ≤ Real.sqrt 5) :
    (IsOrthogonalCopyOfD4 L ∧ ZLattice.covolume L = 2) ∨
    (IsIsometricCopyOfA4 L ∧ ZLattice.covolume L = Real.sqrt 5) := by
  obtain ⟨a0, ha0, ha02⟩ := exists_vec_sq_norm_two hG L hint hmin hcov
  obtain ⟨b0, hb0, hb02, hab0⟩ := exists_A2_pair hG L hint hmin hcov ha0 ha02
  obtain ⟨a, ha, b, hb, c, hc, ha2, hb2, hc2, hab, hac, hbc⟩ :=
    exists_D3_triple hG L hint hmin hcov ha0 hb0 ha02 hb02 hab0
  obtain ⟨e, ha_e, hb_e, hc_e⟩ := exists_D3_orthonormalBasis ha2 hb2 hc2 hab hac hbc
  obtain ⟨d, hdL, hh_pos, hcov_2h, hspan_L, hd_red'⟩ :=
    exists_D3_fourth_gen L hint hmin e ha hb hc ha_e hb_e hc_e
  let z0 : ℝ := inner ℝ (e 0) d
  let z1 : ℝ := inner ℝ (e 1) d
  let z2 : ℝ := inner ℝ (e 2) d
  let h : ℝ := inner ℝ (e 3) d
  have hdne : d ≠ 0 := by
    intro h0
    rw [h0, inner_zero_right] at hh_pos
    linarith
  have hz_sq_eq : ‖d‖ ^ 2 = z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + h ^ 2 := by
    rw [norm_sq_eq_sum_sq_inner e d, Fin.sum_univ_four]
  have hh_sq_le : h ^ 2 ≤ 5 / 4 := by
    have h1 : 2 * h ≤ Real.sqrt 5 := by linarith
    have h2 : (2 * h) ^ 2 ≤ (Real.sqrt 5) ^ 2 := by nlinarith [Real.sqrt_nonneg 5]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at h2
    linarith
  have hz_le1 : z0 ^ 2 + z1 ^ 2 + z2 ^ 2 ≤ 1 := by
    rcases hd_red' with h1 | ⟨h34, _⟩ <;> linarith
  have hd_sq_eq : ‖d‖ ^ 2 = 2 := by
    obtain ⟨nd, hnd⟩ := hint d hdL
    have hge2 : (2 : ℝ) ≤ ‖d‖ ^ 2 := by
      have h1 := hmin d hdL hdne
      have h2 : (Real.sqrt 2) ^ 2 ≤ ‖d‖ ^ 2 := by nlinarith [Real.sqrt_nonneg 2, norm_nonneg d]
      rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
    have hlt3 : ‖d‖ ^ 2 < 3 := by linarith
    have hnd2 : (2 : ℤ) ≤ nd := by
      have : (2 : ℝ) ≤ (nd : ℝ) := by linarith
      exact_mod_cast this
    have hnd3 : nd < 3 := by
      have : (nd : ℝ) < 3 := by linarith
      exact_mod_cast this
    have hndeq : nd = 2 := by omega
    rw [hnd, hndeq]
    norm_num
  rcases hd_red' with hz1 | ⟨hz34, hz_eq_half⟩
  · have hh1 : h = 1 := by nlinarith
    have hV2 : ZLattice.covolume L = 2 := by linarith
    exact Or.inl ⟨hG.hermite_dim4_eq L hmin (by linarith), hV2⟩
  · have hz_eq : z0 ^ 2 + z1 ^ 2 + z2 ^ 2 = 3 / 4 := by linarith
    have hh_sq_eq : inner ℝ (e 3) d ^ 2 = 5 / 4 := by change h ^ 2 = 5 / 4; linarith
    have hV5 : ZLattice.covolume L = Real.sqrt 5 := by
      have hVsq : ZLattice.covolume L ^ 2 = 5 := by nlinarith
      have hVpos : 0 < ZLattice.covolume L := by linarith
      nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    obtain ⟨hz0_abs, hz1_abs, hz2_abs⟩ := hz_eq_half hz_eq
    exact Or.inr ⟨isIsometricCopyOfA4_of_half_shift L e ha hb hc hdL ha_e hb_e hc_e hspan_L
      hz0_abs hz1_abs hz2_abs hh_sq_eq, hV5⟩

end LocalSqDist
