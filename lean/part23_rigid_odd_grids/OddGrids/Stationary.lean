-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Base

@[expose] public section
noncomputable section
namespace OddGrids

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace SchwartzMap Topology ContDiff Classical

/-- Physical periods, stated on occurrences so that multiplicities are preserved. -/
def PhysicalPeriods (k : ℕ) (X : Config) : Prop :=
  ∃ g : E4 ≃ᵢ E4, ∀ v ∈ D4, ∃ e : X.Site ≃ X.Site,
    ∀ i, g.symm (X.pos (e i)) = g.symm (X.pos i) + Real.sqrt (k : ℝ) • v

private lemma allowed_pos {k : ℕ} (hk : Allowed k) : 0 < (k : ℝ) := by
  rcases hk with rfl | rfl <;> norm_num

/-! ## The period lattice and a half-open fundamental cell -/

private def pairMap (x : E4) : E4 :=
  WithLp.toLp 2 ![x 0 + x 1, x 0 - x 1, x 2 + x 3, x 2 - x 3]

private def turn (x : E4) : E4 := (√2)⁻¹ • pairMap x

private lemma turn_twice (x : E4) : turn (turn x) = x := by
  have h : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i <;> simp [turn, pairMap] <;> field_simp <;> rw [h] <;> ring

private def rotation : E4 ≃ᵢ E4 where
  toEquiv := ⟨turn, turn, turn_twice, turn_twice⟩
  isometry_toFun := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    change dist (turn x) (turn y) = _
    have h : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L2]
    congr 1
    simp [Fin.sum_univ_four, turn, pairMap, Real.dist_eq, sq_abs]
    field_simp
    rw [h]
    ring

private lemma pairMap_mem (w : P4) : pairMap w ∈ D4 := by
  rcases w.property with ⟨z,h⟩ | ⟨z,h⟩
  · refine ⟨![z 0 + z 1, z 0 - z 1, z 2 + z 3, z 2 - z 3], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [pairMap, h]
    · refine ⟨z 0 + z 2, ?_⟩
      simp [Fin.sum_univ_four]
      ring
  · refine ⟨![z 0 + z 1 + 1, z 0 - z 1, z 2 + z 3 + 1, z 2 - z 3], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [pairMap, h] <;> ring
    · refine ⟨z 0 + z 2 + 1, ?_⟩
      simp [Fin.sum_univ_four]
      ring

private lemma rotation_add (x y : E4) : rotation (x + y) = rotation x + rotation y := by
  change turn _ = turn _ + turn _
  ext i
  fin_cases i <;> simp [turn, pairMap] <;> ring

private lemma rotation_scale (a : ℝ) (x : E4) : rotation (a • x) = a • rotation x := by
  change turn _ = _ • turn _
  ext i
  fin_cases i <;> simp [turn, pairMap] <;> ring

private lemma Psub {x y : E4} (hx : x ∈ P4) (hy : y ∈ P4) : x - y ∈ P4 := by
  rcases hx with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases hy with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact Or.inl ⟨a-b, by simp [ha, hb]⟩
  · exact Or.inr ⟨fun i => a i - b i - 1, by intro i; simp [ha, hb]; ring⟩
  · exact Or.inr ⟨a-b, by intro i; simp [ha, hb]; ring⟩
  · exact Or.inl ⟨a-b, by intro i; simp [ha, hb]⟩

private def cell (x : E4) : Prop := (∀ i, 0 ≤ x i ∧ x i < 1) ∧ x 0 < 1 / 2

private lemma reduce_cell (x : E4) : ∃ w : P4, cell (x - w.val) := by
  let a : ℝ := if Int.fract (x 0) < 1/2 then 0 else 1/2
  let w : E4 := WithLp.toLp 2 fun i => (⌊x i - a⌋ : ℝ) + a
  have hw : w ∈ P4 := by
    by_cases h : Int.fract (x 0) < 1/2
    · left
      exact ⟨fun i => ⌊x i - a⌋, by simp only [w, a, ite_eq_left h]; simp⟩
    · right
      exact ⟨fun i => ⌊x i - a⌋, by simp only [w, a, ite_eq_right h]; simp⟩
  refine ⟨⟨w,hw⟩, ?_, ?_⟩
  · intro i
    change 0 ≤ x i - ((⌊x i - a⌋ : ℝ) + a) ∧ x i - ((⌊x i - a⌋ : ℝ) + a) < 1
    constructor <;> linarith [Int.floor_le (x i - a), Int.lt_floor_add_one (x i - a)]
  · change x 0 - ((⌊x 0 - a⌋ : ℝ) + a) < 1 / 2
    have hf : ⌊x 0 - a⌋ = ⌊x 0⌋ := by
      apply Int.floor_eq_iff.mpr
      unfold a
      split <;> unfold Int.fract at * <;> constructor <;>
        linarith [Int.floor_le (x 0), Int.lt_floor_add_one (x 0)]
    rw [hf]
    unfold a
    split <;> unfold Int.fract at * <;> linarith [Int.lt_floor_add_one (x 0)]

private lemma unique_cell {x y : E4} (hx : cell x) (hy : cell y) (h : x - y ∈ P4) :
    x = y := by
  rcases h with ⟨z,hz⟩ | ⟨z,hz⟩
  · ext i
    have hi := hz i
    change x i - y i = _ at hi
    have h1 : (-1 : ℝ) < z i := by linarith [(hx.1 i).1, (hy.1 i).2]
    have h2 : (z i : ℝ) < 1 := by linarith [(hy.1 i).1, (hx.1 i).2]
    norm_cast at h1 h2
    rw [show z i = 0 by omega, Int.cast_zero] at hi
    exact sub_eq_zero.mp hi
  · have hi := hz 0
    change x 0 - y 0 = _ at hi
    have h1 : (-1 : ℝ) < z 0 := by linarith [(hx.1 0).1, hy.2]
    have h2 : (z 0 : ℝ) < 0 := by linarith [(hy.1 0).1, hx.2]
    norm_cast at h1 h2
    omega

private lemma cell_norm {x : E4} (h : cell x) : ‖x‖ ≤ 2 := by
  have hs : ‖x‖ ^ 2 ≤ ∑ _i : Fin 4, (1 : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (h.1 i).1]
    nlinarith [(h.1 i).1, (h.1 i).2]
  norm_num at hs
  nlinarith

private lemma list_from_cell {X : Config} (g : E4 ≃ᵢ E4) {d : ℝ} (hd : 0 < d)
    (x : X.Site → E4) (hx : ∀ i, X.pos i = g (d • x i))
    (hs : ∀ w : P4, ∃ e : X.Site ≃ X.Site, ∀ i, x (e i) = x i + w.val) :
    ∃ (n : ℕ) (q : Fin n → E4) (e : Fin n × P4 ≃ X.Site),
      ∀ j w, X.pos (e (j,w)) = g (d • (q j + (w : E4))) := by
  let A := {i | cell (x i)}
  have hA : A.Finite := by
    refine (X.finite (d * 2 + ‖g 0‖ + 1)).subset fun i hi => ?_
    change ‖X.pos i‖ < _
    rw [hx, ← dist_zero_right]
    refine (dist_triangle _ (g 0) _).trans_lt ?_
    rw [g.dist_eq, dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
    nlinarith [cell_norm hi]
  let := hA.fintype
  let b := (Fintype.equivFin A).symm
  choose e he using hs
  let f : Fin (Fintype.card A) × P4 → X.Site := fun z => e z.2 (b z.1).val
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i,u⟩ ⟨j,v⟩ h
      change e u (b i).val = e v (b j).val at h
      have hh := congrArg x h
      rw [he, he] at hh
      have hc : x (b i).val - x (b j).val = v.val - u.val := by
        rw [sub_eq_sub_iff_add_eq_add]
        exact hh.trans (add_comm _ _)
      have hx' := unique_cell (b i).property (b j).property (hc ▸ Psub v.property u.property)
      rw [hx'] at hh
      have hu : u = v := Subtype.ext (add_left_cancel hh)
      subst v
      have hij : i = j := b.injective (Subtype.ext ((e u).injective h))
      exact Prod.ext hij rfl
    · intro i
      obtain ⟨w, hw⟩ := reduce_cell (x i)
      have hh := he w ((e w).symm i)
      rw [Equiv.apply_symm_apply] at hh
      rw [hh, add_sub_cancel_right] at hw
      obtain ⟨j,hj⟩ := b.surjective ⟨_,hw⟩
      exact ⟨(j,w), by simp [f, hj]⟩
  refine ⟨_, fun j => x (b j).val, Equiv.ofBijective f hf, ?_⟩
  intro j w
  change X.pos (e w (b j).val) = _
  rw [hx, he]

/-- Identify the rotated periods with √(2k) P and enumerate occurrences in a cell. -/
theorem list_of_physicalPeriods {k : ℕ} (hk : Allowed k) {X : Config}
    (h : PhysicalPeriods k X) :
    ∃ (g : E4 ≃ᵢ E4) (n : ℕ) (q : Fin n → E4) (e : Fin n × P4 ≃ X.Site),
      ∀ j w, X.pos (e (j,w)) = g (Real.sqrt (2 * (k : ℝ)) • (q j + (w : E4))) := by
  obtain ⟨g,hg⟩ := h
  let d := Real.sqrt (2 * (k : ℝ))
  have hk' := allowed_pos hk
  have hd : 0 < d := by unfold d; positivity
  let G := rotation.trans g
  let x : X.Site → E4 := fun i => d⁻¹ • G.symm (X.pos i)
  have hx (i) : X.pos i = G (d • x i) := by
    simp [x, smul_inv_smul₀ hd.ne']
  refine ⟨G, list_from_cell G hd x hx ?_⟩
  intro w
  obtain ⟨e,he⟩ := hg _ (pairMap_mem w)
  refine ⟨e, fun i => ?_⟩
  have hr : d • rotation w.val = √(k : ℝ) • pairMap w := by
    change d • ((√2)⁻¹ • pairMap w) = _
    rw [smul_smul]
    congr 1
    unfold d
    rw [Real.sqrt_mul (by norm_num)]
    field_simp
  have hx' : rotation (d • x i) = g.symm (X.pos i) := by
    rw [hx i]
    simp [G]
  suffices hh : G (d • x (e i)) = G (d • (x i + w.val)) by
    simpa [inv_smul_smul₀ hd.ne'] using congrArg (d⁻¹ • ·) (G.injective hh)
  rw [← hx, smul_add]
  change X.pos (e i) = g (rotation _)
  rw [rotation_add, hx', rotation_scale d w.val, hr, ← he i, g.apply_symm_apply]

/-! ## Poisson summation and the quadrature test -/

/-- Physical frequency for a reciprocal label v in D at scale d > 0. -/
def combFreq (g : E4 ≃ᵢ E4) (d : ℝ) (v : E4) : E4 := d⁻¹ • (g v - g 0)

/-- Poisson summation for a single translated, rotated and scaled P comb.
P has covolume 1/2 and dual D. The two phases account for the affine
origin and the shift in normalized coordinates. -/
def CombPoisson : Prop :=
  ∀ (g : E4 ≃ᵢ E4) (d : ℝ), 0 < d → ∀ (q : E4) (f : 𝓢(E4, ℂ)),
    HasSum (fun w : P4 => (𝓕 f) (g (d • (q + w.val))))
      ((2 / (d : ℂ)^4) * ∑' v : D4, combPhase (combFreq g d v.val) (g 0) *
        combPhase v.val q * f (combFreq g d v.val))

private lemma Dsep {u v : E4} (hu : u ∈ D4) (hv : v ∈ D4) (hne : u ≠ v) :
    1 ≤ dist u v := by
  obtain ⟨a, ha, _⟩ := hu
  obtain ⟨b, hb, _⟩ := hv
  have h : ∃ i, a i ≠ b i := by
    by_contra! h
    exact hne (by ext i; rw [ha, hb, h i])
  obtain ⟨i, hi⟩ := h
  rw [dist_eq_norm]
  refine le_trans ?_ (PiLp.norm_apply_le (u - v) i)
  change 1 ≤ ‖u i - v i‖
  rw [ha, hb, Real.norm_eq_abs, ← Int.cast_sub, ← Int.cast_abs]
  exact_mod_cast (show (1 : ℤ) ≤ |a i - b i| by have := abs_pos.mpr (sub_ne_zero.mpr hi); omega)

private lemma freq_dist (g : E4 ≃ᵢ E4) {d : ℝ} (hd : 0 < d) (u v : E4) :
    dist (combFreq g d u) (combFreq g d v) = d⁻¹ * dist u v := by
  rw [combFreq, combFreq, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), ← dist_eq_norm, g.dist_eq]

private lemma freq_test (g : E4 ≃ᵢ E4) {d : ℝ} (hd : 0 < d)
    (v : D4) (hv : ‖v.val‖ < d) :
    ∃ f : 𝓢(E4, ℂ), HasCompactSupport f ∧ tsupport f ⊆ Metric.ball (0 : E4) 1 ∧
      f (combFreq g d v.val) = 1 ∧
      ∀ u ∈ D4, u ≠ v.val → f (combFreq g d u) = 0 := by
  let c := combFreq g d v.val
  have hc : ‖c‖ < 1 := by
    have h := freq_dist g hd v.val 0
    rw [show combFreq g d 0 = 0 by simp [combFreq], dist_zero_right, dist_zero_right] at h
    rw [show ‖c‖ = _ from h, inv_mul_lt_iff₀ hd, mul_one]
    exact hv
  let r := min (1 - ‖c‖) d⁻¹ / 2
  have hr : 0 < r := by unfold r; positivity
  let b : ContDiffBump c := ⟨r/2,r,by positivity,by linarith⟩
  let F := Complex.ofReal ∘ b
  have hF : HasCompactSupport F := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hS : tsupport F ⊆ Metric.closedBall c r := by
    exact (tsupport_comp_subset Complex.ofReal_zero _).trans b.tsupport_eq.subset
  have hC : ContDiff ℝ ∞ F :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  refine ⟨hF.toSchwartzMap hC, hF, hS.trans ?_, ?_, ?_⟩
  · intro y hy
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    refine (dist_triangle y c 0).trans_lt ?_
    rw [dist_zero_right]
    unfold r at hy
    linarith [min_le_left (1 - ‖c‖) d⁻¹]
  · change Complex.ofReal (b c) = _
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), Complex.ofReal_one]
  · intro u hu hne
    apply image_eq_zero_of_notMem_tsupport (f := F)
    intro h
    have hm := Metric.mem_closedBall.mp (hS h)
    unfold c r at hm
    rw [freq_dist g hd] at hm
    have h1 := mul_le_mul_of_nonneg_left (Dsep hu v.property hne) (inv_pos.mpr hd).le
    linarith [min_le_right (1 - ‖c‖) d⁻¹, inv_pos.mpr hd]


private lemma zeroD : (0 : E4) ∈ D4 := by
  exact ⟨0, by simp, by simp⟩

private lemma comb_test_eq (poisson : CombPoisson) {X : Config} (gap : X.UnitGap)
    (g : E4 ≃ᵢ E4) {d : ℝ} (hd : 0 < d) {n : ℕ} (q : Fin n → E4)
    (e : Fin n × P4 ≃ X.Site)
    (he : ∀ j w, X.pos (e (j,w)) = g (d • (q j + (w : E4))))
    (v : D4) (hv : ‖v.val‖ < d) :
    (2 / (d : ℂ)^4) * combPhase (combFreq g d v.val) (g 0) *
      (∑ j, combPhase v.val (q j)) = if v.val = 0 then (1/2 : ℂ) else 0 := by
  obtain ⟨f,hf,hb,hfv,hfu⟩ := freq_test g hd v hv
  have hgap := e.hasSum_iff.mpr (gap f hf hb)
  let a := (2 / (d : ℂ)^4) * combPhase (combFreq g d v.val) (g 0)
  have hj (j : Fin n) : HasSum (fun w : P4 => (𝓕 f) (X.pos (e (j,w))))
      (a * combPhase v.val (q j)) := by
    simp_rw [he]
    have h := poisson g d hd (q j) f
    rw [tsum_eq_single v, hfv, mul_one, ← mul_assoc] at h
    · exact h
    · intro u hu
      rw [hfu u.val u.property (fun h => hu (Subtype.ext h)), mul_zero]
  have hsum := (hgap.prod_fiberwise (g := fun j => a * combPhase v.val (q j)) hj).unique
    (hasSum_fintype _)
  rw [← Finset.mul_sum] at hsum
  rw [show (2 / (d : ℂ)^4) * combPhase (combFreq g d v.val) (g 0) = a from rfl, ← hsum]
  split
  next h =>
    rw [h, show combFreq g d 0 = 0 by simp [combFreq]] at hfv
    rw [hfv, mul_one]
  next h =>
    have hf0 := hfu 0 zeroD (Ne.symm h)
    simp [combFreq] at hf0
    rw [hf0, mul_zero]

/-- A gap with the indicated physical periods has a quadrature of exactly k²
points on the normalized torus, and hence a rigid lift. -/
theorem rigid_of_physicalPeriods {k : ℕ} (hk : Allowed k) (poisson : CombPoisson)
    (quad : QuadratureLift k) {X : Config} (gap : X.UnitGap)
    (per : PhysicalPeriods k X) : X.Rigid := by
  obtain ⟨g,n,q,e,he⟩ := list_of_physicalPeriods hk per
  let d := √(2 * (k : ℝ))
  have hk' := allowed_pos hk
  have hd : 0 < d := by unfold d; positivity
  have test := comb_test_eq poisson gap g hd q e he
  have hn : n = k^2 := by
    have h := test ⟨0,zeroD⟩ (by simpa using hd)
    simp [combFreq, combPhase] at h
    have hd4 : (d : ℂ)^4 = 4 * (k : ℂ)^2 := by
      have hd2 : d^2 = 2 * (k : ℝ) := Real.sq_sqrt (by positivity)
      have hc : (d : ℂ)^2 = 2 * (k : ℂ) := by exact_mod_cast hd2
      rw [show 4 = 2*2 by norm_num, pow_mul, hc]
      ring
    rw [hd4] at h
    have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk'.ne'
    field_simp at h
    exact_mod_cast (show (n : ℂ) = (k : ℂ)^2 by linear_combination h / 4)
  have hq : ∀ v ∈ D4, v ≠ 0 → ‖v‖^2 < 2 * (k : ℝ) → ∑ j, combPhase v (q j) = 0 := by
    intro v hv hv0 hlen
    have h := test ⟨v,hv⟩ (Real.lt_sqrt_of_sq_lt hlen)
    rw [ite_eq_right hv0] at h
    have hc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    exact (mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero _ hc)) (Complex.exp_ne_zero _))
  obtain ⟨u,b,hb⟩ := quad n hn q hq
  refine ⟨u.trans g, e.symm.trans b, fun i => ?_⟩
  obtain ⟨⟨j,w⟩, rfl⟩ := e.surjective i
  rw [he, hb]
  simp


/-! ## Duality and torsion -/

private lemma integral_pairing {v t : E4} (hv : v ∈ D4) (ht : t ∈ P4) :
    ∃ z : ℤ, ⟪v,t⟫_ℝ = (z : ℝ) := by
  obtain ⟨a,ha,r,hr⟩ := hv
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rcases ht with ⟨b,hb⟩ | ⟨b,hb⟩
  · refine ⟨∑ i, b i * a i, ?_⟩
    simp [ha,hb]
  · refine ⟨(∑ i, b i * a i) + r, ?_⟩
    have h : (∑ i, (a i : ℝ)) = (r : ℝ) + r := by exact_mod_cast hr
    simp [ha,hb,add_mul,Finset.sum_add_distrib,← Finset.mul_sum,h]
    ring

/-- On k-torsion all characters from kD are trivial. No normalization is needed. -/
theorem coeff_torsion {k : ℕ} {μ : Measure E4} [IsFiniteMeasure μ]
    (ht : ∀ᵐ t ∂μ, Torsion k t) (v : E4) (hv : v ∈ D4) :
    coeff μ ((k : ℝ) • v) = μ.real Set.univ := by
  calc
    coeff μ ((k : ℝ) • v) = ∫ _t, (1 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ht] with t ht
      obtain ⟨z,hz⟩ := integral_pairing hv ht
      rw [real_inner_smul_left, ← real_inner_smul_right, hz, mul_comm, Real.cos_int_mul_two_pi]
    _ = _ := by simp

private lemma Dsub {u v : E4} (hu : u ∈ D4) (hv : v ∈ D4) : u - v ∈ D4 := by
  obtain ⟨a,ha,ea⟩ := hu
  obtain ⟨b,hb,eb⟩ := hv
  exact ⟨a-b, by simp [ha,hb], by simpa [Finset.sum_sub_distrib] using ea.sub eb⟩

private lemma Dneg {v : E4} (hv : v ∈ D4) : -v ∈ D4 := by
  simpa using Dsub zeroD hv

private lemma Dadd {u v : E4} (hu : u ∈ D4) (hv : v ∈ D4) : u + v ∈ D4 := by
  simpa using Dsub hu (Dneg hv)

private lemma Dmul (k : ℕ) {v : E4} (hv : v ∈ D4) : (k : ℝ) • v ∈ D4 := by
  obtain ⟨a,ha,ea⟩ := hv
  refine ⟨fun i => (k : ℤ) * a i, by simp [ha], ?_⟩
  rw [← Finset.mul_sum]
  exact ea.mul_left _

private lemma dual_test {t : E4}
    (h : ∀ v ∈ D4, Real.cos (2 * π * ⟪v,t⟫_ℝ) = 1) : t ∈ P4 := by
  have hi (v : E4) (hv : v ∈ D4) : ∃ z : ℤ, ⟪v,t⟫_ℝ = (z : ℝ) := by
    obtain ⟨z,hz⟩ := (Real.cos_eq_one_iff _).mp (h v hv)
    refine ⟨z, mul_left_cancel₀ (show (2:ℝ) * π ≠ 0 by positivity) ?_⟩
    exact hz.symm.trans (mul_comm _ _)
  have he : EuclideanSpace.single (0 : Fin 4) (2 : ℝ) ∈ D4 := by
    refine ⟨Pi.single 0 2, ?_, ?_⟩
    · intro i
      simp [EuclideanSpace.single, PiLp.single_apply, Pi.single_apply]
    · simp [Pi.single_apply]
  have hd (i : Fin 4) : EuclideanSpace.single i (1 : ℝ) -
      EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ D4 := by
    refine ⟨Pi.single i 1 - Pi.single 0 1, ?_, ?_⟩
    · intro j
      simp [EuclideanSpace.single, PiLp.single_apply, Pi.single_apply]
    · simp [Pi.single_apply, Finset.sum_sub_distrib]
  obtain ⟨n,hn⟩ := hi _ he
  choose z hz using fun i => hi _ (hd i)
  simp [EuclideanSpace.inner_single_left] at hn
  simp [inner_sub_left, EuclideanSpace.inner_single_left] at hz
  obtain ⟨r, hr | hr⟩ := Int.even_or_odd' n
  · left
    refine ⟨fun i => z i + r, fun i => ?_⟩
    rw [hr] at hn
    push_cast at *
    linarith [hz i]
  · right
    refine ⟨fun i => z i + r, fun i => ?_⟩
    rw [hr] at hn
    push_cast at *
    linarith [hz i]

/-! ## Stationary averaging at arbitrary spacing -/

/-- Mean on a finite set of lattice labels, with value zero on the empty set. -/
def empirical (A : Finset E4) (a : E4 → ℝ) : ℝ :=
  (A.card : ℝ)⁻¹ * ∑ v ∈ A, a v

/-- A Følner sequence in D, with negligible boundary expressed by invariance
of averages of bounded tests. -/
structure LatticeAverages where
  sets : ℕ → Finset E4
  nonempty : ∀ n, (sets n).Nonempty
  lattice : ∀ n, ∀ v ∈ sets n, v ∈ D4
  shift : ∀ w ∈ D4, ∀ f : E4 → ℝ, (∀ v, |f v| ≤ 1) →
    Tendsto (fun n => empirical (sets n) (fun v => f (v + w)) - empirical (sets n) f)
      atTop (𝓝 0)

/-- AR §3 at spacing s. The stationary law uses arrays indexed by the ambient
space, of which only the coordinates in D are used. The spectral measure is
scaled by the reciprocal mean s⁻⁴. Its total mass and atom are left to prove. -/
structure AveragingLaw (s : ℝ) (X : Config) (g : E4 ≃ᵢ E4) where
  ρ : Measure (E4 → ℝ)
  prob : IsProbabilityMeasure ρ
  A : LatticeAverages
  binary : ∀ᵐ a ∂ρ, ∀ v ∈ D4, a v = 0 ∨ a v = 1
  stationary : ∀ u ∈ D4, MeasurePreserving (fun (a : E4 → ℝ) v => a (v + u)) ρ ρ
  mean : ∀ᵐ a ∂ρ, Tendsto (fun n => empirical (A.sets n) a) atTop (𝓝 (s^4))
  orbit : ∀ᵐ a ∂ρ, ∃ (Y : Config) (t : ℕ → E4),
    Config.Vague (fun n => X.translate (t n)) Y ∧ Y.UnitGap ∧
    ∃ e : Y.Site ≃ {v : E4 // v ∈ D4 ∧ a v = 1},
      ∀ i, Y.pos i = g (s • (e i).val)
  μ : Measure E4
  finite : IsFiniteMeasure μ
  reduced : Reduced μ
  pair : ∀ v ∈ D4, (∫ a, a 0 * a v ∂ρ) = s^4 * coeff μ v
  realCoeff : ∀ v ∈ D4, (∫ t, Real.sin (2 * π * ⟪v,t⟫_ℝ) ∂μ) = 0
  hole : ∀ᵐ t ∂μ, t = 0 ∨ ∀ w ∈ P4, s^2 ≤ ‖t + w‖^2

/-- Inputs cited in §4, with H in its translated-limit form as in AR. -/
structure StationaryInputs (k : ℕ) : Prop where
  aa : ∀ X : Config, X.TranslationBounded → X.UnitGap → Function.Injective X.pos
  ar : ∀ (s : ℝ), 0 < s → ∀ (X : Config) (g : E4 ≃ᵢ E4),
    (∀ i : X.Site, ∃ v ∈ D4, X.pos i = g (s • v)) →
    Function.Injective X.pos → X.TranslationBounded → X.UnitGap → Nonempty (AveragingLaw s X g)
  h : ∀ (X Y : Config) (t : ℕ → E4), X.TranslationBounded → X.UnitGap →
    Config.Vague (fun n => X.translate (t n)) Y → Y.Rigid → X.Rigid
  poisson : CombPoisson
  quadrature : QuadratureLift k

/-! ## The character test for the mass at zero -/

private lemma empirical_one {A : Finset E4} (hA : A.Nonempty) :
    empirical A (fun _ => 1) = 1 := by
  have h : (A.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hA).ne'
  simp [empirical, h]

private lemma empirical_bound {A : Finset E4} (hA : A.Nonempty) {f : E4 → ℝ}
    (h : ∀ v ∈ A, |f v| ≤ 1) : |empirical A f| ≤ 1 := by
  calc
    _ = (A.card : ℝ)⁻¹ * |∑ v ∈ A, f v| := by
      rw [empirical, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (A.card : ℝ)⁻¹)]
    _ ≤ empirical A (fun _ => 1) :=
      mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum h)) (by positivity)
    _ = _ := empirical_one hA

private lemma empirical_add (A : Finset E4) (f g : E4 → ℝ) :
    empirical A (fun v => f v + g v) = empirical A f + empirical A g := by
  simp [empirical, Finset.sum_add_distrib, mul_add]

private lemma empirical_mul (A : Finset E4) (c : ℝ) (f : E4 → ℝ) :
    empirical A (fun v => c * f v) = c * empirical A f := by
  simp only [empirical, ← Finset.mul_sum]
  ring

private lemma empirical_cancel (A : LatticeAverages) {w : E4} (hw : w ∈ D4)
    (f : E4 → ℝ) (hf : ∀ v, |f v| ≤ 1) {c : ℝ} (hc : c ≠ 1)
    (he : ∀ v, f (v+w) + f (v + -w) = (2 * c) * f v) :
    Tendsto (fun n => empirical (A.sets n) f) atTop (𝓝 0) := by
  have h := ((A.shift w hw f hf).add (A.shift (-w) (Dneg hw) f hf)).div_const (2 * c - 2)
  rw [zero_add, zero_div] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  have hm := empirical_add (A.sets n) (fun v => f (v+w)) (fun v => f (v + -w))
  simp_rw [he] at hm
  rw [empirical_mul] at hm
  apply (div_eq_iff (show 2 * c - 2 ≠ 0 by exact fun h => hc (by linarith))).mpr
  linarith

private def phase (t v : E4) : ℝ := 2 * π * ⟪v,t⟫_ℝ

private def boxTest (A : Finset E4) (t : E4) : ℝ :=
  (empirical A (fun v => Real.cos (phase t v)))^2 +
  (empirical A (fun v => Real.sin (phase t v)))^2

private lemma boxTest_limit (A : LatticeAverages) {t : E4} (ht : t ∈ P4 → t = 0) :
    Tendsto (fun n => boxTest (A.sets n) t) atTop
      (𝓝 (({0} : Set E4).indicator (1 : E4 → ℝ) t)) := by
  by_cases h : t = 0
  · subst t
    have h1 (n) := empirical_one (A.nonempty n)
    simp [boxTest, phase, h1, show ∀ n, empirical (A.sets n) (fun _ => 0) = 0 by
      simp [empirical]]
  have hx : ¬ (∀ w ∈ D4, Real.cos (phase t w) = 1) := fun he => h (ht (dual_test he))
  push Not at hx
  obtain ⟨w,hw,hwc⟩ := hx
  have hcos := empirical_cancel A hw (fun v => Real.cos (phase t v))
    (fun _ => Real.abs_cos_le_one _) hwc (by
      intro v
      simp only [phase, inner_add_left, inner_neg_left, mul_add, mul_neg, Real.cos_add,
        Real.cos_neg, Real.sin_neg]
      ring)
  have hsin := empirical_cancel A hw (fun v => Real.sin (phase t v))
    (fun _ => Real.abs_sin_le_one _) hwc (by
      intro v
      simp only [phase, inner_add_left, inner_neg_left, mul_add, mul_neg, Real.sin_add,
        Real.cos_neg, Real.sin_neg]
      ring)
  simpa [boxTest, h] using (hcos.pow 2).add (hsin.pow 2)

private lemma empirical_congr {A : Finset E4} {f g : E4 → ℝ}
    (h : ∀ u ∈ A, f u = g u) : empirical A f = empirical A g :=
  congrArg ((A.card : ℝ)⁻¹ * ·) (Finset.sum_congr rfl h)

private lemma empirical_sq (A : Finset E4) (f : E4 → ℝ) :
    (empirical A f)^2 = empirical A (fun u => empirical A (fun v => f u * f v)) := by
  simp_rw [empirical_mul]
  simp only [empirical, ← Finset.sum_mul]
  ring

private lemma boxTest_eq (A : Finset E4) (t : E4) :
    boxTest A t = empirical A (fun u => empirical A
      (fun v => Real.cos (phase t (u - v)))) := by
  simp only [boxTest, empirical_sq, phase, inner_sub_left, mul_sub, Real.cos_sub, empirical_add]

private lemma integral_empirical {α : Type} [MeasurableSpace α] {ν : Measure α}
    (A : Finset E4) (F : E4 → α → ℝ) (hF : ∀ u ∈ A, Integrable (F u) ν) :
    (∫ x, empirical A (fun u => F u x) ∂ν) = empirical A (fun u => ∫ x, F u x ∂ν) := by
  unfold empirical
  rw [integral_const_mul, integral_finsetSum A hF]

private lemma integral_empirical₂ {α : Type} [MeasurableSpace α] {ν : Measure α}
    (A : Finset E4) (F : E4 → E4 → α → ℝ) (hF : ∀ u ∈ A, ∀ v ∈ A, Integrable (F u v) ν) :
    (∫ x, empirical A (fun u => empirical A (fun v => F u v x)) ∂ν) =
      empirical A (fun u => empirical A (fun v => ∫ x, F u v x ∂ν)) := by
  rw [integral_empirical A (fun u x => empirical A (fun v => F u v x)) ?_]
  · exact empirical_congr fun u hu => integral_empirical A (F u) (hF u hu)
  · intro u hu
    exact (integrable_finsetSum A (hF u hu)).const_mul _

private lemma test_integral {μ : Measure E4} [IsFiniteMeasure μ] (A : Finset E4) :
    (∫ t, boxTest A t ∂μ) = empirical A (fun u => empirical A (fun v => coeff μ (u - v))) := by
  simp_rw [boxTest_eq]
  apply integral_empirical₂ A (fun u v t => Real.cos (phase t (u-v)))
  intro u _ v _
  apply (integrable_const (1:ℝ)).mono'
  · exact (by unfold phase; fun_prop : Continuous _).aestronglyMeasurable
  · exact Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _

private lemma test_integral_limit {μ : Measure E4} [IsFiniteMeasure μ] (hr : Reduced μ)
    (A : LatticeAverages) :
    Tendsto (fun n => ∫ t, boxTest (A.sets n) t ∂μ) atTop (𝓝 (μ.real {0})) := by
  rw [← integral_indicator_one (measurableSet_singleton (0:E4))]
  refine tendsto_integral_of_dominated_convergence (fun _ => 2) ?_
    (integrable_const _) ?_ (hr.mono fun _ ht => boxTest_limit A ht)
  · intro n
    apply Continuous.aestronglyMeasurable
    unfold boxTest empirical phase
    fun_prop
  · intro n
    exact Eventually.of_forall fun t => by
      have hc := empirical_bound (A.nonempty n)
        (f := fun v => Real.cos (phase t v)) (fun _ _ => Real.abs_cos_le_one _)
      have hs := empirical_bound (A.nonempty n)
        (f := fun v => Real.sin (phase t v)) (fun _ _ => Real.abs_sin_le_one _)
      rw [Real.norm_eq_abs, boxTest, abs_of_nonneg (by positivity)]
      nlinarith [(abs_le.mp hc).1, (abs_le.mp hc).2, (abs_le.mp hs).1, (abs_le.mp hs).2]

/-! ## The two moments of the stationary array -/

variable {s : ℝ} {X : Config} {g : E4 ≃ᵢ E4}

private lemma stationary_pair (L : AveragingLaw s X g) {u v : E4}
    (hu : u ∈ D4) (hv : v ∈ D4) :
    (∫ a, a u * a v ∂L.ρ) = s^4 * coeff L.μ (u - v) := by
  have hm := L.stationary v hv
  have hi := integral_map (μ := L.ρ) hm.measurable.aemeasurable
    (f := fun a : E4 → ℝ => a 0 * a (u - v))
    (((measurable_pi_apply 0).mul (measurable_pi_apply (u-v))).aestronglyMeasurable)
  rw [hm.map_eq, L.pair (u-v) (Dsub hu hv)] at hi
  simpa only [zero_add, sub_add_cancel, mul_comm] using hi.symm

private lemma binary_bound {a : E4 → ℝ} (ha : ∀ v ∈ D4, a v = 0 ∨ a v = 1)
    {v : E4} (hv : v ∈ D4) : |a v| ≤ 1 := by
  rcases ha v hv with h | h <;> simp [h]

private lemma occ_integrable (L : AveragingLaw s X g) {v : E4} (hv : v ∈ D4) :
    Integrable (fun a => a v) L.ρ := by
  let := L.prob
  apply (integrable_const (1:ℝ)).mono' (measurable_pi_apply v).aestronglyMeasurable
  filter_upwards [L.binary] with a ha
  rw [Real.norm_eq_abs]
  exact binary_bound ha hv

private lemma pair_integrable (L : AveragingLaw s X g) {u v : E4}
    (hu : u ∈ D4) (hv : v ∈ D4) : Integrable (fun a => a u * a v) L.ρ := by
  apply (occ_integrable L hv).bdd_mul (c := 1) (measurable_pi_apply u).aestronglyMeasurable
  filter_upwards [L.binary] with a ha
  rw [Real.norm_eq_abs]
  exact binary_bound ha hu

private lemma empirical_second (L : AveragingLaw s X g) (A : Finset E4)
    (hl : ∀ v ∈ A, v ∈ D4) :
    (∫ a, (empirical A a)^2 ∂L.ρ) = s^4 * ∫ t, boxTest A t ∂L.μ := by
  let := L.finite
  simp_rw [empirical_sq]
  rw [integral_empirical₂ (ν := L.ρ) A (fun u v a => a u * a v)
    (fun u hu v hv => pair_integrable L (hl u hu) (hl v hv)), test_integral, ← empirical_mul]
  apply empirical_congr
  intro u hu
  rw [← empirical_mul]
  exact empirical_congr fun v hv => stationary_pair L (hl u hu) (hl v hv)

private lemma empirical_moment_limit (L : AveragingLaw s X g) (j : ℕ) :
    Tendsto (fun n => ∫ a, (empirical (L.A.sets n) a)^j ∂L.ρ) atTop (𝓝 ((s^4)^j)) := by
  let := L.prob
  have hc : (∫ _a, (s^4)^j ∂L.ρ) = (s^4)^j := by simp
  rw [← hc]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
  · intro n
    apply Measurable.aestronglyMeasurable
    unfold empirical
    fun_prop
  · intro n
    filter_upwards [L.binary] with a ha
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (empirical_bound (L.A.nonempty n)
      (fun v hv => binary_bound ha (L.A.lattice n v hv)))
  · filter_upwards [L.mean] with a ha using ha.pow j

private lemma empirical_first (L : AveragingLaw s X g) (n : ℕ) :
    (∫ a, empirical (L.A.sets n) a ∂L.ρ) = s^4 * L.μ.real Set.univ := by
  let := L.finite
  rw [integral_empirical (ν := L.ρ) _ (fun v a => a v)
    (fun v hv => occ_integrable L (L.A.lattice n v hv))]
  calc
    _ = empirical (L.A.sets n) (fun _ => s^4 * L.μ.real Set.univ) := by
      apply empirical_congr
      intro v hv
      have hd := L.A.lattice n v hv
      have hh := stationary_pair L hd hd
      rw [sub_self, show coeff L.μ 0 = L.μ.real Set.univ by simp [coeff]] at hh
      rw [← hh]
      apply integral_congr_ae
      filter_upwards [L.binary] with a ha
      rcases ha v hd with h | h <;> simp [h]
    _ = _ := by
      have hc := empirical_mul (L.A.sets n) (s^4 * L.μ.real Set.univ) (fun _ => 1)
      simpa [empirical_one (L.A.nonempty n)] using hc

private lemma spectral_probability (L : AveragingLaw s X g) (hs : 0 < s) :
    IsProbabilityMeasure L.μ := by
  have h := empirical_moment_limit L 1
  simp_rw [pow_one, empirical_first] at h
  have he : s^4 * L.μ.real Set.univ = s^4 := tendsto_nhds_unique tendsto_const_nhds h
  apply isProbabilityMeasure_iff_real.mpr
  exact mul_left_cancel₀ (pow_ne_zero 4 hs.ne') (he.trans (mul_one _).symm)

private lemma spectral_atom (L : AveragingLaw s X g) (hs : 0 < s) :
    L.μ.real {0} = s^4 := by
  let := L.finite
  have h := empirical_moment_limit L 2
  have he (n) := empirical_second L (L.A.sets n) (L.A.lattice n)
  simp_rw [he] at h
  have hh := tendsto_nhds_unique ((test_integral_limit L.reduced L.A).const_mul (s^4)) h
  rw [sq] at hh
  exact mul_left_cancel₀ (pow_ne_zero 4 hs.ne') hh

private lemma spectral_positive (L : AveragingLaw s X g) (hs : 0 < s) :
    PositiveCoeffs L.μ := by
  intro v hv
  refine ⟨?_, L.realCoeff v hv⟩
  apply nonneg_of_mul_nonneg_right _ (show 0 < s^4 by positivity)
  rw [← L.pair v hv]
  apply integral_nonneg_of_ae
  filter_upwards [L.binary] with a ha
  rcases ha 0 zeroD with h0 | h0 <;> rcases ha v hv with h1 | h1 <;> simp [h0,h1]

/-! ## Vanishing mean square differences give simultaneous periods -/

private lemma zero_difference (L : AveragingLaw s X g) {u v : E4}
    (hu : u ∈ D4) (hv : v ∈ D4) (he : coeff L.μ (v-u) = L.μ.real Set.univ) :
    ∀ᵐ a ∂L.ρ, a v = a u := by
  let := L.finite
  have huu := pair_integrable L hu hu
  have hvv := pair_integrable L hv hv
  have hvu := pair_integrable L hv hu
  have h0 : coeff L.μ 0 = L.μ.real Set.univ := by simp [coeff]
  have hsum : Integrable (fun a => a v * a v + a u * a u) L.ρ := hvv.add huu
  have hs : Integrable (fun a => (a v - a u)^2) L.ρ := by
    convert hsum.sub (hvu.const_mul 2) using 1
    ext a
    simp only [Pi.sub_apply]
    ring
  have hi : (∫ a, (a v - a u)^2 ∂L.ρ) = 0 := by
    have hexp (a : E4 → ℝ) : (a v - a u)^2 = (a v * a v + a u * a u) - 2 * (a v * a u) := by
      ring
    simp_rw [hexp]
    rw [integral_sub hsum (hvu.const_mul 2), integral_add hvv huu,
      integral_const_mul, stationary_pair L hv hv, stationary_pair L hu hu,
      stationary_pair L hv hu, sub_self, sub_self, he, h0]
    ring
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hs).mp hi
  filter_upwards [hae] with a ha
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ha)

private lemma countableD : Countable D4 := by
  apply Set.countable_coe_iff.mpr
  refine (Set.countable_range intVec).mono ?_
  rintro x ⟨z,hz,-⟩
  exact ⟨z, by ext i; exact (hz i).symm⟩

private lemma simultaneous_periods {k : ℕ} (L : AveragingLaw s X g)
    (ht : ∀ᵐ t ∂L.μ, Torsion k t) :
    ∀ᵐ a ∂L.ρ, ∀ u ∈ D4, ∀ v ∈ D4, a (u + (k : ℝ) • v) = a u := by
  let := countableD
  let := L.finite
  have h : ∀ᵐ a ∂L.ρ, ∀ u v : D4, a (u.val + (k : ℝ) • v.val) = a u.val := by
    refine ae_all_iff.mpr fun u => ae_all_iff.mpr fun v => ?_
    apply zero_difference L u.property (Dadd u.property (Dmul k v.property))
    rw [add_sub_cancel_left]
    exact coeff_torsion ht _ v.property
  filter_upwards [h] with a ha
  exact fun u hu v hv => ha ⟨u,hu⟩ ⟨v,hv⟩

private lemma array_periods {k : ℕ} (hk : Allowed k) {Y : Config} {a : E4 → ℝ}
    (e : Y.Site ≃ {v : E4 // v ∈ D4 ∧ a v = 1})
    (he : ∀ i, Y.pos i = g (site k (e i).val))
    (ha : ∀ u ∈ D4, ∀ v ∈ D4, a (u + (k : ℝ) • v) = a u) :
    PhysicalPeriods k Y := by
  refine ⟨g, ?_⟩
  intro v hv
  let w := (k : ℝ) • v
  have hw : w ∈ D4 := Dmul k hv
  let A := {u : E4 // u ∈ D4 ∧ a u = 1}
  let shift : A ≃ A := {
    toFun := fun u => ⟨u.val + w, Dadd u.property.1 hw,
      (ha _ u.property.1 v hv).trans u.property.2⟩
    invFun := fun u => ⟨u.val - w, Dsub u.property.1 hw, by
      have h := ha _ (Dsub u.property.1 hw) v hv
      rw [show (k : ℝ) • v = w from rfl, sub_add_cancel] at h
      exact h.symm.trans u.property.2⟩
    left_inv := fun u => Subtype.ext (add_sub_cancel_right u.val w)
    right_inv := fun u => Subtype.ext (sub_add_cancel u.val w) }
  refine ⟨(e.trans shift).trans e.symm, fun i => ?_⟩
  rw [he, he, g.symm_apply_apply, g.symm_apply_apply]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  change (√(k : ℝ))⁻¹ • ((e i).val + w) = (√(k : ℝ))⁻¹ • (e i).val + _
  rw [smul_add, show w = (k : ℝ) • v from rfl, smul_smul]
  have hk' := allowed_pos hk
  have hs : (√(k : ℝ))⁻¹ * (k : ℝ) = √(k : ℝ) := by
    field_simp
    exact (Real.sq_sqrt hk'.le).symm
  rw [hs]

/-- §4. A spectral torsion classification for the reduced positive probability
laws with the prescribed atom and hole implies physical unit-gap rigidity. -/
theorem gap_of_spectral {k : ℕ} (hk : Allowed k) (inputs : StationaryInputs k)
    (classify : ∀ μ : Measure E4, IsProbabilityMeasure μ → Reduced μ → PositiveCoeffs μ →
      μ.real {0} = p k → (∀ᵐ t ∂μ, t = 0 ∨ Far k t) → ∀ᵐ t ∂μ, Torsion k t) :
    GapClaim k := by
  intro X grid bounded gap
  obtain ⟨g,hg⟩ := grid
  let s := (√(k : ℝ))⁻¹
  have hk' := allowed_pos hk
  have hs : 0 < s := by unfold s; positivity
  have hs2 : s^2 = 1 / (k : ℝ) := by
    rw [show s = (√(k : ℝ))⁻¹ from rfl, inv_pow, Real.sq_sqrt hk'.le, one_div]
  have hs4 : s^4 = p k := by
    rw [show 4 = 2*2 by norm_num, pow_mul, hs2, div_pow, one_pow]
    rfl
  obtain ⟨L⟩ := inputs.ar s hs X g hg (inputs.aa X bounded gap) bounded gap
  have atom := (spectral_atom L hs).trans hs4
  have hole : ∀ᵐ t ∂L.μ, t = 0 ∨ Far k t := by
    simpa only [Far, hs2] using L.hole
  have ht := classify L.μ (spectral_probability L hs) L.reduced (spectral_positive L hs) atom hole
  let := L.prob
  obtain ⟨a,ha,Y,t,hlim,hgap,e,he⟩ := ((simultaneous_periods L ht).and L.orbit).exists
  exact inputs.h X Y t bounded gap hlim (rigid_of_physicalPeriods hk inputs.poisson
    inputs.quadrature hgap (array_periods hk (g := g) e he ha))

end OddGrids
