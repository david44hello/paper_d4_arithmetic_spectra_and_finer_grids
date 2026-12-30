-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Base
public import OddGrids.Boxes

/-! # Counting lattice points in balls

Half-open unit cubes give bounds uniform in the center. We use two cubes for
each point of D₄, and count the two integer cosets of P₄ separately. -/

@[expose] public section
noncomputable section
namespace OddGrids
open MeasureTheory Filter
open scoped Topology Classical ENNReal

private abbrev ZVec := Fin 4 → ℤ

private def floorVec (x : E4) : ZVec := fun i => ⌊x i⌋

private def cell (z : ZVec) : Set E4 :=
  (@WithLp.ofLp 2 (Fin 4 → ℝ)) ⁻¹'
    Set.univ.pi (fun i => Set.Ico (z i : ℝ) (z i + 1 : ℝ))

private lemma mem_cell {x : E4} {z : ZVec} : x ∈ cell z ↔ floorVec x = z := by
  simp only [cell, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico, funext_iff, floorVec,
    Int.floor_eq_iff]

private lemma cell_measurable (z : ZVec) : MeasurableSet (cell z) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp (Fin 4)).measurable

private lemma cell_volume (z : ZVec) : volume (cell z) = 1 := by
  unfold cell
  rw [(PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Ico]

private lemma cell_dist {x : E4} {z : ZVec} (hx : x ∈ cell z) :
    dist x (intVec z) ≤ 2 := by
  have h : dist x (intVec z) ^ 2 ≤ 4 := by
    rw [PiLp.dist_sq_eq_of_L2]
    calc
      _ ≤ ∑ _i : Fin 4, (1 : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg ?_ 2
        obtain ⟨hl, hu⟩ := Int.floor_eq_iff.mp (congrFun (mem_cell.mp hx) i)
        change dist (x i) (z i : ℝ) ≤ 1
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl)]
        linarith
      _ = 4 := by simp
  nlinarith

private lemma cells_volume (S : Finset ZVec) :
    volume.real (⋃ z ∈ S, cell z) = (S.card : ℝ) := by
  have hd : Set.PairwiseDisjoint (S : Set ZVec) cell := by
    intro z _ w _ hne
    exact Set.disjoint_left.mpr fun _ hx hy => hne ((mem_cell.mp hx).symm.trans (mem_cell.mp hy))
  rw [measureReal_biUnion_finset hd (fun z _ => cell_measurable z)
    (fun z _ => by rw [cell_volume]; simp)]
  simp [measureReal_def, cell_volume]

private def ballVol (r : ℝ) := volume.real (Metric.ball (0 : E4) r)

private lemma ballVol_pos {r : ℝ} (hr : 0 < r) : 0 < ballVol r :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E4) hr).ne' measure_ball_lt_top.ne

private lemma integer_upper (S : Finset ZVec) (y : E4) (R : ℝ)
    (h : ∀ z ∈ S, dist (intVec z) y < R) :
    (S.card : ℝ) ≤ ballVol (R + 2) := by
  rw [← cells_volume, ballVol, ← Measure.addHaar_real_ball_center volume y]
  refine measureReal_mono ?_ measure_ball_lt_top.ne
  intro x hx
  obtain ⟨z, hz, hx⟩ := Set.mem_iUnion₂.mp hx
  rw [Metric.mem_ball, add_comm R]
  exact (dist_triangle x (intVec z) y).trans_lt
    (add_lt_add_of_le_of_lt (cell_dist hx) (h z hz))

private lemma integer_lower (S : Finset ZVec) (y : E4) (R : ℝ)
    (h : ∀ z, dist (intVec z) y < R → z ∈ S) :
    ballVol (R - 2) ≤ (S.card : ℝ) := by
  rw [← cells_volume, ballVol, ← Measure.addHaar_real_ball_center volume y]
  have hfin : volume (⋃ z ∈ S, cell z) ≠ ∞ := by
    exact (measure_biUnion_lt_top S.finite_toSet (fun z _ => by rw [cell_volume]; simp)).ne
  refine measureReal_mono ?_ hfin
  intro x hx
  rw [Metric.mem_ball] at hx
  have hcell : x ∈ cell (floorVec x) := mem_cell.mpr rfl
  refine Set.mem_iUnion₂.mpr ⟨floorVec x, h _ ?_, hcell⟩
  refine (dist_triangle _ x _).trans_lt ?_
  rw [dist_comm _ x]
  linarith [cell_dist hcell]

private lemma ballVol_ratio (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun r : ℝ => ballVol (a * r + b) / ballVol r) atTop (𝓝 (a ^ 4)) := by
  have ht : Tendsto (fun r : ℝ => a + b / r) atTop (𝓝 a) := by
    simpa using (tendsto_id.const_div_atTop b).const_add a
  refine (ht.pow 4).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (lt_mem_nhds ha)] with r hr hp
  change 0 < a + b / r at hp
  have hs : ballVol (a * r + b) = (a + b / r) ^ 4 * ballVol r := by
    rw [show a * r + b = (a + b / r) * r by rw [add_mul, div_mul_cancel₀ _ hr.ne']]
    simp only [ballVol, measureReal_def, Measure.addHaar_ball_mul_of_pos volume _ hp,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (a + b / r) ^ _),
      finrank_euclideanSpace, Fintype.card_fin]
  rw [hs, mul_div_cancel_right₀ _ (ballVol_pos hr).ne']

private def firstStep : ZVec := fun i => if i = 0 then 1 else 0

/-- The translate by the first coordinate vector has odd coordinate sum. -/
private lemma even_upper (Z : Finset ZVec) (y : E4) (R : ℝ)
    (he : ∀ z ∈ Z, Even (∑ i, z i))
    (h : ∀ z ∈ Z, dist (intVec z) y < R) :
    (Z.card : ℝ) * 2 ≤ ballVol (R + ‖intVec firstStep‖ + 2) := by
  let T := Z.image (· + firstStep)
  have hd : Disjoint Z T := by
    refine Finset.disjoint_left.mpr fun w hw ht => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    have ho := Int.even_iff.mp (he _ hw)
    have hev := Int.even_iff.mp (he _ hz)
    have hstep : ∑ i, firstStep i = 1 := by simp [firstStep]
    simp only [Pi.add_apply, Finset.sum_add_distrib, hstep] at ho
    omega
  have hc : (Z.card : ℝ) * 2 = ((Z ∪ T).card : ℝ) := by
    have ht : T.card = Z.card := Finset.card_image_of_injective _ (add_left_injective firstStep)
    rw [Finset.card_union_of_disjoint hd, ht, Nat.cast_add, mul_two]
  rw [hc]
  apply integer_upper
  intro w hw
  rcases Finset.mem_union.mp hw with hw | hw
  · exact (h w hw).trans_le (le_add_of_nonneg_right (norm_nonneg _))
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
  have hstep : intVec (z + firstStep) = intVec firstStep + intVec z := by
    ext i
    change ((z i + firstStep i : ℤ) : ℝ) = (firstStep i : ℝ) + z i
    rw [Int.cast_add, add_comm]
  rw [hstep, add_comm R]
  refine (dist_triangle _ (intVec z) y).trans_lt ?_
  rw [dist_add_self_left]
  exact add_lt_add_right (h z hz) _

private lemma checker_upper (S : Finset E4) (y : E4) (R : ℝ)
    (hD : ∀ v ∈ S, v ∈ D4) (h : ∀ v ∈ S, dist v y < R) :
    (S.card : ℝ) * 2 ≤ ballVol (R + ‖intVec firstStep‖ + 2) := by
  have hf : ∀ v ∈ S, intVec (floorVec v) = v ∧ Even (∑ i, floorVec v i) := by
    intro v hv
    obtain ⟨z, hz, he⟩ := hD v hv
    have eq : floorVec v = z := by funext i; simp [floorVec, hz i]
    rw [eq]
    exact ⟨by ext i; exact (hz i).symm, he⟩
  have hi : Set.InjOn floorVec (S : Set E4) := by
    intro v hv w hw e
    exact (hf _ hv).1.symm.trans ((congrArg intVec e).trans (hf _ hw).1)
  rw [← Finset.card_image_of_injOn hi]
  apply even_upper _ y
  · intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    exact (hf v hv).2
  · intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    rw [(hf v hv).1]
    exact h _ hv

/-- The checkerboard window bound is uniform in the center, with any fixed enlargement. -/
theorem lattice_box_upper {k : ℕ} (hk : Allowed k) : LatticeBoxUpper k := by
  intro C ε hε
  let a := Real.sqrt (k : ℝ)
  have hk' : (0 : ℝ) < k := by rcases hk with rfl | rfl <;> norm_num
  have ha : 0 < a := Real.sqrt_pos.2 hk'
  have hm : a ^ 4 = m k := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hk'.le]
    rfl
  let b := a * C + ‖intVec firstStep‖ + 2
  have ht := ballVol_ratio a b ha
  rw [hm] at ht
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    ht.eventually (gt_mem_nhds (show m k < m k + 2 * ε by linarith))] with r hr hr'
  intro y S hS
  have hh : ∀ v ∈ S, dist v (a • y) < a * (r + C) := by
    intro v hv
    have hs : a • site k v = v := smul_inv_smul₀ ha.ne' _
    calc
      dist v (a • y) = dist (a • site k v) (a • y) := by rw [hs]
      _ = a * dist (site k v) y := by rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos ha]
      _ < _ := mul_lt_mul_of_pos_left (hS _ hv).2 ha
  have hc := checker_upper S _ _ (fun v hv => (hS v hv).1) hh
  rw [show a * (r + C) + ‖intVec firstStep‖ + 2 = a * r + b by unfold b; ring] at hc
  change ballVol (a * r + b) / ballVol r < m k + 2 * ε at hr'
  change (S.card : ℝ) ≤ (m k / 2 + ε) * ballVol r
  linarith [(div_lt_iff₀ (ballVol_pos hr)).mp hr']

/-- One integer translate in unscaled coordinates. -/
private lemma integer_density (S : ℝ → Finset ZVec) (y : E4) (a : ℝ) (ha : 0 < a)
    (hS : ∀ r z, z ∈ S r ↔ dist (intVec z) y < a * r) :
    Tendsto (fun r => ((S r).card : ℝ) / ballVol r) atTop (𝓝 (a ^ 4)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (ballVol_ratio a (-2) ha) (ballVol_ratio a 2 ha) ?_ ?_
  · intro r
    refine div_le_div_of_nonneg_right ?_ (show 0 ≤ ballVol r from measureReal_nonneg)
    rw [← sub_eq_add_neg]
    exact integer_lower (S r) y _ fun z => (hS r z).mpr
  · intro r
    exact div_le_div_of_nonneg_right (integer_upper (S r) y _ fun z => (hS r z).mp)
      (show 0 ≤ ballVol r from measureReal_nonneg)

private lemma scaled_mem (g : E4 ≃ᵢ E4) (d : ℝ) (hd : 0 < d) (p v : E4) (r : ℝ) :
    ‖g (d • (p + v))‖ < r ↔ dist v (d⁻¹ • g.symm 0 - p) < d⁻¹ * r := by
  have h : dist v (d⁻¹ • g.symm 0 - p) = d⁻¹ * ‖g (d • (p + v))‖ := by
    calc
      _ = dist (v + p) (d⁻¹ • g.symm 0) := by rw [← dist_add_right _ _ p, sub_add_cancel]
      _ = dist (d⁻¹ • d • (p + v)) (d⁻¹ • g.symm 0) := by
        rw [inv_smul_smul₀ hd.ne', add_comm v]
      _ = d⁻¹ * dist (g (d • (p + v))) (g (g.symm 0)) := by
        rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), g.dist_eq]
      _ = _ := by rw [g.apply_symm_apply, dist_zero_right]
  rw [h, mul_lt_mul_iff_right₀ (inv_pos.mpr hd)]

/-- Decompose by the label of a translate before counting. Even coincident
translates contribute separately. -/
private lemma integer_list_density {ι : Type} [Fintype ι] (p : ι → E4) (g : E4 ≃ᵢ E4)
    (d : ℝ) (hd : 0 < d) (X : Config) (e : ι × ZVec ≃ X.Site)
    (hpos : ∀ j z, X.pos (e (j, z)) = g (d • (p j + intVec z))) :
    Tendsto (fun r : ℝ => ((X.window r).card : ℝ) / ballVol r)
      atTop (𝓝 ((Fintype.card ι : ℝ) * (d⁻¹) ^ 4)) := by
  let f (j : ι) (z : ZVec) := e (j, z)
  have hf (j : ι) : Function.Injective (f j) := by
    intro z w heq
    exact congrArg Prod.snd (e.injective heq)
  let S (j : ι) (r : ℝ) := (X.window r).preimage (f j) (hf j).injOn
  have hlim (j : ι) : Tendsto (fun r => ((S j r).card : ℝ) / ballVol r)
      atTop (𝓝 ((d⁻¹) ^ 4)) := by
    apply integer_density _ (d⁻¹ • g.symm 0 - p j) _ (inv_pos.mpr hd)
    intro r z
    simp only [S, Finset.mem_preimage, f, Config.window, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      hpos, scaled_mem g d hd]
  have hcard (r : ℝ) : (X.window r).card = ∑ j, (S j r).card := by
    have hmap : Set.MapsTo (fun i => (e.symm i).1) (X.window r : Set X.Site)
        (Finset.univ : Finset ι) := fun _ _ => Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold S
    rw [Finset.card_preimage]
    congr 1
    refine Finset.filter_congr fun i _ => ?_
    constructor
    · intro hi
      refine ⟨(e.symm i).2, ?_⟩
      simp [f, ← hi]
    · rintro ⟨z, rfl⟩
      simp [f]
  simp_rw [hcard, Nat.cast_sum, Finset.sum_div]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ (fun j _ => hlim j)

private def halfShift (b : Bool) : E4 :=
  if b then WithLp.toLp 2 (fun _ => 1 / 2) else 0

private lemma shift_mem (b : Bool) (z : ZVec) : halfShift b + intVec z ∈ P4 := by
  cases b
  · exact Or.inl ⟨z, by simp [halfShift, intVec]⟩
  · refine Or.inr ⟨z, fun i => ?_⟩
    change 1 / 2 + (z i : ℝ) = (z i : ℝ) + 1 / 2
    rw [add_comm]

private lemma floor_shift (b : Bool) (z : ZVec) : floorVec (halfShift b + intVec z) = z := by
  funext i
  apply Int.floor_eq_iff.mpr
  cases b
  · change (z i : ℝ) ≤ 0 + z i ∧ 0 + (z i : ℝ) < z i + 1
    simp
  · change (z i : ℝ) ≤ 1 / 2 + z i ∧ 1 / 2 + (z i : ℝ) < z i + 1
    constructor <;> linarith

/-- Both integer cosets have the same integer coordinate map, given by floors. -/
private def dualEquiv : Bool × ZVec ≃ P4 :=
  Equiv.ofBijective (fun bz => ⟨halfShift bz.1 + intVec bz.2, shift_mem _ _⟩) (by
    constructor
    · rintro ⟨b, z⟩ ⟨c, w⟩ he
      have h : halfShift b + intVec z = halfShift c + intVec w := congrArg Subtype.val he
      have hz := congrArg floorVec h
      rw [floor_shift, floor_shift] at hz
      subst w
      have hs := add_right_cancel h
      have h0 := congrArg (fun x : E4 => x 0) hs
      cases b <;> cases c <;> try rfl
      all_goals norm_num [halfShift] at h0
    · rintro ⟨x, hx⟩
      rcases hx with ⟨z, hz⟩ | ⟨z, hz⟩
      · refine ⟨(false, z), Subtype.ext ?_⟩
        change halfShift false + intVec z = x
        rw [show halfShift false = 0 from rfl, zero_add]
        ext i
        exact (hz i).symm
      · refine ⟨(true, z), Subtype.ext ?_⟩
        change halfShift true + intVec z = x
        ext i
        change 1 / 2 + (z i : ℝ) = x i
        rw [hz, add_comm])

/-- Density of a rigid image of a finite list of translates of the scaled
dual checkerboard. Labels count occurrences, allowing arbitrary multiplicity. -/
theorem periodic_density {n : ℕ} (q : Fin n → E4) (g : E4 ≃ᵢ E4)
    (d : ℝ) (hd : 0 < d) (X : Config) (e : Fin n × P4 ≃ X.Site)
    (hpos : ∀ j w, X.pos (e (j, w)) = g (d • (q j + (w : E4)))) :
    Tendsto (fun r : ℝ => ((X.window r).card : ℝ) / volume.real (Metric.ball (0 : E4) r))
      atTop (𝓝 ((n : ℝ) * 2 / d ^ 4)) := by
  let p (jb : Fin n × Bool) := q jb.1 + halfShift jb.2
  let e' := (Equiv.prodAssoc (Fin n) Bool ZVec).trans
    (((Equiv.refl (Fin n)).prodCongr dualEquiv).trans e)
  have hpos' : ∀ jb z, X.pos (e' (jb, z)) = g (d • (p jb + intVec z)) := by
    rintro ⟨j, b⟩ z
    change X.pos (e (j, dualEquiv (b, z))) = g (d • ((q j + halfShift b) + intVec z))
    rw [hpos, add_assoc]
    rfl
  simpa only [ballVol, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_ofNat, inv_pow, div_eq_mul_inv] using
    integer_list_density p g d hd X e' hpos'

end OddGrids
