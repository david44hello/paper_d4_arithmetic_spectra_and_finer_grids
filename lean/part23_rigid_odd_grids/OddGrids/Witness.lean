-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import OddGrids.Base
public import OddGrids.Poisson
public import OddGrids.Density
public import OddGrids.Lifts
public import OddGrids.Theta

/-! # A common witness for the two finer checkerboard grids -/

@[expose] public section
noncomputable section
namespace OddGrids
open Real FourierTransform Filter MeasureTheory
open scoped SchwartzMap Classical Topology

/-! The symmetric matrix below squares to a scalar. The choices (1,0),
(1,1) and (2,0) for (b,c) give squared scale factors 2, 3 and 5. -/

private def mix (b c : ℝ) : E4 →ₗ[ℝ] E4 where
  toFun x := WithLp.toLp 2
    ![x 0 + b * x 1 + c * x 3, b * x 0 - x 1 - c * x 2,
      x 2 + b * x 3 - c * x 1, b * x 2 - x 3 + c * x 0]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp <;> ring

private lemma mix_twice (b c : ℝ) (x : E4) :
    mix b c (mix b c x) = (1 + b^2 + c^2) • x := by
  ext i
  fin_cases i <;> simp [mix] <;> ring

private lemma mix_norm_sq (b c : ℝ) (x : E4) :
    ‖mix b c x‖^2 = (1 + b^2 + c^2) * ‖x‖^2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, mix]
  ring

private def turn (b c s : ℝ) (hs : 0 < s) (h : s^2 = 1 + b^2 + c^2) :
    E4 ≃ᵢ E4 := by
  let F := fun x => s⁻¹ • mix b c x
  have hinv : Function.Involutive F := by
    intro x
    dsimp only [F]
    rw [map_smul, mix_twice, ← h, smul_smul, smul_smul, ← sq, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hs.ne'), one_smul]
  refine ⟨⟨F, F, hinv, hinv⟩, isometry_iff_dist_eq.mpr ?_⟩
  intro x y
  change dist (F x) (F y) = dist x y
  dsimp only [F]
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, ← map_sub, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hs).le]
  apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow, mix_norm_sq, ← h, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hs.ne'),
    one_mul]

private lemma mix_mem (b c : ℤ) (v : D4) : mix b c v.val ∈ D4 := by
  obtain ⟨z, hz, n, hn⟩ := v.property
  rw [Fin.sum_univ_four] at hn
  refine ⟨![z 0 + b * z 1 + c * z 3, b * z 0 - z 1 - c * z 2,
    z 2 + b * z 3 - c * z 1, b * z 2 - z 3 + c * z 0], ?_,
    (1 + b + c) * n - ((1 + c) * z 1 + c * z 2 + z 3), ?_⟩
  · intro i
    fin_cases i <;> simp [mix, hz]
  · simp [Fin.sum_univ_four]
    linear_combination (1 + b + c) * hn

private lemma grid_of_sq (k : ℕ) (b c : ℤ) (hk : 0 < (k : ℝ))
    (h : (k : ℝ) = 1 + (b : ℝ)^2 + (c : ℝ)^2) : OnGrid k checkerboard := by
  let g := turn b c (√k) (by positivity) ((Real.sq_sqrt hk.le).trans h)
  refine ⟨g.symm, fun (v : D4) => ⟨mix b c v.val, mix_mem b c v, ?_⟩⟩
  exact (g.symm_apply_apply v.val).symm

private lemma checker_grid {k : ℕ} (hk : Allowed k) : OnGrid k checkerboard := by
  rcases hk with rfl | rfl
  · exact grid_of_sq 3 1 1 (by norm_num) (by norm_num)
  · exact grid_of_sq 5 2 0 (by norm_num) (by norm_num)

private lemma grid_perturbed {X : Config} {k : ℕ} (h : OnGrid k X)
    (ε : ℝ) (hε : 0 ≤ ε) : Perturbed k ε X := by
  obtain ⟨g, hg⟩ := h
  refine ⟨fun v => g (site k v), ?_, ?_⟩
  · intro v _ w _
    rw [g.dist_eq]
    have hmul := mul_nonneg hε (dist_nonneg (x := site k v) (y := site k w))
    constructor <;> linarith
  · intro i
    obtain ⟨v, hv, he⟩ := hg i
    exact ⟨v, hv, by rw [he, dist_self]; exact hε⟩

/-! At scale √2 the two sum-and-difference blocks carry P onto D.
The inverse on D also describes the frequencies in Poisson summation. -/

private lemma pair_mem (w : P4) : mix 1 0 w.val ∈ D4 := by
  rcases w.property with ⟨z,h⟩ | ⟨z,h⟩
  · refine ⟨![z 0 + z 1, z 0 - z 1, z 2 + z 3, z 2 - z 3], ?_, z 0 + z 2, ?_⟩
    · intro i
      fin_cases i <;> simp [mix, h]
    · simp [Fin.sum_univ_four]
      ring
  · refine ⟨![z 0 + z 1 + 1, z 0 - z 1, z 2 + z 3 + 1, z 2 - z 3], ?_,
      z 0 + z 2 + 1, ?_⟩
    · intro i
      fin_cases i <;> simp [mix, h] <;> ring
    · simp [Fin.sum_univ_four]
      ring

private lemma half_pair_mem (v : D4) : (1 / 2 : ℝ) • mix 1 0 v.val ∈ P4 := by
  obtain ⟨z, hz, n, hn⟩ := v.property
  rw [Fin.sum_univ_four] at hn
  have hs := congrArg (fun t : ℤ => (t : ℝ)) hn
  push_cast at hs
  obtain ⟨r, hr | hr⟩ := Int.even_or_odd' (z 0 + z 1)
  · refine Or.inl ⟨![r, r - z 1, n - r, n - r - z 3], fun i => ?_⟩
    have he := congrArg (fun t : ℤ => (t : ℝ)) hr
    push_cast at he
    fin_cases i <;> simp [mix, hz] <;> linarith only [hs, he]
  · refine Or.inr ⟨![r, r - z 1, n - r - 1, n - r - 1 - z 3], fun i => ?_⟩
    have ho := congrArg (fun t : ℤ => (t : ℝ)) hr
    push_cast at ho
    fin_cases i <;> simp [mix, hz] <;> linarith only [hs, ho]

private def dualPair : P4 ≃ D4 where
  toFun w := ⟨mix 1 0 w.val, pair_mem w⟩
  invFun v := ⟨(1 / 2 : ℝ) • mix 1 0 v.val, half_pair_mem v⟩
  left_inv w := by
    apply Subtype.ext
    change (1 / 2 : ℝ) • mix 1 0 (mix 1 0 w.val) = w.val
    rw [mix_twice, smul_smul]
    norm_num
  right_inv v := by
    apply Subtype.ext
    change mix 1 0 ((1 / 2 : ℝ) • mix 1 0 v.val) = v.val
    rw [map_smul, mix_twice, smul_smul]
    norm_num

private def pairTurn : E4 ≃ᵢ E4 :=
  turn 1 0 (√2) (by positivity) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)

private lemma pair_site (w : P4) :
    (dualPair w).val = pairTurn (√2 • ((0 : E4) + w.val)) := by
  rw [zero_add]
  change mix 1 0 w.val = (√2)⁻¹ • mix 1 0 (√2 • w.val)
  rw [map_smul, inv_smul_smul₀ (by positivity : (√2 : ℝ) ≠ 0)]

private lemma pair_freq (v : D4) :
    combFreq pairTurn (√2) v.val = (dualPair.symm v).val := by
  change (√2)⁻¹ • ((√2)⁻¹ • mix 1 0 v.val - (√2)⁻¹ • mix 1 0 0) =
    (1 / 2 : ℝ) • mix 1 0 v.val
  rw [map_zero, smul_zero, sub_zero, smul_smul, ← sq, inv_pow, Real.sq_sqrt (by norm_num),
    one_div]

private lemma checker_density : checkerboard.HalfDensity := by
  let e : Fin 1 × P4 ≃ checkerboard.Site :=
    (Equiv.uniqueProd P4 (Fin 1)).trans dualPair
  have h := periodic_density (fun _ : Fin 1 => 0) pairTurn (√2) (by positivity)
    checkerboard e (fun _ w => pair_site w)
  have hs : (√2 : ℝ)^4 = 4 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold Config.HalfDensity
  norm_num [hs] at h ⊢
  exact h

private lemma checker_gap : checkerboard.UnitGap := by
  intro f _ hf
  change HasSum (fun v : D4 => (𝓕 f) v.val) _
  rw [← dualPair.hasSum_iff]
  change HasSum (fun w : P4 => (𝓕 f) (dualPair w).val) _
  simp_rw [pair_site, zero_add]
  have h := comb_poisson pairTurn (√2) (by positivity) 0 f
  let v₀ : D4 := ⟨0, 0, by simp, by simp⟩
  rw [tsum_eq_single v₀] at h
  · have hs : ((√2 : ℝ) : ℂ)^2 = 2 := by
      exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hs4 : ((√2 : ℝ) : ℂ)^4 = 4 := by
      rw [show 4 = 2 * 2 by rfl, pow_mul, hs]
      norm_num
    norm_num [hs4, v₀, combPhase, combFreq] at h
    exact h
  · intro v hv
    have hne : (dualPair.symm v).val ≠ 0 := by
      intro he
      apply hv
      rw [← dualPair.apply_symm_apply v]
      apply Subtype.ext
      change mix 1 0 (dualPair.symm v).val = 0
      rw [he, map_zero]
    have hmin := p4_min (dualPair.symm v).property hne
    have hz : f (combFreq pairTurn (√2) v.val) = 0 := by
      apply image_eq_zero_of_notMem_tsupport (f := f)
      intro hmem
      have hlt := hf hmem
      rw [Metric.mem_ball, dist_zero_right, pair_freq] at hlt
      nlinarith [norm_nonneg (dualPair.symm v).val]
    rw [hz, mul_zero]

/-! A basis of D has columns 2e₀, e₁ − e₀, e₂ − e₀, e₃ − e₀.
Its first coefficient is half the sum of the coordinates. -/

private def periods : Fin 4 → E4 :=
  ![WithLp.toLp 2 ![2, 0, 0, 0], WithLp.toLp 2 ![-1, 1, 0, 0],
    WithLp.toLp 2 ![-1, 0, 1, 0], WithLp.toLp 2 ![-1, 0, 0, 1]]

private lemma period_sum (a : Fin 4 → ℝ) :
    ∑ i, a i • periods i =
      (WithLp.toLp 2 ![2 * a 0 - a 1 - a 2 - a 3, a 1, a 2, a 3] : E4) := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_four, periods]
  ring

private lemma periods_independent : LinearIndependent ℝ periods := by
  refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
  rw [period_sum] at ha
  have h0 := congrArg (fun x : E4 => x 0) ha
  have h1 := congrArg (fun x : E4 => x 1) ha
  have h2 := congrArg (fun x : E4 => x 2) ha
  have h3 := congrArg (fun x : E4 => x 3) ha
  simp at h0 h1 h2 h3
  fin_cases i <;> simp <;> linarith

private lemma period_mem (m : Fin 4 → ℤ) : latticeShift periods m ∈ D4 := by
  rw [latticeShift, period_sum]
  refine ⟨![2 * m 0 - m 1 - m 2 - m 3, m 1, m 2, m 3], ?_, m 0, ?_⟩
  · intro i
    fin_cases i <;> simp
  · simp [Fin.sum_univ_four]
    ring

private lemma checker_periodic : checkerboard.Periodic := by
  let F : (Fin 4 → ℤ) → D4 := fun m => ⟨latticeShift periods m, period_mem m⟩
  have hF : Function.Bijective F := by
    constructor
    · intro m n h
      have he : latticeShift periods m = latticeShift periods n := congrArg Subtype.val h
      funext i
      exact Int.cast_injective (α := ℝ) (Fintype.linearIndependent_iffₛ.mp periods_independent
        (fun j => (m j : ℝ)) (fun j => (n j : ℝ)) he i)
    · intro v
      obtain ⟨z, hz, n, hn⟩ := v.property
      rw [Fin.sum_univ_four] at hn
      have h0 : 2 * (n : ℝ) - z 1 - z 2 - z 3 = z 0 := by
        exact_mod_cast (show 2 * n - z 1 - z 2 - z 3 = z 0 by omega)
      refine ⟨![n, z 1, z 2, z 3], Subtype.ext ?_⟩
      change latticeShift periods _ = v.val
      rw [latticeShift, period_sum]
      ext i
      fin_cases i <;> simp [hz, h0]
  refine ⟨periods, 1, fun _ => 0, (Equiv.uniqueProd _ (Fin 1)).trans (Equiv.ofBijective F hF),
    periods_independent, fun _ m => ?_⟩
  exact (zero_add (latticeShift periods m)).symm

private lemma diff_mem (u v : D4) : u.val - v.val ∈ D4 := by
  obtain ⟨a, ha, ea⟩ := u.property
  obtain ⟨b, hb, eb⟩ := v.property
  exact ⟨a - b, by simp [ha, hb], by simpa [Finset.sum_sub_distrib] using ea.sub eb⟩

private lemma mem_window (X : Config) (r : ℝ) (u : X.Site) :
    u ∈ X.window r ↔ ‖X.pos u‖ < r := by simp [Config.window]

/-- Subtract one occurrence in the window to inject it into the fixed ball of radius two. -/
private lemma checker_bounded : checkerboard.TranslationBounded := by
  refine ⟨(checkerboard.window 2).card, fun t => ?_⟩
  rcases ((checkerboard.translate t).window 1).eq_empty_or_nonempty with h | ⟨v, hv⟩
  · simp [h]
  let F : D4 → D4 := fun u => ⟨u.val - v.val, diff_mem u v⟩
  refine Finset.card_le_card_of_injOn F ?_ ?_
  · intro u hu
    apply (mem_window checkerboard 2 (F u)).mpr
    have hu' : ‖u.val + t‖ < 1 := (mem_window (checkerboard.translate t) 1 u).mp hu
    have hv' : ‖v.val + t‖ < 1 := (mem_window (checkerboard.translate t) 1 v).mp hv
    change ‖u.val - v.val‖ < 2
    rw [← add_sub_add_right_eq_sub _ _ t]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  · intro u _ w _ he
    exact Subtype.ext (sub_left_inj.mp (show u.val - v.val = w.val - v.val from
      congrArg Subtype.val he))

/-- The same simple checkerboard realizes the density and gap hypotheses
on both grids, even at zero perturbation tolerance. -/
theorem checkerboard_example :
    checkerboard.HalfDensity ∧ checkerboard.TranslationBounded ∧ checkerboard.Periodic ∧
    checkerboard.Rigid ∧ checkerboard.UnitGap ∧
    (∀ k, Allowed k → OnGrid k checkerboard ∧ ∀ ε, 0 ≤ ε → Perturbed k ε checkerboard) := by
  refine ⟨checker_density, checker_bounded, checker_periodic,
    ⟨IsometryEquiv.refl E4, Equiv.refl D4, fun _ => rfl⟩, checker_gap, ?_⟩
  intro k hk
  exact ⟨checker_grid hk, grid_perturbed (checker_grid hk)⟩

/-! ## Convergence of the centered energies -/

private abbrev boardWindow (r : ℝ) : Finset D4 := checkerboard.window r

private lemma mem_boardWindow {r : ℝ} {i : D4} : i ∈ boardWindow r ↔ ‖i.val‖ < r :=
  mem_window checkerboard r i

/-- Removing a boundary layer of fixed thickness loses a vanishing fraction of sites. -/
private lemma window_ratio (C : ℝ) :
    Tendsto (fun r : ℝ => ((boardWindow (r - C)).card : ℝ) / (boardWindow r).card)
      atTop (𝓝 1) := by
  let V := fun r : ℝ => volume.real (Metric.ball (0 : E4) r)
  have hd : Tendsto (fun r => ((boardWindow r).card : ℝ) / V r) atTop (𝓝 (1 / 2)) :=
    checker_density
  have ht : Tendsto (fun r : ℝ => r - C) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right atTop (-C) tendsto_id
  have hx : Tendsto (fun r : ℝ => 1 - C / r) atTop (𝓝 1) := by
    simpa using (tendsto_id.const_div_atTop C).const_sub 1
  have h := ((hd.comp ht).mul (hx.pow 4)).div hd (by norm_num)
  rw [one_pow, mul_one, div_self (by norm_num : (1 : ℝ) / 2 ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hx.eventually_const_lt zero_lt_one] with r hr hp
  have hv : 0 < V r :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E4) hr).ne' measure_ball_lt_top.ne
  have hV : V (r - C) = V r * (1 - C / r)^4 := by
    rw [show r - C = (1 - C / r) * r by rw [sub_mul, one_mul, div_mul_cancel₀ _ hr.ne'],
      mul_comm (V r)]
    simp only [V, measureReal_def, Measure.addHaar_ball_mul_of_pos volume _ hp,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 - C / r) ^ _),
      finrank_euclideanSpace, Fintype.card_fin]
  dsimp only [Function.comp_apply, Pi.div_apply]
  rw [hV, ← div_div, div_mul_cancel₀ _ (pow_ne_zero 4 hp.ne'), div_div_div_cancel_right₀ hv.ne']

private def partialEnergy (a : ℝ) (F : Finset D4Nonzero) : ℝ :=
  ∑ v ∈ F, exp (-a * ‖v.val‖^2)

/-- Reindex the row at i by the distinct nonzero displacements j − i. -/
private def rowShifts (r : ℝ) (i : D4) : Finset D4Nonzero :=
  ((boardWindow r).erase i).attach.map
    ⟨fun j => ⟨j.val.val - i.val, diff_mem j.val i,
      sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp j.property).1 (Subtype.ext h))⟩, by
      intro j k h
      have he : j.val.val - i.val = k.val.val - i.val := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext (sub_left_inj.mp he))⟩

private lemma energy_rows (a r : ℝ) :
    checkerboard.finiteEnergy a r = ((boardWindow r).card : ℝ)⁻¹ *
      ∑ i ∈ boardWindow r, partialEnergy a (rowShifts r i) := by
  let d₀ : DecidableEq D4 := inferInstance
  have row (i : D4) (d : DecidableEq D4) :
      (∑ j ∈ @Finset.erase D4 d (boardWindow r) i, exp (-a * ‖j.val - i.val‖^2)) =
        partialEnergy a (rowShifts r i) := by
    cases Subsingleton.elim d₀ d
    rw [partialEnergy, rowShifts, Finset.sum_map]
    exact (Finset.sum_attach ((boardWindow r).erase i)
      (fun j => exp (-a * ‖j.val - i.val‖^2))).symm
  unfold Config.finiteEnergy
  congr 1
  exact Finset.sum_congr rfl fun i _ => row i (inferInstanceAs (DecidableEq checkerboard.Site))

private lemma interior_shifts {F : Finset D4Nonzero} {C r : ℝ}
    (hC : ∀ v ∈ F, ‖v.val‖ ≤ C) {i : D4} (hi : i ∈ boardWindow (r - C)) :
    F ⊆ rowShifts r i := by
  intro v hv
  have hmem : v.val + i.val ∈ D4 := by
    obtain ⟨z, hz, ez⟩ := v.property.1
    obtain ⟨w, hw, ew⟩ := i.property
    exact ⟨z + w, by simp [hz, hw], by simpa [Finset.sum_add_distrib] using ez.add ew⟩
  let j : D4 := ⟨v.val + i.val, hmem⟩
  have hj : j ∈ (boardWindow r).erase i := by
    refine Finset.mem_erase.mpr ⟨?_, mem_boardWindow.mpr ?_⟩
    · intro he
      have : v.val + i.val = i.val := congrArg Subtype.val he
      exact v.property.2 (add_eq_right.mp this)
    · exact (norm_add_le v.val i.val).trans_lt (by linarith [hC v hv, mem_boardWindow.mp hi])
  refine Finset.mem_map.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, Subtype.ext ?_⟩
  exact add_sub_cancel_right v.val i.val

private lemma finiteEnergy_upper (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    checkerboard.finiteEnergy a r ≤ energyD4 a := by
  have hn : 0 < (boardWindow r).card := by
    refine Finset.card_pos.mpr ⟨⟨0, 0, by simp, by simp⟩, mem_boardWindow.mpr ?_⟩
    simpa using hr
  rw [energy_rows, inv_mul_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _i ∈ boardWindow r, energyD4 a :=
      Finset.sum_le_sum fun i _ =>
        (energy_summable a ha).sum_le_tsum (rowShifts r i) (fun _ _ => (exp_pos _).le)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma finiteEnergy_lower (a r : ℝ) (F : Finset D4Nonzero) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ v ∈ F, ‖v.val‖ ≤ C) :
    ((boardWindow (r - C)).card : ℝ) / (boardWindow r).card * partialEnergy a F ≤
      checkerboard.finiteEnergy a r := by
  have hsub : boardWindow (r - C) ⊆ boardWindow r := fun _ hi =>
    mem_boardWindow.mpr ((mem_boardWindow.mp hi).trans_le (sub_le_self _ hC))
  rw [energy_rows, div_eq_inv_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ = ∑ _i ∈ boardWindow (r - C), partialEnergy a F := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ boardWindow (r - C), partialEnergy a (rowShifts r i) :=
      Finset.sum_le_sum fun _ hi => Finset.sum_le_sum_of_subset_of_nonneg
        (interior_shifts hb hi) (fun _ _ _ => (exp_pos _).le)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => (exp_pos _).le

private lemma finiteEnergy_limit (a : ℝ) (ha : 0 < a) :
    Tendsto (checkerboard.finiteEnergy a) atTop (𝓝 (energyD4 a)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro c hc
    have hs : Tendsto (partialEnergy a) atTop (𝓝 (energyD4 a)) := (energy_summable a ha).hasSum
    obtain ⟨F, hF⟩ := (hs.eventually_const_lt hc).exists
    let C := ∑ v ∈ F, ‖v.val‖
    have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hb (v : D4Nonzero) (hv : v ∈ F) : ‖v.val‖ ≤ C :=
      Finset.single_le_sum (f := fun u : D4Nonzero => ‖u.val‖) (fun _ _ => norm_nonneg _) hv
    have h := (window_ratio C).mul_const (partialEnergy a F)
    rw [one_mul] at h
    exact (h.eventually_const_lt hF).mono fun r hr =>
      hr.trans_le (finiteEnergy_lower a r F hC hb)
  · intro c hc
    exact (eventually_gt_atTop (0 : ℝ)).mono fun r hr =>
      (finiteEnergy_upper a r ha hr).trans_lt hc

/-- At every positive rate the centered ordered energy of the checkerboard
equals its Gaussian sum over all nonzero lattice shifts. -/
theorem checkerboard_energy (a : ℝ) (ha : 0 < a) : checkerboard.energy a = reference a :=
  (ENNReal.tendsto_ofReal (finiteEnergy_limit a ha)).liminf_eq

end OddGrids
