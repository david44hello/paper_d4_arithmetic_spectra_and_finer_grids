-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import OddGrids.Base
public import OddGrids.Periods

/-! # From growing lists to configurations (§3)

We need only a lower bound for the frequency of each motif label. The
zero-displacement limit gives simplicity. For each prescribed displacement
and its negative, the two resulting neighbor maps are inverse permutations.
-/

@[expose] public section
noncomputable section
namespace OddGrids
open Real MeasureTheory Filter
open scoped Topology ENNReal Classical

private lemma mem_window (X : Config) (r : ℝ) (i : X.Site) :
    i ∈ X.window r ↔ ‖X.pos i‖ < r := by
  simp [Config.window]

/-- Each motif label accounts for a positive fraction of all occurrences
in sufficiently large centered balls. No assertion about pairs is needed. -/
def PeriodicAverages : Prop :=
  ∀ (X : Config), X.HalfDensity →
    ∀ (b : Fin 4 → E4) (M : ℕ) (p : Fin M → E4) (e : Fin M × (Fin 4 → ℤ) ≃ X.Site),
      (∀ j n, X.pos (e (j, n)) = p j + latticeShift b n) →
      ∀ j : Fin M, ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in atTop,
        c * (X.window r).card ≤ ∑ i ∈ X.window r, if (e.symm i).1 = j then (1 : ℝ) else 0

private lemma density_bounds {X : Config} (h : X.HalfDensity) :
    ∀ᶠ r : ℝ in atTop, 0 < (X.window r).card ∧
      ((X.window r).card : ℝ) ≤ volume.real (Metric.ball (0 : E4) r) ∧
      volume.real (Metric.ball (0 : E4) r) ≤ 4 * (X.window r).card := by
  unfold Config.HalfDensity at h
  filter_upwards [h.eventually_const_lt (show (1 : ℝ) / 4 < 1 / 2 by norm_num),
    h.eventually_lt_const (show (1 : ℝ) / 2 < 1 by norm_num)] with r hlo hhi
  have hn : 0 < (X.window r).card := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, Nat.cast_zero, zero_div] at hlo
    norm_num at hlo
  have hv := (div_pos_iff_of_pos_left (show 0 < ((X.window r).card : ℝ) by positivity)).mp
    (lt_trans (by norm_num) hlo)
  rw [lt_div_iff₀ hv] at hlo
  rw [div_lt_iff₀ hv, one_mul] at hhi
  exact ⟨hn, hhi.le, by linarith⟩

private lemma ball_doubling (r : ℝ) :
    volume.real (Metric.ball (0 : E4) r) =
      16 * volume.real (Metric.ball (0 : E4) (r / 2)) := by
  have h := volume.addHaar_ball_mul_of_pos (0 : E4) (show (0 : ℝ) < 2 by norm_num) (r / 2)
  rw [show 2 * (r / 2) = r by ring, finrank_euclideanSpace, Fintype.card_fin] at h
  rw [measureReal_def, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    measureReal_def]
  norm_num

/-- Count occurrences at half radius, changing their motif label to the
specified one while recording the old label. This costs at most a bounded
displacement and gives an injection, even for coincident motif points. -/
theorem periodicAverages : PeriodicAverages := by
  intro X h b M p e he j
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_max_image (fun l => ‖p j - p l‖)
    ⟨j, Finset.mem_univ j⟩
  have hM : (0 : ℝ) < M := by exact_mod_cast j.pos
  refine ⟨(64 * (M : ℝ))⁻¹, by positivity, ?_⟩
  have hhalf : Tendsto (fun r : ℝ => r / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [density_bounds h, hhalf.eventually (density_bounds h),
    hhalf.eventually (eventually_ge_atTop ‖p j - p a‖)] with r hr hs hlarge
  let S := (X.window r).filter fun i => (e.symm i).1 = j
  let f : X.Site → Fin M × X.Site := fun i => ((e.symm i).1, e (j, (e.symm i).2))
  have hf : (X.window (r / 2)).card ≤ ((Finset.univ : Finset (Fin M)) ×ˢ S).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro i hi
      obtain ⟨⟨l, n⟩, rfl⟩ := e.surjective i
      change f (e (l, n)) ∈ Finset.univ ×ˢ S
      simp only [f, e.symm_apply_apply, Finset.mem_product, Finset.mem_univ, true_and,
        S, Finset.mem_filter, and_true]
      rw [mem_window, he]
      have hl := (mem_window _ _ _).mp hi
      rw [he] at hl
      calc
        _ = ‖(p j - p l) + (p l + latticeShift b n)‖ := by rw [← add_assoc, sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
        _ < r := by linarith [ha l (Finset.mem_univ l)]
    · intro i _ i' _ hEq
      have hlabel := congrArg Prod.fst hEq
      have hindex := congrArg Prod.snd (e.injective (congrArg Prod.snd hEq))
      exact e.symm.injective (Prod.ext hlabel hindex)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hf
  have hf' : ((X.window (r / 2)).card : ℝ) ≤ M * (S.card : ℝ) := by exact_mod_cast hf
  rw [Finset.sum_boole, inv_mul_le_iff₀ (by positivity)]
  change ((X.window r).card : ℝ) ≤ 64 * M * S.card
  calc
    _ ≤ _ := hr.2.1
    _ = _ := ball_doubling r
    _ ≤ 16 * (4 * ((X.window (r / 2)).card : ℝ)) := by gcongr; exact hs.2.2
    _ ≤ _ := by linarith

private lemma shift_add (b : Fin 4 → E4) (n t : Fin 4 → ℤ) :
    latticeShift b (n + t) = latticeShift b n + latticeShift b t := by
  simp [latticeShift, add_smul, Finset.sum_add_distrib]

/-- Any two occurrences of the same label are related by a permutation
preserving all directed differences. -/
private lemma label_shift {X : Config} {b : Fin 4 → E4} {M : ℕ} {p : Fin M → E4}
    {e : Fin M × (Fin 4 → ℤ) ≃ X.Site}
    (he : ∀ j n, X.pos (e (j, n)) = p j + latticeShift b n)
    (i i' : X.Site) (h : (e.symm i').1 = (e.symm i).1) :
    ∃ σ : X.Site ≃ X.Site, σ i = i' ∧
      ∀ u, X.pos (σ u) - X.pos (σ i) = X.pos u - X.pos i := by
  obtain ⟨⟨j, n⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨j', n'⟩, rfl⟩ := e.surjective i'
  simp only [e.symm_apply_apply] at h
  subst j'
  let t := n' - n
  let σ := e.symm.trans ((Equiv.prodCongr (Equiv.refl (Fin M)) (Equiv.addRight t)).trans e)
  have hs (l : Fin M) (a : Fin 4 → ℤ) : σ (e (l, a)) = e (l, a + t) := by
    simp [σ]
  refine ⟨σ, by rw [hs, show n + t = n' from add_sub_cancel _ _], ?_⟩
  intro u
  obtain ⟨⟨l, a⟩, rfl⟩ := e.surjective u
  rw [hs, hs, he, he, he, he, shift_add, shift_add, ← add_assoc, ← add_assoc,
    add_sub_add_right_eq_sub]

private def mean (X : Config) (r : ℝ) (f : X.Site → ℝ) : ℝ :=
  ((X.window r).card : ℝ)⁻¹ * ∑ i ∈ X.window r, f i

private lemma mean_sub (X : Config) (r : ℝ) (f g : X.Site → ℝ) :
    mean X r (fun i => f i - g i) = mean X r f - mean X r g := by
  rw [mean, Finset.sum_sub_distrib, mul_sub]
  rfl

private lemma mean_one {X : Config} (h : X.HalfDensity) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => mean X (R n) (fun _ => 1)) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hR.eventually (density_bounds h)] with n hn
  have hn' : ((X.window (R n)).card : ℝ) ≠ 0 := by exact_mod_cast hn.1.ne'
  simp [mean, hn']

/-- A nonnegative error whose window means tend to zero must be less than
one somewhere on every label. The witnessing ball can depend on the label. -/
private lemma small_error (U : PeriodicAverages) {X : Config} (h : X.HalfDensity)
    (hp : X.Periodic) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (f : ℝ → X.Site → ℝ) (hf : ∀ r i, i ∈ X.window r → 0 ≤ f r i)
    (hlim : Tendsto (fun n => mean X (R n) (f (R n))) atTop (𝓝 0)) (i : X.Site) :
    ∃ (σ : X.Site ≃ X.Site) (r : ℝ),
      (∀ u, X.pos (σ u) - X.pos (σ i) = X.pos u - X.pos i) ∧
      σ i ∈ X.window r ∧ f r (σ i) < 1 := by
  obtain ⟨b, M, p, e, _, he⟩ := hp
  obtain ⟨c, hc, hfreq⟩ := U X h b M p e he (e.symm i).1
  obtain ⟨n, hsmall, hmany, hn⟩ := ((hlim.eventually_lt_const hc).and
    ((hR.eventually hfreq).and (hR.eventually (density_bounds h)))).exists
  have hpos : (0 : ℝ) < (X.window (R n)).card := by exact_mod_cast hn.1
  rw [mean, inv_mul_lt_iff₀ hpos, mul_comm] at hsmall
  by_contra! hbad
  apply hsmall.not_ge
  refine hmany.trans (Finset.sum_le_sum fun i' hi' => ?_)
  split
  next hl =>
    obtain ⟨σ, rfl, hσ⟩ := label_shift he i i' hl
    exact hbad σ _ hσ hi'
  next => exact hf _ _ hi'

/-! ## Recovering the periods from pair counts -/

private def neighbors (X : Config) (d : E4) (r : ℝ) (i : X.Site) : Finset X.Site :=
  (X.window r).filter fun j => X.pos j - X.pos i = d

private def countAt (X : Config) (d : E4) (r : ℝ) (i : X.Site) : ℝ :=
  (neighbors X d r i).card

private def pairLimit (X : Config) (R : ℕ → ℝ) (d : E4) : Prop :=
  Tendsto (fun n => mean X (R n) (countAt X d (R n))) atTop (𝓝 1)

/-- The diagonal contributes one. Any other occurrence at the same
position lies inside exactly the same balls as the first one. -/
private lemma simple_of_zero (U : PeriodicAverages) {X : Config} (h : X.HalfDensity)
    (hp : X.Periodic) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hlim : pairLimit X R 0) :
    Function.Injective X.pos := by
  intro i j hij
  have hn (r : ℝ) (a : X.Site) (ha : a ∈ X.window r) : 0 ≤ countAt X 0 r a - 1 := by
    have hc : 1 ≤ (neighbors X 0 r a).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, sub_self _⟩⟩
    exact sub_nonneg.mpr (by unfold countAt; exact_mod_cast hc)
  unfold pairLimit at hlim
  obtain ⟨σ, r, hσ, hi, hsmall⟩ := small_error U h hp hR
    (fun r a => countAt X 0 r a - 1) hn
    (by simpa only [mean_sub, sub_self] using hlim.sub (mean_one h hR)) i
  have hz : X.pos (σ j) - X.pos (σ i) = 0 := by rw [hσ, hij, sub_self]
  have hj : σ j ∈ X.window r := by
    rw [mem_window, sub_eq_zero.mp hz]
    exact (mem_window _ _ _).mp hi
  have hcard : ((neighbors X 0 r (σ i)).card : ℝ) < 2 := by
    unfold countAt at hsmall
    linarith
  have hnat : (neighbors X 0 r (σ i)).card < 2 := by exact_mod_cast hcard
  apply σ.injective
  exact Finset.card_le_one.mp (Nat.le_of_lt_succ hnat) _ (Finset.mem_filter.mpr ⟨hi, sub_self _⟩)
    _ (Finset.mem_filter.mpr ⟨hj, hz⟩)

/-- In a simple configuration every row is at most one. A positive
row in any translated copy supplies the required global neighbor. -/
private lemma neighbor_of_one (U : PeriodicAverages) {X : Config} (h : X.HalfDensity)
    (hp : X.Periodic) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hinj : Function.Injective X.pos) {d : E4} (hlim : pairLimit X R d) (i : X.Site) :
    ∃ j : X.Site, X.pos j - X.pos i = d := by
  have hn (r : ℝ) (a : X.Site) (_ha : a ∈ X.window r) : 0 ≤ 1 - countAt X d r a := by
    have hc : (neighbors X d r a).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u hu v hv => hinj ?_
      have hsub : X.pos u - X.pos a = X.pos v - X.pos a :=
        (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
      exact sub_left_inj.mp hsub
    exact sub_nonneg.mpr (by unfold countAt; exact_mod_cast hc)
  unfold pairLimit at hlim
  obtain ⟨σ, r, hσ, _, hsmall⟩ := small_error U h hp hR
    (fun r a => 1 - countAt X d r a) hn
    (by simpa only [mean_sub, sub_self] using (mean_one h hR).sub hlim) i
  have hpos : 0 < ((neighbors X d r (σ i)).card : ℝ) := by
    unfold countAt at hsmall
    linarith
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (neighbors X d r (σ i)).card by
    exact_mod_cast hpos)
  refine ⟨σ.symm j, ?_⟩
  rw [← hσ, σ.apply_symm_apply]
  exact (Finset.mem_filter.mp hj).2

private def displacement (k : ℕ) (g : E4 ≃ᵢ E4) (v : E4) : E4 :=
  g.toRealAffineIsometryEquiv.linearIsometryEquiv (Real.sqrt (k : ℝ) • v)

private lemma move_sub (g : E4 ≃ᵢ E4) (x y : E4) :
    g x - g y = g.toRealAffineIsometryEquiv.linearIsometryEquiv (x - y) :=
  (g.toRealAffineIsometryEquiv.map_vsub x y).symm

private lemma move_iff (k : ℕ) (g : E4 ≃ᵢ E4) (x y v : E4) :
    x - y = displacement k g v ↔
      g.symm x = g.symm y + Real.sqrt (k : ℝ) • v := by
  have hxy := move_sub g (g.symm x) (g.symm y)
  rw [g.apply_symm_apply, g.apply_symm_apply] at hxy
  rw [hxy, displacement, g.toRealAffineIsometryEquiv.linearIsometryEquiv.injective.eq_iff,
    sub_eq_iff_eq_add']

private lemma d4_zero : (0 : E4) ∈ D4 :=
  ⟨0, by simp, by simp⟩

private lemma d4_neg {v : E4} (hv : v ∈ D4) : -v ∈ D4 := by
  obtain ⟨z, hz, he⟩ := hv
  refine ⟨-z, fun i => ?_, ?_⟩
  · change -(v i) = ((-(z i) : ℤ) : ℝ)
    rw [hz, Int.cast_neg]
  · simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    exact he.neg

private lemma periods_of_pairs {k : ℕ} (U : PeriodicAverages) {X : Config}
    (h : X.HalfDensity) (hp : X.Periodic) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (g : E4 ≃ᵢ E4) (hlim : ∀ v ∈ D4, pairLimit X R (displacement k g v)) :
    HasPeriods k X := by
  have hz : pairLimit X R 0 := by simpa [displacement] using hlim 0 d4_zero
  have hi := simple_of_zero U h hp hR hz
  refine ⟨g, fun v hv => ?_⟩
  have hneg : pairLimit X R (-displacement k g v) := by
    simpa [displacement] using hlim (-v) (d4_neg hv)
  choose f hf using neighbor_of_one U h hp hR hi (hlim v hv)
  choose b hb using neighbor_of_one U h hp hR hi hneg
  have hbf (i) : b (f i) = i := by
    apply hi
    rw [← sub_eq_zero, ← sub_add_sub_cancel _ (X.pos (f i)), hb, hf, neg_add_cancel]
  have hfb (i) : f (b i) = i := by
    apply hi
    rw [← sub_eq_zero, ← sub_add_sub_cancel _ (X.pos (b i)), hf, hb, add_neg_cancel]
  exact ⟨⟨f, b, hbf, hfb⟩, fun i => (move_iff k g _ _ _).mp (hf i)⟩

/-! ## Sampling the centered windows -/

/-- List labels are the unscaled integer vectors. The linear part of the
ambient isometry carries the rescaled difference to a physical displacement. -/
private lemma grid_difference {k : ℕ} (hk : Allowed k) (g : E4 ≃ᵢ E4) (x y v : E4) :
    x - y = (k : ℝ) • v ↔ g (site k x) - g (site k y) = displacement k g v := by
  have hpos : (0 : ℝ) < k := by rcases hk with rfl | rfl <;> norm_num
  have hs := Real.sqrt_pos.2 hpos
  have hscale : (Real.sqrt (k : ℝ))⁻¹ * k = Real.sqrt k := by
    rw [← div_eq_inv_mul, div_eq_iff hs.ne', Real.mul_self_sqrt hpos.le]
  rw [move_sub, displacement, g.toRealAffineIsometryEquiv.linearIsometryEquiv.injective.eq_iff,
    site, site, ← smul_sub]
  conv_rhs => rhs; rw [← hscale, mul_smul]
  exact (smul_right_inj (inv_ne_zero hs.ne')).symm

private lemma enum_sum {α : Type} (s : Finset α) {f : Fin s.card → ℝ} {F : α → ℝ}
    (h : ∀ i, f i = F (s.equivFin.symm i)) : ∑ i, f i = ∑ j ∈ s, F j := by
  calc
    _ = ∑ i, F (s.equivFin.symm i) := Finset.sum_congr rfl fun i _ => h i
    _ = ∑ j : s, F j := s.equivFin.symm.sum_comp (fun j => F j)
    _ = _ := Finset.sum_coe_sort s F

section Windows
variable {k : ℕ} {X : Config} (g : E4 ≃ᵢ E4) (x : X.Site → E4)
  (hx : ∀ i, x i ∈ D4) (hg : ∀ i, X.pos i = g (site k (x i)))
  (r : ℝ) (hn : 0 < (X.window r).card)

/-- Enumerate occurrences, retaining equal coordinates at separate indices. -/
private def asSample : Sample k where
  N := (X.window r).card
  pos := hn
  x i := x ((X.window r).equivFin.symm i)
  mem i := hx _
  radius := r
  center := g.symm 0
  inside i := by
    rw [← g.dist_eq, ← hg, g.apply_symm_apply, dist_zero_right]
    exact (mem_window X r _).mp ((X.window r).equivFin.symm i).property

private lemma sample_energy (a : ℝ) :
    (asSample g x hx hg r hn).energy a = X.finiteEnergy a r := by
  unfold Sample.energy Config.finiteEnergy
  dsimp only [asSample]
  congr 1
  refine enum_sum (X.window r) fun i => ?_
  erw [Finset.sum_erase_eq_sub (Finset.mem_univ i),
    Finset.sum_erase_eq_sub ((X.window r).equivFin.symm i).property, sub_self, sub_self]
  congr 1
  refine enum_sum (X.window r) fun j => ?_
  rw [hg, hg, ← dist_eq_norm, ← dist_eq_norm, g.dist_eq]

private lemma sample_pair (hk : Allowed k) (v : E4) :
    pair (asSample g x hx hg r hn).N (asSample g x hx hg r hn).x ((k : ℝ) • v) =
      mean X r (countAt X (displacement k g v) r) := by
  unfold pair mean
  dsimp only [asSample]
  congr 1
  refine enum_sum (X.window r) fun i => ?_
  rw [countAt, neighbors, ← Finset.sum_boole]
  refine enum_sum (X.window r) fun j => ?_
  rw [hg, hg]
  exact if_congr (grid_difference hk g _ _ _) rfl rfl

end Windows

/-- Even an infinite lower limit is attained along a sequence of radii
with every window nonempty. -/
private lemma energy_radii {X : Config} (h : X.HalfDensity) (a : ℝ) :
    ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧ (∀ n, 0 < (X.window (R n)).card) ∧
      Tendsto (fun n => ENNReal.ofReal (X.finiteEnergy a (R n))) atTop (𝓝 (X.energy a)) := by
  have hcl : MapClusterPt (X.energy a) atTop (fun r => ENNReal.ofReal (X.finiteEnergy a r)) :=
    MapClusterPt.liminf
  obtain ⟨R, hE, hR⟩ := hcl.exists_seq_tendsto
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hR.eventually (density_bounds h))
  exact ⟨fun n => R (n + n₀), hR.comp (tendsto_add_atTop_nat n₀),
    fun n => (hn₀ _ (Nat.le_add_left _ _)).1, hE.comp (tendsto_add_atTop_nat n₀)⟩

private lemma sample_limit {k : ℕ} {s : ℕ → Sample k} {a : ℝ}
    (h : Tendsto (fun n => ENNReal.ofReal ((s n).energy a)) atTop (𝓝 (reference a))) :
    Tendsto (fun n => (s n).energy a) atTop (𝓝 (energyD4 a)) := by
  have hs (n : ℕ) : 0 ≤ (s n).energy a := by
    unfold Sample.energy
    positivity
  have hd : 0 ≤ energyD4 a := tsum_nonneg fun _ => (Real.exp_pos _).le
  unfold reference at h
  have ht := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (hs _), ENNReal.toReal_ofReal hd] using ht

/-- Pass the finite-list comparison to centered configurations. In the
periodic equality case the pair limits produce all the required periods.
The averaging hypothesis is supplied here by `periodicAverages`. -/
theorem grid_of_lists {k : ℕ} (hk : Allowed k) (L : ListClaim k) (P : EqualityPairs k)
    (U : PeriodicAverages)
    (rig : ∀ X : Config, X.HalfDensity → HasPeriods k X →
      ∀ a : ℝ, 0 < a → X.energy a = reference a → X.Rigid) : GridClaim k := by
  intro X hgrid h a ha
  obtain ⟨g, hg₀⟩ := hgrid
  choose x hx hg using hg₀
  obtain ⟨R, hR, hn, hE⟩ := energy_radii h a
  let s : ℕ → Sample k := fun n => asSample g x hx hg (R n) (hn n)
  have hr : Tendsto (fun n => (s n).radius) atTop atTop := hR
  have hd : Dense s := by
    intro u hu
    unfold Config.HalfDensity at h
    exact ((h.comp hR).eventually_const_lt hu).mono fun _ hl => hl.le
  have he : Tendsto (fun n => ENNReal.ofReal ((s n).energy a)) atTop (𝓝 (X.energy a)) := by
    simpa only [s, sample_energy] using hE
  constructor
  · rw [← he.liminf_eq]
    exact (L s hr hd a ha).1
  intro hp heq
  rw [heq] at he
  obtain ⟨φ, hφ, hlim⟩ := P s hr hd a ha (sample_limit he)
  refine rig X h (periods_of_pairs U h hp (hR.comp hφ) g ?_) a ha heq
  intro v hv
  simpa only [s, sample_pair g x hx hg _ _ hk, pairLimit, Function.comp_apply] using hlim v hv

end OddGrids

