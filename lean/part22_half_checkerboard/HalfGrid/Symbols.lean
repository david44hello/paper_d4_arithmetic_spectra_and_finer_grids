-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
@[expose] public section

namespace HalfGrid

open Filter Topology UnitAddTorus

/-- A local bound by the auxiliary term at each common zero of the multipliers
suffices for a uniform bound on the compact family. -/
private theorem uniform_symbol (K : Set C(Tor, ℝ)) (hK : IsCompact K)
    (hgood : ∀ R ∈ K, Good R) (f g : Tor → ℝ) (hf : Continuous f) (hg : ∀ t, 0 ≤ g t)
    (hlocal : ∀ t : Tor, t + t = 0 → t ≠ 0 →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ u in 𝓝 t, f u ≤ c * g u) :
    ∃ C : ℝ, 0 < C ∧ ∀ R ∈ K, ∀ t, f t ≤ C * (R t + g t) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let E : K × Tor → ℝ := fun x => x.1.val x.2
  have hE : Continuous E := (continuous_subtypeVal.comp continuous_fst).eval continuous_snd
  have hnonneg (x : K × Tor) : 0 ≤ E x := (hgood x.1 x.1.property).1 x.2
  let U (c : ℝ) := interior {x : K × Tor | f x.2 ≤ c * (E x + g x.2)}
  have hmono : Monotone U := by
    intro a b hab
    exact interior_mono fun x hx =>
      le_trans hx (mul_le_mul_of_nonneg_right hab (add_nonneg (hnonneg x) (hg x.2)))
  have hcover : Set.univ ⊆ ⋃ c, U c := by
    intro x _
    apply Set.mem_iUnion.mpr
    by_cases hx : E x = 0
    · obtain ⟨ht, hne⟩ := ((hgood x.1 x.1.property).2 x.2).mp hx
      obtain ⟨c, hc, h⟩ := hlocal x.2 ht hne
      refine ⟨c, mem_interior_iff_mem_nhds.mpr ?_⟩
      filter_upwards [(continuous_snd.tendsto x).eventually h] with y hy
      exact hy.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hnonneg y)) hc)
    · have hpos := lt_of_le_of_ne (hnonneg x) (Ne.symm hx)
      obtain ⟨c, hc⟩ := exists_gt (max 0 (f x.2 / E x))
      obtain ⟨hc₀, hlt⟩ := max_lt_iff.mp hc
      have h := (hf.comp continuous_snd).continuousAt.eventually_lt
        (continuous_const.mul hE).continuousAt ((div_lt_iff₀ hpos).mp hlt)
      refine ⟨c, mem_interior_iff_mem_nhds.mpr ?_⟩
      filter_upwards [h] with y hy
      exact hy.le.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hg y.2)) hc₀.le)
  obtain ⟨c, hc⟩ := isCompact_univ.elim_directed_cover U (fun _ => isOpen_interior)
    hcover hmono.directed_le
  refine ⟨max 1 c, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun R hR t => ?_⟩
  exact interior_subset (hmono (le_max_right 1 c) (hc (Set.mem_univ (⟨R, hR⟩, t))))

private lemma z_torsion (r : G) (t : Tor) (ht : t + t = 0) : z r t = 0 := by
  have h : mFourier (r + r) t = mFourier r (t + t) := by
    simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, AddCircle.fourier_apply,
      add_smul, smul_add]
  rw [z, h, ht]
  simp [mFourier]

/-- Absorb the fourth power of a difference symbol near the two-torsion points. -/
theorem first_symbol (K : Set C(Tor, ℝ)) (hK : IsCompact K) (hgood : ∀ R ∈ K, Good R)
    (r : G) :
    ∃ C : ℝ, 0 < C ∧ ∀ R ∈ K, ∀ t, 10000 * (z r t)^2 ≤ z r t / 2 + C * R t := by
  have hz : Continuous (z r) := by unfold z; fun_prop
  have hlocal (t : Tor) (ht : t + t = 0) (_ : t ≠ 0) :
      ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ u in 𝓝 t, 10000 * (z r u)^2 - z r u / 2 ≤ c * 0 := by
    refine ⟨0, le_rfl, ?_⟩
    have hlt : z r t < 1 / 20000 := by rw [z_torsion r t ht]; norm_num
    filter_upwards [(hz.tendsto t).eventually (gt_mem_nhds hlt)] with u hu
    have hnonneg : 0 ≤ z r u := sq_nonneg _
    change z r u < 1 / 20000 at hu
    nlinarith
  obtain ⟨C, hC, h⟩ := uniform_symbol K hK hgood
    (fun t => 10000 * (z r t)^2 - z r t / 2) (fun _ => 0) (by fun_prop)
    (fun _ => le_rfl) hlocal
  refine ⟨C, hC, fun R hR t => ?_⟩
  simpa only [add_zero, sub_le_iff_le_add'] using h R hR t

private lemma norm_char_sub (a b : G) (t : Tor) :
    ‖mFourier (a + b) t - mFourier a t‖ = ‖mFourier b t - 1‖ := by
  have ha : ‖mFourier a t‖ = 1 := by
    simp only [mFourier, ContinuousMap.coe_mk, norm_prod, AddCircle.fourier_apply,
      Circle.norm_coe, Finset.prod_const_one]
  rw [mFourier_add, ← mul_sub_one, norm_mul, ha, one_mul]

/-- The directions controlled by the root differences form an additive subgroup.
It contains the coordinate vectors, hence all integer directions. -/
private lemma direction_bound (S : Finset G) (hS : BasisRoots S) (d : G) :
    ∃ c : ℝ, ∀ t, ‖mFourier (d + d) t - 1‖ ≤ c * √(∑ r ∈ S, z r t) := by
  let L : AddSubgroup G :=
    { carrier := {a | ∃ c : ℝ, ∀ t, ‖mFourier (a + a) t - 1‖ ≤ c * √(∑ r ∈ S, z r t)}
      zero_mem' := by
        exact ⟨0, fun t => by simp [mFourier_zero]⟩
      add_mem' := by
        rintro a b ⟨c, hc⟩ ⟨d, hd⟩
        refine ⟨c + d, fun t => ?_⟩
        rw [add_add_add_comm a b a b, add_comm c d, add_mul]
        have h := dist_triangle (mFourier ((a + a) + (b + b)) t) (mFourier (a + a) t) 1
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_char_sub] at h
        exact h.trans (add_le_add (hd t) (hc t))
      neg_mem' := by
        rintro a ⟨c, hc⟩
        refine ⟨c, fun t => ?_⟩
        have h := norm_char_sub (-(a + a)) (a + a) t
        rw [neg_add_cancel, mFourier_zero, one_apply, norm_sub_rev] at h
        rw [← neg_add, h]
        exact hc t }
  have he (i : Fin 4) : Pi.single i 1 ∈ L := by
    refine ⟨1, fun t => ?_⟩
    rw [one_mul]
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (f := fun r => z r t) (fun r _ => sq_nonneg _) (hS i))
  change d ∈ L
  rw [← Finset.univ_sum_single d]
  apply L.sum_mem
  intro i _
  simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using L.zsmul_mem (he i) (d i)

/-- Translation on the residue classes is an involution, since twice the
translation vector is zero modulo the even sublattice. -/
private lemma translate_reps (H : Finset G) (hH : Reps H) (e : G) :
    ∃ ρ d : G → G, (∀ h, e + h = ρ h + (d h + d h)) ∧
      ∀ f : G → ℂ, ∑ h ∈ H, f (ρ h) = ∑ h ∈ H, f h := by
  choose ρ hρ using fun h => (hH (e + h)).exists
  choose d hd using fun h => (hρ h).2
  have hmem (h : G) (_ : h ∈ H) : ρ h ∈ H := (hρ h).1
  have hinv (h : G) (hh : h ∈ H) : ρ (ρ h) = h := by
    apply (hH (e + ρ h)).unique (hρ (ρ h))
    refine ⟨hh, e - d h, ?_⟩
    rw [eq_sub_of_add_eq (hd h).symm]
    abel
  refine ⟨ρ, d, hd, fun f => ?_⟩
  exact Finset.sum_nbij' ρ ρ hmem hmem hinv hinv (fun _ _ => rfl)

/-- Multiplication by a character difference turns the cell sum into a sum
of differences along even translations. -/
private lemma translated_cell_bound (S H : Finset G) (hS : BasisRoots S) (hH : Reps H) (e : G) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t, ‖mFourier e t - 1‖^2 * cellSymbol H t ≤
      A * (∑ r ∈ S, z r t) := by
  obtain ⟨ρ, d, hd, hsum⟩ := translate_reps H hH e
  choose c hc using fun h => direction_bound S hS (d h)
  refine ⟨(∑ h ∈ H, c h)^2, sq_nonneg _, fun t => ?_⟩
  have heq : (mFourier e t - 1) * (∑ h ∈ H, mFourier h t) =
      ∑ h ∈ H, (mFourier (e + h) t - mFourier (ρ h) t) := by
    rw [sub_mul, one_mul, Finset.mul_sum, Finset.sum_sub_distrib,
      hsum (fun h => mFourier h t)]
    simp only [mFourier_add]
  have hle : ‖(mFourier e t - 1) * (∑ h ∈ H, mFourier h t)‖ ≤
      (∑ h ∈ H, c h) * √(∑ r ∈ S, z r t) := by
    rw [heq, Finset.sum_mul]
    refine norm_sum_le_of_le H fun h _ => ?_
    rw [hd h, norm_char_sub]
    exact hc h t
  have hz : 0 ≤ ∑ r ∈ S, z r t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [cellSymbol, ← mul_pow, ← norm_mul]
  simpa only [mul_pow, Real.sq_sqrt hz] using pow_le_pow_left₀ (norm_nonneg _) hle 2

private lemma exists_character_ne_one (t : Tor) (ht : t ≠ 0) :
    ∃ e : G, mFourier e t ≠ 1 := by
  rw [Ne, funext_iff, not_forall] at ht
  obtain ⟨i, hi⟩ := ht
  refine ⟨Pi.single i 1, ?_⟩
  rw [mFourier_single, ← AddCircle.fourier_eval_zero (T := 1) 1,
    AddCircle.fourier_one, AddCircle.fourier_one, Ne, Circle.coe_inj]
  exact fun h => hi (AddCircle.injective_toCircle one_ne_zero h)

/-- The cell symbol is controlled uniformly by the multiplier and the root symbols. -/
theorem cell_symbol (K : Set C(Tor, ℝ)) (hK : IsCompact K) (hgood : ∀ R ∈ K, Good R)
    (S H : Finset G) (hS : BasisRoots S) (hH : Reps H) :
    ∃ C : ℝ, 0 < C ∧ ∀ R ∈ K, ∀ t, cellSymbol H t ≤ C * (R t + ∑ r ∈ S, z r t) := by
  refine uniform_symbol K hK hgood (cellSymbol H) (fun t => ∑ r ∈ S, z r t)
    (by unfold cellSymbol; fun_prop) (fun t => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
  intro t _ ht
  obtain ⟨e, he⟩ := exists_character_ne_one t ht
  obtain ⟨A, hA, hbound⟩ := translated_cell_bound S H hS hH e
  have hpos : 0 < ‖mFourier e t - 1‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) _
  obtain ⟨δ, hδ, hlt⟩ := exists_between hpos
  have hcont : Continuous (fun u => ‖mFourier e u - 1‖^2) := by fun_prop
  refine ⟨A / δ, div_nonneg hA hδ.le, ?_⟩
  filter_upwards [(hcont.tendsto t).eventually (lt_mem_nhds hlt)] with u hu
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm]
  exact (mul_le_mul_of_nonneg_right (le_of_lt hu) (show 0 ≤ cellSymbol H u from
    sq_nonneg _)).trans (hbound u)

end HalfGrid
