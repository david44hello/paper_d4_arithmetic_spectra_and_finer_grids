-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HalfGrid.Basic
public import HalfGrid.Config
@[expose] public section

namespace HalfGrid
noncomputable section
open Filter
open scoped Classical Topology

theorem regular_injective (X : Config) (ε : ℝ) (hε : ε < Real.sqrt 2)
    (h : ∀ i, Regular ε X i) : Function.Injective X.pos := by
  intro i j hij
  by_contra hne
  have hle := (h j).1 i hne
  rw [hij, dist_self] at hle
  exact (sub_pos.mpr hε).not_ge hle

private theorem regular_translate {X : Config} {ε : ℝ} {i : X.Site}
    (T : Equiv.Perm X.Site) (v : E) (ht : ∀ x, X.pos (T x) = X.pos x + v)
    (hi : Regular ε X i) : Regular ε X (T i) := by
  obtain ⟨hl, S, hc, hu⟩ := hi
  refine ⟨?_, S.image T, (Finset.card_image_of_injective _ T.injective).trans hc, ?_⟩
  · intro y
    obtain ⟨j, rfl⟩ := T.surjective y
    intro hne
    rw [ht, ht, dist_add_right]
    exact hl j (fun h => hne (congrArg T h))
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    rw [ht, ht, dist_add_right]
    exact ⟨T.injective.ne (hu j hj).1, (hu j hj).2⟩

private theorem shift_add (b : Fin 4 → E) (s t : G) :
    latticeShift b (s + t) = latticeShift b s + latticeShift b t := by
  simp only [latticeShift, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]

/-- Regularity is constant on each motif class, including for repeated points. -/
private theorem regular_class {X : Config} {ε : ℝ} {m : ℕ}
    {b : Fin 4 → E} {p : Fin m → E} {e : Fin m × G ≃ X.Site}
    (he : ∀ j n, X.pos (e (j, n)) = p j + latticeShift b n)
    (j : Fin m) (s t : G) (h : Regular ε X (e (j, s))) : Regular ε X (e (j, t)) := by
  let T := (e.symm.trans ((Equiv.refl (Fin m)).prodCongr (Equiv.addRight (t - s)))).trans e
  have ht (l : Fin m) (n : G) : T (e (l, n)) = e (l, n + (t - s)) := by
    simp [T]
  have hv (x : X.Site) : X.pos (T x) = X.pos x + latticeShift b (t - s) := by
    obtain ⟨⟨l, n⟩, rfl⟩ := e.surjective x
    rw [ht, he, he, shift_add, add_assoc]
  have h' := regular_translate T _ hv h
  rwa [ht, add_sub_cancel] at h'

private theorem split_index (n : G) :
    ∃ (r : Fin 4 → Fin 2) (q : G), n = (fun i => (r i : ℤ)) + (q + q) := by
  refine ⟨fun i => ⟨(n i % 2).toNat, by omega⟩, fun i => n i / 2, ?_⟩
  funext i
  simp only [Pi.add_apply]
  omega

/-- Retain the motif index and four parity bits, and send the quotient index to
a bad motif class. Doubling the new position recovers the old one up to an error
from a finite set, so the new position stays in every sufficiently large window. -/
private theorem bad_class_bound {X : Config} {ε : ℝ} {m : ℕ}
    {b : Fin 4 → E} {p : Fin m → E} {e : Fin m × G ≃ X.Site}
    (he : ∀ j n, X.pos (e (j, n)) = p j + latticeShift b n)
    (j : Fin m) (hbad : ∀ n, ¬ Regular ε X (e (j, n))) :
    ∀ᶠ r : ℝ in atTop, (X.window r).card ≤ Fintype.card (Fin m × (Fin 4 → Fin 2)) *
      ((X.window r).filter fun i => ¬ Regular ε X i).card := by
  choose a q hq using split_index
  let err (c : Fin m × (Fin 4 → Fin 2)) :=
    (p j + p j) - (p c.1 + latticeShift b (fun i => (c.2 i : ℤ)))
  have hpos (l : Fin m) (n : G) :
      X.pos (e (j, q n)) + X.pos (e (j, q n)) = X.pos (e (l, n)) + err (l, a n) := by
    rw [he, he]
    conv_rhs =>
      lhs
      rw [hq n, shift_add, shift_add]
    dsimp [err]
    abel
  let encode (x : Fin m × G) := ((x.1, a x.2), e (j, q x.2))
  have hinj : Function.Injective encode := by
    rintro ⟨l, n⟩ ⟨l', n'⟩ h
    simp only [encode, Prod.mk.injEq, e.injective.eq_iff] at h
    exact Prod.ext h.1.1 ((hq n).trans (by rw [h.1.2, h.2.2, ← hq n']))
  have hlarge : ∀ᶠ r : ℝ in atTop, ∀ c, ‖err c‖ < r :=
    eventually_all.2 fun _ => eventually_gt_atTop _
  filter_upwards [hlarge] with r hr
  rw [← Finset.card_univ, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (encode ∘ e.symm) ?_ (hinj.comp e.symm.injective).injOn
  intro x hx
  obtain ⟨⟨l, n⟩, rfl⟩ := e.surjective x
  rw [Function.comp_apply, e.symm_apply_apply]
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, hbad _⟩⟩
  apply Config.mem_window.mpr
  change ‖X.pos (e (j, q n))‖ < r
  have hlt := (norm_add_le _ _).trans_lt (add_lt_add (Config.mem_window.mp hx) (hr (l, a n)))
  rw [← hpos, ← two_smul ℝ, norm_smul_of_nonneg (by norm_num)] at hlt
  linarith

/-- A vanishing proportion of irregular occurrences along expanding balls forces
regularity everywhere in a periodic configuration. -/
theorem periodic_regular (X : Config) (hp : X.Periodic) (ε : ℝ) (R : ℕ → ℝ)
    (hR : Tendsto R atTop atTop)
    (hb : Tendsto (fun k => (((X.window (R k)).filter fun i => ¬ Regular ε X i).card : ℝ) /
      (X.window (R k)).card) atTop (𝓝 0)) : ∀ i, Regular ε X i := by
  obtain ⟨b, m, p, e, _, he⟩ := hp
  intro i
  obtain ⟨⟨j, n⟩, rfl⟩ := e.surjective i
  by_contra h
  have hbad (s : G) : ¬ Regular ε X (e (j, s)) := fun hs => h (regular_class he j s n hs)
  have hcount := hR.eventually (bad_class_bound he j hbad)
  have hmem := hR.eventually (eventually_gt_atTop ‖X.pos (e (j, n))‖)
  have hsmall := hb.const_mul (Fintype.card (Fin m × (Fin 4 → Fin 2)) : ℝ)
  rw [mul_zero] at hsmall
  obtain ⟨k, hk, hi, hlt⟩ :=
    (hcount.and (hmem.and (hsmall.eventually (gt_mem_nhds zero_lt_one)))).exists
  have hpos : 0 < ((X.window (R k)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, Config.mem_window.mpr hi⟩
  rw [← mul_div_assoc, div_lt_iff₀ hpos, one_mul] at hlt
  exact hlt.not_ge (by exact_mod_cast hk)

end
end HalfGrid
