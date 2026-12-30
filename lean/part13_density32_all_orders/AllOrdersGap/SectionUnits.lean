-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Sec3Start

/-!
# Unit multiplication on the torus

A unit modulo the full order permutes the primitive multiples. Multiplying by
it preserves each restricted order and the sign of the primitive average.
This lets the two transverse tests use normalized representatives.
-/

@[expose] public section
noncomputable section
namespace AllOrdersGap.SectionUnits

open Real AllOrdersGap.Sec3Projections
open scoped InnerProductSpace

lemma inner_lattice {r w : E4} (hr : r ∈ D4) (hw : w ∈ P4) :
    ∃ m : ℤ, ⟪r, w⟫_ℝ = (m : ℝ) := (dual_D4 w).mpr hw r hr

lemma FPoly_add_P4 (x w : E4) (hw : w ∈ P4) : FPoly (x + w) = FPoly x := by
  unfold FPoly
  refine Finset.sum_congr rfl fun z hz => ?_
  congr 1
  have hvD : intVec z ∈ D4 := ⟨z, fun _ => rfl, Int.even_iff.mpr (Finset.mem_filter.mp hz).2.1⟩
  obtain ⟨m, hm⟩ := inner_lattice hvD hw
  rw [inner_add_right, mul_add, hm]
  have : 2 * Real.pi * ⟪intVec z, x⟫_ℝ + 2 * Real.pi * (m : ℝ) =
      2 * Real.pi * ⟪intVec z, x⟫_ℝ + (m : ℝ) * (2 * Real.pi) := by ring
  rw [this, Real.cos_add_int_mul_two_pi]

lemma FPoly_periodic_of_TorusOrder {x : E4} {n : ℕ} (hord : TorusOrder x n) :
    ∀ k₁ k₂ : ℕ, k₁ % n = k₂ % n → FPoly ((k₁ : ℝ) • x) = FPoly ((k₂ : ℝ) • x) := by
  intro k₁ k₂ hmod
  obtain ⟨q, hq⟩ := Nat.modEq_iff_dvd.mp (show k₂ ≡ k₁ [MOD n] from hmod.symm)
  have hP4_zsmul : ∀ (c : ℤ) (w : E4), w ∈ P4 → (c : ℝ) • w ∈ P4 := by
    intro c w hw
    rcases hw with ⟨wz, hwz⟩ | ⟨wz, hwz⟩
    · left; refine ⟨fun i => c * wz i, fun i => ?_⟩
      simp [hwz i]
    · by_cases hc : c % 2 = 0
      · left; refine ⟨fun i => c * wz i + c / 2, fun i => ?_⟩
        have h2 : 2 * (c / 2) = c := by omega
        have h2R : (2 : ℝ) * ((c / 2 : ℤ) : ℝ) = (c : ℝ) := by exact_mod_cast h2
        simp only [PiLp.smul_apply, smul_eq_mul, hwz i, Int.cast_add, Int.cast_mul]; linarith
      · right; refine ⟨fun i => c * wz i + (c - 1) / 2, fun i => ?_⟩
        have h2 : 2 * ((c - 1) / 2) + 1 = c := by omega
        have h2R : (2 : ℝ) * (((c - 1) / 2 : ℤ) : ℝ) + 1 = (c : ℝ) := by exact_mod_cast h2
        simp only [PiLp.smul_apply, smul_eq_mul, hwz i, Int.cast_add, Int.cast_mul]; linarith
  have hadd : (k₁ : ℝ) • x = (k₂ : ℝ) • x + (q : ℝ) • ((n : ℝ) • x) := by
    rw [smul_smul, ← add_smul]
    congr 1
    have hqR : (k₁ : ℝ) - (k₂ : ℝ) = (n : ℝ) * (q : ℝ) := by exact_mod_cast hq
    linarith
  rw [hadd, FPoly_add_P4 _ _ (hP4_zsmul q _ hord.2.1)]

lemma unit_average {n u : ℕ} {x : E4} (h : Admissible x n) (hu : u.Coprime n) :
    PrimAvg ((u : ℝ) • x) n = PrimAvg x n := by
  have hn := h.1
  obtain ⟨v, _, huv⟩ := Nat.exists_mul_mod_eq_one_of_coprime hu hn
  have hmul : u * v ≡ 1 [MOD n] := huv.trans (Nat.mod_eq_of_lt hn).symm
  have hmul' : v * u ≡ 1 [MOD n] := by rwa [mul_comm]
  have hv := Nat.coprime_of_mul_modEq_one _ hmul'
  let S := (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n)
  have hlt {k : ℕ} (hk : k ∈ S) : k < n := by
    obtain ⟨hkn, hc⟩ := Finset.mem_filter.mp hk
    refine lt_of_le_of_ne (Finset.mem_Icc.mp hkn).2 ?_
    rintro rfl
    have := hc.gcd_eq_one
    rw [Nat.gcd_self] at this
    omega
  have hmem {a : ℕ} (ha : a.Coprime n) (k : ℕ) (hk : k ∈ S) : k * a % n ∈ S := by
    have hc : Nat.Coprime (k * a % n) n :=
      (Nat.mod_modEq _ _).gcd_eq.trans (((Finset.mem_filter.mp hk).2).mul_left ha).gcd_eq_one
    have hpos : k * a % n ≠ 0 := by
      intro he
      have := hc.gcd_eq_one
      rw [he, Nat.gcd_zero_left] at this
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero hpos, (Nat.mod_lt _ h.2.1.1).le⟩, hc⟩
  have hinv {a b : ℕ} (hab : a * b ≡ 1 [MOD n]) (k : ℕ) (hk : k ∈ S) :
      (k * a % n) * b % n = k := by
    have he : (k * a % n) * b ≡ k [MOD n] := by
      apply ((Nat.mod_modEq _ _).mul_right b).trans
      rw [mul_assoc]
      simpa only [mul_one] using hab.mul_left k
    exact Nat.mod_eq_of_modEq he (hlt hk)
  unfold PrimAvg
  congr 1
  refine Finset.sum_bij' (fun k _ => k * u % n) (fun k _ => k * v % n)
    (hmem hu) (hmem hv) (hinv hmul) (hinv hmul') ?_
  intro k _
  rw [smul_smul, ← Nat.cast_mul]
  exact FPoly_periodic_of_TorusOrder h.2.1 _ _ (Nat.mod_mod _ _).symm

lemma unit_order {S : Set E4} {x : E4} {h u : ℕ}
    (hx : RestrictedOrder S x h) (hu : Nat.Coprime u h) :
    RestrictedOrder S ((u : ℝ) • x) h := by
  have he (m : ℕ) :
      (∀ v ∈ S, ∃ i : ℤ, (m : ℝ) * ⟪v,(u : ℝ) • x⟫_ℝ = (i : ℝ)) ↔ h ∣ m := by
    have he' := restricted_iff hx ((m : ℤ) * u)
    rw [← Int.natCast_mul, Int.natCast_dvd_natCast] at he'
    simpa only [Per, Int.cast_natCast, Int.cast_mul, Nat.cast_mul, mul_assoc, real_inner_smul_right]
      using he'.trans hu.symm.dvd_mul_right
  exact ⟨hx.1, (he _).mpr dvd_rfl, fun m hm hlt hm' =>
    (Nat.le_of_dvd hm ((he m).mp hm')).not_gt hlt⟩

lemma unit_obstruction {x : E4} {n u : ℕ} (hx : Obstruction x n) (hn : 4 < n)
    (hu : Nat.Coprime u n) : Obstruction ((u : ℝ) • x) n := by
  have hr := unit_order (torus_restricted hx.1.2.1) hu
  have he (m : ℕ) : (∀ v ∈ D4, ∃ q : ℤ, (m : ℝ) * ⟪v,(u : ℝ) • x⟫_ℝ = (q : ℝ)) ↔
      (m : ℝ) • (u : ℝ) • x ∈ P4 := by
    simpa only [real_inner_smul_right] using dual_D4 ((m : ℝ) • (u : ℝ) • x)
  have ht : TorusOrder ((u : ℝ) • x) n :=
    ⟨hr.1, (he _).mp hr.2.1, fun m hm hlt h => hr.2.2 m hm hlt ((he m).mpr h)⟩
  refine ⟨⟨hx.1.1,ht,?_⟩, ?_, by rw [unit_average hx.1 hu]; exact hx.2.2⟩
  · intro k hk w hw
    rw [smul_smul, ← Nat.cast_mul]
    exact hx.1.2.2 _ (hk.mul_left hu) w hw
  · rintro ⟨z,hz,_⟩
    apply ht.2.2 4 (by decide) hn
    left
    refine ⟨z, ?_⟩
    simpa using hz

lemma recover_lift {S : Set E4} {x : E4} {n u : ℕ} {c : ℝ}
    (hu : Nat.Coprime u n) (h : ProjDistSqLt S ((u : ℝ) • x) n c) :
    ProjDistSqLt S x n c := by
  obtain ⟨k,hk,z,hz,hz'⟩ := h
  refine ⟨k * u, hk.mul_left hu,z,?_,hz'⟩
  intro w hw
  simpa only [real_inner_smul_right,Nat.cast_mul,mul_assoc] using hz w hw

lemma unit_phases {h a : ℕ} {u v : Fin 3 → ℤ} {x : E4} {b : Fin 3 → Fin 4 → ℤ}
    (hu : ∀ r, (h : ℝ) * ⟪intVec (b r), x⟫_ℝ = (u r : ℝ))
    (he : ∀ r, ∃ m : ℤ, (a : ℤ) * u r = v r + (h : ℤ) * m) :
    ∀ r, ∃ m : ℤ, (h : ℝ) * ⟪intVec (b r), (a : ℝ) • x⟫_ℝ =
      (v r : ℝ) + (h : ℝ) * (m : ℝ) := by
  intro r
  obtain ⟨m,hm⟩ := he r
  refine ⟨m, ?_⟩
  rw [real_inner_smul_right, mul_left_comm, hu]
  exact_mod_cast hm

end AllOrdersGap.SectionUnits
