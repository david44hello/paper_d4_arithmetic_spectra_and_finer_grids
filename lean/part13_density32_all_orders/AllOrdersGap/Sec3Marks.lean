-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Sec3Start
public import AllOrdersGap.Sec3Step

/-!
# Marked primes along the flag

Each stage keeps the set U of unassigned primes and a lower bound valid
for multipliers that are units at every prime outside the assigned set.
The next step removes precisely the primes that can change residue at
that step. The order identity in `Step.combo` keeps all remaining primes
in the new order.
-/

@[expose] public section
noncomputable section
namespace AllOrdersGap.Sec3Projections

open scoped InnerProductSpace
open Module

/-- Exact order on any section after multiplication by g. -/
lemma Slice.restricted {x : E4} {g h : ℕ} (T : Slice ((g : ℝ) • x))
    (hh : RestrictedOrder T.S x h) : h / Nat.gcd g h = T.N := by
  have hp := Nat.gcd_pos_of_pos_left g hh.1
  have he (a : ℕ) : T.N ∣ a ↔ h ∣ a * g := by
    have H := T.ord a
    rw [per_smul,restricted_iff hh] at H
    exact_mod_cast H.symm
  rw [Nat.gcd_comm]
  apply Nat.dvd_antisymm
  · apply Nat.Coprime.dvd_of_dvd_mul_right (Nat.coprime_div_gcd_div_gcd hp)
    apply Nat.dvd_of_mul_dvd_mul_right hp
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),mul_assoc,
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
    exact (he _).mp dvd_rfl
  · apply (he _).mpr
    obtain ⟨k,hk⟩ := Nat.gcd_dvd_right h g
    conv_rhs => rhs; rw [hk]
    rw [← mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_left h g)]
    exact dvd_mul_right _ _

lemma Slice.Step.quot {y : E4} {T : Slice y} (A : T.Step) : T.N / A.l = A.next.N := by
  rw [A.prod,Nat.mul_div_cancel_left _ A.hl]
  rfl

lemma Slice.Step.first_primitive {y : E4} {T : Slice y} (A : T.Step) (hS : T.S = D4) :
    PrimitiveInP ((A.l : ℝ) • A.z) := by
  have hp := A.hl
  refine ⟨(dual_D4 _).mp ?_,smul_ne_zero (by positivity) A.ne,?_⟩
  · intro v hv
    obtain ⟨m,hm⟩ := A.integral v (hS.symm ▸ hv)
    exact ⟨m,by simpa using hm⟩
  · intro d hd hd'
    obtain ⟨m,hm⟩ := (dual_D4 _).mpr hd' A.v (hS ▸ A.hv)
    rw [real_inner_smul_right,real_inner_smul_right,A.pair,mul_one] at hm
    have h1 : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
    have h2 : 0 < (m : ℝ) := hm ▸ (by positivity : 0 < (d : ℝ)⁻¹)
    have h3 : (m : ℝ) < 1 := hm ▸ inv_lt_one_of_one_lt₀ h1
    have : 0 < m := by exact_mod_cast h2
    have : m < 1 := by exact_mod_cast h3
    omega

lemma Slice.Step.first_section {y : E4} {T : Slice y} (A : T.Step) (hS : T.S = D4) :
    A.next.S = {v ∈ D4 | ⟪v,(A.l : ℝ) • A.z⟫_ℝ = 0} := by
  change T.cut A.z = _
  have hl : (A.l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr A.hl.ne'
  ext v
  simp [Slice.cut,hS,real_inner_smul_right,hl]

lemma Slice.zero_rank {y : E4} (T : Slice y) (hd : finrank ℝ T.W = 0) :
    ∀ v ∈ T.S, v = 0 := by
  intro v hv
  have h := T.mem v hv
  rwa [Submodule.finrank_eq_zero.mp hd,Submodule.mem_bot] at h

lemma Slice.order_one {y : E4} (T : Slice y) (hd : finrank ℝ T.W = 0) : T.N = 1 := by
  have h : Per T.S y 1 := fun v hv => ⟨0,by simp [T.zero_rank hd v hv]⟩
  have h1 : T.N ∣ 1 := by exact_mod_cast (T.ord 1).mp h
  exact Nat.eq_one_of_dvd_one h1

variable {x : E4} {n g : ℕ} {P U : Finset ℕ}

structure Marks (n g : ℕ) (P : Finset ℕ) : Prop where
  sub : P ⊆ largePrimes n
  card : P.card ≤ 4
  eq : g = ∏ p ∈ n.primeFactors \ P, p

lemma Marks.prime (M : Marks n g P) {p : ℕ} (hp : p ∈ P) : Nat.Prime p :=
  Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (M.sub hp)).1

lemma Marks.free (M : Marks n g P) {p : ℕ} (hp : p ∈ P) : ¬ p ∣ g := by
  rw [← (M.prime hp).coprime_iff_not_dvd, M.eq]
  apply Nat.Coprime.prod_right
  intro q hq
  obtain ⟨hq,hnot⟩ := Finset.mem_sdiff.mp hq
  exact (Nat.coprime_primes (M.prime hp) (Nat.prime_of_mem_primeFactors hq)).mpr
    (fun he => hnot (he ▸ hp))

/-- U contains exactly the primes still unassigned. -/
structure Stage (x : E4) (n g : ℕ) (P : Finset ℕ) (T : Slice ((g : ℝ) • x))
    (U : Finset ℕ) (c : ℝ) : Prop where
  sub : U ⊆ P
  dvd : ∀ p ∈ U, p ∣ T.N
  safe : SafeGe T.S x n (P \ U) c

variable {T : Slice ((g : ℝ) • x)} {c : ℝ}

lemma Stage.start (M : Marks n g P) (ha : Admissible x n)
    (hg : 0 < g) (hd : g ∣ n) :
    Stage x n g P (startSlice ha.2.1 hg hd) P (1/8) := by
  refine ⟨Finset.Subset.refl _,?_,?_⟩
  · intro p hp
    have hn := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (M.sub hp)).1
    have h := (M.prime hp).coprime_iff_not_dvd.mpr (M.free hp)
    apply h.dvd_of_dvd_mul_right
    change p ∣ n / g * g
    rwa [Nat.div_mul_cancel hd]
  · rw [Finset.sdiff_self]
    exact startSafe ha

lemma Stage.advance (H : Stage x n g P T U c) (M : Marks n g P) (ho : TorusOrder x n)
    (Z : T.Step) : ∃ (j : ℕ) (V : Finset ℕ), U.card = j + V.card ∧
      Stage x n g P Z.next V (c - ((1 + j : ℕ) : ℝ) ^ 2 * ‖Z.z‖ ^ 2 / 4) := by
  let A := U.filter (fun p : ℕ => ¬ (p : ℤ) ∣ (g : ℤ) * Z.u)
  have hAU : A ⊆ U := Finset.filter_subset _ _
  have hAP := hAU.trans H.sub
  refine ⟨A.card,U \ A,?_,(Finset.sdiff_subset.trans H.sub),?_,?_⟩
  · rw [Finset.card_sdiff_of_subset hAU]
    have := Finset.card_le_card hAU
    omega
  · intro p hp
    obtain ⟨hU,hnot⟩ := Finset.mem_sdiff.mp hp
    have hpP := H.sub hU
    have hgu : (p : ℤ) ∣ (g : ℤ) * Z.u := by
      by_contra h
      exact hnot (Finset.mem_filter.mpr ⟨hU,h⟩)
    have hg' : ¬ (p : ℤ) ∣ (g : ℤ) := by exact_mod_cast M.free hpP
    have hu := ((Nat.prime_iff_prime_int.mp (M.prime hpP)).dvd_or_dvd hgu).resolve_left hg'
    have hN : (p : ℤ) ∣ T.N := by exact_mod_cast H.dvd _ hU
    obtain ⟨a,b,he⟩ := Z.combo
    have hd : (p : ℤ) ∣ (Z.d : ℤ) := by
      rw [he]
      exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hN _)
    change p ∣ Z.d
    exact_mod_cast hd
  · have he : P \ (U \ A) = (P \ U) ∪ A := by
      ext p
      simp only [Finset.mem_sdiff,Finset.mem_union]
      exact ⟨fun ⟨hp,h⟩ => or_iff_not_imp_left.mpr fun hn => by
          by_contra hna
          exact h ⟨by tauto,hna⟩,
        fun h => h.elim (fun h => ⟨h.1,fun k => h.2 k.1⟩)
          (fun h => ⟨hAP h,fun k => k.2 h⟩)⟩
    rw [he]
    refine roundStep ho T.sub Z.pair_ne Z.split Z.ph (hAP.trans M.sub)
      ((Finset.card_le_card hAP).trans M.card)
      (fun p hp => (Finset.mem_filter.mp hp).2) ?_ H.safe
    intro p hp hnot
    by_cases hP : p ∈ P
    · have hU : p ∈ U := by
        by_contra h
        exact hnot (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hP,h⟩))
      by_contra h
      exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hU,h⟩))
    · have hd : p ∣ g := by
        rw [M.eq]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mpr ⟨hp,hP⟩)
      exact dvd_mul_of_dvd_left (by exact_mod_cast hd) _

lemma Stage.bound (H : Stage x n g P T U c) : ProjDistSqGe T.S x n c := by
  intro k hk
  apply H.safe k
  intro p hp _ h
  have h1 := Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hp)
  rw [hk.gcd_eq_one] at h1
  exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one h1

lemma Stage.product (H : Stage x n g P T U c) (M : Marks n g P) : (∏ p ∈ U, p) ∣ T.N :=
  Finset.prod_primes_dvd _ (fun _ hp => (M.prime (H.sub hp)).prime) H.dvd

lemma Stage.witness (H : Stage x n g P T U c) (M : Marks n g P) (ho : TorusOrder x n)
    (hU : 0 < U.card) :
    ∃ h : ℕ, RestrictedOrder T.S x h ∧ ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ p ∣ h := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hU
  have hper : Per T.S x n := by
    intro v hv
    simpa only [Int.cast_natCast] using (torus_restricted ho).2.1 v (T.sub hv)
  obtain ⟨d,hd⟩ := restricted_exists ho.1 hper
  refine ⟨d,hd,p,M.prime (H.sub hp),(Finset.mem_filter.mp (M.sub (H.sub hp))).2,?_⟩
  apply dvd_trans (H.dvd p hp)
  rw [← T.restricted hd]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

lemma Stage.finish (H : Stage x n g P T U c) (M : Marks n g P) (hd : finrank ℝ T.W = 0) :
    U.card = 0 ∧ c ≤ 0 := by
  constructor
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have h := H.dvd p hp
    rw [T.order_one hd] at h
    exact (M.prime (H.sub hp)).not_dvd_one h
  · have h := H.bound 1 (Nat.coprime_one_left _) 0 (fun v hv => ⟨0,by simp [T.zero_rank hd v hv]⟩)
    simpa using h

lemma Stage.two (H : Stage x n g P T U c) (M : Marks n g P) (hU : U.card = 2) :
    35 ≤ T.N := by
  apply le_trans _ (Nat.le_of_dvd T.pos (H.product M))
  obtain ⟨p,q,hpq,he⟩ := Finset.card_eq_two.mp hU
  have hp : p ∈ P := H.sub (by rw [he]; simp)
  have hq : q ∈ P := H.sub (by rw [he]; simp)
  have hp5 := (Finset.mem_filter.mp (M.sub hp)).2
  have hq5 := (Finset.mem_filter.mp (M.sub hq)).2
  have h6 (r : ℕ) (hr : r ∈ P) : r ≠ 6 := by
    intro h
    have hpr := M.prime hr
    rw [h] at hpr
    norm_num at hpr
  rw [he,Finset.prod_pair hpq]
  have := h6 p hp
  have := h6 q hq
  rcases lt_or_gt_of_ne hpq with h|h
  · exact Nat.mul_le_mul hp5 (show 7 ≤ q by omega)
  · exact Nat.mul_le_mul (show 7 ≤ p by omega) hq5

end AllOrdersGap.Sec3Projections
