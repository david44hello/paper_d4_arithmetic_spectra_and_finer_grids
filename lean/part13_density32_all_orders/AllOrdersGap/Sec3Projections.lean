-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Statements
public import AllOrdersGap.Sec3Marks
public import AllOrdersGap.Sec3Det
public import AllOrdersGap.Sec3Rows
public import AllOrdersGap.Sec3Hermite
public import AllOrdersGap.Sec3Rank
public import AllOrdersGap.Sec2Planar
public import AllOrdersGap.Sec2Transverse
public import AllOrdersGap.Sec3VertexLP

/-!
# Section 3: Four Successive Orthogonal Projections & Preliminary Order Bounds

Given the lattice minima, planar bounds, phase exclusions and §2 transverse
estimate, constructs four perpendicular steps on `L = P + ℤ gx`, proves
the reverse rounding and unassigned-prime properties, and uses
`Sec3VertexLP` to deduce the preliminary bounds of §3.
- `(largePrimes n).card ≤ 3` (no 4 distinct primes ≥ 5 divide `n`)
- `m < 440` when `largePrimes n = ∅`
- `m * p < 440` for every `p ∈ largePrimes n`
- `m * p * q < 1100` for distinct `p, q ∈ largePrimes n`
- `m * p * q * r < 2200` for distinct `p, q, r ∈ largePrimes n` (ruling out `j₁ = 0` via
  `385 ≤ N^{3/4} < 2400^{3/4} < 385`)
- For §4: `k = 3, N ≥ 1500 → j₁ = 1` and `k = 2, N ≥ 880 → j₁ = 0`.
-/

@[expose] public section
noncomputable section

namespace AllOrdersGap.Sec3Projections

open Real AllOrdersGap.Sec2Planar AllOrdersGap.Sec3VertexLP
open scoped InnerProductSpace BigOperators

/-- Data produced by the §3 four-successive-projection construction on `L = P + ℤ gx`. -/
structure FourProjData (x : E4) (n : ℕ) (Pset : Finset ℕ) where
  g : ℕ
  hg_eq : g = ∏ p ∈ n.primeFactors \ Pset, p
  hg_dvd : g ∣ n
  N : ℕ
  hN_eq : N = n / g
  a : Fin 4 → ℝ
  j : Fin 4 → ℕ
  ha_pos : ∀ i, 0 < a i
  hdet : 4 * (N : ℝ) ^ 2 * (a 0 * a 1 * a 2 * a 3) = 1
  hfeas : Feasible j a
  hj_sum : ∑ i : Fin 4, j i = Pset.card
  ha0_min : a 0 ≤ 1 / Real.sqrt (N : ℝ)
  ha1_min : (a 1) ^ 3 ≤ 1 / (2 * ((N : ℝ) ^ 2 * a 0))
  ha2_hi : (a 2) ^ 2 ≤ 1 / (3 * ((N : ℝ) ^ 2 * a 0) * a 1)
  w : E4
  l : ℕ
  hw_prim : PrimitiveInP w
  hl_pos : 0 < l
  hl_dvd : l ∣ N
  ha0_w : a 0 = ‖w‖ ^ 2 / (l : ℝ) ^ 2
  hfirst_round : ProjDistSqGe {v ∈ D4 | ⟪v, w⟫_ℝ = 0} x n (1 / 8 - ((1 + j 0 : ℕ) : ℝ) ^ 2 * a 0 / 4)
  hres_div : ∀ h : ℕ, RestrictedOrder {v ∈ D4 | ⟪v, w⟫_ℝ = 0} x h → h / Nat.gcd g h = N / l
  hunassigned_dvd_Nl : ∃ Uset : Finset ℕ, Uset ⊆ Pset ∧ Uset.card = Pset.card - j 0 ∧
    (∏ p ∈ Uset, p) ∣ N / l
  hB1_area : j 1 = 0 → Pset.card - j 0 = 2 → (N : ℝ) ^ 2 * a 0 * a 1 ≥ 3 * 35 ^ 2 / 4

/-- Assemble the flag in a full-dimensional initial section. Each stage
records both the remaining primes and the lower bound for all phase lifts. -/
private theorem from_steps
    (hG : G_LatticeMinBounds) (hAV : AV_Rank12AndScalarMean) (hAVr : AV_RootPhaseExclusions)
    {x : E4} {n g : ℕ} {P : Finset ℕ} (hobs : Obstruction x n)
    (hTrans : ∀ w : E4, PrimitiveInP w →
      ProjDistSqLt {v ∈ D4 | ⟪v, w⟫_ℝ = 0} x n (31 / 250))
    (M : Marks n g P) (hg : g ∣ n) {T : Slice ((g : ℝ) • x)}
    (hS : T.S = D4) (hN : T.N = n / g) (h4 : Module.finrank ℝ T.W = 4)
    (H : Stage x n g P T P (1/8)) : Nonempty (FourProjData x n P) := by
  obtain ⟨A⟩ := T.step (by omega)
  have h3 := A.dim (m := 3) h4
  obtain ⟨B⟩ := A.next.step (by omega)
  have h2 := B.dim (m := 2) h3
  obtain ⟨C⟩ := B.next.step (by omega)
  have h1 := C.dim (m := 1) h2
  obtain ⟨D⟩ := C.next.step (by omega)
  have h0 := D.dim (m := 0) h1
  have ha := sq_pos_of_pos (norm_pos_iff.mpr A.ne)
  have hb := sq_pos_of_pos (norm_pos_iff.mpr B.ne)
  have hc := sq_pos_of_pos (norm_pos_iff.mpr C.ne)
  have hd := sq_pos_of_pos (norm_pos_iff.mpr D.ne)
  have hdet := stepDet A B C D hS h4
  obtain ⟨ha0,ha1,ha2,hsum⟩ := minimum_bounds (Nat.cast_pos.mpr T.pos) ha hb hc hd hdet
    (hermite4 hG A B C D) (hermite3 hG B C D) (hermite2 hG C D)
  have ho := hobs.1.2.1
  obtain ⟨i,U,hi,HU⟩ := H.advance M ho A
  obtain ⟨j,V,hj,HV⟩ := HU.advance M ho B
  obtain ⟨k,W,hk,HW⟩ := HV.advance M ho C
  obtain ⟨l,R,hl,HR⟩ := HW.advance M ho D
  obtain ⟨hR,hr⟩ := HR.finish M h0
  have hw := A.first_primitive hS
  have hsec := A.first_section hS
  have ht := hTrans _ hw
  rw [← hsec] at ht
  obtain ⟨q,hq,z,hz,hlt⟩ := ht
  have ht1 := (HU.bound q hq z hz).trans_lt hlt
  have ht2 : ProjDistSqLe B.next.S x n (if 0 < k+l then 19/180 else 17/144) := by
    split
    · exact rankTwoPrime (T := B.next) hobs hAV hAVr h2 (HV.witness M ho (by omega))
    · exact rankTwo (T := B.next) hobs hAV hAVr h2
  have ht3 : ProjDistSqLe C.next.S x n (if 0 < l then 1/50 else 1/16) := by
    split
    · exact rankOnePrime (T := C.next) hobs hAV hAVr h1 (HW.witness M ho (by omega))
    · exact rankOne (T := C.next) hobs hAV hAVr h1
  have hf := rows_feasible ht1 (dist_le_of_bounds HV.bound ht2) (dist_le_of_bounds HW.bound ht3)
    hr (A.successive B.toShort) (B.successive C.toShort) (C.successive D.toShort) hsum
  refine ⟨{
    g := g, hg_eq := M.eq, hg_dvd := hg, N := T.N, hN_eq := hN
    a := ![‖A.z‖ ^ 2,‖B.z‖ ^ 2,‖C.z‖ ^ 2,‖D.z‖ ^ 2], j := ![i,j,k,l]
    ha_pos := ?_, hdet := hdet, hfeas := hf, hj_sum := ?_
    ha0_min := ha0, ha1_min := ha1, ha2_hi := ha2
    w := (A.l : ℝ) • A.z, l := A.l, hw_prim := hw, hl_pos := A.hl
    hl_dvd := ⟨A.d,A.prod⟩, ha0_w := ?_, hfirst_round := ?_, hres_div := ?_
    hunassigned_dvd_Nl := ?_, hB1_area := ?_ }⟩
  · intro r
    fin_cases r
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · simp only [Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    omega
  · change ‖A.z‖ ^ 2 = _
    have hl' : (A.l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr A.hl.ne'
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    field_simp
  · rw [← hsec]
    exact HU.bound
  · rw [← hsec,A.quot]
    exact fun _ h => A.next.restricted h
  · rw [A.quot]
    refine ⟨U,HU.sub,?_,HU.product M⟩
    change U.card = P.card - i
    omega
  · change j = 0 → P.card - i = 2 → _
    intro hj0 hu
    have h35 := HV.two M (by omega)
    exact section_area hc hd hdet (stepArea C D h2) (by exact_mod_cast h35)

/-- Existence of the §3 four-successive-projection data on `L = P + ℤ gx` for any obstruction
`(x, n)` and marked prime subset `Pset ⊆ largePrimes n` with `Pset.card ≤ 4`, given
`G_LatticeMinBounds`, `AV_Rank12AndScalarMean`, `AV_RootPhaseExclusions`, and the §2
transverse bound `d_S^2(x) < 31/250`. -/
theorem exists_fourProjData
    (hG : G_LatticeMinBounds) (hAV : AV_Rank12AndScalarMean) (hAVr : AV_RootPhaseExclusions)
    (hTrans : ∀ (x : E4) (n : ℕ), Obstruction x n → ∀ w : E4, PrimitiveInP w →
      ProjDistSqLt {v ∈ D4 | ⟪v, w⟫_ℝ = 0} x n (31 / 250))
    {x : E4} {n : ℕ} (hobs : Obstruction x n)
    {Pset : Finset ℕ} (hPsub : Pset ⊆ largePrimes n) (hPcard : Pset.card ≤ 4) :
    Nonempty (FourProjData x n Pset) := by
  let g := ∏ p ∈ n.primeFactors \ Pset, p
  have hg : 0 < g := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos
  have hd : g ∣ n := Finset.prod_primes_dvd _
    (fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).prime)
    (fun _ hp => Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)
  have M : Marks n g Pset := ⟨hPsub,hPcard,rfl⟩
  refine from_steps hG hAV hAVr hobs (hTrans x n hobs) M hd
    (T := startSlice hobs.1.2.1 hg hd) rfl rfl ?_ (Stage.start M hobs.1 hg hd)
  change Module.finrank ℝ (⊤ : Submodule ℝ E4) = 4
  simp [E4]

/-! ## Exact Arithmetic Helpers for `N = (n / rad n) * ∏ p ∈ Pset, p` -/

lemma rad_split_of_subset {n : ℕ} {Pset : Finset ℕ} (hPsub : Pset ⊆ n.primeFactors) :
    rad n = (∏ p ∈ n.primeFactors \ Pset, p) * (∏ p ∈ Pset, p) := by
  unfold rad
  exact (Finset.prod_sdiff (f := fun p : ℕ => p) hPsub).symm

lemma N_eq_m_mul_prod {n : ℕ} (hn : 0 < n) {Pset : Finset ℕ} (hPsub : Pset ⊆ n.primeFactors) :
    n / (∏ p ∈ n.primeFactors \ Pset, p) = (n / rad n) * (∏ p ∈ Pset, p) := by
  set g := ∏ p ∈ n.primeFactors \ Pset, p
  set M := ∏ p ∈ Pset, p
  have hrad_eq : rad n = g * M := rad_split_of_subset hPsub
  have hrad_dvd : rad n ∣ n := rad_dvd n hn
  have hg_pos : 0 < g := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos
  have hM_pos : 0 < M := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (hPsub hp)).pos
  have h1 : n = (n / rad n) * rad n := (Nat.div_mul_cancel hrad_dvd).symm
  have h2 : n = g * ((n / rad n) * M) := calc
    n = (n / rad n) * rad n := h1
    _ = (n / rad n) * (g * M) := by rw [hrad_eq]
    _ = g * ((n / rad n) * M) := by ring
  conv_lhs => rw [h2]
  exact Nat.mul_div_cancel_left _ hg_pos

/-- Helper: `4 * N² * ∏ a_i = 1` and `1 / B² < 4 * ∏ a_i` imply `N < B`. -/
lemma nat_lt_of_det_and_lp {N B : ℕ} {a : Fin 4 → ℝ}
    (hdet : 4 * (N : ℝ) ^ 2 * (a 0 * a 1 * a 2 * a 3) = 1)
    (hlp : (1 : ℝ) / ((B : ℝ) ^ 2) < 4 * (a 0 * a 1 * a 2 * a 3)) (hB : 0 < B) :
    N < B := by
  have hBR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hprod_pos : 0 < 4 * (a 0 * a 1 * a 2 * a 3) := lt_trans (by positivity) hlp
  have hN2 : (N : ℝ) ^ 2 < (B : ℝ) ^ 2 := by
    have hmul : (N : ℝ) ^ 2 * (1 / (B : ℝ) ^ 2) < (N : ℝ) ^ 2 * (4 * (a 0 * a 1 * a 2 * a 3)) := by
      by_cases hN0 : N = 0
      · subst hN0; simp at hdet
      · have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))
        exact mul_lt_mul_of_pos_left hlp hNpos
    have hrhs : (N : ℝ) ^ 2 * (4 * (a 0 * a 1 * a 2 * a 3)) = 1 := by linarith
    rw [hrhs, mul_one_div, div_lt_one (sq_pos_of_pos hBR)] at hmul
    exact hmul
  have hNR : (N : ℝ) < (B : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  exact_mod_cast hNR

/-- Product of 4 distinct primes ≥ 5 is at least `5 * 7 * 11 * 13 = 5005`. -/
lemma prod_four_large_primes_ge {Pset : Finset ℕ}
    (hP : ∀ p ∈ Pset, Nat.Prime p ∧ 5 ≤ p) (hcard : Pset.card = 4) :
    5005 ≤ ∏ p ∈ Pset, p := by
  let L := Pset.sort (· ≤ ·)
  have hlen : L.length = 4 := by rw [Finset.length_sort, hcard]
  have hsorted : L.Pairwise (· < ·) := by
    have h1 := Pset.pairwise_sort (· ≤ ·)
    have hnd := Pset.sort_nodup (· ≤ ·)
    exact (h1.and hnd).imp fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
  have hprod_eq : ∏ p ∈ Pset, p = L.prod := by
    have htf : L.toFinset = Pset := by ext x; simp [L]
    rw [← htf, List.prod_toFinset _ (Pset.sort_nodup (· ≤ ·))]; simp [L]
  rw [hprod_eq]
  rcases List.length_eq_four.mp hlen with ⟨a, b, c, d, hL⟩
  rw [hL] at hsorted ⊢
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hsorted
  rcases hsorted with ⟨⟨hab, _, _⟩, ⟨hbc, _⟩, hcd⟩
  have hmem : ∀ x ∈ ([a, b, c, d] : List ℕ), Nat.Prime x ∧ 5 ≤ x := fun x hx => by
    have : x ∈ L := by rw [hL]; exact hx
    exact hP x ((Finset.mem_sort (· ≤ ·)).mp this)
  have ha := hmem a (by simp)
  have hb := hmem b (by simp)
  have hc := hmem c (by simp)
  have hd := hmem d (by simp)
  have hnot : ∀ x : ℕ, Nat.Prime x → x ≠ 6 ∧ x ≠ 8 ∧ x ≠ 9 ∧ x ≠ 10 ∧ x ≠ 12 := fun x hx =>
    ⟨by rintro rfl; norm_num at hx, by rintro rfl; norm_num at hx,
     by rintro rfl; norm_num at hx, by rintro rfl; norm_num at hx,
     by rintro rfl; norm_num at hx⟩
  have hnb := hnot b hb.1; have hnc := hnot c hc.1; have hnd' := hnot d hd.1
  have ha5 : 5 ≤ a := ha.2
  have hb7 : 7 ≤ b := by omega
  have hc11 : 11 ≤ c := by omega
  have hd13 : 13 ≤ d := by omega
  simp only [List.prod_cons, List.prod_nil, mul_one]
  exact Nat.mul_le_mul ha5 (Nat.mul_le_mul hb7 (Nat.mul_le_mul hc11 hd13))

/-- Four-mark exclusion given the minima, phase estimates and transverse bound. -/
theorem card_largePrimes_le_three
    (hG : G_LatticeMinBounds) (hAV : AV_Rank12AndScalarMean) (hAVr : AV_RootPhaseExclusions)
    (hTrans : ∀ (x : E4) (n : ℕ), Obstruction x n → ∀ w : E4, PrimitiveInP w →
      ProjDistSqLt {v ∈ D4 | ⟪v, w⟫_ℝ = 0} x n (31 / 250))
    {x : E4} {n : ℕ} (hobs : Obstruction x n) :
    (largePrimes n).card ≤ 3 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨P4set, hP4sub, hP4card⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ (largePrimes n).card)
  obtain ⟨D⟩ := exists_fourProjData hG hAV hAVr hTrans hobs hP4sub hP4card.le
  have hlp := bound_k4 (D.hj_sum.trans hP4card) D.hfeas
  have hN_lt : D.N < 5005 := nat_lt_of_det_and_lp D.hdet hlp (by norm_num)
  have hn_pos : 0 < n := hobs.1.2.1.1
  have hP4_pf : P4set ⊆ n.primeFactors := hP4sub.trans (Finset.filter_subset _ _)
  have hN_eq : D.N = (n / rad n) * (∏ p ∈ P4set, p) := by
    rw [D.hN_eq, D.hg_eq]; exact N_eq_m_mul_prod hn_pos hP4_pf
  have hm_ge1 : 1 ≤ n / rad n := Nat.div_pos (rad_le n hn_pos)
    (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hprod_ge : 5005 ≤ ∏ p ∈ P4set, p := prod_four_large_primes_ge
    (fun p hp => let hm := Finset.mem_filter.mp (hP4sub hp); ⟨Nat.prime_of_mem_primeFactors hm.1, hm.2⟩)
    hP4card
  have hN_ge : 5005 ≤ D.N := by rw [hN_eq]; nlinarith
  omega

/-- With the minima, phase estimates and transverse bound, deduce `m < 440` (when `k = 0`), `mp < 440`, `mpq < 1100`,
and `mpqr < 2200` (with `j₁ = 0` ruled out at `k = 3`). -/
theorem preliminary_order_bounds
    (hG : G_LatticeMinBounds) (hAV : AV_Rank12AndScalarMean) (hAVr : AV_RootPhaseExclusions)
    (hTrans : ∀ (x : E4) (n : ℕ), Obstruction x n → ∀ w : E4, PrimitiveInP w →
      ProjDistSqLt {v ∈ D4 | ⟪v, w⟫_ℝ = 0} x n (31 / 250))
    {x : E4} {n : ℕ} (hobs : Obstruction x n) :
    let m := n / rad n
    (largePrimes n = ∅ → m < 440) ∧
    (∀ p ∈ largePrimes n, m * p < 440) ∧
    (∀ p ∈ largePrimes n, ∀ q ∈ largePrimes n, p ≠ q → m * p * q < 1100) ∧
    (∀ p ∈ largePrimes n, ∀ q ∈ largePrimes n, ∀ r ∈ largePrimes n,
      p ≠ q → p ≠ r → q ≠ r → m * p * q * r < 2200) := by
  intro m
  have hn_pos : 0 < n := hobs.1.2.1.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- k = 0: weaken feasible (0,0,0,0) to (1,0,0,0)
    intro hempty
    obtain ⟨D⟩ := exists_fourProjData hG hAV hAVr hTrans hobs (Finset.empty_subset _) (by simp)
    have hj0 : D.j = ![0, 0, 0, 0] := by
      have hs := D.hj_sum; simp only [Finset.card_empty, Fin.sum_univ_four] at hs
      ext i; fin_cases i <;> simp <;> omega
    -- Feasible ![0,0,0,0] a implies Feasible ![1,0,0,0] a (increasing w0 from 1 to 4 leaves RHS unchanged!)
    have hfeas1000 : Feasible ![1, 0, 0, 0] D.a := by
      intro r
      have hr := D.hfeas r
      rw [hj0] at hr
      have ha0 := (D.ha_pos 0).le
      fin_cases r <;>
        simp only [lpRhs, lpMat, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hr ⊢ <;> norm_num at hr ⊢ <;> linarith
    have hlp := bound_k1 (j := ![1, 0, 0, 0]) (by decide) hfeas1000
    have hN_lt : D.N < 440 := nat_lt_of_det_and_lp D.hdet hlp (by norm_num)
    have hN_eq : D.N = m := by
      rw [D.hN_eq, D.hg_eq]
      simpa [m] using N_eq_m_mul_prod hn_pos (Finset.empty_subset _)
    omega
  · -- k = 1: mp < 440
    intro p hp
    have hsub : {p} ⊆ largePrimes n := Finset.singleton_subset_iff.mpr hp
    obtain ⟨D⟩ := exists_fourProjData hG hAV hAVr hTrans hobs hsub (by simp)
    have hlp := bound_k1 (D.hj_sum.trans (by simp)) D.hfeas
    have hN_lt : D.N < 440 := nat_lt_of_det_and_lp D.hdet hlp (by norm_num)
    have hN_eq : D.N = m * p := by
      rw [D.hN_eq, D.hg_eq]
      simpa [m] using N_eq_m_mul_prod hn_pos (hsub.trans (Finset.filter_subset _ _))
    omega
  · -- k = 2: mpq < 1100
    intro p hp q hq hpq
    have hsub : {p, q} ⊆ largePrimes n := by
      intro r hr; rcases Finset.mem_insert.mp hr with rfl | h
      · exact hp
      · rw [Finset.mem_singleton.mp h]; exact hq
    have hcard : ({p, q} : Finset ℕ).card = 2 := Finset.card_pair hpq
    obtain ⟨D⟩ := exists_fourProjData hG hAV hAVr hTrans hobs hsub (by omega)
    have hlp := bound_k2 (D.hj_sum.trans hcard) D.hfeas
    have hN_lt : D.N < 1100 := nat_lt_of_det_and_lp D.hdet hlp (by norm_num)
    have hN_eq : D.N = m * p * q := by
      rw [D.hN_eq, D.hg_eq, N_eq_m_mul_prod hn_pos (hsub.trans (Finset.filter_subset _ _)),
        Finset.prod_pair hpq]; ring
    omega
  · -- k = 3: mpqr < 2200 (rule out j₁ = 0 via 385 ≤ N^{3/4} < 2400^{3/4} < 385!)
    intro p hp q hq r hr hpq hpr hqr
    have hsub : ({p, q, r} : Finset ℕ) ⊆ largePrimes n := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact hp
      · rcases Finset.mem_insert.mp hs' with rfl | hs''
        · exact hq
        · rw [Finset.mem_singleton.mp hs'']; exact hr
    have hcard : ({p, q, r} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr]
    obtain ⟨D⟩ := exists_fourProjData hG hAV hAVr hTrans hobs hsub (by omega)
    have hlp2400 := bound_k3_all (D.hj_sum.trans hcard) D.hfeas
    have hN_lt2400 : D.N < 2400 := nat_lt_of_det_and_lp D.hdet hlp2400 (by norm_num)
    have hN_eq : D.N = m * p * q * r := by
      rw [D.hN_eq, D.hg_eq, N_eq_m_mul_prod hn_pos (hsub.trans (Finset.filter_subset _ _)),
        Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_pair hqr]; ring
    -- Rule out j 0 = 0
    have hj0_pos : 1 ≤ D.j 0 := by
      by_contra hj0
      have hj0_eq : D.j 0 = 0 := by omega
      obtain ⟨Uset, hUsub, hUcard, hUdvd⟩ := D.hunassigned_dvd_Nl
      rw [hcard, hj0_eq] at hUcard
      have hUeq : Uset = {p, q, r} := Finset.eq_of_subset_of_card_le hUsub (by omega)
      rw [hUeq, Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_pair hqr] at hUdvd
      -- p * q * r ≥ 385 (3 distinct primes ≥ 5)
      have h385 : 385 ≤ p * (q * r) := by
        have hp5 := (Finset.mem_filter.mp hp).2
        have hq5 := (Finset.mem_filter.mp hq).2
        have hr5 := (Finset.mem_filter.mp hr).2
        have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
        have hnot : ∀ s : ℕ, Nat.Prime s → s ≠ 6 ∧ s ≠ 8 ∧ s ≠ 9 ∧ s ≠ 10 := fun s hs =>
          ⟨by rintro rfl; norm_num at hs, by rintro rfl; norm_num at hs,
           by rintro rfl; norm_num at hs, by rintro rfl; norm_num at hs⟩
        have h3 : ∀ a b c : ℕ, 5 ≤ a → a < b → b < c →
            b ≠ 6 → c ≠ 6 → c ≠ 8 → c ≠ 9 → c ≠ 10 → 385 ≤ a * (b * c) := by
          intro a b c ha hab hbc hb6 hc6 hc8 hc9 hc10
          have hb7 : 7 ≤ b := by omega
          have hc11 : 11 ≤ c := by omega
          exact Nat.mul_le_mul ha (Nat.mul_le_mul hb7 hc11)
        have hnp := hnot p hpp; have hnq := hnot q hqp; have hnr := hnot r hrp
        rcases lt_trichotomy p q with h1 | rfl | h1
        · rcases lt_trichotomy q r with h2 | rfl | h2
          · exact h3 p q r hp5 h1 h2 hnq.1 hnr.1 hnr.2.1 hnr.2.2.1 hnr.2.2.2
          · exact absurd rfl hqr
          · rcases lt_trichotomy p r with h4 | rfl | h4
            · linarith [h3 p r q hp5 h4 h2 hnr.1 hnq.1 hnq.2.1 hnq.2.2.1 hnq.2.2.2]
            · exact absurd rfl hpr
            · linarith [h3 r p q hr5 h4 h1 hnp.1 hnq.1 hnq.2.1 hnq.2.2.1 hnq.2.2.2]
        · exact absurd rfl hpq
        · rcases lt_trichotomy p r with h2 | rfl | h2
          · linarith [h3 q p r hq5 h1 h2 hnp.1 hnr.1 hnr.2.1 hnr.2.2.1 hnr.2.2.2]
          · exact absurd rfl hpr
          · rcases lt_trichotomy q r with h4 | rfl | h4
            · linarith [h3 q r p hq5 h4 h2 hnr.1 hnp.1 hnp.2.1 hnp.2.2.1 hnp.2.2.2]
            · exact absurd rfl hqr
            · linarith [h3 r q p hr5 h4 h1 hnq.1 hnp.1 hnp.2.1 hnp.2.2.1 hnp.2.2.2]
      have hNl_pos : 0 < D.N / D.l := by
        have hNpos : 0 < D.N := by
          rw [hN_eq]
          have hm1 : 1 ≤ m := Nat.div_pos (rad_le n hn_pos)
            (Finset.prod_pos fun s hs => (Nat.prime_of_mem_primeFactors hs).pos)
          have := (Finset.mem_filter.mp hp).2; have := (Finset.mem_filter.mp hq).2; have := (Finset.mem_filter.mp hr).2
          positivity
        exact Nat.div_pos (Nat.le_of_dvd hNpos D.hl_dvd) D.hl_pos
      have hNl_ge : 385 ≤ D.N / D.l := le_trans h385 (Nat.le_of_dvd hNl_pos hUdvd)
      -- 385 ≤ N/l ≤ N * √(a 0) ≤ N^{3/4}, so 385^4 ≤ N^3 < 2400^3 < 385^4!
      have hw1 : (1 : ℝ) ≤ ‖D.w‖ ^ 2 := by
        have := Sec2Transverse.norm_ge_one_of_primitive D.hw_prim
        nlinarith
      have hNl_sq : (385 : ℝ) ^ 2 ≤ (D.N : ℝ) ^ 2 * D.a 0 := by
        have h1 : (D.N : ℝ) ^ 2 * D.a 0 = ((D.N / D.l : ℕ) : ℝ) ^ 2 * ‖D.w‖ ^ 2 := by
          rw [D.ha0_w]
          have hdiv : (D.N : ℝ) = ((D.N / D.l : ℕ) : ℝ) * (D.l : ℝ) := by
            exact_mod_cast (Nat.div_mul_cancel D.hl_dvd).symm
          have hlne : (D.l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D.hl_pos.ne'
          rw [hdiv]; field_simp
        rw [h1]
        have h385R : (385 : ℝ) ≤ ((D.N / D.l : ℕ) : ℝ) := by exact_mod_cast hNl_ge
        nlinarith
      have ha0_sq : (D.a 0) ^ 2 ≤ 1 / (D.N : ℝ) := by
        have hNpos : (0 : ℝ) < (D.N : ℝ) := by
          have : 385 ≤ D.N := le_trans hNl_ge (Nat.div_le_self _ _)
          exact_mod_cast (by omega : 0 < D.N)
        have h1 := pow_le_pow_left₀ (D.ha_pos 0).le D.ha0_min 2
        rw [div_pow, one_pow, Real.sq_sqrt hNpos.le] at h1
        exact h1
      -- ((385)^2)^2 ≤ ((N^2 * a 0))^2 = N^4 * (a 0)^2 ≤ N^3 < 2400^3 < 385^4!
      have hpow4 : (385 : ℝ) ^ 4 ≤ (D.N : ℝ) ^ 3 := by
        have hNpos : (0 : ℝ) < (D.N : ℝ) := by
          have : 385 ≤ D.N := le_trans hNl_ge (Nat.div_le_self _ _)
          exact_mod_cast (by omega : 0 < D.N)
        have h1 : ((385 : ℝ) ^ 2) ^ 2 ≤ ((D.N : ℝ) ^ 2 * D.a 0) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hNl_sq 2
        have h2 : ((D.N : ℝ) ^ 2 * D.a 0) ^ 2 ≤ (D.N : ℝ) ^ 4 * (1 / (D.N : ℝ)) := by
          have hpow : ((D.N : ℝ) ^ 2 * D.a 0) ^ 2 = (D.N : ℝ) ^ 4 * (D.a 0) ^ 2 := by ring
          rw [hpow]; exact mul_le_mul_of_nonneg_left ha0_sq (by positivity)
        have h3 : (D.N : ℝ) ^ 4 * (1 / (D.N : ℝ)) = (D.N : ℝ) ^ 3 := by field_simp [hNpos.ne']
        linarith
      have hN3 : (D.N : ℝ) ^ 3 < (2400 : ℝ) ^ 3 := by
        have hNR : (D.N : ℝ) < 2400 := by exact_mod_cast hN_lt2400
        exact pow_lt_pow_left₀ hNR (Nat.cast_nonneg _) (by norm_num)
      norm_num at hpow4 hN3; linarith
    have hlp2200 := bound_k3_j1_pos (D.hj_sum.trans hcard) hj0_pos D.hfeas
    have hN_lt2200 : D.N < 2200 := nat_lt_of_det_and_lp D.hdet hlp2200 (by norm_num)
    omega

end AllOrdersGap.Sec3Projections
