-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalSqDist.Defs
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Section 2 Extra Charge Rational Certificate (`§2`)

Proves `sec2_aj_extra_charge_certificate_proof`:
1. In the steep range (`T ≤ 2.3`, `a_* = 3.14159² / 2.3`), `(1 / 5) * S(2 a_*) > 24.2`.
2. On all 18 rational pieces of `companion paper AJ §6` (splitting `[4.35, 5]` at `4.675`),
   `P(0) > 0` and `V / P(0) ≤ 1.197640 < 6 / 5`.

Uses an integer-scaled floor recurrence `sLowerInt` whose soundness `sLowerInt / scale ≤ ajS(num/den)`
is proved by induction, followed by pure `Int` `decide` for `P(0), P*(0)` and `norm_num` on the 18 pieces.
-/

namespace LocalSqDist

open Filter MeasureTheory

/-- Integer-scaled lower recurrence for `∑_{k=0}^{n} (num / den)^k / k!`. -/
def sLowerAux (num den scale : ℕ) : ℕ → ℕ × ℕ
  | 0 => (scale, scale)
  | n + 1 =>
    let p := sLowerAux num den scale n
    let t' := (p.1 * num) / (den * (n + 1))
    (t', p.2 + t')

/-- Integer-scaled lower bound for `ajS (num / den)` using `n + 1` terms (`0 .. n`). -/
def sLowerInt (num den scale n : ℕ) : ℕ :=
  (sLowerAux num den scale n).2

/-- Integer value of `P(0)` for an `AJDataRow`. -/
def AJDataRow.P0Int (row : AJDataRow) : ℤ :=
  (List.range row.coeffs.length).foldl
    (fun acc i => acc + ((i + 1 : ℕ) : ℤ) * row.coeffs.getD i 0) (0 : ℤ)

/-- Integer value of `P*(0)` for an `AJDataRow`. -/
def AJDataRow.PStar0Int (row : AJDataRow) : ℤ :=
  (List.range row.coeffs.length).foldl
    (fun acc i =>
      let sgn : ℤ := if i % 2 = 0 then 1 else -1
      acc + sgn * ((i + 1 : ℕ) : ℤ) * row.coeffs.getD i 0) (0 : ℤ)

private lemma foldl_int_cast (l : List ℕ) (f : ℕ → ℤ) (init : ℤ) :
    l.foldl (fun (acc : ℚ) i => acc + (f i : ℚ)) (init : ℚ) =
      ((l.foldl (fun (acc : ℤ) i => acc + f i) init : ℤ) : ℚ) := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    have h1 : (init : ℚ) + (f a : ℚ) = ((init + f a : ℤ) : ℚ) := by push_cast; rfl
    rw [h1]
    exact ih (init + f a)

private lemma P0_eq_cast (row : AJDataRow) : row.P0 = (row.P0Int : ℚ) := by
  unfold AJDataRow.P0 AJDataRow.P0Int
  have h := foldl_int_cast (List.range row.coeffs.length)
    (fun i => ((i + 1 : ℕ) : ℤ) * row.coeffs.getD i 0) 0
  simpa [Int.cast_mul, Int.cast_natCast, Int.cast_zero] using h

private lemma PStar0_eq_cast (row : AJDataRow) : row.PStar0 = (row.PStar0Int : ℚ) := by
  unfold AJDataRow.PStar0 AJDataRow.PStar0Int
  have h := foldl_int_cast (List.range row.coeffs.length)
    (fun i => (if i % 2 = 0 then (1 : ℤ) else -1) * ((i + 1 : ℕ) : ℤ) * row.coeffs.getD i 0) 0
  convert h using 1
  simp only [Int.cast_zero]
  congr 1
  ext acc i
  split_ifs <;> push_cast <;> ring

private lemma sLowerAux_sound (num den scale : ℕ) (hden : 0 < den) (hscale : 0 < scale) :
    ∀ n : ℕ,
      ((sLowerAux num den scale n).1 : ℚ) / (scale : ℚ) ≤
        ((num : ℚ) / (den : ℚ)) ^ n / (Nat.factorial n : ℚ) ∧
      ((sLowerAux num den scale n).2 : ℚ) / (scale : ℚ) ≤
        ∑ k ∈ Finset.range (n + 1), ((num : ℚ) / (den : ℚ)) ^ k / (Nat.factorial k : ℚ)
  | 0 => by
    have hs : (scale : ℚ) ≠ 0 := by positivity
    simp [sLowerAux, div_self hs]
  | n + 1 => by
    obtain ⟨ht, hsum⟩ := sLowerAux_sound num den scale hden hscale n
    have hs : (0 : ℚ) < (scale : ℚ) := by positivity
    have hden' : (0 : ℚ) < (den : ℚ) := by positivity
    have hn1 : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
    have hfac : (0 : ℚ) < (Nat.factorial n : ℚ) := by positivity
    set p := sLowerAux num den scale n
    set t' := (p.1 * num) / (den * (n + 1))
    have hdiv : (t' : ℚ) * ((den * (n + 1) : ℕ) : ℚ) ≤ ((p.1 * num : ℕ) : ℚ) := by
      exact_mod_cast Nat.div_mul_le_self (p.1 * num) (den * (n + 1))
    have ht'_step : (t' : ℚ) / (scale : ℚ) ≤
        ((p.1 : ℚ) / (scale : ℚ)) * ((num : ℚ) / (den : ℚ)) / ((n + 1 : ℕ) : ℚ) := by
      have h1 : (t' : ℚ) ≤ (p.1 : ℚ) * (num : ℚ) / ((den : ℚ) * ((n + 1 : ℕ) : ℚ)) := by
        rw [le_div_iff₀ (by positivity)]
        simpa [Nat.cast_mul] using hdiv
      calc (t' : ℚ) / (scale : ℚ)
          ≤ ((p.1 : ℚ) * (num : ℚ) / ((den : ℚ) * ((n + 1 : ℕ) : ℚ))) / (scale : ℚ) :=
            div_le_div_of_nonneg_right h1 (le_of_lt hs)
        _ = ((p.1 : ℚ) / (scale : ℚ)) * ((num : ℚ) / (den : ℚ)) / ((n + 1 : ℕ) : ℚ) := by
            ring
    have ht'_bound : (t' : ℚ) / (scale : ℚ) ≤
        ((num : ℚ) / (den : ℚ)) ^ (n + 1) / (Nat.factorial (n + 1) : ℚ) := by
      have hmul : ((p.1 : ℚ) / (scale : ℚ)) * ((num : ℚ) / (den : ℚ)) / ((n + 1 : ℕ) : ℚ) ≤
          (((num : ℚ) / (den : ℚ)) ^ n / (Nat.factorial n : ℚ)) *
            ((num : ℚ) / (den : ℚ)) / ((n + 1 : ℕ) : ℚ) := by
        gcongr
      refine le_trans ht'_step (le_trans hmul ?_)
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring_nf
      exact le_refl _
    refine ⟨ht'_bound, ?_⟩
    simp only [sLowerAux, Nat.cast_add, add_div]
    rw [Finset.sum_range_succ]
    exact add_le_add hsum ht'_bound

/-- Soundness of `sLowerInt`: for `n ≤ 35`, `sLowerInt num den scale n / scale ≤ ajS (num / den)`. -/
theorem sLowerInt_le_ajS (num den scale n : ℕ) (hden : 0 < den) (hscale : 0 < scale)
    (hn : n ≤ 35) :
    (sLowerInt num den scale n : ℚ) / (scale : ℚ) ≤ ajS ((num : ℚ) / (den : ℚ)) := by
  have h1 := (sLowerAux_sound num den scale hden hscale n).2
  refine le_trans h1 ?_
  unfold ajS
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) ?_
  intro k _ _
  positivity

/-- Monotonicity of `ajS` on nonnegative rationals. -/
theorem ajS_mono {x y : ℚ} (hx : 0 ≤ x) (hxy : x ≤ y) : ajS x ≤ ajS y := by
  unfold ajS
  refine Finset.sum_le_sum fun k _ => ?_
  gcongr

/-- Upper bound for `ajCPlus t / ajS t` from any positive lower bound `sLo ≤ ajS t`. -/
def ajCPlusOverSUpper (sLo : ℚ) : ℚ :=
  let q := (1 : ℚ) / sLo
  (24 + 24 * q + 96 * q ^ 2 + 24 * q ^ 3 + 144 * q ^ 4 + 96 * q ^ 5 + 192 * q ^ 6 + 24 * q ^ 7 +
    (2 * 625 * 81 : ℚ) * q ^ 8) * q

theorem ajCPlus_div_ajS_le {t sLo : ℚ} (hsLo : 0 < sLo) (hs : sLo ≤ ajS t) :
    ajCPlus t / ajS t ≤ ajCPlusOverSUpper sLo := by
  have hspos : 0 < ajS t := lt_of_lt_of_le hsLo hs
  have hq : (1 : ℚ) / ajS t ≤ (1 : ℚ) / sLo := one_div_le_one_div_of_le hsLo hs
  have hq0 : (0 : ℚ) ≤ (1 : ℚ) / ajS t := by positivity
  have hsum_eq :
      (∑ j ∈ Finset.range 8, (ajShellCounts.getD j 0 : ℚ) * ((1 : ℚ) / ajS t) ^ j) =
        24 + 24 * ((1 : ℚ) / ajS t) + 96 * ((1 : ℚ) / ajS t) ^ 2 + 24 * ((1 : ℚ) / ajS t) ^ 3 +
          144 * ((1 : ℚ) / ajS t) ^ 4 + 96 * ((1 : ℚ) / ajS t) ^ 5 +
          192 * ((1 : ℚ) / ajS t) ^ 6 + 24 * ((1 : ℚ) / ajS t) ^ 7 := by
    simp [Finset.sum_range_succ, ajShellCounts]
  unfold ajCPlus ajCPlusOverSUpper
  dsimp only
  rw [div_eq_mul_one_div, hsum_eq]
  gcongr

/-- Moving-scale upper bound on `movingV` using a positive lower bound `sLo ≤ ajS t`. -/
def movingVUpper (row : AJDataRow) (α sLo : ℚ) : ℚ :=
  (row.A : ℚ) * (1 + ajCPlusOverSUpper sLo) +
    (row.PStar0 - (row.A : ℚ)) * α ^ 2 / (2 * ajPiHi ^ 2)

theorem movingV_le_movingVUpper (row : AJDataRow) (α β sLo : ℚ)
    (hA : 0 ≤ row.A) (hsLo : 0 < sLo) (hs : sLo ≤ ajS (2 * ajPiLo ^ 2 / β)) :
    row.movingV α β ≤ movingVUpper row α sLo := by
  unfold AJDataRow.movingV movingVUpper
  have hA' : (0 : ℚ) ≤ (row.A : ℚ) := by exact_mod_cast hA
  have hstep := ajCPlus_div_ajS_le hsLo hs
  have hmul : (row.A : ℚ) * (1 + ajCPlus (2 * ajPiLo ^ 2 / β) / ajS (2 * ajPiLo ^ 2 / β)) ≤
      (row.A : ℚ) * (1 + ajCPlusOverSUpper sLo) := by
    gcongr
  linarith

/-- Fixed-scale upper bound on `fixedV` using a positive lower bound `sLo ≤ ajS 4`. -/
def fixedVUpper (row : AJDataRow) (sLo : ℚ) : ℚ :=
  (1 / 2 : ℚ) * (4 / ajPiLo) ^ 2 * (row.PStar0 + (242 / 10 : ℚ) * (row.A : ℚ) / sLo)

private lemma fixedV_mono_aux (A pstar0 s4 sLo : ℚ)
    (hA : 0 ≤ A) (hsLo : 0 < sLo) (hs : sLo ≤ s4) :
    (1 / 2 : ℚ) * (4 / ajPiLo) ^ 2 * (pstar0 + (242 / 10 : ℚ) * A / s4) ≤
      (1 / 2 : ℚ) * (4 / ajPiLo) ^ 2 * (pstar0 + (242 / 10 : ℚ) * A / sLo) := by
  have hnum : (0 : ℚ) ≤ (242 / 10 : ℚ) * A := by positivity
  have hdiv : (242 / 10 : ℚ) * A / s4 ≤ (242 / 10 : ℚ) * A / sLo :=
    div_le_div_of_nonneg_left hnum hsLo hs
  have hfac : (0 : ℚ) ≤ (1 / 2 : ℚ) * (4 / ajPiLo) ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_left (add_le_add_right hdiv pstar0) hfac

theorem fixedV_le_fixedVUpper (row : AJDataRow) (sLo : ℚ)
    (hA : 0 ≤ row.A) (hsLo : 0 < sLo) (hs : sLo ≤ ajS 4) :
    row.fixedV ≤ fixedVUpper row sLo :=
  fixedV_mono_aux (row.A : ℚ) row.PStar0 (ajS 4) sLo (by exact_mod_cast hA) hsLo hs

/-- Steep-range check: `(1 / 5) * S(2 a_*) > 24.2`. -/
theorem steep_range_check : (242 / 10 : ℚ) < (1 / 5 : ℚ) * ajS (2 * ajAStar) := by
  have h8 : (8 : ℚ) ≤ 2 * ajAStar := by
    unfold ajAStar ajPiLo
    norm_num
  have hlo : (sLowerInt 8 1 1000 10 : ℚ) / 1000 ≤ ajS (8 : ℚ) := by
    simpa using sLowerInt_le_ajS 8 1 1000 10 (by norm_num) (by norm_num) (by omega)
  have hval : 2000000 ≤ sLowerInt 8 1 1000 10 := by decide
  have hval' : (2000000 : ℚ) ≤ (sLowerInt 8 1 1000 10 : ℚ) := by exact_mod_cast hval
  have hmono : ajS (8 : ℚ) ≤ ajS (2 * ajAStar) := ajS_mono (by norm_num) h8
  linarith

/-! ### Exact `sLowerInt` evaluations and 18-piece verification -/

private lemma sLo_4 : (545981500285 : ℚ) / 10000000000 ≤ ajS 4 := by
  have h := sLowerInt_le_ajS 4 1 10000000000 25 (by norm_num) (by norm_num) (by omega)
  have hv : 545981500285 ≤ sLowerInt 4 1 10000000000 25 := by decide
  have hv0 : (545981500285 : ℚ) ≤ (sLowerInt 4 1 10000000000 25 : ℚ) := by exact_mod_cast hv
  have hv' : (545981500285 : ℚ) / 10000000000 ≤ (sLowerInt 4 1 10000000000 25 : ℚ) / 10000000000 :=
    div_le_div_of_nonneg_right hv0 (by norm_num)
  simpa using le_trans hv' h

private lemma sLo_moving (num den bound : ℕ) (β : ℚ) (hden : 0 < den)
    (ht : (num : ℚ) / (den : ℚ) ≤ 2 * ajPiLo ^ 2 / β)
    (hv : bound ≤ sLowerInt num den 10000000000 25) :
    (bound : ℚ) / 10000000000 ≤ ajS (2 * ajPiLo ^ 2 / β) := by
  have h1 := sLowerInt_le_ajS num den 10000000000 25 hden (by norm_num) (by omega)
  have hv0 : (bound : ℚ) ≤ (sLowerInt num den 10000000000 25 : ℚ) := by exact_mod_cast hv
  have h2 : (bound : ℚ) / 10000000000 ≤ (sLowerInt num den 10000000000 25 : ℚ) / 10000000000 :=
    div_le_div_of_nonneg_right hv0 (by norm_num)
  exact le_trans (le_trans h2 h1) (ajS_mono (by positivity) ht)

private lemma moving_piece_eval (row : AJDataRow) (α β sLo : ℚ) (p0 pstar0 : ℤ)
    (hmov : row.isMoving = true) (hA : 0 ≤ row.A)
    (hp0 : row.P0Int = p0) (hpstar : row.PStar0Int = pstar0)
    (hpos : 0 < p0) (hsLo : 0 < sLo) (hs : sLo ≤ ajS (2 * ajPiLo ^ 2 / β))
    (hbound : (row.A : ℚ) * (1 + ajCPlusOverSUpper sLo) +
        ((pstar0 : ℚ) - (row.A : ℚ)) * α ^ 2 / (2 * ajPiHi ^ 2) ≤
      (1197640 / 1000000 : ℚ) * (p0 : ℚ)) :
    0 < row.P0 ∧ pieceV row α β / row.P0 ≤ 1197640 / 1000000 := by
  have hP0_eq : row.P0 = (p0 : ℚ) := by rw [P0_eq_cast, hp0]
  have hPStar_eq : row.PStar0 = (pstar0 : ℚ) := by rw [PStar0_eq_cast, hpstar]
  have hP0_pos : 0 < row.P0 := by rw [hP0_eq]; exact_mod_cast hpos
  refine ⟨hP0_pos, (div_le_iff₀ hP0_pos).mpr ?_⟩
  simp only [pieceV, hmov, ↓reduceIte]
  refine le_trans (movingV_le_movingVUpper row α β sLo hA hsLo hs) ?_
  unfold movingVUpper
  rw [hP0_eq, hPStar_eq]
  exact hbound

private lemma fixed_piece_eval (row : AJDataRow) (α β : ℚ) (p0 pstar0 : ℤ)
    (hmov : row.isMoving = false) (hA : 0 ≤ row.A)
    (hp0 : row.P0Int = p0) (hpstar : row.PStar0Int = pstar0)
    (hpos : 0 < p0)
    (hbound : (1 / 2 : ℚ) * (4 / ajPiLo) ^ 2 *
        ((pstar0 : ℚ) + (242 / 10 : ℚ) * (row.A : ℚ) / ((545981500285 : ℚ) / 10000000000)) ≤
      (1197640 / 1000000 : ℚ) * (p0 : ℚ)) :
    0 < row.P0 ∧ pieceV row α β / row.P0 ≤ 1197640 / 1000000 := by
  have hP0_eq : row.P0 = (p0 : ℚ) := by rw [P0_eq_cast, hp0]
  have hPStar_eq : row.PStar0 = (pstar0 : ℚ) := by rw [PStar0_eq_cast, hpstar]
  have hP0_pos : 0 < row.P0 := by rw [hP0_eq]; exact_mod_cast hpos
  refine ⟨hP0_pos, (div_le_iff₀ hP0_pos).mpr ?_⟩
  simp only [pieceV, hmov, Bool.false_eq_true, ↓reduceIte]
  refine le_trans (fixedV_le_fixedVUpper row _ hA (by norm_num) sLo_4) ?_
  unfold fixedVUpper
  rw [hP0_eq, hPStar_eq]
  exact hbound

private lemma piece_0 :
    match ajDataRows[0]? with
    | some row => 0 < row.P0 ∧ pieceV row (23/10) (265/100) / row.P0 ≤ 1197640 / 1000000
    | none => False := by
  dsimp only [ajDataRows, List.getElem?_cons_zero]
  refine moving_piece_eval _ (23/10) (265/100) ((17176000000000 : ℚ) / 10000000000)
    649111604633379954 616393235614646950 rfl (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num) ?_ (by unfold ajCPlusOverSUpper ajPiHi; norm_num)
  exact sLo_moving 74487451 10000000 17176000000000 (265/100) (by norm_num)
    (by unfold ajPiLo; norm_num) (by decide)

private lemma piece_1 :
    match ajDataRows[1]? with
    | some row => 0 < row.P0 ∧ pieceV row (265/100) (31/10) / row.P0 ≤ 1197640 / 1000000
    | none => False := by
  dsimp only [ajDataRows, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine moving_piece_eval _ (265/100) (31/10) ((5825800000000 : ℚ) / 10000000000)
    372069371374592709 332255193133767169 rfl (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num) ?_ (by unfold ajCPlusOverSUpper ajPiHi; norm_num)
  exact sLo_moving 63674756 10000000 5825800000000 (31/10) (by norm_num)
    (by unfold ajPiLo; norm_num) (by decide)

private lemma piece_2 :
    match ajDataRows[2]? with
    | some row => 0 < row.P0 ∧ pieceV row (31/10) (37/10) / row.P0 ≤ 1197640 / 1000000
    | none => False := by
  dsimp only [ajDataRows, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine moving_piece_eval _ (31/10) (37/10) ((2074540000000 : ℚ) / 10000000000)
    259161003408787054 204153439444946474 rfl (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num) ?_ (by unfold ajCPlusOverSUpper ajPiHi; norm_num)
  exact sLo_moving 53349120 10000000 2074540000000 (37/10) (by norm_num)
    (by unfold ajPiLo; norm_num) (by decide)

private lemma piece_3 :
    match ajDataRows[3]? with
    | some row => 0 < row.P0 ∧ pieceV row (37/10) (435/100) / row.P0 ≤ 1197640 / 1000000
    | none => False := by
  dsimp only [ajDataRows, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine moving_piece_eval _ (37/10) (435/100) ((934794000000 : ℚ) / 10000000000)
    173389459999918381 115215139102715917 rfl (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num) ?_ (by unfold ajCPlusOverSUpper ajPiHi; norm_num)
  exact sLo_moving 45377412 10000000 934794000000 (435/100) (by norm_num)
    (by unfold ajPiLo; norm_num) (by decide)

private lemma piece_4a :
    match ajDataRows[4]? with
    | some row => 0 < row.P0 ∧ pieceV row (435/100) (4675/1000) / row.P0 ≤ 1197640 / 1000000
    | none => False := by
  dsimp only [ajDataRows, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine moving_piece_eval _ (435/100) (4675/1000) ((681890000000 : ℚ) / 10000000000)
    125075959719186158 69346578347529710 rfl (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num) ?_ (by unfold ajCPlusOverSUpper ajPiHi; norm_num)
  exact sLo_moving 42222833 10000000 681890000000 (4675/1000) (by norm_num)
    (by unfold ajPiLo; norm_num) (by decide)

private lemma piece_4b :
    match ajDataRows[4]? with
    | some row => 0 < row.P0 ∧ pieceV row (4675/1000) 5 / row.P0 ≤ 1197640 / 1000000
    | none => False := by
  dsimp only [ajDataRows, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine moving_piece_eval _ (4675/1000) 5 ((518230500000 : ℚ) / 10000000000)
    125075959719186158 69346578347529710 rfl (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num) ?_ (by unfold ajCPlusOverSUpper ajPiHi; norm_num)
  exact sLo_moving 394783509 100000000 518230500000 5 (by norm_num)
    (by unfold ajPiLo; norm_num) (by decide)

private lemma piece_5 : match ajDataRows[5]? with | some r => 0 < r.P0 ∧ pieceV r 5 (58/10) / r.P0 ≤ 1197640/1000000 | none => False := by
  dsimp only [ajDataRows, List.getElem?_cons_succ, List.getElem?_cons_zero]
  exact fixed_piece_eval _ _ _ 67340985419081848 55475016238346712 rfl (by norm_num) (by decide) (by decide) (by norm_num) (by unfold ajPiLo; norm_num)

private lemma piece_6 : match ajDataRows[6]? with | some r => 0 < r.P0 ∧ pieceV r (58/10) (69/10) / r.P0 ≤ 1197640/1000000 | none => False := by
  dsimp only [ajDataRows, List.getElem?_cons_succ, List.getElem?_cons_zero]
  exact fixed_piece_eval _ _ _ 57050861450831617 51246563177133537 rfl (by norm_num) (by decide) (by decide) (by norm_num) (by unfold ajPiLo; norm_num)

private lemma piece_7 : match ajDataRows[7]? with | some r => 0 < r.P0 ∧ pieceV r (69/10) (84/10) / r.P0 ≤ 1197640/1000000 | none => False := by
  dsimp only [ajDataRows, List.getElem?_cons_succ, List.getElem?_cons_zero]
  exact fixed_piece_eval _ _ _ 49845653907105879 48300673490554707 rfl (by norm_num) (by decide) (by decide) (by norm_num) (by unfold ajPiLo; norm_num)

private lemma piece_8 : match ajDataRows[8]? with | some r => 0 < r.P0 ∧ pieceV r (84/10) (105/10) / r.P0 ≤ 1197640/1000000 | none => False := by
  dsimp only [ajDataRows, List.getElem?_cons_succ, List.getElem?_cons_zero]
  exact fixed_piece_eval _ _ _ 44679964494964289 46188472465259989 rfl (by norm_num) (by decide) (by decide) (by norm_num) (by unfold ajPiLo; norm_num)

private lemma piece_9 : match ajDataRows[9]? with | some r => 0 < r.P0 ∧ pieceV r (105/10) 14 / r.P0 ≤ 1197640/1000000 | none => False := by
  dsimp only [ajDataRows, List.getElem?_cons_succ, List.getElem?_cons_zero]
  exact fixed_piece_eval _ _ _ 41025037625468465 44877639260738765 rfl (by norm_num) (by decide) (by decide) (by norm_num) (by unfold ajPiLo; norm_num)

private lemma piece_10 : match ajDataRows[10]? with | some r => 0 < r.P0 ∧ pieceV r 14 20 / r.P0 ≤ 1197640/1000000 | none => False := by
  dsimp only [ajDataRows, List.getElem?_cons_succ, List.getElem?_cons_zero]
  exact fixed_piece_eval _ _ _ 38432999899309215 44171878977052083 rfl (by norm_num) (by decide) (by decide) (by norm_num) (by unfold ajPiLo; norm_num)

private lemma piece_11 : match ajDataRows[11]? with | some r => 0 < r.P0 ∧ pieceV r 20 34 / r.P0 ≤ 1197640/1000000 | none => False := by
  dsimp only [ajDataRows, List.getElem?_cons_succ, List.getElem?_cons_zero]
  exact fixed_piece_eval _ _ _ 36249594086275715 43577863636876983 rfl (by norm_num) (by decide) (by decide) (by norm_num) (by unfold ajPiLo; norm_num)

private lemma piece_12 : match ajDataRows[12]? with | some r => 0 < r.P0 ∧ pieceV r 34 70 / r.P0 ≤ 1197640/1000000 | none => False := by
  dsimp only [ajDataRows, List.getElem?_cons_succ, List.getElem?_cons_zero]
  exact fixed_piece_eval _ _ _ 34545048605120036 43059655086768552 rfl (by norm_num) (by decide) (by decide) (by norm_num) (by unfold ajPiLo; norm_num)

private lemma piece_13 : match ajDataRows[13]? with | some r => 0 < r.P0 ∧ pieceV r 70 120 / r.P0 ≤ 1197640/1000000 | none => False := by
  dsimp only [ajDataRows, List.getElem?_cons_succ, List.getElem?_cons_zero]
  exact fixed_piece_eval _ _ _ 33804110363426013 42913832753081761 rfl (by norm_num) (by decide) (by decide) (by norm_num) (by unfold ajPiLo; norm_num)

private lemma piece_14 : match ajDataRows[14]? with | some r => 0 < r.P0 ∧ pieceV r 120 200 / r.P0 ≤ 1197640/1000000 | none => False := by
  dsimp only [ajDataRows, List.getElem?_cons_succ, List.getElem?_cons_zero]
  exact fixed_piece_eval _ _ _ 33437136409913168 42813952285547484 rfl (by norm_num) (by decide) (by decide) (by norm_num) (by unfold ajPiLo; norm_num)

private lemma piece_15 : match ajDataRows[15]? with | some r => 0 < r.P0 ∧ pieceV r 200 600 / r.P0 ≤ 1197640/1000000 | none => False := by
  dsimp only [ajDataRows, List.getElem?_cons_succ, List.getElem?_cons_zero]
  exact fixed_piece_eval _ _ _ 33037737562646024 42605915459398800 rfl (by norm_num) (by decide) (by decide) (by norm_num) (by unfold ajPiLo; norm_num)

private lemma piece_16 : match ajDataRows[16]? with | some r => 0 < r.P0 ∧ pieceV r 600 0 / r.P0 ≤ 1197640/1000000 | none => False := by
  dsimp only [ajDataRows, List.getElem?_cons_succ, List.getElem?_cons_zero]
  exact fixed_piece_eval _ _ _ 32744291973974946 42453754415253350 rfl (by norm_num) (by decide) (by decide) (by norm_num) (by unfold ajPiLo; norm_num)

/-- Full 18-piece + steep-range rational certificate of `§2`:
`(1 / 5) S(2 a_*) > 24.2`, and on all 18 pieces `P(0) > 0` and `V / P(0) ≤ 1.197640 < 6/5`. -/
theorem sec2_aj_extra_charge_certificate_proof :
    AJExtraRowRationalCertificate (1 / 5 : ℚ) ∧
    ∀ piece ∈ ajExtraCheckPieces,
      match ajDataRows[piece.1]? with
      | some row => 0 < row.P0 ∧ pieceV row piece.2.1 piece.2.2 / row.P0 ≤ 1197640 / 1000000
      | none => False := by
  have hall : ∀ piece ∈ ajExtraCheckPieces,
      match ajDataRows[piece.1]? with
      | some row => 0 < row.P0 ∧ pieceV row piece.2.1 piece.2.2 / row.P0 ≤ 1197640 / 1000000
      | none => False := by
    intro piece hp
    simp only [ajExtraCheckPieces, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact piece_0
    · exact piece_1
    · exact piece_2
    · exact piece_3
    · exact piece_4a
    · exact piece_4b
    · exact piece_5
    · exact piece_6
    · exact piece_7
    · exact piece_8
    · exact piece_9
    · exact piece_10
    · exact piece_11
    · exact piece_12
    · exact piece_13
    · exact piece_14
    · exact piece_15
    · exact piece_16
  refine ⟨⟨steep_range_check, ?_⟩, hall⟩
  intro piece hp
  have h := hall piece hp
  cases hrow : ajDataRows[piece.1]? with
  | none => simp [hrow] at h
  | some row =>
    simp only [hrow] at h ⊢
    refine ⟨h.1, ?_⟩
    have hmul : pieceV row piece.2.1 piece.2.2 ≤ (1197640 / 1000000 : ℚ) * row.P0 :=
      (div_le_iff₀ h.1).mp h.2
    have hlt : (1197640 / 1000000 : ℚ) * row.P0 < (1 + 1 / 5 : ℚ) * row.P0 := by
      have hc : (1197640 / 1000000 : ℚ) < 1 + 1 / 5 := by norm_num
      exact mul_lt_mul_of_pos_right hc h.1
    exact lt_of_le_of_lt hmul hlt

/-! ### Section 2 Analytic Upgrade: Uniform Positive Radius `r₀ > 0` Across All `a > 0` -/

lemma laguerreL1_zero (j : ℕ) : laguerreL1 j 0 = ((j + 1 : ℕ) : ℝ) := by
  unfold laguerreL1
  rw [Finset.sum_eq_single 0]
  · simp [Nat.choose_one_right]
  · intro k _ hk
    simp [zero_pow hk]
  · simp

private lemma foldl_int_sum (l : List ℤ) :
    ((List.range l.length).foldl
      (fun (acc : ℤ) i => acc + ((i + 1 : ℕ) : ℤ) * l.getD i 0) (0 : ℤ)) =
      ∑ j ∈ Finset.range l.length, l.getD j 0 * ((j + 1 : ℕ) : ℤ) := by
  have hgen : ∀ (n : ℕ) (init : ℤ),
      ((List.range n).foldl
        (fun (acc : ℤ) i => acc + ((i + 1 : ℕ) : ℤ) * l.getD i 0) init) =
        init + ∑ j ∈ Finset.range n, l.getD j 0 * ((j + 1 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero => intro init; simp
    | succ m ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, ih init]
      ring
  simpa using hgen l.length 0

lemma ajLaguerrePoly_zero (row : AJDataRow) :
    ajLaguerrePoly row.coeffs 0 = (row.P0 : ℝ) := by
  unfold ajLaguerrePoly
  simp_rw [laguerreL1_zero]
  rw [P0_eq_cast]
  unfold AJDataRow.P0Int
  rw [Rat.cast_intCast, foldl_int_sum]
  push_cast
  rfl

lemma ajProfile_zero (row : AJDataRow) (B : ℝ) :
    ajProfile row B 0 = (row.P0 : ℝ) := by
  unfold ajProfile
  simp [ajLaguerrePoly_zero]

private lemma continuousOn_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ)) (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun p => ∑ i ∈ s, f i p) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 : ContinuousOn (f a) U := hf a (Finset.mem_insert_self a s)
    have h2 : ContinuousOn (fun p => ∑ i ∈ s, f i p) U :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun p => ∑ i ∈ insert a s, f i p) = fun p => f a p + ∑ i ∈ s, f i p := by
      ext p; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

lemma continuousOn_ajProfile (row : AJDataRow) :
    ContinuousOn (fun p : ℝ × ℝ => ajProfile row p.1 p.2) {p : ℝ × ℝ | p.1 ≠ 0} := by
  unfold ajProfile ajLaguerrePoly laguerreL1
  have hdiv : ContinuousOn (fun p : ℝ × ℝ => p.2 ^ 2 / p.1) {p : ℝ × ℝ | p.1 ≠ 0} :=
    ContinuousOn.div (continuousOn_snd.pow 2) continuousOn_fst (fun _ hp => hp)
  refine ContinuousOn.mul ?_ ?_
  · have harg : ContinuousOn (fun p : ℝ × ℝ => -Real.pi ^ 2 * p.2 ^ 2 / p.1) {p : ℝ × ℝ | p.1 ≠ 0} := by
      have : (fun p : ℝ × ℝ => -Real.pi ^ 2 * p.2 ^ 2 / p.1) =
          (fun p : ℝ × ℝ => (-Real.pi ^ 2) * (p.2 ^ 2 / p.1)) := by ext p; ring
      rw [this]
      exact continuousOn_const.mul hdiv
    exact Real.continuous_exp.comp_continuousOn harg
  · refine continuousOn_sum_aux _ _ _ fun j _ => continuousOn_const.mul ?_
    refine continuousOn_sum_aux _ _ _ fun k _ => ?_
    have harg2 : ContinuousOn (fun p : ℝ × ℝ => 2 * Real.pi ^ 2 * p.2 ^ 2 / p.1)
        {p : ℝ × ℝ | p.1 ≠ 0} := by
      have : (fun p : ℝ × ℝ => 2 * Real.pi ^ 2 * p.2 ^ 2 / p.1) =
          (fun p : ℝ × ℝ => (2 * Real.pi ^ 2) * (p.2 ^ 2 / p.1)) := by ext p; ring
      rw [this]
      exact continuousOn_const.mul hdiv
    exact ((continuousOn_const.mul (harg2.pow k)).div continuousOn_const (fun _ _ => by positivity))

private lemma moving_piece_bounds (piece : ℕ × ℚ × ℚ) (hp : piece ∈ ajExtraCheckPieces)
    (row : AJDataRow) (hrow : ajDataRows[piece.1]? = some row) (hm : row.isMoving = true) :
    piece.2.1 ≤ piece.2.2 ∧ piece.2.2 ≠ 0 := by
  simp only [ajExtraCheckPieces, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  all_goals (
    dsimp only [ajDataRows, List.getElem?_cons_succ, List.getElem?_cons_zero] at hrow
    injection hrow with hEq
    subst hEq
    simp at hm)

/-- Continuity on a compact moving interval `[α, β]` (`0 < α ≤ β`) or fixed scale `B = 4`
yields a positive radius `r_p > 0` on which `ajProfile row B r > 0` and
`(pieceV row α β : ℝ) < ajProfile row B 0 + (1/5) * ajProfile row B r` uniformly. -/
private lemma exists_radius_for_piece (piece : ℕ × ℚ × ℚ) (hp : piece ∈ ajExtraCheckPieces) :
    match ajDataRows[piece.1]? with
    | some row =>
      ∃ r_p : ℝ, 0 < r_p ∧
        ∀ (B : ℝ),
          (if row.isMoving then (piece.2.1 : ℝ) ≤ B ∧ B ≤ (piece.2.2 : ℝ) else B = 4) →
          ∀ r : ℝ, 0 ≤ r → r ≤ r_p →
            0 < ajProfile row B r ∧
            (pieceV row piece.2.1 piece.2.2 : ℝ) <
              ajProfile row B 0 + (1 / 5 : ℝ) * ajProfile row B r
    | none => False := by
  have hcert := sec2_aj_extra_charge_certificate_proof.1.2 piece hp
  have hlo_pos : (0 : ℚ) < piece.2.1 := by
    simp only [ajExtraCheckPieces, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  cases hrow : ajDataRows[piece.1]? with
  | none => simp [hrow] at hcert
  | some row =>
    simp only [hrow] at hcert ⊢
    obtain ⟨hP0_q, hV_q⟩ := hcert
    have hP0 : (0 : ℝ) < (row.P0 : ℝ) := by exact_mod_cast hP0_q
    have hV : (pieceV row piece.2.1 piece.2.2 : ℝ) < (1 + 1 / 5 : ℝ) * (row.P0 : ℝ) := by
      have h1 : ((pieceV row piece.2.1 piece.2.2 : ℚ) : ℝ) < (((1 + 1 / 5 : ℚ) * row.P0 : ℚ) : ℝ) :=
        Rat.cast_lt.mpr hV_q
      push_cast at h1
      exact h1
    set K : Set ℝ := if row.isMoving then Set.Icc (piece.2.1 : ℝ) (piece.2.2 : ℝ) else {4}
    have hK_compact : IsCompact K := by
      by_cases hm : row.isMoving <;> simp [K, hm, isCompact_Icc]
    have hK_pos : ∀ B ∈ K, 0 < B := by
      intro B hB
      by_cases hm : row.isMoving
      · simp only [K, hm, ↓reduceIte, Set.mem_Icc] at hB
        have hα : (0 : ℝ) < (piece.2.1 : ℝ) := by exact_mod_cast hlo_pos
        linarith
      · simp only [K, hm, Bool.false_eq_true, ↓reduceIte, Set.mem_singleton_iff] at hB
        linarith
    -- For each `B₀ ∈ K`, continuity at `(B₀, 0)` gives an open box `(B₀ - δ, B₀ + δ) × (-ε, ε)`
    have hloc : ∀ B₀ ∈ K, ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
        ∀ B r : ℝ, |B - B₀| < δ → |r| < ε →
          0 < ajProfile row B r ∧
          (pieceV row piece.2.1 piece.2.2 : ℝ) <
            ajProfile row B 0 + (1 / 5 : ℝ) * ajProfile row B r := by
      intro B₀ hB₀
      have hB₀_ne : B₀ ≠ 0 := ne_of_gt (hK_pos B₀ hB₀)
      have hcont : ContinuousAt (fun p : ℝ × ℝ => ajProfile row p.1 p.2) (B₀, 0) :=
        (continuousOn_ajProfile row).continuousAt
          (IsOpen.mem_nhds (isOpen_ne.preimage continuous_fst) hB₀_ne)
      have hval0 : ajProfile row B₀ 0 = (row.P0 : ℝ) := ajProfile_zero row B₀
      let gap : ℝ := min ((row.P0 : ℝ) / 2)
        (((1 + 1 / 5 : ℝ) * (row.P0 : ℝ) - (pieceV row piece.2.1 piece.2.2 : ℝ)) * 2)
      have hgap : 0 < gap := lt_min (by linarith) (by linarith)
      have hnhds := Metric.continuousAt_iff.mp hcont gap hgap
      obtain ⟨ρ, hρpos, hρ⟩ := hnhds
      refine ⟨ρ / 2, ρ / 2, by linarith, by linarith, fun B r hB hr => ?_⟩
      have hdist : dist (B, r) (B₀, (0 : ℝ)) < ρ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
        exact max_lt (by linarith) (by linarith)
      have hdiff := hρ hdist
      rw [Real.dist_eq, hval0] at hdiff
      have habs := abs_lt.mp hdiff
      have hgap1 : gap ≤ (row.P0 : ℝ) / 2 := min_le_left _ _
      have hgap2 : gap ≤ ((1 + 1 / 5 : ℝ) * (row.P0 : ℝ) - (pieceV row piece.2.1 piece.2.2 : ℝ)) * 2 :=
        min_le_right _ _
      have hpos_r : 0 < ajProfile row B r := by linarith
      have hlt_r : (pieceV row piece.2.1 piece.2.2 : ℝ) <
          ajProfile row B 0 + (1 / 5 : ℝ) * ajProfile row B r := by
        rw [ajProfile_zero]
        linarith
      exact ⟨hpos_r, hlt_r⟩
    choose δ ε hδpos hεpos hbox using fun (B₀ : K) => hloc B₀.1 B₀.2
    have hcov : K ⊆ ⋃ B₀ : K, Metric.ball B₀.1 (δ B₀) := fun B hB =>
      Set.mem_iUnion.mpr ⟨⟨B, hB⟩, Metric.mem_ball_self (hδpos ⟨B, hB⟩)⟩
    obtain ⟨s, hs⟩ := hK_compact.elim_finite_subcover (fun B₀ : K => Metric.ball B₀.1 (δ B₀))
      (fun _ => Metric.isOpen_ball) hcov
    let r_p : ℝ := s.inf' (by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp] at hs
        have hK_ne : K.Nonempty := by
          by_cases hm : row.isMoving
          · simp only [K, hm, ↓reduceIte]
            have hle : piece.2.1 ≤ piece.2.2 := (moving_piece_bounds piece hp row hrow hm).1
            exact ⟨(piece.2.1 : ℝ), Set.left_mem_Icc.mpr (by exact_mod_cast hle)⟩
          · simp [K, hm]
        obtain ⟨x, hx⟩ := hK_ne
        have := hs hx
        simp at this) (fun B₀ => ε B₀ / 2)
    have hr_pos : 0 < r_p := by
      rw [Finset.lt_inf'_iff]
      intro B₀ _
      linarith [hεpos B₀]
    refine ⟨r_p, hr_pos, fun B hB r hr0 hrrp => ?_⟩
    have hBK : B ∈ K := by
      by_cases hm : row.isMoving
      · simp only [hm, ↓reduceIte] at hB
        simp only [K, hm, ↓reduceIte, Set.mem_Icc]
        exact hB
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hB
        simp only [K, hm, Bool.false_eq_true, ↓reduceIte, Set.mem_singleton_iff]
        exact hB
    have hmem := hs hBK
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨B₀, hB₀s, hBball⟩ := hmem
    rw [Metric.mem_ball, Real.dist_eq] at hBball
    have hr_lt : |r| < ε B₀ := by
      rw [abs_of_nonneg hr0]
      have hle : r_p ≤ ε B₀ / 2 := Finset.inf'_le _ hB₀s
      linarith [hεpos B₀]
    exact hbox B₀ B r hBball hr_lt

/-- The 18 pieces of `ajExtraCheckPieces` cover the entire half-line `[2.3, ∞)`. -/
private lemma exists_piece_covering (T : ℝ) (hT : 23 / 10 ≤ T) :
    ∃ piece ∈ ajExtraCheckPieces,
      (piece.2.1 : ℝ) ≤ T ∧ (piece.2.2 = 0 ∨ T ≤ (piece.2.2 : ℝ)) := by
  by_cases h0 : T ≤ 265 / 100
  · exact ⟨(0, 23/10, 265/100), by simp [ajExtraCheckPieces], by push_cast; linarith, Or.inr (by push_cast; linarith)⟩
  by_cases h1 : T ≤ 31 / 10
  · exact ⟨(1, 265/100, 31/10), by simp [ajExtraCheckPieces], by push_cast; linarith, Or.inr (by push_cast; linarith)⟩
  by_cases h2 : T ≤ 37 / 10
  · exact ⟨(2, 31/10, 37/10), by simp [ajExtraCheckPieces], by push_cast; linarith, Or.inr (by push_cast; linarith)⟩
  by_cases h3 : T ≤ 435 / 100
  · exact ⟨(3, 37/10, 435/100), by simp [ajExtraCheckPieces], by push_cast; linarith, Or.inr (by push_cast; linarith)⟩
  by_cases h4a : T ≤ 4675 / 1000
  · exact ⟨(4, 435/100, 4675/1000), by simp [ajExtraCheckPieces], by push_cast; linarith, Or.inr (by push_cast; linarith)⟩
  by_cases h4b : T ≤ 5
  · exact ⟨(4, 4675/1000, 5), by simp [ajExtraCheckPieces], by push_cast; linarith, Or.inr (by push_cast; linarith)⟩
  by_cases h5 : T ≤ 58 / 10
  · exact ⟨(5, 5, 58/10), by simp [ajExtraCheckPieces], by push_cast; linarith, Or.inr (by push_cast; linarith)⟩
  by_cases h6 : T ≤ 69 / 10
  · exact ⟨(6, 58/10, 69/10), by simp [ajExtraCheckPieces], by push_cast; linarith, Or.inr (by push_cast; linarith)⟩
  by_cases h7 : T ≤ 84 / 10
  · exact ⟨(7, 69/10, 84/10), by simp [ajExtraCheckPieces], by push_cast; linarith, Or.inr (by push_cast; linarith)⟩
  by_cases h8 : T ≤ 105 / 10
  · exact ⟨(8, 84/10, 105/10), by simp [ajExtraCheckPieces], by push_cast; linarith, Or.inr (by push_cast; linarith)⟩
  by_cases h9 : T ≤ 14
  · exact ⟨(9, 105/10, 14), by simp [ajExtraCheckPieces], by push_cast; linarith, Or.inr (by push_cast; linarith)⟩
  by_cases h10 : T ≤ 20
  · exact ⟨(10, 14, 20), by simp [ajExtraCheckPieces], by push_cast; linarith, Or.inr (by push_cast; linarith)⟩
  by_cases h11 : T ≤ 34
  · exact ⟨(11, 20, 34), by simp [ajExtraCheckPieces], by push_cast; linarith, Or.inr (by push_cast; linarith)⟩
  by_cases h12 : T ≤ 70
  · exact ⟨(12, 34, 70), by simp [ajExtraCheckPieces], by push_cast; linarith, Or.inr (by push_cast; linarith)⟩
  by_cases h13 : T ≤ 120
  · exact ⟨(13, 70, 120), by simp [ajExtraCheckPieces], by push_cast; linarith, Or.inr (by push_cast; linarith)⟩
  by_cases h14 : T ≤ 200
  · exact ⟨(14, 120, 200), by simp [ajExtraCheckPieces], by push_cast; linarith, Or.inr (by push_cast; linarith)⟩
  by_cases h15 : T ≤ 600
  · exact ⟨(15, 200, 600), by simp [ajExtraCheckPieces], by push_cast; linarith, Or.inr (by push_cast; linarith)⟩
  · exact ⟨(16, 600, 0), by simp [ajExtraCheckPieces], by push_cast; linarith, Or.inl rfl⟩

/-- Steep-range analytic inequality: for `a > 0` with `π² / a ≤ 2.3` and `r ∈ [0, 1/10]`,
`1 + 24.2 exp(-2a) < 1 + (1/5) exp(-a r²)`. -/
private lemma steep_range_radius_bound (a r : ℝ) (ha : 0 < a) (hT : Real.pi ^ 2 / a ≤ 23 / 10)
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 10) :
    1 + (242 / 10 : ℝ) * Real.exp (-2 * a) < 1 + (1 / 5 : ℝ) * Real.exp (-a * r ^ 2) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have ha_ge : (90 / 23 : ℝ) < a := by
    have h1 : (23 / 10 : ℝ) * a ≥ Real.pi ^ 2 := by
      rwa [div_le_iff₀ ha] at hT
    nlinarith
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have harg : (7 : ℝ) < (2 - r ^ 2) * a := by
    have hr2 : r ^ 2 ≤ 1 / 100 := by nlinarith
    nlinarith
  have hexp7 : (128 : ℝ) < Real.exp ((2 - r ^ 2) * a) := by
    have h1 : (2 : ℝ) ^ (7 : ℕ) ≤ (Real.exp 1) ^ (7 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hexp1 7
    have h2 : (Real.exp 1) ^ (7 : ℕ) = Real.exp 7 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have h3 : Real.exp 7 < Real.exp ((2 - r ^ 2) * a) := Real.exp_lt_exp.mpr harg
    norm_num at h1
    linarith
  have hpos : 0 < Real.exp (-2 * a) := Real.exp_pos _
  have hsplit : Real.exp (-a * r ^ 2) = Real.exp ((2 - r ^ 2) * a) * Real.exp (-2 * a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  nlinarith

/-- Full §2 analytic upgrade theorem (`§2`): from `InputAJ` and our Lean-verified 18-piece
rational certificate, there exists a uniform positive radius `r₀ ∈ (0, 0.85)` such that every
competitive sequence at any Gaussian rate `a > 0` has upper limiting boosted weight `≤ 1.8`. -/
theorem sec2_uniform_boosted_weight_bound_proof (hAJ : InputAJ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 85 / 100 ∧
      ∀ (Y : ℕ → List E4) (R : ℕ → ℝ) (a : ℝ),
        0 < a →
        (∀ j, 0 < R j) → Tendsto R atTop atTop →
        (∀ j, (Y j).length ≠ 0) → (∀ j, ListInBall (Y j) (R j)) →
        ENNReal.ofReal (1 / 2 : ℝ) ≤
          Filter.liminf
            (fun j => ENNReal.ofReal (((Y j).length : ℝ) / volume.real (Metric.ball (0 : E4) (R j))))
            atTop →
        Filter.limsup (fun j => ENNReal.ofReal (finiteEnergy a (Y j))) atTop ≤
          ENNReal.ofReal (energyD4 a) →
        Filter.limsup (fun j => ENNReal.ofReal (finiteWeightedSum (ajBoostedWeight r₀) (Y j)))
          atTop ≤ ENNReal.ofReal (18 / 10 : ℝ) := by
  -- Extract a positive radius for each of the 18 pieces
  have hpiece_ex : ∀ piece ∈ ajExtraCheckPieces, ∃ r_p : ℝ, 0 < r_p ∧
      match ajDataRows[piece.1]? with
      | some row =>
        ∀ (B : ℝ),
          (if row.isMoving then (piece.2.1 : ℝ) ≤ B ∧ B ≤ (piece.2.2 : ℝ) else B = 4) →
          ∀ r : ℝ, 0 ≤ r → r ≤ r_p →
            0 < ajProfile row B r ∧
            (pieceV row piece.2.1 piece.2.2 : ℝ) <
              ajProfile row B 0 + (1 / 5 : ℝ) * ajProfile row B r
      | none => False := by
    intro piece hp
    have h := exists_radius_for_piece piece hp
    cases hrow : ajDataRows[piece.1]? with
    | none => simp [hrow] at h
    | some row =>
      simp only [hrow] at h ⊢
      exact h
  choose rPiece hrPiece_pos hrPiece_spec using hpiece_ex
  -- Take minimum over 1/10 and all 18 piece radii via `List.foldl min`
  let radii : List ℝ := ajExtraCheckPieces.attach.map fun p => rPiece p.1 p.2
  have hradii_pos : ∀ x ∈ radii, 0 < x := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨p, _, rfl⟩
    exact hrPiece_pos p.1 p.2
  have hfold_pos : ∀ (l : List ℝ) (init : ℝ), 0 < init → (∀ x ∈ l, 0 < x) → 0 < l.foldl min init := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons a t ih =>
      intro init hi hl
      simp only [List.foldl_cons]
      exact ih (min init a) (lt_min hi (hl a List.mem_cons_self))
        (fun x hx => hl x (List.mem_cons_of_mem a hx))
  have hfold_le_init : ∀ (l : List ℝ) (init : ℝ), l.foldl min init ≤ init := by
    intro l
    induction l with
    | nil => intro init; exact le_refl _
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons]
      exact le_trans (ih (min init a)) (min_le_left _ _)
  have hfold_le_mem : ∀ (l : List ℝ) (init x : ℝ), x ∈ l → l.foldl min init ≤ x := by
    intro l
    induction l with
    | nil => intro init x hx; cases hx
    | cons a t ih =>
      intro init x hx
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact le_trans (hfold_le_init t (min init x)) (min_le_right _ _)
      · exact ih (min init a) x hxt
  let r₀ : ℝ := radii.foldl min (1 / 10 : ℝ)
  have hr₀_pos : 0 < r₀ := hfold_pos radii (1 / 10) (by norm_num) hradii_pos
  have hr₀_le_tenth : r₀ ≤ 1 / 10 := hfold_le_init radii (1 / 10)
  have hr₀_lt_85 : r₀ < 85 / 100 := by linarith
  refine ⟨r₀, hr₀_pos, hr₀_lt_85, fun Y R a ha hRpos hRtop hN hball hdens henergy => ?_⟩
  set T : ℝ := Real.pi ^ 2 / a
  by_cases hsteep : T ≤ 23 / 10
  · -- Steep range
    have hrow4 := hAJ.steep_row4_passes a ha hsteep
    have hrow0 := steep_range_radius_bound a r₀ ha hsteep (le_of_lt hr₀_pos) hr₀_le_tenth
    have hmin : 1 + (242 / 10 : ℝ) * Real.exp (-2 * a) <
        1 + (18 / 10 : ℝ) *
          min (Real.exp (-a * r₀ ^ 2) / 9) (Real.exp (-a * (110 / 100 : ℝ) ^ 2) / 2) := by
      rw [mul_min_of_nonneg _ _ (by norm_num), add_min]
      refine lt_min ?_ ?_
      · have : (18 / 10 : ℝ) * (Real.exp (-a * r₀ ^ 2) / 9) =
            (1 / 5 : ℝ) * Real.exp (-a * r₀ ^ 2) := by ring
        linarith
      · have : (18 / 10 : ℝ) * (Real.exp (-a * (110 / 100 : ℝ) ^ 2) / 2) =
            (9 / 10 : ℝ) * Real.exp (-a * (110 / 100 : ℝ) ^ 2) := by ring
        linarith
    exact hAJ.steep_test_criterion a 9 r₀ 2 (110 / 100)
      ha hsteep hr₀_pos (by linarith) (by norm_num) (by norm_num) (by norm_num)
      hmin Y R hRpos hRtop hN hball hdens henergy
  · -- Moving and fixed polynomial ranges
    obtain ⟨rhs, hrhs_valid, hrhs_crit⟩ := hAJ.poly_profile_rhs
    obtain ⟨piece, hpmem, hα, hβ⟩ := exists_piece_covering T (by linarith)
    have hvalid := hrhs_valid a piece ha hpmem hα hβ
    have hcrit := hrhs_crit a piece 9 r₀ 2 (110 / 100) ha hpmem hα hβ
      hr₀_pos (by linarith) (by norm_num) (by norm_num) (by norm_num)
    have hspec := hrPiece_spec piece hpmem
    cases hrow : ajDataRows[piece.1]? with
    | none => simp [hrow] at hvalid
    | some row =>
      simp only [hrow] at hvalid hcrit hspec
      obtain ⟨hrhs_le, hf110_pos, hrow4⟩ := hvalid
      set B : ℝ := if row.isMoving then T else 4
      have hBcond : if row.isMoving then (piece.2.1 : ℝ) ≤ B ∧ B ≤ (piece.2.2 : ℝ) else B = 4 := by
        by_cases hm : row.isMoving
        · simp only [hm, ↓reduceIte, B]
          refine ⟨hα, ?_⟩
          rcases hβ with hβ0 | hβle
          · exact absurd hβ0 (moving_piece_bounds piece hpmem row hrow hm).2
          · exact hβle
        · simp [hm, B]
      have hr₀_le_piece : r₀ ≤ rPiece piece hpmem := by
        refine hfold_le_mem radii (1 / 10) (rPiece piece hpmem) ?_
        rw [List.mem_map]
        exact ⟨⟨piece, hpmem⟩, List.mem_attach _ _, rfl⟩
      obtain ⟨hfr₀_pos, hrow0⟩ := hspec B hBcond r₀ (le_of_lt hr₀_pos) hr₀_le_piece
      have hmin : rhs row a <
          ajProfile row B 0 + (18 / 10 : ℝ) *
            min (ajProfile row B r₀ / 9) (ajProfile row B (110 / 100) / 2) := by
        rw [mul_min_of_nonneg _ _ (by norm_num), add_min]
        refine lt_min ?_ ?_
        · have : (18 / 10 : ℝ) * (ajProfile row B r₀ / 9) = (1 / 5 : ℝ) * ajProfile row B r₀ := by ring
          linarith
        · have : (18 / 10 : ℝ) * (ajProfile row B (110 / 100) / 2) =
              (9 / 10 : ℝ) * ajProfile row B (110 / 100) := by ring
          linarith
      exact hcrit hfr₀_pos hf110_pos hmin Y R hRpos hRtop hN hball hdens henergy

end LocalSqDist
