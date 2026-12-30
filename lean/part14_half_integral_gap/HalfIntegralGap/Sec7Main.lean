-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HalfIntegralGap.Statements
public import HalfIntegralGap.VagueInfra

/-!
# Section 7: One Approximate Ball (`Theorem 1`) and Recurrent Patches (`Theorem 2`)

Proves:
1. `theorem1_of_exactHalfInt_and_H`: upgrades global exact half-integrality rigidity
   (`ExactHalfIntStmt`) to one approximate ball (`Theorem1Stmt`) via vague compactness
   (`unitGap_vague_compact`) and `H_OneBallRigidity` (`H` Theorem 2).
2. `theorem2_of_theorem1_and_G`: proves high-density Gaussian comparison for `L`-recurrent
   half-integral patches under `(1 ± ε)`-bi-Lipschitz homeomorphisms and `≤ ε` individual
   motions (`Theorem2Stmt`) via `Theorem1Stmt` and `G_GapReduction` (`G` Theorem 2).
-/

@[expose] public section
noncomputable section

namespace HalfIntegralGap.Sec7Main

open Real Filter HalfIntegralGap.VagueInfra
open scoped InnerProductSpace Topology Classical

/-- **§7 Theorem 1:** From `ExactHalfIntStmt` and `H_OneBallRigidity`, proves `Theorem1Stmt`. -/
theorem theorem1_of_exactHalfInt_and_H
    (hExact : ExactHalfIntStmt)
    (hH : H_OneBallRigidity) :
    Theorem1Stmt := by
  refine ⟨?_, hExact⟩
  by_contra hfail
  push Not at hfail
  -- For each n : ℕ, take counterexample X n with R = n + 1, η = 1 / (n + 1), recentered at 0
  have hseq : ∀ n : ℕ, ∃ X : Config,
      X.TranslationBounded ∧ X.UnitGap ∧
      HalfIntBall X ((n : ℝ) + 1) (1 / ((n : ℝ) + 1)) 0 ∧ ¬ X.Rigid := by
    intro n
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hη : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨X₀, hTB, hGap, ⟨c, hc⟩, hNR⟩ := hfail ((n : ℝ) + 1) (1 / ((n : ℝ) + 1)) hR hη
    refine ⟨X₀.translate (-c), translationBounded_translate hTB (-c),
      unitGap_translate hGap (-c), ?_, fun hR' => hNR ((rigid_iff_translate (-c)).mp hR')⟩
    intro i j hi hj
    have hi' : dist (X₀.pos i) c < (n : ℝ) + 1 := by
      simpa [Config.translate, dist_eq_norm, sub_eq_add_neg] using hi
    have hj' : dist (X₀.pos j) c < (n : ℝ) + 1 := by
      simpa [Config.translate, dist_eq_norm, sub_eq_add_neg] using hj
    have hdiff : (X₀.translate (-c)).pos i - (X₀.translate (-c)).pos j = X₀.pos i - X₀.pos j := by
      simp [Config.translate]
    rw [hdiff]
    exact hc i j hi' hj'
  choose X hTB hGap hBall hNR using hseq
  obtain ⟨s, Y, hs_mono, hv, hY_TB, hY_Gap⟩ := unitGap_vague_compact hGap
  -- Show AllHalfInt Y
  have hY_half : AllHalfInt Y := by
    intro i j
    -- Show dist(‖Y.pos i - Y.pos j‖², (1/2)ℤ) < ε for every ε > 0
    let t : ℝ := ‖Y.pos i - Y.pos j‖ ^ 2
    let m0 : ℤ := round (2 * t)
    suffices h0 : |t - (m0 : ℝ) / 2| = 0 by
      exact ⟨m0, sub_eq_zero.mp (abs_eq_zero.mp h0)⟩
    apply le_antisymm _ (abs_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    let M : ℝ := max ‖Y.pos i‖ ‖Y.pos j‖ + 2
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := min (1 / 2) (ε / (16 * (M + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hev_i := vague_eventually_near_site hv i hδ_pos
    have hev_j := vague_eventually_near_site hv j hδ_pos
    have hsn_inf : Tendsto (fun k => ((s k : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hs_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    have hev_R : ∀ᶠ (k : ℕ) in atTop, M < (s k : ℝ) + 1 :=
      hsn_inf.eventually (Filter.eventually_gt_atTop M)
    have hev_η : ∀ᶠ (k : ℕ) in atTop, 1 / ((s k : ℝ) + 1) < ε / 2 := by
      have : ∀ᶠ (k : ℕ) in atTop, 2 / ε < (s k : ℝ) + 1 :=
        hsn_inf.eventually (Filter.eventually_gt_atTop (2 / ε))
      filter_upwards [this] with k hk
      have hpos : (0 : ℝ) < (s k : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
      have h1 := (div_lt_iff₀ hε).mp hk
      linarith
    obtain ⟨k, ⟨ii, hii⟩, ⟨jj, hjj⟩, hRk, hηk⟩ :=
      (hev_i.and (hev_j.and (hev_R.and hev_η))).exists
    change dist ((X (s k)).pos ii) (Y.pos i) < δ at hii
    change dist ((X (s k)).pos jj) (Y.pos j) < δ at hjj
    have hii_ball : dist ((X (s k)).pos ii) 0 < (s k : ℝ) + 1 := by
      rw [dist_zero_right]
      have htri := dist_triangle ((X (s k)).pos ii) (Y.pos i) 0
      simp only [dist_zero_right] at htri
      have hδle : δ ≤ 1 / 2 := min_le_left _ _
      have hMle : ‖Y.pos i‖ + 2 ≤ M := by dsimp only [M]; linarith [le_max_left ‖Y.pos i‖ ‖Y.pos j‖]
      linarith
    have hjj_ball : dist ((X (s k)).pos jj) 0 < (s k : ℝ) + 1 := by
      rw [dist_zero_right]
      have htri := dist_triangle ((X (s k)).pos jj) (Y.pos j) 0
      simp only [dist_zero_right] at htri
      have hδle : δ ≤ 1 / 2 := min_le_left _ _
      have hMle : ‖Y.pos j‖ + 2 ≤ M := by dsimp only [M]; linarith [le_max_right ‖Y.pos i‖ ‖Y.pos j‖]
      linarith
    obtain ⟨m, hm⟩ := hBall (s k) ii jj hii_ball hjj_ball
    -- Bound |t - ‖X_k ii - X_k jj‖²| < ε / 2
    have hdiff_norm : |‖Y.pos i - Y.pos j‖ - ‖(X (s k)).pos ii - (X (s k)).pos jj‖| ≤ 2 * δ := by
      have h1 : ‖(Y.pos i - Y.pos j) - ((X (s k)).pos ii - (X (s k)).pos jj)‖ ≤ 2 * δ := by
        have heq : (Y.pos i - Y.pos j) - ((X (s k)).pos ii - (X (s k)).pos jj) =
            (Y.pos i - (X (s k)).pos ii) + ((X (s k)).pos jj - Y.pos j) := by abel
        rw [heq]
        calc ‖(Y.pos i - (X (s k)).pos ii) + ((X (s k)).pos jj - Y.pos j)‖
            ≤ ‖Y.pos i - (X (s k)).pos ii‖ + ‖(X (s k)).pos jj - Y.pos j‖ := norm_add_le _ _
          _ = dist ((X (s k)).pos ii) (Y.pos i) + dist ((X (s k)).pos jj) (Y.pos j) := by
              rw [dist_comm ((X (s k)).pos ii), dist_eq_norm, dist_eq_norm]
          _ ≤ 2 * δ := by linarith
      exact (abs_norm_sub_norm_le _ _).trans h1
    have hsum_norm : ‖Y.pos i - Y.pos j‖ + ‖(X (s k)).pos ii - (X (s k)).pos jj‖ ≤ 4 * (M + 1) := by
      have hYij : ‖Y.pos i - Y.pos j‖ ≤ 2 * M := by
        have h1 := norm_sub_le (Y.pos i) (Y.pos j)
        have hiM : ‖Y.pos i‖ ≤ M := by dsimp only [M]; linarith [le_max_left ‖Y.pos i‖ ‖Y.pos j‖]
        have hjM : ‖Y.pos j‖ ≤ M := by dsimp only [M]; linarith [le_max_right ‖Y.pos i‖ ‖Y.pos j‖]
        linarith
      have hXij : ‖(X (s k)).pos ii - (X (s k)).pos jj‖ ≤ ‖Y.pos i - Y.pos j‖ + 2 * δ := by
        linarith [(abs_le.mp hdiff_norm).1]
      have hδle : δ ≤ 1 / 2 := min_le_left _ _
      linarith
    have hsq_diff : |t - ‖(X (s k)).pos ii - (X (s k)).pos jj‖ ^ 2| ≤ ε / 2 := by
      dsimp only [t]
      have hfac : ‖Y.pos i - Y.pos j‖ ^ 2 - ‖(X (s k)).pos ii - (X (s k)).pos jj‖ ^ 2 =
          (‖Y.pos i - Y.pos j‖ - ‖(X (s k)).pos ii - (X (s k)).pos jj‖) *
          (‖Y.pos i - Y.pos j‖ + ‖(X (s k)).pos ii - (X (s k)).pos jj‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hδ2 : δ ≤ ε / (16 * (M + 1)) := min_le_right _ _
      calc |‖Y.pos i - Y.pos j‖ - ‖(X (s k)).pos ii - (X (s k)).pos jj‖| *
            (‖Y.pos i - Y.pos j‖ + ‖(X (s k)).pos ii - (X (s k)).pos jj‖)
          ≤ (2 * δ) * (4 * (M + 1)) :=
            mul_le_mul hdiff_norm hsum_norm (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = 8 * (M + 1) * δ := by ring
        _ ≤ 8 * (M + 1) * (ε / (16 * (M + 1))) :=
            mul_le_mul_of_nonneg_left hδ2 (by positivity)
        _ = ε / 2 := by field_simp; ring
    have htm : |t - (m : ℝ) / 2| < ε := by
      have htri := abs_add_le (t - ‖(X (s k)).pos ii - (X (s k)).pos jj‖ ^ 2)
        (‖(X (s k)).pos ii - (X (s k)).pos jj‖ ^ 2 - (m : ℝ) / 2)
      have heq : (t - ‖(X (s k)).pos ii - (X (s k)).pos jj‖ ^ 2) +
          (‖(X (s k)).pos ii - (X (s k)).pos jj‖ ^ 2 - (m : ℝ) / 2) = t - (m : ℝ) / 2 := by ring
      rw [heq] at htri
      linarith
    -- Since m0 = round(2t) minimizes |t - m/2|, |t - m0/2| ≤ |t - m/2| < ε
    have hnear : |t - (m0 : ℝ) / 2| ≤ |t - (m : ℝ) / 2| := by
      have h1 : |2 * t - (m0 : ℝ)| ≤ 1 / 2 := by
        simpa [m0, abs_sub_comm] using abs_sub_round (2 * t)
      have h2 : |2 * t - (m0 : ℝ)| ≤ |2 * t - (m : ℝ)| := by
        by_cases heqm : m = m0
        · rw [heqm]
        · have hdiff : (1 : ℝ) ≤ |(m0 : ℝ) - (m : ℝ)| := by
            have : (1 : ℤ) ≤ |m0 - m| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm heqm))
            exact_mod_cast this
          have htri : |(m0 : ℝ) - (m : ℝ)| ≤ |2 * t - (m0 : ℝ)| + |2 * t - (m : ℝ)| := by
            have : (m0 : ℝ) - (m : ℝ) = (2 * t - (m : ℝ)) - (2 * t - (m0 : ℝ)) := by ring
            rw [this]
            calc |(2 * t - (m : ℝ)) - (2 * t - (m0 : ℝ))|
                ≤ |2 * t - (m : ℝ)| + |2 * t - (m0 : ℝ)| := abs_sub _ _
              _ = |2 * t - (m0 : ℝ)| + |2 * t - (m : ℝ)| := add_comm _ _
          linarith
      have hs1 : |t - (m0 : ℝ) / 2| = |2 * t - (m0 : ℝ)| / 2 := by
        have : t - (m0 : ℝ) / 2 = (2 * t - (m0 : ℝ)) / 2 := by ring
        rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hs2 : |t - (m : ℝ) / 2| = |2 * t - (m : ℝ)| / 2 := by
        have : t - (m : ℝ) / 2 = (2 * t - (m : ℝ)) / 2 := by ring
        rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hs1, hs2]; linarith
    linarith
  -- Apply ExactHalfIntStmt to Y, then H_OneBallRigidity to X (s k)!
  have hY_rigid : Y.Rigid := hExact Y hY_TB hY_Gap hY_half
  obtain ⟨e₀, r₀, he₀, hr₀, hOne⟩ := hH
  obtain ⟨k, hk⟩ := (vague_to_rigid_implies_eventually_window hv hY_rigid he₀ hr₀).exists
  exact hNR (s k) (hOne (X (s k)) (hTB (s k)) (hGap (s k)) ⟨0, hk⟩)

/-- **§7 Theorem 2:** From `Theorem1Stmt` and `G_GapReduction`, proves `Theorem2Stmt`. -/
theorem theorem2_of_theorem1_and_G
    (hThm1 : Theorem1Stmt)
    (hG : G_GapReduction) :
    Theorem2Stmt := by
  obtain ⟨R, η, hR, hη, hOneBall⟩ := hThm1.1
  let R₁ : ℝ := 2 * R + 2
  let η₁ : ℝ := η / 3
  have hR₁ : 0 < R₁ := by dsimp only [R₁]; linarith
  have hη₁ : 0 < η₁ := by dsimp only [η₁]; positivity
  -- Choose ε ∈ (0, 1/4) small enough for both margin inequalities in §7
  let ε : ℝ := min (1 / 8) (min ((R₁ - (R + 1)) / (2 * (R₁ + 1)))
    ((η / 6) / ((2 * R₁ + 2) * (4 * R₁ + 2 * R₁ + 2))))
  have hε_pos : 0 < ε := by
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · have hnum : 0 < R₁ - (R + 1) := by dsimp only [R₁]; linarith
      positivity
    · positivity
  have hε_lt : ε < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_rad : R + 1 < (1 - ε) * R₁ - ε := by
    have hle : ε ≤ (R₁ - (R + 1)) / (2 * (R₁ + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hmul : ε * (R₁ + 1) ≤ (R₁ - (R + 1)) / 2 := by
      have hpos : (0 : ℝ) < R₁ + 1 := by positivity
      calc ε * (R₁ + 1) ≤ ((R₁ - (R + 1)) / (2 * (R₁ + 1))) * (R₁ + 1) :=
            mul_le_mul_of_nonneg_right hle hpos.le
        _ = (R₁ - (R + 1)) / 2 := by field_simp
    have hRdiff : 0 < R₁ - (R + 1) := by dsimp only [R₁]; linarith
    linarith
  have hε_sq : (2 * R₁ * ε + 2 * ε) * (4 * R₁ + 2 * R₁ * ε + 2 * ε) < η / 3 := by
    have hle1 : ε ≤ 1 / 8 := min_le_left _ _
    have hle2 : ε ≤ (η / 6) / ((2 * R₁ + 2) * (4 * R₁ + 2 * R₁ + 2)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hfac1 : 2 * R₁ * ε + 2 * ε = (2 * R₁ + 2) * ε := by ring
    have hfac2 : 4 * R₁ + 2 * R₁ * ε + 2 * ε ≤ 4 * R₁ + 2 * R₁ + 2 := by nlinarith
    have hprod : (2 * R₁ * ε + 2 * ε) * (4 * R₁ + 2 * R₁ * ε + 2 * ε) ≤ η / 6 := by
      rw [hfac1]
      calc (2 * R₁ + 2) * ε * (4 * R₁ + 2 * R₁ * ε + 2 * ε)
          ≤ (2 * R₁ + 2) * ε * (4 * R₁ + 2 * R₁ + 2) :=
            mul_le_mul_of_nonneg_left hfac2 (by positivity)
        _ = ε * ((2 * R₁ + 2) * (4 * R₁ + 2 * R₁ + 2)) := by ring
        _ ≤ ((η / 6) / ((2 * R₁ + 2) * (4 * R₁ + 2 * R₁ + 2))) *
              ((2 * R₁ + 2) * (4 * R₁ + 2 * R₁ + 2)) :=
            mul_le_mul_of_nonneg_right hle2 (by positivity)
        _ = η / 6 := by field_simp
    linarith
  refine ⟨R₁, η₁, ε, hR₁, hη₁, hε_pos, fun L hL => ?_⟩
  -- Define constant sequence of classes C _ := all valid deformed final configs X with HalfDensity
  let C : ℕ → Set Config := fun _ =>
    {X | X.HalfDensity ∧ ∃ (Y : Config) (T : E4 ≃ₜ E4),
      RecurrentHalfIntBalls Y L R₁ η₁ ∧ BiLipschitzHomeo T ε ∧ DeformedFrom Y X T ε}
  have hGL : GapLimits C := by
    intro n X t Z _ hX hv hZ_TB hZ_Gap
    -- For each k, pick an image patch center c_k within (1 + ε) L of 0 in (X k).translate (t k)
    have hcenter : ∀ k : ℕ, ∃ c : E4, ‖c‖ ≤ (1 + ε) * L ∧
        HalfIntBall ((X k).translate (t k)) (R + 1) (2 * η / 3) c := by
      intro k
      obtain ⟨_, Y, T, hRec, hBiL, ⟨e, he⟩⟩ := hX k
      -- Use surjectivity of T to pull back -t k
      let z₀ : E4 := T.symm (-t k)
      obtain ⟨c₀, hc₀, hYball⟩ := hRec z₀
      let c : E4 := T c₀ + t k
      refine ⟨c, ?_, ?_⟩
      · have h1 : c = T c₀ - T z₀ := by simp [c, z₀]
        rw [h1]
        have h2 := (hBiL c₀ z₀).2
        have h3 : ‖c₀ - z₀‖ ≤ L := by rwa [← dist_eq_norm, dist_comm]
        exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      · intro i j hi hj
        -- Pull back i, j via e to Y: show dist (Y.pos (e i)) c₀ < R₁
        have hin : ∀ u : (X k).Site, dist (((X k).translate (t k)).pos u) c < R + 1 →
            dist (Y.pos (e u)) c₀ < R₁ := by
          intro u hu
          have hu' : ‖(X k).pos u - T c₀‖ < R + 1 := by
            have heq : ((X k).translate (t k)).pos u - c = (X k).pos u - T c₀ := by
              simp [Config.translate, c]
            simpa [dist_eq_norm, heq] using hu
          have hTu : ‖T (Y.pos (e u)) - T c₀‖ < R + 1 + ε := by
            have htri := norm_add_le (T (Y.pos (e u)) - (X k).pos u) ((X k).pos u - T c₀)
            have heq : (T (Y.pos (e u)) - (X k).pos u) + ((X k).pos u - T c₀) =
                T (Y.pos (e u)) - T c₀ := by abel
            rw [heq] at htri
            have hmov : ‖T (Y.pos (e u)) - (X k).pos u‖ ≤ ε := by
              rw [norm_sub_rev]; exact he u
            linarith
          have hlo := (hBiL (Y.pos (e u)) c₀).1
          rw [dist_eq_norm]
          nlinarith
        have hYi := hin i hi
        have hYj := hin j hj
        obtain ⟨m, hm⟩ := hYball (e i) (e j) hYi hYj
        -- Bound |‖X_k i - X_k j‖² - ‖Y(e i) - Y(e j)‖²| < η / 3
        have hYdist : ‖Y.pos (e i) - Y.pos (e j)‖ ≤ 2 * R₁ := by
          have htri := dist_triangle (Y.pos (e i)) c₀ (Y.pos (e j))
          rw [dist_comm c₀] at htri
          rw [← dist_eq_norm]; linarith
        have hd_diff : |‖(X k).pos i - (X k).pos j‖ - ‖Y.pos (e i) - Y.pos (e j)‖| ≤
            2 * R₁ * ε + 2 * ε := by
          have h1 : ‖(X k).pos i - (X k).pos j‖ ≤ ‖T (Y.pos (e i)) - T (Y.pos (e j))‖ + 2 * ε := by
            have heq : (X k).pos i - (X k).pos j =
                ((X k).pos i - T (Y.pos (e i))) + (T (Y.pos (e i)) - T (Y.pos (e j))) +
                (T (Y.pos (e j)) - (X k).pos j) := by abel
            rw [heq]
            calc ‖((X k).pos i - T (Y.pos (e i))) + (T (Y.pos (e i)) - T (Y.pos (e j))) +
                    (T (Y.pos (e j)) - (X k).pos j)‖
                ≤ ‖((X k).pos i - T (Y.pos (e i))) + (T (Y.pos (e i)) - T (Y.pos (e j)))‖ +
                  ‖T (Y.pos (e j)) - (X k).pos j‖ := norm_add_le _ _
              _ ≤ ‖(X k).pos i - T (Y.pos (e i))‖ + ‖T (Y.pos (e i)) - T (Y.pos (e j))‖ +
                  ‖T (Y.pos (e j)) - (X k).pos j‖ := add_le_add (norm_add_le _ _) le_rfl
              _ ≤ ε + ‖T (Y.pos (e i)) - T (Y.pos (e j))‖ + ε := by
                  have hj_rev : ‖T (Y.pos (e j)) - (X k).pos j‖ ≤ ε := by
                    rw [norm_sub_rev]; exact he j
                  linarith [he i]
              _ = ‖T (Y.pos (e i)) - T (Y.pos (e j))‖ + 2 * ε := by ring
          have h2 : ‖T (Y.pos (e i)) - T (Y.pos (e j))‖ ≤ ‖(X k).pos i - (X k).pos j‖ + 2 * ε := by
            have heq : T (Y.pos (e i)) - T (Y.pos (e j)) =
                (T (Y.pos (e i)) - (X k).pos i) + ((X k).pos i - (X k).pos j) +
                ((X k).pos j - T (Y.pos (e j))) := by abel
            rw [heq]
            calc ‖(T (Y.pos (e i)) - (X k).pos i) + ((X k).pos i - (X k).pos j) +
                    ((X k).pos j - T (Y.pos (e j)))‖
                ≤ ‖(T (Y.pos (e i)) - (X k).pos i) + ((X k).pos i - (X k).pos j)‖ +
                  ‖(X k).pos j - T (Y.pos (e j))‖ := norm_add_le _ _
              _ ≤ ‖T (Y.pos (e i)) - (X k).pos i‖ + ‖(X k).pos i - (X k).pos j‖ +
                  ‖(X k).pos j - T (Y.pos (e j))‖ := add_le_add (norm_add_le _ _) le_rfl
              _ ≤ ε + ‖(X k).pos i - (X k).pos j‖ + ε := by
                  have hi_rev : ‖T (Y.pos (e i)) - (X k).pos i‖ ≤ ε := by
                    rw [norm_sub_rev]; exact he i
                  linarith [he j]
              _ = ‖(X k).pos i - (X k).pos j‖ + 2 * ε := by ring
          have hbi := hBiL (Y.pos (e i)) (Y.pos (e j))
          rw [abs_le]; constructor <;> nlinarith
        have hsum_bd : ‖(X k).pos i - (X k).pos j‖ + ‖Y.pos (e i) - Y.pos (e j)‖ ≤
            4 * R₁ + 2 * R₁ * ε + 2 * ε := by
          linarith [(abs_le.mp hd_diff).2]
        have hsq_change : |‖(X k).pos i - (X k).pos j‖ ^ 2 - ‖Y.pos (e i) - Y.pos (e j)‖ ^ 2| < η / 3 := by
          have hfac : ‖(X k).pos i - (X k).pos j‖ ^ 2 - ‖Y.pos (e i) - Y.pos (e j)‖ ^ 2 =
              (‖(X k).pos i - (X k).pos j‖ - ‖Y.pos (e i) - Y.pos (e j)‖) *
              (‖(X k).pos i - (X k).pos j‖ + ‖Y.pos (e i) - Y.pos (e j)‖) := by ring
          rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact (mul_le_mul hd_diff hsum_bd (add_nonneg (norm_nonneg _) (norm_nonneg _))
            (by positivity)).trans_lt hε_sq
        refine ⟨m, ?_⟩
        have htr : ((X k).translate (t k)).pos i - ((X k).translate (t k)).pos j =
            (X k).pos i - (X k).pos j := by simp [Config.translate]
        rw [htr]
        have htri := abs_add_le (‖(X k).pos i - (X k).pos j‖ ^ 2 - ‖Y.pos (e i) - Y.pos (e j)‖ ^ 2)
          (‖Y.pos (e i) - Y.pos (e j)‖ ^ 2 - (m : ℝ) / 2)
        have heq : (‖(X k).pos i - (X k).pos j‖ ^ 2 - ‖Y.pos (e i) - Y.pos (e j)‖ ^ 2) +
            (‖Y.pos (e i) - Y.pos (e j)‖ ^ 2 - (m : ℝ) / 2) =
            ‖(X k).pos i - (X k).pos j‖ ^ 2 - (m : ℝ) / 2 := by ring
        rw [heq] at htri
        dsimp only [η₁] at hm
        linarith
    choose c hc hball using hcenter
    -- Extract convergent subsequence of c_k in closedBall 0 ((1 + ε) * L)
    obtain ⟨clim, _, s, hs_mono, hclim⟩ :=
      (isCompact_closedBall (0 : E4) ((1 + ε) * L)).tendsto_subseq
        (fun k => by rw [Metric.mem_closedBall, dist_zero_right]; exact hc k)
    have hv_sub : Config.Vague (fun k => (X (s k)).translate (t (s k))) Z :=
      fun f hf hfc => (hv f hf hfc).comp hs_mono.tendsto_atTop
    -- Prove HalfIntBall Z R η clim!
    have hZball : HalfIntBall Z R η clim := by
      intro i j hi hj
      let margin : ℝ := min (R - dist (Z.pos i) clim) (R - dist (Z.pos j) clim)
      have hmarg : 0 < margin := lt_min (by linarith) (by linarith)
      let δ : ℝ := min (1 / 4) (min (margin / 4) (η / (24 * (R + 2))))
      have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
      have hev_i := vague_eventually_near_site hv_sub i hδ
      have hev_j := vague_eventually_near_site hv_sub j hδ
      have hev_c : ∀ᶠ (k : ℕ) in atTop, dist (c (s k)) clim < δ :=
        Metric.tendsto_nhds.mp hclim δ hδ
      obtain ⟨k, ⟨ii, hii⟩, ⟨jj, hjj⟩, hck⟩ := (hev_i.and (hev_j.and hev_c)).exists
      have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
      have hii_ball : dist (((X (s k)).translate (t (s k))).pos ii) (c (s k)) < R + 1 := by
        have h1 := dist_triangle (((X (s k)).translate (t (s k))).pos ii) (Z.pos i) clim
        have h2 := dist_triangle (((X (s k)).translate (t (s k))).pos ii) clim (c (s k))
        rw [dist_comm clim] at h2
        linarith
      have hjj_ball : dist (((X (s k)).translate (t (s k))).pos jj) (c (s k)) < R + 1 := by
        have h1 := dist_triangle (((X (s k)).translate (t (s k))).pos jj) (Z.pos j) clim
        have h2 := dist_triangle (((X (s k)).translate (t (s k))).pos jj) clim (c (s k))
        rw [dist_comm clim] at h2
        linarith
      obtain ⟨m, hm⟩ := hball (s k) ii jj hii_ball hjj_ball
      -- Bound |‖Z i - Z j‖² - ‖X_k ii - X_k jj‖²| ≤ η / 3
      let u := ((X (s k)).translate (t (s k))).pos ii
      let v := ((X (s k)).translate (t (s k))).pos jj
      have hdiff_n : |‖Z.pos i - Z.pos j‖ - ‖u - v‖| ≤ 2 * δ := by
        have h1 : ‖(Z.pos i - Z.pos j) - (u - v)‖ ≤ 2 * δ := by
          have heq : (Z.pos i - Z.pos j) - (u - v) = (Z.pos i - u) + (v - Z.pos j) := by abel
          rw [heq]
          calc ‖(Z.pos i - u) + (v - Z.pos j)‖
              ≤ ‖Z.pos i - u‖ + ‖v - Z.pos j‖ := norm_add_le _ _
            _ = dist u (Z.pos i) + dist v (Z.pos j) := by rw [dist_comm u, dist_eq_norm, dist_eq_norm]
            _ ≤ 2 * δ := by linarith
        exact (abs_norm_sub_norm_le _ _).trans h1
      have hZij : ‖Z.pos i - Z.pos j‖ ≤ 2 * R := by
        have htri := dist_triangle (Z.pos i) clim (Z.pos j)
        rw [dist_comm clim] at htri
        rw [← dist_eq_norm]; linarith
      have hsum_n : ‖Z.pos i - Z.pos j‖ + ‖u - v‖ ≤ 4 * (R + 2) := by
        have huv : ‖u - v‖ ≤ ‖Z.pos i - Z.pos j‖ + 2 * δ := by linarith [(abs_le.mp hdiff_n).1]
        linarith
      have hsq_err : |‖Z.pos i - Z.pos j‖ ^ 2 - ‖u - v‖ ^ 2| ≤ η / 3 := by
        have hfac : ‖Z.pos i - Z.pos j‖ ^ 2 - ‖u - v‖ ^ 2 =
            (‖Z.pos i - Z.pos j‖ - ‖u - v‖) * (‖Z.pos i - Z.pos j‖ + ‖u - v‖) := by ring
        rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        have hδ_eta : δ ≤ η / (24 * (R + 2)) :=
          (min_le_right _ _).trans (min_le_right _ _)
        calc |‖Z.pos i - Z.pos j‖ - ‖u - v‖| * (‖Z.pos i - Z.pos j‖ + ‖u - v‖)
            ≤ (2 * δ) * (4 * (R + 2)) :=
              mul_le_mul hdiff_n hsum_n (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
          _ = 8 * (R + 2) * δ := by ring
          _ ≤ 8 * (R + 2) * (η / (24 * (R + 2))) :=
              mul_le_mul_of_nonneg_left hδ_eta (by positivity)
          _ = η / 3 := by field_simp; ring
      refine ⟨m, ?_⟩
      have htri := abs_add_le (‖Z.pos i - Z.pos j‖ ^ 2 - ‖u - v‖ ^ 2) (‖u - v‖ ^ 2 - (m : ℝ) / 2)
      have heq : (‖Z.pos i - Z.pos j‖ ^ 2 - ‖u - v‖ ^ 2) + (‖u - v‖ ^ 2 - (m : ℝ) / 2) =
          ‖Z.pos i - Z.pos j‖ ^ 2 - (m : ℝ) / 2 := by ring
      rw [heq] at htri
      linarith
    exact hOneBall Z hZ_TB hZ_Gap ⟨clim, hZball⟩
  obtain ⟨k₀, a₀, ha₀, hcomp⟩ := hG C (fun _ _ hX => hX.1) hGL
  exact ⟨a₀, ha₀, fun Y X T hRec hBiL hDef hHD a ha ha_le =>
    hcomp k₀ le_rfl X ⟨hHD, Y, T, hRec, hBiL, hDef⟩ a ha ha_le⟩

end HalfIntegralGap.Sec7Main
