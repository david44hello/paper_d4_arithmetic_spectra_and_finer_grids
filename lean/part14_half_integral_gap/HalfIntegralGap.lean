-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HalfIntegralGap.Statements
public import HalfIntegralGap.Witnesses
public import HalfIntegralGap.LatticeCommon
public import HalfIntegralGap.VagueInfra
public import HalfIntegralGap.Sec2Discriminant
public import HalfIntegralGap.Sec2Extension
public import HalfIntegralGap.Sec3Covol11_13
public import HalfIntegralGap.Sec4PrimeDenom
public import HalfIntegralGap.Sec4Covol3
public import HalfIntegralGap.Sec5Covol5_7
public import HalfIntegralGap.Sec6TwoShell
public import HalfIntegralGap.Sec6GapClass
public import HalfIntegralGap.Sec7Main

/-!
# Half-Integral Squared Distances and Checkerboard Rigidity at a Fourier Gap (Version 1.10)

Top-level theorem entry points combining all sections (`§§2–7`) with zero custom axioms
and zero computer-check hypotheses.
-/

@[expose] public section
noncomputable section

namespace HalfIntegralGap

open HalfIntegralGap.Sec2Extension HalfIntegralGap.Sec3Covol11_13
open HalfIntegralGap.Sec4PrimeDenom HalfIntegralGap.Sec6TwoShell HalfIntegralGap.Sec7Main

/-- **Key Lemma 1 (§3 Proposition):** Exclusion of `p = 13`, unique Gram matrix `B`
at `p = 11`, and squared covering radius `≤ 23 / 9`. -/
theorem key_lemma_sec3_prop (hG : G_LatticeMinBounds) : Sec3PropStmt :=
  sec3_proposition hG

/-- **Key Lemma 2 (§4 Prime Denominator Lemma):** Single-power Wiener-algebra
cutoff bound `v_p(denom(ρ)) ≤ k` from `k` prime-power tests. -/
theorem key_lemma_prime_denom : PrimeDenomLemmaStmt :=
  prime_denominator_lemma

/-- **Key Lemma 3 (§6 Two-Shell Lemma):** Analytic sign and equality
characterization of the two-shell trigonometric polynomial `F` on `ℝ⁴ / P`. -/
theorem key_lemma_two_shell : TwoShellLemmaStmt :=
  two_shell_lemma

/-- **Main Theorem 1 (§1 & §7):** One-ball approximate half-integral squared
distances rigidity at the 4D unit Fourier gap (and its exact global corollary). -/
theorem main_theorem1
    (hG : G_LatticeMinBounds)
    (hH : H_OneBallRigidity)
    (hAA : AA_UnitGapSimple)
    (hAQ : AQ_FiniteAlphabetSpectrum)
    (hAK : AK_RootLatticeStructure) :
    Theorem1Stmt :=
  theorem1_of_exactHalfInt_and_H (exact_half_int_rigidity hG hH hAA hAQ hAK) hH

/-- **Main Theorem 2 (§1 & §7):** High-density 4D Gaussian comparison for
`L`-recurrent half-integral patches under `(1 ± ε)`-bi-Lipschitz homeomorphisms and `≤ ε`
individual motions, with periodic equality forcing congruence to `D₄`. -/
theorem main_theorem2
    (hG_lat : G_LatticeMinBounds)
    (hG_red : G_GapReduction)
    (hH : H_OneBallRigidity)
    (hAA : AA_UnitGapSimple)
    (hAQ : AQ_FiniteAlphabetSpectrum)
    (hAK : AK_RootLatticeStructure) :
    Theorem2Stmt :=
  theorem2_of_theorem1_and_G (main_theorem1 hG_lat hH hAA hAQ hAK) hG_red

end HalfIntegralGap
