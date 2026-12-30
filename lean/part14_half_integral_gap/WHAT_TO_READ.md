# What to Read: Guide to the Lean 4 Formalization

This guide describes the structure of the Lean 4 (`v4.37.1`) library `HalfIntegralGap` accompanying version 1.10 of *Half-integral squared distances and checkerboard rigidity at a Fourier gap*.

## Library Comments Policy

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Directory Layout

- `HalfIntegralGap/Statements.lean` — Single source of all core definitions (`E4`, `D4`, `P4`, `HalfD4`, `Config`, `UnitGap`, `HalfDensity`, `Comparison`, `Rigid`, `Periodic`, `TranslationBounded`, `Vague`, `RegularAt`, `Window`, `OneBall`, `GapLimits`, `GapReduction`, `HalfIntBall`, `AllHalfInt`, `RecurrentHalfIntBalls`, `BiLipschitzHomeo`, `DeformedFrom`, `gramMatrix`, `gramB11`, `ArraySupp`, `HasIsolatedOriginMass`, `TorsionCoset`, `PrimeTestCovers`, `FTwoShellExp`, `FTwoShell`), the six typed companion-paper hypotheses (`G_LatticeMinBounds`, `G_GapReduction`, `H_OneBallRigidity`, `AA_UnitGapSimple`, `AQ_FiniteAlphabetSpectrum`, `AK_RootLatticeStructure`), and the five target predicates (`Sec3PropStmt`, `PrimeDenomLemmaStmt`, `TwoShellLemmaStmt`, `Theorem1Stmt`, `Theorem2Stmt`).
- `HalfIntegralGap/Witnesses.lean` — Constructive sanity checks and non-vacuity witnesses (`d4Shell2Int_card`, `d4Shell4Int_card`, `FTwoShell_zero`, `FTwoShellExp_zero`, `FTwoShell_half_zero`, `FTwoShell_quarter_all`, `checkerboard_rigid`, `checkerboard_allHalfInt`, `checkerboard_halfIntBall`, `halfIntApprox_iff_infDist`, `gramB11_det`).
- `HalfIntegralGap/LatticeCommon.lean` — Shared lattice, dual-basis, and reciprocal-gap helpers (`gramMatrix_det_pos`, `dualBasis`, `dualBasis_inner`, `dualBasis_linearIndependent`, `gramMatrix_dualBasis`, `dualBasis_span_eq_dualLattice`, `ArrayHasUnitGapForBasis`).
- `HalfIntegralGap/VagueInfra.lean` — Section 7 vague-convergence and local-counting infrastructure (`unitGap_window3_bound`, `window_growth_of_unit_bound`, `vague_compact_counting`, `schwartz_vague_limit`, `unitGap_vague_compact`, `D4_neighbor_geometry`, `vague_to_rigid_implies_eventually_window`).
- `HalfIntegralGap/Sec2Discriminant.lean` — Section 2 discriminant classification via 4D shifted complex Gaussian Poisson summation (`sec2_finite_quad_classification`), Hermite/prime exclusions (`sec2_hermite_primes`), and the unoccupied-site density bound (`sec2_unoccupied_density_bound`, `pi_sq_div_27_gt`).
- `HalfIntegralGap/Sec3Covol11_13.lean` — Section 3 proof of `sec3_proposition : Sec3PropStmt` (impossibility at covolume 13, unique Gram matrix `gramB11` for `H` and `M` at covolume 11, covering radius `≤ 23/9 < 11/4`) and `sec3_covol11_excluded`.
- `HalfIntegralGap/Sec4PrimeDenom.lean` — Section 4 unconditional proof of `prime_denominator_lemma : PrimeDenomLemmaStmt` (single-power Wiener-algebra cutoff `‖f χ_ε‖_A = O(ε)` and cyclotomic test polynomials) and `isolated_origin_rational`.
- `HalfIntegralGap/Sec4Covol3.lean` — Section 4 triangular torus estimates (`tri_torus_half_le`, `tri_torus_no_half_min`, `tri_torus_no_half_avg`), internal unbiased root rounding (`root_unbiased_round`) and primitivity (`root_lattice_primitive`), classification `sec4_covol3_lattice` (`A₂ ⊕ A₂`), and exclusion `sec4_covol3_excluded`.
- `HalfIntegralGap/Sec5Covol5_7.lean` — Section 5 exclusion of covolume 5 (`sec5_covol5_excluded`), classification of covolume 7 (`sec5_covol7_lattice`, `B ⊕ B`), and exclusion of covolume 7 (`sec5_covol7_excluded`).
- `HalfIntegralGap/Sec6TwoShell.lean` — Section 6 unconditional pure-analytic proof of `two_shell_lemma : TwoShellLemmaStmt` (Hadamard chamber reduction, concentration into the second coordinate, strict convexity between endpoints, integral-ratio bound at the second endpoint, and equality characterization on `(P/2) \ P`).
- `HalfIntegralGap/Sec6GapClass.lean` — Section 6 checkerboard gap classification on `D / 2` (`halfD4_gap_classification`).
- `HalfIntegralGap/Sec2Extension.lean` — Section 2 maximal even lattice extension (`sec2_integral_extension`) and global exact half-integrality rigidity (`exact_half_int_rigidity : ExactHalfIntStmt`) assembling Sections 2 through 6.
- `HalfIntegralGap/Sec7Main.lean` — Section 7 single-ball rigidity (`theorem1_of_exactHalfInt_and_H`) and high-density Gaussian energy comparison for deformed recurrent patches (`theorem2_of_theorem1_and_G`).
- `HalfIntegralGap.lean` — Top-level entry points exporting the five compared theorems (`key_lemma_sec3_prop`, `key_lemma_prime_denom`, `key_lemma_two_shell`, `main_theorem1`, `main_theorem2`).
- `RegistryChallenge.lean` & `RegistrySolution.lean` — Independent comparison interface (`comparator.json`) for the five compared theorems.
- `PrintAxioms.lean` — Kernel axiom check for all five compared theorems.

## Cited Companion-Paper Hypotheses (`Statements.lean`)

Zero custom axioms and zero computer-check hypotheses are declared. All six companion-paper inputs cited by the paper are passed as explicit typed theorem hypotheses in `HalfIntegralGap/Statements.lean`:
1. `G_LatticeMinBounds`: Sharp Hermite lattice minimum bounds in dimensions 2, 3, and 4, and 4D equality rigidity (`D₄` at covolume 2 and minimum squared length `≥ 2`).
2. `G_GapReduction`: High-density Gaussian energy comparison transfer from classification of translated unit-gap vague limits.
3. `H_OneBallRigidity`: Rigidity of a translation-bounded unit-gap configuration from one sufficiently large regular ball.
4. `AA_UnitGapSimple`: Simplicity (injectivity of site positions) of translation-bounded 4D unit-gap counting measures.
5. `AQ_FiniteAlphabetSpectrum`: Support structure (finite union of torsion cosets) and cyclotomic conjugacy invariance on finite-order points for bounded integer arrays on `ℤ^d`.
6. `AK_RootLatticeStructure`: Existence of a linearly independent simple root basis (`⟪u_i, u_j⟫ ∈ {0, -1}` for `i ≠ j`) for the root sublattice of an even integral rank-4 lattice containing a root. Primitivity, covering radii, and determinant classifications are proved internally in `Sec4Covol3.lean` and `Sec5Covol5_7.lean`.

The Section 6 half-checkerboard gap classification (`halfD4_gap_classification` in `Sec6GapClass.lean`) is proved internally via band-limited Schwartz spectral weights, Parseval on the shifted torus, the Two-Shell compactness squeeze, and `VagueInfra`, requiring no stationary-measure hypothesis.

## Verification Checks

- **Lean 4 kernel:** `lake build HalfIntegralGap RegistrySolution` and `lake env lean PrintAxioms.lean`.
- **Comparator:** compares the types of the five theorems declared in `RegistryChallenge.lean` against their proofs exported by `RegistrySolution.lean`.
- **nanoda:** independent Lean kernel checker run on the compiled environment.
