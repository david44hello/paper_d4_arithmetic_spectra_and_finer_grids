<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Partial formalization of version 1 of the paper.** This folder assembles seven independently verified Lean 4 subprojects (`part2_integral_squared_distances/`, `part3_local_changes/`, `part4_periodic_comparison/`, `part13_density32_all_orders/`, `part14_half_integral_gap/`, `part22_half_checkerboard/`, and `part23_rigid_odd_grids/`) covering **Parts II, III, IV, XIII, XIV, XXII, and XXIII** of version 1 of the paper (36 compared declarations in total: 7 unconditional and 29 conditional on explicit typed hypotheses), with no custom axioms declared. **Missing results:** **Parts I, V–XII, XV–XXI, and XXIV–XXVIII of version 1 of the paper (21 of the 28 parts) are not formalized in this folder.** Within Parts II, III, IV, XIV, XXII, and XXIII, no proof step of those parts is assumed and no external computer checks are assumed within those parts (all finite rational and algebraic certificates used in those parts are checked inside Lean). Within **Part XIII** (`part13_density32_all_orders/`), the five compared declarations assume **three external computer checks** passed as explicit typed hypotheses (`Section2LineCheck` for projected lines in §2, `Section4SmallDirCheck` for small directions in §4, and `Section5FinalCheck` for remaining torsion points in §5; documented in `part13_density32_all_orders/SEARCHES.md`) and are not proved inside Lean. Across the seven parts, cited companion results are passed as explicit typed theorem hypotheses and are not proved inside this folder. The unrestricted Torquato–Stillinger conjecture and unit-gap classification remain open mathematically.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked all seven subprojects' proofs (v4.37.1). | Passed (all seven subprojects) |
| nanoda | An independent proof checker verified the exported proofs of all seven subprojects. | Passed (all seven subprojects) |
| Comparator | The proved theorems in each subproject match its independent `RegistryChallenge.lean` statements (36 declarations total). | Passed (all seven subprojects) |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_d4_arithmetic_spectra_and_finer_grids/
<!-- LIVE-LINKS-END -->

# Torquato–Stillinger's (2008) 4D Gaussian Crystallization Conjecture Holds at All Rates on Selected Locally Deformed Finer Checkerboard Grids and at High Density for Quarter-Integral Squared Distances

Theorem numbers as in version 1 of the paper.

Copyright (C) Dave Goel 2026--now. All rights reserved. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE).

The paper's link and release details are on the [front page of this repository](../README.md).

## What Is Formalized and What Is Not

Version 1 of the paper consists of twenty-eight self-contained parts (Parts I–XXVIII), each using local theorem and equation numbering. This folder provides verified Lean 4 proofs for **seven parts** (Parts II, III, IV, XIII, XIV, XXII, and XXIII) via seven standalone subprojects, totaling **36 compared declarations** (7 unconditional, 29 conditional on explicit typed hypotheses, no custom axioms):

- **Formalized — Part II (`part2_integral_squared_distances/`, 6 compared declarations: 1 unconditional, 5 conditional):** Integer squared distances and the four-dimensional Gaussian comparison (`IntegralSquaredDist.exact_integrality` unconditional; `grid_or_many_unit_pairs`, `theorem_1_homeomorphism`, `theorem_1`, `theorem_2_global_integral`, and `theorem_2` conditional on five explicit cited companion inputs).
- **Formalized — Part III (`part3_local_changes/`, 10 compared declarations: 0 unconditional, 10 conditional; plus 5 additional Lean-verified lemmas/witnesses mapped in `CLAIM_MAP.tsv`):** Local changes of squared distances and Gaussian energy (`LocalSqDist.sec4_second_covolume_lemma`, the five Main Theorem declarations, and the four Corollary declarations, conditional on four explicit cited companion inputs; the finite rational extra-charge certificate and dilation example are proved unconditionally inside Lean).
- **Formalized — Part IV (`part4_periodic_comparison/`, 6 compared declarations: 3 unconditional, 3 conditional):** Periodic Gaussian comparison from changes in squared distances (`Periodic.Cell.proposition`, `Periodic.finite_near`, and `Periodic.Cell.finite_cubeOcc` unconditional; `Periodic.theorem1`, `Periodic.theorem2`, and `Periodic.theorem3` conditional on explicit cited companion inputs). Adapted lattice-counting and audit portions retain the Apache License, Version 2.0, as documented in `part4_periodic_comparison/NOTICE`.
- **Formalized — Part XIII (`part13_density32_all_orders/`, 5 compared declarations: 0 unconditional, 5 conditional):** A sharp all-order Fourier gap and high-density crystallization on the density-32 checkerboard grid (`AllOrdersGap.Paper.order_lemma`, `theorem1`, `one_patch`, `recurrent_patches`, and `theorem2`). All five declarations are conditional on nine cited companion inputs and **three external computer checks** (`Section2LineCheck`, `Section4SmallDirCheck`, `Section5FinalCheck`, documented in `part13_density32_all_orders/SEARCHES.md`) passed as explicit typed hypotheses; Lean verifies the reductions and the strict vertex-product bounds in §3.
- **Formalized — Part XIV (`part14_half_integral_gap/`, 5 compared declarations: 2 unconditional, 3 conditional):** Half-integral squared distances and checkerboard rigidity at a Fourier gap (`HalfIntegralGap.key_lemma_prime_denom` and `key_lemma_two_shell` unconditional; `key_lemma_sec3_prop`, `main_theorem1`, and `main_theorem2` conditional on cited companion inputs).
- **Formalized — Part XXII (`part22_half_checkerboard/`, 2 compared declarations: 1 unconditional, 1 conditional):** All-rate Gaussian optimality on deformations of the half checkerboard of density 8 (`HalfGrid.difference_lemma` unconditional; `HalfGrid.gaussian_optimality` conditional on six cited companion inputs).
- **Formalized — Part XXIII (`part23_rigid_odd_grids/`, 2 compared declarations: 0 unconditional, 2 conditional):** All-rate Gaussian optimality on rigid grids of 9× and 25× checkerboard density (`OddGrids.rigid_grid` and `OddGrids.gap_and_motion`, conditional on cited companion inputs including finite checks from companion works).
- **Not formalized (21 of 28 parts):** **Parts I, V, VI, VII, VIII, IX, X, XI, XII, XV, XVI, XVII, XVIII, XIX, XX, XXI, XXIV, XXV, XXVI, XXVII, and XXVIII** are **not formalized in this folder**.

## Statement Map (Version 1 Local Part Numbering)

| Version 1 part | Subdirectory | Compared declarations (`T = U + C`) | Scope & external inputs |
| --- | --- | --- | --- |
| Part II: Integer squared distances and 4D Gaussian comparison | [`part2_integral_squared_distances/`](part2_integral_squared_distances/README.md) | `6 = 1 + 5` (`exact_integrality` + 5 conditional) | Cited companion inputs only; no own steps or computer checks assumed. |
| Part III: Local changes of squared distances and Gaussian energy | [`part3_local_changes/`](part3_local_changes/README.md) | `10 = 0 + 10` (plus 5 extra Lean-checked lemmas/witnesses) | Cited companion inputs only; rational certificate proved inside Lean; no own steps assumed. |
| Part IV: Periodic Gaussian comparison from changes in squared distances | [`part4_periodic_comparison/`](part4_periodic_comparison/README.md) | `6 = 3 + 3` (`proposition`, 2 finiteness lemmas + Theorems 1–3) | Cited companion inputs only; no own steps or computer checks assumed. |
| Part XIII: Sharp all-order Fourier gap on the density-32 grid | [`part13_density32_all_orders/`](part13_density32_all_orders/README.md) | `5 = 0 + 5` (`order_lemma`, `theorem1`, `one_patch`, `recurrent_patches`, `theorem2`) | Cited companion inputs + **3 external computer checks** (`Section2LineCheck`, `Section4SmallDirCheck`, `Section5FinalCheck`). |
| Part XIV: Half-integral squared distances and checkerboard rigidity | [`part14_half_integral_gap/`](part14_half_integral_gap/README.md) | `5 = 2 + 3` (2 key lemmas + §3 prop, Theorems 1–2) | Cited companion inputs only; no own steps or computer checks assumed. |
| Part XXII: Deformations of the half checkerboard (density 8) | [`part22_half_checkerboard/`](part22_half_checkerboard/README.md) | `2 = 1 + 1` (`difference_lemma` + `gaussian_optimality`) | Cited companion inputs only; no own steps or computer checks assumed. |
| Part XXIII: Rigid grids of 9× and 25× checkerboard density | [`part23_rigid_odd_grids/`](part23_rigid_odd_grids/README.md) | `2 = 0 + 2` (`rigid_grid`, `gap_and_motion`) | Cited companion inputs (including companion finite checks); no own steps assumed. |

Note on inner subproject guides: each subdirectory preserves its verbatim verified `README.md`, `WHAT_TO_READ.md`, `CLAIM_MAP.tsv`, `comparator.json`, `PrintAxioms.lean`, `RegistryChallenge.lean`, and `RegistrySolution.lean`. Any standalone draft version number or standalone repository link inside an inner `README.md` refers to the standalone draft of that part prior to merging into version 1 of the combined paper; local theorem statements inside Parts II, III, IV, XIII, XIV, XXII, and XXIII are unchanged in version 1.

## How to Verify Each Subproject

Install Lean with [elan](https://lean-lang.org/install/), Python 3, and Bash. All seven subprojects pin Lean `v4.37.1` and Mathlib via their own `lean-toolchain` and `lake-manifest.json`. From inside any of the seven subdirectories:

```sh
lake build
lake env lean PrintAxioms.lean
lake --no-cache comparator
```

Each subdirectory's `RegistryChallenge.lean` contains intentional proof placeholders (`sorry`) for the comparison targets only; the proof libraries and `RegistrySolution.lean` files contain none and declare no custom axioms.
