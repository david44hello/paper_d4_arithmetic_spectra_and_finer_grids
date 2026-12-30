<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked both proofs. Comparator matched them to the independent Lean statements.**

One of the two compared declarations is unconditional. The difference lemma uses no companion result. The main theorem has five explicit hypotheses from three companion papers. The external inputs from B, AW and P16 are not proved here. No proof step of this paper is assumed.

| Check | What was checked | Result |
| --- | --- | --- |
| Lean 4 | The proof terms in the library | Passed |
| nanoda | The exported proofs in a separate kernel | Passed |
| Comparator | Agreement with the separate Lean statements | Passed |

This address is provisional until the repository is published.

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_gaussian_optimality_deformed_half_checkerboard/
<!-- LIVE-LINKS-END -->

# Gaussian optimality on deformations of the four-dimensional half checkerboard

Version 1.00. Statement, scope and reproduction of the formal proofs.

Dave Goel

Copyright (C) Dave Goel 2026–now. All rights reserved.

Theorem numbers as in version 1.10 of the paper.

Both named results are unnumbered. References (1)–(5) denote equations.

## What the theorem says

The [main theorem](HalfGrid/Main.lean) gives a single positive tolerance for every Gaussian rate. Take a locally finite grid in four-dimensional space with centered ball density **8**. Assume that at every site the first and twenty-fourth distances to other sites both lie within this tolerance of 1/√2. Put any nonnegative integer number of particles at each site. Move each particle independently by at most the same tolerance. Assume the resulting configuration has centered ball density **1/2**.

For each rate a > 0 the lower limiting energy per particle is at least Θ_D(a) − 1. Here D is the integer lattice of even coordinate sum, and Θ_D(a) sums exp(−a‖v‖²) over all v in D. In each centered ball the sum counts ordered pairs of distinct occurrences, even if their positions coincide. Only self pairs are omitted. If a periodic configuration attains equality at a positive rate, an isometry identifies it with D, once at each site. Periodic means a finite list of translates of a common full-rank lattice.

The [difference lemma](HalfGrid/Difference.lean) controls the defect of any finitely supported integer occupation array with nonnegative entries. It takes a finite set of steps containing the coordinate basis and sixteen representatives modulo doubling. The spectral term uses the count minus 1/16 of the grid-window indicator. The target is one particle per cell. The lemma gives an explicit finite-window error and is uniform on compact families of continuous nonnegative multipliers with zeros precisely at the nonzero two-torsion points. The [checkerboard example](HalfGrid/Benchmark.lean) attains the bound and satisfies the grid conditions even with zero tolerance.

## What the proof assumes

The five arguments of `HalfGrid.gaussian_optimality` are [explicit theorem hypotheses](HalfGrid/Definitions.lean). The companion results and their computer-assisted estimates in B and P16 are not proved here.

| Argument | Companion result |
| --- | --- |
| `hB` | B §2 gives ambient checkerboard charts with arbitrarily small distortion. |
| `hlocal` | B §1 and Appendix Q use one shared tolerance in (0,1) at all positive rates. The finite simple lists in expanding balls have limiting density one half and a vanishing irregular fraction. The periodic rigidity input assumes density one half and regularity at every site. |
| `hAW` | AW Theorem 2 gives comparison and periodic rigidity for small rates, here specialized to exact half-integral squared distances before deformation. |
| `hp` | P16 Parts III–VI give a pointwise Gaussian lower bound at each positive rate, with positive constant, positive weights on both shells and a specified equality set. |
| `hp2` | P16 Part II gives the sign, zero set and origin value of the three-shell polynomial. |

The [guide](WHAT_TO_READ.md) gives titles, normalizations and proof details. The proof handles the sixteen-label smoothing and the energy transfer here. The unrestricted comparison without the grid hypothesis remains outside the result.

## Reproduce the checks

Use Lean and Mathlib 4.37.1. From this directory, run

```sh
scripts/check.sh
lake --no-cache comparator
lake --no-cache comparator --paranoid
```

The script checks the selected file hashes, scans the sources, builds the library and audits the [mapped declarations](CLAIM_MAP.tsv). The comparison commands match [RegistrySolution](RegistrySolution.lean) against the two declarations in [RegistryChallenge](RegistryChallenge.lean). The challenge contains two deliberately open proof bodies. The solution imports only the proved library. The [reading guide](WHAT_TO_READ.md) explains the checks.
