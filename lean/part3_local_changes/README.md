<!-- LIVE-LINKS-START -->
**Machine-checked in Lean 4 (`v4.37.1`), `lake comparator`, and `nanoda 0.4.32`.**

**Scope:** All main results of *Local changes of squared distances and Gaussian energy in dimension four* (the Section 1 Main Theorem and Corollary, the Section 4 Sharp Second Covolume Lemma, the Section 2 extra-charge certificate and uniform positive-radius upgrade, and the Section 5 dilation example) are machine-checked from Lean's three standard axioms together with four explicit typed theorem hypotheses (`InputAJ`, `InputAK`, `InputG`, `InputAH`) for cited companion results that are not proved in this repository. No custom axioms are declared, and no proof step of this paper is assumed. The unrestricted four-dimensional comparison without the arithmetic hypothesis remains open.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 (`v4.37.1`) | All library proofs and witnesses type-check with zero `sorry` and zero custom axioms (`PrintAxioms.lean`) | Pass (6055 jobs) |
| Comparator | Solution matches the 10 self-contained challenge statements in `RegistryChallenge.lean` (`comparator.json`) | Pass (`Your solution is okay!`) |
| `nanoda 0.4.32` | Independent external kernel replay of the Comparator export | Pass (`nanoda kernel accepts the solution`) |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/local-sq-dist/
<!-- LIVE-LINKS-END -->

# Local Changes of Squared Distances and Gaussian Energy in Dimension Four (Lean 4)

Formalization in Lean 4 (`v4.37.1`, Mathlib `v4.37.1`) of *Local changes of squared distances and Gaussian energy in dimension four*.

Theorem numbers as in version 1 of the paper.

Lean 4 source: this `lean/` directory (`LocalSqDist`, `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`).

## Verification Status

All library proofs build cleanly in Lean 4 (`v4.37.1`, Mathlib `v4.37.1`) with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms (`PrintAxioms.lean` confirms every theorem and witness depends only on Lean's three standard axioms). Both `lake comparator` (default kernel) and `lake comparator` using `nanoda 0.4.32` accept the solution across all 10 compared statements in `comparator.json` (`Your solution is okay!`).

## What Is Proved and What Is Assumed

All 15 main declarations are formalized in `LocalSqDist/Paper/Statements.lean`, with the 10 primary theorems and corollaries exported in `RegistryChallenge.lean` and `comparator.json` (see `CLAIM_MAP.tsv` and `WHAT_TO_READ.md` for full details):

1. **Section 2 Extra-Charge Certificate & Uniform Boosted Weight Bound** (`sec2_aj_extra_charge_certificate`, `sec2_uniform_boosted_weight_bound`): proves the 18-piece rational check (`V / P(0) <= 1.197640 < 6/5`, steep-range `(1/5) S(2 a_*) > 24.2`) unconditionally in Lean and proves the uniform positive-radius analytic upgrade across all rates `a > 0` given `InputAJ`.
2. **Section 4 Sharp Second Covolume Lemma** (`sec4_second_covolume_lemma`): every full discrete lattice `L` in `R^4` of integral squared norms, minimum length `>= sqrt(2)`, and covolume `<= sqrt(5)` is an orthogonal copy of `D4` at covolume `2` or an isometric copy of sum-zero `A4` in `R^5` at covolume `sqrt(5)`, given `InputG`.
3. **Main Theorem** (`theorem_gaussian_lower_bound`, `theorem_equality_density_and_vague_limit`, `theorem_positive_mixture`, `theorem_infinite_config`, `theorem_periodic_equality`): under hypothesis `(1)` (lower limiting density `>= 1/2` and `J_L(Y_j)/N_j^2 -> 0` for every fixed `L > 0` at `eta = 10^-14`), proves the all-rate Gaussian energy comparison `liminf E_a(Y_j) >= E_a(D)`, equality density convergence to `1/2`, vague subsequential weak limit classification on translates of one oriented `D4` (orientation may depend on the subsequence), extension to any nonzero positive mixture of finite benchmark energy, infinite configurations of centered density `1/2`, and congruence to `D4` for periodic configurations at equality, given `InputAJ`, `InputAK`, `InputG`, and `InputAH`.
4. **Corollary** (`corollary_bounded_energy_pair_count`, `corollary_sin_sq_suffices`, `corollary_global_near_integral`, `corollary_block_offsets`, `corollary_global_near_integral_infinite_and_periodic`, `corollary_block_offsets_infinite_and_periodic`): proves the bounded-energy bounded-distance pair count and mean `sin^2` sufficiency unconditionally, and derives all finite-list, infinite-configuration, and periodic-equality assertions of the Theorem under the global near-integral hypothesis and the block-partition offset generalization, given `InputAJ`, `InputAK`, `InputG`, and `InputAH`.
5. **Section 5 Dilation Example** (`sec5_dilation_example`): proves unconditionally that `Y_j = (1 + R_j^-2) D4 cap B_{R_j}` (`R_j > 0`, `R_j -> infinity`) satisfies `(1)` with `J_L(Y_j) = 0` eventually for every `L > 0` while having strictly positive lower limiting global zero-offset failure fraction.
6. **Non-Vacuity Witnesses** (`LocalSqDist/Witnesses.lean`): proves unconditionally Gaussian summability on `P4` and `D4`, strict positivity `0 < energyD4 a`, continuity of `shiftListToConfig`, probability of `uniformBallMeasure` and `recenteredLaw`, a concrete finite-benchmark positive mixture (`Measure.dirac 1`), checkerboard density `1/2`, and a concrete sequence satisfying `SatisfiesHyp1`.

### Companion Inputs (Not Proved in This Repository)

No custom `axiom` is declared. Four cited companion results are passed as explicit typed theorem hypotheses (`InputAJ`, `InputAK`, `InputG`, `InputAH` in `LocalSqDist/Defs.lean` and `RegistryChallenge.lean`) and are not proved in this repository:
- `InputAJ` (companion paper AJ, Sections 1–4 and rational certificate data): simultaneous close-pair bound and quadratic-form test criteria.
- `InputAK` (companion paper AK, Section 3): root-system classification, ten-row covolume lower-bound table, and unit simplices for 4D integral-squared-norm lattices containing a unit vector.
- `InputG` (companion paper G, Section 6.3): Hermite lattice covolume lower bounds in dimensions 2, 3, and 4 and dimension-4 equality classification.
- `InputAH` (companion paper AH, Sections 2–3): quadratic translated dual-theta lower bound and the four tetrahedron representatives.

No proof step of this paper is assumed as a hypothesis. The unrestricted four-dimensional Gaussian energy comparison without the arithmetic hypothesis remains open.

## Building

```bash
lake build
lake env lean PrintAxioms.lean
```

## License

Copyright (C) Dave Goel 2026–now. All rights reserved. See `../LICENSE`.
