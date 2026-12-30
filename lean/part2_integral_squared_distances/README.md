<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All six headline theorems of the paper are proved: one unconditionally (`exact_integrality`), and five using five explicit external inputs, which are not proved here (listed below; no added axiom declarations, no proof step of this paper is assumed).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked all proofs. | Passed |
| nanoda | An independent proof checker checked the exported proofs. | Passed |
| Comparator | The proved theorems match the independent Lean statements. | Passed |
<!-- LIVE-LINKS-END -->

# Integer squared distances and the four-dimensional Gaussian comparison

Dave Goel

Copyright (C) Dave Goel 2026–now. All rights reserved.

Theorem numbers as in version 1.00 of the paper.

## Results and inputs

Write `D = D₄` for the even-sum integer lattice in four-dimensional Euclidean space `ℝ⁴`, and `P = D* = ℤ⁴ ∪ (ℤ + 1/2)⁴` for its dual. A configuration is a locally finite counting measure with nonnegative integer multiplicities. Centered-ball density is the limit of occurrence count in `B_R` divided by volume. Gaussian energy `E_a(X)` is the lower limit in `ℝ≥0∞` of the mean per occurrence of the ordered sum of `exp(-a * norm(x - y)^2)` over pairs of distinct occurrences in `B_R`. Condition `(1)` requires every pair of distinct points (or distinct occurrences in a tested region) to have squared distance within `10⁻¹⁰` of a positive integer.

All six headline declarations in [IntegralSquaredDist/Paper/Statements.lean](IntegralSquaredDist/Paper/Statements.lean) are proved with no added axiom declarations and no computer checks. Every proof step of this paper is proved in Lean. Five of the six compared theorems take five cited companion results as explicit theorem hypotheses packaged in [IntegralSquaredDist/Defs.lean](IntegralSquaredDist/Defs.lean); these external inputs are not proved here (not formalized in this repository):

* `InputG` — *Fourier gaps and high-density crystallization for the four-dimensional Gaussian core model* (`G`, Section 6.3): Hermite lattice minimum-to-covolume bounds in dimensions 2 and 3 (`c₂ = √3/2`, `c₃ = 1/√2`) and four-dimensional `D₄` uniqueness at minimum `√2` and covolume at most `2`.
* `InputAH` — *Gaussian optimality at all rates for arbitrary occupations of a deformed dual checkerboard* (`AH`, Theorem 1): all-rate Gaussian energy comparison and periodic equality congruence for arbitrary nonnegative integer occupations of a density-two grid whose 1st and 24th neighbor distances lie in `[1 - ε₀, 1 + ε₀]`, under individual particle moves of norm at most `ε₀`, provided the resulting configuration `X` has centered-ball density `1/2`.
* `InputAJ` — *A simultaneous bound on close pairs at every Gaussian rate in four dimensions* (`AJ`, Section 1): for a configuration of centered-ball density `1/2`, strict Gaussian energy excess at every `a > 0` whenever the lower limiting ordered pair count per site through distance `1.10` exceeds `0.90`.
* `InputAC` — *Close neighbors and separated balls in the four-dimensional Gaussian problem* (`AC`, Theorem 2): for a translation-bounded counting configuration with an exact unit Fourier gap, the upper limiting ordered pair count per site through distance `1` is at most `0.422410`.
* `InputH` — *One regular ball forces global rigidity at a Fourier gap in four dimensions* (`H`, Theorem 2): at an exact unit Fourier gap with translation boundedness, one radius-`r₀` ball in which every site satisfies the squared-neighbor-distance bound at tolerance `e₀` forces rigid congruence to `D₄`.

| Paper claim | Lean declaration | Inputs | Summary |
| --- | --- | --- | --- |
| Section 2 (Exact integrality) | [`exact_integrality`](IntegralSquaredDist/Paper/Statements.lean) | None (unconditional) | Locally finite `Y` of density `1/2` satisfying `(1)` has positive integer squared distance `norm(p - q)^2` for all distinct `p, q ∈ Y`. |
| Section 3 (Alternative) | [`grid_or_many_unit_pairs`](IntegralSquaredDist/Paper/Statements.lean) | `InputG` | Under Section 2 hypotheses, either `Y` lies on a rigid copy of `P = D*`, or its lower limiting ordered unit-pair count per site strictly exceeds `5/4`. |
| Theorem 1 (Deformed) | [`theorem_1_homeomorphism`](IntegralSquaredDist/Paper/Statements.lean) | `InputG`, `InputAH`, `InputAJ` | Uniform `ε > 0`: for density-`1/2` `Y` satisfying `(1)`, a `(1 ± ε)` bi-Lipschitz homeomorphism `F` with preimage volume ratio tending to `1` and `F(Y)` of density `1/2`, moving each point of `F(Y)` by at most `ε` gives `E_a(X) ≥ E_a(D)` for all `a > 0`, with periodic equality forcing congruence to `D₄`. |
| Theorem 1 | [`theorem_1`](IntegralSquaredDist/Paper/Statements.lean) | `InputG`, `InputAH`, `InputAJ` | Direct-shift specialization (`F = id`) of Theorem 1: moving each point of `Y` by at most `ε` yields `E_a(X) ≥ E_a(D)` for all `a > 0`, with periodic equality forcing congruence to `D₄`. |
| Section 4 (Global exact gap) | [`theorem_2_global_integral`](IntegralSquaredDist/Paper/Statements.lean) | `InputG`, `InputAC` | Every translation-bounded counting configuration with the exact unit Fourier gap satisfying `(1)` globally on `ℝ⁴` is a rigid copy of `D₄`. |
| Theorem 2 | [`theorem_2`](IntegralSquaredDist/Paper/Statements.lean) | `InputG`, `InputAC`, `InputH` | Existential finite `R > 0`: every translation-bounded counting configuration with the exact unit Fourier gap satisfying `(1)` between distinct occurrences in some closed radius-`R` ball is a rigid copy of `D₄`. |

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the proof structure, definition conventions, witness lemmas, and checker details, and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the full declaration map.

## How to verify

Use Lean and Mathlib `v4.37.1`. From this directory (`lean/`), run:

```sh
./scripts/check.sh
lake --no-cache comparator
```

Expected output:
- `./scripts/check.sh` verifies frozen statement hashes, scans all Lean sources, builds the library and `RegistrySolution`, prints the axiom dependencies of all six headline theorems (`PrintAxioms.lean`), audits every declaration in `CLAIM_MAP.tsv`, and prints `PASS Build, source scan and mapped declaration audit.`
- `lake --no-cache comparator` compares all six open statements in [RegistryChallenge.lean](RegistryChallenge.lean) against [RegistrySolution.lean](RegistrySolution.lean) and prints `Your solution is okay!`

The six open bodies in [RegistryChallenge.lean](RegistryChallenge.lean) are intentional comparison placeholders; neither `IntegralSquaredDist` nor `RegistrySolution` imports `RegistryChallenge.lean`.
