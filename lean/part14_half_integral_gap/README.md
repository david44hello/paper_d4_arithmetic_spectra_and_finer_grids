<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems (Theorem 1 and Theorem 2) and three key lemmas/propositions (Section 3 Proposition, Section 4 Prime Denominator Lemma, Section 6 Two-Shell Lemma), 5 checked statements together, are proved in Lean 4 (`v4.37.1`) with zero custom axioms and zero own steps assumed: 2 statements (Prime Denominator Lemma and Two-Shell Lemma) are proved unconditionally, and 3 statements (Section 3 Proposition, Theorem 1, and Theorem 2) are proved given cited companion-paper results passed as explicit typed theorem hypotheses rather than proved in this repository.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs compile under Lean's kernel | passed |
| nanoda | an independent proof checker verified the compiled environment | passed |
| Comparator | the five theorems declared in `RegistryChallenge.lean` are exactly the ones proved in `RegistrySolution.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_half-integral-gap/
<!-- LIVE-LINKS-END -->

# Half-Integral Squared Distances and Checkerboard Rigidity at a Fourier Gap: Lean 4 Proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_half-integral-gap).

Theorem numbers as in version 1.10 of the paper.

## Scope and Assumptions

This folder provides a Lean 4 (`v4.37.1`) library (`HalfIntegralGap`) covering every argument of version 1.10 of the paper with zero custom axioms, zero computer-check hypotheses, and zero own steps assumed (mapped row by row in [CLAIM_MAP.tsv](CLAIM_MAP.tsv)).

- **2 unconditional checked statements (zero external hypotheses, zero custom axioms):**
  - `Section 4 Prime Denominator Lemma` (`HalfIntegralGap.key_lemma_prime_denom`): bounds the `p`-adic valuation of the reduced denominator of an isolated origin mass by the number of prime-power tests via the single-power Wiener-algebra cutoff `O(ε)` proof.
  - `Section 6 Two-Shell Lemma` (`HalfIntegralGap.key_lemma_two_shell`): pure analytic proof that `F(0) = 16` and `F ≤ 0` at distance `≥ 1/2` from `P = D*`, with equality precisely on `(P/2) \ P`.
- **3 conditional checked statements (explicit typed theorem hypotheses for cited companion-paper inputs, zero custom axioms):**
  - `Section 3 Proposition` (`HalfIntegralGap.key_lemma_sec3_prop`): impossibility at covolume 13, unique Gram matrix `gramB11` for `H` and `M` at covolume 11, and squared covering radius `≤ 23/9 < 11/4`, given `G_LatticeMinBounds`.
  - `Theorem 1` (`HalfIntegralGap.main_theorem1`): one-ball approximate half-integral squared-distance rigidity (and exact half-integrality corollary) at the 4D unit Fourier gap, given five cited companion-paper inputs (`G_LatticeMinBounds`, `H_OneBallRigidity`, `AA_UnitGapSimple`, `AQ_FiniteAlphabetSpectrum`, `AK_RootLatticeStructure`).
  - `Theorem 2` (`HalfIntegralGap.main_theorem2`): high-density 4D Gaussian comparison for recurrent half-integral patches under small bi-Lipschitz homeomorphisms and individual motions, including periodic equality rigidity, given the same five inputs plus `G_GapReduction`.

## What is not in Lean

The six cited companion-paper results from `G` (§6.3 and Theorem 2), `H` (Theorem 2), `AA` (§2), `AQ` (Theorem 1), and `AK` (§3) are passed as explicit typed theorem hypotheses in `HalfIntegralGap/Statements.lean` rather than proved in this repository. All steps proved in the paper itself (including Milgram's Gauss-sum classification of finite anisotropic quadratic groups, the unoccupied-site density bound, covolume 13 impossibility, covolume 11 Gram classification and covering radius, the Prime Denominator Lemma, internal unbiased root-basis rounding and primitivity, covolumes 3, 5, and 7 exclusions, the analytic Two-Shell Lemma, the `D/2` gap classification without any stationary-measure hypothesis, and the Section 7 vague-limit and deformation transfers) are proved internally from Mathlib.

[WHAT_TO_READ.md](WHAT_TO_READ.md) describes the module layout, definitions, companion hypotheses, and verification checks in detail.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
lake build HalfIntegralGap RegistrySolution
lake env lean PrintAxioms.lean
```

Expected final lines of `lake env lean PrintAxioms.lean`: each checked theorem reports only Lean's standard axioms.

Copyright (C) Dave Goel 2026–now. All rights reserved; see [LICENSE](../LICENSE).
