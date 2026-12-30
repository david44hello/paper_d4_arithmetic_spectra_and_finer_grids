<!-- LIVE-LINKS-START -->
**Checked with Lean 4 and nanoda. Statements compared with Lake Comparator.**

The proposition is proved without external results. The three main theorems are proved given 13 explicit hypotheses. These include the charge bound, the four-class identity and both compactness arguments discussed in the paper.

| Check | What it verifies | Result |
| --- | --- | --- |
| Lean 4 | The library builds and supplies all four results | Passed |
| nanoda | An independent proof checker accepts the exported solution | Passed |
| Comparator | The solution agrees with the independently compiled Lean statements | Passed |

<!-- LIVE-LINKS-END -->

# Periodic Gaussian comparison from changes in squared distances

Theorem numbers as in version 1 of the paper.

The Section 2 proposition has no external mathematical premise. Theorems 1, 2 and 3 are conditional on 13 distinct mathematical inputs. These external results are passed as explicit theorem hypotheses and are not proved here. The library introduces no new axioms. The table lists the inputs by result and the [reading guide](WHAT_TO_READ.md) gives their exact names and sources.

A periodic list in four dimensions has a chosen period lattice K and density one half. It may have several occurrences at one position. The checkerboard D consists of integer vectors with even coordinate sum. Its dual P consists of the integer vectors and the vectors with four half-integer coordinates.

The test uses the distance to the nearest integer. The absolute failure fraction d counts squared distances that miss by more than 0.000001. The step failure fraction J counts pairs for which replacing the first endpoint by some site of the list within twice the covering radius of K changes the squared distance by more than 0.0000005 modulo one. Both fractions use ordered pairs of occurrences and a lower limit over growing balls.

## Results

| Result | Lean declaration | Conclusion | Mathematical inputs |
| --- | --- | --- | --- |
| Theorem 1 | `Periodic.theorem1` | If J ≤ 0.005, D minimizes the Gaussian energy at every positive rate and for nonzero positive mixtures of finite benchmark energy. Equality requires a rigid copy of D. At any single positive rate the loss is at most 10¹⁰ d Θ_D, or 500 d Θ_D for d ≤ 10⁻¹⁰. | The two lattice inputs of Theorem 2, the single-rate charge inequality in AM §2 (2) using AJ, and the exact-grid comparison, theta minimum and four-class identity of AH §§1–3. |
| Theorem 2 | `Periodic.theorem2` | Assume 9C + 2U ≤ 1.8, with C and U the per-site ordered counts of distinct occurrences at distance zero and one. If d ≤ 10⁻¹⁰, the rotated periods lie in P and at least 1 − 250d of the list lies on that grid after one rigid motion. If J ≤ 0.005, the entire list lies on such a grid and J = 0. | The second covolume lemma of AM and the unit-root classification of AK. |
| Theorem 3 | `Periodic.theorem3` | At the unit Fourier gap, every translation-bounded counting measure other than a rigid copy of D has d bounded below by an absolute positive constant, uniformly over moving ball centers. For periodic lists the normalized energy defect is at least c(b + S) − C′d for sufficiently large T. | The two lattice inputs, AA separation, subsequence compactness under recentering, AK one-ball rigidity, compactness for vanishing weighted test discrepancies, periodic Parseval and Poisson summation, the fixed test of AJ and AM, and the signed comparison and residual identities from G. |
| Section 2 proposition | `Periodic.Cell.proposition` | For 0 < θ < 1/12 and J_θ < 1/2 the periods have integral squared norms, 2(X − X) lies in the dual of K, both fractions converge, d_(2θ) ≤ J_θ², and at least 1 − J_θ of the sites pass every absolute test at tolerance 2θ. | No previous result beyond Lean and Mathlib. The proof works with any covering bound. |

**Four of these hypotheses also occur in the paper’s arguments.** The charge deduction from the AJ and AM weights, the four-class identity and the two subsequence compactness deductions are assumed in Lean. Earlier proofs are in AM §2 (2) and its periodic specialization in §5, AH §3 following (2), AA §2 and the proofs in G §5.2 following (14) and AA §6 around (11). The reading guide specifies precisely what is included in each hypothesis.

Here Θ_D is one plus the energy of D. With T = π²/a, the normalized defect in Theorem 3 is (a/π)² exp(T)/T times the energy difference. The quantities b and S are the expected bad-cube weight and the mean squared strain of the first 24 neighbors on good cubes. The proof takes the tolerance of the signed estimate in G. The [reading guide](WHAT_TO_READ.md) specifies all 13 distinct input statements, their sources and the differences between the arguments. The unrestricted Gaussian comparison remains open.

## Reproduction

Use Lean 4.37.1 with the pinned Mathlib revision, Python 3 and Bash. From this directory run

```sh
./scripts/check.sh
./scripts/kernel_replay.sh
```

The first command verifies the frozen files, scans the Lean source, builds the proof library and checks the [claim map](CLAIM_MAP.tsv) against the [axiom report](AUDIT.md). The second replays the library and runs Lake Comparator. The independent [statement file](RegistryChallenge.lean) contains six open proof slots, one for each principal result and two for finiteness lemmas needed in definitions. The [solution](RegistrySolution.lean) imports the proved results independently. The proof library never imports the statement file.

Copyright (C) Dave Goel 2026–now. All rights reserved for new Lean code and documentation. See [LICENSE](../LICENSE) and [NOTICE](NOTICE) for earlier material.
