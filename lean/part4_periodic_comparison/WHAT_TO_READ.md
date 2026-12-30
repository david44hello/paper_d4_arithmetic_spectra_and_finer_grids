# A guide to the Gaussian comparison proofs

The numbering follows version 1.00 of *Periodic Gaussian comparison from changes in squared distances*. Start with [the first two theorems](Periodic/Main.lean), [Theorem 3](Periodic/TheoremThree.lean) and the [proposition](Periodic/Residues.lean). The formal definitions are collected in [Defs.lean](Periodic/Defs.lean).

## Reading the statements

An occurrence consists of an index in a finite list and a vector of four integer coefficients for a period basis. Different indices can describe the same position. A complete energy row omits the original occurrence alone. A rigid checkerboard has one occurrence at each of its positions. The step bound is twice the least covering radius of the specified lattice. The failure fractions are lower limits over real radii and use the full squared population as denominator.

The parameter `eta` is 10⁻⁶. `Near t x` allows zero as the nearest integer. For the enlarged ball in the periodic defect proof, `Cell.F` uses positive integers instead. Frequencies are in cycles. The unit gap tests the counting measure against Schwartz functions with compact Fourier support in the open unit ball. The tests must be integrable against the counting measure and give the same integral as Lebesgue measure with density one half.

## Logical dependencies

The proposition is proved without an outside mathematical premise. The other results quantify over propositions naming previous mathematical results. The statements below describe the exact inputs by role. The source codes refer to the companion papers named at the end of this guide.

| Input | Used in | Source and role |
| --- | --- | --- |
| `SecondCovolume` | 1, 2, 3 | AM §4. A full lattice of integral squared norms, squared minimum at least two and covolume strictly below √5 contains a rotated D. |
| `UnitRootClassification` | 1, 2, 3 | AK §3. In a full lattice with integral squared norms, a unit vector leads either to an orthogonal copy of the integer lattice inside the lattice or to one of the ten simplex rows, with distinct directed edge differences. The row parameter m counts the components used for that simplex size. |
| `CompetitiveCharge` | 1 | AJ §§1–4 and AM §2. For a periodic list of density one half with energy at most the checkerboard energy at a single positive rate, we take 9C + 2U ≤ 1.8 as an input. This is AM §2, equation (2), with the extra charge already included. AM §5 identifies the periodic law by uniform period-cell translation. |
| `ExactGridComparison` | 1 | AH Theorem 1. For periodic nonnegative integer occupations of P at density one half, the Gaussian comparison is rigid at equality. |
| `TranslatedTheta` | 1 | AH §§2–3. The positive minimum bounds every translated theta value. We assume the four-class identity printed in AH §3 immediately after equation (2). It expresses Θ_D as one quarter of Q(0) plus three quarters of the minimum. |
| `Cloud.Separation` | 3 | AA Corollary 4. At the unit gap two distinct occurrences have distance greater than 0.73. |
| `Cloud.GapCompact` | 3 | AA §2. Any sequence of recentered translation-bounded counting measures with the unit gap has a subsequence converging to a translation-bounded counting measure with the unit gap. We assume this extraction, including preservation of the gap, as in AA §2, opening paragraph, and the application at the end of its separation proof. Local convergence is expressed by finite partial matchings on bounded balls. |
| `Cloud.TinyBall` | 3 | AK Theorem 2. For a translation-bounded counting measure with the unit gap, rigidity follows if squared distances between distinct occurrences in one sufficiently large ball are within 10⁻¹⁰ of positive integers. AK uses H Theorem 2. |
| `TestFamily` | 3 | The compactness arguments in G §5.2 and AA §6. Every test in the countable family has compact Fourier support inside the open unit ball. The first has complex integral one. Its real part is a nonnegative probability density bounded below by a positive constant on the closed radius-three ball. For translated periodic lists of density one half, if every fixed squared discrepancy integrated with weight (1 + ‖x‖)⁻⁸ tends to zero, a subsequence converges locally, with multiplicities, to a translation-bounded counting measure with the unit gap. We assume this full extraction as in G §5.2 following (14) and AA §6, proof of (11), including the passage to the exact gap. |
| `PeriodicParseval` | 3 | The equality in G (14). At density one half the squared discrepancy for a test with compact Fourier support inside the open unit ball is integrable over a period cell. Its mean is the reciprocal sum with factor 1/4. |
| `PeriodicPoisson` | 3 | Periodic Poisson summation, as used in G §5.2. At density one half the real part of a Schwartz row including the diagonal has the stated reciprocal expansion with the real part of its transform. The physical sum converges at every shift and the weighted reciprocal sum converges. |
| `FixedTest` | 3 | The fixed-scale test from AJ §4 and its data, with AM §2. The physical test has nonnegative real part everywhere. The input includes a positive charge scale, both pointwise charges, the strict zero-frequency margin and strict negativity of the real part of the Fourier transform at lengths at least one. |
| `SignedKernels` | 3 | G §§2–3 and §5.2. The tolerance and strain constants are fixed before the reciprocal cutoff is chosen. Each resulting kernel works for all periodic lists of density one half simultaneously. We use the signed strain estimate, nonnegativity of the residual everywhere, its exponential lower bound on compact subballs, summability of the weighted residual modes and both diagonal-inclusive Fourier identities. |

The proofs do not recompute the numerical certificates of the companion papers. The 13 propositions are hypotheses, so an axiom report for a theorem does not certify these inputs. The three numbered theorems use 5, 2 and 10 of them respectively. A separate declaration, `Cloud.uniform_obstruction`, isolates part 1 of Theorem 3 with just the three cloud hypotheses.

## How the arguments fit together

**Section 2.** `Counting`, `Sample` and `Shift` handle expanding balls and fixed shifts. `Nearest` splits a long period at a lattice point near its midpoint. This proves generation by the short periods. `Modulo`, `Quantize` and `Residues` force the inner products and squared norms to be exact. Under these integrality conclusions and the covering bound, one passing pair certifies the entire column, so an absolute failure needs two exceptional endpoints. `Existence` proves attainment of the covering radius and the good-site frequency limit. `Example` exhibits a rectangular lattice satisfying the proposition.

**Boundary conventions.** `ThirdPoint` proves the same limiting step statistic when the third site is required to be in the ball. `BallRows` changes variables to the relative period index. `MixKernel` and `BallLimits` prove the agreement of complete rows with growing-ball averages, including the mixture case.

**Sections 3 and 4.** `Conditional`, `RowLimit`, `Union` and `Budget` obtain one system of limiting row costs. `PolarGrid` counts the finite quotient with the doubled pairing. The finite argument restricts the Fourier power to the selected sublist. It gives fewer than 79m classes, enough because 100 disjoint translates would require at least 89.5m. The extracted sublist has fraction at least 0.995, which suffices in place of the intermediate 0.9987. `Packing` and `Pairing` give the 300-fold generation bound. `Generation` extracts the large coset. `Charge`, `Contacts`, `Clique` and `Observation` count the simplexes in the true lattice, preserving distinct directed differences even when their quotient classes coincide. `Recovery` uses bounded generation again on the smaller quotient P/K for the remaining sites. This replaces the separate character-order argument.

**Section 5.** `Coordinates` constructs the quotient of size 4m. `Lift` and `Poisson` lift its characters and evaluate the eigenvalues. `Fourier` diagonalizes convolution, and `Retention` accounts for the original occurrence and the retained contributions. `Rates` obtains both loss bounds and the mixture assertion.

**Section 6.** `Band` constructs Fourier tests. `Density` bounds the population in large balls uniformly over their centers. `OneBall` and `Separation` use 110 translates to prove global integrality at the larger tolerance. `Local` transfers it to the tighter test from AK on a fixed ball. `Matching` finds disjoint violating pairs. In place of the strip-volume estimate, `FixedCover` and `Cross` count nearby pairs after shifting a ball. This proof uses uniform convergence of the ball densities. The separate surface-order error estimates for balls and cubes are omitted. A phase shift of ten tolerances exceeds the allowed combined error of nine. `Bin`, `GapData` and `Uniform` transfer the resulting crossing failures to a positive uniform fraction.

For part 2, a good cube has a partial matching to a rigid D within the tolerance. It covers both configurations out to distance 20 from the cube, allowing partners outside. For population n in the origin cube, b is the mean of (1 + n²) times the bad-cube indicator. The strain S is twice the unconditional mean of the good-cube indicator times the sum over sites in the cube and their first 24 neighbors of the squared errors in squared distance from two. The factor two is the inverse density.

`CubeData` and `ProbeInt` treat nearest neighbors and the matching event. `Estimate` and `LocalEstimate` turn the determining tests into a uniform finite bound. `OffGrid` controls the probability of seeing an excluded occurrence. `Reciprocal` proves the small-mass charge estimate and the signed lower bound. `Absorb` makes the constants uniform. The files `Attained` and `Integrable` prove that the neighbor infima are attained and the two cube integrands are integrable over the shift cell. Theorem 3 uses the lesser of the two positive constants. Its tolerance is existential and comes from the signed comparison.

## Companion papers

The input statements above include four deductions also discussed in the paper. The single-rate charge, four-class identity, compactness under recentering and compactness for vanishing discrepancies are all taken as hypotheses. Their earlier proofs appear in the indicated companion sections. They are not re-proved in this library.

The source versions consulted are the December 2026 drafts G 1.00, H 2.00, AA 1.10, AH 2.00, AJ 1.20, AK 1.00 and AM 1.30.

- G, *Fourier gaps and high-density crystallization for the four-dimensional Gaussian core model*
- H, *One regular ball forces global rigidity at a Fourier gap in four dimensions*
- AA, *Finite samples, shell counts and strict geometric bounds at a Fourier gap*
- AH, *Gaussian optimality at all rates for arbitrary occupations of a deformed dual checkerboard*
- AJ, *A simultaneous bound on close pairs at every Gaussian rate in four dimensions*
- AK, *Integer squared distances and the four-dimensional Gaussian comparison*
- AM, *Local changes of squared distances and Gaussian energy in dimension four*

## Checks

Run the commands in the [README](README.md). The claim map identifies the declarations in the axiom audit. The comparison separates open statements from their proofs and checks that the solution supplies the required declarations. The kernel replay checks the compiled library. The mathematical assumptions remain explicit in every checked statement.
