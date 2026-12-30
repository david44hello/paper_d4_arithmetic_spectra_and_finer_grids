# Reading the proof

Version 1.00 · 28 December 2026 · Dave Goel

Start with the [five statements](AllOrdersGap/Paper/Statements.lean). Each
theorem is conditional. Its arguments distinguish companion results from
three external computations. [Definitions](AllOrdersGap/Statements.lean)
gives the exact propositions, including all quantifiers and thresholds.

## A route through the argument

[Examples](AllOrdersGap/Examples.lean) exhibits an admissible point of order
three outside U and proves regularity of the exact grid at every nonnegative
tolerance. It gives two nonempty occupations with zero motion, one with a
regular checkerboard neighbor shell. These examples illustrate the hypotheses
on points and grids. They do not prove the companion results or the searches.

1. **The transverse estimate.** [Sec2Planar](AllOrdersGap/Sec2Planar.lean)
   bounds the mean square at an order divisible by a prime at least five by
   1/10. This supplies the missing scalar estimate in the general-order
   application of the planar argument. [Sec2Transverse](AllOrdersGap/Sec2Transverse.lean)
   starts from a hypothetical projected squared distance at least 31/250 and
   derives the numerical bounds used by the first search.
2. **Why the search covers the point.** [Symmetry](AllOrdersGap/Symmetry.lean)
   establishes signed permutations and the normalized Hadamard involution,
   the primitive direction reduction, the section basis criterion, and both
   rejection tests. [Sec2Normalize](AllOrdersGap/Sec2Normalize.lean) uses the
   Chinese remainder theorem on the exact prime powers in the restricted
   order. [SectionUnits](AllOrdersGap/SectionUnits.lean) transfers the
   obstruction, order and lift along a unit. These steps let both transverse
   searches use normalized triples only. A basis in the stated box with the
   required Gram determinant suffices. A particular tie break is immaterial.
3. **The surviving lines.** [Sec2LinePhases](AllOrdersGap/Sec2LinePhases.lean)
   computes the integral section coordinates and the order n/h of hθ modulo one,
   where θ is the fourth phase. [Sec2Ramanujan](AllOrdersGap/Sec2Ramanujan.lean) splits
   the order and evaluates the character sums.
   [Sec2LineSoundness](AllOrdersGap/Sec2LineSoundness.lean) groups the terms,
   bounds the tail and derives the strict projected bound from the sign
   certificate. The cap of 74 is part of the input. The implication from
   this cap and the totient bound to the loop limit is proved here.
4. **Four successive projections.** [Sec3Start](AllOrdersGap/Sec3Start.lean)
   identifies the dual of D and the starting order. A
   [slice](AllOrdersGap/Sec3Slice.lean) records phase constraints in the
   space left after projection. [Sec3Step](AllOrdersGap/Sec3Step.lean)
   chooses a shortest vector, splits the section and computes its next order.
   [Sec3Round](AllOrdersGap/Sec3Round.lean) restores one direction, avoiding
   one forbidden residue for each newly assigned prime.
   [Sec3Marks](AllOrdersGap/Sec3Marks.lean) tracks the remaining primes.
   [Sec3Det](AllOrdersGap/Sec3Det.lean) proves the determinant identity by
   triangular pairing with an integral basis of D. In the final plane the
   positive integral Gram determinant is zero or three modulo four, so it is
   at least three. This gives the area estimate used in §4.
5. **Order bounds.** [Sec3Hermite](AllOrdersGap/Sec3Hermite.lean) applies the
   lattice minima to lifted frames. [Sec3Rank](AllOrdersGap/Sec3Rank.lean)
   supplies the low-rank estimates. [Sec3Rows](AllOrdersGap/Sec3Rows.lean)
   and [Sec3Projections](AllOrdersGap/Sec3Projections.lean) assemble the
   eight inequalities. [Sec3VertexLP](AllOrdersGap/Sec3VertexLP.lean)
   proves reduction to a vertex and checks the rational inequalities by
   integer arithmetic in Lean. The zero-mark case follows by weakening
   the first weight to the one-mark case. [Sec4Convexity](AllOrdersGap/Sec4Convexity.lean)
   gives the successive bounds 100 and 75. [Sec4OrderLemma](AllOrdersGap/Sec4OrderLemma.lean)
   uses the small-direction certificate to reach the final pair and triple
   bounds. If no prime above three occurs the repeated part is below 440.
6. **The sign and the grid.** [Sec5RootGcd](AllOrdersGap/Sec5RootGcd.lean)
   finds a root nonvanishing at both nonzero phase points. It also verifies
   the optional floor-code rejection. [Sec5Theorem1](AllOrdersGap/Sec5Theorem1.lean)
   reduces a hypothetical obstruction to a surviving tuple and identifies
   its primitive average with the normalized Ramanujan numerator. The
   search retains the weaker pair bound 1100, which includes every pair
   satisfying 880. [LatticeBasic](AllOrdersGap/LatticeBasic.lean) gives the
   trigonometric sum formula and the isometry from 4P/√8 to D.
7. **Local and energy statements.** [VagueInfra](AllOrdersGap/VagueInfra.lean)
   proves compactness for counting measures and passage of the gap to a
   subsequential limit. [Sec6OnePatch](AllOrdersGap/Sec6OnePatch.lean)
   transfers a regular window back from a rigid limit.
   [Sec6Theorem2](AllOrdersGap/Sec6Theorem2.lean) passes independently
   oriented patches to translated limits. [Sec6Chart](AllOrdersGap/Sec6Chart.lean)
   subdivides segments, identifies distance-preserving limits by polarization
   and controls the particle motions. The recurrence application uses L = 1.

## Nine companion hypotheses

The references below identify the mathematical inputs used by this paper.
Some are statements extracted from arguments. The formalization does not
supply independent proofs of these nine propositions.

| Companion by Dave Goel | Input | Exact use |
| --- | --- | --- |
| AR, *Primitive averages on a torus, finite optimization and a Fourier gap on the four-dimensional checkerboard grid*, Theorem 1 | `AR_ObstructionOfNonCheckerboard` | A non-target translation-bounded configuration with unit gap on a translate of Λ produces an admissible torsion obstruction outside U of order above 128. |
| AR §2, inequality (2) | `AR_OrderGt128` | Small-order negativity implies the lower bound on every obstruction order. |
| AV, *Fourier gaps on a finer checkerboard grid and Gaussian comparison with growing periods*, §§6–7 | `AV_RootPhaseExclusions` | Exclude half phases and the two common third-phase patterns for an obstruction. |
| AV §8, planar estimates and refinements | `AV_Rank12AndScalarMean` | Rank-one and general planar estimates, centered mean formula and the proof’s implication from the scalar 1/10 bound to 19/180. AV applies the refinement to squarefree orders. The general scalar estimate is proved here. |
| AV §8, volume, compression and adjoining primes | `AV_TransverseCompression` | Reduced-basis and adjoined-lattice inequalities extracted before the final numerical substitution. The premise uses a variable lower bound on the projected distance. The improved thresholds and order bounds are proved here. |
| G, *Fourier gaps and high-density crystallization for the four-dimensional Gaussian core model*, §6.3 | `G_LatticeMinBounds` | Hermite bounds in dimensions two through four in terms of Gram determinants. |
| G, Theorem 2 | `G_GapReduction` | Transfer to small positive Gaussian rates. Only the translated vague limit in the transfer criterion must be translation bounded and have the unit gap. |
| H, *One regular ball forces global rigidity at a Fourier gap in four dimensions*, Theorem 2 | `H_OneBallRigidity` | For a translation-bounded unit-gap measure, squared first and twenty-fourth neighbor distances sufficiently close to two in one large ball force global rigidity. |
| B, *A common neighborhood for local universal optimality of the four-dimensional checkerboard lattice*, §2 | `B_LocalChart` | At scale √8 the chart construction supplies an ambient bijection carrying Λ onto the grid, with distortion bounds on unit steps for the map and its inverse. |

## Three finite hypotheses

[SEARCHES.md](SEARCHES.md) contains the numerical records.
`Section2LineCheck` requires a short lift, a forbidden root pattern, or a
fourth vector with negative grouped signs for each normalized triple.
`Section4SmallDirCheck` requires a short lift or a forbidden root pattern.
`Section5FinalCheck` requires a negative numerator for every qualifying
surviving tuple. The reductions and soundness of the rejection tests are proved in the
library. The external searches, their counts and their reported maxima are
not checked by Lean.

The proofs use Mathlib for Euclidean inner products and Gram determinants,
finite sums, arithmetic functions, the Chinese remainder theorem, compactness,
Schwartz functions and Fourier transforms. The main claims and the supporting
results selected for axiom inspection are indexed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

Copyright (C) Dave Goel 2026–now. All rights reserved.
