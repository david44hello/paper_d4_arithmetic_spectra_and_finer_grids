# How the proofs work

Version 1.00 · 28 December 2026 · Dave Goel

## Gaussian optimality on two grids with nine and twenty-five times the checkerboard density

The two [statements for comparison](RegistryChallenge.lean) correspond to the two paragraphs of the theorem. The definitions used by both statements appear in [Base.lean](OddGrids/Base.lean). The [claim map](CLAIM_MAP.tsv) points to the library proofs. The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The rigid grids

[The first proof](OddGrids/Rigid.lean) combines two assertions. `ListClaim` permits repetitions in each finite sample. `GridClaim` concerns one locally finite configuration observed through growing centered balls. A site index is an occurrence. Two distinct indices at the same position contribute one unit for each ordered pair.

The lattice D consists of integer four-tuples with even coordinate sum. The dual P is the union of the integer lattice and its simultaneous half shift. The grid D/√k has density k²/2. The required density of particles is 1/2, with lower limiting density at least 1/2 for the finite-list statement. In a sample the rigid motion has been undone and the center of the ball pulled back with it. Requiring positive sample size only discards an initial segment, since the lower density is positive.

(a) [Three](OddGrids/Three.lean) integrates the nine-point supporting plane against a probability with nonnegative real Fourier coefficients and an atom of mass at least 1/9 at zero. The shell integral is nonnegative. Strict residual at zero and the exact reference mean give both the comparison and the equality criteria. The twenty-five-point comparison, with origin mass at least 1/25, is an input from R. [Atom](OddGrids/Atom.lean) handles a finite measure of mass M ≥ 1 with nonnegative real Fourier coefficients and origin mass at least 1/k². It adds mass (M−1)/(k²−1) at zero before normalizing. The resulting bound has a strictly positive penalty per unit of excess mass. [Five](OddGrids/Five.lean) proves this strictness for both grids by comparing two convergent checkerboard series term by term.

(b) [Poisson](OddGrids/Poisson.lean), [Series](OddGrids/Series.lean) and [Theta](OddGrids/Theta.lean) prove the Fourier formula and the change of scale. [Gaussian](OddGrids/Gaussian.lean) gives convergence, continuity and boundedness. For torus measures, different representatives of a nonzero class can coexist. All representatives of the zero class are collected at zero. [Compact](OddGrids/Compact.lean) proves subsequential convergence for continuous P-periodic tests under a uniform mass bound by folding into a closed cube before taking limits. [Haar](OddGrids/Haar.lean) gives orthogonality and the integrated Gaussian coefficients. [Spectral](OddGrids/Spectral.lean) expands a square into the ordered differences, and recovers the energy including self. [Limits](OddGrids/Limits.lean) identifies the total mass as one plus the ordered collisions per occurrence.

(c) [Boxes](OddGrids/Boxes.lean) applies Cauchy–Schwarz to counts in translates of a finite set of labels. [Density](OddGrids/Density.lean) bounds the enlarged window uniformly in the center. [Fejer](OddGrids/Fejer.lean) uses expanding lattice balls in place of boxes. Its translation estimate proves that the averages of nontrivial characters vanish. This recovers the origin atom from the normalized double sum of pair coefficients.

(d) [Limits](OddGrids/Limits.lean) and [Comparison](OddGrids/Comparison.lean) use every eventual positive lower bound u on density to get an atom of mass at least 2u/k². This avoids needing density convergence beforehand. At equality the atom is exactly 1/k² and the total mass is one. A subsequence violating density convergence would force a larger atom. Persistent collisions would force a larger total mass. Both arguments use convergence of the energy at one fixed rate.

(e) For a periodic configuration, convergence along a minimizing subsequence suffices. For each shift in kD, the ordered pair count divided by the number of occurrences tends to one along a common subsequence. This count includes self-pairs at zero. [Grid](OddGrids/Grid.lean) proves that each motif label has positive lower frequency, so a repeated or missing neighbor cannot be confined to a negligible set. The shifts act by permutations of the occurrences. [Stationary](OddGrids/Stationary.lean) converts the period action to a list on the period torus. The cell density fixes its length at k². Periodic equality in O or R then identifies the configuration.

[Witness](OddGrids/Witness.lean) gives two supplementary theorems with no companion hypotheses. The first places the checkerboard on both grids and verifies its density, translation bound, periodicity and gap. The second proves convergence of the centered ordered energy per occurrence, excluding self, to the sum over all nonzero shifts at every positive rate. In the lower bound, a fixed finite set of shifts is visible from all sites of a slightly smaller ball. The boundary fraction tends to zero. In the upper bound each row is bounded by the full series.

## The Fourier gap and small motions

[The second proof](OddGrids/Gap.lean) uses the counting measure itself in the gap condition. In cycles, its Fourier transform agrees on the open unit ball with a point mass of weight 1/2 at zero. The statement imposes no additional density hypothesis for this classification.

(a) The multiplicity bound of AA excludes two occurrences at any site. Following the averaging argument in AR §3, [Orbit](OddGrids/Orbit.lean) constructs an invariant probability on limits of lattice translates. [Correlation](OddGrids/Correlation.lean) constructs its spectral measure using the finite Fourier kernels. [Twist](OddGrids/Twist.lean), [Mean](OddGrids/Mean.lean) and [Hole](OddGrids/Hole.lean) transfer the physical gap to the mean and the forbidden region on the torus. The proof treats arbitrary positive grid spacing here. AR is not a theorem hypothesis.

(b) The square of the empirical occupation mean recovers the exact atom. On the remaining support the periodized Gaussian is bounded by a constant times exp(−b/k) for b ≥ 1. At k = 5, R's extra factor of b forces the integral of a fixed nonnegative defect to vanish. At k = 3, the product formulas in O give a slope whose ratio to the target value diverges. The nonnegative shell integral forces one quarter of the root character sum to equal −3/4 almost everywhere off zero. [Lifts](OddGrids/Lifts.lean) compares the scaled Gaussian series with the target, counts three nearest lifts and uses their squared distances to show that their sum vanishes.

(c) Torsion support yields all k-fold periods simultaneously almost surely. Poisson summation determines the motif size and shows that the motif coefficients in coordinates modulo P vanish for labels v in D with 0 < ‖v‖² < 2k. Quadrature classification and identification of the lift give a checkerboard limit. [OneBall](OddGrids/OneBall.lean) matches occurrences in a fixed ball to obtain the hypothesis of H in the original configuration.

(d) [Motion](OddGrids/Motion.lean) recenters at a surviving label and uses the lower distance bound to keep the relevant labels bounded. A limiting isometry identifies the supporting grid. This verifies the translated-limit premise of G. Taking the smaller of the two tolerances and the smaller rate threshold gives uniform constants for both grids.

## Companion hypotheses

The following companion manuscripts are by Dave Goel (2026). Their results enter as typed hypotheses. This package does not verify the proofs or finite arithmetic checks in those works.

| Source | Precise use |
| --- | --- |
| O · *Gaussian energy on the four-dimensional checkerboard torus and universal optimality for nine translates* | `ThreeO` uses Parts II, IV §1 and V §5 for the pointwise plane, its strictness and zeros, and the product formulas in the upper range. The common positive normalization converts the slope to V units. Part V §5 gives eight equal terms off zero, and Part VI §1 identifies the reference lift and its energy. Theorem 3 supplies `MotifRigidity` at k = 3. Theorem 2 and the lift give `QuadratureLift` there. |
| R · *Universal Gaussian optimality for twenty-five points on the checkerboard torus and sharp stability under smooth perturbations* | `FiveR` uses Theorem 1 for probabilities with real nonnegative coefficients and origin mass at least 1/25. Mixtures of plane laws have atom 1/25 and five-torsion support. For b ≥ 44, Part III (1) gives the defect bound with coefficient b exp(−b/5)/5000 at matching atom. The witness is squared distance to the union of nonzero plane points, set to zero at the origin. Part IV and Part V identify the reference energy and lift. Theorem 3 supplies `MotifRigidity` at k = 5. |
| Four · *Four-shell stability and selection of Gaussian minimizers on deformed checkerboard tori* | `QuadratureLift` at k = 5 uses §3 as applied in R Part V, with the lift identified in R Part IV. The list has 25 occurrences and the four nonconstant shells vanish. |
| AA · *Finite samples, shell counts and strict geometric bounds at a Fourier gap* | `MultiplicityBound` is the site bound of §2 with half-radius ball volume π²/32. |
| H · *One regular ball forces global rigidity at a Fourier gap in four dimensions* | `H_OneBallRigidity` is Theorem 2, expressed with the nearest and twenty-fourth neighbor bounds. |
| G · *Fourier gaps and high-density crystallization for the four-dimensional Gaussian core model* | `GapReduction` is Theorem 2 for classes of half-density configurations. Translation boundedness and the gap are required of the vague limit. |

The averaging proof follows §3 of Dave Goel (2026), *Primitive averages on a torus, finite optimization and a Fourier gap on the four-dimensional checkerboard grid* (AR).

Both `MotifRigidity` instances use the exact period shape √(2k) P with zero displacements. The nine- and twenty-five-point quadrature inputs concern equal-weight lists on the torus, including the identification of their full inverse images at that scale.

## Reproduction

Run [the commands in the README](README.md#reproduction). Lean checks the proof terms. The axiom audit lists dependencies of the mapped declarations, separate from their explicit hypotheses. Comparator checks the solution against the two Lean statements. NanoDa checks the exported proof terms with a separate kernel. Comparing the mathematical meaning of the statements to the paper is a separate reading task.

Copyright (C) Dave Goel 2026–now. All rights reserved.
