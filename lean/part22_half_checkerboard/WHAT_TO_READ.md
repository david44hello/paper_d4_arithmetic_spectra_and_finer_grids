# Reading the proof

Version 1.00. Gaussian energy, lattice windows and the passage to periodic equality.

Start with [Definitions](HalfGrid/Definitions.lean) and the final proof in [Main](HalfGrid/Main.lean). The theorem chooses one tolerance before seeing either the configuration or the Gaussian rate. [Config](HalfGrid/Config.lean) and [Benchmark](HalfGrid/Benchmark.lean) construct the checkerboard on the half grid, compute both densities, prove the neighbor test and identify its limiting energy.

The comments above the compared theorems in RegistryChallenge.lean name their hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Coordinates and the two comparison targets

The four simple roots give coordinates on D. A grid index x represents embed(x)/2 in the half grid. Thus a displacement r in D acts on the array by adding 2r. [Geometry](HalfGrid/Geometry.lean) verifies the image of the embedding, all 24 roots, and sixteen distinct representatives modulo doubling with physical lengths at most one. [Gaussian](HalfGrid/Gaussian.lean) proves Gaussian summability and checks that the finite shell enumerations are exact.

Taking the phases of the four simple roots identifies the dual torus with four unit circles. The character at the grid index x is the character of the doubled physical site. [Plancherel](HalfGrid/Plancherel.lean) uses the orthonormal characters with Haar probability. The centered count is the occupation minus the window indicator divided by sixteen. Each cell has target mass one. [Binary](HalfGrid/Binary.lean) clips the occupations to zero or one and charges the error to ordered collisions.

In [Symbols](HalfGrid/Symbols.lean), translating the representatives by a generator permutes the residue classes. Up to a factor of modulus one, each translation error is a character of a doubled lattice vector minus one. This gives the needed cancellation near a nonzero two-torsion point without a prescribed order of vanishing for the remainder. Compactness gives uniform constants. [Difference](HalfGrid/Difference.lean) integrates the estimates and absorbs the first differences. It retains the squared changes of the window indicator explicitly. [Ideal](HalfGrid/Ideal.lean) proves that their sum divided by the number of cells tends to zero under the boundary hypotheses.

## The two spectral bounds

[Centering](HalfGrid/Centering.lean) proves the centering identity using opposite translates for the two cross terms and dominated convergence for summable coefficients. [Torsion](HalfGrid/Torsion.lean) averages the sixteen half-period shifts. Only doubled frequencies survive. [Kernel](HalfGrid/Kernel.lean) and [Expansion](HalfGrid/Expansion.lean) identify the ordered sums and prove the nonnegative shell contributions and finite polynomial bound.

[Defect](HalfGrid/Defect.lean) first gives a positive gain at each fixed rate. For (1), the library removes the need to choose Fourier bounds continuously in the rate. Compare the occupied ideal energy with the checkerboard window energy. A pair of matching cells contributes zero to this difference at every rate. For the remaining pairs, [RatePairs](HalfGrid/RatePairs.lean) bounds the change with rate by a summable Gaussian weight times the rate change. [RateCosts](HalfGrid/RateCosts.lean) applies (3) and the same-cell bound to control the total change by a constant times the defect times the rate change. Thus half of a fixed positive gain survives in a neighborhood. A finite subcover gives a common positive gain on every compact interval of positive rates. [Uniform](HalfGrid/Uniform.lean) first obtains an error negligible at each fixed rate. [UniformError](HalfGrid/UniformError.lean) gives a single threshold for each relative error budget over the compact interval. It uses continuity of the checkerboard sum, monotonicity of the occupied energy and a slightly larger interval of positive rates.

For (2), [Expansion](HalfGrid/Expansion.lean) gives the polynomial upper bound and [Defect](HalfGrid/Defect.lean) controls the defect using ordered distinct short pairs, including collisions. [Occupations](HalfGrid/Occupations.lean) identifies their count with the site formula.

## From the grid to the moved particles

[Windows](HalfGrid/Windows.lean) and [Sampling](HalfGrid/Sampling.lean) squeeze centered counts between balls with fixed shifts of radius. The proof takes centers strictly inside radius R − 5. Including the sphere changes only a fixed-width strip, whose relative count tends to zero. For admissible windows the ratio of particles to cells tends to one and, for each fixed shift, the numbers of exiting sites and their particles are negligible compared with the number of cells. [PairBound](HalfGrid/PairBound.lean) proves (3) by summing occupation changes along coordinate steps. The same-cell bound uses integer square errors even when two labels in a cell are farther apart than the short-pair cutoff.

[Smooth](HalfGrid/Smooth.lean) performs box averaging. [Frames](HalfGrid/Frames.lean) uses quantitative Gram–Schmidt orthogonalization in place of a polar decomposition. [Reference](HalfGrid/Reference.lean) and [Coupling](HalfGrid/Coupling.lean) control increments and the entire segment between matching vectors. [LocalB](HalfGrid/LocalB.lean) uses the local comparison for the deformed reference list in (4) and proves the ideal reference limit by truncation.

[Taylor](HalfGrid/Taylor.lean) gives Gaussian derivative estimates. [Boundary](HalfGrid/Boundary.lean) handles omitted terms in the cancellation of the linear part. [Comparison](HalfGrid/Comparison.lean) sums matching, nonmatching and same-cell contributions to give (5) and the large-rate inequality. The cost decays as exp(−1.6a), faster than the retained gain exp(−1.56a). The [choice of constants](HalfGrid/Constants.lean) fixes the large-rate cutoff before the smoothing scale and distortion.

[Regularity](HalfGrid/Regularity.lean) bounds the fraction of irregular particles. [Periodic](HalfGrid/Periodic.lean) uses the parity classes of the periods to show that a vanishing irregular fraction forces every site to be regular in the periodic case. [Transfer](HalfGrid/Transfer.lean) and [Passage](HalfGrid/Passage.lean) restore discarded particles by positivity, remove the diagonal and pass to the lower limit, allowing infinite energy.

## Companion results

**B.** Dave Goel, *A common neighborhood for local universal optimality of the four-dimensional checkerboard lattice*, §2, §1 and Appendix Q. The uniform local gradient bounds and subdivision for the inverse give arbitrarily small chart distortion. The proof scales the grid by two for this application. The finite-list input uses only the lower bound after dropping the nonnegative strain correction, at limiting density one half. Its eventual form over real radii follows by taking a violating sequence if it failed. The periodic input uses a common tolerance below one, which excludes coincident occurrences.

**AW.** Dave Goel, *Half-integral squared distances and checkerboard rigidity at a Fourier gap*, Theorem 2. Exact half-integrality everywhere supplies the recurrent patch condition with recurrence distance one. The initial list can have arbitrary finite multiplicities at each site. The density-one-half hypothesis concerns the final configuration. The initial configuration has no prescribed density.

**P16.** Dave Goel, *Universal Gaussian optimality for sixteen points and four-shell rigidity for twenty-five on the checkerboard torus*, Part II and Parts III–VI. In the pointwise bound put q = exp(−a/4). With the notation of Part IV the kernel is O times W divided by two. The shell identities are S₂ = 4E and S₄ = 4(Y−2). Thus the constant and the two shell weights are O(2+2C)/2, O(D+4C)/8 and OC/8. Parts III–VI give the pointwise inequality with positive constant and shell weights, with equality exactly at the nonzero two-torsion points. Part II separately supplies the polynomial bound. Its constant is two, its weights on shells 2, 4 and 6 are 1/2, 1/4 and 1/8, its value at zero is 32, and it is nonnegative with the same zero set. The library proves continuity in the torus variable by summability. It does not use the separate Euclidean transfer in P16.

**AH.** Dave Goel, *Gaussian optimality at all rates for arbitrary occupations of a deformed dual checkerboard*, §§4–5 motivates the smoothing construction. No result of AH is assumed. The proof here allows sixteen labels and a residual norm up to two.

## Checking the statements

The [comparison file](RegistryChallenge.lean) contains the mathematical definitions and the two statements. [RegistrySolution](RegistrySolution.lean) imports the library. Lean checks the proof terms, Comparator checks the statement match and the permitted foundational axioms, and additional kernels can replay the exported proof terms. The [claim map](CLAIM_MAP.tsv) connects the parts of the paper to individual declarations.
