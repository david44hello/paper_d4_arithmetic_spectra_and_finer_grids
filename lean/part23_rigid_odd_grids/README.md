<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked both conditional proofs. Comparator matched them to the Lean statements.**

Both parts of the theorem use explicit hypotheses from companion works. These external inputs, including the finite checks in O and R, are not proved here.

| Check | Meaning | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the proofs. | Passed |
| nanoda | A separate kernel checked the exported proof terms. | Passed |
| Comparator | Both proved theorems match the independent Lean statements. | Passed |
<!-- LIVE-LINKS-END -->

# Gaussian optimality on two grids with nine and twenty-five times the checkerboard density

Version 1.00 · 28 December 2026 · Dave Goel

Theorem numbers as in version 1.00 of the paper.

## Results

Let D be the set of integer four-tuples with even coordinate sum. It has density 1/2. The allowed grids are rigid copies of D/√3 and D/√5. Their label densities are 9/2 and 25/2. The particle density is a separate condition.

(a) [Theorem, first paragraph](OddGrids/Rigid.lean). On either rigid grid, put any nonnegative integer number of particles at each label, with centered density 1/2. For every rate a > 0, the lower limiting Gaussian energy per occurrence is at least the value on D. Periodic equality forces a rigid copy of D. Finite lists in balls whose radii tend to infinity satisfy the same lower bound if their lower limiting density is at least 1/2. If the energy converges to the bound at a fixed rate, the densities converge to 1/2 and the ordered collisions per occurrence tend to zero.

(b) [Theorem, second paragraph](OddGrids/Gap.lean). A translation-bounded counting measure on either rigid grid is a rigid copy of D if its Fourier transform in cycles equals half a point mass at zero on the open unit ball. For sufficiently small positive rates the Gaussian comparison also allows small metric distortions of the grid followed by independent small displacements of the particles. The proof gives common positive thresholds for the two grids. The final configuration must have centered density 1/2. If it is periodic and attains equality, it is a rigid copy of D.

The [checkerboard example](OddGrids/Witness.lean) verifies directly that D is an eligible configuration on both grids and attains the stated energy at every positive rate. This example uses no companion results.

Energy counts ordered pairs of distinct occurrences with both endpoints in the same centered ball. Distinct occurrences at one position still contribute. The comparison for unrestricted configurations is outside these results.

## Hypotheses

Both proofs take the supporting-plane, product and reference formulas of O and the probability and stability estimates of R. The first also uses the exact-shape periodic equality cases in Theorem 3 of O and Theorem 3 of R. The second uses the multiplicity bound of AA, the quadrature classifications and identification of their lifted configurations from O, Four and R, the one-ball theorem of H, and the comparison theorem of G.

The [reading guide](WHAT_TO_READ.md) identifies every source and the [claim map](CLAIM_MAP.tsv) locates the deductions. The averaging argument following AR is proved here. No custom axioms are declared. Explicit mathematical hypotheses are separate from the [kernel axiom report](AUDIT.md).

## Reproduction

Use Lean 4.37.1 and the Mathlib revision in the manifest. Run the following commands from this directory.

```sh
./scripts/check.sh
lake --no-cache comparator
```

The first command checks the frozen files, builds the solution and audits the declarations. The second compares both proofs to [independently elaborated statements](RegistryChallenge.lean). The two open bodies in that file are intentional. The [solution](RegistrySolution.lean) imports the proved library only. A successful run ends with the audit pass and Comparator's acceptance of the solution.

Copyright (C) Dave Goel 2026–now. All rights reserved.
