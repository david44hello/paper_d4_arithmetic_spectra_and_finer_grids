<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked all five conditional proofs. Comparator matched them to the Lean statements.**

All five proofs are conditional. Together they assume nine external inputs from five companion papers and three external computer checks, which are not proved here. The checks cover the projected lines in §2, small directions in §4 and remaining torsion points in §5. Lean proves the reductions to those searches and checks the strict vertex product bounds in §3.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the proofs. | Passed |
| nanoda | A separate kernel checked the exported proofs. | Passed |
| Comparator | The proved theorems match the independent Lean statements. | Passed |
<!-- LIVE-LINKS-END -->

# A sharp Fourier gap and high-density crystallization on the four-dimensional checkerboard grid of density 32

Version 1.00 · 28 December 2026 · Dave Goel

Theorem numbers as in version 1.00 of the paper.

## What the proofs establish

Write D for the four-dimensional even-sum integer lattice, P for its dual and Λ for D/√8.
The unit gap means that on the open unit ball the Fourier transform of the counting
measure is half a point mass at zero, with frequencies in cycles. Each row includes
the inputs of the previous row. The [reading guide](WHAT_TO_READ.md) gives their
precise scope and sources. The nine companion results and the three external computer checks are explicit external inputs and are not proved here.

| Result in [the proof library](AllOrdersGap/Paper/Statements.lean) | Conclusion | Additional inputs |
| --- | --- | --- |
| Order lemma | An obstruction has order strictly between 128 and 9000. At most three primes above three divide it. The bounds for one, two and three marked primes are 440, 880 and 1500. | AR small orders, AV root exclusions, planar estimates and compression, G lattice minima, §2 and §4 integer certificates |
| Theorem 1 | Every admissible torsion point outside the target subgroup has negative primitive average. A translation-bounded unit-gap configuration on a translate of Λ is a translate of 4P/√8 and congruent to D. | AR obstruction alternative and §5 sign certificate |
| One patch | Under translation boundedness and the unit gap, closeness of all sites in one sufficiently large ball to a single rigid copy of Λ forces congruence to D. There is no requirement to occupy every grid site. | H one-ball theorem |
| Recurrent patches | At centered density 1/2, sufficiently frequent such patches imply Gaussian energy comparison for small positive rates. Different patches may use different rigid copies. | G energy transfer |
| Theorem 2 | For a near-regular grid, arbitrary nonnegative integer occupations and sufficiently small motions, the same comparison holds at final centered density 1/2. | B local chart bounds |

Both energy conclusions compare the lower limiting energy per occurrence with D.
The sums use ordered pairs of distinct occurrences, including coincidences.
Equality forces congruence to D for periodic competitors. The proofs leave open
comparison at every rate and comparison without the grid or patch conditions.

## Checking the files

Use Lean and Mathlib v4.37.1. From this directory run the following commands.

```sh
./scripts/check.sh
lake --no-cache comparator
```

The check script verifies the [frozen inputs](FROZEN_STATEMENTS_SHA256SUMS),
builds the library and solution, runs [PrintAxioms.lean](PrintAxioms.lean)
and checks every named declaration in the [claim map](CLAIM_MAP.tsv).
The permitted kernel axioms are propositional extensionality, classical choice
and quotient soundness. The named mathematical hypotheses remain visible in the
theorem types separately from those axioms.

[RegistryChallenge.lean](RegistryChallenge.lean) is a separate statement file.
Its five intentional open bodies specify the comparison targets.
[RegistrySolution.lean](RegistrySolution.lean) imports the proofs.
The axiom audit records dependencies and the [search records](SEARCHES.md)
document the external integer computations. The counts, maxima and implementation
details of those runs are outside the Lean conclusions.

Copyright (C) Dave Goel 2026–now. All rights reserved.
