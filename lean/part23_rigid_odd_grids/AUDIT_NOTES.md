# Reading the axiom audit

Version 1.00 · 28 December 2026 · Dave Goel

The audit reports the kernel axioms used by each declaration. It does not count hypotheses in a theorem type. Both main results take companion results as explicit hypotheses. The [guide](WHAT_TO_READ.md) explains them.

In the [claim map](CLAIM_MAP.tsv), the two rows marked for comparison are the two paragraphs of the theorem. The other rows locate steps inside the library. A proved implication can have premises, such as summability or a preceding comparison. The application in the main theorem supplies them. In particular the internal Gaussian estimates, array averaging, lattice counts, and Poisson summation are proved in the library.

There are no custom axiom declarations. The only deliberately open proof bodies are the two comparison targets in the separate statement file. The proof library does not import that file.
