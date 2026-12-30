# Torquato–Stillinger's (2008) 4D Gaussian Crystallization Conjecture Holds at All Rates on Selected Locally Deformed Finer Checkerboard Grids and at High Density for Quarter-Integral Squared Distances

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/FKTPN.BGPRL  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25771904  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25771903

## Abstract

Torquato and Stillinger (2008) conjectured that the four-dimensional checkerboard lattice D4 minimizes the Gaussian core energy at every density among all locally finite configurations of equal density, a prediction supported by Cohn, Kumar, and Schürmann (2009), settled for lattices by Luo and Wei (2026), settled for arbitrary configurations at low density in prior work (2026), and established at high density for structured non-lattice classes and on selected periodic tori in companion papers. We advance this conjecture across four interlocking directions. First, we prove all-rate Gaussian optimality of D4 among arbitrary nonnegative integer occupations (at centered density 1/2 on rigid grids, and with final centered density 1/2 after small independent displacements) of locally deformed finer checkerboard grids of density 2, 8, 9/2, 25/2, and 32 (namely the dual lattice D4*, D4/2, D4/sqrt(3), D4/sqrt(5), and D4/sqrt(8)), with a single uniform deformation and motion tolerance across all positive rates a, removing the prescribed supporting grid density in the 64-class case, and proving a sharp finite-ball lower bound (self-inclusive ordered sums, constants uniform on compact rate intervals, surface error O(R^3) on balls of radius R, exact linear pressure term); in dimensions d at least 3, a companion obstruction shows that convex bodies of diameter above the lattice minimum have counts differing by two with positive probability over shifts and rotations, while sharp piecewise-smooth signed windows reduce to a trivial nonnegative pair count. Second, we prove all-rate Gaussian optimality, periodic uniqueness, quantitative linear energy loss, sharp inverse-radius recovery (exclusion coefficient 3/4), and uniform above-8.3-percent step-test failure bounds at a unit Fourier gap for integral squared-distance tests (including ergodic limits), together with high-density optimality (for relatively dense passing balls at final centered density 1/2 and small rate), finite pressure bounds, and sharp 3/4 recovery for half- and quarter-integral squared distances. Third, we determine the closed Fourier support of finite-valued arrays and stationary fields on integer and shifted lattices (and varying alphabets of bounded rational rank), construct effective local equations and signed periodic interpolations, and prove polynomial-height bounds for primitive torus averages. Fourth, we prove all-order unit-gap rigidity on D4/sqrt(8), unit-gap rigidity on lattices of density up to 3/2 + sigma (for an absolute positive sigma) and density 2 with four packed reciprocal points (plus necessary period and rank lower bounds for periodic exceptions at density at most 2), and exclude the triangular-product, density-64/7, and density-64/5 candidate grids to complete quarter-integral rigidity. Parts of the proof are computer-assisted: finitely many exact integer and rational checks are specified in full in Parts VIII, XII, XIII, XVIII–XXI, XXV, and XXVII. The unrestricted comparison and unit-gap classification remain open.

## Lean 4 verification

- **Lean 4 source:** https://github.com/david44hello/paper_d4_arithmetic_spectra_and_finer_grids/tree/main/lean
- **Scope (partial formalization of version 1):** Version 1 of the paper has 28 parts (Parts I–XXVIII). The `lean/` folder assembles 7 independently verified Lean 4 subprojects covering Parts II, III, IV, XIII, XIV, XXII, and XXIII (36 compared declarations in total: 7 unconditional and 29 conditional on explicit typed hypotheses), with no custom axioms declared. Parts I, V–XII, XV–XXI, and XXIV–XXVIII (21 of the 28 parts) are not formalized in this folder. Within Parts II, III, IV, XIV, XXII, and XXIII, no proof step of those parts and no external computer checks are assumed. Within Part XIII (`lean/part13_density32_all_orders/`), the 5 compared declarations assume 3 external computer checks (`Section2LineCheck`, `Section4SmallDirCheck`, and `Section5FinalCheck`, documented in `lean/part13_density32_all_orders/SEARCHES.md`) as explicit typed hypotheses. Across the seven parts, cited companion results are passed as explicit typed theorem hypotheses.
- **Independent verification:** Checked by Lean 4 (`v4.37.1`), `nanoda`, and `lake comparator` across all seven subprojects.
- **Guide and statement map:** See [`lean/README.md`](lean/README.md) and each subproject's `README.md`, `WHAT_TO_READ.md`, and `CLAIM_MAP.tsv`, and [the Lean proof page](https://mathpreprints.org/u/davegoel/lean/repo/paper_d4_arithmetic_spectra_and_finer_grids/) for proof news.

## Contents

- `paper/d4_arithmetic_spectra_and_finer_grids_v1.pdf`: the paper (v1, 252 pages).
- `paper/d4_arithmetic_spectra_and_finer_grids_v1.tex`: its LaTeX source.
- `lean/`: partial Lean 4 formalization covering 7 of 28 parts of version 1 (Parts II, III, IV, XIII, XIV, XXII, and XXIII; 36 compared declarations).
- `LICENSE` and `NOTICE`: terms and third-party/prior-work notices for the Lean 4 formalization and documentation.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Original Lean 4 formalization (`lean/`) and documentation: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Adapted lattice-counting and audit portions inside `lean/part4_periodic_comparison/` retain the Apache License, Version 2.0, as documented in [`NOTICE`](NOTICE), `lean/part4_periodic_comparison/NOTICE`, and `lean/part4_periodic_comparison/Apache-2.0.txt`; third-party dependencies (Lean 4 and Mathlib) retain their own terms.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_d4_arithmetic_spectra_and_finer_grids/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_d4_arithmetic_spectra_and_finer_grids/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 04:25:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982259** (`2026-12-30 04:33:15 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_d4_arithmetic_spectra_and_finer_grids/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_d4_arithmetic_spectra_and_finer_grids/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (356 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-30 04:42:09 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 04:42 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
