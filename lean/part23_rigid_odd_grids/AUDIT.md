# Kernel axiom audit

Lean reported dependencies for 21 distinct declarations in 21 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `OddGrids.atom_bound` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `OddGrids.averaging` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `OddGrids.box_cauchy` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `OddGrids.broad_of_gap` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `OddGrids.checkerboard_energy` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `OddGrids.checkerboard_example` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `OddGrids.comb_poisson` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `OddGrids.energy_summable` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `OddGrids.equality_pairs` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `OddGrids.five_torsion` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `OddGrids.gap_and_motion` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `OddGrids.kernel_series` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `OddGrids.observed_atom` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `OddGrids.probability_comparison` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `OddGrids.rigid_from_limit` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `OddGrids.rigid_grid` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `OddGrids.spectral_hole` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `OddGrids.spectrum_facts` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `OddGrids.strict_penalty` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `OddGrids.ternary_lifts` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `OddGrids.three_slope_tendsto` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
