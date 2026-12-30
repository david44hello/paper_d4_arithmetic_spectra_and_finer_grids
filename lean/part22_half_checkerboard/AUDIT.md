# Kernel axiom audit

Lean reported dependencies for 30 distinct declarations in 30 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `HalfGrid.Admissible.boundary` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.Admissible.center` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.Placement.References.lower` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.Placement.negligible_weighted` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.Placement.to_conclusion` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.box_smoothing` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.checkerboard_eligible` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.checkerboard_energy` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.compact_comparison` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.compact_defect_uniform` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.difference_lemma` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.frames` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.gaussian_optimality` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.half_embed_dist_sq` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.ideal_variation` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.irregular_count_bound` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.mem_range_embed` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.pair_bound` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.periodic_regular` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.polynomial_upper` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.reps_labels` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.roots_card` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.same_cell_bound` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.sample_admissible` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.short_defect` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.site_average` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.small_rates` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.steep_comparison` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.tendsto_listEnergy_embed_of_pos` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `HalfGrid.uniform_gain` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
