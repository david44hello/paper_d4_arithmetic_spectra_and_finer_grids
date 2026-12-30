# Kernel axiom audit

Lean reported dependencies for 17 distinct declarations in 17 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Periodic.Cell.J_eq_liminf_stepIn` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Periodic.Cell.finite_cubeOcc` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Periodic.Cell.gaussian_ball_limit` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Periodic.Cell.good_frequency_limit` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Periodic.Cell.integrable_bad` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Periodic.Cell.integrable_strain` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Periodic.Cell.mixture_ball_limit` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Periodic.Cell.nthDistance_attained` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Periodic.Cell.proposition` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Periodic.Cell.radius_exists` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Periodic.Cloud.uniform_obstruction` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Periodic.Rectangular.section_two_nonempty` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Periodic.finiteGaussian_convolution` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Periodic.finite_near` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Periodic.theorem1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Periodic.theorem2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Periodic.theorem3` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
