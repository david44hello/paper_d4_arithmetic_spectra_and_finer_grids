# Reading the proof

Integer squared distances and the four-dimensional Gaussian comparison (version 1.00).

Copyright (C) Dave Goel 2026–now. All rights reserved.

## Where to start

Read [IntegralSquaredDist/Defs.lean](IntegralSquaredDist/Defs.lean) and [IntegralSquaredDist/Paper/Statements.lean](IntegralSquaredDist/Paper/Statements.lean) first. Theorem numbers follow version 1.00 of *Integer squared distances and the four-dimensional Gaussian comparison*.

The six compared declarations are:
1. `IntegralSquaredDist.exact_integrality` (Section 2, unconditional);
2. `IntegralSquaredDist.grid_or_many_unit_pairs` (Section 3, given `InputG`);
3. `IntegralSquaredDist.theorem_1_homeomorphism` (Theorem 1, deformed version with bi-Lipschitz homeomorphism `F` and bounded particle shifts, given `InputG`, `InputAH`, `InputAJ`);
4. `IntegralSquaredDist.theorem_1` (Theorem 1, direct-shift specialization `F = id`, given `InputG`, `InputAH`, `InputAJ`);
5. `IntegralSquaredDist.theorem_2_global_integral` (Section 4, global exact-gap rigidity under condition `(1)` everywhere, given `InputG`, `InputAC`);
6. `IntegralSquaredDist.theorem_2` (Theorem 2, one-ball local rigidity test, given `InputG`, `InputAC`, `InputH`).

[RegistryChallenge.lean](RegistryChallenge.lean) is a self-contained comparison file (importing only Mathlib) containing the exact definitions from `Defs.lean` and the six open headline theorem statements. [RegistrySolution.lean](RegistrySolution.lean) imports the proved library `IntegralSquaredDist.Paper.Statements`.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Companion inputs

All five companion results cited in Section 1 of the paper are packaged as explicit `Prop`-valued structures in [IntegralSquaredDist/Defs.lean](IntegralSquaredDist/Defs.lean), with no added axiom declarations and no computer checks. None of the five structures embeds any proof step argued in this paper.

1. **`InputG`** (*Fourier gaps and high-density crystallization for the four-dimensional Gaussian core model*, `G`, Section 6.3):
   - `hermite_dim2`: every full discrete lattice `L` in `ℝ²` of minimum length at least `m > 0` has covolume at least `(√3 / 2) m²`.
   - `hermite_dim3`: every full discrete lattice `L` in `ℝ³` of minimum length at least `m > 0` has covolume at least `(1 / √2) m³`.
   - `hermite_dim4_eq`: every full discrete lattice `L` in `ℝ⁴` of minimum length at least `√2` and covolume at most `2` is an orthogonal copy of `D₄`.
2. **`InputAH`** (*Gaussian optimality at all rates for arbitrary occupations of a deformed dual checkerboard*, `AH`, Theorem 1):
   - `exists_eps`: uniform `ε₀ > 0` such that for any locally finite density-two grid `V ⊆ ℝ⁴` satisfying `NeighborDistBounds v (1 - ε₀) (1 + ε₀)` at every `v ∈ V` and any density-`1/2` configuration `X` satisfying `DisplacedFromGrid X V ε₀`, we have `D4Config.gaussianEnergy a ≤ X.gaussianEnergy a` for all `a > 0`, and periodic equality at any `a > 0` implies `X.IsRigidCopyOfD4`.
3. **`InputAJ`** (*A simultaneous bound on close pairs at every Gaussian rate in four dimensions*, `AJ`, Section 1):
   - `strict_excess_of_close_pairs`: for any density-`1/2` configuration `X` with `lowerPairDensityLe X (110 / 100) > 90 / 100`, we have strict excess `D4Config.gaussianEnergy a < X.gaussianEnergy a` at every `a > 0`.
   - Note on the prose in Section 1 of the paper ("Indeed every such pair has weight at least two"): this refers to the auxiliary step-function pair weight `w(r)` in Section 1 of `AJ` (`w(r) = 2` on `(1, 1.10]` and `w(r) ≥ 4` on `[0, 1]`), where weight threshold `1.8` yields ordered pair-count threshold `1.8 / 2 = 0.90` through distance `1.10`.
4. **`InputAC`** (*Close neighbors and separated balls in the four-dimensional Gaussian problem*, `AC`, Theorem 2):
   - `unit_pair_bound`: for any translation-bounded configuration `X` with the exact unit Fourier gap, `upperPairDensityLe X 1 ≤ 422410 / 1000000`.
5. **`InputH`** (*One regular ball forces global rigidity at a Fourier gap in four dimensions*, `H`, Theorem 2):
   - `one_ball_rigidity`: existential `e₀ > 0` and `r₀ > 0` such that any translation-bounded configuration `X` with the exact unit Fourier gap satisfying `NeighborSqDistErr p e₀` at all occupied sites `p` in some closed ball `Metric.closedBall c r₀` is a rigid copy of `D₄`.

## Definitions, conventions, and witnesses

* **Lattices and rigid copies:** `D4` is `{x ∈ ℤ⁴ : ∑ xᵢ ∈ 2ℤ}` and `P4` is `ℤ⁴ ∪ (ℤ + 1/2)⁴`. Rigid copies (`IsRigidCopy`, `LiesOnRigidCopy`, `IsRigidCopyOfD4`) allow translations and orthogonal transformations (`E4 ≃ₗᵢ[ℝ] E4`), including reflections.
* **Counting configurations and energies:** `CountingConfig` assigns a nonnegative integer multiplicity `mult x : ℕ` to each `x ∈ ℝ⁴` with finite support in every centered open ball. `orderedPairSum`, `orderedPairCountLe`, and `orderedUnitPairCount` count ordered pairs of distinct occurrences (using `m * (m - 1)` for coincident occurrences at the same site). `gaussianEnergy`, `lowerPairDensityLe`, `upperPairDensityLe`, and `lowerUnitPairDensity` take values in `ℝ≥0∞` so divergence to infinity is never replaced by a real default value.
* **Condition `(1)`:** `NearPosIntSqDist x y` asserts `∃ n : ℕ, 1 ≤ n ∧ |‖x - y‖² - n| ≤ 10⁻¹⁰`. `SatisfiesCond1Set Y` imposes this on distinct points of `Y`; `SatisfiesCond1On X S` imposes `X.mult x ≤ 1` for `x ∈ S` (since two coincident occurrences have squared distance `0`, violating `(1)`) together with `NearPosIntSqDist x y` for distinct occupied `x, y ∈ S`.
* **Displacements and periodicity:** `MovedFrom X Y F ε` transports each point `p ∈ Y` to `F p + disp p` with `‖disp p‖ ≤ ε`, counting collisions by exact cardinality. `DisplacedFromGrid X V ε` allows arbitrary nonnegative integer occupations at sites of `V` displaced by at most `ε`. `IsPeriodic X` represents a finite sum of translated full-rank lattice counting measures via a finite list of shifts (allowing multiplicity from repeated or lattice-equivalent shifts).
* **Fourier gap convention:** `HasUnitFourierGap X` pairs every Schwartz function `ψ : SchwartzMap E4 ℂ` with `tsupport ψ ⊆ Metric.ball 0 1` against `X` using Mathlib's cycle-frequency negative-exponent Fourier transform `𝓕`, asserting `∑' x, X.mult x * 𝓕 ψ x = (1/2) * ψ 0`. Absolute summability of this series for every translation-bounded `X` and every Schwartz function is proved internally in [IntegralSquaredDist/Sec4GlobalGap.lean](IntegralSquaredDist/Sec4GlobalGap.lean).
* **Neighbor predicates:** Both `NeighborDistBounds X p lo hi` and `NeighborSqDistErr X p e₀` explicitly require a simple central site (`X.mult p = 1`) together with the lower bound on all other occurrences and at least `25` occurrences (including `p`) in the corresponding closed ball. For `lo > 0` (respectively `0 ≤ e₀ < 2`), these coincide with the paper's 1st and 24th neighbor-distance bounds `lo ≤ d₁(p) ≤ d₂₄(p) ≤ hi` and `2 - e₀ ≤ d₁(p)² ≤ d₂₄(p)² ≤ 2 + e₀`. In the proof of `theorem_2` ([IntegralSquaredDist/Sec4OneBall.lean](IntegralSquaredDist/Sec4OneBall.lean)), the tolerance supplied by `InputH` is reduced via `min e₀ 1` so the small-tolerance regime `0 < e₀' ≤ 1 < 2` always holds.
* **Parameter note on `theorem_1_homeomorphism` and `theorem_2_global_integral`:** In `theorem_1_homeomorphism`, the existential tolerance constructed in the proof satisfies `0 < ε < 1` (so the bi-Lipschitz factor `1 - ε` is strictly positive). In `theorem_2_global_integral`, the hypothesis is global near-integrality `SatisfiesCond1On X Set.univ` (combining Section 2's exact-integrality deduction with Section 4's global rigidity argument).
* **Non-vacuous witnesses:** [IntegralSquaredDist/Witnesses.lean](IntegralSquaredDist/Witnesses.lean) and [IntegralSquaredDist/ExtraWitnesses.lean](IntegralSquaredDist/ExtraWitnesses.lean) prove concrete non-vacuous witnesses for `D4`, `P4`, `D4Config`, `P4Config`, `SatisfiesCond1Set`, `IsRigidCopyOfD4`, `IsTranslationBounded`, `IsPeriodic`, `DisplacedFromGrid`, `MovedFrom`, `NeighborSqDistErr`, and `NeighborDistBounds`.

## How the proofs fit together

* **[BasicGeom.lean](IntegralSquaredDist/BasicGeom.lean):** Four-dimensional coordinate utilities, `D4`/`P4` parity and minimum-norm separation, the block-Hadamard orthogonal isometry identifying `D4 / √2` with `P4`, and ball-volume/density helpers.
* **[Sec2Integrality.lean](IntegralSquaredDist/Sec2Integrality.lean):** Proves `exact_integrality` unconditionally following Section 2 of the paper: translation preserves centered density, polarization bounds `δ = sup ‖2 x · y‖_{ℝ/ℤ} ≤ 3 · 10⁻¹⁰`, a positive `δ` produces `2,000,000` disjoint translates `Y + 5 j u`, any short nonzero difference `‖w‖ ≤ 0.05` confines disjoint radius-`0.49` balls into a periodic strip family of volume fraction `0.11 < π² (0.49)⁴ / 4`, and separation `≥ 0.05` at density `10⁶` contradicts packing volume `10⁶ π² (0.025)⁴ / 2 > 1`.
* **[Sec3Roots.lean](IntegralSquaredDist/Sec3Roots.lean):** Constructs the full generated integral-norm lattice `Λ` of covolume `V ≤ 2`, handles the unit-vector-free case via `InputG.hermite_dim4_eq`, classifies the unit-vector sublattice `T` via positive/simple root decomposition and acyclic Coxeter components into `D₄/√2`, `A₁⁴`, or the 10 path-union table cases, proves `Λ ∩ span T = T` by randomized coordinate rounding, and applies `InputG` to the orthogonal projection off `span T` to establish the covolume lower bound `V ≥ V_*` (equation `(2)`).
* **[Sec3Cliques.lean](IntegralSquaredDist/Sec3Cliques.lean):** Counts ordered unit pairs from translated regular simplices across all 10 table cases (`2m(k - 2/V_*) > 1.25`, equation `(3)`), proving `grid_or_many_unit_pairs`. Extends the clique count to the deformed setting under a `(1 ± ε)` bi-Lipschitz homeomorphism `F` with preimage volume ratio tending to `1` and `≤ ε` shifts, establishes bounded-shift density preservation, invokes `InputAJ` on the 10 clique cases, and verifies density `2` and `[1 - ε₀, 1 + ε₀]` neighbor bounds for `F(P')` to invoke `InputAH`, proving `theorem_1_homeomorphism` and `theorem_1`.
* **[Sec4GlobalGap.lean](IntegralSquaredDist/Sec4GlobalGap.lean):** Proves absolute summability of Schwartz tests against translation-bounded measures, derives `HasDensity (1/2)` from `HasUnitFourierGap` via nonnegative low-pass Schwartz convolution, applies `exact_integrality` and `InputAC` (`0.422410 < 1.25`) to exclude the clique branch and place the configuration on a rigid copy of `P4`, uses dual periodicity and the rounding lemma of `AH` Section 1 to restrict the Fourier support to `P4` with simple atoms, and deduces `theorem_2_global_integral`.
* **[Sec4OneBall.lean](IntegralSquaredDist/Sec4OneBall.lean):** Proves `theorem_2` by contradiction with diverging radii `Rₙ → ∞`: low-pass convolution yields uniform local count bounds, diagonal extraction yields a translation-bounded vague subsequential limit preserving `HasUnitFourierGap` and global condition `(1)`, `theorem_2_global_integral` identifies the limit with a rigid copy of `D₄`, and local convergence on an enlarged ball transfers `NeighborSqDistErr` at tolerance `min e₀ 1` to large-`n` approximants, contradicting non-congruence via `InputH`.

## Verification

This package was checked with Lean `v4.37.1` and Mathlib `v4.37.1`:
- **Lean 4 kernel:** full library build (`IntegralSquaredDist`, `RegistryChallenge`, `RegistrySolution`), `PrintAxioms.lean`, and `./scripts/check.sh` pass with zero `sorry` in proved modules and only Lean's three standard axioms.
- **Comparator (`lake --no-cache comparator`):** confirms all six declarations in `RegistryChallenge.lean` match `RegistrySolution.lean` (`Your solution is okay!`).
- **nanoda (`0.4.31` bundled with Lean `v4.37.1` and `0.4.32` standalone):** independent external kernel checks on the exported `RegistrySolution` proof environment (`57,946` declarations) pass with zero typechecker errors.
