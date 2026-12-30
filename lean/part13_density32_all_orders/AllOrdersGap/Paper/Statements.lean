-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Statements
public import AllOrdersGap.Witnesses
public import AllOrdersGap.Sec2LineSoundness
public import AllOrdersGap.Sec4OrderLemma
public import AllOrdersGap.Sec5Theorem1
public import AllOrdersGap.Sec6OnePatch
public import AllOrdersGap.Sec6Theorem2

/-!
# Main theorems (version 1.00)

*A sharp Fourier gap and high-density crystallization on the four-dimensional
checkerboard grid of density 32* (version 1.00, December 28, 2026).

The five conditional results are
1. `order_lemma` — Order Lemma (§1 & §§2–4)
2. `theorem1` — Theorem 1 (§1 & §5)
3. `one_patch` — §6 One patch
4. `recurrent_patches` — §6 Recurrent patches
5. `theorem2` — Theorem 2 (§1 & §6)

Each conclusion is conditional on the companion results and search certificates
in its signature. The projection argument checks the strict vertex product bounds in
the kernel and reduces the unmarked case to the single-mark bound.
-/

@[expose] public section
noncomputable section

namespace AllOrdersGap.Paper

open AllOrdersGap AllOrdersGap.Symmetry AllOrdersGap.Sec2LineSoundness
  AllOrdersGap.Sec4OrderLemma AllOrdersGap.Sec5Theorem1
  AllOrdersGap.Sec6OnePatch AllOrdersGap.Sec6Theorem2

/-- Given the AR cutoff, AV bounds, G minima and §2 and §4 searches, every obstruction order `n`
has at most 3 distinct prime divisors ≥ 5, satisfies `m < 440` (no prime ≥ 5),
`mp < 440`, `mpq < 880`, `mpqr < 1500`, and `128 < n < 9000`. -/
theorem order_lemma
    (hAR2 : AR_OrderGt128)
    (hAVr : AV_RootPhaseExclusions)
    (hAV12 : AV_Rank12AndScalarMean)
    (hAVc : AV_TransverseCompression)
    (hGmin : G_LatticeMinBounds)
    (hSec2 : Section2LineCheck)
    (hSec4 : Section4SmallDirCheck) : OrderLemmaStmt :=
  Sec4OrderLemma.order_lemma hAR2 hAV12 hAVr hGmin hSec4
    (fun _ _ hobs _ hw => transverse_bound_31_250 hAR2 hAVr hAVc hSec2
      (fun _ hw' _ hk => exists_canonical_dir_sym hw' hk) hobs hw)
    (fun _ hw _ hk => exists_canonical_dir_sym hw hk)

/-- Theorem 1 uses AR, AV, G minima and all three searches. Every admissible torsion point `x ∉ U` has
`A(x) < 0`, and every translation-bounded unit-gap counting measure on a translate
of `Λ = D/√8` is a translate of `4P/√8` (isometric to `D₄`), with no period or
spectral-order restriction. -/
theorem theorem1
    (hAR1 : AR_ObstructionOfNonCheckerboard)
    (hAR2 : AR_OrderGt128)
    (hAVr : AV_RootPhaseExclusions)
    (hAV12 : AV_Rank12AndScalarMean)
    (hAVc : AV_TransverseCompression)
    (hGmin : G_LatticeMinBounds)
    (hSec2 : Section2LineCheck)
    (hSec4 : Section4SmallDirCheck)
    (hSec5 : Section5FinalCheck) : Theorem1Stmt :=
  Sec5Theorem1.theorem1 hAR1 hAVr
    (order_lemma hAR2 hAVr hAV12 hAVc hGmin hSec2 hSec4) hSec5

/-- Given the inputs of Theorem 1 and H, there exist `R, δ > 0` such that any
translation-bounded unit-gap counting measure whose sites in one radius-`R` ball
all lie within `δ` of some rigid copy of `Λ` is congruent to `D₄`. -/
theorem one_patch
    (hAR1 : AR_ObstructionOfNonCheckerboard)
    (hAR2 : AR_OrderGt128)
    (hAVr : AV_RootPhaseExclusions)
    (hAV12 : AV_Rank12AndScalarMean)
    (hAVc : AV_TransverseCompression)
    (hGmin : G_LatticeMinBounds)
    (hH : H_OneBallRigidity)
    (hSec2 : Section2LineCheck)
    (hSec4 : Section4SmallDirCheck)
    (hSec5 : Section5FinalCheck) : OnePatchStmt :=
  one_patch_of_theorem1_and_H
    (theorem1 hAR1 hAR2 hAVr hAV12 hAVc hGmin hSec2 hSec4 hSec5) hH

/-- Assume the one-patch inputs and G transfer. At centered density `1/2`, for each fixed
`L > 0`, recurrent `(R + 1, δ)`-patches with centers within `L` of every point give Gaussian
comparison for small positive rates and rigidity at periodic equality. Orientations may vary. -/
theorem recurrent_patches
    (hAR1 : AR_ObstructionOfNonCheckerboard)
    (hAR2 : AR_OrderGt128)
    (hAVr : AV_RootPhaseExclusions)
    (hAV12 : AV_Rank12AndScalarMean)
    (hAVc : AV_TransverseCompression)
    (hGmin : G_LatticeMinBounds)
    (hGred : G_GapReduction)
    (hH : H_OneBallRigidity)
    (hSec2 : Section2LineCheck)
    (hSec4 : Section4SmallDirCheck)
    (hSec5 : Section5FinalCheck) : RecurrentPatchesStmt :=
  recurrent_patches_of_one_patch
    (one_patch hAR1 hAR2 hAVr hAV12 hAVc hGmin hH hSec2 hSec4 hSec5) hGred

/-- Theorem 2 uses the recurrence inputs and the B chart. For small positive rates the Gaussian comparison holds for arbitrary
nonnegative integer occupations of any sufficiently regular deformed density-32 grid
with motions of at most `ε` and final centered density `1/2`, with periodic equality forcing
congruence to `D₄`. -/
theorem theorem2
    (hAR1 : AR_ObstructionOfNonCheckerboard)
    (hAR2 : AR_OrderGt128)
    (hAVr : AV_RootPhaseExclusions)
    (hAV12 : AV_Rank12AndScalarMean)
    (hAVc : AV_TransverseCompression)
    (hGmin : G_LatticeMinBounds)
    (hGred : G_GapReduction)
    (hH : H_OneBallRigidity)
    (hB : B_LocalChart)
    (hSec2 : Section2LineCheck)
    (hSec4 : Section4SmallDirCheck)
    (hSec5 : Section5FinalCheck) : Theorem2Stmt :=
  theorem2_of_recurrent_patches
    (recurrent_patches hAR1 hAR2 hAVr hAV12 hAVc hGmin hGred hH hSec2 hSec4 hSec5) hB

end AllOrdersGap.Paper
