# Lean additions

The endpoint is the theorem `CandidateUnconditional.candidatePowerSaving : CandidateTarget.CandidatePowerSaving`, which has no hypotheses. It applies `CandidateCompletedAssembly.powerSaving_of_fixedAlphaMultiplicity` to `CandidateFixedAlphaUniqueness.fixedAlphaMultiplicity`, a proof of the proposition `CandidateActualPairData.FixedAlphaMultiplicity`. See [the repository proof scope](../PROOF_SCOPE.md).

## Proof chain

| Stage | Main modules |
|---|---|
| Actual integral witnesses and size | `CandidateArithmeticSize`, `CandidateArithmeticRadial`, `CandidateCountingChartPoint`, `CandidateActualPairData` |
| Leading coordinate and exceptional prime | `CandidateLeadingChart` |
| Generic valuation and two hyperplanes | `CandidateLexValuation`, `CandidateIndexSixteen*`, `CandidateGenericValuation`, `CandidateTwoHyperplanes` |
| Uniform eliminant | `CandidateNormMatrix`, `CandidateNormBezout`, `CandidateUniformGeneration`, `CandidateGenericEliminant`, `CandidateEliminantPolynomial`, `CandidateRationalEliminant`, `CandidateConjugateEquations` |
| Minor vanishing and independent rows | `CandidateMinorVanishing`, `CandidateBoxAuxiliaries` |
| Actual occupied boxes and total rows | `CandidateOccupiedBoxes`, `CandidateOccupiedBoxRows`, `CandidateTotalRows` |
| Matching geometric estimates | `CandidateChartConeGeometry`, `CandidateUniformConeGeometry`, `CandidateWeightedArithmeticCone` |
| Integer grid and box count | `CandidateIntegerConeCount`, `CandidatePermutedConeCount`, `CandidateBoxAssignment`, `CandidateBoxConeCount`, `CandidateBoxEliminantCount` |
| Rounded height count | `CandidateRoundedBoxCount`, `CandidateCyclotomicHeightCount`, `CandidateArithmeticBlock` |
| Constructed counting data and assembly | `CandidateConstructBlock`, `CandidateActualPairData`, `CandidateCompletedAssembly` |
| Uniqueness of x for a fixed alpha; fixed-alpha multiplicity | `CandidateFixedAlphaUniqueness` |
| Main theorem | `CandidateUnconditional` |

The uniform generation degree is 559, independent of the auxiliary pair. The alpha degree bound is `max 1 e * Fintype.card (Cols genDegree)`. `CandidateEliminantDegreeNumber` checks that for e = 19 this is 8,876,608,330,128. The code does not use the paper's earlier degree-640 resultant or assume generation in degree five.

`CandidateFinalAssembly.powerSaving_of_labels` remains as an earlier general counting lemma. The completed assembly uses its actual finite-pair setup and count lemma, then sums over the 36 charts directly with the globally derived bounds. It does not assume the old label-count premise or need a logarithmic dyadic factor.

## Reproduction

Run `scripts/verify_release.py` from the repository as documented in the root README. It builds all original and added modules in dependency order. `release-verification.json` records the checked sources and reports. No previous project `.olean` build is needed; a compatible cached Mathlib environment is required.

## Fixed-alpha uniqueness

`CandidateFixedAlphaUniqueness.fixed_alpha_unique`: for natural numbers x₁, x₂ ≥ 2 with (x₁ − x₂)⁶ < (x₁ − 1)³(x₂ − 1)³ and integral α, β₁, β₂ in K with x₁ − ζ = αβ₁² and x₂ − ζ = αβ₂², one has x₁ = x₂. `represents_unique` deduces that, for H ≥ 8, a fixed alpha vector represents at most one pair of `pairs H`, and `fixedAlphaMultiplicity` proves `FixedAlphaMultiplicity` with F = 1 and CF = 1. Complex conjugation on K is Mathlib's `NumberField.IsCMField.complexConj`.

Everything in the endpoint's chain is proved in the imported Lean development; the axiom report of `candidatePowerSaving` is `[propext, Classical.choice, Quot.sound]`.
