# Lean additions — version 0.2.0

The current endpoint is `CandidateCompletedAssembly.powerSaving_of_fixedAlphaMultiplicity`, with exactly the explicit input defined in `CandidateActualPairData.FixedAlphaMultiplicity`. See [the repository proof scope](../PROOF_SCOPE.md) for that hypothesis and its ordinary deduction from Evertse–Silverman.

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
| Constructed counting data and final theorem | `CandidateConstructBlock`, `CandidateActualPairData`, `CandidateCompletedAssembly` |

The uniform generation degree is 559, independent of the auxiliary pair. The alpha degree bound is `max 1 e * Fintype.card (Cols genDegree)`. `CandidateEliminantDegreeNumber` checks that for e = 19 this is 8,876,608,330,128. The code does not use the paper's earlier degree-640 resultant or assume generation in degree five.

`CandidateFinalAssembly.powerSaving_of_labels` remains as an earlier general counting lemma. The completed endpoint uses its actual finite-pair setup and count lemma, then sums over the 36 charts directly with the globally derived bounds. It does not assume the old label-count premise or need a logarithmic dyadic factor.

## Reproduction

Run `scripts/verify_release.py` from the repository as documented in the root README. It builds all original and added modules in dependency order. `release-verification.json` records the checked sources and reports. No previous project `.olean` build is needed; a compatible cached Mathlib environment is required.

## Formal boundary

The fixed-alpha multiplicity corollary, including its specialization from Evertse–Silverman, is external. Everything else named in the current endpoint's chain is proved in the imported Lean development. This is a conditional formal theorem, not a claim that the cited classical theorem has been formalized. The mathematical paper presents that input's ordinary proof and citation. External review and novelty are not certified.
