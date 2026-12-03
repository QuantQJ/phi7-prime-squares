# Candidate formalization: verified components and exact boundary

This development formalizes substantial components of the proposed Phi_7
large-square-divisor argument. It does **not** yet prove the final counting
theorem. No open obligation is replaced by a custom axiom.

## Reproduce and inspect

```sh
cd /Users/qj/abc-order-lab
python3 verify_candidate_lean.py
```

The runner compiles registered modules in dependency order, with two independent
compilers at a time. Use `--jobs 1` to reduce memory use. Compiled modules go in
`.candidate-build`, full compiler/axiom logs in `Candidate*.audit.txt`, and the
full-build manifest in `candidate_lean_manifest.json`. The manifest records
source SHA-256 hashes and audited declaration names. Selected-module runs write
`candidate_lean_partial_manifest.json` and are explicitly marked partial.

The runner rejects errors, warnings, missing/duplicate reports, source changes
during compilation, and axiom dependencies outside `propext`, `Classical.choice`,
and `Quot.sound`. No Python output is admitted as a Lean theorem. Numerical
proofs use kernel-checked `decide`, not `native_decide`.

Environment: Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`;
mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, in
`/Users/qj/kerr-lean-v435`. Alternate paths use `--project` and `--toolchain`.

## Mathematical components

| Component | Files | Content |
|---|---|---|
| Exact research target | CandidateTarget | Defines the finite count for integer heights H and H<x≤2H, proves its membership condition, and identifies the polynomial with Mathlib's Phi_7. CandidatePowerSaving is a proposition, not an asserted theorem. |
| Actual coefficient space | CandidateHomogeneous, CandidateEvaluation | Homogeneous degree-19 polynomials in six variables have dimension 42504; six coefficient rows have dimension 255024. Embedding into the rational-function field is injective. Evaluation on supplied rational/integer points is an actual linear map. |
| Auxiliary relations | CandidateDimension, CandidateMinors, CandidateAuxiliaries | Vanishing large minors forces small rank and two relations independent over the coefficient field. The concrete theorem no longer assumes the coefficient dimension or embedding injectivity. |
| Normalized charts | CandidateNormalization, CandidateChartAuxiliaries | Nonzero normalization preserves the evaluation kernel. Relations from normalized minors vanish on original points. |
| Projective coefficient field | CandidateProjectiveAuxiliaries | On every projective chart, the original-point relations can be chosen independent over the rational-function field in five variables, including when the minor criterion is imposed on normalized evaluations. |
| Uniform rank consequence | CandidateUniformVanishing, CandidateUniformAuxiliaries | One common threshold works for height-dependent families of minors, even when row counts change. Uniform upper/lower estimates remain explicit hypotheses. |
| Exact minimum weight | CandidateArithmetic, CandidateWeightSelection | Inventory plus an extremal theorem for every 212520-element selection of actual distinct exponent vectors: total weight at least 3816946891/5000. |
| Finite Taylor determinants | CandidateTaylorFinite, CandidateTaylorPolynomial, CandidateTaylorMatrix, CandidateWeightedDeterminant | Repeated monomials vanish; Taylor polynomials aggregate equal exponents; evaluation factors through distinct supports; the exact candidate exponent bounds polynomial and partial-sum determinants. |
| Analytic remainder | CandidateAnalyticRemainder | Analyticity at a fixed center yields a remainder bound uniform over the whole shrinking weighted box. The estimate is derived, not assumed. |
| Determinant stability | CandidateDeterminantPerturbation | Uniform entrywise bounds and errors imply a uniform determinant-error bound. |
| Full fixed-center analytic determinant | CandidateLocalAnalyticDeterminant | From actual analytic expansions of the 212520 columns at one fixed center, derives the exact H^(-3816946891/5000) bound uniformly over every allowed row-point selection. No determinant or remainder estimate is assumed. Constants may depend on the center. |
| Arithmetic denominator | CandidateDenominator | Integer row denominators give the nonzero rational determinant lower bound. Actual chart denominators and scale bounds still need instantiation. |
| Fixed rational basis denominator | CandidateCoefficientDenominators | A fixed nonzero integer D clears all coefficient and raw evaluations of the chosen basis at integer points. The normalized denominator is D*r^19*s. No monomial-basis assumption is needed. |
| Rational-function automation | CandidateRationalChartAnalytic | Polynomial combinations of rational coordinates are analytic where the denominator is nonzero; the chart-column closure proof is discharged by fun_prop with the nonzero hypothesis. Actual chart identities remain separate; compact uniformity for rational functions is supplied by the components below. |
| Polynomial translation | CandidatePolynomialTranslation, CandidateFixedSupportEvaluation | Actual translation has polynomial coefficients in the center and a fixed finite support, yielding evaluation factorization and the exact monomial weight bound. |
| Compact rational determinant | CandidateCompactCoefficientDeterminant, CandidateCompactDenominator, CandidateRationalDeterminant, CandidateCompactPolynomialDeterminant, CandidateCompactRationalDeterminant, CandidateCompactRationalSelections | Compactness derives a uniform coefficient bound and a positive denominator bound on shrinking neighborhoods. One constant and eventual threshold control every center and every column selection from a fixed finite family. Actual chart formulas and compact nonvanishing must still be instantiated. |
| Explicit cyclotomic charts | CandidateCyclotomicChartFormulas, CandidateCyclotomicChartEvaluation | Defines all six beta charts via the Phi_7 companion matrix; proves adjugate identities, nonzero numerator vector, and independence from epsilon. |
| Derived admissible centers | CandidateChartUniformSize, CandidateChartCenterTransfer | Compactness derives uniform coordinate size and perturbation bounds; a coordinate maximal after perturbation remains nonzero at its epsilon-zero center. |
| Homogeneous rational columns | CandidateHomogeneousRationalColumns | Identifies degree-19 homogeneous ratio columns with polynomial numerators over one denominator to the nineteenth power. |
| Instantiated all-chart determinant | CandidateCyclotomicChartInstantiation, CandidateCyclotomicUniformCharts | Derives compact center sets from the norm-separated coordinate region and one constant/threshold for all 36 charts. |
| Arithmetic row bridge | CandidateChartArithmeticCoordinates, CandidateCyclotomicArithmeticChartBridge, CandidateCyclotomicArithmeticDeterminant | From the explicit multiplication-matrix equation for beta_j^2 times alpha, derives normalized alpha ratios and the determinant bound directly on normalized alpha/beta rows. The field-to-matrix identification and arithmetic coverage remain inputs. |
| Actual cyclotomic arithmetic reduction | CandidateCyclotomicPowerBasis, CandidateCyclotomicFieldStructure, CandidatePowerBasisMatrix, CandidateRationalChartCoordinates, CandidateCyclotomicFieldReduction, CandidateCyclotomicNormalizedReduction, CandidateCyclotomicArithmeticPoint | Constructs the field and basis, identifies matrices with field multiplication and norm, and derives chart ratios from the field equation. |
| Norm-p integral square factor | CandidateCyclotomicSevenPID, CandidateCyclotomicPrimeIdeal, CandidateCyclotomicSquareDivisibility, CandidateCyclotomicIdealGenerator, CandidateCyclotomicFreyFactorization | Proves principality; constructs a norm-p ideal from a root modulo p; proves square containment and integral square factorization from p² dividing Phi_7(x), p != 7. |
| Uniform arithmetic balancing and chart coverage | CandidateUnitBalancing, CandidateEmbeddingCoefficientBound, CandidateBalancedCoefficients, CandidateCyclotomicBalancedFactorization, CandidateBalancedNormRegion, CandidatePrimeSquareChartReduction | Derives a fixed coefficient bound C p^(1/6), preserves integrality and factorization, and constructs normalized chart data in normRegion j (1/C^6) directly from the prime-square hypothesis. |
| Polynomial zero count | CandidateGrid, CandidateHomogeneousGrid, CandidateHomogeneous | Nonzero homogeneous polynomials retain nonzero slices at nonzero fixed coordinates, with degree at most d. Zero counts are at most card(T)*d*L^4; degree640 is included without assuming slice nonvanishing. |
| Cone/exponent bounds | CandidateCone | Both radial regimes, real-power scale bounds, and logarithm absorption giving exponent 1−1/20000. |
| Elementary multiplicity | CandidateMultiplicityElementary | B^omega(n)≤C_epsilon*n^epsilon uniformly, correct height-exponent conversion, and at most two field roots of beta^2=a. |

The exact-weight convention places the transverse variable in coordinate 0,
with weight 1; the other five have weight 3331/20000. This is the manuscript's
multiset of weights, with coordinates reordered.

All hypotheses remain visible in the Lean statements. In particular the grid
bound needs a nonzero homogeneous polynomial; it does not construct the
candidate's resultant.

## Remaining obligations for the actual counting theorem

1. Supply the remaining arithmetic size/integrality connections for the alpha
   coordinate ranges and instantiate the integer determinant-denominator scale
   bounds. The actual field factorization, norm-p beta, class-number-one/PID,
   and fixed-constant beta unit-balancing inputs are now proved.
2. Assemble the normalized arithmetic points into the representative centers
   and weighted boxes used by the determinant/rank argument, including their
   incidences across charts and prime blocks. The points' norm-region membership,
   exact chart identities, center-transfer theorem, and uniform determinant
   theorem are already proved; the full combinatorial assignment is not.
3. Formalize the generic curve, index16, and the deduction that two independent
   hyperplanes have no common generic-fiber point.
4. Construct the homogeneous resultant, prove it is nonzero of degree640,
   and prove it vanishes at every original point's alpha coordinates, including
   exceptional specializations. Degree arithmetic is not this construction.
5. Formalize Evertse–Silverman or the needed fixed-Phi_7 corollary. Its exact
   source specialization is audited in CANDIDATE_MULTIPLICITY_OBLIGATION.md;
   the external theorem is neither a Lean import nor a custom axiom here.
6. Assemble actual prime-pair counts, integer intervals, box incidences, fiber
   multiplicities, and dyadic summation into CandidateTarget.CandidatePowerSaving.

These are proof obligations, not requests for user decisions. The number of
verified declarations is neither a completion percentage nor a count of new
mathematical discoveries. Novelty and the full abc conjecture remain separate.

## Chart verification and arithmetic boundary

`CYCLOTOMIC_CHART_HYPOTHESES.md` records the ordinary mathematical argument
and maps it to the new Lean modules. The exact Python quotient-ring certificate
is separate evidence; Lean proves the required matrix identities directly.
The final theorem `arithmetic_normalized_det_bound_all_charts` bounds normalized
alpha/beta coordinate rows under explicit multiplication-matrix, norm, and box
placement hypotheses. The new theorem `exists_uniform_prime_square_chart` derives the arithmetic
field, norm, and normalized-region conditions from prime-square divisibility.
The remaining point-to-box/counting assembly is still separate. See
`ARITHMETIC_TO_CHART_REDUCTION.md` and the cumulative incremental manifest.
