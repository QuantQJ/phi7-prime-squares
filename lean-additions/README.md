# Lean additions after v0.1.0-alpha

Twenty-seven further modules, checked with the same Lean 4.35.0 / Mathlib commit as the artifact. All depend only on `propext`, `Classical.choice` and `Quot.sound`; none contains `sorry`.

## `CandidateFinalAssembly.lean` — the final counting step

`powerSaving_of_labels`: if for every large `H` the counted pairs `(x, p)` map to a finite label set of size at most `C * H^(9999/10000) * log H` with fibres of size at most `C * H^(1/40000)`, then `CandidateTarget.CandidatePowerSaving` holds. The two bounds are hypotheses of the theorem; they are what the determinant, resultant and multiplicity steps of the paper are meant to supply.

Imports `CandidateTarget` and `CandidateCone` from `phi7-lean-artifact/`.

## `CandidateIndexSixteenValuation.lean` — valuation core of the index-16 argument

Imports Mathlib only.

- `exists_common_value`: for a point `A i * b i ^ 2 = s + t * r i` over a valued field in which the differences `r i - r j` are valuation units, all but at most one of the six values `v (A i) * v (b i) ^ 2` coincide and are nonzero.
- `sixteen_dvd_index`: if the values `u i` of the `A i` lie in a subgroup `S` of a commutative group, all but one of the `u i * β i ^ 2` agree, and the `u i` are affinely independent modulo squares of `S`, then `16 ∣ S.index`.
- `sixteen_dvd_index_of_point`: the two combined, for a valuation and a subgroup of its value group.
- `model_independent`: the independence hypothesis holds in `ℤ^5` with the values `e_1, …, e_5, 0`, the value group of the iterated Laurent series field used in the paper.

This is the step `16 ∣ [Γ_E : Γ_L]` in the proof of the index proposition, proved without Smith normal form.

## `CandidateIndexSixteenDegree.lean` — from value groups to field degree

Imports `CandidateIndexSixteenValuation`.

- `linearIndependent_of_distinct_cosets`: elements of a valued extension field whose values lie in distinct cosets of the values of the base field are linearly independent over the base field.
- `sixteen_le_finrank`: a finite extension `E / L` with a valuation on `E`, such that the values of `A 1, …, A 6 ∈ L` are affinely independent modulo squares of values of `L` and the `r i - r j` are valuation units, which contains a point `A i * b i ^ 2 = s + t * r i`, has degree at least 16.

This replaces the paper's appeal to the degree formula for complete discretely valued fields: only the inequality `[Γ_E : Γ_L] ≤ [E : L]` is used, with no completeness or defect hypothesis.

## `CandidateIndexSixteenExtension.lean` — extending the valuation

Imports `CandidateIndexSixteenDegree`.

- `exists_valuationSubring_extension`: a valuation on a field extends to any extension field, with the same integers below (Chevalley, from Mathlib's domination theorem for local subrings).
- `sixteen_le_finrank_of_valuation`: the degree bound with all hypotheses stated on the base field.

## `CandidateGenericValuation.lean` — the generic alpha field

Imports `CandidateIndexSixteenExtension`.

- `lexVal`: the valuation on `k[A_0, …, A_4]` given by the lexicographic leading exponent, with values in `ℤ^5`; `genericVal` is its extension to the fraction field `GenericField k`.
- `genericVal_independent`: the values of `A_0, …, A_4, 1` are affinely independent modulo squares of the value group.
- `sixteen_le_finrank_generic`: for any field `k`, any six distinct `r i ∈ k`, and any finite extension `E` of `k(A_0, …, A_4)`: if `E` contains `b`, `s`, `t` with `(s, t) ≠ (0, 0)` and `A_i * b_i ^ 2 = s + t * r_i` for all six `i` (with `A_5 = 1`), then `[E : k(A_0, …, A_4)] ≥ 16`.

This is the lower bound in the index proposition, in the form used by the two-hyperplane corollary: every point of the generic curve has degree at least 16. It uses the polynomial-ring valuation directly, so no iterated Laurent series field, completeness or defect argument is needed. The theorem gives `≥ 16`; divisibility of the degree by 16 is not proved and is not used by the corollary.

## `CandidateLexValuation.lean`, `CandidateTwoHyperplanes.lean` — the two-hyperplane statement

- `CandidateLexValuation`: the leading-exponent valuation on `k(A_0, …, A_{n-1})` for any `n`; `val_sq_eq_prod` (the values of the variables are independent modulo squares).
- `exists_index_no_relation`: at a point `b` of the curve there is an index `i₀` such that every linear relation `∑ c_i b_i = 0` over the base field has `c_{i₀} ≠ 0` or `c = 0`.
- `generic_no_common_point`: let `F = k(A_0, …, A_5)` and `r_0, …, r_5 ∈ k` distinct. In any extension field of `F`, a nonzero solution of `A_i * b_i ^ 2 = s + t * r_i` satisfies no two linearly independent linear relations with coefficients in `F`.

This is the two-hyperplane corollary. It is proved directly from the valuation, without the upper bound 16 for hyperplane sections and without any finiteness assumption on the extension.

## `CandidateNormMatrix.lean`, `CandidateNormBezout.lean`, `CandidateUniformGeneration.lean` — a generation degree that does not depend on the auxiliary forms

- `mulMat4`: the 16 × 16 matrix of multiplication by `γ + ∑ g_i b_i` on the monomials `∏ b_i^{e_i}` (`e_i ∈ {0, 1}`) of an algebra with `b_i^2 = c_i`, `i < 4`. `det_mulMat4_eq_zero_of_relation`: if `γ + ∑ g_i b_i = 0` then the determinant (the norm) is zero. `exists_sign_of_det_eq_zero`: over a field with `c_i = β_i^2`, a vanishing norm gives `γ + ∑ ± g_i β_i = 0` for some signs.
- `pow_eq_zero_of_norms`: in an algebra with `b_i^2 = p_i x^2 + q_i y^2` and finitely many linear relations whose norms (polynomials of degree at most 32 in `x / y`) have no common root, `y^47 = 0`. The exponent comes from a Bézout identity with cofactors of degree at most 31.
- `no_common_root`: for 17 members `h_1 + λ h_2` of a pencil of linear forms, a common root of the 17 norms gives, by pigeonhole on the 16 sign patterns, one point lying on two members, hence on `h_1` and `h_2`.
- `monomial_mem_of_degree`: over an infinite field, if four quadrics `X_i^2 - p_i X_4^2 - q_i X_5^2` and two linear forms have no common zero other than the origin over the algebraic closure, every monomial of degree at least 559 lies in the ideal they generate (each `X_j^94` does). The number 559 does not depend on `p`, `q` or the linear forms.

## `CandidateEliminantNonvanishing.lean`, `CandidateGenericEliminant.lean`, `CandidateEliminantPolynomial.lean` — the eliminant is nonzero, in a fixed degree

- `eliminant_ne_zero_of_degree`: if homogeneous forms over a field generate every monomial of degree `D`, some choice of rows `monomial * form` of degree `D` has nonzero coefficient determinant. (`exists_eliminant_ne_zero` is the earlier version with a non-explicit `D`.)
- `generic_monomial_mem`: the four quadrics of the generic curve and any two independent linear forms over `k(A_0, …, A_5)` generate every monomial of degree `genDegree = 559`.
- `generic_eliminant_ne_zero`: the nonzero determinant, in degree `genDegree`.
- `exists_generic_eliminant`: with `P = k[A_0, …, A_5]` and linear forms whose coefficients in `P` are homogeneous of degree `e`, there are rows of degree `genDegree` such that the determinant `R ∈ P` is nonzero, is homogeneous of degree `∑` over rows of (1 for a quadric row, `e` for a linear row), and maps to zero under every ring homomorphism from `P` to a field at which the six specialized forms have a common zero other than the origin.
- `sum_rowDeg_le`: that degree is at most `max 1 e` times the number of rows.

So the resultant step is machine-checked with a degree bound that is the same for all auxiliary pairs: the degree of `R` is at most `max 1 e * M`, where `M` is the number of monomials of degree 559 in six variables (`Fintype.card (Cols genDegree) = 467189912112`, proved in `CandidateEliminantDegreeNumber`). The bound is far from the manuscript's 640 and no attempt was made to reduce it; the counting step uses only that it is fixed.

## `CandidateRationalEliminant.lean` — the manuscript's coordinates

- `sub`, `eval_sub`, `sub_isHomogeneous`: linear substitutions of the variables.
- `descend`: a nonzero form over `k` yields a nonzero rational form of the same degree vanishing at the same rational points.
- `exists_minor_ne_zero`: rows independent over the fraction field have a nonzero `2 × 2` minor (this matches the conclusion of `CandidateAuxiliaries.independent_auxiliaries`).
- `exists_rational_eliminant`: let `k ⊇ ℚ` contain six distinct `r_i`, and let `c`, `d` be rows of rational polynomials, homogeneous of degree `e` in the six alpha coordinates, with a nonzero `2 × 2` minor. Then there are `N ≤ max 1 e * Fintype.card (Cols genDegree)` and a nonzero `R ∈ ℚ[α_0, …, α_5]`, homogeneous of degree `N`, such that `R(a) = 0` for all rational `a`, `β ≠ 0` with `(∑ a_j r_i^j) (∑ β_j r_i^j)^2 = s + t r_i` for some `s, t ∈ k` and all `i`, `∑ c_j(a) β_j = 0` and `∑ d_j(a) β_j = 0`.

The passage between the alpha coordinates and the conjugates `A_i` is the Vandermonde change of variables; the passage from `k` to `ℚ` is `descend`. Both preserve the degree, so the bound on `N` depends only on `e`.

## `CandidateConjugateEquations.lean` — from `α β² = x - ζ` to the six conjugate equations

Let `ζ` be a primitive seventh root of unity in a field `K` of characteristic zero and `r_i = ζ^(i+1)`, `i < 6`.

- `conjugate_equations`: if `a`, `β` are rational coordinate vectors and `x` is rational with `(∑ a_j ζ^j) (∑ β_j ζ^j)^2 = x - ζ`, then `(∑ a_j r_i^j) (∑ β_j r_i^j)^2 = x - r_i` for all six `i`. (The polynomial identity holds modulo the minimal polynomial of `ζ`, which is the seventh cyclotomic polynomial, and each `r_i` is a root of it.)
- `exists_cyclotomic_eliminant`: `exists_rational_eliminant` with the curve hypothesis replaced by the single equation `α β² = x - ζ` in `K`, with the same degree bound.

## Counting: integer cones, boxes and the height exponent

- `CandidateIntegerConeCount.real_cone_count`: a finite set of integer six-vectors on which a nonzero homogeneous rational polynomial of degree `d` vanishes, with nonzero first coordinate of absolute value at most `N` and the other five coordinates within `R` of centres depending on the first, has at most `(2N+1) * d * (⌈2R⌉+2)^4` elements. Uses `CandidateHomogeneous`, `CandidateGrid` and `CandidateHomogeneousGrid` from `phi7-lean-artifact/`.
- `CandidatePermutedConeCount.permuted_cone_count`: the same with any coordinate as the radial one.
- `CandidateBoxAssignment`: the floor-based assignment of normalized five-dimensional directions to `(2M+1)^5` integer labels.
- `CandidateBoxConeCount.box_cone_count`: the sum over boxes; each box may have its own polynomial, coordinate order and centres, with one degree bound `D` for all boxes.
- `CandidateBoxEliminantCount.box_count_cyclotomic`: the box count with the eliminants supplied by `exists_cyclotomic_eliminant`. Its inputs are, for each box, two auxiliary rows of rational polynomials homogeneous of degree `e` with a nonzero `2 × 2` minor, and for each integer alpha vector a rational `β ≠ 0` with `α β² = t - ζ` satisfying the two auxiliary relations of its box. The conclusion is `|A| ≤ (2M+1)^5 * (2N+1) * degreeBound e * (⌈2R⌉+2)^4` with `degreeBound e = max 1 e * Fintype.card (Cols genDegree)`.
- `CandidateRoundedBoxCount`: the rounded count at the manuscript's scales is at most `20250000 * D * C^5 * H^(9999/10000)`. Imports `CandidateCone` from `phi7-lean-artifact/`.
- `CandidateCyclotomicHeightCount.cyclotomic_count_at_height`: the two combined, `|A| ≤ 20250000 * degreeBound e * C^5 * H^(9999/10000)`, from the cyclotomic identity, the auxiliary rows and explicit radial and cone bounds.
- `CandidateEliminantDegreeNumber`: `Fintype.card (Cols genDegree) = 467189912112` and `degreeBound 19 = 8876608330128`.

## `CandidateArithmeticSize.lean` — size and integrality of the arithmetic coordinates

Imports `CandidatePrimeSquareChartReduction` from `phi7-lean-artifact/` and `CandidateMinorVanishing`.

- `coords_integer`: the power-basis coordinates of an element of the ring of integers of `K` are integers.
- `alpha_coords_le`: if `β ^ 2 * α = x - ζ` and the coordinates of `β` are at most `B`, then `Norm(β) ^ 2 * |α_i| ≤ S1 * B ^ 10 * (|x| + 1)` (adjugate of the multiplication matrix; no embeddings).
- `exists_arithmetic_point`: there are constants `C`, `S` such that for `H ≥ 1`, a prime `p ≠ 7`, `H < x ≤ 2H`, `p ≥ H ^ (249999 / 100000)` and `p ^ 2 ∣ Φ₇(x)` there are integer vectors `a`, `b`, a chart `j` and a chart point `z` with `x - ζ = (Σ a_i ζ^i) (Σ b_i ζ^i) ^ 2`, `|Norm(Σ b_i ζ^i)| = p`, `b_j ≠ 0`, `a ≠ 0`, `z_0 = 1 / x`, the reset point in `normRegion j (C ^ 6)⁻¹`, the chart matrix equation, the beta ratio identities, and `|a_k| ^ 19 * |b_j| ≤ S * H ^ (3807715527 / 5000 / 212520)` for every `k`.
- `arithmetic_box_rows`: `box_rows` restated for chart points `z` lying in the weighted box around a centre `c`; its hypotheses on each point are the conclusions of `exists_arithmetic_point`.

## `CandidateMinorVanishing.lean` — the large minors vanish on a weighted box

Imports `CandidateCyclotomicArithmeticDeterminant`, `CandidateCoefficientDenominators`, `CandidateDenominator` from `phi7-lean-artifact/` and `CandidateBoxAuxiliaries`.

- `det_eq_zero_of_bounds`: an upper bound `U` for a rational determinant and a bound `B` for its integer row denominators with `U * B ^ n < 1` force the determinant to vanish.
- `abs_det_sum_le`: a determinant whose entries are sums over `L` is bounded by `|L| ^ n` times a uniform bound for the determinants of the single-term selections.
- `minors_vanish`: for all sufficiently large `H`, uniformly in the chart `j`, the leading coordinate `k`, the admissible centre and the family of integer points in one weighted box, every `212520 × 212520` minor of the normalized evaluation matrix is zero. Hypotheses on the points: the chart equations of `arithmetic_normalized_det_bound_all_charts`, and the size bound `|a_k| ^ 19 * |b_j| ≤ S * H ^ (3807715527 / 5000 / 212520)`.
- `box_rows`: under the same hypotheses the box has two rational auxiliary rows of degree 19 with a nonzero `2 × 2` minor, the row hypotheses of `box_count_cyclotomic`.

## `CandidateBoxAuxiliaries.lean` — from vanishing minors to the auxiliary rows

Imports `CandidateProjectiveAuxiliaries` and `CandidateDenominator` from `phi7-lean-artifact/` and `CandidateRationalEliminant`.

- `det_eq_zero_of_abs_lt`: a rational determinant whose rows are cleared to integers by `d i` and whose absolute value is less than `1 / |∏ d i|` is zero.
- `chart_minor_ne_zero`: rows of degree-19 forms independent over the chart field have a `2 × 2` minor that is a nonzero polynomial.
- `box_auxiliary_rows`: if every `212520 × 212520` minor of the normalized evaluation matrix of a family of points vanishes, there are two rows of rational forms, homogeneous of degree 19, with a nonzero `2 × 2` minor, whose auxiliary relations vanish at every point of the family. These are the row hypotheses of `box_count_cyclotomic`.

## `CandidateEliminationDeterminant.lean` — specialization half of the resultant argument

Imports Mathlib only. The eliminant is taken as a determinant of a Macaulay-type coefficient matrix: rows are monomial multiples of the six forms in degree five, columns are the 252 monomials of degree five in the beta variables.

- `map_det_eq_zero_of_common_zero`: under any specialization of the coefficient ring to a field, if the rows have a common zero at which some column monomial is nonzero, the specialized determinant is zero. Specializations where the auxiliary rows become dependent or zero are included.
- `eval₂_eq_zero_of_mem_span`: rows in the ideal generated by the forms vanish wherever the forms do.
- `det_isHomogeneous`: if row `r` has entries homogeneous of degree `e r` in the alpha variables, the determinant is homogeneous of degree `∑ r, e r`.
- `exists_det_ne_zero_of_span`: if the rows span the column space over a field, some selection of rows has nonzero determinant.

This route gives a nonzero homogeneous eliminant of a fixed degree, at most `252 * 19`, rather than the resultant degree 640 of the paper. The counting step uses only that the degree is fixed, so the exponent is unchanged and only the implied constant differs.

The nonvanishing is proved in the modules above, in degree 559 in place of five.

## Still outside Lean

- The Evertse–Silverman multiplicity bound (a cited input).
- The construction, from the counted prime-square pairs, of the auxiliary rows and of the direction, radial and cone data assumed by `cyclotomic_count_at_height`.
- The passage from the count of alpha vectors to the two hypotheses of `powerSaving_of_labels`, and the sum over dyadic blocks.

## Compile

With the artifact built (see `phi7-lean-artifact/README.md`), from the Lake project directory:

```sh
LEAN_PATH=/path/to/phi7-lean-artifact/.candidate-build:$(lake env printenv LEAN_PATH) lean CandidateFinalAssembly.lean
lake env lean CandidateIndexSixteenValuation.lean
lake env lean CandidateEliminationDeterminant.lean
# Eliminant chain: NormMatrix -> NormBezout -> UniformGeneration -> GenericEliminant
#   -> EliminantPolynomial -> RationalEliminant -> ConjugateEquations.
# Counting chain (after CandidateHomogeneous, CandidateGrid, CandidateHomogeneousGrid, CandidateCone
# from the artifact): IntegerConeCount -> PermutedConeCount, BoxAssignment -> BoxConeCount
#   -> BoxEliminantCount (also needs ConjugateEquations) -> RoundedBoxCount -> CyclotomicHeightCount.
# The index-16 modules form a chain: Valuation -> Degree -> Extension -> GenericValuation.
# Build each to an .olean (lean -o build/<Name>.olean <Name>.lean) with build/ on LEAN_PATH.
```
