# Actual Phi_7 chart formulas and the compact determinant hypotheses

Date: 2026-12-02.

**Status:** The ordinary chart check below has now been implemented in Lean
using explicit companion-matrix chart polynomials. The formal modules derive
the compact center regions, prove the epsilon-zero transfer, identify homogeneous
ratio columns, and instantiate the determinant bound uniformly over all 36
charts. A further theorem rewrites the bound for arithmetic alpha/beta rows
under explicit multiplication-matrix and coordinate-placement hypotheses.
The current build evidence and exact completed scope are recorded in
`CANDIDATE_STATUS.md` and `candidate_lean_manifest.json`.

The Lean construction uses universal adjugate identities directly. The earlier
exact integer computation in `cyclotomic_chart_certificate.py` remains a
separate certificate for the conjugate-product formulas displayed below.
The later arithmetic extension now identifies the matrix with field multiplication
and norm, and proves factorization and uniform unit balancing directly from the
prime-square divisibility input. See `ARITHMETIC_TO_CHART_REDUCTION.md` and
`candidate_lean_incremental_manifest.json` for that completed extension.

## 1. Exact formulas

Work in the real algebra

    E = R[z]/(Phi_7(z)),    Phi_7(z)=1+z+...+z^6,

with coefficient basis 1,z,...,z^5. For b=sum b_i z^i define

    T(b) = product_{r=2}^6 b(z^r),
    N(b) = product_{r=1}^6 b(z^r),
    U(b) = T(b)^2,             V(b) = -z T(b)^2,
    P(b,epsilon) = U(b)+epsilon V(b).

All products are reduced modulo Phi_7. The quantity N(b) is scalar; it is the
field norm polynomial, extended to real coefficients. We have the identities

    b T(b) = N(b),
    b^2 P(b,epsilon) = N(b)^2 (1-epsilon z).

The exact checker verifies scalarity of N, both coefficients in epsilon of the
second identity, and those identities after each specialization b_j=1. It
writes full polynomial coefficient arrays to
`results/cyclotomic-charts/formulas.json`; its summary records hashes.
There are no random tests or floating-point substitutions in this check.

Fix a maximal nonzero beta coefficient beta_j and put

    b_i=beta_i/beta_j,   b_j=1,   epsilon=1/x.

The five other b_i are the chart variables s. From

    x-z = alpha beta^2

and N(b) nonzero, the identities imply

    alpha = [x/(beta_j^2 N(b)^2)] P(b,epsilon).

Thus whenever alpha_k is nonzero,

    alpha_i/alpha_k = P_i(s,epsilon)/P_k(s,epsilon).

This is an exact identity, not a Taylor approximation.

For any homogeneous degree-19 coefficient polynomial A and any beta coordinate
index l, the normalized evaluation column is exactly

    A(alpha/alpha_k) (beta_l/beta_j)
       = A(P(s,epsilon)) b_l(s) / P_k(s,epsilon)^19.

Therefore the actual common polynomial denominator on chart (j,k) is

    q_(j,k)(s,epsilon)=P_k(s,epsilon)^19,

and the polynomial numerator for column (A,l) is

    Q_(A,l)(s,epsilon)=A(P(s,epsilon)) b_l(s).

This also works for an arbitrary fixed rational homogeneous basis after
extending its coefficients to R; it is not restricted to monomial columns.

## 2. The precise arithmetic input

The height convention is H>0 and H<x<=2H, so 0<epsilon=1/x<1/H.
The arithmetic reduction must supply, with a fixed C>0 independent of the
point and prime block,

    |Norm(beta)|=p,    max_i |beta_i| <= C p^(1/6).

These norm/unit-balancing assertions are now proved in the arithmetic extension,
using the actual number field and Dirichlet-unit results. They are not axioms
and do not follow from the determinant bound.

Maximal-coordinate normalization gives |b_i|<=1 and

    |N(b)|=p/|beta_j|^6 >= C^(-6).

Write eta=C^(-6)>0. For each j the set

    E_j={s in [-1,1]^5 : |N(b_j(s))|>=eta}

is compact. Every normalized arithmetic beta point lies in its corresponding
E_j. The real algebra E is a product of complex fields, not a field, so merely
saying b is a nonzero vector would not justify invertibility: the norm bound
is essential.

## 3. A denominator chosen at epsilon stays nonzero at zero

Use the coefficient sup norm ||a||_inf=max_i |a_i|. Reduction uses z^7=1 and
z^6=-(1+z+...+z^5). Each of the 36 pairs of coefficients contributes at most
one signed term to any chosen output coordinate. Consequently

    ||a b||_inf <= 36 ||a||_inf ||b||_inf.

For b in E_j, ||b||_inf<=1, so ||b^2||_inf<=36. The identity b^2 U=N^2 gives

    eta^2 <= |N|^2 <= 1296 ||U||_inf.

Set m=eta^2/1296>0. Then ||U(s)||_inf>=m everywhere on E_j.
Choose one L>=1 bounding all |V_i(s)| on all six E_j. Such an L exists by
continuity and compactness, or explicitly by summing absolute polynomial
coefficients on the unit cube.

If |epsilon|<=m/(4L), then

    ||P(s,epsilon)-U(s)||_inf<=m/4,
    ||P(s,epsilon)||_inf>=3m/4.

If k is chosen maximal for alpha at this arithmetic point, it is also maximal
for P, since alpha is a nonzero scalar multiple of P. Hence

    |P_k(s,epsilon)|>=3m/4,
    |U_k(s)|>=|P_k(s,epsilon)|-|epsilon V_k(s)|>=m/2.

This proves the needed transfer from the arithmetic point to epsilon=0.
It does not assume that a coordinate maximal at epsilon is maximal at zero.

Define the fixed compact center set for each chart (j,k) by

    K_(j,k)={(epsilon=0,s): s in E_j, |U_k(s)|>=m/2}.

Then the actual denominator satisfies

    |q_(j,k)(0,s)|=|U_k(s)|^19 >= (m/2)^19>0

on every center in K_(j,k). Empty charts may simply be ignored.
All constants and sets here are independent of H and of the dyadic prime block.

## 4. Actual boxes and the theorem's quantifiers

Order the six variables as epsilon,s_1,...,s_5, matching the Lean weights
(1,3331/20000,...,3331/20000). Partition the bounded s cube into boxes of side
H^(-3331/20000), separately for each (j,k).

For each occupied box choose the s-coordinate s_0 of one arithmetic point in
that box as the center. For sufficiently large H the preceding argument puts
(0,s_0) in K_(j,k), since epsilon=1/x<1/H. Every point in the same box has

    |s_i-s_(0,i)|<=H^(-3331/20000),   |epsilon|<=H^(-1).

Thus the displacements meet the exact weighted-box hypotheses; there is no
need to assume the geometric midpoint belongs to the compact center set.
The denominator is nonzero at the centers, and the verified compact-neighborhood
lemma supplies nonvanishing uniformly throughout all sufficiently small boxes.

For each of the 36 possible (j,k) charts, take the finite numerator family from
Section 1 and its single denominator q_(j,k). All hypotheses of
`CandidateCompactRationalSelections.rational_det_bound_all_selections`
are now satisfied in ordinary mathematics. It yields one determinant constant
and eventual height threshold for each chart, uniformly over centers, rows,
and selected columns. Taking the maximum threshold and sum of the nonnegative
constants across the finitely many charts gives a common bound for all charts.
Because the balancing constant is fixed, this also has no prime-block dependence.

## 5. Exact completion boundary

Completed here: actual rational formulas, an exact symbolic identity check,
polynomial common denominators for the degree-19 column family, the ordinary
compactness/nonvanishing argument at epsilon=0, and the representative-center
choice satisfying the weighted-box bounds.

The corresponding formal modules now include:

- `CandidateCyclotomicChartFormulas`: explicit matrices and adjugate numerator identities.
- `CandidateCyclotomicChartEvaluation`: independence from epsilon and evaluation at the actual point.
- `CandidateChartUniformSize`, `CandidateChartCenterTransfer`: derived sizes, perturbation bounds, compact sets, and denominator nonvanishing.
- `CandidateHomogeneousRationalColumns`: the exact degree-19 common denominator identity.
- `CandidateCyclotomicChartInstantiation`, `CandidateCyclotomicUniformCharts`: the instantiated estimate, uniform over all 36 charts.
- `CandidateChartArithmeticCoordinates`, `CandidateCyclotomicArithmeticChartBridge`: ratios and maximal coordinates from the matrix equation, including the beta_j^2 scaling of alpha.
- `CandidateCyclotomicArithmeticDeterminant`: the bound on actual normalized coordinate-row expressions under explicit arithmetic coordinate inputs.

The later arithmetic extension completes field/basis and norm identification,
prime-ideal factorization, principality, unit balancing, and normalized
norm-region membership from the prime-square condition. The outstanding
assembly assigns all counted points to representative centers and weighted
boxes and supplies the remaining arithmetic coordinate bounds/integrality
connections. The generic resultant, multiplicity theorem, and final counting
argument are still separate obligations. This is not an abc proof or a complete
formal proof of the candidate Phi_7 counting theorem.

Independent read-only review found no mathematical error in the displayed
identities, normalization, coefficient bounds, compact sets, or representative
centers. It requested explicit inclusion of x>H>0; that condition is now
recorded in Section 2. This internal review is not external validation.
