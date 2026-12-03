# Audit of the degree-19 two-auxiliary candidate

2026-12-02. This is an independent audit of the proposed intersection/counting chain, not a priority claim or a formal proof certificate. No gap was found in the chain described below, subject to the balanced extraction and analytic determinant framework already established in FULL_CYCLOTOMIC_ATTACK.md and HIGHER_DETERMINANT_ATTACK.md. The generic-index proof was read in full and its relevant steps checked. The determinant exponents were independently recomputed with exact fractions.

## Parameters and exact rank calculation

Set delta=1/100000,

    u=1/6+delta/3=16667/100000,
    v=5/12-delta/6,
    m=3331/20000,
    U=H^u, V=H^v, M=H^m.

Use all monomials of alpha degree 19 and beta degree 1. Their number is

    C=binom(24,5)=42504,
    N=6C=255024.

To obtain more than C independent null vectors it is enough to force rank below R=5C=212520; there is no need to make all N-by-N minors vanish first.

Independent enumeration of the R cheapest six-variable Taylor weights km+l, with multiplicity binom(k+4,4), gives

    S_R=3816946891/5000,
    R(19u+v)=3807715527/5000,
    S_R-R(19u+v)=2307841/1250>0.

Thus every R-by-R minor formed from arbitrary R columns is small enough to vanish after integer row-denominator clearing, for sufficiently large H. The selected column functions are fixed rational analytic functions on finitely many compact charts; their degree and number are fixed as H grows. The enormously large constants in a determinant estimate affect the threshold H_0, not its exponent.

This produces a rational vector space W of auxiliary forms of dimension at least N-R+1=C+1. No exact defining relation has beta degree one. More directly, whether or not that fact is used, W consists of nonzero polynomial coefficient vectors, and the next rank argument ensures the needed stronger independence.

## Rational independence implies generic independence in this dimension

View W as a Q-vector subspace of the six-tuples of homogeneous alpha polynomials of degree 19. Suppose its span over the rational function field Q(alpha) had dimension one. Choose a coordinate j that is nonzero on this generic line. Projection onto that coordinate is injective on W: if a vector on the line has coordinate j zero, its scalar multiple must be zero. The target coordinate space has dimension C over Q. Therefore dim_Q W<=C, a contradiction.

Hence there exist Q_1,Q_2 in W whose beta coefficient rows are independent over Q(alpha). One may choose actual rational elements of W, then clear denominators; no irrational choice is necessary. Their coefficients may depend on H and the box, but this does not affect a statement that holds for every pair of rational coefficient rows independent over Q(alpha).

The homogeneous rows also give independence over the projective generic alpha field. On any chart alpha_j!=0, divide by alpha_j^19; a nonzero homogeneous 2-by-2 minor remains nonzero on that chart. The irrelevant radial variable adds no issue.

## Generic fiber index: points that were checked

GENERIC_FIBER_INDEX.md proves index 16 over the split generic projective alpha field by embedding it into an iterated Laurent series field with five independent valuation parameters. A point forces the differences of five of the six valuation vectors e_1,...,e_5,0 to become even. Their differences have rank four modulo two, so the ramification index is divisible by 16. The complete discrete valuation tower has characteristic-zero residues and final algebraically closed residue field, so its composite ramification index equals the field degree. Base extension of a closed point then gives the asserted divisibility over the original function field.

The following possible issues do not invalidate that argument:

* The embedding-coordinate transformation is invertible after the constant splitting extension. The five ratios A_i/A_6 are algebraically independent coordinates on the projective generic base.
* If the point approaches one branch root, only one right-hand coordinate can have exceptional valuation. Five equal valuations remain, which is exactly sufficient.
* A closed-point field after base extension may split into several fields. Every factor degree is divisible by 16, so their sum is too.
* Proving divisibility after the constant splitting extension suffices before it: the base-changed closed point is a zero-cycle of the same total degree.
* The index assertion is used only generically. No assertion of index 16 for a rational alpha specialization is needed.

A hyperplane section has degree 16. If two independent linear beta forms had a common point on the generic curve, they would have a common closed point of degree at least 16. Both degree-16 effective divisors would consequently equal that point. Their ratio would be constant on the geometrically integral projective curve, contradicting independence because the curve is nondegenerate. Thus the six beta equations (four quadrics, two auxiliary linear forms) have no common projective zero over the algebraic closure of Q(alpha).

## An explicit resultant removes all elimination-uniformity concerns

Let F_1,...,F_4 be the four exact coefficient constraints, of alpha degree one and beta degree two. Define the homogeneous resultant in the SIX beta variables

    R_box(alpha)=Res_beta(F_1,F_2,F_3,F_4,Q_1,Q_2).

This is the usual resultant of six homogeneous forms in six variables, with beta degrees (2,2,2,2,1,1). It is nonzero because the generic system has no common projective zero, as just proved. It vanishes whenever a specialization alpha admits any common projective beta zero. This includes all coefficient-rank drops, the simultaneous coefficient-zero loci, and any other exceptional specializations; there is no saturation deletion of an exceptional alpha locus.

The resultant is multihomogeneous in the coefficient blocks, with degree equal to the product of the other five beta degrees in each block. Therefore its alpha degree is exactly

    4*(2^3)*1 + 2*(2^4)*19 = 32+608 = 640.

It is a nonzero homogeneous polynomial over Q; scale it to integer coefficients if desired. Its coefficient heights can be arbitrary without harming the subsequent grid bound. Its degree, rather than its height, is the only required uniformity. In particular, the required bound is not merely an unspecified effective elimination bound.

The standard resultant properties used here are stated in Bernd Sturmfels, *Solving Systems of Polynomial Equations*, Chapter 4, Theorem 4.4: vanishing is equivalent to a common nonzero solution, and the degree in each coefficient block is the product of the other degrees. [Author's text](https://web.math.berkeley.edu/~bernd/cbms.pdf). The present application is a substitution into this universal resultant, with nonvanishing checked over the generic alpha field.

## Uniform alpha count in each box

The normalized alpha direction differs by O(H^-1) from the smooth limiting function of the five beta-direction coordinates. Hence a beta box of side M^-1 yields alpha directions in a cone of width O(M^-1+H^-1)=O(M^-1). The balanced compact charts give uniform constants. Refining into finitely many alpha-coordinate charts changes no exponent.

Choose a maximal alpha coefficient alpha_j=t!=0. There are O(U) choices for t. Each other coefficient lies in an interval of length O(U/M) centered at t times the cone direction. Since R_box is homogeneous and nonzero, its specialization at alpha_j=t is a nonzero polynomial in the other five variables for every nonzero t. The elementary polynomial grid bound, with degree at most 640, gives

    O((1+U/M)^4)

zeros in those five intervals, uniformly in t, the box center, and all polynomial coefficients. Thus each box has

    O(U(1+U/M)^4)

alpha candidates. No primitivity assumption is needed.

Here u-m=3/25000>0, so U/M tends to infinity and the bound simplifies to O(U^5/M^4). Summing over O(M^5) boxes gives O(M U^5) alpha incidences. Repeated alpha values across boxes may be counted repeatedly: this is an upper bound, so no spacing or unique-box assertion is needed.

The exact total exponent is

    m+5u=9999/10000<1.

## Fixed-alpha solution multiplicity includes every exceptional locus

For an actual integral pair alpha,beta in O_K satisfying alpha beta^2=x-zeta, norms give

    Phi_7(x)=N(alpha)N(beta)^2.

The norm N(alpha) is a positive integer, bounded by a constant times U^6. Let d be its squarefree kernel. Then every such x is counted by the already established B_H(d). The accepted rank/packing bound implies

    B_H(d)<<4^omega(d)<<_epsilon H^epsilon,

uniformly for d<<U^6 (and occupied d satisfy the split-prime condition needed by the established estimate). The dependence on epsilon is harmless since epsilon is chosen once, strictly below the exponent margin.

For fixed alpha and x, beta^2=(x-zeta)/alpha has at most two roots in the field K. Thus each alpha contributes O_epsilon(H^epsilon) actual beta values, whether or not the specialized auxiliary forms have nonzero coefficient rows. No specialized index theorem, finite-fiber assertion, or height estimate for a curve defined by box-dependent auxiliary coefficients is needed here.

Combining gives, for a dyadic prime block at the stated lower scale,

    #solutions <<_epsilon H^(9999/10000+epsilon).

The same argument covers the entire larger-prime tail, not merely the blocks below the old endpoint. For a dyadic scale P=H^beta set U=H/P^(1/3), V=P^(1/6). Then

    19 log_H U+log_H V=19-37 beta/6

is decreasing in beta, so the determinant estimate remains valid for every P above the lower cutoff. Actual solutions have P<<H^3 because P^2<=Phi_7(x)<<H^6. Therefore U is bounded below by a fixed positive constant, which suffices for the O(U) bound on the number of radial integer choices, after adjusting the fixed constants.

Keep the exact summed cone count M^5 U(1+U/M)^4:

* If U>=M, it is O(M U^5)<=O(H^(9999/10000)).
* If U<M, it is O(M^5 U)<=O(M^6)=O(H^(9993/10000)).

The fixed-alpha norm is uniformly O(H^(1+2delta))=O(H^1.00002), so the H^epsilon multiplicity bound is uniform over this entire dyadic range. There are O(log H) blocks. Take epsilon=1/40000 and bound log H by a constant times H^(1/40000). The full tail therefore satisfies

    #{(x,p): H<x<=2H, p>H^(5/2-1/100000), p^2|Phi_7(x)}
        << H^(1-1/20000).

This stronger all-tail consequence does not need to revert to the logarithmic endpoint estimate for the largest primes. It still imports the classical per-twist estimate for fixed-alpha multiplicity.

## Audit conclusion

The questioned intersection step is sound, with the explicit degree-640 resultant giving the required uniform polynomial and covering all exceptional alpha loci. The grid count is uniform without coefficient-height bounds. The generic-index argument is used at the correct generic base, not at specializations. The fixed-alpha bound follows directly from the accepted classical multiplicity estimate and handles arbitrary prime norm automatically by upper bounding with all beta solutions.

The exact determinant arithmetic and the dimension-to-generic-rank implication also check. Thus the displayed candidate closes the intersection/counting obligation if the established balanced-chart analytic determinant lemma is applied to the indicated R-by-R minors. This audit found no remaining gap in that composition; it is an internal ordinary-mathematics verification, not external peer review or a claim of novelty.
