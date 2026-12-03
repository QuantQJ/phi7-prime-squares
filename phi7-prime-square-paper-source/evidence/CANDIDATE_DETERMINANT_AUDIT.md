# Independent audit of the degree-19 determinant and rank step

2026-12-02. This audit supersedes the degree-three-only stopping point in HIGHER_DETERMINANT_ATTACK.md for the determinant construction. It examines CANDIDATE_POWER_PROOF.md, CANDIDATE_INTERSECTION_AUDIT.md and GENERIC_FIBER_INDEX.md. No gap was found in the analytic determinant, uniformity, nullity-to-generic-rank, or prime-block summation steps. This is an internal mathematical audit, not external peer review, a Lean proof, or a priority claim.

## Exact independent enumeration

The newly executed `candidate_det_check.py` uses an integer threshold search, independent of an a priori list of selected jets. Five s variables have scaled weight 3331 and epsilon has scaled weight 20000. For a scaled threshold T, the exact number of Taylor monomials of weight at most T is

    sum_(l=0)^floor(T/20000)
        binom(floor((T-20000l)/3331)+5,5).

For R=212520, the least sufficient threshold is T=86606. Exactly 194376 jets have smaller weight, and 18144 of the 27405 pure-s monomials of degree 26 complete the list. Summing by exact rational arithmetic gives

    W=3816946891/5000,
    R(19u+v)=3807715527/5000,
    W−R(19u+v)=2307841/1250>0.

The script also checks C=42504, N=255024, nullity at least 42505, and the final cone-count exponents. It saves `candidate_det_check.json`. No 212520-square matrix was materialized; none is needed to establish these exact weight sums.

## Uniform analytic charts

Balancing puts the normalized beta directions in a fixed compact subset away from norm zero. A maximal beta coordinate is nonzero and, after division by it, the beta coordinates stay uniformly bounded. Inversion and squaring in the fixed field are rational analytic functions on a neighborhood of that compact set.

At an actual point, a maximal alpha coordinate is comparable to the alpha coefficient norm. Since alpha is proportional to beta^(-2)(1−epsilon*zeta), with epsilon=1/x=O(H^-1), the corresponding coordinate of beta^(-2) is bounded away from zero after the fixed normalizations, for sufficiently large H. Consequently division by that coordinate is analytic on a fixed neighborhood of (s,0). This remains true uniformly over a finite refinement into charts. The chart selected by an actual maximal coefficient need not itself be open: enlarge it slightly inside the region where that denominator stays separated from zero. Compactness gives finitely many such enlargements and uniform derivative bounds.

This justifies expanding the normalized alpha ratios at epsilon=0, not merely at the actual epsilon. In a beta box the five increments of s are O(H^-w), and epsilon is O(H^-1). Although the 255024 normalized monomial functions have very high aggregate complexity, they are a *fixed finite family* of rational analytic functions. Their derivative bounds and all resulting determinant constants depend on the fixed degree 19 and charts, never on the points, box, H, prime block, or later auxiliary-polynomial coefficients.

## Why every R-minor has the stated bound

Select any R of the fixed normalized monomial functions and any R rows. Expand each function in the six local Taylor variables. By multilinearity, a term using a repeated Taylor monomial has determinant zero: its associated evaluation columns coincide. Every surviving term therefore uses R distinct Taylor monomials, whose total weight is at least W, the sum of the R globally cheapest weights. This proves

    |det| << H^(-W).

The infinite Taylor expansion causes no loss in the exponent. On a fixed smaller analytic neighborhood, Cauchy bounds give an absolutely summable expansion when the scaled coordinate radii are sufficiently small. Factor H^(-W) out of every surviving term and dominate the remaining series at one sufficiently large fixed H0. Its sum is a fixed constant. Alternatively one can truncate far beyond W and bound the analytic remainder. No condition that R be small or grow slowly is needed: R is an enormous but fixed integer.

Each normalized column equals an integral monomial alpha^I beta_i divided by alpha_k^19 beta_j, where k and j are the chart's maximal coordinates. Multiplication of each row by this one denominator makes every entry integral. Each denominator has absolute value O(U^19 V). Thus any nonzero R-minor has absolute value at least c^R(U^19 V)^(-R) for a fixed positive c. The strict positive exponent margin defeats all fixed constants for H sufficiently large. Every R-minor vanishes.

Arbitrary choices of R columns cause no issue: there are finitely many, and the same compact analytic bound can be taken over the entire column family. If a box has fewer than R points, its rank is automatically at most R−1, so the conclusion and subsequent nullity bound remain valid. There is no hidden minimum-occupancy assumption.

## Rational kernel and generic coefficient rank

The evaluation matrix has rational entries. Its rank bound gives a Q-vector space W of auxiliary coefficient vectors, of dimension at least N−R+1=42505. Every coordinate is a homogeneous polynomial of degree 19 in six alpha variables; that polynomial space has dimension C=42504.

If the span of W over Q(alpha_0,...,alpha_5) had dimension at most one, choose a coordinate nonzero on its generic line. Projection onto that coordinate would be injective on W: a vector on a one-dimensional generic line whose chosen coordinate is zero must itself be zero. This is an injective Q-linear map into a C-dimensional polynomial space, a contradiction. Hence two actual rational kernel vectors have independent beta coefficient rows over the generic alpha field.

The same conclusion holds over the projective alpha function field. Dehomogenizing on alpha_k!=0 divides both rows by alpha_k^19. A nonzero homogeneous 2-by-2 minor cannot become identically zero under this dehomogenization. Radial scaling introduces no new relation.

This argument establishes the needed stronger independence, not merely two different ambient polynomials. It is therefore unaffected by the possibility that many auxiliary relations are polynomial multiples of one lower-degree relation.

## Prime-block uniformity and final summation

At P0=H^(5/2−1/100000), the exact exponents are

    u=16667/100000,
    v=249999/600000,
    19u+v=716679/200000.

For a larger scale P0, log_H(U^19 V)=19−(37/6)log_H(P0) decreases. The same R and box exponent w therefore work throughout the entire requested prime tail. Dyadic endpoints and fixed factors in U,V only affect constants already absorbed by the strict determinant margin. Since actual solutions have p<<H^3, U is bounded below by a fixed positive constant. Consequently the integer radial-coordinate bound O(U) is valid with a fixed adjusted constant even in the last blocks.

Given the nonzero homogeneous resultant of degree 640 established in the intersection audit, the per-box count U(1+U/M)^4 is uniform in polynomial coefficient heights. The two regimes give

    M^5 U(1+U/M)^4 << M U^5       when U>=M,
    M^5 U(1+U/M)^4 << M^5 U<=M^6 when U<M.

The first exponent is at most w+5u=9999/10000, and the second is at most 6w=9993/10000. A uniform fixed-alpha H^eta multiplicity bound and O(log H) dyadic intervals can each use slack 1/40000, giving exponent 19999/20000. The existing bound B_H(d)<<4^omega(d), with d<<H^1.00002, suffices for this multiplicity bound and does not require a new theorem about the box-dependent curves. For fixed alpha,x, the field equation for beta has at most two roots.

## Cross-check of the algebraic dependency

The two-form resultant conclusion depends on the generic-index lemma, not on the analytic determinant alone. I read that proof and found no contradiction in its use here. The full-rank valuation of the five independent alpha ratios forces four independent parity classes to vanish in the extended value group, hence a factor 16 in the extension degree. A common zero of two generic hyperplanes would supply a closed point of degree at least 16 on a degree-16 hyperplane section. Both sections would then be the same divisor, forcing proportional forms on the nondegenerate geometrically integral curve. Thus two independent rows have no common generic-fiber point.

The argument only excludes generic alpha values. The homogeneous resultant vanishes on all exceptional specialized values, and counting those zeros is essential. Nothing here says that the integer count is eventually zero.

## Audit outcome

The requested determinant lemma applies with the stated weights and uniformity, the exact arithmetic passes an independently implemented threshold enumeration, and the nullity bound supplies the generic independence needed downstream. Together with the index and intersection arguments as written, this audit finds no remaining gap in the proposed fixed-power bound. Its status remains an internally checked research argument, with external verification and novelty assessment separate obligations.
