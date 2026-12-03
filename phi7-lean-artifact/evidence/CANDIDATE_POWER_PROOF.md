# Candidate fixed-power extension for Phi_7

2026-12-02. **Research manuscript under audit.** This is a proposed ordinary-mathematics argument, not a Lean certificate, externally reviewed theorem, or established novelty claim. Numerical inequalities can be checked separately from the mathematical hypotheses. In particular, this argument does NOT claim the count is eventually zero.

Let F(X)=Phi_7(X), delta=1/100000, and w=3331/20000. The candidate conclusion is

    #{(x,p): H<x<=2H, p prime>H^(5/2-delta), p²|F(x)}
        << H^(1-1/20000).                                  (T)

All constants may depend on the fixed field, fixed degrees and fixed numerical exponents, but not on H, the dyadic prime interval, or auxiliary-polynomial coefficient heights.

## 1. Integral coordinates and scale

In K=Q(zeta_7), O_K=Z[zeta_7], the class number is one. The Minkowski bound is less than five; there are no ideals of norms two, three or four, since the residue degrees over two and three are respectively three and six. A prime p>7 dividing F(x) splits completely, and exactly one prime ideal P over p divides x-zeta. Its valuation equals v_p(F(x)). Hence p²|F(x) permits

    x-zeta = alpha beta²,    alpha,beta in O_K,    N(beta)=p.

Using the fixed rank-two unit lattice, choose beta balanced in all complex embeddings. For a dyadic interval P0<p<=2P0, set

    V=P0^(1/6),    U=H/P0^(1/3).

In the integral basis 1,zeta,...,zeta^5 all beta coefficients are O(V) and all alpha coefficients O(U). Their embedding absolute values are comparable to V and U respectively. Norm(alpha)=F(x)/p² is a positive integer. See FULL_CYCLOTOMIC_ATTACK.md for the unit-domain and ideal arguments.

The largest possible p is at most sqrt(127)H³. Thus U stays bounded below by a fixed positive constant throughout the relevant dyadic intervals. Choosing one balanced generator removes the unit ambiguity; allowing the bounded number of balanced choices would only change constants.

## 2. Exact projective family and its generic fiber

Let X in P5_alpha x P5_beta be defined by setting the coefficients of zeta²,...,zeta^5 in alpha beta² equal to zero. These are four equations of bidegree (1,2). The coefficient of zeta is not set to zero in X; the original affine solutions have that coefficient equal to -1.

Over a splitting field, use embedding coordinates A_i,B_i and the six distinct roots r_i of F. The equations say

    A_i B_i²=s+t r_i,       i=1,...,6.

Over the generic alpha field E=Q(P5_alpha), all A_i are nonzero. The beta fiber C is a smooth geometrically integral curve of degree 16 in P5, with no linear equation. One verification is to view its map to P1_[s:t]: it is a degree-32 multiquadratic cover branched at the six distinct points s+t r_i=0. Independence of the five relevant square classes follows from their valuations at those distinct points. The equations are a smooth intersection of four quadrics. The map to P1 is given by quadratics, so deg O_C(1)=16. Riemann-Hurwitz gives genus 17.

This also proves that the 255024 monomials of alpha degree 19 and beta degree one are independent as functions on X: a linear relation in beta vanishing on the generic nondegenerate fiber has all its alpha coefficient polynomials equal to zero.

## 3. Generic-fiber index lemma

Every closed point of C/E has degree divisible by 16. A degree-16 hyperplane divisor exists, so the index is exactly 16. A detailed valuation proof is in GENERIC_FIBER_INDEX.md. Here is the mechanism needed below.

After a splitting-field extension, normalize A_6=1 and embed the rational function field of the five remaining independent A_i into the iterated Laurent-series field

    L=algebraic_closure(k)((t1))...((t5)),    A_i=t_i.

Its full-rank value group is Z5, with v(A_i)=e_i and v(A_6)=0. At a point over a finite extension L'/L, at least five of s+t r_i have the same valuation: distinct constant roots make cancellation possible at at most one index. Comparing their coordinate equations forces at least four independent classes in Z5/2Z5 to become divisible by two in the extended value group. Thus its index over Z5 is divisible by 16. The iterated complete-DVR degree formula in characteristic zero, with algebraically closed final residue field, gives 16|[L':L]. Base change preserves the total degree of a closed point, proving the claim over E.

It follows that two E-linearly independent linear forms in beta have no common point on C over an algebraic closure of E. Otherwise their intersection contains a closed point of degree at least 16. Each hyperplane divisor has degree 16, so both divisors equal that point. Their ratio is a constant, contradicting independence and nondegeneracy of C.

This is a GENERIC statement. It does not say that two specialized forms have no common point on every specialized fiber.

## 4. Local analytic coordinates

Choose maximal coefficients alpha_k and beta_j, giving finitely many charts. Normalize by them. The five beta ratios s lie in a fixed bounded set. The balanced embedding domain is compact away from norm zero. Writing epsilon=1/x, the exact identity gives

    alpha proportional to beta^(-2)(1-epsilon*zeta).

On each chart the five normalized alpha ratios are analytic rational functions g(s,epsilon), with uniform bounds on a fixed neighborhood, and epsilon=O(H^-1). Denominators remain bounded away from zero by the maximal-coordinate and balancing conditions, after a finite subdivision. There is ONE transverse variable epsilon, not five independent perturbations.

Partition the five s coordinates into boxes of side H^-w. The number of boxes, including the finite charts, is O(H^(5w)). In one box expand about its fixed s center and epsilon=0. The six variable weights are (w,w,w,w,w,1).

## 5. Exact determinant margin and rank

Let C0=binomial(24,5)=42504 and N=6C0=255024. Use all monomials alpha^I beta_j with |I|=19. Their values at an integral solution become integers after multiplying each normalized row by alpha_k^19 beta_j. Thus every nonzero R-by-R normalized minor, with R=5C0=212520, has magnitude at least a constant times

    (U^19 V)^(-R).

The analytic determinant estimate bounds its magnitude by O(H^-W), where W is the sum of the R smallest Taylor weights. A monomial of total s degree j and epsilon degree k has weight jw+k and multiplicity binomial(j+4,4).

The exact sum for w=3331/20000 is

    W = 3816946891/5000.

At the smallest prime scale P0=H^(5/2-delta), put

    u=log_H U=50001/300000,
    v=log_H V=249999/600000.

Then

    19u+v=716679/200000,
    W-R(19u+v)=2307841/1250 >0.                            (D)

For larger P0 the quantity log_H(U^19V)=19-(37/6)log_H P0 decreases. Hence the same strict margin works uniformly on every relevant dyadic interval, with fixed multiplicative chart constants absorbed once H is sufficiently large.

For completeness, the analytic determinant estimate here can be justified directly. Expand each of the finitely many analytic column functions in the six small variables. In the determinant expansion, a term using the same Taylor monomial twice vanishes, because the two associated evaluation columns coincide. Every surviving term therefore uses R distinct monomials, whose total weight is at least W. Uniform analyticity on the compact charts bounds Taylor coefficients exponentially in total degree. For sufficiently large H, the resulting weighted series is absolutely convergent and is bounded by a constant times H^-W. Equivalently, apply the finite Taylor expansion and determinant multilinearity first, then let the truncation order increase; the analytic remainder is bounded uniformly by the same convergent majorant. There are only finitely many choices of R columns. Thus one uniform constant suffices, even though it is enormous. This argument uses no assumption that a typical numerical evaluation matrix has full rank.

All R-by-R minors therefore vanish. The evaluation matrix has rank at most R-1, so its rational kernel has dimension at least

    N-R+1=42505=C0+1.

Each kernel element is a polynomial G=sum_j C_j(alpha)beta_j with homogeneous degree-19 coefficients. If this entire kernel had rank at most one over Q(alpha), projection onto any generically nonzero coefficient would be an injective Q-linear map into the space of degree-19 alpha polynomials, of dimension C0. This is impossible. Thus two kernel elements G1,G2 are independent over Q(alpha).

No contradiction with existence of the original points has been obtained here. The contradiction only excludes the assertion that all the relations are proportional.

## 6. A nonzero resultant covering all exceptional alpha values

Take the homogeneous resultant in the six beta variables of the four exact quadrics defining X and the two auxiliary linear forms G1,G2. By the generic-fiber index lemma, these six forms have no common projective beta zero over the generic alpha field. Their resultant R_box(alpha) is therefore a NONZERO polynomial.

Every original point in this box has a common beta zero, so R_box(alpha)=0. This implication includes coefficient rank drops, auxiliaries that specialize to the zero form, and other exceptional fibers. They must not be discarded.

The resultant is homogeneous in alpha. Its degree is

    4*(2³)*1 + 2*(2⁴)*19 = 640.

This degree is independent of H, the box, and coefficient heights. The resultant can be very large; no algorithmic claim to have expanded it is made. Its existence, nonvanishing and fixed degree are the properties used in counting.

## 7. Counting alpha values in a box

Within a beta-ratio box, the normalized alpha direction lies within O(H^-w) of a fixed direction, since epsilon=O(H^-1). Write M=H^w. On a maximal-alpha-coordinate chart put alpha_k=t, 0<|t|<<U. Each of the other five integer coefficients lies in an interval of length O(U/M), with center depending on t and the box.

For a nonzero homogeneous polynomial R of fixed degree, R(t,X_1,...,X_5) is nonzero for every t!=0. Indeed, homogeneity gives each monomial in the five X variables a unique t power, so specialization cannot cancel its coefficient. An elementary polynomial grid bound therefore gives

    #alpha in the box with R(alpha)=0
       << U(1+U/M)^4.                                    (A)

The bound depends on degree 640, not coefficient heights or interval centers. It covers the entire resultant-zero locus, including every exceptional specialization from Section 6.

## 8. All beta fibers and summing dyadic intervals

For fixed nonzero integral alpha let n=N(alpha)>0. Taking norms gives F(x)=n N(beta)². The classical Evertse-Silverman bound from ROUND3_LITERATURE.md gives O_eta(H^eta) possible x, uniformly for n<<U^6<<H^(1+2delta). For each x, beta²=(x-zeta)/alpha has at most two solutions in K. Thus the same H^eta bound applies to every alpha fiber, including cases where auxiliary coefficient rows vanish. No constant fiber bound or generic-specialization assumption is needed.

There are O(M^5) boxes. If U>=M, (A) gives total alpha incidences O(MU^5), and

    w+5u = 9999/10000.

If U<M, the total is O(M^5 U)<=O(M^6), whose exponent is

    6w=9993/10000.

Thus each dyadic prime interval contributes O_eta(H^(9999/10000+eta)). There are O(log H) intervals up to p<<H³. Taking eta=1/40000 and absorbing log H into H^(1/40000) gives the proposed bound (T).

## What the candidate does and does not establish

The proof requires the exact determinant estimate, the generic index lemma, the resultant argument, and every uniform counting bound above. Finite arithmetic checks do not certify those theorems. Independent agent audits are recorded separately; external review and a priority comparison are still required before presenting this as an original result.

The conclusion, if the full argument is sound, is a power-saving count. It is NOT eventual absence: the nonzero resultant may have integer zeros. The generic fiber can be empty while exceptional specialized fibers contain points. No abc proof or full p>H tail is claimed.

Related files: HIGHER_DETERMINANT_ATTACK.md; GENERIC_FIBER_INDEX.md; CANDIDATE_INTERSECTION_AUDIT.md; CANDIDATE_NOVELTY_CHECK.md; candidate_arithmetic_certificate.py and its JSON output; FULL_CYCLOTOMIC_ATTACK.md; ROUND3_LITERATURE.md. The arithmetic certificate was run with PASS; its scope is explicitly limited to dimensions, weight enumeration and exponent inequalities.

## Attribution and comparison currently checked

Number-field factorization, unit balancing and approximate determinants have close precedents in Reuss, Power-Free Values of Polynomials, https://arxiv.org/abs/1307.2802 . The projective complete-intersection setup is also close to Lemma 5.1 of the September 2026 quartic/power-free manuscript, https://github.com/openai/math/tree/main/preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026 . Those general ingredients are not asserted to originate here.

The fixed-alpha multiplicity bound uses Evertse-Silverman (1986), Theorem 1(b), https://ir.cwi.nl/pub/1788/1788D.pdf . The valuation degree formula used by the generic index proof is recorded in the Stacks Project, https://stacks.math.columbia.edu/tag/0EXQ . Standard homogeneous-resultant vanishing and degree properties are given by Sturmfels, Solving Systems of Polynomial Equations, Theorem 4.4, https://web.math.berkeley.edu/~bernd/cbms.pdf .

CANDIDATE_NOVELTY_CHECK.md records a bounded comparison with an explicit prior large-square-divisor estimate from Browning-Shparlinski (2024), and explains why that inspected estimate does not give a fixed saving below 5/2. This comparison is not a complete literature review or a proof of priority for the candidate.
