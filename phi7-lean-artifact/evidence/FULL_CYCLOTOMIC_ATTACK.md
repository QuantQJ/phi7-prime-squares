# Full cyclotomic extraction: exact lattice obstruction and determinant cost

2026-12-02. No unrestricted power improvement is proved. This report analyzes the full degree-six field, including units and all five coefficient constraints, rather than the quadratic subfield. It identifies precisely what the coefficient minors recover and computes the cost of the first approximate-determinant partition. Neither construction is claimed to be novel.

## Field and balanced factorization

Let K=Q(zeta_7), O=Z[zeta_7], and use the integral basis 1,zeta,...,zeta^5. The absolute discriminant is 7^5. The Minkowski bound is

    (4/pi)^3 (6!/6^6) sqrt(7^5) = 4.1295... <5.

There are no ideals of norm 2, 3 or 4: the residue degrees above 2 and 3 are respectively ord_7(2)=3 and ord_7(3)=6. Every ideal class therefore contains an ideal of norm 1, so the class number is one. The numerical inequality can be checked rationally using pi>3 and sqrt(7)<8/3; no numerical certification of a class group is needed.

If p>7 divides Phi_7(x), then p=1 mod7. Exactly one degree-one prime ideal P above p divides x-zeta: reduction maps zeta to the specified residue x modp. Since p is unramified, the valuation of Phi_7(x) at p equals the valuation of x-zeta at P. Thus p²|Phi_7(x) implies P²|(x-zeta).

Choose a generator beta of P. Its norm is p, positive because K is totally imaginary. The three independent complex absolute values have logarithms whose sum is (log p)/2. Unit logarithms form a full lattice of rank two in the sum-zero plane. Reducing the vector

    (log|sigma_i(beta)| - (log p)/6)_(i=1,2,3)

into one fixed compact fundamental domain gives

    c_K p^(1/6) <= |sigma_i(beta)| <= C_K p^(1/6).

This use of units introduces no growing number of choices. Fix a half-open domain, tie-breaking its boundary and the finite root-of-unity ambiguity, to choose one generator per prime ideal. Alternatively retain the bounded number of choices in a fixed compact domain.

Now define alpha=(x-zeta)/beta² in O. If H<x<=2H and P0<p<=2P0, the fixed embedding-to-coefficient linear isomorphism gives

    |beta_j| << V=P0^(1/6),
    |alpha_j| << U=H/P0^(1/3),      0<=j<=5.

All conjugate absolute values of alpha are also comparable to U, since |x-sigma(zeta)| is comparable to H. The constants depend only on K. In particular the alpha coefficient box contains O((1+U)^6) integer vectors, which is O(H^6/P0²) in the range P0<<H^3. This is the old scalar cofactor scale A, not its sixth root as a counting bound. The beta box has O(P0) vectors. Counting these boxes by volume alone does not count the simultaneous equations.

## All five coefficient constraints and their exact Smith data

Let M be the integer multiplication matrix for beta² in the indicated basis, and L the 5-by-6 matrix obtained by deleting its constant-coefficient row. The equation alpha beta²=x-zeta is exactly

    L alpha = (-1,0,0,0,0)^T,

with x recovered from the constant row. Since N(beta)=p,

    det M = p².

Moreover O/(beta²)=O/P² is isomorphic, as a ring, to Z/p²Z. One proof is to lift the simple root of Phi_7 modulo p by Hensel's lemma; the evaluation homomorphism modulo p² has kernel P². Equivalently Z intersects P² in p²Z and both quotients have order p². Therefore the Smith normal form of M is

    diag(1,1,1,1,1,p²).

The signed maximal-minor vector of L is

    v = adj(M)e_0 = coefficient vector of p²/beta².

It is integral and primitive. Indeed if a rational prime ell divided every coordinate, norm(p²/beta²)=p^10 forces ell=p. But the P-valuation of p²/beta² is zero, so that element is not in pO. This excludes p too. Thus the gcd of the maximal minors of L is one, and L maps Z^6 *onto* Z^5.

Consequently **every beta generating such a prime ideal has an integral solution of all five coefficient constraints**. If alpha_0 is one, all solutions are

    alpha=alpha_0+k v,       x=x_0+k p²,       k in Z.

Under balancing, the coefficient sup norm of v is comparable to p^(5/3), because every conjugate of p²/beta² has that size. The alpha box radius is comparable to H/p^(1/3), so the ratio of the lattice step to the box radius is comparable to p²/H. Once p²>H, there is at most one x in (H,2H] for this beta.

This is a rigorous explanation of the coefficient constraint cost. The minors impose no further exclusion of beta before the height box is imposed. The remaining height test is *exactly* whether the Hensel-lifted root x_0 modulo p² lies in (H,2H]. Counting that event is the original large-prime-square problem. Treating the five equations as independent random restrictions or dividing by a covolume without retaining the boundary/occupation term would assume the required distribution.

For example, summing the pointwise O(1) bound over degree-one prime ideals with norms in (P0,2P0] gives O(P0/log P0). At P0=H^(5/2-delta) this is much larger than H for delta<1. Fixing alpha first leaves O(A) coefficient vectors at A=H^(1+2delta); multiplicity or occupation is still required.

The root agent independently checked the multiplication matrices, Smith forms and primitive minor vectors on four prime-generator examples with `full_cyclotomic_checks.py` (reported PASS). These examples check the implementation and illustrate the proof; the general assertions above follow from the ideal-quotient argument, not from finite testing.

## Cost of a first approximate determinant

The following is a diagnostic of one specific elementary partition, not a theorem excluding more refined determinant methods.

Partition into finitely many charts on which a coefficient beta_j has maximal absolute value and a coefficient alpha_k has maximal absolute value. Put s_i=beta_i/beta_j for the five remaining indices, and t_l=alpha_l/alpha_k for the five remaining indices. On the balanced compact domain, inversion is smooth. From

    alpha=x beta^(-2)-zeta beta^(-2)

one obtains t_l=g_l(s)+O(H^-1), uniformly on each chart, where the g_l are fixed rational smooth functions. The denominator is bounded away from zero on a finite enlargement of each chart: maximality of alpha_k and H large ensure the corresponding coefficient of beta^(-2) is comparable to its largest coefficient.

Partition the five s coordinates into boxes of side 1/M. Use the 36 bilinear monomials s_i t_l with the conventional s_0=t_0=1. On any 36 points, clearing their row denominators bounds the denominator of the normalized determinant by O((UV)^36). For M<=H^(1/3), the five error variables O(H^-1) have weight at least three in units of M^-1. The first 36 Taylor monomials have total weight at least

    0*1 + 1*5 + 2*15 + 3*15 = 80.

Therefore the normalized determinant is O(M^-80), and all these determinants vanish if

    M^80 >> (UV)^36 = H^36/P0^6,
    M <= H^(1/3).

The constants can be fixed in terms of the compact charts. This produces a nonzero bilinear auxiliary relation per occupied box, by the usual integer-determinant argument. It does not yet count its intersections.

At P0=H^(5/2-delta), this elementary choice requires

    M >> H^(21/80+3delta/40),
    number of boxes = O(M^5) with exponent at least 21/16+3delta/8.

The displayed upper restriction M<=H^(1/3) is compatible for 0<delta<17/18, covering every small fixed-power improvement sought here. However, even a hypothetical O(1) point bound in every box would yield a bound larger than H. Thus the first bilinear determinant plus a uniform per-box bound does not cross the barrier. One would need additional control of occupied boxes, substantially different monomial/partition choices, or a sharper global intersection argument. No such input is proved in this report.

## Primary-source comparison

Thomas Reuss, *Power-Free Values of Polynomials*, https://arxiv.org/abs/1307.2802 and https://doi.org/10.1112/blms/bdu116, is a close primary precedent. The downloaded paper is saved as `power_saving_reuss.pdf`, with text `power_saving_reuss.txt`. Lemma 4 factors an integer plus a primitive element into number-field factors; Lemma 5 proves exactly the balanced-unit assertion by a compact unit-logarithm domain. Section 4 applies an approximate determinant to normalized coefficient ratios. Section 5 deletes the constant coordinate, keeps the other d-1 coefficient equations, and appends a *new* bilinear auxiliary equation before doing the intersection count.

Its main power-free theorem concerns exponent d-1; at degree six this is fifth powers, not squares. Its numerical parameter conditions therefore cannot simply be imported into this problem. The unit balancing and coefficient setup are already part of that literature. The determinant weight calculation above adapts only the first elementary auxiliary-relation step, explicitly retaining our square-exponent scales.

**Result:** full cyclotomic extraction and unit balancing are rigorous; the five coefficient equations have surjective coefficient matrix L and reduce exactly to the existing Hensel-root problem at fixed beta. The first 36-monomial partition has too many boxes to furnish o(H) from any uniform O(1) per-box count. No new unrestricted fixed-power estimate or advance toward abc is established.
