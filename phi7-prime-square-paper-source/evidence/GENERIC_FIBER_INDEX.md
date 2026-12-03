# Generic alpha fiber: index sixteen and the two-hyperplane consequence

2026-12-02. This establishes the proposed generic-fiber obstruction by a valuation argument. It does not establish a determinant partition with sufficiently few patches, or a bound for its exceptional specializations. No priority claim is made.

## Statement

Let k be a characteristic-zero field containing the six distinct roots r_1,...,r_6 of Phi_7. Put F=k(A_1,...,A_5), with A_6=1. Let C/F be the curve in P^5 with coordinates b_i defined by

    (A_i b_i^2)_{i=1}^6 belonging to span{(1)_{i=1}^6,(r_i)_{i=1}^6}.

Then every closed point of C has degree divisible by 16, and C has index exactly 16. In particular, any two F-linearly independent linear forms in the b_i have no common zero on C, even over an algebraic closure of F.

The same index conclusion holds over the original nonsplit generic alpha field Q(alpha_0/alpha_5,...,alpha_4/alpha_5). Indeed passing to a splitting field and making the invertible linear embedding-coordinate change identifies its generic projective alpha with the displayed A_i. Divisibility of all closed-point degrees after this extension implies divisibility before it, while a rational hyperplane section supplies a degree-16 zero-cycle before extension.

## Geometry and upper bound

For nonzero A_i, the four quadrics define a smooth geometrically integral curve. Over an algebraic closure, rescale b_i by sqrt(A_i). The resulting map to P^1 is given by b_i^2=s+t r_i. It is a multiquadratic cover of degree 32, ramified with index two over the six distinct zeros of s+t r_i. Independence of the corresponding square classes gives connectedness. Equivalently its function field is obtained by adjoining the five square roots of (x-r_i)/(x-r_6). The six branch points give

    2g-2 = 32*(-2)+6*16 = 32,

so g=17. As a complete intersection of four quadrics in P^5 it has degree 16. A hyperplane section is therefore a degree-16 zero-cycle, proving that the index divides 16.

Smoothness can also be checked without cover terminology: no point can have two zero b_i, since that would force s=t=0 and hence every b_i=0. At a point with at most one zero coordinate, the Jacobian of the four independent linear constraints on A_i b_i^2 has rank four.

## Valuation lower bound

Extend the constants to an algebraic closure and embed F into

    L = algebraic_closure(k)((t_1))...((t_5)),    A_i -> t_i.

Equip L with the composite rank-five valuation, with value group Gamma_L isomorphic to Z^5. The five v(t_i) are a basis e_i, and v(A_6)=0. Every nonzero constant has valuation zero, including each r_i-r_j.

Let E/L be any finite extension and suppose C(E) is nonempty. Use the extended composite valuation, with value group Gamma_E. At a representative of the projective point, write A_i b_i^2=s+t r_i. If t=0, all six right-hand sides have the same valuation. If t is nonzero, write them as t*(r_i-x), where x=-s/t. The ultrametric inequality and v(r_i-r_j)=0 imply that at least five of the six r_i-x have a common valuation: if v(x)<0 all six have valuation v(x); otherwise at most one can have positive valuation, and the others have valuation zero. An identically zero r_i-x is simply the one possible exceptional index.

Thus there is a set J of five indices on which the right-hand sides are nonzero and have the same valuation. For i,j in J,

    v(A_i)-v(A_j) = -2*(v(b_i)-v(b_j)) in 2 Gamma_E.

Any five points selected from {e_1,...,e_5,0} are affinely independent modulo 2. Their differences consequently span a four-dimensional subspace of Gamma_L/2 Gamma_L killed by the map to Gamma_E/2 Gamma_E.

For finite-index free abelian groups A subset B of the same rank, if the kernel of A/2A -> B/2B has dimension at least four, then 16 divides [B:A]. To see this, put the inclusion into Smith normal form. Kernel dimension counts the even invariant factors, each of which contributes a factor two to the index. Applying this to the valuation groups proves

    16 divides [Gamma_E:Gamma_L].

Here [Gamma_E:Gamma_L]=[E:L]. One elementary way to justify this standard valuation fact is to peel off the five complete discrete valuations in turn. For a finite extension of a complete discretely valued field of residue characteristic zero, degree is ramification index times residue degree, with no defect. Its residue field is a finite extension of the next iterated Laurent series field. Iterating multiplies the five ramification indices, and the final residue extension has degree one because the constant field is algebraically closed. These five indices multiply to the index of the composite value groups.

It follows that 16 divides [E:L] for every finite E/L with a C-point.

Now let P be any closed point of C/F, with residue field F(P). Since characteristic is zero,

    F(P) tensor_F L = product_j E_j

is a product of finite fields, and each E_j has a C-point. Each degree [E_j:L] is divisible by 16, and their sum is [F(P):F]. Hence every closed-point degree over F is divisible by 16. Combined with the hyperplane section, this proves index exactly 16.

## Two independent linear auxiliary forms

Suppose linear forms L_1,L_2 over F are linearly independent and vanish at a common geometric point of C. Their common zero locus contains a closed point P over F. Each nonzero hyperplane section has degree 16, so the divisibility result forces deg(P)=16 and

    div_C(L_1)=P=div_C(L_2).

The ratio L_1/L_2 is therefore a nowhere-zero regular function on the projective geometrically integral curve, and is in F^*. Consequently L_1-c L_2 vanishes identically on C for some c in F. But C is nondegenerate in P^5: its ideal has no nonzero degree-one element. Thus the forms were proportional, a contradiction.

Applied to two bihomogeneous auxiliary equations linear in beta, whose coefficient rows are rational functions in alpha, this proves that their common-zero locus in X cannot dominate the alpha space if those rows are independent over Q(alpha). Since the relevant projection is projective, its image is a proper closed algebraic subset after taking the appropriate projective closure of the auxiliary equations.

## Necessary cautions before any counting conclusion

* Independence as ambient polynomials does not imply independence over Q(alpha). For example alpha_0*beta_0 and alpha_1*beta_0 are distinct forms but proportional over that field. A nonzero 2-by-2 minor of their beta-coefficient rows is required.
* One auxiliary equation alone does not force a proper alpha projection. Every hyperplane meets every generic curve in a degree-16 divisor.
* The index statement is generic. At special rational alpha, closed points can have smaller degree; it would be invalid to assert index sixteen for every specialized fiber.
* On a rational alpha specialization with nonzero norm, the curve remains smooth, geometrically integral, and degree sixteen. A specialized auxiliary linear form that is nonzero cuts at most sixteen geometric points, but a form whose entire coefficient row specializes to zero imposes no constraint. Those coefficient-vanishing loci require separate treatment.
* A proper alpha projection can support a useful U^5 bound in a six-coordinate alpha box when its defining polynomial has controlled degree, but the number of patches, equation degrees, and exceptional coefficient-vanishing strata must all be accounted for. The index argument itself supplies no saving for their aggregate count.

This validates the proposed generic-fiber index mechanism. It remains an algebraic ingredient rather than an unrestricted power-saving estimate.

Primary-source check for the valuation input: the Stacks Project, [Extensions of discrete valuation rings, Remark 15.113.6](https://stacks.math.columbia.edu/tag/0EXQ), states the degree formula as a sum of ramification-index times residue-degree terms and explains that there is a single term for a complete DVR. This is precisely the formula iterated above; all extensions here are separable because characteristic is zero.
