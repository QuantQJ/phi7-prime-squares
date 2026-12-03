# Bounded primary-source comparison for the candidate square-divisor tail

2026-12-02. This is a targeted literature check, not a priority certification. It does not verify the root agent's whole candidate proof. The generic index argument was independently rechecked and remains valid with the qualifications in GENERIC_FIBER_INDEX.md.

## Exact earlier tail bound located

Browning and Shparlinski, *Square-free values of random polynomials*, Journal of Number Theory 261 (2024), 220–240, [primary author-hosted PDF](https://research-explorer.ista.ac.at/download/15312/18794/2024_JourNumberTheory_Browning.pdf), Lemma 2.5, pp.227–228, prove for the fixed-polynomial square-value count

    Q_f(S,N) = #{(n,r,s): 1<=n<=N, 1<=s<=S, f(n)=s*r^2}
    Q_f(S,N) << (N^(1/2)*S^(1/2)+S)*(H_coefficient*N)^o(1).

Their proof applies Heath-Brown's uniform plane-curve determinant estimate after splitting n into roots modulo s. For a fixed squarefree sextic and p>N^(5/2+epsilon), one has S<<N^(1-2epsilon), so this gives a power-saving tail O(N^(1-epsilon+o(1))) for 0<epsilon<1/2. At p>N^(5/2-delta), S<<N^(1+2delta), and the displayed estimate supplies no saving. Thus it is a precise relevant precedent above the endpoint, but does not establish the candidate below it.

## Reuss, Heath-Brown, and the recent quartic manuscript

Reuss, *Power-free values of polynomials*, [arXiv primary manuscript](https://arxiv.org/abs/1307.2802), [published article](https://doi.org/10.1112/blms/bdu116), treats exponent d-1. The existing local primary text power_saving_reuss.txt has already been audited in FULL_CYCLOTOMIC_ATTACK.md. Number-field factorization, unit balancing, normalized coefficient charts, approximate determinants, and subsequent intersection counting must be credited to this precedent. For degree six its theorem concerns fifth powers. It is not a theorem for prime squares at the proposed cutoff.

Heath-Brown, *Powerfree Values of Polynomials*, [arXiv primary manuscript](https://arxiv.org/abs/1103.2028), establishes the k-free asymptotic for irreducible binomials x^d+c under k>=(5d+3)/9. At degree six this requires integer k>=4, and the polynomial Phi_7 is not a binomial. This theorem does not directly imply the candidate.

OpenAI, *Squarefree values of quartics and power-free values of polynomials*, September 24, 2026, [primary manuscript repository](https://github.com/openai/math/tree/main/preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026), was read in the existing local quartic_density_primary.txt, especially Sections 4–5 and 11. Its stated degree-six case is k=d-2=4. Sections 4–5 contain closely related paired charts, complete-intersection and Hilbert-series calculations, and determinant cuts. These ingredients are explicit prior machinery, even if the present k=2 application differs. The paper's numerical certificates are set up for k=d-2 and cannot be transplanted without checking new inequalities.

For comparison, the original-surface condition displayed in its Section 11.1 is

    eta*(1-k*eta/d) <= 2495/10000.

Even if this surface argument is extended to d=6,k=2, at eta=5/2 its left side is 5/12, well above that threshold. That particular large-prime shortcut therefore does not reach the candidate range. This calculation is not a proof that none of the paper's more elaborate machinery could do so.

The recent manuscript is especially important for attribution: the geometric complete-intersection/Hilbert-series argument developed locally has a direct structural analogue in its Lemma 5.1. The current candidate should not describe that general setup as original.

## Index-sixteen audit and related terminology

The algebraic curve over an algebraic closure is a Humbert–Edge curve of type five: a smooth nondegenerate intersection of four diagonal quadrics in P^5. This family is established in the literature; see Auffarth, Lucchini Arteche and Rojas, *A decomposition of the Jacobian of a Humbert-Edge curve*, [primary arXiv record](https://arxiv.org/abs/1905.12690). That source concerns geometric Jacobian decompositions, not the specific generic arithmetic index claim used here. No matching index theorem was located in this bounded search.

The proof in GENERIC_FIBER_INDEX.md was rechecked for the potential gaps named in the task:

1. Extending constants to a splitting field and then an algebraic closure is legitimate for a lower bound: a closed point's base change is a finite etale algebra whose field-factor degrees add to its original degree.
2. The five independent projective alpha coordinates genuinely embed as Laurent-series parameters. The linear change from coefficient coordinates to embedding coordinates does not impose an extra relation on their projective generic point.
3. In a rank-five ordered valuation group, all but at most one x-r_i have a common valuation because v(r_i-r_j)=0. This remains true when x=r_i exactly; simply omit that zero coordinate.
4. Any five of {0,e_1,...,e_5} have four linearly independent differences modulo two. Smith normal form turns the four killed classes into divisibility of the value-group index by 16, not merely a lower bound on that index.
5. Peeling off the complete discrete valuations gives the field degree equal to the composite ramification index. The primary [Stacks Project degree formula](https://stacks.math.columbia.edu/tag/0EXQ), Remark 15.113.6, verifies the needed standard input.
6. A common geometric zero of two F-defined hyperplanes contains a finite closed point over F. Index16 and degree16 force identical hyperplane divisors. Geometric integrality makes their quotient a base-field constant; nondegeneracy then contradicts linear independence.

No flaw in these steps was found. The statement is about the generic arithmetic twist family, not index sixteen for every rational specialization. Globally distinct auxiliary polynomials may still be proportional over Q(alpha); coefficient-row independence must be established separately.

## Search scope and conclusion

Targeted queries covered large square divisors of polynomial values, sextics and the 5/2 cutoff, Reuss/Heath-Brown/Salberger determinant methods, and generic diagonal complete-intersection indices. General-polynomial averaging results and binary-form theorems were not treated as fixed-polynomial one-variable tail estimates. A fixed-time search cannot rule out a relevant theorem under different notation, a deduction from older general estimates, or unpublished prior work.

No directly applicable prior theorem below the 5/2 cutoff was established in this check. That is a statement about the checked sources, not a claim of novelty. The candidate whole proof still requires its own independent verification, especially the two-auxiliary rank argument, uniform exceptional-stratum counting, and global parameter budget.
