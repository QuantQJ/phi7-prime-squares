# Fixed-alpha multiplicity: primary-source audit and formalization obligation

Date: 2026-12-02. This is an ordinary-mathematics audit, not a Lean proof or a new axiom declaration. The existing Lean certificates do not establish the external Diophantine theorem used here.

## Finding

The fixed-alpha estimate in §8 of `CANDIDATE_POWER_PROOF.md` follows from Evertse–Silverman, Theorem 1(b), with constants uniform in the positive integer twist n. No variable quadratic field, variable class-group rank, bound on x, or bound on the polynomial's coefficient height is required. In the candidate's range n ≪ H^(1.00002), one must rescale the exponent in the twist estimate to obtain the requested H^eta estimate. This is legitimate for every fixed eta > 0.

The main remaining formal obligation is the Evertse–Silverman theorem itself, or its fixed-polynomial corollary stated below. It is not supplied by the current Lean files. No additional mathematical gap was found in this particular multiplicity deduction.

## Source and exact applicable statement

J.-H. Evertse and J. H. Silverman, *Uniform bounds for the number of solutions to Yⁿ=f(X)*, Mathematical Proceedings of the Cambridge Philosophical Society 100 (1986), 237–248. Theorem 1 is on printed page 238 (PDF page 2); its proof concludes on printed page 243 (PDF page 7). Local sources inspected: `round3_lit_evertse_silverman.txt`, especially the theorem statement and the proof of part (b); the corresponding PDF is `round3_lit_evertse_silverman.pdf`. Primary publication identifiers: <https://ir.cwi.nl/pub/1788/1788D.pdf> and <https://doi.org/10.1017/S0305004100066068>.

In the notation of that theorem, let K be a number field of degree m, S a finite set of places containing every infinite place, s its cardinality, and R_S its ring of S-integers. Suppose f belongs to R_S[X], has degree at least three, and has discriminant in R_S^×. Let L/K have degree M and contain at least three roots of f. Write κ₂(L) for the 2-rank of the ideal class group of L. Part (b) bounds

    #{x ∈ R_S : f(x) ∈ K^{×2}} ≤ 7^{M(4m + 9s)} 4^{κ₂(L)}.

Here K^{×2} means nonzero squares. This counts x, not ordered pairs (x,y). There is no monicity assumption in Theorem 1; the monicity assumption visible later in the paper belongs to the separate function-field theorem. There is no coefficient-height parameter in the bound. The proof of part (b) uses the same exponent and class-group factor as the statement.

## Specialization to Phi_7

Put F(X)=1+X+X²+X³+X⁴+X⁵+X⁶. For each integer n ≥ 1 take

    K=Q,  m=1,
    f_n(X)=F(X)/n,
    L=Q(zeta_7),  M=6,
    S_n={the infinite place} ∪ {rational primes dividing 7n}.

All hypotheses can be checked independently of the size of n:

1. The coefficients of f_n are in Z[1/(7n)], so f_n ∈ R_{S_n}[X].
2. Its degree is six. Its roots are the six distinct primitive seventh roots of unity, all in the one fixed field L.
3. The discriminant of F is -7^5. Multiplying a degree-six polynomial by 1/n multiplies its discriminant by n^(-10), so disc(f_n)=-7^5/n^10. Its valuation is zero at every rational prime outside S_n. Thus it is an S_n-unit, whether or not n is squarefree.
4. Every integer x is an S_n-integer. If F(x)=n y² with integer y, then f_n(x)=y² is a rational square. It is nonzero: F has no rational root, since its roots are primitive seventh roots of unity. In particular no integer solution with y=0 is omitted.

The theorem even counts integer x for which F(x)/n is a nonzero rational square, a potentially larger set than integer-square solutions. This overcount is valid.

Let c=κ₂(Q(zeta_7)), a fixed finite integer, and let ω(n) count the distinct rational prime divisors of n, with ω(1)=0. Since s=1+ω(7n), the resulting bound is

    A(n) := #{x ∈ Z : ∃y ∈ Z, F(x)=n y²}
          ≤ 7^{78+54ω(7n)} 4^c
          ≤ 7^132 4^c (7^54)^{ω(n)}.                 (1)

No class-number computation is needed: c is independent of n. If the separate class-number-one argument for Q(zeta_7) is established, c=0 and the factor 4^c disappears. The deduction does not rely on that optional improvement.

## Uniform subpower estimate and the precise exponent conversion

For B=7^54 and any real epsilon>0, let T be the finite set of rational primes at most B^(1/epsilon). Split the primes dividing n into T and its complement. A prime q outside T satisfies B≤q^epsilon. Therefore

    B^{ω(n)} ≤ B^{#T} product_{q|n, q∉T} q^epsilon
              ≤ B^{#T} n^epsilon.

The last inequality uses product_{q|n} q≤n, valid also for nonsquarefree n. Formula (1) consequently gives A(n)≤C_epsilon n^epsilon for all n≥1, with one constant independent of n. For example C_epsilon=7^132 4^c B^{#T} is sufficient. Its enormous size is irrelevant to the claimed asymptotic bound.

A precise sufficient theorem for a future Lean development is:

> For every real epsilon>0 there exists C_epsilon>0 such that, for every positive integer n, the set of integers x admitting an integer y with Phi_7(x)=n y² is finite and has cardinality at most C_epsilon n^epsilon.

For H≥1 and 1≤n≤C₀ H^rho, where C₀>0 and rho>0 are fixed, set epsilon=eta/rho. Then

    A(n) ≤ C_{eta/rho} C₀^{eta/rho} H^eta.          (2)

Thus the implied constant depends only on eta, C₀, rho, and the fixed polynomial, and not on n or H. In this candidate rho=1+2delta=50001/50000, so epsilon=50000 eta/50001. Using epsilon=eta without rescaling would instead give H^{1.00002 eta}; the wording in §8 is correct with this standard rescaling made explicit.

There is also a direct uniform scale bound from the original pair: for H≥1, H<x≤2H implies F(x)≤127H^6. If p>H^{5/2-delta} and n=F(x)/p², then n<127H^{1+2delta}. Hence C₀=127 suffices for all such pairs, without using an additional implicit norm-coordinate constant.

## From x counts to fixed-alpha fibers

Let alpha be a fixed nonzero algebraic integer in Q(zeta_7), and consider integral beta and integer x satisfying

    x-zeta_7 = alpha beta².

This CM field has three conjugate pairs of embeddings. Consequently the norm of every nonzero element is a product of three positive absolute-value squares. In particular n=N(alpha)>0; integrality makes n a positive integer. Norm multiplicativity and N(x-zeta_7)=Phi_7(x) give

    Phi_7(x)=n N(beta)²,

where N(beta) is an integer. Therefore every such x belongs to the set counted by A(n).

For each fixed x, beta must solve beta²=(x-zeta_7)/alpha in a field. There are at most two such beta: any two roots satisfy (beta_1-beta_2)(beta_1+beta_2)=0, so they differ only by sign. Thus the number of pairs (x,beta) in this fixed-alpha fiber is at most 2A(n), and (2) gives the desired O_eta(H^eta) estimate. It also bounds any restricted fiber arising from a box, a chart, a balanced-generator choice, or auxiliary equations. No auxiliary coefficient needs to remain nonzero after specialization.

For the original positive-prime pairs (x,p), the estimate is at least as strong: with alpha and x fixed, the positive value p is uniquely determined by p²=F(x)/n. Counting beta signs is therefore a harmless extra factor, not a missing multiplicity.

## Formalization boundary

To use this result in Lean without an unproved import, one needs a formal proof of the stated fixed-Phi_7 corollary, or a formal Evertse–Silverman theorem together with the S-integral/discriminant specialization. The elementary remaining steps are: finite-prime splitting for B^{ω(n)}, real-power exponent conversion, integrality and positivity of cyclotomic norms, the norm identity, and the degree-two root bound. They do not replace the external Diophantine theorem.

The estimate does not provide an absolute constant bound for all fibers. Nor does it supply a saving in the number of distinct alpha values. Those are separate counting questions; the argument above establishes precisely the uniform subpower fiber multiplicity needed in §8.
