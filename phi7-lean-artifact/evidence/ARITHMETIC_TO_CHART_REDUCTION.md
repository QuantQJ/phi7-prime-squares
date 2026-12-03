# Arithmetic prime-square divisibility to uniform cyclotomic charts

The new theorem is
`CandidatePrimeSquareChartReduction.exists_uniform_prime_square_chart`.
Its only arithmetic hypotheses are:

- p is a prime natural number, p != 7;
- x is a positive integer;
- p^2 divides Phi_7(x), evaluated as an integer polynomial.

It proves the existence of one positive real constant C, independent of p and
x, and then for every such pair constructs integral alpha and beta in the
actual field K=Q[X]/(Phi_7), and a beta chart index j, with:

    x-zeta = alpha beta^2,
    |Norm(beta)| = p,
    |coefficient_i(beta)| <= C p^(1/6) for every i,
    j maximal in absolute beta coefficient and beta_j != 0,
    normalized center belongs to normRegion j (1/C^6),
    chartBeta evaluations equal beta_i/beta_j,
    chartP evaluation ratios equal alpha_i/alpha_k.

The constant is existential; no numerical value is claimed. The ratio
identities use Lean's totalized field division. To use a coordinate as an
actual geometric chart denominator, the earlier maximal-coordinate/compact
center results supply its nonvanishing at sufficiently large height.

## Proof chain

1. **Construct the field and basis.** Cyclotomic irreducibility gives the
   actual quotient field. Polynomial division constructs the six-coordinate
   power basis. The primitive seventh root, signature, and discriminant are
   derived through Mathlib's cyclotomic theorems.
2. **Identify the coordinate model.** Multiplication by zeta has the explicit
   companion matrix. Multiplication by beta is its polynomial in that matrix.
   Its determinant is the field norm. Thus the field equation implies the
   matrix equation used in the previous chart theorem.
3. **Prove principality.** The Minkowski bound is less than five. The only
   relevant rational primes are two and three, whose cyclotomic inertia
   degrees give prime-ideal norms eight and 729. This proves the ring of
   integers is a principal ideal ring; it is not a hypothesis.
4. **Construct the norm-p ideal.** An integral power basis lifts evaluation
   zeta -> x mod p to a surjective ring homomorphism O_K -> ZMod p. Its kernel
   is an actual prime ideal of norm p containing p and zeta-x.
5. **Use the square divisibility.** A Taylor identity and derivative
   coprimality for p != 7 show zeta-x belongs to the square of that ideal.
   Principality then produces the integral alpha,beta factorization and the
   exact absolute norm p of beta.
6. **Balance beta uniformly.** Mathlib's Dirichlet-unit fundamental region
   and bounded norm-one region provide a unit multiple with controlled mixed
   embedding norm. A proved real linear coefficient map transfers this to
   the chosen rational power basis. Multiplying alpha by the inverse square
   of the same unit preserves its integrality and the factorization.
7. **Enter the compact chart region.** Divide by a maximal beta coefficient.
   All normalized coefficients have size at most one, while the field norm
   is at least 1/C^6. The explicit field-to-chart identities prove the
   normalized coordinate formulas, including evaluation at epsilon=1/x.

## What is no longer an input assumption

The theorem does not assume a field basis, ideal existence, class number one,
a principal generator, ideal-square divisibility, a unit-balancing estimate,
a matrix equation, or membership in the normalized compact region. Those
properties are derived in the proof chain.

## What is still outside this theorem

This is the arithmetic-to-chart reduction, not the full Phi_7 prime-pair
counting result or an abc proof. The full counting development still needs
its point-to-box/representative-center assembly, the required arithmetic
coordinate size and integrality connections for denominator/counting bounds,
the generic curve/index/resultant construction, the multiplicity input, and
the final counting composition. The previous analytic chart theorem supplies
uniform center transfer and the determinant estimate once points are assigned
to its weighted boxes.

These are formalizations of classical arithmetic ingredients. No novelty or
priority claim follows from their absence in the previously inspected local
Mathlib files.

## Verification evidence

The new modules are registered in `verify_candidate_lean.py`; their names are
also listed in `arithmetic_modules.txt`. The arithmetic extension is checked
with a fresh selected-module build. The unchanged 45-module baseline has a
previous full-build manifest. A cumulative incremental manifest records both
sets only after checking every source hash, so cached baseline verification
is distinguished from newly compiled modules. See `CANDIDATE_STATUS.md` for
the actual completed build results and exact counts.
