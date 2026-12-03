# Compact uniform rational determinant bound

This is a component theorem for the candidate Phi_7 argument, not the arithmetic counting theorem or an abc proof. The Lean sources and their compiler/axiom audits are the verification evidence.

Let K be a compact subset of R^6. Fix a finite family of real polynomials Q_j and a real polynomial q which is nonzero at every point of K. Put R = 212520, w_0 = 1, w_1 = ... = w_5 = 3331/20000, and W = 3816946891/5000.

There exist C >= 0 and a height threshold H_0 such that, simultaneously for every H >= H_0, every center c in K, every ordered selection s of R members of the family, and every R-tuple of displacements satisfying |y_ik| <= H^(-w_k),

    |det(Q_(s(j))(c+y_i) / q(c+y_i))| <= C H^(-W).

Repeated selected columns are allowed. No numerical value of C or H_0 is claimed.

## Proof mechanism

1. Translate each numerator about c. Universal translation, with polynomial center variables, gives one fixed finite monomial support for all c. Every translated coefficient is a polynomial function of c, hence continuous.
2. Factor the numerator evaluation matrix as P(y) times C(c), where P contains distinct monomials and C contains coefficients. The established exponent inventory says any injective choice of R exponent vectors has total weighted degree at least W.
3. The finite determinant expansion bounds its absolute value by H^(-W) times a finite sum of absolute coefficient minors. This sum is continuous in c. Compactness bounds it uniformly on K.
4. Compactness and nonvanishing of q give delta > 0 and a neighborhood radius r > 0 with |q(c+y)| >= delta whenever c belongs to K and ||y|| < r. Every coordinate weight is positive, so all weighted boxes eventually fit this neighborhood, uniformly in c.
5. Dividing each matrix row by q(c+y_i) costs at most delta^(-R). This yields the rational determinant bound.
6. There are finitely many ordered column selections. Summing their nonnegative constants and intersecting their eventual height conditions gives one common constant and threshold.

## What this changes

The old general analytic theorem held at a single fixed center. The new rational theorem proves moving-center uniformity from compactness and nonvanishing. Its hypotheses do not assume the desired determinant estimate, coefficient bounds, or denominator lower bound.

For the actual candidate argument we must still construct the chart numerators and common denominators, identify suitable compact center sets, prove denominator nonvanishing there, and account for the charts and prime-scale intervals. The arithmetic denominator lower bound, generic-fiber/resultant construction, multiplicity input, and final counting assembly also remain distinct obligations.

Tactics discharge finite-sum algebra, cancellation, positivity, and arithmetic in these proofs. The mathematical mechanism is polynomial translation and compactness. No novelty claim is made for this mechanism.
