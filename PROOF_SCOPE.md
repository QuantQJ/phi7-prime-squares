# Proof scope for version 0.2.0

## Formal endpoint

```lean
CandidateCompletedAssembly.powerSaving_of_fixedAlphaMultiplicity
  (hMultiplicity : CandidateActualPairData.FixedAlphaMultiplicity) :
  CandidateTarget.CandidatePowerSaving
```

`CandidatePowerSaving` is the actual eventual-height inequality for the finite prime-pair count, with exponent `1 - 1/20000`. No block geometry, auxiliary-row, eliminant, label-count, or total-count hypothesis remains in this endpoint.

## External mathematical input

`FixedAlphaMultiplicity` says: for each fixed T > 0 there is CF > 0 such that, for every natural H ≥ 8, there is an integer F ≤ CF H^(1/40000) bounding the cardinality of the actual counted prime pairs represented by each fixed integral alpha vector with all coordinates at most T H^(50001/300000) in absolute value. A representation consists of an integral beta vector satisfying alpha beta² = x − ζ and |Norm(beta)| = p.

This is the explicit fixed-alpha corollary of Evertse–Silverman (1986), Theorem 1(b), used by the paper. **The corollary and its specialization proof are not Lean-checked.** The ordinary deduction is in the number-theory manuscript, and expanded in `phi7-prime-square-paper-source/evidence/CANDIDATE_MULTIPLICITY_OBLIGATION.md`:

1. Set n = Norm(alpha), a positive integer when a representation exists. Taking norms gives Φ₇(x) = n p².
2. Apply Evertse–Silverman to Φ₇/n over Q, with S the infinite place and primes dividing 7n, and fixed splitting field Q(ζ₇). Its discriminant −7⁵/n¹⁰ is an S-unit.
3. This bounds possible x by a fixed constant times `(7^54)^omega(n)`, hence by C_epsilon n^epsilon.
4. The prime cutoff gives n ≤ 127 H^(50001/50000). Choose epsilon = (1/40000)/(50001/50000). For fixed alpha and x, the positive prime p is determined, so the same estimate bounds prime pairs.
5. Choose a uniform integer bound F using a ceiling; increasing CF absorbs rounding because H ≥ 8. This yields the exact formal input.

The formal endpoint has this hypothesis; it does not silently declare Evertse–Silverman or its corollary as a new axiom. An axiom report alone is therefore insufficient to characterize its scope.

## Constructed inside Lean

- Algebraic-integer power-basis coordinates and balanced extraction.
- Actual chart equations and both denominator-size and radial estimates.
- Nonzero maximal alpha coordinate and exclusion of p = 7 at large height.
- Finite occupied boxes and admissible centers with exact weighted displacements.
- Minor vanishing and independent degree-19 auxiliary rows.
- Generic two-hyperplane obstruction, uniform degree-559 generation, specialization-compatible eliminant, rational descent and fixed degree bound.
- Uniform chart ratio estimates, radial intervals and transverse cones using the same centers.
- Full `BlockData` values, consistent alpha representatives, the 36-chart label count, fibre inclusion in the external input, and the final exponent inequality.

The proof uses a fixed global radial bound, so no dyadic prime subdivision is needed. Old descriptions of such a subdivision, a degree-640 resultant, an unproved degree-five generation shortcut, or unconnected box inputs describe earlier versions.

## Validation limits

Release verification compiles all project sources against pinned cached Mathlib and audits the printed declarations for standard axioms. It does not independently referee the mathematics, establish novelty, formalize the external classical input, prove abc, or imply squarefree density.
