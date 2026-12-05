# Proof scope

## Formal endpoint

```lean
theorem CandidateUnconditional.candidatePowerSaving :
    CandidateTarget.CandidatePowerSaving
```

`CandidatePowerSaving` is the actual eventual-height inequality for the finite prime-pair count, with exponent `1 - 1/20000`:

```lean
def CandidatePowerSaving : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
    (largePrimeCount H : ℝ) ≤ C * (H : ℝ) ^ (1 - 1 / 20000 : ℝ)
```

The theorem has no hypotheses. Its axiom report is `[propext, Classical.choice, Quot.sound]`.

It is obtained by applying

```lean
CandidateCompletedAssembly.powerSaving_of_fixedAlphaMultiplicity
  (hMultiplicity : CandidateActualPairData.FixedAlphaMultiplicity) :
  CandidateTarget.CandidatePowerSaving
```

to the theorem `CandidateFixedAlphaUniqueness.fixedAlphaMultiplicity : CandidateActualPairData.FixedAlphaMultiplicity`.

## Fixed-alpha multiplicity: proved in Lean

`FixedAlphaMultiplicity` says: for each fixed T > 0 there is CF > 0 such that, for every natural H ≥ 8, there is an integer F ≤ CF H^(1/40000) bounding the cardinality of the actual counted prime pairs represented by each fixed integral alpha vector with all coordinates at most T H^(50001/300000) in absolute value. A representation consists of an integral beta vector satisfying alpha beta² = x − ζ and |Norm(beta)| = p.

It is proved in `lean-additions/CandidateFixedAlphaUniqueness.lean` with F = 1 and CF = 1, for every T. The size condition on alpha is not used. The steps are:

1. `fixed_alpha_unique`: let x₁, x₂ ≥ 2 be natural numbers with (x₁ − x₂)⁶ < (x₁ − 1)³(x₂ − 1)³, and let α, β₁, β₂ be integral elements of K = Q(ζ₇) with x₁ − ζ = αβ₁² and x₂ − ζ = αβ₂². Then x₁ = x₂.
   Proof: let c be complex conjugation on K and w = β₁ c(β₂) − c(β₁) β₂. For each complex embedding σ, |σ(w)|² |σ(α)|² (x₁ − 1)(x₂ − 1) ≤ (x₁ − x₂)² (`complex_key`). The product over the six embeddings gives (N(w) N(α))² < 1 for the integers N(w), N(α), so w = 0. Then (x₁ − ζ) c(x₂ − ζ) = c(x₁ − ζ)(x₂ − ζ), that is (x₁ − x₂)(ζ − c(ζ)) = 0, and c(ζ) ≠ ζ.
2. `represents_unique`: for H ≥ 8 and a fixed alpha vector, two represented pairs in `pairs H` are equal. For H < x₁, x₂ ≤ 2H the inequality of step 1 holds, so x₁ = x₂; then β₁² = β₂², so the norms of β₁ and β₂ have equal absolute value and the primes are equal.
3. `fixedAlphaMultiplicity`: each fibre has at most one element, and 1 ≤ H^(1/40000).

The number-theory paper gives the same proof in its section on uniqueness for a fixed alpha.

## Constructed inside Lean

- Algebraic-integer power-basis coordinates and balanced extraction.
- Actual chart equations and both denominator-size and radial estimates.
- Nonzero maximal alpha coordinate and exclusion of p = 7 at large height.
- Finite occupied boxes and admissible centers with exact weighted displacements.
- Minor vanishing and independent degree-19 auxiliary rows.
- Generic two-hyperplane obstruction, uniform degree-559 generation, specialization-compatible eliminant, rational descent and fixed degree bound.
- Uniform chart ratio estimates, radial intervals and transverse cones using the same centers.
- Full `BlockData` values, consistent alpha representatives, the 36-chart label count, fibre inclusion in the fixed-alpha set, and the final exponent inequality.
- Uniqueness of x for a fixed alpha, and the resulting fibre bound.

The proof uses a fixed global radial bound, so no dyadic prime subdivision is needed. Old descriptions of such a subdivision, a degree-640 resultant, an unproved degree-five generation shortcut, or unconnected box inputs describe earlier versions.

## Validation

Release verification compiles all 107 project sources from source against pinned cached Mathlib, with only the new build directory and the Mathlib package directories on the Lean search path, and audits the printed declarations for standard axioms. The results are in `release-verification.json` and `verification-logs/`.
