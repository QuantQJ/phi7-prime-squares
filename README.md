# Large prime-square divisors of Φ₇

James C. Kerr · December 2026

This repository contains a proof, checked in Lean 4 with Mathlib, of a power-saving bound for the number of large prime-square divisors of Φ₇(x), together with the number-theory paper giving the same proof in ordinary mathematical form.

For natural heights H, the conclusion is

\[
\#\{(x,p):H<x\le2H,\ p\text{ prime},\ p>H^{5/2-1/100000},\ p^2\mid\Phi_7(x)\}
\ll H^{1-1/20000}.
\]

The endpoint is the theorem [`CandidateUnconditional.candidatePowerSaving`](lean-additions/CandidateUnconditional.lean), a proof of the proposition `CandidateTarget.CandidatePowerSaving`. It has no hypotheses, and Lean reports that it depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

The proposition [`FixedAlphaMultiplicity`](lean-additions/CandidateActualPairData.lean), which is the hypothesis of `CandidateCompletedAssembly.powerSaving_of_fixedAlphaMultiplicity`, is proved in [`CandidateFixedAlphaUniqueness`](lean-additions/CandidateFixedAlphaUniqueness.lean) as the theorem `fixedAlphaMultiplicity`, with fibre bound F = 1. It follows from the lemma `fixed_alpha_unique`: if x₁, x₂ ≥ 2 are integers with (x₁ − x₂)⁶ < (x₁ − 1)³(x₂ − 1)³ and x₁ − ζ = αβ₁², x₂ − ζ = αβ₂² with α, β₁, β₂ integral in Q(ζ₇), then x₁ = x₂.

## Publications and source

- [Number-theory paper (PDF)](prime-square-divisors.pdf), [LaTeX source](phi7-prime-square-paper-source/papers/prime-square-divisors.tex).
- [Lean formalization report (PDF)](lean-arithmetic-to-chart.pdf), [LaTeX source](phi7-lean-artifact/papers/lean-arithmetic-to-chart.tex). This report is the version 0.2.0 text; it describes the counting chain up to `powerSaving_of_fixedAlphaMultiplicity`.
- [Release verification](release-verification.json) records fresh source compilations, hashes and axiom reports; [`verification-logs/`](verification-logs/) holds the compiler output of each module and the full build log.
- [Proof scope](PROOF_SCOPE.md) states exactly what is proved.

The historical Zenodo records are [10.5281/zenodo.24769074](https://doi.org/10.5281/zenodo.24769074) and [10.5281/zenodo.24769092](https://doi.org/10.5281/zenodo.24769092). Version-specific archives preserve their original contents; consult the current release's DOI and version metadata when citing an update.

Version 0.3.0 DOI: [number-theory paper](https://doi.org/10.5281/zenodo.24875142).

Version 0.2.0 DOI identifiers: [number-theory paper](https://doi.org/10.5281/zenodo.24775519) and [formalization report](https://doi.org/10.5281/zenodo.24775563).

## What changed

The fixed-alpha multiplicity statement is now a Lean theorem (`CandidateFixedAlphaUniqueness.fixedAlphaMultiplicity`), and the endpoint `CandidateUnconditional.candidatePowerSaving` has no hypotheses. The paper's section on the fixed-alpha fibre is replaced by the uniqueness lemma and its proof.

## The counting chain

The completed assembly derives integral witnesses, both arithmetic size bounds, leading chart choices, occupied boxes, admissible centers, independent auxiliary forms, uniform eliminants, radial and cone estimates, and the finite chart–alpha label count. The uniform eliminant uses generation degree 559 and alpha degree at most `19 * choose(564,5) = 8,876,608,330,128`; the earlier degree-640 route is not used.

All primes above the cutoff can be counted with the same global arithmetic bounds, so the final assembly sums over 36 charts and does not require dyadic prime blocks. For H ≥ 8 the cutoff excludes p = 7 automatically.

## Reproduce

Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` are pinned by the original artifact's toolchain and Lake manifest. Obtain its cached dependencies using Lake, or use an existing project with that exact manifest. From this repository:

```sh
python3 scripts/verify_release.py \
  --mathlib-project /absolute/path/to/compatible-project \
  --lean /absolute/path/to/lean-4.35.0/bin/lean \
  --jobs 4
python3 phi7-lean-artifact/candidate_arithmetic_certificate.py
python3 phi7-lean-artifact/candidate_det_check.py
```

The verifier builds all project modules in import order into `.release-build/`. Its search path includes that new build and cached Mathlib dependencies, not earlier candidate object files. It rejects compiler errors, warnings, changed source files and axioms outside `propext`, `Classical.choice`, and `Quot.sound`. `--resume` reuses only unchanged modules already verified by this release run and invalidates downstream dependents when sources change. Release validation is against cached pinned dependencies, not a fresh download of the entire Lean ecosystem.

## Statement

For natural H, `CandidateTarget.largePrimeCount H` is the number of pairs (x, p) with H < x ≤ 2H, p prime, p > H^(5/2 − 1/100000) and p² dividing Φ₇(x). `CandidateTarget.CandidatePowerSaving` states that there are C > 0 and H₀ with `largePrimeCount H ≤ C · H^(1 − 1/20000)` for all H ≥ H₀. `CandidateUnconditional.candidatePowerSaving` is a proof of this proposition.

AI assistance, including OpenAI Codex, was used in research, formalization and manuscript preparation. Code is Apache-2.0; original manuscripts and prose are CC BY 4.0. See the license files.
