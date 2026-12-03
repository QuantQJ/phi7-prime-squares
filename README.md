# Large prime-square divisors of Φ₇ — version 0.2.0

James C. Kerr · December 2026

This release connects the actual prime-square pairs to the stated power-saving bound in Lean, **conditional on one explicitly stated fixed-alpha multiplicity corollary of Evertse–Silverman**. The companion number-theory paper gives the ordinary mathematical deduction of that corollary. The corollary and that deduction remain outside Lean; no placeholder or additional axiom stands in for them.

For natural heights H, the conclusion is

\[
\#\{(x,p):H<x\le2H,\ p\text{ prime},\ p>H^{5/2-1/100000},\ p^2\mid\Phi_7(x)\}
\ll H^{1-1/20000}.
\]

The endpoint is [`CandidateCompletedAssembly.powerSaving_of_fixedAlphaMultiplicity`](lean-additions/CandidateCompletedAssembly.lean). Read its hypothesis, [`FixedAlphaMultiplicity`](lean-additions/CandidateActualPairData.lean), as well as its axiom report. Standard axioms do not discharge theorem hypotheses.

## Publications and source

- [Number-theory paper (PDF)](prime-square-divisors.pdf), [LaTeX source](phi7-prime-square-paper-source/papers/prime-square-divisors.tex).
- [Lean formalization report (PDF)](lean-arithmetic-to-chart.pdf), [LaTeX source](phi7-lean-artifact/papers/lean-arithmetic-to-chart.tex).
- [Release verification](release-verification.json) records fresh source compilations, hashes and axiom reports.
- [Proof and external-input scope](PROOF_SCOPE.md) states exactly what is proved and what is cited.

The historical Zenodo records are [10.5281/zenodo.24769074](https://doi.org/10.5281/zenodo.24769074) and [10.5281/zenodo.24769092](https://doi.org/10.5281/zenodo.24769092). Version-specific archives preserve their original contents; consult the current release's DOI and version metadata when citing an update.

Version 0.2.0 DOI identifiers: [number-theory paper](https://doi.org/10.5281/zenodo.24775519) and [formalization report](https://doi.org/10.5281/zenodo.24775563).

## What changed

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

## Interpretation

This is a conditional formal theorem together with an ordinary mathematical proof using a published classical input. It has not received independent external review; novelty is not certified. It proves neither abc, squarefree density, nor the full prime range p > H. Historical audit notes in `evidence/` document superseded routes and must not override the current source and scope statement.

AI assistance, including OpenAI Codex, was used in research, formalization and manuscript preparation. Code is Apache-2.0; original manuscripts and prose are CC BY 4.0. See the license files.
