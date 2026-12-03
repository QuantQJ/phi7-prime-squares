# Original arithmetic-to-chart artifact, retained within release 0.2.0

This directory preserves the original 63-module core and its historical audit inventory. The current full development also uses `../lean-additions/`. Read [the current proof scope](../PROOF_SCOPE.md), [root README](../README.md), and root `release-verification.json` for the end-to-end conditional theorem. The core-only verifier below does not audit the full release.

Author: James C. Kerr. December 2026.

This snapshot accompanies two preprints: *Large Prime-Square Divisors of the Seventh Cyclotomic Polynomial: A Proof Candidate with Explicit Determinant Parameters* and *A Lean 4 Formalization of the Arithmetic-to-Chart Reduction for Phi_7*.

## Scope

The original core proves the arithmetic-to-chart endpoint and additional components. Release 0.2.0 adds a complete chain to CandidateTarget.CandidatePowerSaving, conditional on the explicit fixed-alpha multiplicity corollary. That classical input is not formalized; the manuscript has not been externally reviewed. No proof of the abc conjecture, full p > H tail, squarefree density, or established priority is claimed.

The 63 registered modules have 284 named axiom-audit targets. This is not a count of novel discoveries or a completion percentage. Read the source types, not just the report counts.

## Reproduce

Install the official Lean toolchain named in lean-toolchain (Lean 4.35.0). From this directory:

```sh
lake exe cache get
python3 verify_candidate_lean.py --project . --toolchain "$(lean --print-prefix)/bin" --jobs 2
python3 candidate_arithmetic_certificate.py
python3 candidate_det_check.py
```

The Lake manifest pins mathlib to 56a005855ea17e0b0958f73ec801ae140b0a1679 and records its transitive dependencies. The verifier defaults to the original author's paths unless the two path flags above are supplied. An existing compatible Mathlib project may instead be passed through --project. The release was compiled against such an existing dependency environment; it was not a test of downloading every dependency on a fresh machine.

The runner freshly compiles all registered candidate modules and rejects warnings, errors, missing/duplicate axiom reports, source changes and dependencies outside propext, Classical.choice and Quot.sound. It writes .candidate-build, Candidate*.audit.txt, and candidate_lean_manifest.json. These outputs concern components only.

## Evidence organization

The root candidate_lean_manifest.json and release-verification.json describe the release check. The evidence/ directory preserves the earlier research snapshot and incremental manifests. These historical notes can describe superseded intermediate states: FULL_CYCLOTOMIC_ATTACK.md analyzes a failed bilinear construction; the later candidate uses degree 19 and two auxiliaries. CANDIDATE_MULTIPLICITY_OBLIGATION.md supplies the more explicit Evertse-Silverman multiplicity specialization used in the paper, replacing dependence on the earlier audit notes' rank/packing route. Historical source paths record the original verification environment and are not required installation locations.

No compiled Lean objects or upstream dependency repositories are included. SHA256SUMS binds the packaged files. Exact arithmetic scripts check dimensions and exponents only, not the analytic/geometric proof.

## Licenses and assistance

Manuscripts and original prose: CC BY 4.0 (LICENSE-TEXT). Code: Apache-2.0 (LICENSE-CODE). Dependencies retain their own licenses.

AI assistance, including OpenAI Codex, was used in research, code, formalization, audits and manuscript preparation. Internal agent audits are not external human peer review.
