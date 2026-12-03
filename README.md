# Large prime-square divisors of Phi_7: paper and Lean 4 artifact

Author: James C. Kerr. Version 0.1.0-alpha, December 2026.

The directories `phi7-prime-square-paper-source/` and `phi7-lean-artifact/` and the two PDFs mirror two Zenodo records, unchanged:

- **Paper** — *Large Prime-Square Divisors of the Seventh Cyclotomic Polynomial: A Proof Candidate with Explicit Determinant Parameters*, [doi:10.5281/zenodo.24769074](https://doi.org/10.5281/zenodo.24769074). File `prime-square-divisors.pdf`; LaTeX source, arithmetic checkers and audit notes in `phi7-prime-square-paper-source/`.
- **Lean companion** — *A Lean 4 Formalization of the Arithmetic-to-Chart Reduction for Phi_7*, [doi:10.5281/zenodo.24769092](https://doi.org/10.5281/zenodo.24769092). File `lean-arithmetic-to-chart.pdf`; the 63 Lean modules, pinned dependencies, verification script and logs in `phi7-lean-artifact/`.

## Statement

For `Phi_7(x) = 1 + x + ... + x^6`, the paper gives a candidate proof that the number of pairs `(x, p)` with `H < x <= 2H`, `p` prime, `p > H^(5/2 - 1/100000)` and `p^2 | Phi_7(x)` is `O(H^(1 - 1/20000))`.

## What Lean checks

The Lean development proves the arithmetic-to-chart reduction (`CandidatePrimeSquareChartReduction.exists_uniform_prime_square_chart`) and further rank, determinant, denominator and counting components, each with its hypotheses stated. The counting theorem itself is stated as the proposition `CandidateTarget.CandidatePowerSaving` and is not asserted by any file. The generic-index and resultant construction, the Evertse-Silverman input and the point-to-box assembly are outside the formal proof.

## Additions after v0.1.0-alpha

- `lean-additions/`: eleven further Lean modules: the final counting step from the two bounds the earlier steps are meant to supply; the lower bound of the index-16 proposition (every point of the generic curve over a finite extension of `k(A_0, …, A_4)` has degree at least 16); the two-hyperplane statement for the generic curve; and the resultant step in determinant form (a nonzero homogeneous polynomial in the alpha variables that vanishes at every specialization with a common zero). See `lean-additions/README.md` for exact statements and for what remains outside Lean.
- `novelty/`: a numerical comparison with the Browning–Shparlinski lemma and the September 2026 OpenAI manuscript at the 5/2 cutoff.

These are not part of the Zenodo records.

## Reproduce

Lean 4.35.0 with Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. See `phi7-lean-artifact/README.md`:

```sh
cd phi7-lean-artifact
lake exe cache get
python3 verify_candidate_lean.py --project . --toolchain "$(lean --print-prefix)/bin" --jobs 2
python3 candidate_arithmetic_certificate.py
python3 candidate_det_check.py
```

A full run compiles 63 modules and reports 284 declarations depending only on `propext`, `Classical.choice` and `Quot.sound`.

## Licenses

Code: Apache-2.0 (`LICENSE`). Manuscripts and prose: CC BY 4.0 (`LICENSE-TEXT`). AI assistance, including OpenAI Codex, was used in research, formalization, audits and manuscript preparation, as stated in both records.
