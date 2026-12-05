# Number-theory manuscript source

The current paper is `papers/prime-square-divisors.tex`, compiled with its local `preamble.tex`. It states the main theorem without hypotheses and proves the uniqueness lemma for a fixed alpha in full.

The complete release source and the Lean endpoint are in the parent repository, particularly `lean-additions/CandidateUnconditional.lean` and `lean-additions/CandidateFixedAlphaUniqueness.lean`. Read the parent `PROOF_SCOPE.md` and `release-verification.json` for current claims and validation.

The `evidence/` directory is historical research provenance. It includes superseded index/resultant routes and incomplete formalization inventories, including the former degree-640 eliminant. Those files do not describe the final release's scope. The current manuscript uses the uniform degree-559 generation argument and the completed 36-chart count.

Compile with `tectonic prime-square-divisors.tex` from `papers/`, or a compatible LaTeX installation. The license for original manuscript prose is CC BY 4.0; code retains its stated license.
