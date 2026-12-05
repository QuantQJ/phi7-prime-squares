# 5 December 2026 — unconditional theorem

The main theorem is now `CandidateUnconditional.candidatePowerSaving : CandidateTarget.CandidatePowerSaving`, with no hypotheses.

Two modules are added to `lean-additions/`:

- `CandidateFixedAlphaUniqueness` proves the lemma `fixed_alpha_unique` (for a fixed α, the equations x₁ − ζ = αβ₁² and x₂ − ζ = αβ₂² in the integers of Q(ζ₇), with (x₁ − x₂)⁶ < (x₁ − 1)³(x₂ − 1)³, force x₁ = x₂) and from it the theorem `fixedAlphaMultiplicity : CandidateActualPairData.FixedAlphaMultiplicity`, with F = 1 and CF = 1.
- `CandidateUnconditional` applies `CandidateCompletedAssembly.powerSaving_of_fixedAlphaMultiplicity` to that theorem.

The 105 existing modules are unchanged. All 107 modules were rebuilt from source; the axiom report of `candidatePowerSaving`, `fixedAlphaMultiplicity` and `fixed_alpha_unique` is `[propext, Classical.choice, Quot.sound]`. The build record is `verification-logs/full-build.txt` and `release-verification.json`.

The number-theory paper states the theorem without hypotheses and contains the uniqueness lemma with its proof; this replaces the section that used the Evertse–Silverman theorem.

# Version 0.2.0 — completed conditional counting chain

This release removes the previous box, radial, cone, auxiliary-row and final-assembly hypotheses by constructing their data from the actual prime-square pairs. The final theorem is `CandidateCompletedAssembly.powerSaving_of_fixedAlphaMultiplicity`.

Its single external input is the explicitly defined fixed-alpha multiplicity corollary of Evertse–Silverman. The number-theory paper gives the ordinary deduction; that corollary and its specialization are not formalized in Lean. The endpoint is therefore a conditional formal theorem, not a claim to a formal proof of the cited Diophantine theorem.

The uniform eliminant uses generation degree 559 and alpha degree bound 8,876,608,330,128. The actual arithmetic witnesses carry both the determinant denominator bound and the global radial bound. The completed assembly sums over 36 charts, fills unused box labels, chooses consistent alpha representatives and applies the fibre bound directly; it does not require dyadic prime subdivision. The cutoff excludes p = 7 for H ≥ 8.

Both manuscripts and the scope documentation have been rewritten to match that route. The source release includes pinned dependency metadata, a fresh project-source build verifier, source hashes, full compiler/axiom evidence and exact arithmetic checks. External review and novelty are not certified. No abc or squarefree-density theorem is claimed.
