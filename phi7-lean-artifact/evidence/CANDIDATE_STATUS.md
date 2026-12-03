# Candidate status — 2026-12-02

There is now a written candidate proof of a fixed-power improvement, following the earlier failed rounds. **Do not call it a certified original theorem.** Its current status is an internally audited ordinary-mathematics manuscript with exact arithmetic checks and a bounded prior-art comparison. No full Lean proof, external review, or established priority exists.

Proposed statement:

    #{(x,p): H<x<=2H, p>H^(5/2-1/100000) prime, p²|Phi_7(x)}
       << H^(1-1/20000).

Main manuscript: CANDIDATE_POWER_PROOF.md.

The change from the earlier failed construction is substantive: alpha degree19/beta degree1, R-by-R minors with R=212520 in a space of dimension255024, and a nullspace larger than the42504-dimensional rank-one coefficient bound. This forces TWO auxiliaries independent over Q(alpha). A generic-fiber index16 argument shows they have no common point over the generic alpha field, producing a nonzero degree640 resultant. Counting all its specialized integer zeros, including exceptional auxiliary fibers, fits the power budget.

Evidence files:

- candidate_arithmetic_certificate.py/.json: root exact-rational enumeration; PASS. Arithmetic only.
- GENERIC_FIBER_INDEX.md: valuation proof of the generic index and two-hyperplane consequence.
- CANDIDATE_INTERSECTION_AUDIT.md: independent resultant, cone count, exceptional-fiber and full-tail audit.
- CANDIDATE_DETERMINANT_AUDIT.md: finalized independent analytic determinant and parameter-uniformity audit; no gap found in that review. Its independent integer-threshold checker candidate_det_check.py was rerun by root with PASS.
- CANDIDATE_NOVELTY_CHECK.md: primary-source comparison; no directly applicable earlier below-5/2 bound established by this bounded search, but novelty remains unestablished.

**Reject eventual-zero overstatement.** The dimension inequality contradicts rank-one dependence of all auxiliary relations, not existence of actual pairs. Generic disjointness produces a resultant polynomial; special alpha values can lie on its zero locus. The candidate counts those exceptions and does not exclude every one. No numerical H0 or claim that its ineffectivity is intrinsic has been established.

All earlier negative reports remain useful records of failed constructions. Their statement that no fixed-power candidate had been obtained is superseded chronologically by this manuscript, not erased. The candidate does not prove abc or the full p>H tail.

## Lean component verification — expanded development, 2026-12-02

Current arithmetic extension verification: a fresh selected-module build compiled
18 added modules and audited 85 declarations, with no warnings/errors and only
standard axioms. All 45 baseline source hashes were rechecked unchanged.
Cumulative verification therefore covers 63 modules and 284 declarations.
This was incremental verification, not a fresh recompilation of all 63 modules.
The combined evidence is `candidate_lean_incremental_manifest.json`; the fresh
extension evidence is `candidate_lean_partial_manifest.json`.

`CandidatePrimeSquareChartReduction.exists_uniform_prime_square_chart` now
starts from prime p != 7, integer x>0, and p^2|Phi_7(x), and derives the actual
integral factorization, norm-p beta, one uniform coefficient bound, maximal
nonzero beta coordinate, normalized norm-region membership, and exact chart
coordinate identities. Field/basis identification, class-number-one/PID,
prime ideal construction, square containment, and unit balancing are proved.
See `ARITHMETIC_TO_CHART_REDUCTION.md` for the full chain and current boundary.

The preceding full-build baseline was:

Baseline combined verification: `python3 verify_candidate_lean.py --jobs 4` exited 0.
All 45 modules compiled with no warnings or errors. The build audited 199
declarations, comprising 194 theorem declarations and five definitions/instances,
with only standard axioms. Manifest source hashes were rechecked against every
registered Lean file in that build. No full counting-theorem certificate is claimed.

The original two-file/18-theorem pass has been expanded to an integrated
formalization. The original full-baseline build evidence is
`candidate_lean_manifest.json`, with module names, source hashes, and exact
axiom reports; `verify_candidate_lean.py` reproduces the build. Each source has
its full compiler/axiom output in a corresponding `.audit.txt` file.

The development now connects actual homogeneous polynomials and their proved
dimension to evaluation maps, normalized charts, independent auxiliary forms,
and the five-variable projective coefficient field. Fixed denominators for
its actual rational basis are proved. The complete fixed-center analytic
determinant estimate is derived from analytic expansions through exact
multiindex weight selection, grouped Taylor polynomials, remainder estimates,
and determinant perturbation. Grid counting, homogeneous specialization,
cone estimates, logarithm absorption, and elementary multiplicity deductions
are also formalized.

A separate automation experiment proves general rational chart-column
analyticity with `fun_prop`, once polynomial-evaluation facts and denominator
nonvanishing are supplied. It compiles to a proof with the same standard
axiom dependencies as the manually structured components.

This remains component verification. `CandidateTarget.lean` defines the
exact arithmetic counting target and proves that its finite count has the
intended meaning; it deliberately does not assert
`CandidateTarget.CandidatePowerSaving` as a theorem. Fixed-center bounds do
not establish uniformity over the changing box centers by themselves. The
compact rational determinant theorem supplies that uniformity, and the explicit
companion-matrix cyclotomic charts are now instantiated in it. Compact center
sets, denominator nonvanishing, epsilon evaluation transfer, and one common
constant/threshold across all 36 charts are derived. The final theorem also
rewrites the bound for normalized alpha/beta arithmetic coordinate rows under
explicit matrix-equation and placement hypotheses. It preserves center transfer
and the determinant bound for the same existential constants. The arithmetic-to-chart reduction now supplies the field and norm conditions
from prime-square divisibility. The point-to-box assembly, required coordinate
size/integrality and denominator connections, generic index16/resultant
construction, Evertse–Silverman input, and final counting assembly still need
formal proofs. See `CANDIDATE_LEAN_SCOPE.md` for the exact boundary.

The component count measures formalized statements and definitions, not
novel discoveries or a percentage of completion of the abc conjecture.

The compact rational extension adds eight modules and 22 audited theorems.
Its proof and exact scope are explained in `COMPACT_RATIONAL_DETERMINANT.md`.
All registered Lean files remain under 400 lines (largest: 193 lines).

The explicit cyclotomic chart extension adds ten modules and 46 audited theorem
declarations. The final result is
`CandidateCyclotomicArithmeticDeterminant.arithmetic_normalized_det_bound_all_charts`.
The arithmetic vector in the normalized-beta equation is beta_j^2 times alpha;
this scaling and its cancellation in ratios are proved explicitly. See
`CYCLOTOMIC_CHART_HYPOTHESES.md` for the mathematical explanation and the
point-to-box coverage boundary. The later arithmetic extension completes the
field/basis and norm/unit-balancing obligations described in that earlier stage.
No new mathematical priority claim is made by these formalization counts.
