# Comparison with existing methods at the 5/2 cutoff

December 2026. A bounded comparison, not a priority claim.

**Browning–Shparlinski, Lemma 2.5** (J. Number Theory 261 (2024)) gives a power saving for prime squares `p^2 | f(n)` of a fixed sextic when `p > N^(5/2 + eps)`, and no saving at or below `N^(5/2)`.

**OpenAI, "Squarefree values of quartics and power-free values of polynomials" (September 24, 2026).** Its theorems concern the exponent `k = d - 2`; for degree six that is fourth powers. Its exponent formulas (5.1), (5.2)/(10.4), (10.3) and the final bound of Section 11.2 are written for general `d` and `k`. `reach2.py` evaluates them at `d = 6`, `k = 2`, at a single `eta` (`p = N^eta`), ignoring interval widths and the `tau` term:

| eta | final exponent |
|---|---|
| 2.50 | 1.030 |
| 2.52 | 1.008 |
| 2.53 | 0.997 |
| 2.60 | 0.914 |

A value below 1 is a saving. On these formulas the method stops near `eta = 2.53`. `reach.py` reproduces the manuscript's own cases as a check: a saving for `d = 6, k = 4`, and none for `d = 4, k = 2` at `eta = 1` without the additional quartic argument.

This evaluates the manuscript's stated inequalities only; it does not check that each of its lemmas extends to `k = 2`. A literature search of this kind cannot exclude a relevant result stated in other terms.

Run: `python3 reach.py; python3 reach2.py`
