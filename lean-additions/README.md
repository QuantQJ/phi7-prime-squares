# Lean additions after v0.1.0-alpha

Two further modules, checked with the same Lean 4.35.0 / Mathlib commit as the artifact. Both depend only on `propext`, `Classical.choice` and `Quot.sound`; neither contains `sorry`.

## `CandidateFinalAssembly.lean` — the final counting step

`powerSaving_of_labels`: if for every large `H` the counted pairs `(x, p)` map to a finite label set of size at most `C * H^(9999/10000) * log H` with fibres of size at most `C * H^(1/40000)`, then `CandidateTarget.CandidatePowerSaving` holds. The two bounds are hypotheses of the theorem; they are what the determinant, resultant and multiplicity steps of the paper are meant to supply.

Imports `CandidateTarget` and `CandidateCone` from `phi7-lean-artifact/`.

## `CandidateIndexSixteenValuation.lean` — valuation core of the index-16 argument

Imports Mathlib only.

- `exists_common_value`: for a point `A i * b i ^ 2 = s + t * r i` over a valued field in which the differences `r i - r j` are valuation units, all but at most one of the six values `v (A i) * v (b i) ^ 2` coincide and are nonzero.
- `sixteen_dvd_index`: if the values `u i` of the `A i` lie in a subgroup `S` of a commutative group, all but one of the `u i * β i ^ 2` agree, and the `u i` are affinely independent modulo squares of `S`, then `16 ∣ S.index`.
- `sixteen_dvd_index_of_point`: the two combined, for a valuation and a subgroup of its value group.
- `model_independent`: the independence hypothesis holds in `ℤ^5` with the values `e_1, …, e_5, 0`, the value group of the iterated Laurent series field used in the paper.

This is the step `16 ∣ [Γ_E : Γ_L]` in the proof of the index proposition, proved without Smith normal form.

## Still outside Lean

- The equality of field degree and value-group index for finite extensions of the iterated Laurent series field, the passage to closed points of the generic curve, and the two-hyperplane corollary.
- The construction of the degree-640 resultant, its nonvanishing and its vanishing at the original points.
- The Evertse–Silverman multiplicity bound.
- The assembly of arithmetic points into boxes that supplies the two hypotheses of `powerSaving_of_labels`.

## Compile

With the artifact built (see `phi7-lean-artifact/README.md`), from the Lake project directory:

```sh
LEAN_PATH=/path/to/phi7-lean-artifact/.candidate-build:$(lake env printenv LEAN_PATH) lean CandidateFinalAssembly.lean
lake env lean CandidateIndexSixteenValuation.lean
```
