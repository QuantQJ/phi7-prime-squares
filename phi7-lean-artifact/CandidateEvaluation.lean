import Mathlib

/-! Actual homogeneous polynomial coefficient space, rational-function field,
and evaluation on a family of rational alpha/beta pairs. No analytic rank
bound is assumed or proved in the definitions. -/
namespace CandidateEvaluation

open scoped BigOperators

abbrev P := MvPolynomial (Fin 6) ℚ
abbrev W := MvPolynomial.homogeneousSubmodule (Fin 6) ℚ 19
abbrev K := FractionRing P

attribute [local instance high] Algebra.toModule

noncomputable def coefficientEmbedding : W →ₗ[ℚ] K :=
  (IsScalarTower.toAlgHom ℚ P K).toLinearMap.comp W.subtype

theorem coefficientEmbedding_injective : Function.Injective coefficientEmbedding := by
  intro p q h
  apply Subtype.ext
  exact IsFractionRing.injective P K h

noncomputable def evaluateRow (a b : Fin 6 → ℚ) : (Fin 6 → W) →ₗ[ℚ] ℚ where
  toFun c := ∑ j, MvPolynomial.eval a (c j).val * b j
  map_add' c d := by
    simp [Finset.sum_add_distrib, add_mul]
  map_smul' r c := by
    simp [Finset.mul_sum, mul_assoc]

noncomputable def evaluationMap {ι : Type*} (a b : ι → Fin 6 → ℚ) :
    (Fin 6 → W) →ₗ[ℚ] (ι → ℚ) :=
  LinearMap.pi (fun t => evaluateRow (a t) (b t))

theorem evaluationMap_apply {ι : Type*} (a b : ι → Fin 6 → ℚ)
    (c : Fin 6 → W) (t : ι) :
    evaluationMap a b c t = ∑ j, MvPolynomial.eval (a t) (c j).val * b t j := rfl

theorem mem_kernel_iff {ι : Type*} (a b : ι → Fin 6 → ℚ)
    (c : Fin 6 → W) :
    c ∈ (evaluationMap a b).ker ↔
      ∀ t, ∑ j, MvPolynomial.eval (a t) (c j).val * b t j = 0 := by
  change (evaluationMap a b c = 0) ↔ _
  exact funext_iff

/-- Integer solutions may be used directly as the evaluation family. -/
noncomputable def integerEvaluationMap {ι : Type*} (a b : ι → Fin 6 → ℤ) :
    (Fin 6 → W) →ₗ[ℚ] (ι → ℚ) :=
  evaluationMap (fun t j => (a t j : ℚ)) (fun t j => (b t j : ℚ))

#print axioms coefficientEmbedding_injective
#print axioms evaluationMap_apply
#print axioms mem_kernel_iff

end CandidateEvaluation
