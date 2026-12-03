import Mathlib
import CandidateAuxiliaries
import CandidateNormalization

/-! Clear the coefficients of a fixed finite family of rational polynomials.
This supplies a fixed arithmetic denominator for an arbitrary rational basis,
without requiring that the chosen basis consist of monomials. -/
namespace CandidateCoefficientDenominators
open scoped BigOperators

/-- One nonzero integer clears every integer-point evaluation in a finite
family of rational multivariate polynomials. -/
theorem common_evaluation_denominator {ι : Type*} [Fintype ι] {d : ℕ}
    (Q : ι → MvPolynomial (Fin d) ℚ) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ (j : ι) (x : Fin d → ℤ), ∃ z : ℤ,
      (D : ℚ) * MvPolynomial.eval (fun i => (x i : ℚ)) (Q j) = (z : ℚ) := by
  classical
  let κ := Σ j : ι, {e // e ∈ (Q j).support}
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) (fun k : κ => (Q k.1).coeff k.2.val)
  refine ⟨D.val, mem_nonZeroDivisors_iff_ne_zero.mp D.property, ?_⟩
  intro j x
  have hi : IsLocalization.IsInteger ℤ
      ((D.val : ℚ) * MvPolynomial.eval (fun i => (x i : ℚ)) (Q j)) := by
    rw [MvPolynomial.eval_eq', Finset.mul_sum]
    apply Subsemiring.sum_mem
    intro e he
    rw [← mul_assoc]
    apply IsLocalization.isInteger_mul
    · simpa [Algebra.smul_def] using hD (⟨j, ⟨e, he⟩⟩ : κ)
    · refine ⟨∏ i, x i ^ e i, ?_⟩
      simp
  obtain ⟨z, hz⟩ := hi
  exact ⟨z, hz.symm⟩

/-- A single fixed denominator clears all evaluations of all six coefficient
polynomials in the actual chosen 255024-element rational row basis. -/
theorem row_basis_coefficient_denominator :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ (k : Fin 255024) (j : Fin 6) (a : Fin 6 → ℤ),
      ∃ z : ℤ, (D : ℚ) * MvPolynomial.eval (fun i => (a i : ℚ))
        (CandidateAuxiliaries.rowBasis k j).val = (z : ℚ) := by
  obtain ⟨D, hD, h⟩ := common_evaluation_denominator
    (fun kj : Fin 255024 × Fin 6 => (CandidateAuxiliaries.rowBasis kj.1 kj.2).val)
  exact ⟨D, hD, fun k j a => h (k, j) a⟩

/-- The same fixed denominator clears raw row evaluations at every integral
alpha/beta pair. It is independent of the point and of the selected basis row. -/
theorem row_basis_evaluation_denominator :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ (k : Fin 255024) (a b : Fin 6 → ℤ),
      ∃ z : ℤ, (D : ℚ) * CandidateEvaluation.evaluateRow
        (fun i => (a i : ℚ)) (fun i => (b i : ℚ))
        (CandidateAuxiliaries.rowBasis k) = (z : ℚ) := by
  obtain ⟨D, hD, h⟩ := row_basis_coefficient_denominator
  refine ⟨D, hD, ?_⟩
  intro k a b
  have hi : IsLocalization.IsInteger ℤ ((D : ℚ) * CandidateEvaluation.evaluateRow
      (fun i => (a i : ℚ)) (fun i => (b i : ℚ))
      (CandidateAuxiliaries.rowBasis k)) := by
    change IsLocalization.IsInteger ℤ ((D : ℚ) * ∑ j,
      MvPolynomial.eval (fun i => (a i : ℚ))
        (CandidateAuxiliaries.rowBasis k j).val * (b j : ℚ))
    rw [Finset.mul_sum]
    apply Subsemiring.sum_mem
    intro j _
    rw [← mul_assoc]
    obtain ⟨z, hz⟩ := h k j a
    rw [hz]
    exact ⟨z * b j, by simp⟩
  obtain ⟨z, hz⟩ := hi
  exact ⟨z, hz.symm⟩

/-- The normalized chart evaluation has the arithmetic denominator
D*r^19*s, with D fixed for the entire rational basis. -/
theorem row_basis_normalized_evaluation_denominator :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ (k : Fin 255024) (a b : Fin 6 → ℤ)
      (r s : ℚ), r ≠ 0 → s ≠ 0 → ∃ z : ℤ,
      ((D : ℚ) * r ^ 19 * s) * CandidateEvaluation.evaluateRow
        (fun i => (a i : ℚ) / r) (fun i => (b i : ℚ) / s)
        (CandidateAuxiliaries.rowBasis k) = (z : ℚ) := by
  obtain ⟨D, hD, h⟩ := row_basis_evaluation_denominator
  refine ⟨D, hD, ?_⟩
  intro k a b r s hr hs
  obtain ⟨z, hz⟩ := h k a b
  refine ⟨z, ?_⟩
  have hscale := CandidateNormalization.evaluateRow_scale
    (fun i => (a i : ℚ) / r) (fun i => (b i : ℚ) / s)
    r s (CandidateAuxiliaries.rowBasis k)
  simp only [mul_div_cancel₀ _ hr, mul_div_cancel₀ _ hs] at hscale
  calc
    _ = (D : ℚ) * ((r ^ 19 * s) * CandidateEvaluation.evaluateRow
        (fun i => (a i : ℚ) / r) (fun i => (b i : ℚ) / s)
        (CandidateAuxiliaries.rowBasis k)) := by ring
    _ = (D : ℚ) * CandidateEvaluation.evaluateRow
        (fun i => (a i : ℚ)) (fun i => (b i : ℚ))
        (CandidateAuxiliaries.rowBasis k) := by rw [← hscale]
    _ = (z : ℚ) := hz

#print axioms row_basis_normalized_evaluation_denominator
#print axioms common_evaluation_denominator
#print axioms row_basis_coefficient_denominator
#print axioms row_basis_evaluation_denominator
end CandidateCoefficientDenominators
