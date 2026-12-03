import CandidateTaylorMatrix
import CandidateWeightSelection

/-!
The exact candidate exponent for polynomial evaluation determinants. The
minimum distinct-monomial weight is proved by CandidateWeightSelection, not
left as a hypothesis of the determinant bound.
-/
namespace CandidateWeightedDeterminant

open Matrix MvPolynomial Finset CandidateTaylorMatrix

noncomputable def coordinateWeight (i : Fin 6) : ℝ := if i = 0 then 1 else 3331 / 20000

/-- The proved exponent-selection theorem in indexed form. -/
theorem indexed_weight_bound (f : Fin 212520 → (Fin 6 →₀ ℕ))
    (hf : Function.Injective f) :
    (3816946891 / 5000 : ℝ) ≤ ∑ i, jetWeight coordinateWeight (f i) := by
  classical
  have hcard : (Finset.univ.image f).card = 212520 := by
    rw [Finset.card_image_of_injective _ hf]
    simp
  have h := CandidateWeightSelection.any_exponent_selection_weight_unscaled
    (Finset.univ.image f) hcard
  rw [Finset.sum_image (fun a _ b _ hab => hf hab)] at h
  exact h

/-- Exact weighted decay for every square polynomial evaluation matrix of the
candidate size. The constant is explicit and depends only on its polynomial
columns. No determinant estimate or monomial-counting bound is assumed. -/
theorem candidate_polynomial_det_bound
    (Q : Fin 212520 → MvPolynomial (Fin 6) ℝ)
    (y : Fin 212520 → Fin 6 → ℝ) (H : ℝ) (hH : 1 ≤ H)
    (hy : ∀ i k, |y i k| ≤ H ^ (-coordinateWeight k)) :
    |Matrix.det (fun i j => MvPolynomial.eval (y i) (Q j))| ≤
      (∑ f : Fin 212520 → jetSupport Q with Function.Injective f,
        |((coefficientMatrix Q).submatrix f id).det|) *
        H ^ (-(3816946891 / 5000 : ℝ)) := by
  classical
  apply polynomial_det_bound Q y coordinateWeight H (3816946891 / 5000) hH hy
  intro f hf
  exact indexed_weight_bound (fun i => (f i).val) (Subtype.val_injective.comp hf)

/-- Applying the determinant result to actual analytic Taylor partial sums.
The columns here are their grouped multivariate polynomial representations. -/
theorem candidate_partialSum_det_bound
    (p : Fin 212520 → FormalMultilinearSeries ℝ (Fin 6 → ℝ) ℝ)
    (N : ℕ) (y : Fin 212520 → Fin 6 → ℝ) (H : ℝ) (hH : 1 ≤ H)
    (hy : ∀ i k, |y i k| ≤ H ^ (-coordinateWeight k)) :
    |Matrix.det (fun i j => (p j).partialSum N (y i))| ≤
      (∑ f : Fin 212520 → jetSupport (fun j => CandidateTaylorPolynomial.taylorPolynomial (p j) N)
        with Function.Injective f,
        |((coefficientMatrix (fun j => CandidateTaylorPolynomial.taylorPolynomial (p j) N)).submatrix
          f id).det|) * H ^ (-(3816946891 / 5000 : ℝ)) := by
  simpa only [CandidateTaylorPolynomial.eval_taylorPolynomial] using
    candidate_polynomial_det_bound
      (fun j => CandidateTaylorPolynomial.taylorPolynomial (p j) N) y H hH hy

#print axioms indexed_weight_bound
#print axioms candidate_polynomial_det_bound
#print axioms candidate_partialSum_det_bound
end CandidateWeightedDeterminant
