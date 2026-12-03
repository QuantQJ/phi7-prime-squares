import CandidateCompactCoefficientDeterminant
import CandidatePolynomialTranslation
import CandidateFixedSupportEvaluation

/-!
The compact uniform weighted determinant bound for actual polynomial evaluation
at translated points. The finite support is extracted from universal translation;
coefficient continuity and its compact bound are proved rather than assumed.
-/
namespace CandidateCompactPolynomialDeterminant

open CandidatePolynomialTranslation CandidateFixedSupportEvaluation
open CandidateTaylorMatrix CandidateWeightedDeterminant

/-- For any fixed family of 212520 real polynomials in six variables and any
compact set of centers, a single constant controls all weighted-box evaluation
determinants at every scale H ≥ 1. -/
theorem compact_polynomial_evaluation_det_bound
    (Q : Fin 212520 → MvPolynomial (Fin 6) ℝ)
    (K : Set (Fin 6 → ℝ)) (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c ∈ K, ∀ H : ℝ, 1 ≤ H →
      ∀ y : Fin 212520 → Fin 6 → ℝ,
        (∀ i k, |y i k| ≤ H ^ (-coordinateWeight k)) →
        |(Matrix.of fun i j => MvPolynomial.eval (c + y i) (Q j)).det| ≤
          B * H ^ (-(3816946891 / 5000 : ℝ)) := by
  classical
  let S := familyTranslationSupport Q
  let C : (Fin 6 → ℝ) → Matrix S (Fin 212520) ℝ :=
    fun c => coefficients S (fun j => translate (Q j) c)
  have hC : ∀ e j, Continuous (fun c => C c e j) := by
    intro e j
    exact continuous_coeff_translate (Q j) e.val
  obtain ⟨B, hB0, hB⟩ :=
    CandidateCompactCoefficientDeterminant.candidate_weighted_det_bound_on_compact
      K hK C hC (fun e => jetWeight coordinateWeight e.val)
      (3816946891 / 5000 : ℝ) (support_weight_bound S)
  refine ⟨B, hB0, ?_⟩
  intro c hc H hH y hy
  have hfactor :
      (Matrix.of fun i j => MvPolynomial.eval (c + y i) (Q j)) =
        monomials S y * C c := by
    calc
      _ = Matrix.of (fun i j => MvPolynomial.eval (y i) (translate (Q j) c)) := by
        ext i j
        exact (eval_translate (Q j) c (y i)).symm
      _ = _ := factorization S (fun j => translate (Q j) c)
        (fun j => support_translate_subset_family Q j c) y
  rw [hfactor]
  exact hB c hc H hH (monomials S y) (monomial_box_bound S H hH y hy)

#print axioms compact_polynomial_evaluation_det_bound

end CandidateCompactPolynomialDeterminant
