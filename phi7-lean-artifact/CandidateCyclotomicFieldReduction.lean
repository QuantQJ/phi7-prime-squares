import CandidateCyclotomicPowerBasis
import CandidatePowerBasisMatrix
import CandidateRationalChartCoordinates

/-! The concrete rational cyclotomic field supplies the basis assumptions of
the matrix bridge. Determinants become field norms, and algebra equations
become coordinate equations. -/
namespace CandidateCyclotomicFieldReduction
open Matrix CandidateCyclotomicPowerBasis CandidateRationalChartCoordinates
open CandidateCyclotomicChartFormulas MvPolynomial

noncomputable def coords (a : K) : Fin 6 → ℚ := fun i => basis.repr a i

theorem multiplication_matrix (β : K) :
    Algebra.leftMulMatrix basis β = coordinateMatrix (coords β) := by
  exact CandidatePowerBasisMatrix.leftMulMatrix_coordinates
    basis zeta basis_eq_pow zeta_pow_six β

theorem field_norm_eq_det (β : K) :
    Algebra.norm ℚ β = (coordinateMatrix (coords β)).det := by
  exact CandidatePowerBasisMatrix.norm_eq_companion_det
    basis zeta basis_eq_pow zeta_pow_six β

theorem chart_norm_is_field_norm (j : Fin 6) (β : K) (hj : coords β j = 1) :
    eval (center j (coords β)) (chartNorm j) = (Algebra.norm ℚ β : ℝ) := by
  rw [norm_at_center j (coords β) hj, field_norm_eq_det]

theorem field_equation_to_coordinates (α β : K) (x : ℚ)
    (h : β ^ 2 * α = algebraMap ℚ K x - zeta) :
    (coordinateMatrix (coords β) * coordinateMatrix (coords β)) *ᵥ coords α =
      x • basisVector 0 - basisVector 1 := by
  exact CandidatePowerBasisMatrix.arithmetic_matrix_equation
    basis zeta basis_eq_pow zeta_pow_six α β x h

/-- The real chart equation is a consequence of the field equation, once
beta is normalized to have its jth rational coefficient equal to one. -/
theorem field_equation_to_real_chart (j : Fin 6) (α β : K) (x : ℚ)
    (hj : coords β j = 1)
    (h : β ^ 2 * α = algebraMap ℚ K x - zeta) :
    (evaluatedChartMatrix j (center j (coords β)) *
      evaluatedChartMatrix j (center j (coords β))) *ᵥ
        (fun i => (coords α i : ℝ)) =
      (x : ℝ) • basisVector 0 - basisVector 1 := by
  rw [matrix_at_center j (coords β) hj]
  ext i
  have hh := congrArg (fun v : Fin 6 → ℚ => (v i : ℝ))
    (field_equation_to_coordinates α β x h)
  by_cases hi0 : i = 0 <;> by_cases hi1 : i = 1 <;>
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, basisVector, Pi.single_apply, hi0, hi1] using hh

#print axioms multiplication_matrix
#print axioms field_norm_eq_det
#print axioms chart_norm_is_field_norm
#print axioms field_equation_to_coordinates
#print axioms field_equation_to_real_chart
end CandidateCyclotomicFieldReduction
