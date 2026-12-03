import CandidateCyclotomicFieldReduction

/-! Normalize an actual field factorization by a nonzero beta coordinate.
The real multiplication-matrix equation is derived, not assumed. -/
namespace CandidateCyclotomicNormalizedReduction
open CandidateCyclotomicPowerBasis CandidateCyclotomicFieldReduction
open CandidateRationalChartCoordinates CandidateCyclotomicChartFormulas Matrix

/-- Scalar cancellation in any rational field algebra. -/
theorem scalar_square_cancel {L : Type*} [Field L] [Algebra ℚ L]
    (a b : L) (r : ℚ) (hr : r ≠ 0) :
    (r⁻¹ • b)^2 * (r^2 • a) = b^2 * a := by
  have hR : algebraMap ℚ L r ≠ 0 := by
    intro hz
    apply hr
    exact (algebraMap ℚ L).injective (by simpa using hz)
  simp only [Algebra.smul_def, map_inv₀, map_pow]
  field_simp

/-- Scalar normalization cancels between beta squared and alpha. -/
theorem normalized_factorization (α β : K) (x r : ℚ) (hr : r ≠ 0)
    (h : β^2 * α = algebraMap ℚ K x - zeta) :
    (r⁻¹ • β)^2 * (r^2 • α) = algebraMap ℚ K x - zeta := by
  rw [scalar_square_cancel α β r hr]
  exact h

/-- The normalized jth beta coordinate is exactly one. -/
theorem normalized_beta_coordinate (β : K) (j : Fin 6)
    (hr : coords β j ≠ 0) :
    coords ((coords β j)⁻¹ • β) j = 1 := by
  simp only [coords, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact inv_mul_cancel₀ hr

/-- Derives the real chart matrix equation from the field factorization,
including the square of the beta-normalizing scalar on alpha. -/
theorem normalized_field_equation_to_real_chart
    (α β : K) (x : ℚ) (j : Fin 6) (hr : coords β j ≠ 0)
    (h : β^2 * α = algebraMap ℚ K x - zeta) :
    let r := coords β j
    let c := center j (coords (r⁻¹ • β))
    (evaluatedChartMatrix j c * evaluatedChartMatrix j c) *ᵥ
      (fun i => (r : ℝ)^2 * (coords α i : ℝ)) =
        (x : ℝ) • basisVector 0 - basisVector 1 := by
  dsimp only
  have hh := field_equation_to_real_chart j ((coords β j)^2 • α)
    ((coords β j)⁻¹ • β) x (normalized_beta_coordinate β j hr)
    (normalized_factorization α β x (coords β j) hr h)
  simpa [coords, map_smul, Rat.cast_mul, Rat.cast_pow] using hh

#print axioms scalar_square_cancel
#print axioms normalized_factorization
#print axioms normalized_beta_coordinate
#print axioms normalized_field_equation_to_real_chart
end CandidateCyclotomicNormalizedReduction
