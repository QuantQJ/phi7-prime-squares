import Mathlib

/-! Normalization and maximal-coordinate transfer from the exact arithmetic
coordinate identity. The identity is supplied by the adjugate construction. -/
namespace CandidateChartArithmeticCoordinates

/-- The exact scalar relating arithmetic alpha coordinates to chart numerators. -/
theorem coordinate_scalar
    (a U V : Fin 6 → ℝ) (N x : ℝ) (hN : N ≠ 0) (hx : x ≠ 0)
    (h : ∀ i, N ^ 2 * a i = x * U i + V i) (i : Fin 6) :
    a i = (x / N ^ 2) * (U i + x⁻¹ * V i) := by
  have hi := h i
  field_simp
  nlinarith

/-- The coordinate chosen maximal for alpha is also maximal for the chart
numerator, without assuming that it remains maximal at epsilon zero. -/
theorem maximal_chart_coordinate
    (a U V : Fin 6 → ℝ) (N x : ℝ) (hN : N ≠ 0) (hx : x ≠ 0)
    (h : ∀ i, N ^ 2 * a i = x * U i + V i) (k : Fin 6)
    (hk : ∀ i, |a i| ≤ |a k|) :
    ∀ i, |U i + x⁻¹ * V i| ≤ |U k + x⁻¹ * V k| := by
  intro i
  have hi := hk i
  rw [coordinate_scalar a U V N x hN hx h i,
    coordinate_scalar a U V N x hN hx h k, abs_mul, abs_mul] at hi
  exact (mul_le_mul_iff_right₀ (abs_pos.mpr (div_ne_zero hx (pow_ne_zero _ hN)))).mp hi

/-- Normalizing arithmetic coordinates gives exactly the rational chart ratios. -/
theorem coordinate_ratio
    (a U V : Fin 6 → ℝ) (N x : ℝ) (hN : N ≠ 0) (hx : x ≠ 0)
    (h : ∀ i, N ^ 2 * a i = x * U i + V i) (i k : Fin 6) :
    a i / a k = (U i + x⁻¹ * V i) / (U k + x⁻¹ * V k) := by
  rw [coordinate_scalar a U V N x hN hx h i,
    coordinate_scalar a U V N x hN hx h k]
  exact mul_div_mul_left _ _ (div_ne_zero hx (pow_ne_zero _ hN))

#print axioms coordinate_scalar
#print axioms maximal_chart_coordinate
#print axioms coordinate_ratio
end CandidateChartArithmeticCoordinates
