import CandidateCyclotomicChartInstantiation
import CandidateChartArithmeticCoordinates
import CandidateCyclotomicChartEvaluation

/-! The arithmetic multiplication-matrix equation implies the exact normalized
ratios and the maximal-coordinate hypotheses used for admissible centers.
The field factorization and unit balancing are not silently assumed proved.
With normalized b=beta/beta_j, the vector a in the matrix equation is
beta_j^2 times the raw alpha vector; the last theorem makes this scaling explicit. -/
namespace CandidateCyclotomicArithmeticChartBridge
open Matrix MvPolynomial Filter Topology
open CandidateCyclotomicChartFormulas CandidateCyclotomicChartInstantiation
open CandidateChartCenterTransfer

/-- Coordinate ratios derived from the explicit multiplication equation. -/
theorem arithmetic_coordinate_ratio
    (j : Fin 6) (c a : Fin 6 → ℝ) (x : ℝ)
    (hN : eval c (chartNorm j) ≠ 0) (hx : x ≠ 0)
    (h : (evaluatedChartMatrix j c * evaluatedChartMatrix j c) *ᵥ a =
      x • basisVector 0 - basisVector 1) (i k : Fin 6) :
    a i / a k =
      (eval c (chartU j i) + x⁻¹ * eval c (chartV j i)) /
      (eval c (chartU j k) + x⁻¹ * eval c (chartV j k)) := by
  exact CandidateChartArithmeticCoordinates.coordinate_ratio a
    (fun i => eval c (chartU j i)) (fun i => eval c (chartV j i))
    (eval c (chartNorm j)) x hN hx
    (evaluated_chart_numerator_identity j c a x h) i k

/-- A maximal arithmetic coordinate is maximal for the actual chart numerator. -/
theorem arithmetic_maximal_coordinate
    (j : Fin 6) (c a : Fin 6 → ℝ) (x : ℝ)
    (hN : eval c (chartNorm j) ≠ 0) (hx : x ≠ 0)
    (h : (evaluatedChartMatrix j c * evaluatedChartMatrix j c) *ᵥ a =
      x • basisVector 0 - basisVector 1) (k : Fin 6)
    (hk : ∀ i, |a i| ≤ |a k|) :
    ∀ i, |eval c (chartU j i) + x⁻¹ * eval c (chartV j i)| ≤
      |eval c (chartU j k) + x⁻¹ * eval c (chartV j k)| := by
  exact CandidateChartArithmeticCoordinates.maximal_chart_coordinate a
    (fun i => eval c (chartU j i)) (fun i => eval c (chartV j i))
    (eval c (chartNorm j)) x hN hx
    (evaluated_chart_numerator_identity j c a x h) k hk

/-- Under the explicit norm-region and arithmetic equation hypotheses, the
chosen maximal arithmetic coordinate produces an admissible center at all
sufficiently large heights. No denominator lower bound is assumed. -/
theorem arithmetic_centers_admissible
    (j : Fin 6) (η : ℝ) (hη : 0 < η) :
    ∃ m > 0, ∀ᶠ H : ℝ in atTop,
      ∀ c ∈ normRegion j η, ∀ a : Fin 6 → ℝ, ∀ x : ℝ, H ≤ x →
      (evaluatedChartMatrix j c * evaluatedChartMatrix j c) *ᵥ a =
        x • basisVector 0 - basisVector 1 →
      ∀ k : Fin 6, (∀ i, |a i| ≤ |a k|) →
      c ∈ centerSet (normRegion j η) (chartU j) k m := by
  obtain ⟨m, hm, hcenters⟩ := cyclotomic_center_transfer j η hη
  refine ⟨m, hm, ?_⟩
  filter_upwards [hcenters, eventually_ge_atTop (1 : ℝ)] with H hH hHone
  intro c hc a x hx h k hk
  have hHpos : 0 < H := by linarith
  have hxpos : 0 < x := hHpos.trans_le hx
  have hsmall : |x⁻¹| ≤ 1 / H := by
    rw [abs_of_pos (inv_pos.mpr hxpos)]
    simpa only [one_div] using one_div_le_one_div_of_le hHpos hx
  exact hH c hc x⁻¹ hsmall k
    (arithmetic_maximal_coordinate j c a x
      (normRegion_norm_ne_zero j η hη c hc) hxpos.ne' h k hk)

/-- The arithmetic ratios are the evaluations of the actual six-variable
chart polynomials at epsilon=1/x, not merely formal expressions at zero. -/
theorem arithmetic_ratio_at_chart_point
    (j : Fin 6) (z a : Fin 6 → ℝ) (x : ℝ)
    (hz : z 0 = x⁻¹)
    (hN : eval (Function.update z 0 0) (chartNorm j) ≠ 0) (hx : x ≠ 0)
    (h : (evaluatedChartMatrix j (Function.update z 0 0) *
      evaluatedChartMatrix j (Function.update z 0 0)) *ᵥ a =
      x • basisVector 0 - basisVector 1) (i k : Fin 6) :
    a i / a k = eval z (chartP j i) / eval z (chartP j k) := by
  rw [CandidateCyclotomicChartEvaluation.eval_chartP_reset,
    CandidateCyclotomicChartEvaluation.eval_chartP_reset, hz]
  exact arithmetic_coordinate_ratio j (Function.update z 0 0) a x hN hx h i k

/-- For normalized beta coordinates the matrix equation uses r^2 times alpha,
where r is the nonzero beta normalization coordinate. This scaling cancels
from the normalized alpha ratios. -/
theorem arithmetic_alpha_ratio_at_chart_point
    (j : Fin 6) (z α : Fin 6 → ℝ) (x r : ℝ) (hr : r ≠ 0)
    (hz : z 0 = x⁻¹)
    (hN : eval (Function.update z 0 0) (chartNorm j) ≠ 0) (hx : x ≠ 0)
    (h : (evaluatedChartMatrix j (Function.update z 0 0) *
      evaluatedChartMatrix j (Function.update z 0 0)) *ᵥ (fun i => r^2 * α i) =
      x • basisVector 0 - basisVector 1) (i k : Fin 6) :
    α i / α k = eval z (chartP j i) / eval z (chartP j k) := by
  have hh := arithmetic_ratio_at_chart_point j z (fun i => r^2 * α i) x hz hN hx h i k
  simpa only [mul_div_mul_left _ _ (pow_ne_zero 2 hr)] using hh

#print axioms arithmetic_coordinate_ratio
#print axioms arithmetic_maximal_coordinate
#print axioms arithmetic_centers_admissible
#print axioms arithmetic_ratio_at_chart_point
#print axioms arithmetic_alpha_ratio_at_chart_point
end CandidateCyclotomicArithmeticChartBridge
