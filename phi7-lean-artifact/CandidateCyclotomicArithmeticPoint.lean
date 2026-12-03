import CandidateCyclotomicNormalizedReduction
import CandidateCyclotomicArithmeticChartBridge

/-! Actual six-variable chart points built from normalized field coordinates.
The epsilon coordinate is replaced by 1/x; all beta coordinates stay fixed. -/
namespace CandidateCyclotomicArithmeticPoint
open CandidateCyclotomicPowerBasis CandidateCyclotomicFieldReduction
open CandidateCyclotomicNormalizedReduction CandidateRationalChartCoordinates
open CandidateCyclotomicChartFormulas CandidateCyclotomicChartEvaluation
open CandidateCyclotomicArithmeticChartBridge MvPolynomial Matrix

noncomputable def point (β : K) (j : Fin 6) (ε : ℝ) : Fin 6 → ℝ :=
  Function.update (center j (coords ((coords β j)⁻¹ • β))) 0 ε

theorem point_zero (β : K) (j : Fin 6) (ε : ℝ) : point β j ε 0 = ε := by
  simp [point]

theorem reset_point (β : K) (j : Fin 6) (ε : ℝ) :
    Function.update (point β j ε) 0 0 = center j (coords ((coords β j)⁻¹ • β)) := by
  ext k
  by_cases hk : k = 0
  · subst k
    simp [point, center_zero]
  · simp [point, Function.update_of_ne hk]

theorem eval_beta_point (β : K) (j i : Fin 6) (ε : ℝ) (hr : coords β j ≠ 0) :
    eval (point β j ε) (chartBeta j i) = (coords β i : ℝ) / (coords β j : ℝ) := by
  have hh : ∀ k : Fin 6, k ≠ 0 → point β j ε k =
      center j (coords ((coords β j)⁻¹ • β)) k := by
    intro k hk
    simp [point, Function.update_of_ne hk]
  rw [eval_chartBeta_congr j i _ _ hh,
    eval_chartBeta_center j i _ (normalized_beta_coordinate β j hr)]
  simp [coords, map_smul, div_eq_mul_inv, mul_comm]

theorem norm_reset_point_ne_zero (β : K) (j : Fin 6) (ε : ℝ)
    (hr : coords β j ≠ 0) :
    eval (Function.update (point β j ε) 0 0) (chartNorm j) ≠ 0 := by
  rw [reset_point, chart_norm_is_field_norm j _ (normalized_beta_coordinate β j hr)]
  have hβ : β ≠ 0 := by
    intro hz
    apply hr
    simp [coords, hz]
  have hn : Algebra.norm ℚ ((coords β j)⁻¹ • β) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (smul_ne_zero (inv_ne_zero hr) hβ)
  exact_mod_cast hn

/-- Actual field-factorization coordinates evaluate to the chart ratios. -/
theorem field_alpha_ratio_at_point
    (α β : K) (x : ℚ) (j i k : Fin 6) (hx : x ≠ 0) (hr : coords β j ≠ 0)
    (h : β ^ 2 * α = algebraMap ℚ K x - zeta) :
    (coords α i : ℝ) / (coords α k : ℝ) =
      eval (point β j (x : ℝ)⁻¹) (chartP j i) /
      eval (point β j (x : ℝ)⁻¹) (chartP j k) := by
  have hrR : (coords β j : ℝ) ≠ 0 := by exact_mod_cast hr
  have hxR : (x : ℝ) ≠ 0 := by exact_mod_cast hx
  apply arithmetic_alpha_ratio_at_chart_point j (point β j (x : ℝ)⁻¹)
    (fun v => (coords α v : ℝ)) (x : ℝ) (coords β j : ℝ) hrR
    (point_zero _ _ _) (norm_reset_point_ne_zero β j _ hr) hxR
  rw [reset_point]
  exact normalized_field_equation_to_real_chart α β x j hr h

#print axioms point_zero
#print axioms reset_point
#print axioms eval_beta_point
#print axioms norm_reset_point_ne_zero
#print axioms field_alpha_ratio_at_point
end CandidateCyclotomicArithmeticPoint
