import CandidateOccupiedBoxes
import CandidateUniformConeGeometry
import CandidateCyclotomicArithmeticChartBridge

namespace CandidateWeightedArithmeticCone
open CandidateOccupiedBoxes CandidateWeightedDeterminant
open CandidateChartConeGeometry CandidateUniformConeGeometry
open CandidateCyclotomicChartFormulas CandidateCyclotomicChartInstantiation
open CandidateChartCenterTransfer CandidateCyclotomicArithmeticChartBridge
open MvPolynomial Matrix Filter Topology
open scoped NNReal

/-- The anisotropic box bound controls the full chart distance. -/
theorem weighted_distance (H : ℝ) (hH : 1 ≤ H) (y c : Fin 6 → ℝ)
    (hy : ∀ v, |(y - c) v| ≤ H ^ (-coordinateWeight v)) :
    dist y c ≤ H ^ (-(3331 / 20000 : ℝ)) := by
  apply (dist_pi_le_iff (Real.rpow_nonneg (by linarith) _)).mpr
  intro v
  have hw : -(coordinateWeight v) ≤ -(3331 / 20000 : ℝ) := by
    unfold coordinateWeight
    split_ifs <;> norm_num
  have hv : dist (y v) (c v) ≤ H ^ (-coordinateWeight v) := by
    simpa only [Real.dist_eq, Pi.sub_apply] using hy v
  exact hv.trans (Real.rpow_le_rpow_of_exponent_le hH hw)

/-- For the same weighted boxes used in minor vanishing, derive transverse alpha
cones from the actual multiplication equation. The constants are uniform over all
36 charts and all centers; only the radial size U remains an input. -/
theorem weighted_arithmetic_cones (η : ℝ) (m : Fin 6 → ℝ) (hm : ∀ j, 0 < m j) :
    ∃ L : ℝ≥0, ∀ᶠ H : ℝ in atTop,
    ∀ (j k : Fin 6) (c point a : Fin 6 → ℝ) (x r U : ℝ),
    c ∈ centerSet (normRegion j η) (chartU j) k (m j) →
    (∀ v, |(point - c) v| ≤ H ^ (-coordinateWeight v)) →
    r ≠ 0 → x ≠ 0 → a k ≠ 0 →
    point 0 = x⁻¹ →
    eval (zeroCenter point) (chartNorm j) ≠ 0 →
    (evaluatedChartMatrix j (zeroCenter point) *
      evaluatedChartMatrix j (zeroCenter point)) *ᵥ (fun i => r^2 * a i) =
        x • basisVector 0 - basisVector 1 →
    |a k| ≤ U →
    ∀ i, |a i - a k * (eval c (chartP j i) / eval c (chartP j k))| ≤
      U * (L : ℝ) * H ^ (-(3331 / 20000 : ℝ)) := by
  obtain ⟨ρ, hρ, L, hL⟩ := all_charts_uniform_lipschitz η m hm
  have hsmall : ∀ᶠ H : ℝ in atTop, H ^ (-(3331 / 20000 : ℝ)) ≤ ρ :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3331 / 20000)).eventually
      (eventually_le_nhds hρ)
  refine ⟨L, ?_⟩
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with H hsmallH hH
  intro j k c point a x r U hc hdisp hr hx ha hpoint hnorm heq hsize
  apply cone_of_lipschitz_ratios _ _ ρ (H ^ (-(3331 / 20000 : ℝ))) U L
    (hL j k) c point hc (weighted_distance H hH point c hdisp) hsmallH a k ha hsize
  intro i
  exact arithmetic_alpha_ratio_at_chart_point j point a x r hr hpoint hnorm hx heq i k

#print axioms weighted_distance
#print axioms weighted_arithmetic_cones
end CandidateWeightedArithmeticCone
