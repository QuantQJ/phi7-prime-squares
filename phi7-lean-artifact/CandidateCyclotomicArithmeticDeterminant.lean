import CandidateCyclotomicUniformCharts
import CandidateCyclotomicArithmeticChartBridge

/-! The all-chart determinant bound for actual normalized arithmetic coordinate
rows. The multiplication-matrix equation, beta coordinate identification, and
box placement are explicit inputs; no determinant estimate is assumed. -/
namespace CandidateCyclotomicArithmeticDeterminant

open Matrix MvPolynomial Filter Topology
open CandidateCyclotomicChartFormulas CandidateChartCenterTransfer
open CandidateCyclotomicChartInstantiation CandidateWeightedDeterminant
open CandidateCyclotomicArithmeticChartBridge
open scoped BigOperators

/-- Uniformly in all 36 charts and column selections, arithmetic alpha/beta
rows obey the weighted determinant estimate. The arithmetic field reduction
must supply the displayed coordinate equations and placement in the boxes.
The same center thresholds also satisfy the returned center-transfer clause. -/
theorem arithmetic_normalized_det_bound_all_charts
    {ι : Type*} [Fintype ι]
    (η : ℝ) (hη : 0 < η)
    (A : ι → MvPolynomial (Fin 6) ℝ)
    (hA : ∀ t, (A t).IsHomogeneous 19) (l : ι → Fin 6) :
    ∃ m : Fin 6 → ℝ, (∀ j, 0 < m j) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℝ in atTop,
        (∀ j : Fin 6, ∀ c ∈ normRegion j η, ∀ ε : ℝ, |ε| ≤ 1 / H →
          ∀ k : Fin 6,
          (∀ i, |eval c (chartU j i) + ε * eval c (chartV j i)| ≤
            |eval c (chartU j k) + ε * eval c (chartV j k)|) →
          c ∈ centerSet (normRegion j η) (chartU j) k (m j)) ∧
        (∀ j k : Fin 6, ∀ s : Fin 212520 → ι,
        ∀ c ∈ centerSet (normRegion j η) (chartU j) k (m j),
        ∀ y : Fin 212520 → Fin 6 → ℝ,
        (∀ i v, |y i v| ≤ H ^ (-coordinateWeight v)) →
        ∀ z α β : Fin 212520 → Fin 6 → ℝ,
        ∀ x r : Fin 212520 → ℝ,
        (∀ i, z i = c + y i) →
        (∀ i, r i ≠ 0) → (∀ i, x i ≠ 0) →
        (∀ i, z i 0 = (x i)⁻¹) →
        (∀ i, eval (Function.update (z i) 0 0) (chartNorm j) ≠ 0) →
        (∀ i, (evaluatedChartMatrix j (Function.update (z i) 0 0) *
          evaluatedChartMatrix j (Function.update (z i) 0 0)) *ᵥ
            (fun v => (r i)^2 * α i v) =
          x i • basisVector 0 - basisVector 1) →
        (∀ i v, β i v / r i = eval (z i) (chartBeta j v)) →
        |Matrix.det (fun i t =>
          eval (fun v => α i v / α i k) (A (s t)) *
            (β i (l (s t)) / r i))| ≤
          C * H ^ (-(3816946891 / 5000 : ℝ))) := by
  obtain ⟨m, hm, C, hC, hbound⟩ :=
    CandidateCyclotomicUniformCharts.cyclotomic_all_charts_uniform η hη A hA l
  refine ⟨m, hm, C, hC, ?_⟩
  filter_upwards [hbound] with H hH
  refine ⟨hH.1, ?_⟩
  intro j k s c hc y hy z α β x r hz hr hx hε hN heq hβ
  have hrat : ∀ i v, α i v / α i k =
      eval (z i) (chartP j v) / eval (z i) (chartP j k) := by
    intro i v
    exact arithmetic_alpha_ratio_at_chart_point j (z i) (α i) (x i) (r i)
      (hr i) (hε i) (hN i) (hx i) (heq i) v k
  have hmat : (fun i t => eval (fun v => α i v / α i k) (A (s t)) *
      (β i (l (s t)) / r i)) =
      (fun i t => eval (fun v => eval (c+y i) (chartP j v) /
        eval (c+y i) (chartP j k)) (A (s t)) *
          eval (c+y i) (chartBeta j (l (s t)))) := by
    funext i t
    simp_rw [hrat i, hβ i, hz i]
  rw [hmat]
  exact hH.2 j k s c hc y hy

#print axioms arithmetic_normalized_det_bound_all_charts

end CandidateCyclotomicArithmeticDeterminant
