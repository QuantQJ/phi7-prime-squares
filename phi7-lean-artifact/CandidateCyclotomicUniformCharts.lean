import CandidateCyclotomicChartInstantiation

/-! Finite uniformity over all six beta charts and all six denominator
coordinates. The center thresholds, determinant constant, and shared eventual
height threshold are derived from the instantiated chart theorems. -/
namespace CandidateCyclotomicUniformCharts

open MvPolynomial Filter Topology
open CandidateCyclotomicChartFormulas CandidateChartCenterTransfer
open CandidateCyclotomicChartInstantiation CandidateWeightedDeterminant
open scoped BigOperators

/-- One determinant constant and one eventual height threshold suffice for all
36 explicit cyclotomic charts and every ordered column selection. The same
height threshold also ensures center transfer in all six beta charts. -/
theorem cyclotomic_all_charts_uniform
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
          (∀ i r, |y i r| ≤ H ^ (-coordinateWeight r)) →
          |Matrix.det (fun i t =>
            eval (fun r => eval (c+y i) (chartP j r) /
              eval (c+y i) (chartP j k)) (A (s t)) *
              eval (c+y i) (chartBeta j (l (s t))))| ≤
            C * H ^ (-(3816946891 / 5000 : ℝ))) := by
  classical
  have hall := fun j : Fin 6 => cyclotomic_chart_instantiated j η hη A hA l
  choose m hm hrest using hall
  have htransfer := Filter.eventually_all.mpr (fun j => (hrest j).1)
  choose C hC hbound using (fun j k => (hrest j).2 k)
  have hdet := Filter.eventually_all.mpr
    (fun j => Filter.eventually_all.mpr (hbound j))
  have hsum : 0 ≤ ∑ j, ∑ k, C j k :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => hC j k))
  have hle : ∀ j k, C j k ≤ ∑ a, ∑ b, C a b := by
    intro j k
    calc
      C j k ≤ ∑ b, C j b :=
        Finset.single_le_sum (fun b _ => hC j b) (Finset.mem_univ k)
      _ ≤ ∑ a, ∑ b, C a b :=
        Finset.single_le_sum
          (fun a _ => Finset.sum_nonneg (fun b _ => hC a b)) (Finset.mem_univ j)
  refine ⟨m, hm, ∑ j, ∑ k, C j k, hsum, ?_⟩
  filter_upwards [htransfer, hdet, eventually_ge_atTop (1 : ℝ)] with H ht hd hH
  refine ⟨ht, ?_⟩
  intro j k s c hc y hy
  exact (hd j k s c hc y hy).trans
    (mul_le_mul_of_nonneg_right (hle j k)
      (Real.rpow_nonneg (le_trans zero_le_one hH) _))

#print axioms cyclotomic_all_charts_uniform

end CandidateCyclotomicUniformCharts
