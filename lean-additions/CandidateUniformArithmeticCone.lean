import CandidateArithmeticCone

namespace CandidateUniformArithmeticCone
open scoped NNReal BigOperators
open MvPolynomial Metric CandidateChartCenterTransfer CandidateChartConeGeometry
open CandidateCyclotomicChartFormulas CandidateCyclotomicChartInstantiation
open CandidateCyclotomicPowerBasis CandidateCyclotomicFieldReduction
open CandidateCyclotomicArithmeticPoint CandidateBoxAssignment CandidateArithmeticCone

/-- The arithmetic cone estimate has a single pair of constants across all charts. -/
theorem all_charts_factorization_cones (η : ℝ) (m : Fin 6 → ℝ) (hm : ∀ j, 0 < m j) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ L : ℝ≥0, ∀ j k : Fin 6,
      ∀ (M : ℕ), 0 < M → 1 / (M : ℝ) ≤ ρ →
      ∀ c ∈ centerSet (normRegion j η) (chartU j) k (m j),
      ∀ (α β : K) (x : ℚ) (U : ℝ), x ≠ 0 → coords β j ≠ 0 → coords α k ≠ 0 →
      β^2 * α = algebraMap ℚ K x - zeta →
      |(coords α k : ℝ)| ≤ U → |(x : ℝ)⁻¹| ≤ 1 / (M : ℝ) →
      boxIndex M (fun i : Fin 5 => point β j (x : ℝ)⁻¹ i.succ) =
        boxIndex M (fun i : Fin 5 => c i.succ) →
      ∀ i : Fin 6,
        |(coords α i : ℝ) - (coords α k : ℝ) *
          (eval c (chartP j i) / eval c (chartP j k))| ≤ U * (L : ℝ) / M := by
  classical
  choose r hr L hcone using fun j k : Fin 6 =>
    factorization_same_box_cone j k η (m j) (hm j)
  let S : Finset ℝ := Finset.univ.image (fun p : Fin 6 × Fin 6 => r p.1 p.2)
  have hS : S.Nonempty := Finset.Nonempty.image Finset.univ_nonempty _
  let ρ := S.min' hS
  have hρ : 0 < ρ := by
    obtain ⟨⟨j,k⟩, _, h⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
    change 0 < S.min' hS
    rw [← h]
    exact hr j k
  have hrle : ∀ j k, ρ ≤ r j k := by
    intro j k
    exact Finset.min'_le S (r j k) (Finset.mem_image.mpr ⟨(j,k), Finset.mem_univ _, rfl⟩)
  let LL : ℝ≥0 := ∑ j, ∑ k, L j k
  have hLle : ∀ j k, L j k ≤ LL := by
    intro j k
    calc
      L j k ≤ ∑ b, L j b := Finset.single_le_sum (fun b _ => zero_le) (Finset.mem_univ k)
      _ ≤ LL := Finset.single_le_sum (f := fun a : Fin 6 => ∑ b : Fin 6, L a b)
        (fun a _ => zero_le) (Finset.mem_univ j)
  refine ⟨ρ, hρ, LL, ?_⟩
  intro j k M hM hwidth c hc α β x U hx hβ hα hfactor hsize hε hbox i
  have h := hcone j k M hM (hwidth.trans (hrle j k)) c hc α β x U
    hx hβ hα hfactor hsize hε hbox i
  apply h.trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
  exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hLle j k))
    ((abs_nonneg _).trans hsize)

#print axioms all_charts_factorization_cones
end CandidateUniformArithmeticCone
