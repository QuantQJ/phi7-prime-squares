import CandidateChartConeGeometry
import CandidateCyclotomicArithmeticPoint

/-! Actual cyclotomic factorization coordinates satisfy the transverse cone estimate
when their beta directions share a box with an admissible epsilon-zero center. -/
namespace CandidateArithmeticCone
open scoped NNReal
open MvPolynomial Metric CandidateChartCenterTransfer CandidateChartConeGeometry
open CandidateCyclotomicChartFormulas CandidateCyclotomicChartInstantiation
open CandidateCyclotomicPowerBasis CandidateCyclotomicFieldReduction
open CandidateCyclotomicArithmeticPoint CandidateBoxAssignment

/-- The five beta directions are bounded on the actual norm-separated center region. -/
theorem center_direction_bounded (j : Fin 6) (η : ℝ) (c : Fin 6 → ℝ)
    (hc : c ∈ normRegion j η) : ∀ i : Fin 5, |c i.succ| ≤ 1 := by
  intro i
  exact abs_le.mpr ⟨hc.1.1.1 i.succ, hc.1.1.2 i.succ⟩

/-- This derives the cone estimate from the field factorization and a beta-box label,
without assuming an alpha-ratio estimate or a Lipschitz bound. The constants depend
only on the fixed chart and its compact center region, not on the arithmetic point. -/
theorem factorization_same_box_cone (j k : Fin 6) (η m : ℝ) (hm : 0 < m) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ L : ℝ≥0,
      ∀ (M : ℕ), 0 < M → 1 / (M : ℝ) ≤ ρ →
      ∀ c ∈ centerSet (normRegion j η) (chartU j) k m,
      ∀ (α β : K) (x : ℚ) (U : ℝ), x ≠ 0 → coords β j ≠ 0 → coords α k ≠ 0 →
      β^2 * α = algebraMap ℚ K x - zeta →
      |(coords α k : ℝ)| ≤ U → |(x : ℝ)⁻¹| ≤ 1 / (M : ℝ) →
      boxIndex M (fun i : Fin 5 => point β j (x : ℝ)⁻¹ i.succ) =
        boxIndex M (fun i : Fin 5 => c i.succ) →
      ∀ i : Fin 6,
        |(coords α i : ℝ) - (coords α k : ℝ) *
          (eval c (chartP j i) / eval c (chartP j k))| ≤ U * (L : ℝ) / M := by
  obtain ⟨ρ, hρ, L, hL⟩ := cyclotomic_ratios_uniform_lipschitz j k η m hm
  refine ⟨ρ, hρ, L, ?_⟩
  intro M hM hwidth c hc α β x U hx hβ hα hfactor hsize hε hbox
  have hc0 : c 0 = 0 := normRegion_zero j η c hc.1
  have hycons : point β j (x : ℝ)⁻¹ =
      Fin.cons (x : ℝ)⁻¹ (fun i : Fin 5 => point β j (x : ℝ)⁻¹ i.succ) := by
    funext i
    exact Fin.cases (point_zero β j _) (fun _ => rfl) i
  have hccons : c = Fin.cons (0 : ℝ) (fun i : Fin 5 => c i.succ) := by
    funext i
    exact Fin.cases hc0 (fun _ => rfl) i
  have hdist : dist (point β j (x : ℝ)⁻¹) c ≤ 1 / (M : ℝ) := by
    rw [hycons, hccons]
    exact box_point_distance M hM _ _ _ hε hbox
  have hαR : (coords α k : ℝ) ≠ 0 := by exact_mod_cast hα
  have hrat := fun i => field_alpha_ratio_at_point α β x j i k hx hβ hfactor
  have hcone := cone_of_lipschitz_ratios _ _ ρ (1 / (M : ℝ)) U L hL
    c (point β j (x : ℝ)⁻¹) hc hdist hwidth (fun i => (coords α i : ℝ)) k hαR hsize hrat
  intro i
  simpa only [mul_one_div] using hcone i

#print axioms center_direction_bounded
#print axioms factorization_same_box_cone
end CandidateArithmeticCone
