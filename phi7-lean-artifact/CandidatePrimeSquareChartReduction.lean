import CandidateCyclotomicFreyFactorization
import CandidateBalancedNormRegion
import CandidateCyclotomicArithmeticPoint

/-! Arithmetic prime-square divisibility produces actual normalized chart data
with one fixed coefficient bound and one fixed norm-separated center region.
No ideal, field-basis, balancing, or matrix equation is an input hypothesis. -/
namespace CandidatePrimeSquareChartReduction
open CandidateCyclotomicPowerBasis CandidateCyclotomicFieldReduction
open CandidateRationalChartCoordinates CandidateCyclotomicChartInstantiation
open CandidateCyclotomicChartFormulas CandidateCyclotomicArithmeticPoint
open CandidateBalancedNormRegion NumberField Polynomial MvPolynomial

/-- The complete arithmetic-to-chart reduction, uniform in p and x. Ratios
use field division, so the identities are also stated at zero denominators. -/
theorem exists_uniform_prime_square_chart :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 7 →
      ∀ x : ℤ, 0 < x → (p : ℤ) ^ 2 ∣ (Polynomial.cyclotomic 7 ℤ).eval x →
      ∃ (α β : 𝓞 K) (j : Fin 6),
        |(Algebra.norm ℚ (β : K) : ℝ)| = (p : ℝ) ∧
        (x : K) - zeta = (α : K) * (β : K) ^ 2 ∧
        (∀ i : Fin 6, |(coords (β : K) i : ℝ)| ≤ C * (p : ℝ) ^ (1 / 6 : ℝ)) ∧
        (∀ i : Fin 6, |(coords (β : K) i : ℝ)| ≤ |(coords (β : K) j : ℝ)|) ∧
        coords (β : K) j ≠ 0 ∧
        center j (coords ((coords (β : K) j)⁻¹ • (β : K))) ∈ normRegion j ((C ^ 6)⁻¹) ∧
        (∀ i : Fin 6,
          eval (point (β : K) j (x : ℝ)⁻¹) (chartBeta j i) =
            (coords (β : K) i : ℝ) / (coords (β : K) j : ℝ)) ∧
        (∀ i k : Fin 6,
          (coords (α : K) i : ℝ) / (coords (α : K) k : ℝ) =
            eval (point (β : K) j (x : ℝ)⁻¹) (chartP j i) /
              eval (point (β : K) j (x : ℝ)⁻¹) (chartP j k)) := by
  classical
  obtain ⟨C, hC, hfac⟩ :=
    CandidateCyclotomicFreyFactorization.exists_uniform_balanced_factorization
  refine ⟨C, hC, ?_⟩
  intro p hp hp7 x hx hdiv
  obtain ⟨α, β, hn, he, hc⟩ := hfac p hp7 x hdiv
  have hpR : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hβ : (β : K) ≠ 0 := by
    intro hz
    simp [hz] at hn
    linarith
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin 6 => |(coords (β : K) i : ℝ)|) (by simp)
  have hj' : ∀ i : Fin 6, |(coords (β : K) i : ℝ)| ≤ |(coords (β : K) j : ℝ)| :=
    fun i => hj i (Finset.mem_univ i)
  have hr := maximal_coordinate_ne_zero (β : K) hβ j hj'
  have hc' : ∀ i : Fin 6, |(coords (β : K) i : ℝ)| ≤ C * (p : ℝ) ^ (1 / 6 : ℝ) := hc
  refine ⟨α, β, j, hn, he, hc', hj', hr,
    balanced_center_mem_normRegion (β : K) p C hpR hC hn hc' j hj', ?_, ?_⟩
  · intro i
    exact eval_beta_point (β : K) j i (x : ℝ)⁻¹ hr
  · intro i k
    have hxQ : (x : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
    have hf : (β : K) ^ 2 * (α : K) = algebraMap ℚ K (x : ℚ) - zeta := by
      calc
        _ = (α : K) * (β : K) ^ 2 := mul_comm _ _
        _ = _ := by simpa only [map_intCast] using he.symm
    simpa only [Rat.cast_intCast] using
      field_alpha_ratio_at_point (α : K) (β : K) (x : ℚ) j i k hxQ hr hf

end CandidatePrimeSquareChartReduction

#print axioms CandidatePrimeSquareChartReduction.exists_uniform_prime_square_chart
