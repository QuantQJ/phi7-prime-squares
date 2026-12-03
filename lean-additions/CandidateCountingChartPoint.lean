import CandidateArithmeticRadial
import CandidateLeadingChart

namespace CandidateCountingChartPoint
open Matrix MvPolynomial Polynomial NumberField
open CandidateCyclotomicPowerBasis CandidateCyclotomicFieldReduction
open CandidateCyclotomicFieldStructure CandidateCyclotomicPrimeIdeal
open CandidateRationalChartCoordinates CandidateCyclotomicChartFormulas
open CandidateCyclotomicArithmeticPoint CandidateCyclotomicChartInstantiation
open CandidateCyclotomicNormalizedReduction CandidateArithmeticRadial CandidateLeadingChart
open scoped BigOperators

/-- An actual prime-square pair supplies both chart indices, integral coordinates,
all chart equations, the denominator bound, and the counting radial bound.
At H >= 8 no exceptional-prime hypothesis is needed. -/
theorem exists_counting_chart_point :
    ∃ C : ℝ, 0 < C ∧ ∃ S : ℝ, 0 < S ∧ ∃ T : ℝ, 0 < T ∧ ∀ H : ℝ, 8 ≤ H →
      ∀ (p : ℕ) [Fact (Nat.Prime p)], ∀ x : ℤ, H < x → (x : ℝ) ≤ 2 * H →
      H ^ (249999 / 100000 : ℝ) ≤ p → (p : ℤ) ^ 2 ∣ (Polynomial.cyclotomic 7 ℤ).eval x →
      ∃ (a b : Fin 6 → ℤ) (j k : Fin 6) (z : Fin 6 → ℝ),
        (x : K) - zeta = (∑ i : Fin 6, (a i : K) * zeta ^ i.val) *
          (∑ i : Fin 6, (b i : K) * zeta ^ i.val) ^ 2 ∧
        |(Algebra.norm ℚ (∑ i : Fin 6, (b i : K) * zeta ^ i.val) : ℝ)| = (p : ℝ) ∧
        b j ≠ 0 ∧ a k ≠ 0 ∧ (∀ i, |(a i : ℝ)| ≤ |(a k : ℝ)|) ∧
        z 0 = (x : ℝ)⁻¹ ∧
        Function.update z 0 0 ∈ normRegion j ((C ^ 6)⁻¹) ∧
        eval (Function.update z 0 0) (chartNorm j) ≠ 0 ∧
        (evaluatedChartMatrix j (Function.update z 0 0) *
          evaluatedChartMatrix j (Function.update z 0 0)) *ᵥ
            (fun v => ((b j : ℤ) : ℝ) ^ 2 * ((a v : ℤ) : ℝ)) =
          ((x : ℤ) : ℝ) • basisVector 0 - basisVector 1 ∧
        (∀ v, ((b v : ℤ) : ℝ) / ((b j : ℤ) : ℝ) = eval z (chartBeta j v)) ∧
        (∀ k, |((a k : ℤ) : ℝ)| ^ 19 * |((b j : ℤ) : ℝ)| ≤
          S * H ^ (3807715527 / 5000 / 212520 : ℝ) ∧
          |(a k : ℝ)| ≤ T * H ^ (50001 / 300000 : ℝ)) := by
  obtain ⟨C, hC, S, hS, T, hT, hpoints⟩ := exists_arithmetic_point_with_radial
  refine ⟨C, hC, S, hS, T, hT, ?_⟩
  intro H hH p _ x hxl hxu hpH hdiv
  have hHone : 1 ≤ H := by linarith
  obtain ⟨a, b, j, z, hf, hn, hb, ha, hz, hr, hnorm, hmat, hbeta, hsize⟩ :=
    hpoints H hHone p (large_prime_ne_seven H hH p hpH) x hxl hxu hpH hdiv
  obtain ⟨k, hk, hmax⟩ := exists_maximal_nonzero a ha
  exact ⟨a, b, j, k, z, hf, hn, hb, hk, hmax, hz, hr, hnorm, hmat, hbeta, hsize⟩

/-- Convert the real radial estimate to the integer interval used in the count. -/
theorem radial_integer_bound (a : ℤ) (R : ℝ) (ha : |(a : ℝ)| ≤ R) :
    |a| ≤ (⌈R⌉₊ : ℤ) := by
  have hh : |(a : ℝ)| ≤ (⌈R⌉₊ : ℝ) := ha.trans (Nat.le_ceil R)
  exact_mod_cast hh

#print axioms exists_counting_chart_point
#print axioms radial_integer_bound
end CandidateCountingChartPoint
