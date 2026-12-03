import CandidateUnitBalancing
import CandidateEmbeddingCoefficientBound
import CandidateCyclotomicPowerBasis

/-!
A fixed coefficient bound for unit-balanced algebraic integers, derived from
Dirichlet unit balancing and the archimedean coefficient-map bound. The final
specialization gives the p^(1/6) estimate in the actual seventh cyclotomic field.
It does not assume or assert existence of a norm-p generator.
-/
namespace CandidateBalancedCoefficients

open NumberField
open scoped Classical

/-- Multiplication by an integral unit preserves the absolute field norm. -/
theorem abs_norm_unit_mul
    (K : Type*) [Field K] [NumberField K]
    (u : (𝓞 K)ˣ) (a : 𝓞 K) :
    |(Algebra.norm ℚ (((u : 𝓞 K) * a : 𝓞 K) : K) : ℝ)| =
      |(Algebra.norm ℚ (a : K) : ℝ)| := by
  have hu : |(Algebra.norm ℚ (u : K) : ℝ)| = 1 := by
    exact_mod_cast NumberField.Units.norm K u
  simp only [map_mul, Rat.cast_mul, abs_mul, hu, one_mul]

/-- A single positive constant works in any fixed rational basis, for every
nonzero algebraic integer and every positive admissible norm scale. -/
theorem exists_unit_coefficient_bound
    (K : Type*) [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : 𝓞 K, a ≠ 0 → ∀ t : ℝ, 0 < t →
      |(Algebra.norm ℚ (a : K) : ℝ)| ≤ t ^ Module.finrank ℚ K →
      ∃ u : (𝓞 K)ˣ,
        |(Algebra.norm ℚ (((u : 𝓞 K) * a : 𝓞 K) : K) : ℝ)| =
          |(Algebra.norm ℚ (a : K) : ℝ)| ∧
        ∀ i, |(b.repr (((u : 𝓞 K) * a : 𝓞 K) : K) i : ℝ)| ≤ C * t := by
  obtain ⟨B, hB, hemb⟩ := CandidateUnitBalancing.exists_unit_mixedEmbedding_norm_le_mul K
  obtain ⟨D, hD, hcoeff⟩ := CandidateEmbeddingCoefficientBound.exists_coefficient_bound K b
  refine ⟨max 1 (D * B), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro a ha t ht hn
  obtain ⟨u, hu⟩ := hemb a ha t ht hn
  refine ⟨u, abs_norm_unit_mul K u a, ?_⟩
  intro i
  calc
    _ ≤ D * ‖mixedEmbedding K (((u : 𝓞 K) * a : 𝓞 K) : K)‖ := hcoeff _ i
    _ ≤ D * (B * t) := mul_le_mul_of_nonneg_left hu hD
    _ = (D * B) * t := by ring
    _ ≤ max 1 (D * B) * t := mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le

/-- In the actual degree-six seventh cyclotomic field, every algebraic integer
of absolute norm p has a unit multiple with power-basis coefficients bounded
by one fixed constant times p^(1/6), while retaining absolute norm p. -/
theorem cyclotomic_seven_norm_p_coefficients :
    ∃ C : ℝ, 0 < C ∧ ∀ a : 𝓞 CandidateCyclotomicPowerBasis.K,
      ∀ p : ℝ, 0 < p →
      |(Algebra.norm ℚ (a : CandidateCyclotomicPowerBasis.K) : ℝ)| = p →
      ∃ u : (𝓞 CandidateCyclotomicPowerBasis.K)ˣ,
        |(Algebra.norm ℚ (((u : 𝓞 CandidateCyclotomicPowerBasis.K) * a :
          𝓞 CandidateCyclotomicPowerBasis.K) : CandidateCyclotomicPowerBasis.K) : ℝ)| = p ∧
        ∀ i : Fin 6,
          |(CandidateCyclotomicPowerBasis.basis.repr
            (((u : 𝓞 CandidateCyclotomicPowerBasis.K) * a :
              𝓞 CandidateCyclotomicPowerBasis.K) : CandidateCyclotomicPowerBasis.K) i : ℝ)| ≤
            C * p ^ (1 / 6 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_unit_coefficient_bound
    CandidateCyclotomicPowerBasis.K CandidateCyclotomicPowerBasis.basis
  refine ⟨C, hC, ?_⟩
  intro a p hp hnorm
  have ha : a ≠ 0 := by
    intro hz
    simp [hz] at hnorm
    linarith
  have ht : 0 < p ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hp _
  have hpow : (p ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = p := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have hscale : |(Algebra.norm ℚ (a : CandidateCyclotomicPowerBasis.K) : ℝ)| ≤
      (p ^ (1 / 6 : ℝ)) ^ Module.finrank ℚ CandidateCyclotomicPowerBasis.K := by
    rw [CandidateCyclotomicPowerBasis.finrank_K, hpow, hnorm]
  obtain ⟨u, hnu, hcu⟩ := hbound a ha _ ht hscale
  exact ⟨u, hnu.trans hnorm, hcu⟩

#print axioms abs_norm_unit_mul
#print axioms exists_unit_coefficient_bound
#print axioms cyclotomic_seven_norm_p_coefficients
end CandidateBalancedCoefficients
