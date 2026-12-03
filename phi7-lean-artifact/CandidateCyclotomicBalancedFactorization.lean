import CandidateBalancedCoefficients

/-! Unit balancing preserves an integral square factorization after multiplying
alpha by the inverse square of the same unit. The bound is uniform in the
prime and in both algebraic integers. -/
namespace CandidateCyclotomicBalancedFactorization
open CandidateCyclotomicPowerBasis NumberField

theorem unit_adjust_square {R : Type*} [CommRing R] (u : Rˣ) (a b : R) :
    (a * ((↑(u⁻¹) : R) ^ 2)) * ((↑u : R) * b) ^ 2 = a * b ^ 2 := by
  calc
    _ = a * (((↑(u⁻¹) : R) * (↑u : R)) ^ 2) * b ^ 2 := by ring
    _ = a * b ^ 2 := by simp

/-- A fixed constant balances every norm-p square factorization in the
constructed cyclotomic field, retaining integral alpha and beta. -/
theorem exists_uniform_balanced_factorization :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : 𝓞 K) (x : ℤ) (p : ℝ), 0 < p →
      |(Algebra.norm ℚ (b : K) : ℝ)| = p →
      (x : K) - zeta = (a : K) * (b : K) ^ 2 →
      ∃ α β : 𝓞 K,
        |(Algebra.norm ℚ (β : K) : ℝ)| = p ∧
        (x : K) - zeta = (α : K) * (β : K) ^ 2 ∧
        ∀ i : Fin 6, |(basis.repr (β : K) i : ℝ)| ≤ C * p ^ (1 / 6 : ℝ) := by
  obtain ⟨C, hC, hbal⟩ := CandidateBalancedCoefficients.cyclotomic_seven_norm_p_coefficients
  refine ⟨C, hC, ?_⟩
  intro a b x p hp hn he
  obtain ⟨u, hu, hc⟩ := hbal b p hp hn
  refine ⟨a * ((↑(u⁻¹) : 𝓞 K) ^ 2), (↑u : 𝓞 K) * b, hu, ?_, hc⟩
  rw [he]
  have hh := congrArg (fun r : 𝓞 K => (r : K)) (unit_adjust_square u a b)
  simpa only [map_mul, map_pow] using hh.symm

end CandidateCyclotomicBalancedFactorization

#print axioms CandidateCyclotomicBalancedFactorization.unit_adjust_square
#print axioms CandidateCyclotomicBalancedFactorization.exists_uniform_balanced_factorization
