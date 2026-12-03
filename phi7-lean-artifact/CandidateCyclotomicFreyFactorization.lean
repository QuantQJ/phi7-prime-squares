import CandidateCyclotomicPrimeIdeal
import CandidateCyclotomicSquareDivisibility
import CandidateCyclotomicIdealGenerator
import CandidateCyclotomicBalancedFactorization

/-! An actual integral square factorization in Q(zeta_7), constructed from
p^2 dividing Phi_7(x). The prime ideal, its principal generator, and the
unit-balanced coefficient bound are all derived, not supplied as hypotheses. -/
namespace CandidateCyclotomicFreyFactorization
open CandidateCyclotomicPowerBasis CandidateCyclotomicFieldStructure
open CandidateCyclotomicPrimeIdeal NumberField Polynomial

/-- A prime-square divisor away from seven gives an integral square factor
whose beta factor has absolute field norm exactly p. -/
theorem exists_factorization (p : ℕ) [Fact (Nat.Prime p)] (hp7 : p ≠ 7)
    (x : ℤ) (hdiv : (p : ℤ) ^ 2 ∣ (cyclotomic 7 ℤ).eval x) :
    ∃ α β : 𝓞 K, β ≠ 0 ∧ |Algebra.norm ℚ (β : K)| = (p : ℚ) ∧
      (x : K) - zeta = (α : K) * (β : K) ^ 2 := by
  have hp : Nat.Prime p := Fact.out
  have hx : IsRootMod p x := isRootMod_of_dvd p x
    (dvd_trans (dvd_pow_self _ (by norm_num : 2 ≠ 0)) hdiv)
  let P := primeIdeal p x hx
  have hn : P.absNorm = p := primeIdeal_absNorm p x hx
  have hP : P ≠ ⊥ := by
    intro hz
    have hp0 : p = 0 := by simpa [hz] using hn.symm
    exact hp.ne_zero hp0
  have hroot : (cyclotomic 7 (𝓞 K)).eval zetaInteger = 0 :=
    (isRoot_cyclotomic_iff_charZero (by norm_num : 0 < 7)).mpr
      zeta_isPrimitiveRoot.toInteger_isPrimitiveRoot
  have ht := CandidateCyclotomicSquareDivisibility.zeta_sub_int_mem_square
    P zetaInteger x p hp hp7 (prime_mem_primeIdeal p x hx)
      (zeta_sub_int_mem_primeIdeal p x hx) hroot hdiv
  have ha : Ideal.span {(x : 𝓞 K) - zetaInteger} ≤ P ^ 2 := by
    apply (Ideal.span_singleton_le_iff_mem (P ^ 2)).mpr
    simpa only [neg_sub] using (P ^ 2).neg_mem ht
  obtain ⟨α, β, _, hβ, hnorm, he⟩ :=
    CandidateCyclotomicIdealGenerator.exists_linear_square_factor P hP p hn x zetaInteger ha
  exact ⟨α, β, hβ, hnorm, he⟩

/-- One positive constant bounds the beta power-basis coordinates uniformly
for every prime-square divisor away from seven. Alpha remains integral after
unit balancing, and the actual field factorization and norm are preserved. -/
theorem exists_uniform_balanced_factorization :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 7 →
      ∀ x : ℤ, (p : ℤ) ^ 2 ∣ (cyclotomic 7 ℤ).eval x →
      ∃ α β : 𝓞 K,
        |(Algebra.norm ℚ (β : K) : ℝ)| = (p : ℝ) ∧
        (x : K) - zeta = (α : K) * (β : K) ^ 2 ∧
        ∀ i : Fin 6, |(basis.repr (β : K) i : ℝ)| ≤
          C * (p : ℝ) ^ (1 / 6 : ℝ) := by
  obtain ⟨C, hC, hbal⟩ :=
    CandidateCyclotomicBalancedFactorization.exists_uniform_balanced_factorization
  refine ⟨C, hC, ?_⟩
  intro p hp hp7 x hdiv
  obtain ⟨a, b, _, hn, he⟩ := exists_factorization p hp7 x hdiv
  have hpR : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hnR : |(Algebra.norm ℚ (b : K) : ℝ)| = (p : ℝ) := by exact_mod_cast hn
  exact hbal a b x p hpR hnR he

end CandidateCyclotomicFreyFactorization

#print axioms CandidateCyclotomicFreyFactorization.exists_factorization
#print axioms CandidateCyclotomicFreyFactorization.exists_uniform_balanced_factorization
