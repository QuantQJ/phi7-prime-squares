import Mathlib

/-! Exact statement of the research target. The predicate is defined, not
asserted. A checked membership lemma ensures the count has its intended
arithmetic meaning; divisors give a finite search domain without a prime cap. -/
namespace CandidateTarget

open scoped BigOperators

def phiSeven (x : ℕ) : ℕ := ∑ i ∈ Finset.range 7, x ^ i

theorem phiSeven_pos (x : ℕ) : 0 < phiSeven x := by
  have h : x ^ 0 ≤ phiSeven x :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (x ^ i)) (by decide : 0 ∈ Finset.range 7)
  simpa using lt_of_lt_of_le (show 0 < x ^ 0 by simp) h

theorem phiSeven_eq_cyclotomic_eval (x : ℕ) :
    (phiSeven x : ℤ) = (Polynomial.cyclotomic 7 ℤ).eval (x : ℤ) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [Polynomial.cyclotomic_prime]
  simp [phiSeven, Polynomial.eval_finsetSum]

noncomputable def largePrimes (H x : ℕ) : Finset ℕ := by
  classical
  exact (phiSeven x).divisors.filter fun p =>
    Nat.Prime p ∧ (H : ℝ) ^ (5 / 2 - 1 / 100000 : ℝ) < (p : ℝ) ∧ p ^ 2 ∣ phiSeven x

theorem mem_largePrimes (H x p : ℕ) :
    p ∈ largePrimes H x ↔
      Nat.Prime p ∧ (H : ℝ) ^ (5 / 2 - 1 / 100000 : ℝ) < (p : ℝ) ∧ p ^ 2 ∣ phiSeven x := by
  classical
  simp only [largePrimes, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · exact fun h => h.2
  · intro h
    have hp : p ∣ p ^ 2 := ⟨p, by ring⟩
    exact ⟨⟨hp.trans h.2.2, Nat.ne_of_gt (phiSeven_pos x)⟩, h⟩

noncomputable def largePrimeCount (H : ℕ) : ℕ :=
  ∑ x ∈ Finset.Ioc H (2 * H), (largePrimes H x).card

/-- This is the proposed theorem's conclusion, not a theorem declaration.
No file in this build asserts this predicate. -/
def CandidatePowerSaving : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
    (largePrimeCount H : ℝ) ≤ C * (H : ℝ) ^ (1 - 1 / 20000 : ℝ)

#print axioms phiSeven_pos
#print axioms phiSeven_eq_cyclotomic_eval
#print axioms mem_largePrimes

end CandidateTarget
