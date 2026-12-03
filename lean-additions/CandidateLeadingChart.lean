import Mathlib

namespace CandidateLeadingChart

/-- Choose a nonzero leading coordinate without an extra chart hypothesis. -/
theorem exists_maximal_nonzero (a : Fin 6 → ℤ) (ha : ∃ i, a i ≠ 0) :
    ∃ k, a k ≠ 0 ∧ ∀ i, |(a i : ℝ)| ≤ |(a k : ℝ)| := by
  classical
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin 6 => |(a i : ℝ)|) Finset.univ_nonempty
  refine ⟨k, ?_, fun i => hk i (Finset.mem_univ i)⟩
  obtain ⟨i, hi⟩ := ha
  intro hz
  have hh := hk i (Finset.mem_univ i)
  rw [hz, Int.cast_zero, abs_zero] at hh
  have he : (a i : ℝ) = 0 := abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
  exact hi (by exact_mod_cast he)

/-- Above height eight the prime cutoff itself excludes the exceptional prime. -/
theorem large_prime_ne_seven (H : ℝ) (hH : 8 ≤ H) (p : ℕ)
    (hp : H ^ (249999 / 100000 : ℝ) ≤ (p : ℝ)) : p ≠ 7 := by
  have hHone : 1 ≤ H := by linarith
  have hh : H ≤ H ^ (249999 / 100000 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hHone
      (by norm_num : (1 : ℝ) ≤ 249999 / 100000)
  intro heq
  rw [heq] at hp
  norm_num at hp
  linarith

#print axioms exists_maximal_nonzero
#print axioms large_prime_ne_seven
end CandidateLeadingChart
