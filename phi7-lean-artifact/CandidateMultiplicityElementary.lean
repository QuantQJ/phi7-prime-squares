import Mathlib

/-! Elementary multiplicity deductions only. No Evertse–Silverman theorem or
bound on the number of Diophantine solutions is asserted or assumed here. -/
namespace CandidateMultiplicityElementary
open Finset Filter Topology

/-- Split a finite set of positive integers at a fixed threshold. -/
theorem finite_product_bound (B ε : ℝ) (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (K : ℕ) (hK : ∀ p : ℕ, K ≤ p → B ≤ (p : ℝ) ^ ε)
    (S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p) :
    B ^ S.card ≤ B ^ K * ((∏ p ∈ S, p : ℕ) : ℝ) ^ ε := by
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hpoint : ∀ p ∈ S, B ≤ (if p < K then B else 1) * (p : ℝ) ^ ε := by
    intro p hp
    by_cases h : p < K
    · simp only [h, ↓reduceIte]
      have hpow : 1 ≤ (p : ℝ) ^ ε :=
        Real.one_le_rpow (by exact_mod_cast hS p hp) hε
      nlinarith
    · simpa [h] using hK p (Nat.le_of_not_gt h)
  have hprod := Finset.prod_le_prod₀ (fun p (_ : p ∈ S) => hB0) hpoint
  have hcard : (S.filter fun p => p < K).card ≤ K := by
    calc
      _ ≤ (Finset.range K).card := Finset.card_le_card (by simp [Finset.subset_iff])
      _ = K := Finset.card_range K
  calc
    B ^ S.card ≤ (∏ p ∈ S, (if p < K then B else 1) * (p : ℝ) ^ ε) := by
      simpa using hprod
    _ = B ^ (S.filter fun p => p < K).card * ((∏ p ∈ S, p : ℕ) : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, Finset.prod_ite,
        Real.finsetProd_rpow S (fun p => (p : ℝ)) (by intros; positivity)]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hcard) (by positivity)

/-- The elementary uniform subpower estimate for the number of distinct prime
factors. The constant depends on B and ε, never on n. -/
theorem prime_factors_subpower (B ε : ℝ) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      B ^ n.primeFactors.card ≤ C * (n : ℝ) ^ ε := by
  have ht : ∀ᶠ x : ℝ in atTop, B ≤ x ^ ε :=
    (tendsto_rpow_atTop hε).eventually (eventually_ge_atTop B)
  obtain ⟨x, hx⟩ := ht.exists_forall_of_atTop
  obtain ⟨K, hK⟩ := exists_nat_ge x
  have hthreshold : ∀ p : ℕ, K ≤ p → B ≤ (p : ℝ) ^ ε := by
    intro p hp
    exact hx p (hK.trans (by exact_mod_cast hp))
  refine ⟨B ^ K, pow_pos (lt_of_lt_of_le zero_lt_one hB) _, ?_⟩
  intro n hn
  calc
    B ^ n.primeFactors.card ≤ B ^ K * ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) ^ ε :=
      finite_product_bound B ε hB hε.le K hthreshold n.primeFactors
        (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
    _ ≤ B ^ K * (n : ℝ) ^ ε := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow (by positivity) _ hε.le
      exact_mod_cast Nat.le_of_dvd (by omega : 0 < n) (Nat.prod_primeFactors_dvd n)

/-- Correct exponent rescaling from the twist size n to the height H. -/
theorem exponent_conversion (C C₀ H n ρ η : ℝ)
    (hC : 0 ≤ C) (hC₀ : 0 < C₀) (hH : 0 ≤ H) (hn : 0 ≤ n)
    (hρ : 0 < ρ) (hη : 0 < η) (hbound : n ≤ C₀ * H ^ ρ) :
    C * n ^ (η / ρ) ≤ (C * C₀ ^ (η / ρ)) * H ^ η := by
  calc
    _ ≤ C * (C₀ * H ^ ρ) ^ (η / ρ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn hbound (div_pos hη hρ).le) hC
    _ = _ := by
      rw [Real.mul_rpow hC₀.le (Real.rpow_nonneg hH _), ← Real.rpow_mul hH]
      have he : ρ * (η / ρ) = η := by field_simp
      rw [he]
      ring

/-- Uniform height version after rescaling ε=η/ρ. -/
theorem prime_factors_height_subpower (B C₀ ρ η : ℝ)
    (hB : 1 ≤ B) (hC₀ : 0 < C₀) (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (H : ℝ) (n : ℕ), 0 ≤ H → 1 ≤ n →
      (n : ℝ) ≤ C₀ * H ^ ρ → B ^ n.primeFactors.card ≤ C' * H ^ η := by
  obtain ⟨C, hC, hbound⟩ := prime_factors_subpower B (η / ρ) hB (div_pos hη hρ)
  refine ⟨C * C₀ ^ (η / ρ), mul_pos hC (Real.rpow_pos_of_pos hC₀ _), ?_⟩
  intro H n hH hn hscale
  exact (hbound n hn).trans
    (exponent_conversion C C₀ H n ρ η hC.le hC₀ hH (Nat.cast_nonneg _) hρ hη hscale)

/-- A field square root differs from any fixed square root only by sign. -/
theorem square_root_eq_or_neg {K : Type*} [Field K] (x y : K) (h : x ^ 2 = y ^ 2) :
    x = y ∨ x = -y := by
  have hz : (x - y) * (x + y) = 0 := by
    calc
      _ = x ^ 2 - y ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hz with hz | hz
  · exact Or.inl (sub_eq_zero.mp hz)
  · exact Or.inr (eq_neg_of_add_eq_zero_left hz)

/-- Every finite set of square roots in a field has at most two elements. -/
theorem square_roots_card_le_two {K : Type*} [Field K] [DecidableEq K]
    (a : K) (S : Finset K) (hS : ∀ x ∈ S, x ^ 2 = a) : S.card ≤ 2 := by
  obtain h | ⟨y, hy⟩ := S.eq_empty_or_nonempty
  · simp [h]
  have hsub : S ⊆ {y, -y} := by
    intro x hx
    simpa using square_root_eq_or_neg x y ((hS x hx).trans (hS y hy).symm)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _ |>.trans (by simp))

#print axioms prime_factors_height_subpower
#print axioms finite_product_bound
#print axioms prime_factors_subpower
#print axioms exponent_conversion
#print axioms square_root_eq_or_neg
#print axioms square_roots_card_le_two
end CandidateMultiplicityElementary
