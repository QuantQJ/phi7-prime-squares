import CandidateWeightedDeterminant

/-! Evaluation through a fixed support set, allowing polynomial coefficients
to vary while the jet index type remains fixed. -/
namespace CandidateFixedSupportEvaluation

open scoped BigOperators
open CandidateTaylorMatrix CandidateWeightedDeterminant

noncomputable def monomials (S : Finset (Fin 6 →₀ ℕ))
    (y : Fin 212520 → Fin 6 → ℝ) : Matrix (Fin 212520) S ℝ :=
  fun i e => ∏ k, y i k ^ e.val k

noncomputable def coefficients (S : Finset (Fin 6 →₀ ℕ))
    (Q : Fin 212520 → MvPolynomial (Fin 6) ℝ) : Matrix S (Fin 212520) ℝ :=
  fun e j => (Q j).coeff e.val

theorem factorization (S : Finset (Fin 6 →₀ ℕ))
    (Q : Fin 212520 → MvPolynomial (Fin 6) ℝ)
    (hS : ∀ j, (Q j).support ⊆ S) (y : Fin 212520 → Fin 6 → ℝ) :
    (Matrix.of fun i j => MvPolynomial.eval (y i) (Q j)) =
      monomials S y * coefficients S Q := by
  classical
  ext i j
  change MvPolynomial.eval (y i) (Q j) = (monomials S y * coefficients S Q) i j
  rw [MvPolynomial.eval_eq', Matrix.mul_apply]
  change (∑ e ∈ (Q j).support, (Q j).coeff e * ∏ k, y i k ^ e k) =
    ∑ e : S, (∏ k, y i k ^ e.val k) * (Q j).coeff e.val
  rw [Finset.sum_coe_sort S (fun e => (∏ k, y i k ^ e k) * (Q j).coeff e)]
  simp_rw [mul_comm (∏ k, y i k ^ _) ((Q j).coeff _)]
  apply Finset.sum_subset (hS j)
  intro e _ he
  simp [MvPolynomial.notMem_support_iff.mp he]

theorem support_weight_bound (S : Finset (Fin 6 →₀ ℕ))
    (f : Fin 212520 → S) (hf : Function.Injective f) :
    (3816946891 / 5000 : ℝ) ≤ ∑ i, jetWeight coordinateWeight (f i).val := by
  exact indexed_weight_bound (fun i => (f i).val) (Subtype.val_injective.comp hf)

theorem monomial_box_bound (S : Finset (Fin 6 →₀ ℕ))
    (H : ℝ) (hH : 1 ≤ H) (y : Fin 212520 → Fin 6 → ℝ)
    (hy : ∀ i k, |y i k| ≤ H ^ (-coordinateWeight k)) :
    ∀ i (e : S), |monomials S y i e| ≤ H ^ (-jetWeight coordinateWeight e.val) := by
  intro i e
  exact monomial_bound (y i) coordinateWeight e.val H
    (lt_of_lt_of_le zero_lt_one hH) (hy i)

#print axioms factorization
#print axioms support_weight_bound
#print axioms monomial_box_bound

end CandidateFixedSupportEvaluation
