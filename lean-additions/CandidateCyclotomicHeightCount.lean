import CandidateBoxEliminantCount
import CandidateRoundedBoxCount

namespace CandidateCyclotomicHeightCount
open CandidateBoxAssignment CandidateBoxEliminantCount
variable {K : Type*} [Field K] [CharZero K]

/-! The cyclotomic arithmetic identity and auxiliary rows now yield the height bound,
with explicit geometric hypotheses and no separately assumed eliminant. -/
theorem cyclotomic_count_at_height
    {ζ : K} (hζ : IsPrimitiveRoot ζ 7)
    (A : Finset (Fin 6 → ℤ)) (e : ℕ) (H U C : ℝ)
    (hH : 1 ≤ H) (hU : 1 ≤ U) (hC : 1 ≤ C)
    (hUmax : U ≤ H ^ (50001 / 300000 : ℝ))
    (direction : (Fin 6 → ℤ) → Fin 5 → ℝ)
    (hDir : ∀ x ∈ A, ∀ i, |direction x i| ≤ 1)
    (c d : (Fin 5 → ℤ) → Fin 6 → MvPolynomial (Fin 6) ℚ)
    (hc : ∀ b j, (c b j).IsHomogeneous e)
    (hd : ∀ b j, (d b j).IsHomogeneous e)
    (hMinor : ∀ b, ∃ m n : Fin 6,
      c b m * d b n - c b n * d b m ≠ 0)
    (chart : (Fin 5 → ℤ) → (Fin 6 ≃ Fin 6))
    (center : (Fin 5 → ℤ) → ℤ → Fin 5 → ℝ)
    (hRad : ∀ a ∈ A, let b := boxIndex ⌈H ^ (3331 / 20000 : ℝ)⌉₊ (direction a)
      a (chart b 0) ≠ 0 ∧ |a (chart b 0)| ≤ (⌈C * U⌉₊ : ℤ))
    (hCone : ∀ a ∈ A, let b := boxIndex ⌈H ^ (3331 / 20000 : ℝ)⌉₊ (direction a)
      ∀ i : Fin 5, |(a (chart b i.succ) : ℝ) - center b (a (chart b 0)) i| ≤ (C * U / (H ^ (3331 / 20000 : ℝ))))
    (hArithmetic : ∀ a ∈ A, ∃ β : Fin 6 → ℚ, β ≠ 0 ∧
      (∃ x : ℚ, (∑ j : Fin 6, algebraMap ℚ K (a j : ℚ) * ζ ^ (j : ℕ)) *
        (∑ j : Fin 6, algebraMap ℚ K (β j) * ζ ^ (j : ℕ))^2 = algebraMap ℚ K x - ζ) ∧
      (∑ j, MvPolynomial.eval (fun i => (a i : ℚ)) (c (boxIndex ⌈H ^ (3331 / 20000 : ℝ)⌉₊ (direction a)) j) * β j = 0) ∧
      (∑ j, MvPolynomial.eval (fun i => (a i : ℚ)) (d (boxIndex ⌈H ^ (3331 / 20000 : ℝ)⌉₊ (direction a)) j) * β j = 0)) :
    (A.card : ℝ) ≤ 20250000 * (degreeBound e : ℝ) * C^5 * H ^ (9999 / 10000 : ℝ) := by
  apply CandidateRoundedBoxCount.scaled_count_at_height A.card (degreeBound e) H U C
    hH hU hC hUmax
  exact box_count_cyclotomic hζ e A ⌈H ^ (3331 / 20000 : ℝ)⌉₊ ⌈C * U⌉₊
    (C * U / H ^ (3331 / 20000 : ℝ)) direction hDir c d hc hd hMinor chart center
    hRad hCone hArithmetic

#print axioms cyclotomic_count_at_height
end CandidateCyclotomicHeightCount
