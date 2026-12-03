import CandidateCyclotomicHeightCount

/-! Explicit arithmetic and geometric data for one prime-block/chart piece.
No cardinality bound is a field of this structure: the count is derived below. -/
namespace CandidateArithmeticBlock
open CandidateBoxAssignment CandidateBoxEliminantCount
variable {K : Type*} [Field K] [CharZero K]

structure BlockData (ζ : K) (e : ℕ) (H C : ℝ) where
  A : Finset (Fin 6 → ℤ)
  U : ℝ
  hU : 1 ≤ U
  hUmax : U ≤ H ^ (50001 / 300000 : ℝ)
  direction : (Fin 6 → ℤ) → Fin 5 → ℝ
  hDir : ∀ a ∈ A, ∀ i, |direction a i| ≤ 1
  c : (Fin 5 → ℤ) → Fin 6 → MvPolynomial (Fin 6) ℚ
  d : (Fin 5 → ℤ) → Fin 6 → MvPolynomial (Fin 6) ℚ
  hc : ∀ b j, (c b j).IsHomogeneous e
  hd : ∀ b j, (d b j).IsHomogeneous e
  hMinor : ∀ b, ∃ m n : Fin 6, c b m * d b n - c b n * d b m ≠ 0
  chart : (Fin 5 → ℤ) → (Fin 6 ≃ Fin 6)
  center : (Fin 5 → ℤ) → ℤ → Fin 5 → ℝ
  hRad : ∀ a ∈ A, let b := boxIndex ⌈H ^ (3331 / 20000 : ℝ)⌉₊ (direction a)
    a (chart b 0) ≠ 0 ∧ |a (chart b 0)| ≤ (⌈C * U⌉₊ : ℤ)
  hCone : ∀ a ∈ A, let b := boxIndex ⌈H ^ (3331 / 20000 : ℝ)⌉₊ (direction a)
    ∀ i : Fin 5, |(a (chart b i.succ) : ℝ) - center b (a (chart b 0)) i| ≤
      C * U / H ^ (3331 / 20000 : ℝ)
  hArithmetic : ∀ a ∈ A, ∃ β : Fin 6 → ℚ, β ≠ 0 ∧
    (∃ x : ℚ, (∑ j : Fin 6, algebraMap ℚ K (a j : ℚ) * ζ ^ (j : ℕ)) *
      (∑ j : Fin 6, algebraMap ℚ K (β j) * ζ ^ (j : ℕ))^2 = algebraMap ℚ K x - ζ) ∧
    (∑ j, MvPolynomial.eval (fun i => (a i : ℚ))
      (c (boxIndex ⌈H ^ (3331 / 20000 : ℝ)⌉₊ (direction a)) j) * β j = 0) ∧
    (∑ j, MvPolynomial.eval (fun i => (a i : ℚ))
      (d (boxIndex ⌈H ^ (3331 / 20000 : ℝ)⌉₊ (direction a)) j) * β j = 0)

/-- The alpha count follows from the data, through uniform elimination and boxes. -/
theorem BlockData.card_bound {ζ : K} (hζ : IsPrimitiveRoot ζ 7) {e : ℕ} {H C : ℝ}
    (hH : 1 ≤ H) (hC : 1 ≤ C) (B : BlockData ζ e H C) :
    (B.A.card : ℝ) ≤ 20250000 * (degreeBound e : ℝ) * C^5 * H^(9999 / 10000 : ℝ) :=
  CandidateCyclotomicHeightCount.cyclotomic_count_at_height hζ B.A e H B.U C
    hH B.hU hC B.hUmax B.direction B.hDir B.c B.d B.hc B.hd B.hMinor
    B.chart B.center B.hRad B.hCone B.hArithmetic

#print axioms BlockData.card_bound
end CandidateArithmeticBlock
