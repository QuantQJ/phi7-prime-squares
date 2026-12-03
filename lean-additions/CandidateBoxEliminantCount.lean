import CandidateConjugateEquations
import CandidateBoxConeCount

/-! The box count with the eliminants supplied.

`CandidateBoxConeCount.box_cone_count` bounds a finite set of integer alpha vectors, sorted
into direction boxes, given for every box a nonzero homogeneous polynomial of uniformly
bounded degree vanishing on the vectors of that box.
`CandidateConjugateEquations.exists_cyclotomic_eliminant` supplies such a polynomial for
every pair of auxiliary rows, of degree at most `max 1 e * Fintype.card (Cols genDegree)`.

`box_count_cyclotomic` combines the two: the polynomial hypotheses of the box count are
replaced by the auxiliary rows of each box and, for each alpha vector, a rational
`β ≠ 0` with `α * β ^ 2 = t - ζ` satisfying the two auxiliary relations of its box. -/
namespace CandidateBoxEliminantCount

open CandidateBoxAssignment CandidateEliminantPolynomial CandidateGenericEliminant

/-- The uniform degree bound for auxiliary rows of coefficient degree `e`. -/
noncomputable def degreeBound (e : ℕ) : ℕ := max 1 e * Fintype.card (Cols genDegree)

theorem box_count_cyclotomic {K : Type*} [Field K] [CharZero K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ 7) (e : ℕ)
    (A : Finset (Fin 6 → ℤ)) (M N : ℕ) (R : ℝ)
    (direction : (Fin 6 → ℤ) → Fin 5 → ℝ)
    (hDir : ∀ x ∈ A, ∀ i, |direction x i| ≤ 1)
    (c d : (Fin 5 → ℤ) → Fin 6 → MvPolynomial (Fin 6) ℚ)
    (hc : ∀ b j, (c b j).IsHomogeneous e) (hd : ∀ b j, (d b j).IsHomogeneous e)
    (hminor : ∀ b, ∃ m n, c b m * d b n - c b n * d b m ≠ 0)
    (perm : (Fin 5 → ℤ) → (Fin 6 ≃ Fin 6))
    (ctr : (Fin 5 → ℤ) → ℤ → Fin 5 → ℝ)
    (hRad : ∀ x ∈ A, let b := boxIndex M (direction x)
      x (perm b 0) ≠ 0 ∧ |x (perm b 0)| ≤ (N : ℤ))
    (hCone : ∀ x ∈ A, let b := boxIndex M (direction x)
      ∀ i : Fin 5, |(x (perm b i.succ) : ℝ) - ctr b (x (perm b 0)) i| ≤ R)
    (hpt : ∀ x ∈ A, ∃ β : Fin 6 → ℚ, β ≠ 0 ∧
      (∃ t : ℚ, (∑ j : Fin 6, algebraMap ℚ K (x j : ℚ) * ζ ^ (j : ℕ)) *
        (∑ j : Fin 6, algebraMap ℚ K (β j) * ζ ^ (j : ℕ)) ^ 2 = algebraMap ℚ K t - ζ) ∧
      ∑ j, MvPolynomial.eval (fun i => (x i : ℚ)) (c (boxIndex M (direction x)) j) * β j = 0 ∧
      ∑ j, MvPolynomial.eval (fun i => (x i : ℚ)) (d (boxIndex M (direction x)) j) * β j = 0) :
    A.card ≤ (2 * M + 1) ^ 5 * (2 * N + 1) * degreeBound e * (⌈2 * R⌉₊ + 2) ^ 4 := by
  classical
  have hex : ∀ b : Fin 5 → ℤ, ∃ (n : ℕ) (P : MvPolynomial (Fin 6) ℚ),
      n ≤ degreeBound e ∧ P ≠ 0 ∧ P.IsHomogeneous n ∧
      ∀ a β : Fin 6 → ℚ, β ≠ 0 →
        (∃ t : ℚ, (∑ j : Fin 6, algebraMap ℚ K (a j) * ζ ^ (j : ℕ)) *
          (∑ j : Fin 6, algebraMap ℚ K (β j) * ζ ^ (j : ℕ)) ^ 2 = algebraMap ℚ K t - ζ) →
        ∑ j, MvPolynomial.eval a (c b j) * β j = 0 →
        ∑ j, MvPolynomial.eval a (d b j) * β j = 0 → MvPolynomial.eval a P = 0 := by
    intro b
    obtain ⟨m, n, hmn⟩ := hminor b
    exact CandidateConjugateEquations.exists_cyclotomic_eliminant hζ e (c b) (d b) (hc b) (hd b)
      m n hmn
  choose n P hn hP0 hPh hP using hex
  refine CandidateBoxConeCount.box_cone_count A M N (degreeBound e) R direction hDir P n perm ctr
    (fun b _ => hPh b) (fun b _ => hP0 b) (fun b _ => hn b) hRad hCone ?_
  intro x hx
  obtain ⟨β, hβ, ht, h1, h2⟩ := hpt x hx
  exact hP _ _ β hβ ht h1 h2

#print axioms box_count_cyclotomic

end CandidateBoxEliminantCount
