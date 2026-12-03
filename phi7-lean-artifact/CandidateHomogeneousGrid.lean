import CandidateHomogeneous
import CandidateGrid

/-! A single actual homogeneous polynomial controls every nonzero radial slice.
This composes specialization and counting, without assuming slice nonvanishing.
Construction of the candidate's resultant remains a separate obligation. -/
namespace CandidateHomogeneousGrid

open scoped BigOperators

theorem homogeneous_grid_sum
    (p : MvPolynomial (Fin 6) ℚ) (d : ℕ) (hp : p.IsHomogeneous d) (hp0 : p ≠ 0)
    (T : Finset ℚ) (hT : ∀ t ∈ T, t ≠ 0)
    (S : ℚ → Fin 5 → Finset ℚ) (L : ℕ)
    (hS : ∀ t ∈ T, ∀ i, (S t i).card ≤ L) :
    (∑ t ∈ T, ((Fintype.piFinset (S t)).filter fun x =>
      MvPolynomial.eval (Fin.cons t x) p = 0).card) ≤ T.card * d * L ^ 4 := by
  have h := CandidateGrid.sum_slice_zeros_le T
    (fun t => CandidateHomogeneous.specializeFirst 5 t p) d L S
    (fun t ht => CandidateHomogeneous.specializeFirst_ne_zero hp (hT t ht) hp0)
    (fun t _ => CandidateHomogeneous.specializeFirst_totalDegree_le hp t) hS
  simpa only [CandidateHomogeneous.eval_specializeFirst] using h

/-- The exact degree used by the candidate resultant. -/
theorem degree640_grid_sum
    (p : MvPolynomial (Fin 6) ℚ) (hp : p.IsHomogeneous 640) (hp0 : p ≠ 0)
    (T : Finset ℚ) (hT : ∀ t ∈ T, t ≠ 0)
    (S : ℚ → Fin 5 → Finset ℚ) (L : ℕ)
    (hS : ∀ t ∈ T, ∀ i, (S t i).card ≤ L) :
    (∑ t ∈ T, ((Fintype.piFinset (S t)).filter fun x =>
      MvPolynomial.eval (Fin.cons t x) p = 0).card) ≤ T.card * 640 * L ^ 4 :=
  homogeneous_grid_sum p 640 hp hp0 T hT S L hS

#print axioms homogeneous_grid_sum
#print axioms degree640_grid_sum

end CandidateHomogeneousGrid
