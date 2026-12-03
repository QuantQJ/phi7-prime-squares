import CandidateEliminantPolynomial
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

namespace CandidateEliminantDegreeNumber
open CandidateEliminantPolynomial CandidateGenericEliminant

/-- The column cardinality in the uniform degree-559 construction. -/
theorem columns_card : Fintype.card (Cols genDegree) = 467189912112 := by
  rw [show genDegree = 559 from genDegree_def]
  change Fintype.card ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin 6)) 559) = _
  rw [Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin]
  change Nat.choose 564 559 = _
  rw [Nat.choose_symm_of_eq_add (show 564 = 559 + 5 by norm_num)]
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

/-- Numerical uniform alpha-degree bound for auxiliary coefficient degree 19. -/
theorem degree_bound_19 : max 1 (19 : ℕ) * Fintype.card (Cols genDegree) = 8876608330128 := by
  rw [columns_card]
  norm_num

#print axioms columns_card
#print axioms degree_bound_19
end CandidateEliminantDegreeNumber
