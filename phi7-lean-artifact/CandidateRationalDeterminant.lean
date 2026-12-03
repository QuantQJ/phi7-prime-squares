import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace CandidateRationalDeterminant

open scoped BigOperators

/-- A common denominator in each row costs at most delta to the matrix size.
Denominators may have either sign. -/
theorem row_denominator_bound {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (q : n → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hq : ∀ i, δ ≤ |q i|) :
    |Matrix.det (fun i j => A i j / q i)| ≤ |A.det| / δ ^ Fintype.card n := by
  classical
  let B : Matrix n n ℝ := fun i j => A i j / q i
  have hq0 : ∀ i, q i ≠ 0 := by
    intro i hi
    have h := hq i
    simp [hi] at h
    linarith
  have heq : (∏ i, q i) * B.det = A.det := by
    rw [← Matrix.det_mul_column]
    congr 1
    ext i j
    dsimp [B]
    field_simp [hq0 i]
  have hprod : δ ^ Fintype.card n ≤ |∏ i, q i| := by
    rw [Finset.abs_prod]
    simpa using Finset.prod_le_prod₀ (fun i (_ : i ∈ Finset.univ) => hδ.le)
      (fun i (_ : i ∈ Finset.univ) => hq i)
  have hbound : δ ^ Fintype.card n * |B.det| ≤ |A.det| := by
    calc
      _ ≤ |∏ i, q i| * |B.det| := mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
      _ = _ := by rw [← abs_mul, heq]
  exact (le_div_iff₀ (pow_pos hδ _)).mpr (by simpa [mul_comm] using hbound)

#print axioms row_denominator_bound

end CandidateRationalDeterminant
