import Mathlib

/-! Integer row denominators force a nonzero rational determinant to be large.
The actual analytic upper bound is not an assumption of these lemmas. -/
namespace CandidateDenominator

open scoped BigOperators

theorem cleared_determinant
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℚ) (d : n → ℚ) (M : Matrix n n ℤ)
    (hclear : ∀ i j, d i * A i j = (M i j : ℚ)) :
    (∏ i, d i) * A.det = (M.det : ℚ) := by
  calc
    (∏ i, d i) * A.det = (Matrix.of fun i j => d i * A i j).det :=
      (Matrix.det_mul_column d A).symm
    _ = (M.map (Int.castRingHom ℚ)).det := by
      congr 1
      ext i j
      exact hclear i j
    _ = (M.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) M).symm

theorem nonzero_integer_abs (z : ℤ) (hz : z ≠ 0) : (1 : ℚ) ≤ |(z : ℚ)| := by
  have hi : (1 : ℤ) ≤ |z| := by
    have := abs_pos.mpr hz
    omega
  exact_mod_cast hi

theorem determinant_lower_bound
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℚ) (d : n → ℚ) (M : Matrix n n ℤ)
    (hclear : ∀ i j, d i * A i j = (M i j : ℚ))
    (hd : ∀ i, d i ≠ 0) (hA : A.det ≠ 0) :
    1 / |∏ i, d i| ≤ |A.det| := by
  have hp : (∏ i, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)
  have heq := cleared_determinant A d M hclear
  have hM : M.det ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at heq
    exact mul_ne_zero hp hA heq
  have hb := nonzero_integer_abs M.det hM
  rw [← heq, abs_mul] at hb
  exact (div_le_iff₀ (abs_pos.mpr hp)).mpr (by simpa [mul_comm] using hb)

#print axioms cleared_determinant
#print axioms nonzero_integer_abs
#print axioms determinant_lower_bound

end CandidateDenominator
