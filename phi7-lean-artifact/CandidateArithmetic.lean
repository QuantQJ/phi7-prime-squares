import Mathlib

/-! Kernel-checked finite arithmetic for the candidate. No native_decide,
external computation oracle, or assertion of the analytic determinant bound. -/
namespace CandidateArithmetic

open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def jetWeight (j k : ℕ) : ℕ := 3331 * j + 20000 * k
def jetMultiplicity (j : ℕ) : ℕ := (j + 4).choose 4

def jetsBelow : ℕ :=
  ∑ k ∈ Finset.range 5, ∑ j ∈ Finset.range 27,
    if jetWeight j k < 86606 then jetMultiplicity j else 0

def weightBelow : ℕ :=
  ∑ k ∈ Finset.range 5, ∑ j ∈ Finset.range 27,
    if jetWeight j k < 86606 then jetWeight j k * jetMultiplicity j else 0

theorem coefficient_dimension : Nat.choose 24 5 = 42504 := by decide

/-- The finite rectangle includes every jet at or below the cutoff. -/
theorem cutoff_covers (j k : ℕ) (h : jetWeight j k ≤ 86606) :
    j < 27 ∧ k < 5 := by
  unfold jetWeight at h
  omega

theorem cutoff_boundary (j k : ℕ) :
    jetWeight j k = 86606 ↔ j = 26 ∧ k = 0 := by
  unfold jetWeight
  omega

theorem count_below : jetsBelow = 194376 := by decide

theorem boundary_capacity :
    212520 - jetsBelow = 18144 ∧ 18144 ≤ jetMultiplicity 26 := by
  rw [count_below]
  decide

theorem weight_sum_scaled :
    weightBelow + (212520 - jetsBelow) * 86606 = 15267787564 := by decide

theorem determinant_margin :
    (3816946891 / 5000 : ℚ) -
      212520 * (19 * (16667 / 100000) + 83333 / 200000) =
      2307841 / 1250 := by norm_num

theorem determinant_margin_positive : (0 : ℚ) < 2307841 / 1250 := by norm_num

theorem resultant_degree : 4 * 2^3 * 1 + 2 * 2^4 * 19 = (640 : ℕ) := by norm_num

theorem cone_exponents :
    (3331 / 20000 : ℚ) + 5 * (16667 / 100000) = 9999 / 10000 ∧
    6 * (3331 / 20000 : ℚ) = 9993 / 10000 ∧
    (9993 / 10000 : ℚ) ≤ 9999 / 10000 := by norm_num

theorem final_exponent :
    (9999 / 10000 : ℚ) + 1 / 40000 + 1 / 40000 = 19999 / 20000 ∧
    (19999 / 20000 : ℚ) < 1 := by norm_num

#print axioms coefficient_dimension
#print axioms cutoff_covers
#print axioms cutoff_boundary
#print axioms count_below
#print axioms boundary_capacity
#print axioms weight_sum_scaled
#print axioms determinant_margin
#print axioms determinant_margin_positive
#print axioms resultant_degree
#print axioms cone_exponents
#print axioms final_exponent

end CandidateArithmetic
