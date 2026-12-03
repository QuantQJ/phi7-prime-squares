import CandidateCone

/-! Convert the actual rounded finite-box count to the paper's height exponent. -/
namespace CandidateRoundedBoxCount

/-- Explicit control of all integer roundings in the box and interval construction. -/
theorem rounded_box_bound (S U : ℝ) (hS : 1 ≤ S) (hU : 1 ≤ U) (D : ℕ) :
    (((2 * ⌈S⌉₊ + 1)^5 * (2 * ⌈U⌉₊ + 1) * D *
      (⌈2 * (U / S)⌉₊ + 2)^4 : ℕ) : ℝ) ≤
      1265625 * (D : ℝ) * (S^5 * U * (1 + U / S)^4) := by
  have hSp : 0 < S := by linarith
  have hUn : 0 ≤ U := by linarith
  have hR : 0 ≤ U / S := div_nonneg hUn (le_of_lt hSp)
  have hcS := Nat.ceil_lt_add_one (show 0 ≤ S by linarith)
  have hcU := Nat.ceil_lt_add_one hUn
  have hcR := Nat.ceil_lt_add_one (show 0 ≤ 2 * (U / S) by positivity)
  have hbS : (2 : ℝ) * ⌈S⌉₊ + 1 ≤ 5 * S := by linarith
  have hbU : (2 : ℝ) * ⌈U⌉₊ + 1 ≤ 5 * U := by linarith
  have hbR : (⌈2 * (U / S)⌉₊ : ℝ) + 2 ≤ 3 * (1 + U / S) := by linarith
  push_cast
  calc
    _ ≤ (5 * S)^5 * (5 * U) * (D : ℝ) * (3 * (1 + U / S))^4 := by
      gcongr
    _ = _ := by ring

/-- A rounded integer-box cardinality bound gives exactly the required 9999/10000
height exponent, with an explicit constant independent of H and U. -/
theorem rounded_count_at_height (n D : ℕ) (H U : ℝ) (hH : 1 ≤ H) (hU : 1 ≤ U)
    (hUmax : U ≤ H ^ (50001 / 300000 : ℝ))
    (hcount : n ≤ (2 * ⌈H ^ (3331 / 20000 : ℝ)⌉₊ + 1)^5 *
      (2 * ⌈U⌉₊ + 1) * D *
      (⌈2 * (U / H ^ (3331 / 20000 : ℝ))⌉₊ + 2)^4) :
    (n : ℝ) ≤ 20250000 * (D : ℝ) * H ^ (9999 / 10000 : ℝ) := by
  have hS : 1 ≤ H ^ (3331 / 20000 : ℝ) := Real.one_le_rpow hH (by norm_num)
  have hcast : (n : ℝ) ≤
      (((2 * ⌈H ^ (3331 / 20000 : ℝ)⌉₊ + 1)^5 * (2 * ⌈U⌉₊ + 1) * D *
      (⌈2 * (U / H ^ (3331 / 20000 : ℝ))⌉₊ + 2)^4 : ℕ) : ℝ) := by exact_mod_cast hcount
  have hc := CandidateCone.candidate_cone_bound H U hH (by linarith) hUmax
  calc
    (n : ℝ) ≤ _ := hcast
    _ ≤ 1265625 * (D : ℝ) * ((H ^ (3331 / 20000 : ℝ))^5 * U *
      (1 + U / H ^ (3331 / 20000 : ℝ))^4) := rounded_box_bound _ U hS hU D
    _ ≤ 1265625 * (D : ℝ) * (16 * H ^ (9999 / 10000 : ℝ)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

/-- Carry a fixed geometric chart constant through the rounded count rather than
assuming that the radial and transverse bounds have constant one. -/
theorem scaled_count_at_height (n D : ℕ) (H U C : ℝ)
    (hH : 1 ≤ H) (hU : 1 ≤ U) (hC : 1 ≤ C)
    (hUmax : U ≤ H ^ (50001 / 300000 : ℝ))
    (hcount : n ≤ (2 * ⌈H ^ (3331 / 20000 : ℝ)⌉₊ + 1)^5 *
      (2 * ⌈C * U⌉₊ + 1) * D *
      (⌈2 * ((C * U) / H ^ (3331 / 20000 : ℝ))⌉₊ + 2)^4) :
    (n : ℝ) ≤ 20250000 * (D : ℝ) * C^5 * H ^ (9999 / 10000 : ℝ) := by
  let S := H ^ (3331 / 20000 : ℝ)
  have hS : 1 ≤ S := Real.one_le_rpow hH (by norm_num)
  have hSp : 0 < S := by linarith
  have hUn : 0 ≤ U := by linarith
  have hCn : 0 ≤ C := by linarith
  have hCU : 1 ≤ C * U := by nlinarith
  have hcount' : (n : ℝ) ≤
      (((2 * ⌈S⌉₊ + 1)^5 * (2 * ⌈C * U⌉₊ + 1) * D *
      (⌈2 * ((C * U) / S)⌉₊ + 2)^4 : ℕ) : ℝ) := by exact_mod_cast hcount
  have hinner : 1 + C * U / S ≤ C * (1 + U / S) := by
    rw [mul_add, mul_one, ← mul_div_assoc]
    linarith
  have hscale : S^5 * (C * U) * (1 + (C * U) / S)^4 ≤
      C^5 * (S^5 * U * (1 + U / S)^4) := by
    calc
      _ ≤ S^5 * (C * U) * (C * (1 + U / S))^4 := by gcongr
      _ = _ := by ring
  have hc := CandidateCone.candidate_cone_bound H U hH hUn hUmax
  calc
    (n : ℝ) ≤ _ := hcount'
    _ ≤ 1265625 * (D : ℝ) * (S^5 * (C * U) * (1 + (C * U) / S)^4) :=
      rounded_box_bound S (C * U) hS hCU D
    _ ≤ 1265625 * (D : ℝ) * (C^5 * (S^5 * U * (1 + U / S)^4)) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ ≤ 1265625 * (D : ℝ) * (C^5 * (16 * H ^ (9999 / 10000 : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

#print axioms rounded_box_bound
#print axioms rounded_count_at_height
#print axioms scaled_count_at_height
end CandidateRoundedBoxCount
