import Mathlib

/-! Algebraic cone-count estimates from §8 of CANDIDATE_POWER_PROOF.md.
These are real inequalities, not a proof of the arithmetic counting hypotheses. -/
namespace CandidateCone

/-- Remove the denominator in the cone-count expression. -/
theorem cone_identity (M U : ℝ) (hM : M ≠ 0) :
    M ^ 5 * U * (1 + U / M) ^ 4 = M * U * (M + U) ^ 4 := by
  field_simp [hM]

/-- In the large radial range, the cone count is bounded by `16 M U^5`. -/
theorem cone_large (M U : ℝ) (hM : 0 < M) (hMU : M ≤ U) :
    M ^ 5 * U * (1 + U / M) ^ 4 ≤ 16 * M * U ^ 5 := by
  rw [cone_identity M U (ne_of_gt hM)]
  have hU : 0 ≤ U := le_trans (le_of_lt hM) hMU
  calc
    M * U * (M + U) ^ 4 ≤ M * U * (2 * U) ^ 4 := by
      gcongr
      linarith
    _ = 16 * M * U ^ 5 := by ring

/-- In the small radial range, the cone count is bounded by `16 M^6`. -/
theorem cone_small (M U : ℝ) (hU : 0 ≤ U) (hUM : U < M) :
    M ^ 5 * U * (1 + U / M) ^ 4 ≤ 16 * M ^ 6 := by
  have hM : 0 < M := lt_of_le_of_lt hU hUM
  rw [cone_identity M U (ne_of_gt hM)]
  calc
    M * U * (M + U) ^ 4 ≤ M * M * (2 * M) ^ 4 := by
      gcongr
      linarith
    _ = 16 * M ^ 6 := by ring

/-- Translate a product of scale powers into its actual real exponent. -/
theorem scale_exponent (H w u : ℝ) (hH : 0 < H) :
    H ^ w * (H ^ u) ^ (5 : ℕ) = H ^ (w + 5 * u) := by
  rw [← Real.rpow_natCast (H ^ u) 5, ← Real.rpow_mul (le_of_lt hH),
    ← Real.rpow_add hH]
  congr 1
  ring

/-- The numerical scales in the manuscript give exponent 9999/10000. -/
theorem candidate_scale (H : ℝ) (hH : 0 < H) :
    H ^ (3331 / 20000 : ℝ) * (H ^ (50001 / 300000 : ℝ)) ^ (5 : ℕ) =
      H ^ (9999 / 10000 : ℝ) := by
  rw [scale_exponent H _ _ hH]
  norm_num

/-- The cone estimate at the manuscript's scales, uniformly in the radial
parameter U up to H^(50001/300000), including the U<M branch. -/
theorem candidate_cone_bound (H U : ℝ) (hH : 1 ≤ H) (hU : 0 ≤ U)
    (hUmax : U ≤ H ^ (50001 / 300000 : ℝ)) :
    (H ^ (3331 / 20000 : ℝ)) ^ (5 : ℕ) * U *
        (1 + U / H ^ (3331 / 20000 : ℝ)) ^ (4 : ℕ) ≤
      16 * H ^ (9999 / 10000 : ℝ) := by
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hM : 0 < H ^ (3331 / 20000 : ℝ) := Real.rpow_pos_of_pos hHpos _
  by_cases hMU : H ^ (3331 / 20000 : ℝ) ≤ U
  · calc
      _ ≤ 16 * H ^ (3331 / 20000 : ℝ) * U ^ (5 : ℕ) :=
        cone_large _ _ hM hMU
      _ ≤ 16 * H ^ (3331 / 20000 : ℝ) *
          (H ^ (50001 / 300000 : ℝ)) ^ (5 : ℕ) := by gcongr
      _ = _ := by rw [mul_assoc, candidate_scale H hHpos]
  · calc
      _ ≤ 16 * (H ^ (3331 / 20000 : ℝ)) ^ (6 : ℕ) :=
        cone_small _ _ hU (lt_of_not_ge hMU)
      _ ≤ 16 * H ^ (9999 / 10000 : ℝ) := by
        rw [← Real.rpow_natCast (H ^ (3331 / 20000 : ℝ)) 6,
          ← Real.rpow_mul (le_of_lt hHpos)]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.rpow_le_rpow_of_exponent_le hH
        norm_num

/-- Absorb the dyadic logarithm with an explicit constant, after the fiber
factor H^(1/40000). This is valid for every positive H. -/
theorem candidate_log_absorption (H : ℝ) (hH : 0 < H) :
    H ^ (9999 / 10000 + 1 / 40000 : ℝ) * Real.log H ≤
      40000 * H ^ (1 - 1 / 20000 : ℝ) := by
  have hlog := Real.log_le_rpow_div (le_of_lt hH)
    (show (0 : ℝ) < 1 / 40000 by norm_num)
  calc
    _ ≤ H ^ (9999 / 10000 + 1 / 40000 : ℝ) *
        (H ^ (1 / 40000 : ℝ) / (1 / 40000 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg (le_of_lt hH) _)
    _ = 40000 * H ^ (1 - 1 / 20000 : ℝ) := by
      simp only [div_eq_mul_inv]
      rw [← mul_assoc, ← Real.rpow_add hH]
      norm_num
      ring

#print axioms candidate_cone_bound
#print axioms scale_exponent
#print axioms candidate_scale
#print axioms candidate_log_absorption
#print axioms cone_identity
#print axioms cone_large
#print axioms cone_small
end CandidateCone
