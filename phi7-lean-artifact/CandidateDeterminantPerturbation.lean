import Mathlib

/-! Uniform perturbation of actual real matrix determinants on an entrywise
bounded set. The constant is obtained from the continuous alternating determinant
map, rather than assumed as a determinant estimate. -/
namespace CandidateDeterminantPerturbation

/-- On each entrywise bounded set, determinants are uniformly Lipschitz for the
maximum entrywise distance. The constant depends only on n and M. -/
theorem exists_det_perturbation_constant (n : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ),
      0 ≤ ε → (∀ i j, |A i j| ≤ M) → (∀ i j, |B i j| ≤ M) →
      (∀ i j, |A i j - B i j| ≤ ε) → |A.det - B.det| ≤ C * ε := by
  let f : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ := Matrix.detRowAlternating
  have hf : Continuous f := continuous_id.matrix_det
  obtain ⟨C, hC, hbound⟩ := f.exists_bound_of_continuous hf
  let D : ℝ := C * n * M ^ (n - 1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D + 1, by positivity, ?_⟩
  intro A B ε hε hA hB hAB
  have hAn : ‖fun i j => A i j‖ ≤ M := by
    apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro j
    simpa only [Real.norm_eq_abs] using hA i j
  have hBn : ‖fun i j => B i j‖ ≤ M := by
    apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro j
    simpa only [Real.norm_eq_abs] using hB i j
  have hABn : ‖(fun i j => A i j) - (fun i j => B i j)‖ ≤ ε := by
    apply (pi_norm_le_iff_of_nonneg hε).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hε).mpr
    intro j
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using hAB i j
  have hb := f.norm_image_sub_le_of_bound hC.le hbound
    (fun i j => A i j) (fun i j => B i j)
  have hd : |A.det - B.det| ≤
      C * n * (max ‖fun i j => A i j‖ ‖fun i j => B i j‖) ^ (n - 1) *
        ‖(fun i j => A i j) - (fun i j => B i j)‖ := by
    simpa only [f, Matrix.det, Real.norm_eq_abs, Fintype.card_fin] using hb
  calc
    _ ≤ C * n * M ^ (n - 1) * ε := by
      apply hd.trans
      gcongr
      exact max_le hAn hBn
    _ ≤ (D + 1) * ε := by dsimp [D]; nlinarith

#print axioms exists_det_perturbation_constant
end CandidateDeterminantPerturbation
