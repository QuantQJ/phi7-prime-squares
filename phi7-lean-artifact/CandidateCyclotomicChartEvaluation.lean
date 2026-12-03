import CandidateCyclotomicChartFormulas

/-! The explicit beta chart polynomials omit epsilon, so their matrix formulas
are unchanged by resetting coordinate zero. -/
namespace CandidateCyclotomicChartEvaluation
open CandidateCyclotomicChartFormulas MvPolynomial Matrix

theorem eval_chartBeta_congr (j i : Fin 6) (c d : Fin 6 → ℝ)
    (h : ∀ k : Fin 6, k ≠ 0 → c k = d k) :
    eval c (chartBeta j i) = eval d (chartBeta j i) := by
  by_cases hij : i = j
  · simp [chartBeta, hij]
  · simp only [chartBeta, dite_eq_right hij, eval_X]
    apply h
    intro heq
    have hh := congrArg Fin.val heq
    simp only [Fin.val_zero] at hh
    omega

theorem map_companion (c : Fin 6 → ℝ) :
    (eval c).mapMatrix (companion (R := Poly)) = companion (R := ℝ) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, companion]
  split_ifs <;> simp

theorem eval_chartMatrix_congr (j : Fin 6) (c d : Fin 6 → ℝ)
    (h : ∀ k : Fin 6, k ≠ 0 → c k = d k) :
    evaluatedChartMatrix j c = evaluatedChartMatrix j d := by
  unfold evaluatedChartMatrix chartMatrix
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hs (f : Poly →+* ℝ) (r : Poly) (A : Matrix (Fin 6) (Fin 6) Poly) :
      f.mapMatrix (r • A) = f r • f.mapMatrix A := by
    ext i l
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hs, hs, eval_chartBeta_congr j k c d h, map_pow, map_pow,
    map_companion, map_companion]

theorem eval_chartNorm_congr (j : Fin 6) (c d : Fin 6 → ℝ)
    (h : ∀ k : Fin 6, k ≠ 0 → c k = d k) :
    eval c (chartNorm j) = eval d (chartNorm j) := by
  simp only [chartNorm, RingHom.map_det]
  exact congrArg Matrix.det (eval_chartMatrix_congr j c d h)

theorem eval_chartU_congr (j i : Fin 6) (c d : Fin 6 → ℝ)
    (h : ∀ k : Fin 6, k ≠ 0 → c k = d k) :
    eval c (chartU j i) = eval d (chartU j i) := by
  simp only [chartU, eval_adjugate_square_basis, eval_chartMatrix_congr j c d h]

theorem eval_chartV_congr (j i : Fin 6) (c d : Fin 6 → ℝ)
    (h : ∀ k : Fin 6, k ≠ 0 → c k = d k) :
    eval c (chartV j i) = eval d (chartV j i) := by
  simp only [chartV, Pi.neg_apply, map_neg, eval_adjugate_square_basis,
    eval_chartMatrix_congr j c d h]

theorem eval_chartP_reset (j i : Fin 6) (z : Fin 6 → ℝ) :
    eval z (chartP j i) =
      eval (Function.update z 0 0) (chartU j i) +
        z 0 * eval (Function.update z 0 0) (chartV j i) := by
  have h : ∀ k : Fin 6, k ≠ 0 → z k = Function.update z 0 0 k := by
    intro k hk
    simp [Function.update_of_ne hk]
  simp only [chartP, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
    eval_X, eval_chartU_congr j i z (Function.update z 0 0) h,
    eval_chartV_congr j i z (Function.update z 0 0) h]

end CandidateCyclotomicChartEvaluation

#print axioms CandidateCyclotomicChartEvaluation.eval_chartBeta_congr
#print axioms CandidateCyclotomicChartEvaluation.map_companion
#print axioms CandidateCyclotomicChartEvaluation.eval_chartMatrix_congr
#print axioms CandidateCyclotomicChartEvaluation.eval_chartU_congr
#print axioms CandidateCyclotomicChartEvaluation.eval_chartV_congr
#print axioms CandidateCyclotomicChartEvaluation.eval_chartP_reset

#print axioms CandidateCyclotomicChartEvaluation.eval_chartNorm_congr
