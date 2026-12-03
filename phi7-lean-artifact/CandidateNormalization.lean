import CandidateEvaluation

/-! Homogeneous scaling connects normalized chart evaluations to original
arithmetic points. The normalization denominators must be nonzero. -/
namespace CandidateNormalization

open CandidateEvaluation
open scoped BigOperators

theorem eval_homogeneous_scale {n d : ℕ} (p : MvPolynomial (Fin n) ℚ)
    (hp : p.IsHomogeneous d) (a : Fin n → ℚ) (r : ℚ) :
    MvPolynomial.eval (fun i => r * a i) p = r ^ d * MvPolynomial.eval a p := by
  classical
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hd : ∑ i : Fin n, e i = d := by
    have h := hp (MvPolynomial.mem_support_iff.mp he)
    simpa [MvPolynomial.IsHomogeneous, Finsupp.weight_apply, Finsupp.sum_fintype] using h
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

theorem evaluateRow_scale (a b : Fin 6 → ℚ) (r s : ℚ) (c : Fin 6 → W) :
    evaluateRow (fun i => r * a i) (fun i => s * b i) c =
      (r ^ 19 * s) * evaluateRow a b c := by
  change (∑ j, MvPolynomial.eval (fun i => r * a i) (c j).val * (s * b j)) =
    (r ^ 19 * s) * ∑ j, MvPolynomial.eval a (c j).val * b j
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_homogeneous_scale _ (c j).property]
  ring

theorem normalized_vanishing_iff (a b : Fin 6 → ℚ)
    (r s : ℚ) (hr : r ≠ 0) (hs : s ≠ 0) (c : Fin 6 → W) :
    evaluateRow (fun i => a i / r) (fun i => b i / s) c = 0 ↔
      evaluateRow a b c = 0 := by
  simp only [div_eq_mul_inv, mul_comm _ r⁻¹, mul_comm _ s⁻¹]
  rw [evaluateRow_scale]
  exact mul_eq_zero.trans (by simp [hr, hs])

theorem normalized_kernel_eq {ι : Type*} (a b : ι → Fin 6 → ℚ)
    (r s : ι → ℚ) (hr : ∀ t, r t ≠ 0) (hs : ∀ t, s t ≠ 0) :
    (evaluationMap (fun t i => a t i / r t) (fun t i => b t i / s t)).ker =
      (evaluationMap a b).ker := by
  ext c
  simp only [LinearMap.mem_ker, funext_iff]
  change (∀ t, evaluateRow (fun i => a t i / r t) (fun i => b t i / s t) c = 0) ↔
    ∀ t, evaluateRow (a t) (b t) c = 0
  exact forall_congr' fun t => normalized_vanishing_iff _ _ _ _ (hr t) (hs t) c

#print axioms eval_homogeneous_scale
#print axioms evaluateRow_scale
#print axioms normalized_vanishing_iff
#print axioms normalized_kernel_eq

end CandidateNormalization
