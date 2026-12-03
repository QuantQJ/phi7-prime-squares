import CandidateTaylorPolynomial
import CandidateTaylorFinite

namespace CandidateTaylorMatrix

open Matrix MvPolynomial Finset

/-- Distinct exponent vectors occurring in any column polynomial. -/
def jetSupport {d : ℕ} {n : Type*} [Fintype n]
    (Q : n → MvPolynomial (Fin d) ℝ) : Finset (Fin d →₀ ℕ) :=
  Finset.univ.biUnion fun j => (Q j).support

def jetWeight {d : ℕ} (w : Fin d → ℝ) (e : Fin d →₀ ℕ) : ℝ :=
  ∑ k, w k * e k

noncomputable def monomialMatrix {d : ℕ} {n : Type*} [Fintype n]
    (Q : n → MvPolynomial (Fin d) ℝ) (y : n → Fin d → ℝ) :
    Matrix n (jetSupport Q) ℝ := fun i e => ∏ k, y i k ^ e.val k

noncomputable def coefficientMatrix {d : ℕ} {n : Type*} [Fintype n]
    (Q : n → MvPolynomial (Fin d) ℝ) :
    Matrix (jetSupport Q) n ℝ := fun e j => (Q j).coeff e.val

/-- All polynomial columns factor through their finite union of distinct
monomial supports. -/
theorem evaluation_factorization {d : ℕ} {n : Type*} [Fintype n]
    (Q : n → MvPolynomial (Fin d) ℝ) (y : n → Fin d → ℝ) :
    (fun i j => MvPolynomial.eval (y i) (Q j)) =
      monomialMatrix Q y * coefficientMatrix Q := by
  classical
  ext i j
  rw [MvPolynomial.eval_eq', Matrix.mul_apply]
  change (∑ e ∈ (Q j).support, (Q j).coeff e * ∏ k, y i k ^ e k) =
    ∑ e : jetSupport Q, (∏ k, y i k ^ e.val k) * (Q j).coeff e.val
  rw [Finset.sum_coe_sort (jetSupport Q) (fun e => (∏ k, y i k ^ e k) * (Q j).coeff e)]
  simp_rw [mul_comm (∏ k, y i k ^ _) ((Q j).coeff _)]
  apply Finset.sum_subset
  · intro e he
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, he⟩
  · intro e _ he
    simp [MvPolynomial.notMem_support_iff.mp he]

/-- Coordinate box bounds imply the expected anisotropic monomial bound. -/
theorem monomial_bound {d : ℕ} (y w : Fin d → ℝ) (e : Fin d →₀ ℕ)
    (H : ℝ) (hH : 0 < H) (hy : ∀ k, |y k| ≤ H ^ (-w k)) :
    |∏ k, y k ^ e k| ≤ H ^ (-jetWeight w e) := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ k, (H ^ (-w k)) ^ e k := by
      apply Finset.prod_le_prod₀
      · intro k _; exact abs_nonneg _
      · intro k _
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hy k) _
    _ = ∏ k, H ^ (-(w k * e k)) := by
      apply Finset.prod_congr rfl
      intro k _
      rw [← Real.rpow_mul_natCast hH.le]
      congr 1
      ring
    _ = H ^ (-jetWeight w e) := by
      rw [← Real.rpow_sum_of_pos hH, Finset.sum_neg_distrib]
      rfl

/-- A polynomial evaluation determinant has the weighted decay dictated by
its distinct exponent vectors, with an explicit coefficient-only constant. -/
theorem polynomial_det_bound {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (Q : n → MvPolynomial (Fin d) ℝ) (y : n → Fin d → ℝ)
    (w : Fin d → ℝ) (H W : ℝ) (hH : 1 ≤ H)
    (hy : ∀ i k, |y i k| ≤ H ^ (-w k))
    (hweight : ∀ f : n → jetSupport Q, Function.Injective f →
      W ≤ ∑ i, jetWeight w (f i).val) :
    |Matrix.det (fun i j => MvPolynomial.eval (y i) (Q j))| ≤
      (∑ f : n → jetSupport Q with Function.Injective f,
        |((coefficientMatrix Q).submatrix f id).det|) * H ^ (-W) := by
  classical
  rw [evaluation_factorization]
  apply CandidateTaylorFinite.weighted_finite_det_bound
    (monomialMatrix Q y) (coefficientMatrix Q) (fun e => jetWeight w e.val) H W hH
  · intro i e
    exact monomial_bound (y i) w e.val H (lt_of_lt_of_le zero_lt_one hH) (hy i)
  · exact hweight

#print axioms evaluation_factorization
#print axioms monomial_bound
#print axioms polynomial_det_bound
end CandidateTaylorMatrix
