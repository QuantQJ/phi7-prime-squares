import Mathlib

/-!
Finite Taylor polynomials in actual MvPolynomial coordinates. Coordinate
sequences are used only to construct the polynomial; its support consists of
aggregated exponent vectors, so repeated monomials are not separate jets.
-/
namespace CandidateTaylorPolynomial

open MvPolynomial Finset

noncomputable def diagonalPolynomial {d n : ℕ}
    (f : MultilinearMap ℝ (fun _ : Fin n => Fin d → ℝ) ℝ) :
    MvPolynomial (Fin d) ℝ :=
  ∑ σ : Fin n → Fin d,
    C (f (fun i => Pi.single (σ i) 1)) * ∏ i, X (σ i)

/-- Evaluation of the coordinate polynomial recovers the multilinear diagonal. -/
theorem eval_diagonalPolynomial {d n : ℕ}
    (f : MultilinearMap ℝ (fun _ : Fin n => Fin d → ℝ) ℝ) (y : Fin d → ℝ) :
    MvPolynomial.eval y (diagonalPolynomial f) = f (fun _ => y) := by
  classical
  have hy : y = ∑ k : Fin d, y k • Pi.single k 1 := by
    ext j
    simp [Pi.smul_apply, Pi.single_apply]
  conv_rhs => rw [hy]
  rw [f.map_sum]
  simp only [diagonalPolynomial, map_sum, map_mul, MvPolynomial.eval_C, map_prod,
    MvPolynomial.eval_X]
  apply Finset.sum_congr rfl
  intro σ _
  rw [f.map_smul_univ]
  simp [smul_eq_mul, mul_comm]

/-- The diagonal polynomial has degree at most its multilinear order. -/
theorem diagonalPolynomial_totalDegree_le {d n : ℕ}
    (f : MultilinearMap ℝ (fun _ : Fin n => Fin d → ℝ) ℝ) :
    (diagonalPolynomial f).totalDegree ≤ n := by
  classical
  unfold diagonalPolynomial
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro σ _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp only [MvPolynomial.totalDegree_C, zero_add]
  calc
    _ ≤ ∑ i : Fin n, (X (σ i) : MvPolynomial (Fin d) ℝ).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    _ = n := by simp

noncomputable def taylorPolynomial {d : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin d → ℝ) ℝ) (N : ℕ) :
    MvPolynomial (Fin d) ℝ :=
  ∑ n ∈ Finset.range N, diagonalPolynomial (p n).toMultilinearMap

/-- The finite analytic partial sum is evaluation of a genuine multivariate
polynomial, whose support automatically groups identical exponent vectors. -/
theorem eval_taylorPolynomial {d : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin d → ℝ) ℝ) (N : ℕ) (y : Fin d → ℝ) :
    MvPolynomial.eval y (taylorPolynomial p N) = p.partialSum N y := by
  simp [taylorPolynomial, FormalMultilinearSeries.partialSum, eval_diagonalPolynomial]

/-- The Taylor polynomial through orders below N has total degree below N
when N is positive. -/
theorem taylorPolynomial_totalDegree_lt {d : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin d → ℝ) ℝ) {N : ℕ} (hN : 0 < N) :
    (taylorPolynomial p N).totalDegree < N := by
  unfold taylorPolynomial
  apply lt_of_le_of_lt (MvPolynomial.totalDegree_finsetSum _ _) ?_
  apply (Finset.sup_lt_iff hN).mpr
  intro n hn
  exact lt_of_le_of_lt (diagonalPolynomial_totalDegree_le _) (Finset.mem_range.mp hn)

/-- The partial sum expanded over genuinely distinct multiindices, rather than
coordinate sequences. Coefficients of repeated monomials have been combined. -/
theorem partialSum_eq_sum_support {d : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin d → ℝ) ℝ) (N : ℕ) (y : Fin d → ℝ) :
    p.partialSum N y = ∑ e ∈ (taylorPolynomial p N).support,
      (taylorPolynomial p N).coeff e * ∏ i : Fin d, y i ^ e i := by
  rw [← eval_taylorPolynomial, MvPolynomial.eval_eq']

/-- Every monomial that survives coefficient aggregation has degree below N. -/
theorem support_degree_lt {d : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin d → ℝ) ℝ) {N : ℕ} (hN : 0 < N)
    (e : Fin d →₀ ℕ) (he : e ∈ (taylorPolynomial p N).support) :
    e.sum (fun _ k => k) < N :=
  lt_of_le_of_lt (MvPolynomial.le_totalDegree he) (taylorPolynomial_totalDegree_lt p hN)

#print axioms partialSum_eq_sum_support
#print axioms support_degree_lt
#print axioms eval_diagonalPolynomial
#print axioms diagonalPolynomial_totalDegree_le
#print axioms eval_taylorPolynomial
#print axioms taylorPolynomial_totalDegree_lt
end CandidateTaylorPolynomial
