import Mathlib

/-! Explicit six-coordinate Phi_7 chart polynomials, represented by matrices.
The universal identities below do not assume invertibility or a field model.
Connecting an arithmetic factorization to this multiplication matrix remains a
separate input. Variables are epsilon first, then the five free beta coordinates. -/
namespace CandidateCyclotomicChartFormulas
open Matrix MvPolynomial

abbrev Poly := MvPolynomial (Fin 6) ℝ

/-- Multiplication by z in the basis 1,z,...,z^5, using z^6=-1-z-...-z^5. -/
def companion {R : Type*} [CommRing R] : Matrix (Fin 6) (Fin 6) R :=
  fun i j => if j = 5 then -1 else if i.val = j.val + 1 then 1 else 0

/-- Remove the fixed coordinate j and shift the other coordinates past epsilon. -/
noncomputable def chartBeta (j i : Fin 6) : Poly :=
  if h : i = j then 1 else
    X ⟨(if i.val < j.val then i.val else i.val - 1) + 1, by
      have hi := i.isLt
      have hj := j.isLt
      have hij : i.val ≠ j.val := fun h' => h (Fin.ext h')
      split_ifs <;> omega⟩

@[simp] theorem chartBeta_self (j : Fin 6) : chartBeta j j = 1 := by
  simp [chartBeta]

/-- Multiplication by the normalized beta polynomial. -/
noncomputable def chartMatrix (j : Fin 6) : Matrix (Fin 6) (Fin 6) Poly :=
  ∑ i : Fin 6, chartBeta j i • (companion (R := Poly)) ^ i.val

noncomputable def chartNorm (j : Fin 6) : Poly := (chartMatrix j).det
noncomputable def chartAdjugate (j : Fin 6) : Matrix (Fin 6) (Fin 6) Poly :=
  (chartMatrix j).adjugate

def basisVector {R : Type*} [Zero R] [One R] (k : Fin 6) : Fin 6 → R :=
  Pi.single k 1

noncomputable def chartU (j : Fin 6) : Fin 6 → Poly :=
  (chartAdjugate j * chartAdjugate j) *ᵥ basisVector 0
noncomputable def chartV (j : Fin 6) : Fin 6 → Poly :=
  -((chartAdjugate j * chartAdjugate j) *ᵥ basisVector 1)
noncomputable def chartP (j : Fin 6) : Fin 6 → Poly :=
  chartU j + (X 0 : Poly) • chartV j

section Universal
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The two adjugate factors cancel two multiplication factors universally. -/
theorem square_mul_adjugate_square (M : Matrix n n R) :
    (M * M) * (M.adjugate * M.adjugate) = M.det ^ 2 • (1 : Matrix n n R) := by
  calc
    _ = (M * (M * M.adjugate)) * M.adjugate := by simp only [Matrix.mul_assoc]
    _ = M.det ^ 2 • (1 : Matrix n n R) := by
      rw [Matrix.mul_adjugate]
      simp [Matrix.mul_adjugate, smul_smul, pow_two]

theorem adjugate_square_mul_square (M : Matrix n n R) :
    (M.adjugate * M.adjugate) * (M * M) = M.det ^ 2 • (1 : Matrix n n R) := by
  calc
    _ = (M.adjugate * (M.adjugate * M)) * M := by simp only [Matrix.mul_assoc]
    _ = M.det ^ 2 • (1 : Matrix n n R) := by
      rw [Matrix.adjugate_mul]
      simp [Matrix.adjugate_mul, smul_smul, pow_two]

/-- Converts the coordinate factorization into the polynomial numerator identity. -/
theorem numerator_identity_of_mulVec (M : Matrix n n R) (a e₀ e₁ : n → R) (x : R)
    (h : (M * M) *ᵥ a = x • e₀ - e₁) :
    M.det ^ 2 • a = x • ((M.adjugate * M.adjugate) *ᵥ e₀) -
      (M.adjugate * M.adjugate) *ᵥ e₁ := by
  have hh := congrArg (fun v => (M.adjugate * M.adjugate) *ᵥ v) h
  simpa only [Matrix.mulVec_mulVec, adjugate_square_mul_square,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul] using hh
end Universal

/-- Explicit chart numerator identity for the constant epsilon coefficient. -/
theorem chartMatrix_square_mulVec_U (j : Fin 6) :
    (chartMatrix j * chartMatrix j) *ᵥ chartU j =
      chartNorm j ^ 2 • basisVector 0 := by
  simp only [chartU, chartAdjugate, Matrix.mulVec_mulVec, square_mul_adjugate_square,
    Matrix.smul_mulVec, Matrix.one_mulVec, chartNorm]

/-- Explicit chart numerator identity for the linear epsilon coefficient. -/
theorem chartMatrix_square_mulVec_V (j : Fin 6) :
    (chartMatrix j * chartMatrix j) *ᵥ chartV j =
      -(chartNorm j ^ 2 • basisVector 1) := by
  simp only [chartV, chartAdjugate, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    square_mul_adjugate_square, Matrix.smul_mulVec, Matrix.one_mulVec, chartNorm]

theorem chartMatrix_square_mulVec_P (j : Fin 6) :
    (chartMatrix j * chartMatrix j) *ᵥ chartP j =
      chartNorm j ^ 2 • basisVector 0 -
        (X 0 : Poly) • (chartNorm j ^ 2 • basisVector 1) := by
  simp only [chartP, Matrix.mulVec_add, Matrix.mulVec_smul,
    chartMatrix_square_mulVec_U, chartMatrix_square_mulVec_V, smul_neg, sub_eq_add_neg]

/-- A nonzero evaluated norm forces at least one actual numerator coordinate
at epsilon zero to be nonzero; no field interpretation is assumed. -/
theorem exists_eval_chartU_ne_zero (j : Fin 6) (c : Fin 6 → ℝ)
    (hN : eval c (chartNorm j) ≠ 0) :
    ∃ i : Fin 6, eval c (chartU j i) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have hh := congrArg (fun v : Fin 6 → Poly => eval c (v 0))
    (chartMatrix_square_mulVec_U j)
  have hz : eval c (chartNorm j) ^ 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, map_sum, map_mul, h, basisVector,
      Pi.smul_apply, smul_eq_mul] using hh.symm
  exact (pow_ne_zero 2 hN) hz

noncomputable def evaluatedChartMatrix (j : Fin 6) (c : Fin 6 → ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ := (eval c).mapMatrix (chartMatrix j)

/-- Evaluation commutes with the adjugate-square numerator construction. -/
theorem eval_adjugate_square_basis (j : Fin 6) (c : Fin 6 → ℝ) (k i : Fin 6) :
    eval c (((chartAdjugate j * chartAdjugate j) *ᵥ basisVector k) i) =
      (((evaluatedChartMatrix j c).adjugate * (evaluatedChartMatrix j c).adjugate)
        *ᵥ basisVector k) i := by
  have hb : (eval c) ∘ (basisVector k : Fin 6 → Poly) = basisVector k := by
    funext t
    simp [basisVector, Pi.single_apply]
  rw [RingHom.map_mulVec, hb]
  change (((eval c).mapMatrix (chartAdjugate j * chartAdjugate j)) *ᵥ _) i = _
  rw [map_mul]
  simp only [chartAdjugate, RingHom.map_adjugate, evaluatedChartMatrix]

/-- The actual evaluated chart formulas satisfy the numerator identity whenever
the arithmetic coordinates satisfy the explicit multiplication-matrix equation. -/
theorem evaluated_chart_numerator_identity (j : Fin 6) (c a : Fin 6 → ℝ) (x : ℝ)
    (h : (evaluatedChartMatrix j c * evaluatedChartMatrix j c) *ᵥ a =
      x • basisVector 0 - basisVector 1) (i : Fin 6) :
    eval c (chartNorm j) ^ 2 * a i =
      x * eval c (chartU j i) + eval c (chartV j i) := by
  have hh := congrArg (fun v : Fin 6 → ℝ => v i)
    (numerator_identity_of_mulVec (evaluatedChartMatrix j c) a
      (basisVector 0) (basisVector 1) x h)
  simpa only [chartNorm, RingHom.map_det, chartU, chartV, Pi.neg_apply,
    map_neg, eval_adjugate_square_basis, evaluatedChartMatrix, Pi.smul_apply,
    smul_eq_mul, Pi.sub_apply, sub_eq_add_neg] using hh

end CandidateCyclotomicChartFormulas

#print axioms CandidateCyclotomicChartFormulas.square_mul_adjugate_square
#print axioms CandidateCyclotomicChartFormulas.numerator_identity_of_mulVec
#print axioms CandidateCyclotomicChartFormulas.chartMatrix_square_mulVec_P

#print axioms CandidateCyclotomicChartFormulas.chartBeta_self
#print axioms CandidateCyclotomicChartFormulas.adjugate_square_mul_square
#print axioms CandidateCyclotomicChartFormulas.chartMatrix_square_mulVec_U
#print axioms CandidateCyclotomicChartFormulas.chartMatrix_square_mulVec_V
#print axioms CandidateCyclotomicChartFormulas.exists_eval_chartU_ne_zero

#print axioms CandidateCyclotomicChartFormulas.eval_adjugate_square_basis
#print axioms CandidateCyclotomicChartFormulas.evaluated_chart_numerator_identity
