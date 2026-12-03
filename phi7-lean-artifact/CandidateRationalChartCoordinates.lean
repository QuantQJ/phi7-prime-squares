import CandidateCyclotomicChartEvaluation

/-! Rational coefficient vectors give actual six-variable beta chart points,
and chart evaluation agrees with coefficient extension of their matrices. -/
namespace CandidateRationalChartCoordinates
open Matrix MvPolynomial CandidateCyclotomicChartFormulas
open scoped BigOperators

noncomputable def coordinateMatrix {R : Type*} [CommRing R] (b : Fin 6 → R) :
    Matrix (Fin 6) (Fin 6) R := ∑ i, b i • companion ^ i.val

theorem map_companion {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f.mapMatrix (companion (R := R)) = companion (R := S) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, companion]
  split_ifs <;> simp

theorem map_coordinateMatrix {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (b : Fin 6 → R) :
    f.mapMatrix (coordinateMatrix b) = coordinateMatrix (fun i => f (b i)) := by
  unfold coordinateMatrix
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hs (r : R) (M : Matrix (Fin 6) (Fin 6) R) :
      f.mapMatrix (r • M) = f r • f.mapMatrix M := by
    ext k l
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hs, map_pow, map_companion]

theorem evaluatedChartMatrix_eq (j : Fin 6) (c : Fin 6 → ℝ) :
    evaluatedChartMatrix j c = coordinateMatrix (fun i => eval c (chartBeta j i)) := by
  exact map_coordinateMatrix (eval c) (chartBeta j)

/-- The epsilon-zero point formed from a normalized rational beta vector. -/
noncomputable def center (j : Fin 6) (b : Fin 6 → ℚ) (k : Fin 6) : ℝ :=
  if hk : k = 0 then 0 else
    if k.val ≤ j.val then (b ⟨k.val-1, by have := k.isLt; omega⟩ : ℝ) else (b k : ℝ)

theorem center_zero (j : Fin 6) (b : Fin 6 → ℚ) : center j b 0 = 0 := by
  simp [center]

theorem eval_chartBeta_center (j i : Fin 6) (b : Fin 6 → ℚ) (hb : b j = 1) :
    eval (center j b) (chartBeta j i) = (b i : ℝ) := by
  fin_cases j <;> fin_cases i <;> norm_num [chartBeta, center] at * <;> simp [hb]

theorem matrix_at_center (j : Fin 6) (b : Fin 6 → ℚ) (hb : b j = 1) :
    evaluatedChartMatrix j (center j b) =
      (algebraMap ℚ ℝ).mapMatrix (coordinateMatrix b) := by
  rw [evaluatedChartMatrix_eq, map_coordinateMatrix]
  congr 1
  funext i
  exact eval_chartBeta_center j i b hb

theorem norm_at_center (j : Fin 6) (b : Fin 6 → ℚ) (hb : b j = 1) :
    eval (center j b) (chartNorm j) = ((coordinateMatrix b).det : ℝ) := by
  rw [chartNorm, RingHom.map_det]
  change (evaluatedChartMatrix j (center j b)).det = _
  rw [matrix_at_center j b hb, ← RingHom.map_det]
  rfl

#print axioms map_companion
#print axioms map_coordinateMatrix
#print axioms evaluatedChartMatrix_eq
#print axioms center_zero
#print axioms eval_chartBeta_center
#print axioms matrix_at_center
#print axioms norm_at_center
end CandidateRationalChartCoordinates
