import CandidateProjectiveAuxiliaries
import CandidateDenominator
import CandidateRationalEliminant

/-! From vanishing minors on a box to the auxiliary rows used by the box count.

* `det_eq_zero_of_abs_lt`: a rational determinant whose rows are cleared to integers by
  `d i`, and whose absolute value is less than `1 / |∏ d i|`, is zero.
* `chart_minor_ne_zero`: rows of degree-19 forms that are independent over the chart
  field have a `2 × 2` minor that is a nonzero polynomial.
* `box_auxiliary_rows`: if every `212520 × 212520` minor of the normalized evaluation
  matrix of a family of points vanishes, there are two rows of rational forms,
  homogeneous of degree 19, with a nonzero `2 × 2` minor, whose auxiliary relations
  vanish at every point of the family. These are the row hypotheses of
  `CandidateBoxEliminantCount.box_count_cyclotomic`. -/
namespace CandidateBoxAuxiliaries

open CandidateEvaluation CandidateProjectiveAuxiliaries

theorem det_eq_zero_of_abs_lt {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℚ) (d : n → ℚ) (M : Matrix n n ℤ)
    (hclear : ∀ i j, d i * A i j = (M i j : ℚ)) (hd : ∀ i, d i ≠ 0)
    (hlt : |A.det| < 1 / |∏ i, d i|) : A.det = 0 := by
  by_contra h
  exact absurd (CandidateDenominator.determinant_lower_bound A d M hclear hd h) (not_le.mpr hlt)

theorem chart_minor_ne_zero (k : Fin 6) (c d : Fin 6 → W)
    (h : LinearIndependent ChartField
      ![(fun j => chartCoefficientEmbedding k (c j)),
        (fun j => chartCoefficientEmbedding k (d j))]) :
    ∃ m n, (c m).val * (d n).val - (c n).val * (d m).val ≠ 0 := by
  let φ : MvPolynomial (Fin 6) ℚ →ₐ[ℚ] ChartPolynomial :=
    (CandidateHomogeneous.specializeFirst 5 1).comp
      (MvPolynomial.renameEquiv ℚ (Equiv.swap 0 k)).toAlgHom
  have hφ : ∀ p : W, chartPolynomialMap k p = φ p.val := fun p => rfl
  have h' : LinearIndependent ChartField
      ![(fun j => algebraMap ChartPolynomial ChartField (φ (c j).val)),
        (fun j => algebraMap ChartPolynomial ChartField (φ (d j).val))] := h
  obtain ⟨m, n, hmn⟩ := CandidateRationalEliminant.exists_minor_ne_zero
    (fun j => φ (c j).val) (fun j => φ (d j).val) h'
  refine ⟨m, n, fun h0 => hmn ?_⟩
  have := congrArg φ h0
  simpa only [map_sub, map_mul, map_zero] using this

theorem box_auxiliary_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → Fin 6 → ℚ) (r s : ι → ℚ) (k : Fin 6)
    (hr : ∀ t, r t ≠ 0) (hs : ∀ t, s t ≠ 0)
    (hminor : ∀ (u : Fin 212520 → ι) (v : Fin 212520 → Fin 255024),
      Function.Injective u → Function.Injective v →
        ((CandidateAuxiliaries.evaluationMatrix
          (fun t j => a t j / r t) (fun t j => b t j / s t)).submatrix u v).det = 0) :
    ∃ c d : Fin 6 → MvPolynomial (Fin 6) ℚ,
      (∀ j, (c j).IsHomogeneous 19) ∧ (∀ j, (d j).IsHomogeneous 19) ∧
      (∃ m n, c m * d n - c n * d m ≠ 0) ∧
      (∀ t, ∑ j, MvPolynomial.eval (a t) (c j) * b t j = 0) ∧
      (∀ t, ∑ j, MvPolynomial.eval (a t) (d j) * b t j = 0) := by
  obtain ⟨c, d, hc, hd, hind⟩ :=
    original_chart_auxiliaries_of_normalized_minors a b r s k hr hs hminor
  exact ⟨fun j => (c j).val, fun j => (d j).val, fun j => (c j).property,
    fun j => (d j).property, chart_minor_ne_zero k c d hind, hc, hd⟩

#print axioms det_eq_zero_of_abs_lt
#print axioms chart_minor_ne_zero
#print axioms box_auxiliary_rows

end CandidateBoxAuxiliaries
