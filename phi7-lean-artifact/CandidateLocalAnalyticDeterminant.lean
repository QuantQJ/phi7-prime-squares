import CandidateWeightedDeterminant
import CandidateAnalyticRemainder
import CandidateDeterminantPerturbation

namespace CandidateLocalAnalyticDeterminant

open Filter Topology Finset Matrix
open CandidateWeightedDeterminant CandidateTaylorMatrix

/-- A common Taylor-remainder constant for a finite family of scalar columns.
The center is fixed throughout this theorem. -/
theorem uniform_column_remainder
    {n : Type*} [Fintype n]
    (f : n → (Fin 6 → ℝ) → ℝ)
    (p : n → FormalMultilinearSeries ℝ (Fin 6 → ℝ) ℝ)
    (x : Fin 6 → ℝ) (hf : ∀ j, HasFPowerSeriesAt (f j) (p j) x) (N : ℕ) :
    ∃ C ≥ 0, ∀ᶠ H : ℝ in atTop, ∀ y : Fin 6 → ℝ,
      (∀ k, |y k| ≤ H ^ (-coordinateWeight k)) → ∀ j,
      |f j (x + y) - (p j).partialSum N y| ≤ C * H ^ (-((3331 / 20000 : ℝ) * N)) := by
  classical
  have hw : ∀ k : Fin 6, (3331 / 20000 : ℝ) ≤ coordinateWeight k := by
    intro k
    unfold coordinateWeight
    split_ifs <;> norm_num
  have hcol := fun j => CandidateAnalyticRemainder.weighted_box_remainder
    (f j) (p j) x (hf j) N coordinateWeight (3331 / 20000) (by norm_num) hw
  choose c hc hb using hcol
  refine ⟨∑ j, c j, Finset.sum_nonneg (fun j _ => (hc j).le), ?_⟩
  filter_upwards [Filter.eventually_all.mpr hb, eventually_ge_atTop (1 : ℝ)] with H h Hpos
  intro y hy j
  apply (h j y hy).trans
  apply mul_le_mul_of_nonneg_right
  · exact Finset.single_le_sum (fun k _ => (hc k).le) (Finset.mem_univ j)
  · exact Real.rpow_nonneg (by linarith) _

/-- A genuine analytic determinant estimate at a fixed expansion center.
All constants and height thresholds may depend on the analytic columns and
this center; they are uniform over every row point in the shrinking box. -/
theorem fixed_center_analytic_det_bound
    (f : Fin 212520 → (Fin 6 → ℝ) → ℝ)
    (p : Fin 212520 → FormalMultilinearSeries ℝ (Fin 6 → ℝ) ℝ)
    (x : Fin 6 → ℝ) (hf : ∀ j, HasFPowerSeriesAt (f j) (p j) x) :
    ∃ C ≥ 0, ∀ᶠ H : ℝ in atTop, ∀ y : Fin 212520 → Fin 6 → ℝ,
      (∀ i k, |y i k| ≤ H ^ (-coordinateWeight k)) →
      |Matrix.det (fun i j => f j (x + y i))| ≤
        C * H ^ (-(3816946891 / 5000 : ℝ)) := by
  classical
  obtain ⟨C0, hC0, hb0⟩ := uniform_column_remainder f p x hf 0
  obtain ⟨C1, hC1, hb1⟩ := uniform_column_remainder f p x hf 5000000
  obtain ⟨L, hL, hpert⟩ :=
    CandidateDeterminantPerturbation.exists_det_perturbation_constant
      212520 (C0 + C1) (add_nonneg hC0 hC1)
  let Q := fun j => CandidateTaylorPolynomial.taylorPolynomial (p j) 5000000
  let K : ℝ := ∑ g : Fin 212520 → jetSupport Q with Function.Injective g,
    |((coefficientMatrix Q).submatrix g id).det|
  have hK : 0 ≤ K := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨K + L * C1, add_nonneg hK (mul_nonneg hL.le hC1), ?_⟩
  filter_upwards [hb0, hb1, eventually_ge_atTop (1 : ℝ)] with H h0 h1 hH
  intro y hy
  let A : Matrix (Fin 212520) (Fin 212520) ℝ := fun i j => f j (x + y i)
  let B : Matrix (Fin 212520) (Fin 212520) ℝ := fun i j => (p j).partialSum 5000000 (y i)
  have hpow : 0 ≤ H ^ (-(3816946891 / 5000 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hpow1 : H ^ (-(3816946891 / 5000 : ℝ)) ≤ 1 := by
    calc
      _ ≤ H ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
      _ = 1 := Real.rpow_zero H
  have hA : ∀ i j, |A i j| ≤ C0 := by
    intro i j
    simpa [A, FormalMultilinearSeries.partialSum] using h0 (y i) (hy i) j
  have hdiff : ∀ i j, |A i j - B i j| ≤ C1 * H ^ (-(3816946891 / 5000 : ℝ)) := by
    intro i j
    apply (h1 (y i) (hy i) j).trans
    apply mul_le_mul_of_nonneg_left _ hC1
    apply Real.rpow_le_rpow_of_exponent_le hH
    norm_num
  have hdiff1 : ∀ i j, |A i j - B i j| ≤ C1 := by
    intro i j
    exact (hdiff i j).trans (by nlinarith)
  have hB : ∀ i j, |B i j| ≤ C0 + C1 := by
    intro i j
    calc
      |B i j| = |A i j - (A i j - B i j)| := by rw [sub_sub_cancel]
      _ ≤ |A i j| + |A i j - B i j| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (A i j) 0 (A i j - B i j)
      _ ≤ C0 + C1 := add_le_add (hA i j) (hdiff1 i j)
  have hp := hpert A B (C1 * H ^ (-(3816946891 / 5000 : ℝ)))
    (mul_nonneg hC1 hpow)
    (fun i j => (hA i j).trans (le_add_of_nonneg_right hC1)) hB hdiff
  have hpoly := candidate_partialSum_det_bound p 5000000 y H hH hy
  change |B.det| ≤ K * H ^ (-(3816946891 / 5000 : ℝ)) at hpoly
  change |A.det| ≤ _
  calc
    |A.det| = |(A.det - B.det) + B.det| := by rw [sub_add_cancel]
    _ ≤ |A.det - B.det| + |B.det| := abs_add_le _ _
    _ ≤ L * (C1 * H ^ (-(3816946891 / 5000 : ℝ))) +
        K * H ^ (-(3816946891 / 5000 : ℝ)) := add_le_add hp hpoly
    _ = (K + L * C1) * H ^ (-(3816946891 / 5000 : ℝ)) := by ring

#print axioms fixed_center_analytic_det_bound
#print axioms uniform_column_remainder
end CandidateLocalAnalyticDeterminant
