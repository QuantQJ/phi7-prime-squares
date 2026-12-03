import CandidateCompactPolynomialDeterminant
import CandidateCompactDenominator
import CandidateRationalDeterminant

/-! Uniform weighted determinant decay for rational functions with a common
polynomial denominator nonvanishing on a compact set of centers. -/
namespace CandidateCompactRationalDeterminant

open Filter Topology MvPolynomial
open CandidateWeightedDeterminant

/-- Both the constant and the eventual height threshold are uniform over all
centers in K and all row points in their shrinking weighted boxes. -/
theorem rational_det_bound_on_compact
    (K : Set (Fin 6 → ℝ)) (hK : IsCompact K)
    (Q : Fin 212520 → MvPolynomial (Fin 6) ℝ)
    (q : MvPolynomial (Fin 6) ℝ)
    (hne : ∀ c ∈ K, eval c q ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℝ in atTop, ∀ c ∈ K,
      ∀ y : Fin 212520 → Fin 6 → ℝ,
      (∀ i k, |y i k| ≤ H ^ (-coordinateWeight k)) →
      |Matrix.det (fun i j => eval (c + y i) (Q j) / eval (c + y i) q)| ≤
        C * H ^ (-(3816946891 / 5000 : ℝ)) := by
  classical
  obtain ⟨B, hB, hpoly⟩ :=
    CandidateCompactPolynomialDeterminant.compact_polynomial_evaluation_det_bound Q K hK
  have hw : ∀ k : Fin 6, (3331 / 20000 : ℝ) ≤ coordinateWeight k := by
    intro k
    unfold coordinateWeight
    split_ifs <;> norm_num
  obtain ⟨δ, hδ, hden⟩ := CandidateCompactDenominator.weighted_box_lower_bound
    K hK (fun c => eval c q) (continuous_eval q) hne coordinateWeight
    (3331 / 20000) (by norm_num) hw
  refine ⟨B / δ ^ 212520, div_nonneg hB (pow_nonneg hδ.le _), ?_⟩
  filter_upwards [hden, eventually_ge_atTop (1 : ℝ)] with H hd hH
  intro c hc y hy
  have hrow := CandidateRationalDeterminant.row_denominator_bound
    (fun i j => eval (c + y i) (Q j)) (fun i => eval (c + y i) q)
    δ hδ (fun i => hd c hc (y i) (hy i))
  calc
    _ ≤ |Matrix.det (fun i j => eval (c + y i) (Q j))| / δ ^ 212520 := by
      simpa using hrow
    _ ≤ (B * H ^ (-(3816946891 / 5000 : ℝ))) / δ ^ 212520 :=
      div_le_div_of_nonneg_right (hpoly c hc H hH y hy) (pow_nonneg hδ.le _)
    _ = _ := by ring

#print axioms rational_det_bound_on_compact
end CandidateCompactRationalDeterminant
