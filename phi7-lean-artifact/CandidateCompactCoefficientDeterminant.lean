import CandidateTaylorFinite

/-!
Compact uniformity for finite weighted determinant expansions. The coefficient
minor sum is continuous in the center, so compactness supplies a single constant
for every center and every scale. No uniform determinant bound is assumed.
-/
namespace CandidateCompactCoefficientDeterminant

open Matrix Finset

/-- The explicit finite coefficient constant from the injective expansion. -/
noncomputable def coefficientConstant
    {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (C : Matrix κ n ℝ) : ℝ := by
  classical
  exact ∑ f : n → κ with Function.Injective f, |(C.submatrix f id).det|

theorem coefficientConstant_nonneg
    {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (C : Matrix κ n ℝ) : 0 ≤ coefficientConstant C := by
  classical
  exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- Entrywise continuous coefficients give a continuous coefficient minor sum. -/
theorem continuous_coefficientConstant
    {X n κ : Type*} [TopologicalSpace X]
    [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (C : X → Matrix κ n ℝ)
    (hC : ∀ k i, Continuous (fun c => C c k i)) :
    Continuous (fun c => coefficientConstant (C c)) := by
  classical
  unfold coefficientConstant
  apply continuous_finsetSum
  intro f _
  apply Continuous.abs
  apply Continuous.matrix_det
  exact continuous_pi (fun i => continuous_pi (fun j => hC (f i) j))

/-- Compactness bounds the explicit coefficient sum, including for an empty set. -/
theorem coefficientConstant_bounded_on_compact
    {X n κ : Type*} [TopologicalSpace X]
    [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (K : Set X) (hK : IsCompact K) (C : X → Matrix κ n ℝ)
    (hC : ∀ k i, Continuous (fun c => C c k i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c ∈ K, coefficientConstant (C c) ≤ B := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (continuous_coefficientConstant C hC).continuousOn
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro c hc
  calc
    coefficientConstant (C c) ≤ ‖coefficientConstant (C c)‖ := le_abs_self _
    _ ≤ B := hB c hc
    _ ≤ max 0 B := le_max_right _ _

/-- A uniform weighted determinant estimate over every center of a compact set.
The evaluation matrix may depend arbitrarily on the center and scale, provided
its entries satisfy the displayed weighted bounds. -/
theorem weighted_det_bound_on_compact
    {X n κ : Type*} [TopologicalSpace X]
    [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (K : Set X) (hK : IsCompact K) (C : X → Matrix κ n ℝ)
    (hC : ∀ k i, Continuous (fun c => C c k i))
    (w : κ → ℝ) (W : ℝ)
    (hweight : ∀ f : n → κ, Function.Injective f → W ≤ ∑ i, w (f i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c ∈ K, ∀ H : ℝ, 1 ≤ H →
      ∀ P : Matrix n κ ℝ, (∀ i k, |P i k| ≤ H ^ (-w k)) →
      |(P * C c).det| ≤ B * H ^ (-W) := by
  obtain ⟨B, hB0, hB⟩ := coefficientConstant_bounded_on_compact K hK C hC
  refine ⟨B, hB0, ?_⟩
  intro c hc H hH P hP
  calc
    |(P * C c).det| ≤ coefficientConstant (C c) * H ^ (-W) := by
      simpa [coefficientConstant] using
        CandidateTaylorFinite.weighted_finite_det_bound P (C c) w H W hH hP hweight
    _ ≤ B * H ^ (-W) := mul_le_mul_of_nonneg_right (hB c hc)
      (Real.rpow_nonneg (le_trans zero_le_one hH) _)

/-- The six-dimensional center and 212520-row specialization. -/
theorem candidate_weighted_det_bound_on_compact
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (K : Set (Fin 6 → ℝ)) (hK : IsCompact K)
    (C : (Fin 6 → ℝ) → Matrix κ (Fin 212520) ℝ)
    (hC : ∀ k i, Continuous (fun c => C c k i))
    (w : κ → ℝ) (W : ℝ)
    (hweight : ∀ f : Fin 212520 → κ,
      Function.Injective f → W ≤ ∑ i, w (f i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c ∈ K, ∀ H : ℝ, 1 ≤ H →
      ∀ P : Matrix (Fin 212520) κ ℝ, (∀ i k, |P i k| ≤ H ^ (-w k)) →
      |(P * C c).det| ≤ B * H ^ (-W) :=
  weighted_det_bound_on_compact K hK C hC w W hweight

#print axioms coefficientConstant_nonneg
#print axioms continuous_coefficientConstant
#print axioms coefficientConstant_bounded_on_compact
#print axioms weighted_det_bound_on_compact
#print axioms candidate_weighted_det_bound_on_compact

end CandidateCompactCoefficientDeterminant
