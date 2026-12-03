import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
Every fixed rational basis has coordinates bounded by the archimedean mixed
embedding norm. The coefficient map is extended to a real linear map using
mathlib's mixed-space lattice basis; its operator norm supplies the constant.
-/
namespace CandidateEmbeddingCoefficientBound

open NumberField
open scoped Classical BigOperators

/-- A fixed rational basis admits a uniform coefficient bound on all field
elements, derived from the mixed embedding and finite-dimensional continuity. -/
theorem exists_coefficient_bound
    (K : Type*) [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a : K, ∀ i : ι,
      |(b.repr a i : ℝ)| ≤ D * ‖mixedEmbedding K a‖ := by
  let B := mixedEmbedding.latticeBasis K
  let T : mixedEmbedding.mixedSpace K →ₗ[ℝ] (ι → ℝ) :=
    B.constr ℝ (fun j i => (b.repr (integralBasis K j) i : ℝ))
  have hTb (j) : T (mixedEmbedding K (integralBasis K j)) =
      (fun i => (b.repr (integralBasis K j) i : ℝ)) := by
    rw [← mixedEmbedding.latticeBasis_apply K j]
    exact B.constr_basis ℝ _ j
  have hT (a : K) : T (mixedEmbedding K a) = (fun i => (b.repr a i : ℝ)) := by
    conv_lhs => rw [← (integralBasis K).sum_repr a]
    simp only [map_sum, map_rat_smul, hTb]
    ext i
    have hrepr := congrArg (fun x : K => (b.repr x i : ℝ))
      ((integralBasis K).sum_repr a)
    simp only [map_sum, map_smul] at hrepr
    simpa [Rat.smul_def] using hrepr
  let L : mixedEmbedding.mixedSpace K →L[ℝ] (ι → ℝ) :=
    ⟨T, T.continuous_of_finiteDimensional⟩
  refine ⟨‖L‖, norm_nonneg _, ?_⟩
  intro a i
  have hcoord := norm_le_pi_norm (L (mixedEmbedding K a)) i
  have hop := L.le_opNorm (mixedEmbedding K a)
  have heq : L (mixedEmbedding K a) = fun i => (b.repr a i : ℝ) := hT a
  rw [heq] at hcoord hop
  exact hcoord.trans hop

#print axioms exists_coefficient_bound
end CandidateEmbeddingCoefficientBound
