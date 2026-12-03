import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.Tactic

/-!
Unit balancing derived from mathlib's Dirichlet fundamental cone and the
boundedness of its norm-at-most-one section. No balancing estimate is assumed.
-/
namespace CandidateUnitBalancing

open NumberField
open scoped Classical

/-- A fixed field-dependent constant balances every nonzero mixed-space vector
whose multiplicative norm is at most t to the field degree. -/
theorem exists_unit_norm_le_mul
    (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : mixedEmbedding.mixedSpace K,
      mixedEmbedding.norm z ≠ 0 → ∀ t : ℝ, 0 < t →
      mixedEmbedding.norm z ≤ t ^ Module.finrank ℚ K →
      ∃ u : (𝓞 K)ˣ, ‖u • z‖ ≤ C * t := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
    (mixedEmbedding.fundamentalCone.isBounded_normLeOne K)
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro z hz t ht hzt
  obtain ⟨u, hu⟩ := mixedEmbedding.fundamentalCone.exists_unit_smul_mem hz
  have hcone : t⁻¹ • (u • z) ∈ mixedEmbedding.fundamentalCone K :=
    mixedEmbedding.fundamentalCone.smul_mem_of_mem hu (inv_ne_zero ht.ne')
  have hnorm : mixedEmbedding.norm (t⁻¹ • (u • z)) ≤ 1 := by
    rw [mixedEmbedding.norm_smul, abs_of_pos (inv_pos.mpr ht),
      mixedEmbedding.norm_unit_smul]
    calc
      (t⁻¹) ^ Module.finrank ℚ K * mixedEmbedding.norm z ≤
          (t⁻¹) ^ Module.finrank ℚ K * t ^ Module.finrank ℚ K :=
        mul_le_mul_of_nonneg_left hzt (by positivity)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ ht.ne', one_pow]
  have hsmall : ‖t⁻¹ • (u • z)‖ ≤ max B 0 :=
    (hB _ ⟨hcone, hnorm⟩).trans (le_max_left _ _)
  refine ⟨u, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
    ← div_eq_inv_mul] at hsmall
  exact (div_le_iff₀ ht).mp hsmall

/-- Specialization to algebraic integers: a unit preserves integrality and
balances the archimedean embedding at the scale given by the absolute norm. -/
theorem exists_unit_mixedEmbedding_norm_le_mul
    (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : 𝓞 K, a ≠ 0 → ∀ t : ℝ, 0 < t →
      |(Algebra.norm ℚ (a : K) : ℝ)| ≤ t ^ Module.finrank ℚ K →
      ∃ u : (𝓞 K)ˣ, ‖mixedEmbedding K ((u : 𝓞 K) * a : 𝓞 K)‖ ≤ C * t := by
  obtain ⟨C, hC, hbound⟩ := exists_unit_norm_le_mul K
  refine ⟨C, hC, ?_⟩
  intro a ha t ht hnorm
  have haK : (a : K) ≠ 0 := by exact_mod_cast ha
  have hz : mixedEmbedding.norm (mixedEmbedding K (a : K)) ≠ 0 := by
    rw [mixedEmbedding.norm_eq_norm]
    exact_mod_cast (abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr haK) :
      |Algebra.norm ℚ (a : K)| ≠ 0)
  have hzbound : mixedEmbedding.norm (mixedEmbedding K (a : K)) ≤
      t ^ Module.finrank ℚ K := by
    simpa only [mixedEmbedding.norm_eq_norm, Rat.cast_abs] using hnorm
  obtain ⟨u, hu⟩ := hbound _ hz t ht hzbound
  refine ⟨u, ?_⟩
  simpa [mixedEmbedding.unitSMul_smul, map_mul] using hu

#print axioms exists_unit_norm_le_mul
#print axioms exists_unit_mixedEmbedding_norm_le_mul
end CandidateUnitBalancing
