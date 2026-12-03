import CandidateDimension
import CandidateHomogeneous
import CandidateEvaluation
import CandidateMinors

/-! The dimension argument instantiated with actual homogeneous coefficient
polynomials, their fraction field, and evaluation on rational points. -/
namespace CandidateAuxiliaries

open CandidateEvaluation
open scoped BigOperators

attribute [local instance high] Algebra.toModule

/-- The concrete auxiliary-polynomial conclusion. The only remaining research
hypothesis here is the rank bound on the actual evaluation map. -/
theorem independent_auxiliaries {ι : Type*} (a b : ι → Fin 6 → ℚ)
    (hRank : Module.finrank ℚ (evaluationMap a b).range < 212520) :
    ∃ c d : Fin 6 → W,
      (∀ t, ∑ j, MvPolynomial.eval (a t) (c j).val * b t j = 0) ∧
      (∀ t, ∑ j, MvPolynomial.eval (a t) (d j).val * b t j = 0) ∧
      LinearIndependent K ![(fun j => coefficientEmbedding (c j)),
                            (fun j => coefficientEmbedding (d j))] := by
  obtain ⟨c, d, hind⟩ := CandidateDimension.candidate_independent_auxiliaries
    coefficientEmbedding coefficientEmbedding_injective (evaluationMap a b)
    CandidateHomogeneous.finrank_W hRank
  exact ⟨c.val, d.val, (mem_kernel_iff a b c.val).mp c.property,
    (mem_kernel_iff a b d.val).mp d.property, hind⟩

/-- The evaluation matrix in a fixed basis of the actual polynomial row space. -/
noncomputable def rowBasis : Module.Basis (Fin 255024) ℚ (Fin 6 → W) :=
  Module.finBasisOfFinrankEq ℚ (Fin 6 → W) CandidateHomogeneous.finrank_six_rows

noncomputable def evaluationMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → Fin 6 → ℚ) : Matrix ι (Fin 255024) ℚ :=
  LinearMap.toMatrix rowBasis (Pi.basisFun ℚ ι) (evaluationMap a b)

theorem evaluationMatrix_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → Fin 6 → ℚ) :
    (evaluationMatrix a b).rank = Module.finrank ℚ (evaluationMap a b).range := by
  rw [Matrix.rank_eq_finrank_range_toLin (evaluationMatrix a b) (Pi.basisFun ℚ ι) rowBasis]
  rw [evaluationMatrix, Matrix.toLin_toMatrix]

/-- Vanishing of the actual evaluation matrix's large minors now suffices;
neither coefficient-space dimension nor injectivity is left as a hypothesis. -/
theorem independent_auxiliaries_of_minors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → Fin 6 → ℚ)
    (hminor : ∀ (r : Fin 212520 → ι) (s : Fin 212520 → Fin 255024),
      Function.Injective r → Function.Injective s →
        ((evaluationMatrix a b).submatrix r s).det = 0) :
    ∃ c d : Fin 6 → W,
      (∀ t, ∑ j, MvPolynomial.eval (a t) (c j).val * b t j = 0) ∧
      (∀ t, ∑ j, MvPolynomial.eval (a t) (d j).val * b t j = 0) ∧
      LinearIndependent K ![(fun j => coefficientEmbedding (c j)),
                            (fun j => coefficientEmbedding (d j))] := by
  apply independent_auxiliaries a b
  rw [← evaluationMatrix_rank a b]
  exact CandidateMinors.rank_lt_of_minors_vanish _ _ hminor

#print axioms independent_auxiliaries
#print axioms rowBasis
#print axioms evaluationMatrix
#print axioms evaluationMatrix_rank
#print axioms independent_auxiliaries_of_minors

end CandidateAuxiliaries
