import CandidateAuxiliaries
import CandidateNormalization

/-! The normalized-chart minor criterion produces homogeneous relations on
the original points, not merely relations on their normalized coordinates. -/
namespace CandidateChartAuxiliaries

open CandidateEvaluation CandidateAuxiliaries
open scoped BigOperators
attribute [local instance high] Algebra.toModule

theorem original_auxiliaries_of_normalized_minors
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → Fin 6 → ℚ) (r s : ι → ℚ)
    (hr : ∀ t, r t ≠ 0) (hs : ∀ t, s t ≠ 0)
    (hminor : ∀ (u : Fin 212520 → ι) (v : Fin 212520 → Fin 255024),
      Function.Injective u → Function.Injective v →
      ((evaluationMatrix (fun t j => a t j / r t)
        (fun t j => b t j / s t)).submatrix u v).det = 0) :
    ∃ c d : Fin 6 → W,
      (∀ t, ∑ j, MvPolynomial.eval (a t) (c j).val * b t j = 0) ∧
      (∀ t, ∑ j, MvPolynomial.eval (a t) (d j).val * b t j = 0) ∧
      LinearIndependent K ![(fun j => coefficientEmbedding (c j)),
                            (fun j => coefficientEmbedding (d j))] := by
  obtain ⟨c, d, hc, hd, hind⟩ := independent_auxiliaries_of_minors
    (fun t j => a t j / r t) (fun t j => b t j / s t) hminor
  refine ⟨c, d, ?_, ?_, hind⟩
  · intro t
    exact (CandidateNormalization.normalized_vanishing_iff
      (a t) (b t) (r t) (s t) (hr t) (hs t) c).mp (hc t)
  · intro t
    exact (CandidateNormalization.normalized_vanishing_iff
      (a t) (b t) (r t) (s t) (hr t) (hs t) d).mp (hd t)

#print axioms original_auxiliaries_of_normalized_minors

end CandidateChartAuxiliaries
