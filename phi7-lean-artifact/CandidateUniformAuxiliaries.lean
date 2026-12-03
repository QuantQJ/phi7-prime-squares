import CandidateAuxiliaries
import CandidateUniformVanishing

/-! Uniform composition for varying finite evaluation sets. The two uniform
minor bounds remain explicit analytic/arithmetic obligations, rather than
being introduced as axioms. -/
namespace CandidateUniformAuxiliaries

open CandidateEvaluation CandidateAuxiliaries Filter
open scoped BigOperators
attribute [local instance high] Algebra.toModule

theorem eventually_independent_auxiliaries
    (m : ℝ → ℕ) (a b : (H : ℝ) → Fin (m H) → Fin 6 → ℚ)
    (C c : ℝ) (hc : 0 < c)
    (hupper : ∀ᶠ H in atTop,
      ∀ (r : Fin 212520 ↪ Fin (m H)) (s : Fin 212520 ↪ Fin 255024),
      |((evaluationMatrix (a H) (b H)).submatrix r s).det| ≤
        C * H ^ (-(3816946891 / 5000 : ℝ)))
    (hlower : ∀ᶠ H in atTop,
      ∀ (r : Fin 212520 ↪ Fin (m H)) (s : Fin 212520 ↪ Fin 255024),
      ((evaluationMatrix (a H) (b H)).submatrix r s).det ≠ 0 →
      c * H ^ (-(3807715527 / 5000 : ℝ)) ≤
        |((evaluationMatrix (a H) (b H)).submatrix r s).det|) :
    ∀ᶠ H in atTop, ∃ u v : Fin 6 → W,
      (∀ t, ∑ j, MvPolynomial.eval (a H t) (u j).val * b H t j = 0) ∧
      (∀ t, ∑ j, MvPolynomial.eval (a H t) (v j).val * b H t j = 0) ∧
      LinearIndependent K ![(fun j => coefficientEmbedding (u j)),
                            (fun j => coefficientEmbedding (v j))] := by
  have hr := CandidateUniformVanishing.candidate_eventually_rank_bound m
    (fun H => evaluationMatrix (a H) (b H)) C c
    (3807715527 / 5000) (3816946891 / 5000) hc (by norm_num) hupper hlower
  filter_upwards [hr] with H hH
  apply independent_auxiliaries
  rw [← evaluationMatrix_rank]
  exact hH

#print axioms eventually_independent_auxiliaries

end CandidateUniformAuxiliaries
