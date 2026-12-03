import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
A maximal coordinate of a small perturbation remains bounded away from zero
at its unperturbed center. Applied to polynomial charts P = U + X₀ V, this
produces compact center sets on which the actual denominator Pₖ^19 is nonzero.
-/
namespace CandidateChartCenterTransfer

open MvPolynomial

/-- The maximizing coordinate is chosen after perturbation. It need not
maximize the unperturbed vector. -/
theorem maximal_perturbation_lower_bound
    (U V : Fin 6 → ℝ) (ε m : ℝ) (k : Fin 6)
    (hlarge : ∃ i, m ≤ |U i|)
    (hpert : ∀ i, |ε * V i| ≤ m / 4)
    (hmax : ∀ i, |U i + ε * V i| ≤ |U k + ε * V k|) :
    m / 2 ≤ |U k| := by
  obtain ⟨i, hi⟩ := hlarge
  have hi_triangle : |U i| ≤ |U i + ε * V i| + |ε * V i| := by
    simpa using abs_sub (U i + ε * V i) (ε * V i)
  have hk_triangle := abs_add_le (U k) (ε * V k)
  have hpi := hpert i
  have hpk := hpert k
  have hm := hmax i
  linarith

/-- The fixed center region for coordinate k. -/
def centerSet (E : Set (Fin 6 → ℝ)) (U : Fin 6 → MvPolynomial (Fin 6) ℝ)
    (k : Fin 6) (m : ℝ) : Set (Fin 6 → ℝ) :=
  E ∩ {c | m / 2 ≤ |eval c (U k)|}

/-- Restricting a compact parameter region by the coordinate lower bound
preserves compactness. -/
theorem isCompact_centerSet
    (E : Set (Fin 6 → ℝ)) (hE : IsCompact E)
    (U : Fin 6 → MvPolynomial (Fin 6) ℝ) (k : Fin 6) (m : ℝ) :
    IsCompact (centerSet E U k m) := by
  exact hE.inter_right (isClosed_le continuous_const (continuous_eval (U k)).abs)

/-- Polynomial perturbation, with coordinate zero reserved for epsilon. -/
noncomputable def chartPolynomial (U V : Fin 6 → MvPolynomial (Fin 6) ℝ) (k : Fin 6) :
    MvPolynomial (Fin 6) ℝ := U k + X 0 * V k

/-- On the epsilon-zero slice the perturbed polynomial is exactly U. -/
theorem eval_chartPolynomial_zero
    (U V : Fin 6 → MvPolynomial (Fin 6) ℝ) (k : Fin 6)
    (c : Fin 6 → ℝ) (hc : c 0 = 0) :
    eval c (chartPolynomial U V k) = eval c (U k) := by
  simp [chartPolynomial, hc]

/-- The actual degree-19 common denominator has an explicit positive-size
lower bound on the compact center region in the epsilon-zero slice. -/
theorem denominator_lower_bound_on_centerSet
    (E : Set (Fin 6 → ℝ))
    (U V : Fin 6 → MvPolynomial (Fin 6) ℝ) (k : Fin 6)
    (m : ℝ) (hm : 0 < m) (hzero : ∀ c ∈ E, c 0 = 0)
    (c : Fin 6 → ℝ) (hc : c ∈ centerSet E U k m) :
    (m / 2) ^ 19 ≤ |eval c ((chartPolynomial U V k) ^ 19)| := by
  rw [eval_pow, abs_pow, eval_chartPolynomial_zero U V k c (hzero c hc.1)]
  exact pow_le_pow_left₀ (by positivity) hc.2 19

/-- In particular, the polynomial denominator used by the rational determinant
bound is nonvanishing on every center in the compact chart region. -/
theorem denominator_ne_zero_on_centerSet
    (E : Set (Fin 6 → ℝ))
    (U V : Fin 6 → MvPolynomial (Fin 6) ℝ) (k : Fin 6)
    (m : ℝ) (hm : 0 < m) (hzero : ∀ c ∈ E, c 0 = 0) :
    ∀ c ∈ centerSet E U k m, eval c ((chartPolynomial U V k) ^ 19) ≠ 0 := by
  intro c hc
  have hbound := denominator_lower_bound_on_centerSet E U V k m hm hzero c hc
  have hpos : 0 < (m / 2) ^ 19 := by positivity
  exact abs_pos.mp (hpos.trans_le hbound)

/-- The perturbation/maximal-coordinate hypotheses place the chosen center
in the fixed chart region; membership is a conclusion, not an assumption. -/
theorem mem_centerSet_of_maximal_perturbation
    (E : Set (Fin 6 → ℝ)) (U V : Fin 6 → MvPolynomial (Fin 6) ℝ)
    (k : Fin 6) (m ε : ℝ) (c : Fin 6 → ℝ) (hc : c ∈ E)
    (hlarge : ∃ i, m ≤ |eval c (U i)|)
    (hpert : ∀ i, |ε * eval c (V i)| ≤ m / 4)
    (hmax : ∀ i, |eval c (U i) + ε * eval c (V i)| ≤
      |eval c (U k) + ε * eval c (V k)|) :
    c ∈ centerSet E U k m := by
  exact ⟨hc, maximal_perturbation_lower_bound
    (fun i => eval c (U i)) (fun i => eval c (V i)) ε m k hlarge hpert hmax⟩

#print axioms maximal_perturbation_lower_bound
#print axioms isCompact_centerSet
#print axioms eval_chartPolynomial_zero
#print axioms denominator_lower_bound_on_centerSet
#print axioms denominator_ne_zero_on_centerSet
#print axioms mem_centerSet_of_maximal_perturbation
end CandidateChartCenterTransfer
