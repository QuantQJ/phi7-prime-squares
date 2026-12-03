import CandidateDimension
import CandidateHomogeneous
import CandidateEvaluation
import CandidateAuxiliaries
import CandidateNormalization

/-! Coefficients on every projective alpha chart live in the rational-function
field in five variables. The embedding is injective on the fixed homogeneous
coefficient space, and the dimension argument produces relations independent
over this actual chart field. -/
namespace CandidateProjectiveAuxiliaries
open CandidateEvaluation
open scoped BigOperators
attribute [local instance high] Algebra.toModule

abbrev ChartPolynomial := MvPolynomial (Fin 5) ℚ
abbrev ChartField := FractionRing ChartPolynomial

/-- Move coordinate k to coordinate zero, and set it to one. -/
noncomputable def chartPolynomialMap (k : Fin 6) : W →ₗ[ℚ] ChartPolynomial :=
  ((CandidateHomogeneous.specializeFirst 5 1).toLinearMap.comp
    (MvPolynomial.renameEquiv ℚ (Equiv.swap 0 k)).toLinearMap).comp W.subtype

/-- The affine coordinates of the chart alpha_k=1, with the other coordinates
ordered after swapping k and zero. -/
def chartPoint (k : Fin 6) (x : Fin 5 → ℚ) : Fin 6 → ℚ :=
  fun i => (Fin.cons (1 : ℚ) x : Fin 6 → ℚ) (Equiv.swap 0 k i)

theorem chartPoint_coordinate (k : Fin 6) (x : Fin 5 → ℚ) :
    chartPoint k x k = 1 := by
  simp [chartPoint]

theorem eval_chartPolynomialMap (k : Fin 6) (x : Fin 5 → ℚ) (p : W) :
    MvPolynomial.eval x (chartPolynomialMap k p) =
      MvPolynomial.eval (chartPoint k x) p.val := by
  change MvPolynomial.eval x (CandidateHomogeneous.specializeFirst 5 1
    (MvPolynomial.rename (Equiv.swap 0 k) p.val)) = _
  rw [CandidateHomogeneous.eval_specializeFirst, MvPolynomial.eval_rename]
  rfl

theorem chartPolynomialMap_injective (k : Fin 6) :
    Function.Injective (chartPolynomialMap k) := by
  intro p q hpq
  apply Subtype.ext
  apply (MvPolynomial.renameEquiv ℚ (Equiv.swap 0 k)).injective
  have hp : (MvPolynomial.rename (Equiv.swap 0 k) p.val).IsHomogeneous 19 :=
    p.property.rename_isHomogeneous
  have hq : (MvPolynomial.rename (Equiv.swap 0 k) q.val).IsHomogeneous 19 :=
    q.property.rename_isHomogeneous
  have h := CandidateHomogeneous.specializeFirst_injective 5 19 (by norm_num : (1 : ℚ) ≠ 0)
    (a₁ := ⟨_, hp⟩) (a₂ := ⟨_, hq⟩) hpq
  exact congrArg Subtype.val h

noncomputable def chartCoefficientEmbedding (k : Fin 6) : W →ₗ[ℚ] ChartField :=
  (IsScalarTower.toAlgHom ℚ ChartPolynomial ChartField).toLinearMap.comp
    (chartPolynomialMap k)

theorem chartCoefficientEmbedding_injective (k : Fin 6) :
    Function.Injective (chartCoefficientEmbedding k) := by
  intro p q hpq
  apply chartPolynomialMap_injective k
  exact IsFractionRing.injective ChartPolynomial ChartField hpq

/-- On every projective chart, small rank produces two relations on the
original points independent over the rational-function field in five variables. -/
theorem independent_chart_auxiliaries {ι : Type*}
    (a b : ι → Fin 6 → ℚ) (k : Fin 6)
    (hRank : Module.finrank ℚ (evaluationMap a b).range < 212520) :
    ∃ c d : Fin 6 → W,
      (∀ t, ∑ j, MvPolynomial.eval (a t) (c j).val * b t j = 0) ∧
      (∀ t, ∑ j, MvPolynomial.eval (a t) (d j).val * b t j = 0) ∧
      LinearIndependent ChartField
        ![(fun j => chartCoefficientEmbedding k (c j)),
          (fun j => chartCoefficientEmbedding k (d j))] := by
  obtain ⟨c, d, hind⟩ := CandidateDimension.candidate_independent_auxiliaries
    (chartCoefficientEmbedding k) (chartCoefficientEmbedding_injective k)
    (evaluationMap a b) CandidateHomogeneous.finrank_W hRank
  exact ⟨c.val, d.val, (mem_kernel_iff a b c.val).mp c.property,
    (mem_kernel_iff a b d.val).mp d.property, hind⟩

theorem independent_chart_auxiliaries_of_minors {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a b : ι → Fin 6 → ℚ) (k : Fin 6)
    (hminor : ∀ (r : Fin 212520 → ι) (s : Fin 212520 → Fin 255024),
      Function.Injective r → Function.Injective s →
        ((CandidateAuxiliaries.evaluationMatrix a b).submatrix r s).det = 0) :
    ∃ c d : Fin 6 → W,
      (∀ t, ∑ j, MvPolynomial.eval (a t) (c j).val * b t j = 0) ∧
      (∀ t, ∑ j, MvPolynomial.eval (a t) (d j).val * b t j = 0) ∧
      LinearIndependent ChartField
        ![(fun j => chartCoefficientEmbedding k (c j)),
          (fun j => chartCoefficientEmbedding k (d j))] := by
  apply independent_chart_auxiliaries a b k
  rw [← CandidateAuxiliaries.evaluationMatrix_rank a b]
  exact CandidateMinors.rank_lt_of_minors_vanish _ _ hminor

/-- Normalized-chart minors give relations on the original arithmetic
points, independent over the five-variable projective chart field. -/
theorem original_chart_auxiliaries_of_normalized_minors
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → Fin 6 → ℚ) (r s : ι → ℚ) (k : Fin 6)
    (hr : ∀ t, r t ≠ 0) (hs : ∀ t, s t ≠ 0)
    (hminor : ∀ (u : Fin 212520 → ι) (v : Fin 212520 → Fin 255024),
      Function.Injective u → Function.Injective v →
        ((CandidateAuxiliaries.evaluationMatrix
          (fun t j => a t j / r t) (fun t j => b t j / s t)).submatrix u v).det = 0) :
    ∃ c d : Fin 6 → W,
      (∀ t, ∑ j, MvPolynomial.eval (a t) (c j).val * b t j = 0) ∧
      (∀ t, ∑ j, MvPolynomial.eval (a t) (d j).val * b t j = 0) ∧
      LinearIndependent ChartField
        ![(fun j => chartCoefficientEmbedding k (c j)),
          (fun j => chartCoefficientEmbedding k (d j))] := by
  obtain ⟨c, d, hc, hd, hind⟩ := independent_chart_auxiliaries_of_minors
    (fun t j => a t j / r t) (fun t j => b t j / s t) k hminor
  refine ⟨c, d, ?_, ?_, hind⟩
  · intro t
    exact (CandidateNormalization.normalized_vanishing_iff
      (a t) (b t) (r t) (s t) (hr t) (hs t) c).mp (hc t)
  · intro t
    exact (CandidateNormalization.normalized_vanishing_iff
      (a t) (b t) (r t) (s t) (hr t) (hs t) d).mp (hd t)

#print axioms original_chart_auxiliaries_of_normalized_minors
#print axioms chartPoint_coordinate
#print axioms eval_chartPolynomialMap
#print axioms chartPolynomialMap_injective
#print axioms chartCoefficientEmbedding_injective
#print axioms independent_chart_auxiliaries
#print axioms independent_chart_auxiliaries_of_minors
end CandidateProjectiveAuxiliaries
