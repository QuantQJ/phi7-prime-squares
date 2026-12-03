import CandidateCompactRationalDeterminant

/-!
For a finite family of polynomial numerators, a single constant and height
threshold work for every ordered column selection, including selections with
repeated columns, uniformly over compact centers and weighted row boxes.
-/
namespace CandidateCompactRationalSelections

open Filter Topology MvPolynomial
open CandidateWeightedDeterminant
open scoped BigOperators

universe u

/-- Finite column selection preserves the compact-uniform rational determinant
bound. Neither its constant nor its height threshold depends on the selection. -/
theorem rational_det_bound_all_selections
    {ι : Type u} [Fintype ι]
    (K : Set (Fin 6 → ℝ)) (hK : IsCompact K)
    (Q : ι → MvPolynomial (Fin 6) ℝ)
    (q : MvPolynomial (Fin 6) ℝ)
    (hne : ∀ c ∈ K, eval c q ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℝ in atTop,
      ∀ s : Fin 212520 → ι, ∀ c ∈ K,
      ∀ y : Fin 212520 → Fin 6 → ℝ,
      (∀ i k, |y i k| ≤ H ^ (-coordinateWeight k)) →
      |Matrix.det (fun i j => eval (c + y i) (Q (s j)) / eval (c + y i) q)| ≤
        C * H ^ (-(3816946891 / 5000 : ℝ)) := by
  classical
  have sum_bound {α : Type u} [Fintype α] (f : α → ℝ)
      (hf : ∀ i, 0 ≤ f i) (i : α) : f i ≤ ∑ j, f j := by
    exact Finset.single_le_sum (fun t _ => hf t) (Finset.mem_univ i)
  have hsel := fun s : Fin 212520 → ι =>
    CandidateCompactRationalDeterminant.rational_det_bound_on_compact K hK
      (fun j => Q (s j)) q hne
  choose C hC hbound using hsel
  refine ⟨∑ s, C s, Finset.sum_nonneg (fun s _ => hC s), ?_⟩
  have hall := Filter.eventually_all.mpr hbound
  filter_upwards [hall, eventually_ge_atTop (1 : ℝ)] with H hH hHone
  intro s c hc y hy
  apply (hH s c hc y hy).trans
  apply mul_le_mul_of_nonneg_right
  · exact sum_bound C hC s
  · exact Real.rpow_nonneg (by linarith) _

#print axioms rational_det_bound_all_selections
end CandidateCompactRationalSelections
