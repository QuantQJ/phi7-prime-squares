import CandidateChartConeGeometry

namespace CandidateUniformConeGeometry
open scoped NNReal BigOperators
open MvPolynomial Metric CandidateChartCenterTransfer CandidateChartConeGeometry
open CandidateCyclotomicChartFormulas CandidateCyclotomicChartInstantiation

/-- A single neighborhood radius and Lipschitz constant work for all 36 charts. -/
theorem all_charts_uniform_lipschitz (η : ℝ) (m : Fin 6 → ℝ) (hm : ∀ j, 0 < m j) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ L : ℝ≥0, ∀ j k : Fin 6,
      LipschitzOnWith L (fun x i => eval x (chartP j i) / eval x (chartP j k))
        (cthickening ρ (centerSet (normRegion j η) (chartU j) k (m j))) := by
  classical
  choose r hr L hL using fun j k : Fin 6 => cyclotomic_ratios_uniform_lipschitz j k η (m j) (hm j)
  let S : Finset ℝ := Finset.univ.image (fun p : Fin 6 × Fin 6 => r p.1 p.2)
  have hS : S.Nonempty := Finset.Nonempty.image Finset.univ_nonempty _
  let ρ := S.min' hS
  have hρ : 0 < ρ := by
    have hmemb : ρ ∈ S := Finset.min'_mem S hS
    obtain ⟨⟨j,k⟩, _, h⟩ := Finset.mem_image.mp hmemb
    rw [← h]
    exact hr j k
  have hrle : ∀ j k, ρ ≤ r j k := by
    intro j k
    exact Finset.min'_le S (r j k) (Finset.mem_image.mpr ⟨(j,k), Finset.mem_univ _, rfl⟩)
  let LL : ℝ≥0 := ∑ j, ∑ k, L j k
  have hLle : ∀ j k, L j k ≤ LL := by
    intro j k
    calc
      L j k ≤ ∑ b, L j b := Finset.single_le_sum (fun b _ => zero_le) (Finset.mem_univ k)
      _ ≤ LL := Finset.single_le_sum (f := fun a : Fin 6 => ∑ b : Fin 6, L a b)
        (fun a _ => zero_le) (Finset.mem_univ j)
  refine ⟨ρ, hρ, LL, ?_⟩
  intro j k
  exact ((hL j k).mono (cthickening_mono (hrle j k) _)).weaken (hLle j k)

#print axioms all_charts_uniform_lipschitz
end CandidateUniformConeGeometry
