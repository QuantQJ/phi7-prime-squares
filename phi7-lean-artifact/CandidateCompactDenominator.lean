import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
A continuous denominator nonvanishing on a compact set has a positive uniform
lower bound on a whole neighborhood, and hence on shrinking weighted boxes
about every center in the compact set.
-/
namespace CandidateCompactDenominator

open Filter Topology

/-- Compact nonvanishing gives a uniform lower bound on a neighborhood of all
centers. The neighborhood radius and lower bound are derived from compactness. -/
theorem uniform_neighborhood_lower_bound
    {d : ℕ} (K : Set (Fin d → ℝ)) (hK : IsCompact K)
    (q : (Fin d → ℝ) → ℝ) (hq : Continuous q)
    (hne : ∀ c ∈ K, q c ≠ 0) :
    ∃ δ > 0, ∃ r > 0, ∀ c ∈ K, ∀ y : Fin d → ℝ,
      ‖y‖ < r → δ ≤ |q (c + y)| := by
  by_cases hnonempty : K.Nonempty
  · obtain ⟨c₀, hc₀, hmin⟩ := hK.exists_isMinOn hnonempty hq.abs.continuousOn
    have hpos : 0 < |q c₀| := abs_pos.mpr (hne c₀ hc₀)
    have hopen : IsOpen {z | |q c₀| / 2 < |q z|} :=
      isOpen_lt continuous_const hq.abs
    have hsub : K ⊆ {z | |q c₀| / 2 < |q z|} := by
      intro c hc
      have hle : |q c₀| ≤ |q c| := hmin hc
      change |q c₀| / 2 < |q c|
      linarith
    obtain ⟨r, hr, hthick⟩ := hK.exists_thickening_subset_open hopen hsub
    refine ⟨|q c₀| / 2, by positivity, r, hr, ?_⟩
    intro c hc y hy
    apply le_of_lt
    apply hthick
    apply Metric.mem_thickening_iff.mpr
    refine ⟨c, hc, ?_⟩
    simpa [dist_eq_norm] using hy
  · refine ⟨1, by norm_num, 1, by norm_num, ?_⟩
    intro c hc
    exact (hnonempty ⟨c, hc⟩).elim

/-- A single positive lower bound works for every center in the compact set
and every point of its weighted box once the height is sufficiently large. -/
theorem weighted_box_lower_bound
    {d : ℕ} (K : Set (Fin d → ℝ)) (hK : IsCompact K)
    (q : (Fin d → ℝ) → ℝ) (hq : Continuous q)
    (hne : ∀ c ∈ K, q c ≠ 0)
    (w : Fin d → ℝ) (a : ℝ) (ha : 0 < a) (hw : ∀ i, a ≤ w i) :
    ∃ δ > 0, ∀ᶠ H : ℝ in atTop, ∀ c ∈ K, ∀ y : Fin d → ℝ,
      (∀ i, |y i| ≤ H ^ (-w i)) → δ ≤ |q (c + y)| := by
  obtain ⟨δ, hδ, r, hr, hbound⟩ := uniform_neighborhood_lower_bound K hK q hq hne
  have hsmall : ∀ᶠ H : ℝ in atTop, H ^ (-a) < r :=
    (tendsto_rpow_neg_atTop ha).eventually (gt_mem_nhds hr)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with H hHr hH
  intro c hc y hy
  apply hbound c hc y
  have hn : ‖y‖ ≤ H ^ (-a) := by
    apply (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (by linarith) _)).mpr
    intro i
    exact (hy i).trans (Real.rpow_le_rpow_of_exponent_le hH (neg_le_neg (hw i)))
  exact hn.trans_lt hHr

#print axioms uniform_neighborhood_lower_bound
#print axioms weighted_box_lower_bound
end CandidateCompactDenominator
