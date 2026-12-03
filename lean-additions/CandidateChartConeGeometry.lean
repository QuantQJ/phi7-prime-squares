import Mathlib
import CandidateRationalChartAnalytic
import CandidateCyclotomicChartInstantiation
import CandidateBoxAssignment

/-! Uniform ratio regularity on the actual compact cyclotomic chart centers,
and the resulting transverse cone estimate. -/
namespace CandidateChartConeGeometry
open scoped NNReal
open MvPolynomial Metric CandidateChartCenterTransfer
open CandidateCyclotomicChartFormulas CandidateCyclotomicChartInstantiation

/-- Polynomial ratios are uniformly Lipschitz on a fixed neighborhood of a compact
set where their common denominator is nonzero. Both the radius and constant are derived. -/
theorem polynomial_ratios_uniform_lipschitz
    (E : Set (Fin 6 → ℝ)) (hE : IsCompact E)
    (P : Fin 6 → MvPolynomial (Fin 6) ℝ) (Q : MvPolynomial (Fin 6) ℝ)
    (hQ : ∀ x ∈ E, eval x Q ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ L : ℝ≥0,
      LipschitzOnWith L (fun x i => eval x (P i) / eval x Q) (cthickening ρ E) := by
  have hopen : IsOpen {x : Fin 6 → ℝ | eval x Q ≠ 0} :=
    isOpen_ne.preimage (continuous_eval Q)
  obtain ⟨ρ, hρ, hsub⟩ := hE.exists_cthickening_subset_open hopen hQ
  have hloc : LocallyLipschitzOn (cthickening ρ E)
      (fun x i => eval x (P i) / eval x Q) := by
    intro x hx
    have hdiff : ContDiffAt ℝ 1 (fun x i => eval x (P i) / eval x Q) x := by
      apply contDiffAt_pi.mpr
      intro i
      exact (CandidateRationalChartAnalytic.polynomial_eval_analytic (P i) x).contDiffAt.div
        (CandidateRationalChartAnalytic.polynomial_eval_analytic Q x).contDiffAt (hsub hx)
    obtain ⟨L, t, ht, hL⟩ := hdiff.exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hE.cthickening
  exact ⟨ρ, hρ, L, hL⟩

/-- Instantiation with the manuscript's actual six numerator polynomials.
Denominator nonvanishing is derived from center-set membership. -/
theorem cyclotomic_ratios_uniform_lipschitz
    (j k : Fin 6) (η m : ℝ) (hm : 0 < m) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ L : ℝ≥0,
      LipschitzOnWith L (fun x i => eval x (chartP j i) / eval x (chartP j k))
        (cthickening ρ (centerSet (normRegion j η) (chartU j) k m)) := by
  exact polynomial_ratios_uniform_lipschitz _
    (isCompact_centerSet _ (isCompact_normRegion j η) _ k m)
    (chartP j) (chartP j k) (chartP_ne_zero_on_centers j k η m hm)

/-- Convert closeness of normalized alpha ratios into the actual integer-coordinate
cone bound. The radial size is the only size estimate assumed here. -/
theorem cone_of_lipschitz_ratios
    (E : Set (Fin 6 → ℝ)) (f : (Fin 6 → ℝ) → Fin 6 → ℝ)
    (ρ δ U : ℝ) (L : ℝ≥0)
    (hL : LipschitzOnWith L f (cthickening ρ E))
    (c y : Fin 6 → ℝ) (hc : c ∈ E) (hclose : dist y c ≤ δ) (hδ : δ ≤ ρ)
    (a : Fin 6 → ℝ) (k : Fin 6) (hk : a k ≠ 0)
    (hsize : |a k| ≤ U) (hratio : ∀ i, a i / a k = f y i) :
    ∀ i, |a i - a k * f c i| ≤ U * (L : ℝ) * δ := by
  have hUn : 0 ≤ U := (abs_nonneg (a k)).trans hsize
  have hδn : 0 ≤ δ := dist_nonneg.trans hclose
  have hy : y ∈ cthickening ρ E := mem_cthickening_of_dist_le y c ρ E hc (hclose.trans hδ)
  have hc' : c ∈ cthickening ρ E := self_subset_cthickening E hc
  have hd : dist (f y) (f c) ≤ (L : ℝ) * δ :=
    (hL.dist_le_mul y hy c hc').trans (mul_le_mul_of_nonneg_left hclose L.coe_nonneg)
  intro i
  have hcoord : |f y i - f c i| ≤ (L : ℝ) * δ := by
    simpa only [Real.dist_eq] using (dist_le_pi_dist (f y) (f c) i).trans hd
  have he : a i - a k * f c i = a k * (f y i - f c i) := by
    rw [← hratio i]
    field_simp
  rw [he, abs_mul]
  calc
    |a k| * |f y i - f c i| ≤ U * ((L : ℝ) * δ) :=
      mul_le_mul hsize hcoord (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- A beta box plus the small epsilon coordinate gives the full six-coordinate distance.
Centers are chosen on epsilon=0, and their remaining coordinates come from the same box. -/
theorem box_point_distance (M : ℕ) (hM : 0 < M)
    (x z : Fin 5 → ℝ) (ε : ℝ) (hε : |ε| ≤ 1 / (M : ℝ))
    (hbox : CandidateBoxAssignment.boxIndex M x = CandidateBoxAssignment.boxIndex M z) :
    dist (Fin.cons ε x : Fin 6 → ℝ) (Fin.cons (0 : ℝ) z : Fin 6 → ℝ) ≤ 1 / (M : ℝ) := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [Real.dist_eq] using hε
  · simpa only [Fin.cons_succ, Real.dist_eq] using
      (CandidateBoxAssignment.same_box_distance M hM x z hbox j).le

#print axioms polynomial_ratios_uniform_lipschitz
#print axioms cyclotomic_ratios_uniform_lipschitz
#print axioms cone_of_lipschitz_ratios
#print axioms box_point_distance
end CandidateChartConeGeometry
