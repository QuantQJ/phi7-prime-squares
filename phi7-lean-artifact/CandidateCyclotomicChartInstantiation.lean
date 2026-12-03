import CandidateCyclotomicChartFormulas
import CandidateChartCenterTransfer
import CandidateChartUniformSize
import CandidateHomogeneousRationalColumns

/-! Actual companion-matrix chart polynomials instantiated in the uniform
weighted determinant theorem. Arithmetic field-to-coordinate reduction is a
separate obligation; no determinant bound is assumed here. -/
namespace CandidateCyclotomicChartInstantiation
open MvPolynomial Filter Topology
open CandidateCyclotomicChartFormulas CandidateChartCenterTransfer
open CandidateWeightedDeterminant

/-- Normalized beta coordinates are bounded and have norm separated from zero;
coordinate zero is the epsilon-zero center. -/
def normRegion (j : Fin 6) (η : ℝ) : Set (Fin 6 → ℝ) :=
  (Set.Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ)) ∩ {c | c 0 = 0}) ∩
    {c | η ≤ |eval c (chartNorm j)|}

theorem isCompact_normRegion (j : Fin 6) (η : ℝ) :
    IsCompact (normRegion j η) := by
  apply IsCompact.inter_right
  · exact isCompact_Icc.inter_right (isClosed_eq (continuous_apply 0) continuous_const)
  · exact isClosed_le continuous_const (continuous_eval (chartNorm j)).abs

theorem normRegion_zero (j : Fin 6) (η : ℝ) :
    ∀ c ∈ normRegion j η, c 0 = 0 := by
  intro c hc
  exact hc.1.2

theorem normRegion_norm_ne_zero (j : Fin 6) (η : ℝ) (hη : 0 < η)
    (c : Fin 6 → ℝ) (hc : c ∈ normRegion j η) :
    eval c (chartNorm j) ≠ 0 :=
  abs_pos.mp (hη.trans_le hc.2)

/-- On the derived compact center set, the actual chart coordinate denominator
is nonzero, with no nonvanishing assumption on that denominator. -/
theorem chartP_ne_zero_on_centers
    (j k : Fin 6) (η m : ℝ) (hm : 0 < m)
    (c : Fin 6 → ℝ)
    (hc : c ∈ centerSet (normRegion j η) (chartU j) k m) :
    eval c (chartP j k) ≠ 0 := by
  have hzero := normRegion_zero j η c hc.1
  have hbound : m / 2 ≤ |eval c (chartP j k)| := by
    simpa [chartP, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzero] using hc.2
  exact abs_pos.mp ((half_pos hm).trans_le hbound)

/-- Concrete cyclotomic ratio columns, including their beta coordinate factor,
instantiate the uniform determinant theorem on the derived compact centers. -/
theorem cyclotomic_columns_det_bound
    {ι : Type*} [Fintype ι]
    (j k : Fin 6) (η m : ℝ) (hm : 0 < m)
    (A : ι → MvPolynomial (Fin 6) ℝ)
    (hA : ∀ t, (A t).IsHomogeneous 19) (l : ι → Fin 6) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℝ in atTop,
      ∀ s : Fin 212520 → ι,
      ∀ c ∈ centerSet (normRegion j η) (chartU j) k m,
      ∀ y : Fin 212520 → Fin 6 → ℝ,
      (∀ i r, |y i r| ≤ H ^ (-coordinateWeight r)) →
      |Matrix.det (fun i t =>
        eval (fun r => eval (c+y i) (chartP j r) /
          eval (c+y i) (chartP j k)) (A (s t)) *
          eval (c+y i) (chartBeta j (l (s t))))| ≤
        C * H ^ (-(3816946891 / 5000 : ℝ)) := by
  exact CandidateHomogeneousRationalColumns.homogeneous_columns_det_bound_all_selections
    (centerSet (normRegion j η) (chartU j) k m)
    (isCompact_centerSet _ (isCompact_normRegion j η) _ k m)
    (chartP j) k A hA (fun t => chartBeta j (l t))
    (chartP_ne_zero_on_centers j k η m hm)

/-- The norm-separated region itself supplies the center-transfer constants.
Neither a lower bound for U nor a perturbation estimate is assumed. -/
theorem cyclotomic_center_transfer
    (j : Fin 6) (η : ℝ) (hη : 0 < η) :
    ∃ m > 0, ∀ᶠ H : ℝ in atTop,
      ∀ c ∈ normRegion j η, ∀ ε : ℝ, |ε| ≤ 1 / H →
      ∀ k : Fin 6,
      (∀ i, |eval c (chartU j i) + ε * eval c (chartV j i)| ≤
        |eval c (chartU j k) + ε * eval c (chartV j k)|) →
      c ∈ centerSet (normRegion j η) (chartU j) k m := by
  have hne : ∀ c ∈ normRegion j η,
      (fun i => eval c (chartU j i)) ≠ 0 := by
    intro c hc hz
    obtain ⟨i, hi⟩ := exists_eval_chartU_ne_zero j c
      (normRegion_norm_ne_zero j η hη c hc)
    exact hi (congrFun hz i)
  obtain ⟨m, hm, hlarge, hpert⟩ :=
    CandidateChartUniformSize.compact_eventually_small_perturbation
      (normRegion j η) (isCompact_normRegion j η) (chartU j) (chartV j) hne
  refine ⟨m, hm, ?_⟩
  filter_upwards [hpert] with H hH
  intro c hc ε hε k hk
  exact mem_centerSet_of_maximal_perturbation
    (normRegion j η) (chartU j) (chartV j) k m ε c hc
    (hlarge c hc) (hH c hc ε hε) hk

/-- The explicit cyclotomic chart has both derived admissible centers and the
uniform determinant bound, for the same positive center threshold m. -/
theorem cyclotomic_chart_instantiated
    {ι : Type*} [Fintype ι]
    (j : Fin 6) (η : ℝ) (hη : 0 < η)
    (A : ι → MvPolynomial (Fin 6) ℝ)
    (hA : ∀ t, (A t).IsHomogeneous 19) (l : ι → Fin 6) :
    ∃ m > 0,
      (∀ᶠ H : ℝ in atTop,
        ∀ c ∈ normRegion j η, ∀ ε : ℝ, |ε| ≤ 1 / H →
        ∀ k : Fin 6,
        (∀ i, |eval c (chartU j i) + ε * eval c (chartV j i)| ≤
          |eval c (chartU j k) + ε * eval c (chartV j k)|) →
        c ∈ centerSet (normRegion j η) (chartU j) k m) ∧
      ∀ k : Fin 6, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℝ in atTop,
        ∀ s : Fin 212520 → ι,
        ∀ c ∈ centerSet (normRegion j η) (chartU j) k m,
        ∀ y : Fin 212520 → Fin 6 → ℝ,
        (∀ i r, |y i r| ≤ H ^ (-coordinateWeight r)) →
        |Matrix.det (fun i t =>
          eval (fun r => eval (c+y i) (chartP j r) /
            eval (c+y i) (chartP j k)) (A (s t)) *
            eval (c+y i) (chartBeta j (l (s t))))| ≤
          C * H ^ (-(3816946891 / 5000 : ℝ)) := by
  obtain ⟨m, hm, hcenters⟩ := cyclotomic_center_transfer j η hη
  exact ⟨m, hm, hcenters, fun k => cyclotomic_columns_det_bound j k η m hm A hA l⟩

#print axioms isCompact_normRegion
#print axioms normRegion_zero
#print axioms normRegion_norm_ne_zero
#print axioms chartP_ne_zero_on_centers
#print axioms cyclotomic_columns_det_bound
#print axioms cyclotomic_center_transfer
#print axioms cyclotomic_chart_instantiated
end CandidateCyclotomicChartInstantiation
