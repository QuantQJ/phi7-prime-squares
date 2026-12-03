import Mathlib

/-! An automation experiment that discharges a real chart obligation:
polynomial combinations of rational coordinates are analytic where the
denominator is nonzero. Actual chart formulas/nonvanishing and uniformity
over centers are separate obligations. -/
namespace CandidateRationalChartAnalytic

@[fun_prop]
theorem polynomial_eval_analytic {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : AnalyticAt ℝ (fun z => MvPolynomial.eval z P) x := by
  exact (AnalyticOnNhd.eval_continuousLinearMap
    (ContinuousLinearMap.id ℝ (Fin n → ℝ)) P) x (Set.mem_univ x)

@[fun_prop]
theorem polynomial_composition_analytic {n d : ℕ}
    (P : MvPolynomial (Fin n) ℝ) (g : (Fin d → ℝ) → Fin n → ℝ)
    (x : Fin d → ℝ) (hg : ∀ i, AnalyticAt ℝ (fun z => g z i) x) :
    AnalyticAt ℝ (fun z => MvPolynomial.eval (g z) P) x := by
  exact AnalyticAt.aeval_mvPolynomial hg P

/-- `fun_prop` supplies the analytic closure proof for a rational chart column. -/
theorem rational_chart_column_analytic
    (A : MvPolynomial (Fin 6) ℝ)
    (P : Fin 6 → MvPolynomial (Fin 6) ℝ)
    (Q R : MvPolynomial (Fin 6) ℝ) (x : Fin 6 → ℝ)
    (hQ : MvPolynomial.eval x Q ≠ 0) :
    AnalyticAt ℝ (fun z =>
      MvPolynomial.eval (fun i => MvPolynomial.eval z (P i) / MvPolynomial.eval z Q) A *
      MvPolynomial.eval z R) x := by
  fun_prop (disch := assumption)

/-- The tactic-generated analytic result really supplies the power series
required by the analytic determinant theorem. -/
theorem rational_chart_column_has_series
    (A : MvPolynomial (Fin 6) ℝ)
    (P : Fin 6 → MvPolynomial (Fin 6) ℝ)
    (Q R : MvPolynomial (Fin 6) ℝ) (x : Fin 6 → ℝ)
    (hQ : MvPolynomial.eval x Q ≠ 0) :
    ∃ p : FormalMultilinearSeries ℝ (Fin 6 → ℝ) ℝ,
      HasFPowerSeriesAt (fun z =>
        MvPolynomial.eval (fun i => MvPolynomial.eval z (P i) / MvPolynomial.eval z Q) A *
        MvPolynomial.eval z R) p x := by
  exact rational_chart_column_analytic A P Q R x hQ

#print axioms polynomial_eval_analytic
#print axioms polynomial_composition_analytic
#print axioms rational_chart_column_analytic
#print axioms rational_chart_column_has_series

end CandidateRationalChartAnalytic
