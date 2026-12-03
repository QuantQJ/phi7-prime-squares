import Mathlib

/-!
A genuine uniform analytic remainder estimate on shrinking weighted boxes.
Analyticity is the input, rather than an assumed remainder bound. The finite
Taylor polynomial is represented by a formal multilinear series partial sum.
-/
namespace CandidateAnalyticRemainder

open Filter Topology

/-- If all coordinate weights are at least a positive a, an analytic function's
Taylor remainder after total degrees below N is uniformly O(H^(-a*N)) on the
whole weighted box. The constant and height threshold are independent of the
point in that box. -/
theorem weighted_box_remainder_norm
    {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Fin d → ℝ) → F)
    (p : FormalMultilinearSeries ℝ (Fin d → ℝ) F) (x : Fin d → ℝ)
    (hf : HasFPowerSeriesAt f p x) (N : ℕ)
    (w : Fin d → ℝ) (a : ℝ) (ha : 0 < a) (hw : ∀ i, a ≤ w i) :
    ∃ C > 0, ∀ᶠ H : ℝ in atTop, ∀ y : Fin d → ℝ,
      (∀ i, |y i| ≤ H ^ (-w i)) →
      ‖f (x + y) - p.partialSum N y‖ ≤ C * H ^ (-(a * N)) := by
  obtain ⟨C, hC, hb⟩ := Asymptotics.isBigO_iff'.mp (hf.isBigO_sub_partialSum_pow N)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hb
  have hsmall : ∀ᶠ H : ℝ in atTop, H ^ (-a) < ε :=
    (tendsto_rpow_neg_atTop ha).eventually (gt_mem_nhds hε)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with H hHε hH
  intro y hy
  have hn : ‖y‖ ≤ H ^ (-a) := by
    apply (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (by linarith) _)).mpr
    intro i
    exact (hy i).trans (Real.rpow_le_rpow_of_exponent_le hH (neg_le_neg (hw i)))
  have hmem : y ∈ Metric.ball (0 : Fin d → ℝ) ε := by
    simpa [Metric.mem_ball, dist_zero_right] using hn.trans_lt hHε
  have hbound := hball hmem
  change ‖f (x + y) - p.partialSum N y‖ ≤ C * ‖‖y‖ ^ N‖ at hbound
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg y) N)] at hbound
  calc
    ‖f (x + y) - p.partialSum N y‖ ≤ C * ‖y‖ ^ N := hbound
    _ ≤ C * (H ^ (-a)) ^ N := by gcongr
    _ = C * H ^ (-(a * N)) := by
      rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ H)]
      congr 2
      ring

/-- Scalar version of the uniform weighted-box estimate. -/
theorem weighted_box_remainder
    {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (p : FormalMultilinearSeries ℝ (Fin d → ℝ) ℝ) (x : Fin d → ℝ)
    (hf : HasFPowerSeriesAt f p x) (N : ℕ)
    (w : Fin d → ℝ) (a : ℝ) (ha : 0 < a) (hw : ∀ i, a ≤ w i) :
    ∃ C > 0, ∀ᶠ H : ℝ in atTop, ∀ y : Fin d → ℝ,
      (∀ i, |y i| ≤ H ^ (-w i)) →
      |f (x + y) - p.partialSum N y| ≤ C * H ^ (-(a * N)) := by
  simpa only [Real.norm_eq_abs] using weighted_box_remainder_norm f p x hf N w a ha hw

#print axioms weighted_box_remainder_norm
#print axioms weighted_box_remainder
end CandidateAnalyticRemainder
