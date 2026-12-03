import Mathlib
import CandidateMinors

/-! Uniform decay forces all minors to vanish beyond one common threshold, even
when the row set and the number of minors vary with the real scale H. The upper
and nonzero lower estimates remain explicit hypotheses. -/
namespace CandidateUniformVanishing
open Filter Topology Matrix Module

/-- A common threshold works for an arbitrary changing family of indices.
No finiteness assumption on the index types is needed. -/
theorem eventually_all_zero_of_power_bounds
    {I : ℝ → Type*} (f : (H : ℝ) → I H → ℝ)
    (C c D W : ℝ) (hc : 0 < c) (hgap : D < W)
    (hupper : ∀ᶠ H in atTop, ∀ i, |f H i| ≤ C * H ^ (-W))
    (hlower : ∀ᶠ H in atTop, ∀ i, f H i ≠ 0 → c * H ^ (-D) ≤ |f H i|) :
    ∀ᶠ H in atTop, ∀ i, f H i = 0 := by
  have ht : Tendsto (fun H : ℝ => C * H ^ (-(W-D))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hgap)).const_mul C
  have hsmall : ∀ᶠ H : ℝ in atTop, C * H ^ (-(W-D)) < c :=
    ht.eventually (gt_mem_nhds hc)
  filter_upwards [hupper, hlower, hsmall, eventually_gt_atTop (0 : ℝ)] with H hu hl hs hH
  intro i
  by_contra hf
  have hb := mul_le_mul_of_nonneg_right ((hl i hf).trans (hu i))
    (Real.rpow_nonneg hH.le D)
  have he1 : H ^ (-D) * H ^ D = (1 : ℝ) := by
    rw [← Real.rpow_add hH, neg_add_cancel, Real.rpow_zero]
  have he2 : H ^ (-W) * H ^ D = H ^ (-(W-D)) := by
    rw [← Real.rpow_add hH]
    congr 1
    ring
  rw [mul_assoc, mul_assoc, he1, he2, mul_one] at hb
  exact (not_le_of_gt hs) hb

/-- Actual rational matrices with scale-dependent row counts have small rank
once all their selected minors satisfy uniform power bounds with a strict gap. -/
theorem eventually_rank_lt_of_uniform_minor_bounds
    (m : ℝ → ℕ) (n r : ℕ) (A : (H : ℝ) → Matrix (Fin (m H)) (Fin n) ℚ)
    (C c D W : ℝ) (hc : 0 < c) (hgap : D < W)
    (hupper : ∀ᶠ H in atTop, ∀ (a : Fin r ↪ Fin (m H)) (b : Fin r ↪ Fin n),
      |((A H).submatrix a b).det| ≤ C * H ^ (-W))
    (hlower : ∀ᶠ H in atTop, ∀ (a : Fin r ↪ Fin (m H)) (b : Fin r ↪ Fin n),
      ((A H).submatrix a b).det ≠ 0 →
        c * H ^ (-D) ≤ |((A H).submatrix a b).det|) :
    ∀ᶠ H in atTop, (A H).rank < r := by
  let I : ℝ → Type := fun H => (Fin r ↪ Fin (m H)) × (Fin r ↪ Fin n)
  let f : (H : ℝ) → I H → ℝ := fun H i => ((A H).submatrix i.1 i.2).det
  have hu : ∀ᶠ H in atTop, ∀ i, |f H i| ≤ C * H ^ (-W) := by
    filter_upwards [hupper] with H h i
    simpa [f] using h i.1 i.2
  have hl : ∀ᶠ H in atTop, ∀ i, f H i ≠ 0 → c * H ^ (-D) ≤ |f H i| := by
    filter_upwards [hlower] with H h i hi
    have hiq : ((A H).submatrix i.1 i.2).det ≠ 0 := by
      intro hz
      exact hi (by simp [f, hz])
    simpa [f] using h i.1 i.2 hiq
  have hz := eventually_all_zero_of_power_bounds f C c D W hc hgap hu hl
  filter_upwards [hz] with H h
  apply CandidateMinors.rank_lt_of_minors_vanish (A H) r
  intro a b ha hb
  have ht := h (⟨a, ha⟩, ⟨b, hb⟩)
  dsimp [f] at ht
  exact_mod_cast ht

/-- The candidate's dimensions, still with a single threshold uniform over
all minors and an arbitrary changing number of rows. -/
theorem candidate_eventually_rank_bound
    (m : ℝ → ℕ) (A : (H : ℝ) → Matrix (Fin (m H)) (Fin 255024) ℚ)
    (C c D W : ℝ) (hc : 0 < c) (hgap : D < W)
    (hupper : ∀ᶠ H in atTop,
      ∀ (a : Fin 212520 ↪ Fin (m H)) (b : Fin 212520 ↪ Fin 255024),
      |((A H).submatrix a b).det| ≤ C * H ^ (-W))
    (hlower : ∀ᶠ H in atTop,
      ∀ (a : Fin 212520 ↪ Fin (m H)) (b : Fin 212520 ↪ Fin 255024),
      ((A H).submatrix a b).det ≠ 0 →
        c * H ^ (-D) ≤ |((A H).submatrix a b).det|) :
    ∀ᶠ H in atTop, finrank ℚ (A H).mulVecLin.range < 212520 :=
  eventually_rank_lt_of_uniform_minor_bounds m 255024 212520 A C c D W hc hgap hupper hlower

#print axioms eventually_all_zero_of_power_bounds
#print axioms eventually_rank_lt_of_uniform_minor_bounds
#print axioms candidate_eventually_rank_bound
end CandidateUniformVanishing
