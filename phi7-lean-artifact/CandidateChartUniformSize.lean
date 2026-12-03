import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
Compactness derives uniform sizes for polynomial chart vectors. A pointwise
nonzero U has a uniformly large coordinate; V is uniformly bounded. These
derived constants make the epsilon perturbation uniformly small at large H.
-/
namespace CandidateChartUniformSize

open MvPolynomial Filter Topology

/-- A nonzero polynomial vector on a compact region has a uniformly large
coordinate, and a second polynomial vector has a common upper bound. -/
theorem compact_vector_bounds
    (E : Set (Fin 6 → ℝ)) (hE : IsCompact E)
    (U V : Fin 6 → MvPolynomial (Fin 6) ℝ)
    (hne : ∀ c ∈ E, (fun i => eval c (U i)) ≠ 0) :
    ∃ m > 0, ∃ L ≥ 1, ∀ c ∈ E,
      (∃ i, m ≤ |eval c (U i)|) ∧ (∀ i, |eval c (V i)| ≤ L) := by
  have hU : Continuous (fun c : Fin 6 → ℝ => ‖fun i => eval c (U i)‖) :=
    (continuous_pi (fun i => continuous_eval (U i))).norm
  have hV : Continuous (fun c : Fin 6 → ℝ => ‖fun i => eval c (V i)‖) :=
    (continuous_pi (fun i => continuous_eval (V i))).norm
  by_cases hnonempty : E.Nonempty
  · obtain ⟨c₀, hc₀, hmin⟩ := hE.exists_isMinOn hnonempty hU.continuousOn
    obtain ⟨c₁, hc₁, hmax⟩ := hE.exists_isMaxOn hnonempty hV.continuousOn
    let m : ℝ := ‖fun i => eval c₀ (U i)‖
    let L : ℝ := max 1 ‖fun i => eval c₁ (V i)‖
    have hm : 0 < m := norm_pos_iff.mpr (hne c₀ hc₀)
    refine ⟨m, hm, L, le_max_left _ _, ?_⟩
    intro c hc
    constructor
    · have hminc : m ≤ ‖fun i => eval c (U i)‖ := hmin hc
      by_contra hcoord
      push Not at hcoord
      have hsmall : ‖fun i => eval c (U i)‖ < m :=
        (pi_norm_lt_iff hm).mpr (by simpa only [Real.norm_eq_abs] using hcoord)
      exact (not_lt_of_ge hminc) hsmall
    · intro i
      have hmaxc : ‖fun i => eval c (V i)‖ ≤ ‖fun i => eval c₁ (V i)‖ := hmax hc
      exact (norm_le_pi_norm (fun i => eval c (V i)) i).trans
        (hmaxc.trans (le_max_right _ _))
  · refine ⟨1, by norm_num, 1, by norm_num, ?_⟩
    intro c hc
    exact (hnonempty ⟨c, hc⟩).elim

/-- The upper bound for V implies a perturbation bound uniformly in centers
and epsilon whenever |epsilon| ≤ 1/H and H is sufficiently large. -/
theorem eventually_small_perturbation
    (E : Set (Fin 6 → ℝ)) (V : Fin 6 → MvPolynomial (Fin 6) ℝ)
    (m L : ℝ) (hm : 0 < m) (hL : 1 ≤ L)
    (hV : ∀ c ∈ E, ∀ i, |eval c (V i)| ≤ L) :
    ∀ᶠ H : ℝ in atTop, ∀ c ∈ E, ∀ ε : ℝ,
      |ε| ≤ 1 / H → ∀ i, |ε * eval c (V i)| ≤ m / 4 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (4 * L / m)]
    with H hH hlarge
  have hHpos : 0 < H := by linarith
  have hscale : 4 * L ≤ H * m := (div_le_iff₀ hm).mp hlarge
  intro c hc ε hε i
  calc
    |ε * eval c (V i)| = |ε| * |eval c (V i)| := abs_mul _ _
    _ ≤ |ε| * L := mul_le_mul_of_nonneg_left (hV c hc i) (abs_nonneg ε)
    _ ≤ (1 / H) * L := mul_le_mul_of_nonneg_right hε (by linarith)
    _ = L / H := by ring
    _ ≤ m / 4 := (div_le_iff₀ hHpos).mpr (by nlinarith)

/-- A pointwise nonvanishing polynomial chart vector on a compact region
supplies both the fixed positive coordinate size and the eventual perturbation
bound needed for the maximal-coordinate center transfer. -/
theorem compact_eventually_small_perturbation
    (E : Set (Fin 6 → ℝ)) (hE : IsCompact E)
    (U V : Fin 6 → MvPolynomial (Fin 6) ℝ)
    (hne : ∀ c ∈ E, (fun i => eval c (U i)) ≠ 0) :
    ∃ m > 0, (∀ c ∈ E, ∃ i, m ≤ |eval c (U i)|) ∧
      ∀ᶠ H : ℝ in atTop, ∀ c ∈ E, ∀ ε : ℝ,
        |ε| ≤ 1 / H → ∀ i, |ε * eval c (V i)| ≤ m / 4 := by
  obtain ⟨m, hm, L, hL, hbounds⟩ := compact_vector_bounds E hE U V hne
  exact ⟨m, hm, fun c hc => (hbounds c hc).1,
    eventually_small_perturbation E V m L hm hL (fun c hc => (hbounds c hc).2)⟩

#print axioms compact_vector_bounds
#print axioms eventually_small_perturbation
#print axioms compact_eventually_small_perturbation
end CandidateChartUniformSize
