import CandidateOccupiedBoxes
import CandidateMinorVanishing

/-! Box assignment and auxiliary rows for a finite arithmetic family in one chart.
The centers and weighted displacements are constructed, rather than assumed. -/
namespace CandidateOccupiedBoxRows
open MvPolynomial Matrix Filter Topology
open CandidateOccupiedBoxes CandidateWeightedDeterminant
open CandidateCyclotomicChartFormulas CandidateCyclotomicChartInstantiation
open CandidateChartCenterTransfer CandidateCyclotomicArithmeticChartBridge
open scoped BigOperators

theorem occupied_box_rows (η : ℝ) (hη : 0 < η) (S : ℝ) :
    ∃ m : Fin 6 → ℝ, (∀ j, 0 < m j) ∧ ∀ᶠ H : ℝ in atTop,
    ∀ (j k : Fin 6) (ι : Type) [Fintype ι] [DecidableEq ι]
      (a b : ι → Fin 6 → ℤ) (x : ι → ℤ) (point : ι → Fin 6 → ℝ),
    (∀ t, H ≤ (x t : ℝ)) →
    (∀ t, zeroCenter (point t) ∈ normRegion j η) →
    (∀ t, point t 0 = (x t : ℝ)⁻¹) →
    (∀ t, b t j ≠ 0) → (∀ t, a t k ≠ 0) →
    (∀ t v, |(a t v : ℝ)| ≤ |(a t k : ℝ)|) →
    (∀ t, (evaluatedChartMatrix j (zeroCenter (point t)) *
      evaluatedChartMatrix j (zeroCenter (point t))) *ᵥ
        (fun v => (b t j : ℝ)^2 * (a t v : ℝ)) =
      (x t : ℝ) • basisVector 0 - basisVector 1) →
    (∀ t v, (b t v : ℝ) / (b t j : ℝ) = eval (point t) (chartBeta j v)) →
    (∀ t, |(a t k : ℝ)|^19 * |(b t j : ℝ)| ≤
      S * H^(3807715527 / 5000 / 212520 : ℝ)) →
    ∃ (B : Finset (Fin 5 → ℤ)) (center : (Fin 5 → ℤ) → Fin 6 → ℝ),
      B.card ≤ (2 * resolution H + 1)^5 ∧
      (∀ t, label H (point t) ∈ B) ∧
      (∀ q ∈ B, center q ∈ centerSet (normRegion j η) (chartU j) k (m j)) ∧
      (∀ t v, |(point t - center (label H (point t))) v| ≤ H^(-coordinateWeight v)) ∧
      (∀ q ∈ B, ∃ cc dd : Fin 6 → MvPolynomial (Fin 6) ℚ,
        (∀ v, (cc v).IsHomogeneous 19) ∧ (∀ v, (dd v).IsHomogeneous 19) ∧
        (∃ v w, cc v * dd w - cc w * dd v ≠ 0) ∧
        (∀ t, label H (point t) = q →
          ∑ v, eval (fun i => (a t i : ℚ)) (cc v) * (b t v : ℚ) = 0) ∧
        (∀ t, label H (point t) = q →
          ∑ v, eval (fun i => (a t i : ℚ)) (dd v) * (b t v : ℚ) = 0)) := by
  classical
  obtain ⟨m, hm, hev⟩ := CandidateMinorVanishing.box_rows η hη S
  refine ⟨m, hm, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (1 : ℝ)] with H hrows hHone
  intro j k ι _ _ a b x point hx hregion hpoint hb ha hmax heq hbeta hsize
  have hH : 0 < H := by linarith
  have hxpos (t : ι) : 0 < (x t : ℝ) := hH.trans_le (hx t)
  have hxne (t : ι) : x t ≠ 0 := by exact_mod_cast (hxpos t).ne'
  have hepsilon (t : ι) : |point t 0| ≤ 1 / H := by
    rw [hpoint t, abs_of_pos (inv_pos.mpr (hxpos t))]
    simpa only [one_div] using one_div_le_one_div_of_le hH (hx t)
  have hnorm (t : ι) : eval (zeroCenter (point t)) (chartNorm j) ≠ 0 :=
    normRegion_norm_ne_zero j η hη _ (hregion t)
  have hcenter (t : ι) :
      zeroCenter (point t) ∈ centerSet (normRegion j η) (chartU j) k (m j) := by
    apply hrows.1 j _ (hregion t) (point t 0) (hepsilon t) k
    rw [hpoint t]
    apply arithmetic_maximal_coordinate j _ _ _ (hnorm t) (hxpos t).ne' (heq t) k
    intro v
    simpa only [abs_mul, abs_pow, sq_abs] using
      mul_le_mul_of_nonneg_left (hmax t v) (sq_nonneg (b t j : ℝ))
  have hdir (t : ι) (i : Fin 5) : |point t i.succ| ≤ 1 := by
    have hh := (hregion t).1.1
    have hz : |zeroCenter (point t) i.succ| ≤ 1 := abs_le.mpr ⟨hh.1 _, hh.2 _⟩
    simpa [zeroCenter, Fin.succ_ne_zero] using hz
  obtain ⟨B, center, hcard, hmem, hc, hdisp, hreconstruct⟩ :=
    occupied_weighted_boxes (Finset.univ : Finset ι) point H hH
      (centerSet (normRegion j η) (chartU j) k (m j))
      (fun t _ => hdir t) (fun t _ => hepsilon t) (fun t _ => hcenter t)
  have hdisp' (t : ι) := hdisp t (Finset.mem_univ t)
  refine ⟨B, center, hcard, (fun t => hmem t (Finset.mem_univ t)), hc, hdisp', ?_⟩
  intro q hq
  let T := (Finset.univ : Finset ι).filter (fun t => label H (point t) = q)
  have hlabel (t : ↥T) : label H (point t) = q := (Finset.mem_filter.mp t.property).2
  have hrec (t : ↥T) : center q + (point t - center q) = point t := add_sub_cancel _ _
  obtain ⟨cc, dd, hcc, hdd, hind, hvanC, hvanD⟩ :=
    hrows.2 j k (center q) (hc q hq) ↥T
      (fun t => a t) (fun t => b t) (fun t => x t)
      (fun t => point t - center q)
      (fun t => by simpa only [hlabel t] using hdisp' t)
      (fun t => hb t) (fun t => ha t) (fun t => hxne t)
      (fun t => by simpa only [hrec t] using hpoint t)
      (fun t => by simpa only [hrec t, zeroCenter] using hnorm t)
      (fun t => by simpa only [hrec t, zeroCenter] using heq t)
      (fun t => by simpa only [hrec t] using hbeta t)
      (fun t => hsize t)
  refine ⟨cc, dd, hcc, hdd, hind, ?_, ?_⟩
  · intro t ht
    exact hvanC ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  · intro t ht
    exact hvanD ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩

#print axioms occupied_box_rows
end CandidateOccupiedBoxRows
