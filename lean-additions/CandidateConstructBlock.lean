import CandidateCountingChartPoint
import CandidateOccupiedBoxRows
import CandidateWeightedArithmeticCone
import CandidateArithmeticBlock
import CandidateTotalRows

namespace CandidateConstructBlock
open MvPolynomial Matrix Filter Topology
open CandidateCyclotomicPowerBasis CandidateCyclotomicFieldReduction
open CandidateCyclotomicChartFormulas CandidateCyclotomicChartInstantiation
open CandidateOccupiedBoxes CandidateOccupiedBoxRows CandidateWeightedArithmeticCone
open CandidateArithmeticBlock CandidateBoxAssignment CandidateCountingChartPoint
open scoped BigOperators NNReal

structure ChartPoint (η S T H : ℝ) (j k : Fin 6) (a : Fin 6 → ℤ) where
  b : Fin 6 → ℤ
  x : ℤ
  z : Fin 6 → ℝ
  hx : H ≤ (x : ℝ)
  region : zeroCenter z ∈ normRegion j η
  epsilon : z 0 = (x : ℝ)⁻¹
  hb : b j ≠ 0
  ha : a k ≠ 0
  maximal : ∀ v, |(a v : ℝ)| ≤ |(a k : ℝ)|
  equation : (evaluatedChartMatrix j (zeroCenter z) *
    evaluatedChartMatrix j (zeroCenter z)) *ᵥ (fun v => (b j : ℝ)^2 * (a v : ℝ)) =
      (x : ℝ) • basisVector 0 - basisVector 1
  beta : ∀ v, (b v : ℝ) / (b j : ℝ) = eval z (chartBeta j v)
  size : |(a k : ℝ)|^19 * |(b j : ℝ)| ≤ S * H^(3807715527 / 5000 / 212520 : ℝ)
  radial : |(a k : ℝ)| ≤ T * H^(50001 / 300000 : ℝ)
  factor : (∑ i : Fin 6, algebraMap ℚ K (a i : ℚ) * zeta ^ (i : ℕ)) *
      (∑ i : Fin 6, algebraMap ℚ K (b i : ℚ) * zeta ^ (i : ℕ))^2 =
      algebraMap ℚ K (x : ℚ) - zeta

theorem construct_blocks (η S T : ℝ) (hη : 0 < η) (hT : 0 < T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℝ in atTop,
    ∀ (j k : Fin 6) (A : Finset (Fin 6 → ℤ)),
    (∀ a ∈ A, ChartPoint η S T H j k a) →
    ∃ B : BlockData zeta 19 H C, B.A = A := by
  classical
  obtain ⟨m, hm, hrows⟩ := occupied_box_rows η hη S
  obtain ⟨L, hcones⟩ := weighted_arithmetic_cones η m hm
  let C : ℝ := max 1 (T * max 1 (L : ℝ))
  have hC : 1 ≤ C := le_max_left _ _
  have hTC : T ≤ C := by
    calc T = T * 1 := by ring
         _ ≤ T * max 1 (L : ℝ) := mul_le_mul_of_nonneg_left (le_max_left _ _) hT.le
         _ ≤ C := le_max_right _ _
  have hTLC : T * (L : ℝ) ≤ C :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hT.le).trans (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hrows, hcones, eventually_ge_atTop (1 : ℝ)] with H hrowsH hconesH hH
  intro j k A W
  let w (t : ↥A) := W t t.property
  let U : ℝ := H ^ (50001 / 300000 : ℝ)
  have hH0 : 0 < H := by linarith
  have hU : 1 ≤ U := Real.one_le_rpow hH (by norm_num)
  have hU0 : 0 ≤ U := by positivity
  obtain ⟨B, center, _, hmem, hc, hdisp, hrow⟩ := hrowsH j k ↥A
    (fun t => t.val) (fun t => (w t).b) (fun t => (w t).x) (fun t => (w t).z)
    (fun t => (w t).hx) (fun t => (w t).region) (fun t => (w t).epsilon)
    (fun t => (w t).hb) (fun t => (w t).ha) (fun t => (w t).maximal)
    (fun t => (w t).equation) (fun t => (w t).beta) (fun t => (w t).size)
  let Good (q : Fin 5 → ℤ) (c d : Fin 6 → MvPolynomial (Fin 6) ℚ) : Prop :=
    (∀ t : ↥A, label H (w t).z = q →
      ∑ v, eval (fun i => (t.val i : ℚ)) (c v) * ((w t).b v : ℚ) = 0) ∧
    (∀ t : ↥A, label H (w t).z = q →
      ∑ v, eval (fun i => (t.val i : ℚ)) (d v) * ((w t).b v : ℚ) = 0)
  obtain ⟨c,d,hcdeg,hddeg,hminor,hgood⟩ :=
    CandidateTotalRows.extend_rows 19 (B : Set (Fin 5 → ℤ)) Good hrow
  let direction (a : Fin 6 → ℤ) : Fin 5 → ℝ :=
    if h : a ∈ A then fun i => (W a h).z i.succ else 0
  have hdirection (t : ↥A) : direction t = fun i => (w t).z i.succ := by
    simp [direction, w, t.property]
  have hlabel (t : ↥A) : boxIndex ⌈H ^ (3331 / 20000 : ℝ)⌉₊ (direction t) = label H (w t).z := by
    rw [hdirection]; rfl
  let perm : Fin 6 ≃ Fin 6 := Equiv.swap 0 k
  have hp0 : perm 0 = k := Equiv.swap_apply_left _ _
  let ctr (q : Fin 5 → ℤ) (n : ℤ) (i : Fin 5) : ℝ :=
    (n : ℝ) * (eval (center q) (chartP j (perm i.succ)) / eval (center q) (chartP j k))
  refine ⟨{
    A := A
    U := U
    hU := hU
    hUmax := le_rfl
    direction := direction
    hDir := ?_
    c := c
    d := d
    hc := hcdeg
    hd := hddeg
    hMinor := hminor
    chart := fun _ => perm
    center := ctr
    hRad := ?_
    hCone := ?_
    hArithmetic := ?_
  }, rfl⟩
  · intro a ha i
    let t : ↥A := ⟨a,ha⟩
    change |direction t i| ≤ 1
    rw [hdirection]
    have hh := (w t).region.1.1
    have he : |zeroCenter (w t).z i.succ| ≤ 1 := abs_le.mpr ⟨hh.1 _, hh.2 _⟩
    simpa [zeroCenter, Fin.succ_ne_zero] using he
  · intro a ha
    dsimp only
    rw [hp0]
    refine ⟨(W a ha).ha, radial_integer_bound _ _ ?_⟩
    exact (W a ha).radial.trans (mul_le_mul_of_nonneg_right hTC hU0)
  · intro a ha
    dsimp only
    intro i
    let t : ↥A := ⟨a,ha⟩
    have hxn : ((w t).x : ℝ) ≠ 0 := (hH0.trans_le (w t).hx).ne'
    have hbn : ((w t).b j : ℝ) ≠ 0 := by exact_mod_cast (w t).hb
    have han : (a k : ℝ) ≠ 0 := by exact_mod_cast (w t).ha
    have he := hconesH j k (center (label H (w t).z)) (w t).z (fun v => (a v : ℝ))
      (w t).x ((w t).b j) (T * U) (hc _ (hmem t)) (hdisp t) hbn hxn han
      (w t).epsilon (normRegion_norm_ne_zero j η hη _ (w t).region)
      (w t).equation (w t).radial (perm i.succ)
    have hscale : T * U * (L : ℝ) * H ^ (-(3331 / 20000 : ℝ)) ≤
        C * U / H ^ (3331 / 20000 : ℝ) := by
      simp only [Real.rpow_neg hH0.le, div_eq_mul_inv]
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTLC hU0)
        (inv_nonneg.mpr (Real.rpow_nonneg hH0.le (3331 / 20000 : ℝ)))
      simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hh
    have hh := he.trans hscale
    change |(a (perm i.succ) : ℝ) - ctr _ (a (perm 0)) i| ≤ _
    change |(a (perm i.succ) : ℝ) - ctr (boxIndex ⌈H ^ (3331 / 20000 : ℝ)⌉₊ (direction t)) (a (perm 0)) i| ≤ _
    rw [hlabel t]
    simpa only [ctr, hp0] using hh
  · intro a ha
    let t : ↥A := ⟨a,ha⟩
    refine ⟨(fun i => ((w t).b i : ℚ)), ?_, ⟨((w t).x : ℚ), (w t).factor⟩, ?_, ?_⟩
    · intro hz
      have hh : ((w t).b j : ℚ) = 0 := by simpa using congrFun hz j
      exact (w t).hb (by exact_mod_cast hh)
    · have hh := (hgood _ (hmem t)).1 t rfl
      have hl := hlabel t
      change boxIndex ⌈H ^ (3331 / 20000 : ℝ)⌉₊ (direction a) = _ at hl
      rw [hl]
      exact hh
    · have hh := (hgood _ (hmem t)).2 t rfl
      have hl := hlabel t
      change boxIndex ⌈H ^ (3331 / 20000 : ℝ)⌉₊ (direction a) = _ at hl
      rw [hl]
      exact hh

#print axioms construct_blocks
end CandidateConstructBlock
