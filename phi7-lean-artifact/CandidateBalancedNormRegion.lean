import CandidateCyclotomicFieldReduction
import CandidateCyclotomicChartInstantiation

/-! Balanced coefficients place the normalized arithmetic beta vector in the
fixed compact norm-separated chart region. Both cube membership and the norm
lower bound are derived from the original coefficient and field-norm bounds. -/
namespace CandidateBalancedNormRegion

open CandidateCyclotomicPowerBasis CandidateCyclotomicFieldReduction
open CandidateRationalChartCoordinates CandidateCyclotomicChartInstantiation
open CandidateCyclotomicChartFormulas MvPolynomial

theorem coords_smul (r : ℚ) (β : K) (i : Fin 6) :
    coords (r • β) i = r * coords β i := by
  simp [coords, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- A maximal coordinate of a nonzero field element cannot vanish. -/
theorem maximal_coordinate_ne_zero (β : K) (hβ : β ≠ 0) (j : Fin 6)
    (hj : ∀ i, |(coords β i : ℝ)| ≤ |(coords β j : ℝ)|) : coords β j ≠ 0 := by
  intro hz
  apply hβ
  apply basis.repr.injective
  ext i
  have hi := hj i
  rw [hz, Rat.cast_zero, abs_zero] at hi
  have hi0 : (coords β i : ℝ) = 0 := abs_nonpos_iff.mp hi
  have hq : coords β i = 0 := by exact_mod_cast hi0
  simpa [coords] using hq

/-- The epsilon-zero coordinate insertion preserves the coefficient cube. -/
theorem center_mem_cube (j : Fin 6) (v : Fin 6 → ℚ)
    (hv : ∀ i, |(v i : ℝ)| ≤ 1) :
    center j v ∈ Set.Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ)) := by
  have hb : ∀ k, |center j v k| ≤ 1 := by
    intro k
    unfold center
    split_ifs <;> simp_all
  constructor <;> intro k
  · exact (abs_le.mp (hb k)).1
  · exact (abs_le.mp (hb k)).2

/-- Absolute norm under rational inverse scaling, over an abstract number field. -/
theorem abs_norm_inv_smul {L : Type*} [Field L] [NumberField L]
    (r : ℚ) (β : L) :
    |(Algebra.norm ℚ (r⁻¹ • β) : ℝ)| =
      |(Algebra.norm ℚ β : ℝ)| / |(r : ℝ)| ^ Module.finrank ℚ L := by
  rw [Algebra.smul_def, map_mul, Algebra.norm_algebraMap]
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, abs_mul, abs_pow, abs_inv,
    inv_pow, inv_mul_eq_div]

/-- For positive C, the original absolute norm p and coefficient bound
C*p^(1/6) imply normalized chart norm at least 1/C^6. -/
theorem balanced_center_mem_normRegion
    (β : K) (p C : ℝ) (hp : 0 < p) (hC : 0 < C)
    (hn : |(Algebra.norm ℚ β : ℝ)| = p)
    (hcoeff : ∀ i, |(coords β i : ℝ)| ≤ C * p ^ (1 / 6 : ℝ))
    (j : Fin 6) (hj : ∀ i, |(coords β i : ℝ)| ≤ |(coords β j : ℝ)|) :
    center j (coords ((coords β j)⁻¹ • β)) ∈ normRegion j ((C ^ 6)⁻¹) := by
  have hβ : β ≠ 0 := by
    intro hz
    simp [hz] at hn
    linarith
  have hr := maximal_coordinate_ne_zero β hβ j hj
  have hrR : (coords β j : ℝ) ≠ 0 := by exact_mod_cast hr
  have hrpos : 0 < |(coords β j : ℝ)| := abs_pos.mpr hrR
  have hnormalized : coords ((coords β j)⁻¹ • β) j = 1 := by
    rw [coords_smul, inv_mul_cancel₀ hr]
  have hcube : ∀ i, |(coords ((coords β j)⁻¹ • β) i : ℝ)| ≤ 1 := by
    intro i
    rw [coords_smul, Rat.cast_mul, Rat.cast_inv, abs_mul, abs_inv, inv_mul_eq_div]
    exact (div_le_one hrpos).mpr (hj i)
  have hroot : (p ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = p := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have hpow : |(coords β j : ℝ)| ^ 6 ≤ C ^ 6 * p := by
    have hh := pow_le_pow_left₀ (abs_nonneg (coords β j : ℝ)) (hcoeff j) 6
    simpa only [mul_pow, hroot] using hh
  have hnorm : |eval (center j (coords ((coords β j)⁻¹ • β))) (chartNorm j)| =
      p / |(coords β j : ℝ)| ^ 6 := by
    rw [chart_norm_is_field_norm j _ hnormalized]
    rw [abs_norm_inv_smul, finrank_K, hn]
  refine ⟨⟨center_mem_cube j _ hcube, center_zero j _⟩, ?_⟩
  change (C ^ 6)⁻¹ ≤ |eval (center j (coords ((coords β j)⁻¹ • β))) (chartNorm j)|
  rw [hnorm]
  apply (le_div_iff₀ (pow_pos hrpos 6)).mpr
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ (pow_pos hC 6)).mpr
  simpa only [mul_comm] using hpow

#print axioms coords_smul
#print axioms maximal_coordinate_ne_zero
#print axioms center_mem_cube
#print axioms abs_norm_inv_smul
#print axioms balanced_center_mem_normRegion
end CandidateBalancedNormRegion
