import CandidateArithmeticSize

/-! Export the radial bound from the same arithmetic witnesses used for the
minor-denominator bound. The construction below follows exists_arithmetic_point,
retaining its intermediate adjugate estimate. -/
namespace CandidateArithmeticRadial
open Matrix MvPolynomial Polynomial NumberField
open CandidateCyclotomicPowerBasis CandidateCyclotomicFieldReduction
open CandidateCyclotomicFieldStructure CandidateCyclotomicPrimeIdeal
open CandidateRationalChartCoordinates CandidateCyclotomicChartFormulas
open CandidateCyclotomicArithmeticPoint CandidateCyclotomicChartInstantiation
open CandidateCyclotomicNormalizedReduction CandidateArithmeticSize
open scoped BigOperators

theorem radial_size (T H q A : ℝ) (hH : 1 ≤ H)
    (hq : H ^ (249999 / 100000 : ℝ) ≤ q) (hA : 0 ≤ A)
    (h1 : q ^ 2 * A ≤ T * (q ^ (1 / 6 : ℝ)) ^ 10 * H) :
    A ≤ T * H ^ (50001 / 300000 : ℝ) := by
  have hH0 : 0 < H := by linarith
  have hq0 : 0 < q := lt_of_lt_of_le (Real.rpow_pos_of_pos hH0 _) hq
  let P := q ^ (1 / 6 : ℝ)
  have hP0 : 0 < P := Real.rpow_pos_of_pos hq0 _
  have hP6 : P ^ 6 = q := by
    dsimp [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
  have hP2 : P ^ 2 = q ^ (1 / 3 : ℝ) := by
    dsimp [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
  change q ^ 2 * A ≤ T * P ^ 10 * H at h1
  rw [← hP6] at h1
  have h3 : P ^ 2 * A ≤ T * H := by
    have hh : P ^ 10 * (P ^ 2 * A) ≤ P ^ 10 * (T * H) := by nlinarith
    exact le_of_mul_le_mul_left hh (by positivity)
  have hg : H ^ (249999 / 300000 : ℝ) ≤ P ^ 2 := by
    rw [hP2]
    calc H ^ (249999 / 300000 : ℝ) = (H ^ (249999 / 100000 : ℝ)) ^ (1 / 3 : ℝ) := by
           rw [← Real.rpow_mul hH0.le]; norm_num
         _ ≤ q ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hq (by norm_num)
  have hprod : H ^ (50001 / 300000 : ℝ) * H ^ (249999 / 300000 : ℝ) = H := by
    rw [← Real.rpow_add hH0]; norm_num
  have h7 : A * H ^ (249999 / 300000 : ℝ) ≤
      (T * H ^ (50001 / 300000 : ℝ)) * H ^ (249999 / 300000 : ℝ) := by
    calc
      A * H ^ (249999 / 300000 : ℝ) ≤ A * P ^ 2 := mul_le_mul_of_nonneg_left hg hA
      _ ≤ T * H := by nlinarith [h3]
      _ = T * H ^ (50001 / 300000 : ℝ) * H ^ (249999 / 300000 : ℝ) := by rw [mul_assoc, hprod]
  exact le_of_mul_le_mul_right h7 (by positivity)

theorem exists_arithmetic_point_with_radial :
    ∃ C : ℝ, 0 < C ∧ ∃ S : ℝ, 0 < S ∧ ∃ T : ℝ, 0 < T ∧ ∀ H : ℝ, 1 ≤ H →
      ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 7 → ∀ x : ℤ, H < x → (x : ℝ) ≤ 2 * H →
      H ^ (249999 / 100000 : ℝ) ≤ p → (p : ℤ) ^ 2 ∣ (Polynomial.cyclotomic 7 ℤ).eval x →
      ∃ (a b : Fin 6 → ℤ) (j : Fin 6) (z : Fin 6 → ℝ),
        (x : K) - zeta = (∑ i : Fin 6, (a i : K) * zeta ^ i.val) *
          (∑ i : Fin 6, (b i : K) * zeta ^ i.val) ^ 2 ∧
        |(Algebra.norm ℚ (∑ i : Fin 6, (b i : K) * zeta ^ i.val) : ℝ)| = (p : ℝ) ∧
        b j ≠ 0 ∧ (∃ k, a k ≠ 0) ∧
        z 0 = (x : ℝ)⁻¹ ∧
        Function.update z 0 0 ∈ normRegion j ((C ^ 6)⁻¹) ∧
        eval (Function.update z 0 0) (chartNorm j) ≠ 0 ∧
        (evaluatedChartMatrix j (Function.update z 0 0) *
          evaluatedChartMatrix j (Function.update z 0 0)) *ᵥ
            (fun v => ((b j : ℤ) : ℝ) ^ 2 * ((a v : ℤ) : ℝ)) =
          ((x : ℤ) : ℝ) • basisVector 0 - basisVector 1 ∧
        (∀ v, ((b v : ℤ) : ℝ) / ((b j : ℤ) : ℝ) = eval z (chartBeta j v)) ∧
        (∀ k, |((a k : ℤ) : ℝ)| ^ 19 * |((b j : ℤ) : ℝ)| ≤
          S * H ^ (3807715527 / 5000 / 212520 : ℝ) ∧
          |(a k : ℝ)| ≤ T * H ^ (50001 / 300000 : ℝ)) := by
  obtain ⟨C, hC, hchart⟩ := CandidatePrimeSquareChartReduction.exists_uniform_prime_square_chart
  obtain ⟨S1, hS1, hsize⟩ := alpha_coords_le
  refine ⟨C, hC, (3 * (S1 * C ^ 10)) ^ 19 * C, by positivity,
    3 * (S1 * C ^ 10), by positivity, ?_⟩
  intro H hH p _ hp7 x hxl hxu hpH hdiv
  have hH0 : 0 < H := by linarith
  have hxR : (0 : ℝ) < x := by linarith
  have hx0 : 0 < x := by exact_mod_cast hxR
  obtain ⟨α, β, j, hn, he, hc, hj, hr, hreg, hβ, _⟩ := hchart p hp7 x hx0 hdiv
  obtain ⟨a, ha⟩ := coords_integer α
  obtain ⟨b, hb⟩ := coords_integer β
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have haK := sum_coords (α : K) a ha
  have hbK := sum_coords (β : K) b hb
  have hf : (β : K) ^ 2 * (α : K) = algebraMap ℚ K (x : ℚ) - zeta := by
    calc _ = (α : K) * (β : K) ^ 2 := mul_comm _ _
      _ = _ := by simpa only [map_intCast] using he.symm
  have hbR : ∀ i, (coords (β : K) i : ℝ) = ((b i : ℤ) : ℝ) := fun i => by
    rw [hb i]; norm_cast
  have haR : ∀ i, (coords (α : K) i : ℝ) = ((a i : ℤ) : ℝ) := fun i => by
    rw [ha i]; norm_cast
  have hmat := normalized_field_equation_to_real_chart (α : K) (β : K) (x : ℚ) j hr hf
  dsimp only at hmat
  rw [← reset_point (β : K) j (x : ℝ)⁻¹] at hmat hreg
  simp only [hbR, haR] at hmat
  have hmat' : (evaluatedChartMatrix j (Function.update (point (β : K) j (x : ℝ)⁻¹) 0 0) *
      evaluatedChartMatrix j (Function.update (point (β : K) j (x : ℝ)⁻¹) 0 0)) *ᵥ
        (fun v => ((b j : ℤ) : ℝ) ^ 2 * ((a v : ℤ) : ℝ)) =
      ((x : ℤ) : ℝ) • basisVector 0 - basisVector 1 := by
    simpa using hmat
  refine ⟨a, b, j, point (β : K) j (x : ℝ)⁻¹, ?_, ?_, ?_, ?_, point_zero _ _ _, hreg,
    norm_reset_point_ne_zero (β : K) j _ hr, hmat', ?_, ?_⟩
  · rw [haK, hbK]; exact he
  · rw [hbK]; exact hn
  · intro h0
    apply hr
    rw [hb j, h0]; simp
  · by_contra hall
    push Not at hall
    have h1 := congrFun hmat' 1
    simp [hall, Matrix.mulVec, dotProduct, basisVector] at h1
  · intro v
    rw [hβ v, hbR, hbR]
  · intro k
    have hB : 0 < C * (p : ℝ) ^ (1 / 6 : ℝ) := mul_pos hC (Real.rpow_pos_of_pos hpR _)
    have hs := hsize (α : K) (β : K) (x : ℚ) _ hB hc hf k
    have hn2 : (Algebra.norm ℚ (β : K) : ℝ) ^ 2 = (p : ℝ) ^ 2 := by
      rw [← sq_abs, hn]
    rw [hn2, haR] at hs
    have hxabs : |((x : ℚ) : ℝ)| + 1 ≤ 3 * H := by
      have : ((x : ℚ) : ℝ) = (x : ℝ) := by norm_cast
      rw [this, abs_of_pos hxR]; linarith
    have h1 : (p : ℝ) ^ 2 * |((a k : ℤ) : ℝ)| ≤
        3 * (S1 * C ^ 10) * ((p : ℝ) ^ (1 / 6 : ℝ)) ^ 10 * H := by
      calc _ ≤ S1 * (C * (p : ℝ) ^ (1 / 6 : ℝ)) ^ 10 * (|((x : ℚ) : ℝ)| + 1) := hs
        _ ≤ S1 * (C * (p : ℝ) ^ (1 / 6 : ℝ)) ^ 10 * (3 * H) :=
            mul_le_mul_of_nonneg_left hxabs (by positivity)
        _ = _ := by ring
    have h2 : |((b j : ℤ) : ℝ)| ≤ C * (p : ℝ) ^ (1 / 6 : ℝ) := by
      rw [← hbR]; exact hc j
    exact ⟨final_size (3 * (S1 * C ^ 10)) C H p _ _ (by positivity) hC hH hpH
      (abs_nonneg _) (abs_nonneg _) h1 h2,
      radial_size _ H p _ hH hpH (abs_nonneg _) h1⟩

#print axioms radial_size
#print axioms exists_arithmetic_point_with_radial
end CandidateArithmeticRadial
