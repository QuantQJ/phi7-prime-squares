import CandidatePrimeSquareChartReduction
import CandidateMinorVanishing

/-! Size and integrality of the arithmetic coordinates of a prime-square pair. -/
namespace CandidateArithmeticSize

open Matrix MvPolynomial Polynomial NumberField
open CandidateCyclotomicPowerBasis CandidateCyclotomicFieldReduction
open CandidateCyclotomicFieldStructure CandidateCyclotomicPrimeIdeal
open CandidateRationalChartCoordinates CandidateCyclotomicChartFormulas
open scoped BigOperators

section Integrality

theorem natDegree_cyclotomic_seven : (cyclotomic 7 ℤ).natDegree = 6 := by
  rw [natDegree_cyclotomic]; decide

/-- The power-basis coordinates of an algebraic integer are integers. -/
theorem coords_integer (γ : 𝓞 K) : ∃ n : Fin 6 → ℤ, ∀ i, coords (γ : K) i = (n i : ℚ) := by
  obtain ⟨f, hf⟩ := integerPowerBasis.exists_eq_aeval' γ
  have hmon : (cyclotomic 7 ℤ).Monic := cyclotomic.monic 7 ℤ
  have hroot : aeval integerPowerBasis.gen (cyclotomic 7 ℤ) = 0 := by
    rw [← integerPowerBasis_minpoly]; exact minpoly.aeval _ _
  have hg : γ = aeval integerPowerBasis.gen (f %ₘ cyclotomic 7 ℤ) := by
    rw [hf]
    conv_lhs => rw [← Polynomial.modByMonic_add_div f (q := cyclotomic 7 ℤ)]
    rw [map_add, map_mul, hroot, zero_mul, add_zero]
  have hdeg : (f %ₘ cyclotomic 7 ℤ).natDegree < 6 := by
    rw [← natDegree_cyclotomic_seven]
    exact natDegree_modByMonic_lt f hmon (by
      intro h1
      have := natDegree_cyclotomic_seven
      rw [h1] at this; simp at this)
  refine ⟨fun i => (f %ₘ cyclotomic 7 ℤ).coeff i, fun i => ?_⟩
  have hK : (γ : K) = ∑ i : Fin 6, (((f %ₘ cyclotomic 7 ℤ).coeff i : ℤ) : ℚ) • basis i := by
    have hz : algebraMap (𝓞 K) K integerPowerBasis.gen = zeta := by
      rw [integerPowerBasis_gen]; rfl
    rw [hg]
    change algebraMap (𝓞 K) K _ = _
    rw [← Polynomial.aeval_algebraMap_apply, hz, aeval_eq_sum_range' hdeg, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [basis_eq_pow, zsmul_eq_mul, Rat.smul_def]
    simp
  rw [coords, hK, Module.Basis.repr_sum_self]

end Integrality

section MatrixBounds

theorem adjugate_entry_le (M : Matrix (Fin 6) (Fin 6) ℝ) (E : ℝ) (hE : 0 < E)
    (h : ∀ i j, |M i j| ≤ E) (i j : Fin 6) : |M.adjugate i j| ≤ 720 * E ^ 5 := by
  have h1 : E * M.adjugate i j = (M.updateRow j (Pi.single i E)).det := by
    rw [adjugate_apply, ← det_updateRow_smul]
    congr 2
    ext l; simp [Pi.single_apply]
  have h2 : |(M.updateRow j (Pi.single i E)).det| ≤ 720 * E ^ 6 := by
    have := Matrix.det_le (A := M.updateRow j (Pi.single i E)) (abv := AbsoluteValue.abs)
      (x := E) (by
        intro k l
        simp only [AbsoluteValue.abs_apply, updateRow_apply]
        split_ifs with hk
        · by_cases hl : l = i
          · subst hl; simp [abs_of_pos hE]
          · simp [Pi.single_apply, hl, hE.le]
        · exact h k l)
    simpa [Nat.factorial] using this
  rw [← h1, abs_mul, abs_of_pos hE] at h2
  have : E * |M.adjugate i j| ≤ E * (720 * E ^ 5) := by nlinarith
  exact le_of_mul_le_mul_left this hE

theorem mulVec_entry_le (A : Matrix (Fin 6) (Fin 6) ℝ) (v : Fin 6 → ℝ) (A0 V : ℝ)
    (hA0 : 0 ≤ A0) (hA : ∀ i j, |A i j| ≤ A0) (hv : ∀ i, |v i| ≤ V) (i : Fin 6) :
    |(A *ᵥ v) i| ≤ 6 * (A0 * V) := by
  calc |(A *ᵥ v) i| = |∑ j, A i j * v j| := rfl
    _ ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 6, A0 * V := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul (hA i j) (hv j) (abs_nonneg _) hA0
    _ = 6 * (A0 * V) := by simp

theorem solution_bound (M : Matrix (Fin 6) (Fin 6) ℝ) (a w : Fin 6 → ℝ) (E W : ℝ)
    (hE : 0 < E) (h : ∀ i j, |M i j| ≤ E) (hw : ∀ i, |w i| ≤ W)
    (heq : (M * M) *ᵥ a = w) (i : Fin 6) :
    M.det ^ 2 * |a i| ≤ 36 * (720 * E ^ 5) ^ 2 * W := by
  have hA0 : (0 : ℝ) ≤ 720 * E ^ 5 := by positivity
  have hW : 0 ≤ W := (abs_nonneg _).trans (hw 0)
  have key : M.det ^ 2 • a = M.adjugate *ᵥ (M.adjugate *ᵥ w) := by
    rw [← heq, mulVec_mulVec, mulVec_mulVec]
    have : M.adjugate * (M.adjugate * (M * M)) = M.det ^ 2 • (1 : Matrix _ _ ℝ) := by
      rw [← Matrix.mul_assoc M.adjugate M M, adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, adjugate_mul, smul_smul, sq]
    rw [Matrix.mul_assoc, this, smul_mulVec, one_mulVec]
  have h1 := mulVec_entry_le M.adjugate w _ W hA0 (adjugate_entry_le M E hE h) hw
  have h2 := mulVec_entry_le M.adjugate (M.adjugate *ᵥ w) _ _ hA0
    (adjugate_entry_le M E hE h) h1 i
  rw [← key] at h2
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_pow, sq_abs] at h2
  calc M.det ^ 2 * |a i| ≤ 6 * (720 * E ^ 5 * (6 * (720 * E ^ 5 * W))) := h2
    _ = _ := by ring

end MatrixBounds

section FieldSize

theorem sum_coords (γ : K) (n : Fin 6 → ℤ) (h : ∀ i, coords γ i = (n i : ℚ)) :
    ∑ i : Fin 6, (n i : K) * zeta ^ i.val = γ := by
  conv_rhs => rw [← basis.sum_repr γ]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : basis.repr γ i = (n i : ℚ) := h i
  rw [this, basis_eq_pow, Rat.smul_def]
  simp

theorem coordinateMatrix_entry_le : ∃ c0 : ℝ, 0 < c0 ∧ ∀ (b : Fin 6 → ℝ) (B : ℝ),
    (∀ i, |b i| ≤ B) → ∀ k l, |coordinateMatrix b k l| ≤ c0 * B := by
  refine ⟨1 + ∑ i : Fin 6, ∑ k : Fin 6, ∑ l : Fin 6,
    |((companion (R := ℝ)) ^ i.val) k l|, by positivity, ?_⟩
  intro b B hb k l
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have h1 : coordinateMatrix b k l = ∑ i : Fin 6, b i * ((companion (R := ℝ)) ^ i.val) k l := by
    simp [coordinateMatrix, Matrix.sum_apply, Matrix.smul_apply]
  rw [h1]
  calc |∑ i : Fin 6, b i * ((companion (R := ℝ)) ^ i.val) k l|
      ≤ ∑ i : Fin 6, |b i * ((companion (R := ℝ)) ^ i.val) k l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 6, B * ∑ k' : Fin 6, ∑ l' : Fin 6, |((companion (R := ℝ)) ^ i.val) k' l'| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        refine mul_le_mul (hb i) ?_ (abs_nonneg _) hB
        refine le_trans ?_ (Finset.single_le_sum (f := fun k' => ∑ l' : Fin 6,
          |((companion (R := ℝ)) ^ i.val) k' l'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k))
        exact Finset.single_le_sum (f := fun l' => |((companion (R := ℝ)) ^ i.val) k l'|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    _ = B * ∑ i : Fin 6, ∑ k' : Fin 6, ∑ l' : Fin 6, |((companion (R := ℝ)) ^ i.val) k' l'| := by
        rw [Finset.mul_sum]
    _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith) hB

/-- Coordinates of the cofactor `α` in `β ^ 2 * α = x - ζ`. -/
theorem alpha_coords_le : ∃ S1 : ℝ, 0 < S1 ∧ ∀ (α β : K) (x : ℚ) (B : ℝ), 0 < B →
    (∀ i, |(coords β i : ℝ)| ≤ B) → β ^ 2 * α = algebraMap ℚ K x - zeta →
    ∀ i, (Algebra.norm ℚ β : ℝ) ^ 2 * |(coords α i : ℝ)| ≤ S1 * B ^ 10 * (|(x : ℝ)| + 1) := by
  obtain ⟨c0, hc0, hent⟩ := coordinateMatrix_entry_le
  refine ⟨36 * 720 ^ 2 * c0 ^ 10, by positivity, ?_⟩
  intro α β x B hB hb h i
  have hM : (algebraMap ℚ ℝ).mapMatrix (coordinateMatrix (coords β)) =
      coordinateMatrix (fun i => (coords β i : ℝ)) := map_coordinateMatrix _ _
  have hdet : (coordinateMatrix (fun i => (coords β i : ℝ))).det = (Algebra.norm ℚ β : ℝ) := by
    rw [← hM, ← RingHom.map_det, ← field_norm_eq_det]; rfl
  have heq : (coordinateMatrix (fun i => (coords β i : ℝ)) *
      coordinateMatrix (fun i => (coords β i : ℝ))) *ᵥ (fun i => (coords α i : ℝ)) =
      (x : ℝ) • basisVector 0 - basisVector 1 := by
    rw [← hM]
    ext v
    have hh := congrArg (fun w : Fin 6 → ℚ => (w v : ℝ)) (field_equation_to_coordinates α β x h)
    by_cases hv0 : v = 0 <;> by_cases hv1 : v = 1 <;>
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, basisVector, Pi.single_apply, hv0, hv1] using hh
  have hw : ∀ v : Fin 6, |((x : ℝ) • basisVector 0 - basisVector 1 : Fin 6 → ℝ) v| ≤
      |(x : ℝ)| + 1 := by
    intro v
    have h0 : |(basisVector 0 : Fin 6 → ℝ) v| ≤ 1 := by
      unfold basisVector; rw [Pi.single_apply]; split_ifs <;> simp
    have h1 : |(basisVector 1 : Fin 6 → ℝ) v| ≤ 1 := by
      unfold basisVector; rw [Pi.single_apply]; split_ifs <;> simp
    change |(x : ℝ) * (basisVector 0 : Fin 6 → ℝ) v - (basisVector 1 : Fin 6 → ℝ) v| ≤ _
    calc _ ≤ |(x : ℝ) * (basisVector 0 : Fin 6 → ℝ) v| + |(basisVector 1 : Fin 6 → ℝ) v| :=
          abs_sub _ _
      _ ≤ |(x : ℝ)| * 1 + 1 := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left h0 (abs_nonneg _)) h1
      _ = _ := by ring
  have := solution_bound _ _ _ (c0 * B) (|(x : ℝ)| + 1) (by positivity)
    (hent _ B hb) hw heq i
  rw [hdet] at this
  calc _ ≤ 36 * (720 * (c0 * B) ^ 5) ^ 2 * (|(x : ℝ)| + 1) := this
    _ = _ := by ring

end FieldSize

section Main

open CandidateCyclotomicArithmeticPoint CandidateCyclotomicChartInstantiation
open CandidateCyclotomicNormalizedReduction

theorem final_size (T C H q A Bv : ℝ) (hT : 0 < T) (hC : 0 < C) (hH : 1 ≤ H)
    (hq : H ^ (249999 / 100000 : ℝ) ≤ q) (hA : 0 ≤ A) (hBv : 0 ≤ Bv)
    (h1 : q ^ 2 * A ≤ T * (q ^ (1 / 6 : ℝ)) ^ 10 * H) (h2 : Bv ≤ C * q ^ (1 / 6 : ℝ)) :
    A ^ 19 * Bv ≤ T ^ 19 * C * H ^ (3807715527 / 5000 / 212520 : ℝ) := by
  have hH0 : 0 < H := by linarith
  have hq0 : 0 < q := lt_of_lt_of_le (Real.rpow_pos_of_pos hH0 _) hq
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = q ^ (1 / 6 : ℝ) := ⟨_, rfl⟩
  have hP0 : 0 < P := hP ▸ Real.rpow_pos_of_pos hq0 _
  have hP6 : P ^ 6 = q := by
    rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
  have hP37 : P ^ 37 = q ^ (37 / 6 : ℝ) := by
    rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
  rw [← hP] at h1 h2
  rw [← hP6] at h1
  have h3 : P ^ 2 * A ≤ T * H := by
    have : P ^ 10 * (P ^ 2 * A) ≤ P ^ 10 * (T * H) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  have h4 : (P ^ 2 * A) ^ 19 ≤ (T * H) ^ 19 := pow_le_pow_left₀ (by positivity) h3 19
  have h5 : (P ^ 2 * A) ^ 19 * Bv ≤ (T * H) ^ 19 * (C * P) :=
    mul_le_mul h4 h2 hBv (by positivity)
  have h6 : P ^ 37 * (A ^ 19 * Bv) ≤ T ^ 19 * C * H ^ 19 := by
    have : P * (P ^ 37 * (A ^ 19 * Bv)) ≤ P * (T ^ 19 * C * H ^ 19) := by
      calc P * (P ^ 37 * (A ^ 19 * Bv)) = (P ^ 2 * A) ^ 19 * Bv := by ring
        _ ≤ (T * H) ^ 19 * (C * P) := h5
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hP0
  have hg : H ^ (249999 / 100000 * (37 / 6) : ℝ) ≤ P ^ 37 := by
    rw [hP37, Real.rpow_mul hH0.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hH0.le _) hq (by norm_num)
  have hH19 : H ^ 19 = H ^ (3807715527 / 5000 / 212520 : ℝ) *
      H ^ (249999 / 100000 * (37 / 6) : ℝ) := by
    rw [← Real.rpow_add hH0, ← Real.rpow_natCast]; norm_num
  have hg0 : 0 < H ^ (249999 / 100000 * (37 / 6) : ℝ) := Real.rpow_pos_of_pos hH0 _
  have hX : 0 ≤ A ^ 19 * Bv := by positivity
  have h7 : A ^ 19 * Bv * H ^ (249999 / 100000 * (37 / 6) : ℝ) ≤
      T ^ 19 * C * H ^ (3807715527 / 5000 / 212520 : ℝ) *
        H ^ (249999 / 100000 * (37 / 6) : ℝ) := by
    calc _ ≤ A ^ 19 * Bv * P ^ 37 := mul_le_mul_of_nonneg_left hg hX
      _ = P ^ 37 * (A ^ 19 * Bv) := by ring
      _ ≤ T ^ 19 * C * H ^ 19 := h6
      _ = _ := by rw [hH19]; ring
  exact le_of_mul_le_mul_right h7 hg0

/-- **Arithmetic points.** Every prime-square pair in the range gives integer coordinate
vectors `a`, `b`, a chart `j` and a chart point `z` satisfying the cyclotomic identity,
all chart equations used by the determinant estimate, and the size bound on the row
denominators. -/
theorem exists_arithmetic_point :
    ∃ C : ℝ, 0 < C ∧ ∃ S : ℝ, 0 < S ∧ ∀ H : ℝ, 1 ≤ H →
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
          S * H ^ (3807715527 / 5000 / 212520 : ℝ)) := by
  obtain ⟨C, hC, hchart⟩ := CandidatePrimeSquareChartReduction.exists_uniform_prime_square_chart
  obtain ⟨S1, hS1, hsize⟩ := alpha_coords_le
  refine ⟨C, hC, (3 * (S1 * C ^ 10)) ^ 19 * C, by positivity, ?_⟩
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
    push_neg at hall
    have h1 := congrFun hmat' 1
    simp [hall, Matrix.mulVec, dotProduct, basisVector, Pi.single_apply] at h1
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
    exact final_size (3 * (S1 * C ^ 10)) C H p _ _ (by positivity) hC hH hpH
      (abs_nonneg _) (abs_nonneg _) h1 h2

open CandidateChartCenterTransfer CandidateWeightedDeterminant Filter in
/-- **Auxiliary rows for arithmetic points in one weighted box.** The hypotheses on each
point are exactly the conclusions of `exists_arithmetic_point`, together with membership
of its chart point `z` in the weighted box around `c` and nonvanishing of the chosen
leading coordinate. -/
theorem arithmetic_box_rows (η : ℝ) (hη : 0 < η) (S : ℝ) :
    ∃ m : Fin 6 → ℝ, (∀ j, 0 < m j) ∧ ∀ᶠ H : ℝ in atTop,
      (∀ j : Fin 6, ∀ c ∈ normRegion j η, ∀ ε : ℝ, |ε| ≤ 1 / H →
        ∀ k : Fin 6,
        (∀ i, |eval c (chartU j i) + ε * eval c (chartV j i)| ≤
          |eval c (chartU j k) + ε * eval c (chartV j k)|) →
        c ∈ centerSet (normRegion j η) (chartU j) k (m j)) ∧
      ∀ (j k : Fin 6) (c : Fin 6 → ℝ), c ∈ centerSet (normRegion j η) (chartU j) k (m j) →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a b : ι → Fin 6 → ℤ) (x : ι → ℤ)
        (z : ι → Fin 6 → ℝ),
        (∀ i v, |z i v - c v| ≤ H ^ (-coordinateWeight v)) →
        (∀ i, b i j ≠ 0) → (∀ i, a i k ≠ 0) → (∀ i, x i ≠ 0) →
        (∀ i, z i 0 = ((x i : ℤ) : ℝ)⁻¹) →
        (∀ i, eval (Function.update (z i) 0 0) (chartNorm j) ≠ 0) →
        (∀ i, (evaluatedChartMatrix j (Function.update (z i) 0 0) *
          evaluatedChartMatrix j (Function.update (z i) 0 0)) *ᵥ
            (fun v => ((b i j : ℤ) : ℝ) ^ 2 * ((a i v : ℤ) : ℝ)) =
          ((x i : ℤ) : ℝ) • basisVector 0 - basisVector 1) →
        (∀ i v, ((b i v : ℤ) : ℝ) / ((b i j : ℤ) : ℝ) = eval (z i) (chartBeta j v)) →
        (∀ i, |((a i k : ℤ) : ℝ)| ^ 19 * |((b i j : ℤ) : ℝ)| ≤
          S * H ^ (3807715527 / 5000 / 212520 : ℝ)) →
        ∃ cc dd : Fin 6 → MvPolynomial (Fin 6) ℚ,
          (∀ w, (cc w).IsHomogeneous 19) ∧ (∀ w, (dd w).IsHomogeneous 19) ∧
          (∃ m' n', cc m' * dd n' - cc n' * dd m' ≠ 0) ∧
          (∀ t, ∑ w, eval (fun i => (a t i : ℚ)) (cc w) * (b t w : ℚ) = 0) ∧
          (∀ t, ∑ w, eval (fun i => (a t i : ℚ)) (dd w) * (b t w : ℚ) = 0) := by
  obtain ⟨m, hm, hev⟩ := CandidateMinorVanishing.box_rows η hη S
  refine ⟨m, hm, ?_⟩
  filter_upwards [hev] with H hH
  refine ⟨hH.1, ?_⟩
  intro j k c hc ι _ _ a b x z hz hb ha hx hε hN heq hβ hsize
  have hzy : ∀ i, c + (fun v => z i v - c v) = z i := fun i => by
    funext v; simp
  refine hH.2 j k c hc ι a b x (fun i v => z i v - c v) hz hb ha hx ?_ ?_ ?_ ?_ hsize
  · intro i; rw [hzy]; exact hε i
  · intro i; rw [hzy]; exact hN i
  · intro i; rw [hzy]; exact heq i
  · intro i v; rw [hzy]; exact hβ i v

end Main

#print axioms coords_integer
#print axioms exists_arithmetic_point
#print axioms arithmetic_box_rows
#print axioms alpha_coords_le
#print axioms solution_bound

end CandidateArithmeticSize
