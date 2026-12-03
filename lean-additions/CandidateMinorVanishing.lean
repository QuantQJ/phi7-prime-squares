import CandidateCyclotomicArithmeticDeterminant
import CandidateCoefficientDenominators
import CandidateDenominator
import CandidateAuxiliaries
import CandidateBoxAuxiliaries

/-! Vanishing of the large minors on a weighted box.

For arithmetic points of one chart lying in one weighted box around an admissible centre,
the analytic upper bound for the normalized determinants
(`arithmetic_normalized_det_bound_all_charts`) and the integer lower bound for nonzero
ones (`row_basis_normalized_evaluation_denominator`) are incompatible once the height is
large. Hence every `212520 × 212520` minor of the normalized evaluation matrix is zero.

The size of the row denominators, `|α_k| ^ 19 * |β_j| ≤ S * H ^ w` with
`w = 3807715527 / 5000 / 212520`, is a hypothesis of `minors_vanish`. -/
namespace CandidateMinorVanishing

open Matrix MvPolynomial Filter Topology
open CandidateCyclotomicChartFormulas CandidateChartCenterTransfer
open CandidateCyclotomicChartInstantiation CandidateWeightedDeterminant
open CandidateCyclotomicArithmeticChartBridge CandidateEvaluation
open scoped BigOperators

section Generic

theorem det_eq_zero_of_bounds {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ)
    (Mz : Matrix (Fin n) (Fin n) ℤ) (hclear : ∀ i j, d i * M i j = (Mz i j : ℚ))
    (hd : ∀ i, d i ≠ 0) (B U : ℝ) (hB0 : 0 ≤ B) (hB : ∀ i, |(d i : ℝ)| ≤ B)
    (hU : |(M.det : ℝ)| ≤ U) (hlt : U * B ^ n < 1) : M.det = 0 := by
  by_contra h
  have h1 := CandidateDenominator.determinant_lower_bound M d Mz hclear hd h
  have hprod : (∏ i, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  have hpos : (0 : ℚ) < |∏ i, d i| := abs_pos.mpr hprod
  have h2 : (1 : ℚ) ≤ |M.det| * |∏ i, d i| := by
    rw [div_le_iff₀ hpos] at h1
    exact h1
  have h3 : (1 : ℝ) ≤ |(M.det : ℝ)| * |((∏ i, d i : ℚ) : ℝ)| := by
    have := (Rat.cast_le (K := ℝ)).mpr h2
    simpa [Rat.cast_abs] using this
  have h4 : |((∏ i, d i : ℚ) : ℝ)| ≤ B ^ n := by
    rw [Rat.cast_prod, Finset.abs_prod]
    calc ∏ i, |(d i : ℝ)| ≤ ∏ _i : Fin n, B := by
          gcongr with i _
          exact hB i
      _ = B ^ n := by simp
  have hU0 : 0 ≤ U := (abs_nonneg _).trans hU
  have h5 : (1 : ℝ) ≤ U * B ^ n :=
    h3.trans (mul_le_mul hU h4 (abs_nonneg _) hU0)
  linarith

theorem abs_det_sum_le {n : ℕ} {L : Type} [Fintype L] [DecidableEq L]
    (N : Fin n → Fin n → L → ℝ) (Cb : ℝ)
    (h : ∀ lam : Fin n → L, |Matrix.det (fun i t => N i t (lam t))| ≤ Cb) :
    |Matrix.det (fun i t => ∑ l, N i t l)| ≤ (Fintype.card L : ℝ) ^ n * Cb := by
  have hT : Matrix.det (fun i t => ∑ l, N i t l) =
      Matrix.det (fun t i => ∑ l, N i t l) := (Matrix.det_transpose _).symm
  have hsum : Matrix.det (fun t i => ∑ l, N i t l) =
      ∑ lam : Fin n → L, Matrix.det (fun t i => N i t (lam t)) := by
    have := (Matrix.detRowAlternating (R := ℝ) (n := Fin n)).toMultilinearMap.map_sum
      (fun t l => (fun i => N i t l))
    have e1 : (fun t => ∑ l, (fun i => N i t l)) = (fun t i => ∑ l, N i t l) := by
      funext t i; simp [Finset.sum_apply]
    rw [e1] at this
    exact this
  rw [hT, hsum]
  calc |∑ lam : Fin n → L, Matrix.det (fun t i => N i t (lam t))|
      ≤ ∑ lam : Fin n → L, |Matrix.det (fun t i => N i t (lam t))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _lam : Fin n → L, Cb := Finset.sum_le_sum fun lam _ => by
        have e : Matrix.det (fun t i => N i t (lam t)) = Matrix.det (fun i t => N i t (lam t)) :=
          Matrix.det_transpose _
        rw [e]; exact h lam
    _ = (Fintype.card L : ℝ) ^ n * Cb := by simp

theorem eventually_small (K w Wu : ℝ) (n : ℕ) (hw : w * n < Wu) :
    ∀ᶠ H : ℝ in atTop, K * H ^ (-Wu) * (H ^ w) ^ n < 1 := by
  have ht : Tendsto (fun H : ℝ => K * H ^ (-(Wu - w * n))) atTop (𝓝 (K * 0)) :=
    (tendsto_rpow_neg_atTop (by linarith)).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const (show (0 : ℝ) < 1 by norm_num), eventually_gt_atTop 0]
    with H hH hpos
  have e : K * H ^ (-Wu) * (H ^ w) ^ n = K * H ^ (-(Wu - w * n)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, mul_assoc, ← Real.rpow_add hpos]
    congr 2; ring
  rw [e]; exact hH

end Generic

section Main

/-- The real column family: basis row `t` and beta coordinate `l`. -/
noncomputable def colPoly (tl : Fin 255024 × Fin 6) : MvPolynomial (Fin 6) ℝ :=
  MvPolynomial.map (algebraMap ℚ ℝ) (CandidateAuxiliaries.rowBasis tl.1 tl.2).val

theorem colPoly_isHomogeneous (tl : Fin 255024 × Fin 6) : (colPoly tl).IsHomogeneous 19 :=
  (CandidateAuxiliaries.rowBasis tl.1 tl.2).property.map _

theorem cast_eval (a' : Fin 6 → ℚ) (p : MvPolynomial (Fin 6) ℚ) :
    algebraMap ℚ ℝ (eval a' p) =
      eval (fun w => algebraMap ℚ ℝ (a' w)) (MvPolynomial.map (algebraMap ℚ ℝ) p) := by
  rw [eval_map]
  have := eval₂_comp_left (algebraMap ℚ ℝ) (RingHom.id ℚ) a' p
  rw [RingHom.comp_id] at this
  exact this

theorem cast_evaluateRow (a' b' : Fin 6 → ℚ) (t : Fin 255024) :
    algebraMap ℚ ℝ (evaluateRow a' b' (CandidateAuxiliaries.rowBasis t)) =
      ∑ l, eval (fun w => algebraMap ℚ ℝ (a' w)) (colPoly (t, l)) * algebraMap ℚ ℝ (b' l) := by
  change algebraMap ℚ ℝ (∑ l, eval a' (CandidateAuxiliaries.rowBasis t l).val * b' l) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, cast_eval]
  rfl

theorem evaluationMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a' b' : ι → Fin 6 → ℚ) (i : ι) (t : Fin 255024) :
    CandidateAuxiliaries.evaluationMatrix a' b' i t =
      evaluateRow (a' i) (b' i) (CandidateAuxiliaries.rowBasis t) := by
  simp [CandidateAuxiliaries.evaluationMatrix, LinearMap.toMatrix_apply, evaluationMap_apply]
  rfl

/-- **Vanishing of the large minors on a weighted box**, for all sufficiently large
heights, uniformly in the chart, the centre and the family of points. -/
theorem minors_vanish (η : ℝ) (hη : 0 < η) (S : ℝ) :
    ∃ m : Fin 6 → ℝ, (∀ j, 0 < m j) ∧ ∀ᶠ H : ℝ in atTop,
      (∀ j : Fin 6, ∀ c ∈ normRegion j η, ∀ ε : ℝ, |ε| ≤ 1 / H →
        ∀ k : Fin 6,
        (∀ i, |eval c (chartU j i) + ε * eval c (chartV j i)| ≤
          |eval c (chartU j k) + ε * eval c (chartV j k)|) →
        c ∈ centerSet (normRegion j η) (chartU j) k (m j)) ∧
      ∀ (j k : Fin 6) (c : Fin 6 → ℝ), c ∈ centerSet (normRegion j η) (chartU j) k (m j) →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a b : ι → Fin 6 → ℤ) (x : ι → ℤ)
        (y : ι → Fin 6 → ℝ),
        (∀ i v, |y i v| ≤ H ^ (-coordinateWeight v)) →
        (∀ i, b i j ≠ 0) → (∀ i, a i k ≠ 0) → (∀ i, x i ≠ 0) →
        (∀ i, (c + y i) 0 = ((x i : ℤ) : ℝ)⁻¹) →
        (∀ i, eval (Function.update (c + y i) 0 0) (chartNorm j) ≠ 0) →
        (∀ i, (evaluatedChartMatrix j (Function.update (c + y i) 0 0) *
          evaluatedChartMatrix j (Function.update (c + y i) 0 0)) *ᵥ
            (fun v => ((b i j : ℤ) : ℝ) ^ 2 * ((a i v : ℤ) : ℝ)) =
          ((x i : ℤ) : ℝ) • basisVector 0 - basisVector 1) →
        (∀ i v, ((b i v : ℤ) : ℝ) / ((b i j : ℤ) : ℝ) = eval (c + y i) (chartBeta j v)) →
        (∀ i, |((a i k : ℤ) : ℝ)| ^ 19 * |((b i j : ℤ) : ℝ)| ≤
          S * H ^ (3807715527 / 5000 / 212520 : ℝ)) →
        ∀ (u : Fin 212520 → ι) (v : Fin 212520 → Fin 255024),
          Function.Injective u → Function.Injective v →
          ((CandidateAuxiliaries.evaluationMatrix
            (fun t w => (a t w : ℚ) / (a t k : ℚ))
            (fun t w => (b t w : ℚ) / (b t j : ℚ))).submatrix u v).det = 0 := by
  obtain ⟨m, hm, C, hC, hbound⟩ :=
    CandidateCyclotomicArithmeticDeterminant.arithmetic_normalized_det_bound_all_charts η hη
      colPoly colPoly_isHomogeneous Prod.snd
  obtain ⟨D, hD0, hD⟩ := CandidateCoefficientDenominators.row_basis_normalized_evaluation_denominator
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (Fintype.card (Fin 6) : ℝ) ^ 212520 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (|(D : ℝ)| * max S 1) ^ 212520 := ⟨_, rfl⟩
  have hsmall := eventually_small (P * C * Q) (3807715527 / 5000 / 212520) (3816946891 / 5000)
    212520 (by norm_num)
  refine ⟨m, hm, ?_⟩
  filter_upwards [hbound, hsmall, eventually_gt_atTop 0] with H hH hlt hpos
  refine ⟨hH.1, ?_⟩
  intro j k c hc ι _ _ a b x y hy hb ha hx hε hN heq hβ hsize u v _ _
  have hbQ : ∀ i, ((b i j : ℤ) : ℚ) ≠ 0 := fun i => by exact_mod_cast hb i
  have haQ : ∀ i, ((a i k : ℤ) : ℚ) ≠ 0 := fun i => by exact_mod_cast ha i
  choose Mz hMz using fun (i : Fin 212520) (t : Fin 212520) =>
    hD (v t) (a (u i)) (b (u i)) (a (u i) k) (b (u i) j) (haQ (u i)) (hbQ (u i))
  have hw0 : 0 ≤ H ^ (3807715527 / 5000 / 212520 : ℝ) := Real.rpow_nonneg hpos.le _
  refine det_eq_zero_of_bounds _
    (fun i => (D : ℚ) * ((a (u i) k : ℤ) : ℚ) ^ 19 * ((b (u i) j : ℤ) : ℚ)) (Matrix.of Mz) ?_ ?_
    (|(D : ℝ)| * max S 1 * H ^ (3807715527 / 5000 / 212520 : ℝ))
    (P * (C * H ^ (-(3816946891 / 5000 : ℝ)))) (by positivity) ?_ ?_ ?_
  · intro i t
    rw [Matrix.submatrix_apply, evaluationMatrix_apply, Matrix.of_apply]
    exact hMz i t
  · intro i
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hD0) (pow_ne_zero _ (haQ (u i)))) (hbQ (u i))
  · intro i
    have h1 := hsize (u i)
    have h2 : S * H ^ (3807715527 / 5000 / 212520 : ℝ) ≤
        max S 1 * H ^ (3807715527 / 5000 / 212520 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hw0
    push_cast
    rw [abs_mul, abs_mul, abs_pow, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
  · have hdet : (((CandidateAuxiliaries.evaluationMatrix
          (fun t w => (a t w : ℚ) / (a t k : ℚ))
          (fun t w => (b t w : ℚ) / (b t j : ℚ))).submatrix u v).det : ℝ) =
        Matrix.det (fun i t => ∑ l,
          eval (fun w => ((a (u i) w : ℤ) : ℝ) / ((a (u i) k : ℤ) : ℝ)) (colPoly (v t, l)) *
            (((b (u i) l : ℤ) : ℝ) / ((b (u i) j : ℤ) : ℝ))) := by
      have h1 := RingHom.map_det (algebraMap ℚ ℝ) ((CandidateAuxiliaries.evaluationMatrix
          (fun t w => (a t w : ℚ) / (a t k : ℚ))
          (fun t w => (b t w : ℚ) / (b t j : ℚ))).submatrix u v)
      rw [eq_ratCast] at h1
      rw [h1]
      congr 1
      funext i t
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
        evaluationMatrix_apply, cast_evaluateRow]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [eq_ratCast]
    rw [hdet, hP]
    refine abs_det_sum_le _ _ fun lam => ?_
    exact hH.2 j k (fun t => (v t, lam t)) c hc (fun i => y (u i)) (fun i w => hy (u i) w)
      (fun i => c + y (u i)) (fun i w => ((a (u i) w : ℤ) : ℝ)) (fun i w => ((b (u i) w : ℤ) : ℝ))
      (fun i => ((x (u i) : ℤ) : ℝ)) (fun i => ((b (u i) j : ℤ) : ℝ)) (fun i => rfl)
      (fun i => by exact_mod_cast hb (u i)) (fun i => by exact_mod_cast hx (u i))
      (fun i => hε (u i)) (fun i => hN (u i)) (fun i => heq (u i)) (fun i w => hβ (u i) w)
  · have e : P * (C * H ^ (-(3816946891 / 5000 : ℝ))) *
        (|(D : ℝ)| * max S 1 * H ^ (3807715527 / 5000 / 212520 : ℝ)) ^ 212520 =
        P * C * Q * H ^ (-(3816946891 / 5000 : ℝ)) *
          (H ^ (3807715527 / 5000 / 212520 : ℝ)) ^ 212520 := by
      rw [mul_pow, ← hQ]
      generalize (H ^ (3807715527 / 5000 / 212520 : ℝ)) ^ 212520 = Z
      ring
    rw [e]
    exact hlt

/-- **Auxiliary rows of a weighted box.** Under the hypotheses of `minors_vanish`, all
points of the box satisfy two auxiliary relations whose rows are rational forms of degree
19 with a nonzero `2 × 2` minor. -/
theorem box_rows (η : ℝ) (hη : 0 < η) (S : ℝ) :
    ∃ m : Fin 6 → ℝ, (∀ j, 0 < m j) ∧ ∀ᶠ H : ℝ in atTop,
      (∀ j : Fin 6, ∀ c ∈ normRegion j η, ∀ ε : ℝ, |ε| ≤ 1 / H →
        ∀ k : Fin 6,
        (∀ i, |eval c (chartU j i) + ε * eval c (chartV j i)| ≤
          |eval c (chartU j k) + ε * eval c (chartV j k)|) →
        c ∈ centerSet (normRegion j η) (chartU j) k (m j)) ∧
      ∀ (j k : Fin 6) (c : Fin 6 → ℝ), c ∈ centerSet (normRegion j η) (chartU j) k (m j) →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a b : ι → Fin 6 → ℤ) (x : ι → ℤ)
        (y : ι → Fin 6 → ℝ),
        (∀ i v, |y i v| ≤ H ^ (-coordinateWeight v)) →
        (∀ i, b i j ≠ 0) → (∀ i, a i k ≠ 0) → (∀ i, x i ≠ 0) →
        (∀ i, (c + y i) 0 = ((x i : ℤ) : ℝ)⁻¹) →
        (∀ i, eval (Function.update (c + y i) 0 0) (chartNorm j) ≠ 0) →
        (∀ i, (evaluatedChartMatrix j (Function.update (c + y i) 0 0) *
          evaluatedChartMatrix j (Function.update (c + y i) 0 0)) *ᵥ
            (fun v => ((b i j : ℤ) : ℝ) ^ 2 * ((a i v : ℤ) : ℝ)) =
          ((x i : ℤ) : ℝ) • basisVector 0 - basisVector 1) →
        (∀ i v, ((b i v : ℤ) : ℝ) / ((b i j : ℤ) : ℝ) = eval (c + y i) (chartBeta j v)) →
        (∀ i, |((a i k : ℤ) : ℝ)| ^ 19 * |((b i j : ℤ) : ℝ)| ≤
          S * H ^ (3807715527 / 5000 / 212520 : ℝ)) →
        ∃ cc dd : Fin 6 → MvPolynomial (Fin 6) ℚ,
          (∀ w, (cc w).IsHomogeneous 19) ∧ (∀ w, (dd w).IsHomogeneous 19) ∧
          (∃ m' n', cc m' * dd n' - cc n' * dd m' ≠ 0) ∧
          (∀ t, ∑ w, eval (fun i => (a t i : ℚ)) (cc w) * (b t w : ℚ) = 0) ∧
          (∀ t, ∑ w, eval (fun i => (a t i : ℚ)) (dd w) * (b t w : ℚ) = 0) := by
  obtain ⟨m, hm, hev⟩ := minors_vanish η hη S
  refine ⟨m, hm, ?_⟩
  filter_upwards [hev] with H hH
  refine ⟨hH.1, ?_⟩
  intro j k c hc ι _ _ a b x y hy hb ha hx hε hN heq hβ hsize
  exact CandidateBoxAuxiliaries.box_auxiliary_rows (fun t i => (a t i : ℚ))
    (fun t w => (b t w : ℚ)) (fun t => (a t k : ℚ)) (fun t => (b t j : ℚ)) k
    (fun t => by exact_mod_cast ha t) (fun t => by exact_mod_cast hb t)
    (hH.2 j k c hc ι a b x y hy hb ha hx hε hN heq hβ hsize)

end Main

#print axioms det_eq_zero_of_bounds
#print axioms abs_det_sum_le
#print axioms eventually_small
#print axioms minors_vanish
#print axioms box_rows

end CandidateMinorVanishing
