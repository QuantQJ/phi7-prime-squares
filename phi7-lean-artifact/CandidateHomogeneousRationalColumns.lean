import CandidateCompactRationalSelections

/-! Homogeneous normalized columns are polynomial numerators over one common
polynomial denominator. This identifies actual ratio evaluations with the
compact rational determinant theorem, uniformly over all column selections. -/
namespace CandidateHomogeneousRationalColumns

open MvPolynomial Filter Topology CandidateWeightedDeterminant
open scoped BigOperators

/-- Real homogeneous evaluation commutes with scalar multiplication, including
zero scalars and degree zero. -/
theorem eval_homogeneous_scale {n d : ℕ} (A : MvPolynomial (Fin n) ℝ)
    (hA : A.IsHomogeneous d) (a : Fin n → ℝ) (r : ℝ) :
    eval (fun i => r * a i) A = r ^ d * eval a A := by
  classical
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hd : ∑ i : Fin n, e i = d := by
    have h := hA (MvPolynomial.mem_support_iff.mp he)
    simpa [MvPolynomial.IsHomogeneous, Finsupp.weight_apply, Finsupp.sum_fintype] using h
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

/-- A homogeneous column has common denominator q^d. The identity uses the
usual totalized field division, so it does not require q to be nonzero. -/
theorem homogeneous_ratio_column {n d : ℕ}
    (A : MvPolynomial (Fin n) ℝ) (hA : A.IsHomogeneous d)
    (P : Fin n → MvPolynomial (Fin 6) ℝ)
    (q R : MvPolynomial (Fin 6) ℝ) (z : Fin 6 → ℝ) :
    eval (fun i => eval z (P i) / eval z q) A * eval z R =
      eval z ((bind₁ P A) * R) / eval z (q ^ d) := by
  have hb : eval z (bind₁ P A) = eval (fun i => eval z (P i)) A :=
    eval₂Hom_bind₁ (RingHom.id ℝ) z P A
  have hs : (fun i => eval z (P i) / eval z q) =
      (fun i => (eval z q)⁻¹ * eval z (P i)) := by
    funext i
    simp only [div_eq_mul_inv, mul_comm]
  rw [hs, eval_homogeneous_scale A hA, map_mul, map_pow, hb]
  simp only [div_eq_mul_inv, inv_pow]
  ring

/-- Actual degree-19 homogeneous ratio columns obey the compact weighted
bound, with one constant and height threshold for all selected columns. -/
theorem homogeneous_columns_det_bound_all_selections
    {ι : Type*} [Fintype ι]
    (K : Set (Fin 6 → ℝ)) (hK : IsCompact K)
    (P : Fin 6 → MvPolynomial (Fin 6) ℝ) (k : Fin 6)
    (A : ι → MvPolynomial (Fin 6) ℝ)
    (hA : ∀ t, (A t).IsHomogeneous 19)
    (R : ι → MvPolynomial (Fin 6) ℝ)
    (hne : ∀ c ∈ K, eval c (P k) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℝ in atTop,
      ∀ s : Fin 212520 → ι, ∀ c ∈ K,
      ∀ y : Fin 212520 → Fin 6 → ℝ,
      (∀ i l, |y i l| ≤ H ^ (-coordinateWeight l)) →
      |Matrix.det (fun i j =>
        eval (fun l => eval (c + y i) (P l) / eval (c + y i) (P k)) (A (s j)) *
          eval (c + y i) (R (s j)))| ≤
        C * H ^ (-(3816946891 / 5000 : ℝ)) := by
  have hq : ∀ c ∈ K, eval c ((P k) ^ 19) ≠ 0 := by
    intro c hc
    rw [map_pow]
    exact pow_ne_zero _ (hne c hc)
  obtain ⟨C, hC, hbound⟩ :=
    CandidateCompactRationalSelections.rational_det_bound_all_selections K hK
      (fun t => bind₁ P (A t) * R t) ((P k) ^ 19) hq
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with H hH
  intro s c hc y hy
  simpa only [homogeneous_ratio_column _ (hA _) P (P k)] using hH s c hc y hy

#print axioms eval_homogeneous_scale
#print axioms homogeneous_ratio_column
#print axioms homogeneous_columns_det_bound_all_selections

end CandidateHomogeneousRationalColumns
