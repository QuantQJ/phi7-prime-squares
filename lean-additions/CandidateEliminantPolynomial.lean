import CandidateGenericEliminant

/-! The eliminant as a polynomial in the alpha variables.

`P = k[A_0, …, A_5]`. The six forms `formsP` are the four quadrics of the generic curve and
two linear forms whose coefficients `c j`, `d j ∈ P` are homogeneous of degree `e`.
The columns are all monomials of degree `D` in the six beta variables.

`exists_generic_eliminant`: with `D = genDegree` (a fixed number, the same for all `c`, `d`)
there is a choice of rows `monomial * form` of degree `D` such that the determinant `R ∈ P` of the coefficient matrix

* is nonzero,
* is homogeneous of degree `∑ ρ, rowDeg e (row ρ).2` (each quadric row contributes 1 and
  each linear row contributes `e`),
* vanishes under every ring homomorphism `φ : P → K` to a field for which the specialized
  six forms have a common zero other than the origin. -/
namespace CandidateEliminantPolynomial

open MvPolynomial Finset CandidateGenericEliminant CandidateLexValuation

universe u

variable (k : Type u) [Field k]

/-- The coefficient ring `k[A_0, …, A_5]`. -/
abbrev P := MvPolynomial (Fin 6) k

/-- The six forms over `P`. -/
noncomputable def formsP (r : Fin 6 → k) (c d : Fin 6 → P k) :
    Fin 4 ⊕ Fin 2 → MvPolynomial (Fin 6) (P k) :=
  Sum.elim (fun i => quadAt (fun j => (X j : P k)) (fun j => C (r j)) (i.castLE (by norm_num)))
    (fun i => if i = 0 then lin c else lin d)

/-- Degree in the alpha variables of the coefficients of each form. -/
def rowDeg (e : ℕ) : Fin 4 ⊕ Fin 2 → ℕ := Sum.elim (fun _ => 1) (fun _ => e)

/-- The monomials of degree `D` in the beta variables. -/
abbrev Cols (D : ℕ) := {μ : Fin 6 →₀ ℕ // μ ∈ Finset.finsuppAntidiag (univ : Finset (Fin 6)) D}

theorem mem_cols_iff (D : ℕ) (μ : Fin 6 →₀ ℕ) :
    μ ∈ Finset.finsuppAntidiag (univ : Finset (Fin 6)) D ↔ μ.degree = D := by
  rw [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  simp

theorem map_formsP (r : Fin 6 → k) (c d : Fin 6 → P k) (κ : Fin 4 ⊕ Fin 2) :
    map (algebraMap (P k) (RatField 6 k)) (formsP k r c d κ) =
      forms k r (fun j => algebraMap (P k) (RatField 6 k) (c j))
        (fun j => algebraMap (P k) (RatField 6 k) (d j)) κ := by
  rcases κ with i | i
  · simp only [formsP, forms, Sum.elim_inl, map_quadAt]
    rfl
  · simp only [formsP, forms, Sum.elim_inr]
    split_ifs <;> exact map_lin _ _

theorem formsP_isHomogeneous (r : Fin 6 → k) (c d : Fin 6 → P k) (κ : Fin 4 ⊕ Fin 2) :
    (formsP k r c d κ).IsHomogeneous (formDeg κ) := by
  rcases κ with i | i
  · simp only [formsP, formDeg, Sum.elim_inl]
    exact quadAt_isHomogeneous _ _ _
  · simp only [formsP, formDeg, Sum.elim_inr]
    split_ifs
    · exact lin_isHomogeneous c
    · exact lin_isHomogeneous d

theorem coeff_formsP_isHomogeneous (r : Fin 6 → k) (e : ℕ) (c d : Fin 6 → P k)
    (hc : ∀ j, (c j).IsHomogeneous e) (hd : ∀ j, (d j).IsHomogeneous e)
    (κ : Fin 4 ⊕ Fin 2) (ν : Fin 6 →₀ ℕ) :
    ((formsP k r c d κ).coeff ν).IsHomogeneous (rowDeg e κ) := by
  classical
  have hite : ∀ (a : P k) (n : ℕ), a.IsHomogeneous n → ∀ (Q : Prop) [Decidable Q],
      (a * if Q then 1 else 0).IsHomogeneous n := by
    intro a n ha Q _
    split_ifs
    · simpa using ha
    · simpa using isHomogeneous_zero _ _ n
  have hlin : ∀ c' : Fin 6 → P k, (∀ j, (c' j).IsHomogeneous e) →
      ((lin c').coeff ν).IsHomogeneous e := by
    intro c' hc'
    simp only [lin, coeff_sum, coeff_C_mul, coeff_X]
    exact IsHomogeneous.sum _ _ _ fun j _ => hite _ _ (hc' j) _
  rcases κ with i | i
  · simp only [formsP, rowDeg, Sum.elim_inl, quadAt, coeff_sub, coeff_C_mul, coeff_X_pow]
    have hA : ∀ (a b : k) (j : Fin 6), ((C a - C b) * (X j : P k)).IsHomogeneous 1 :=
      fun a b j => ((isHomogeneous_C _ a).sub (isHomogeneous_C _ b)).mul (isHomogeneous_X _ j)
    exact ((hite _ _ (hA _ _ _) _).sub (hite _ _ (hA _ _ _) _)).sub (hite _ _ (hA _ _ _) _)
  · simp only [formsP, rowDeg, Sum.elim_inr]
    split_ifs
    · exact hlin c hc
    · exact hlin d hd

/-- The degree of the eliminant is at most `max 1 e` times the number of columns. -/
theorem sum_rowDeg_le (e : ℕ) {ι : Type*} [Fintype ι] (row : ι → (Fin 6 →₀ ℕ) × (Fin 4 ⊕ Fin 2)) :
    ∑ ρ, rowDeg e (row ρ).2 ≤ max 1 e * Fintype.card ι := by
  calc ∑ ρ, rowDeg e (row ρ).2 ≤ ∑ _ρ : ι, max 1 e := Finset.sum_le_sum fun ρ _ => by
        rcases (row ρ).2 with i | i <;> simp [rowDeg]
    _ = max 1 e * Fintype.card ι := by simp [mul_comm]

/-- **The eliminant**, built in the fixed degree `genDegree`. -/
theorem exists_generic_eliminant (r : Fin 6 → k) (hr : Function.Injective r) (e : ℕ)
    (c d : Fin 6 → P k) (hc : ∀ j, (c j).IsHomogeneous e) (hd : ∀ j, (d j).IsHomogeneous e)
    (hcd : ∀ x y : RatField 6 k,
      (x • fun j => algebraMap (P k) (RatField 6 k) (c j)) +
        (y • fun j => algebraMap (P k) (RatField 6 k) (d j)) = 0 → x = 0 ∧ y = 0) :
    ∃ row : Cols genDegree → (Fin 6 →₀ ℕ) × (Fin 4 ⊕ Fin 2),
      (∀ ρ, (row ρ).1.degree + formDeg (row ρ).2 = genDegree) ∧
      Matrix.det (Matrix.of fun ρ (s : Cols genDegree) =>
        (monomial (row ρ).1 (1 : P k) * formsP k r c d (row ρ).2).coeff s.1) ≠ 0 ∧
      (Matrix.det (Matrix.of fun ρ (s : Cols genDegree) =>
        (monomial (row ρ).1 (1 : P k) * formsP k r c d (row ρ).2).coeff s.1)).IsHomogeneous
          (∑ ρ, rowDeg e (row ρ).2) ∧
      ∀ (K : Type u) [Field K] (φ : P k →+* K) (y : Fin 6 → K), y ≠ 0 →
        (∀ κ, eval₂ φ y (formsP k r c d κ) = 0) →
        φ (Matrix.det (Matrix.of fun ρ (s : Cols genDegree) =>
          (monomial (row ρ).1 (1 : P k) * formsP k r c d (row ρ).2).coeff s.1)) = 0 := by
  classical
  obtain ⟨row, hrow, hdet⟩ := generic_eliminant_ne_zero k r hr _ _ hcd (Cols genDegree)
    Subtype.val Subtype.val_injective (fun s => (mem_cols_iff genDegree s.1).mp s.2)
  refine ⟨row, hrow, ?_, ?_, ?_⟩
  · intro h0
    apply hdet
    have := congrArg (algebraMap (P k) (RatField 6 k)) h0
    rw [RingHom.map_det, map_zero] at this
    rw [← this]
    congr 1
    ext ρ s
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [← coeff_map, map_mul, map_monomial, RingHom.map_one, map_formsP]
  · refine CandidateEliminationDeterminant.det_isHomogeneous _ _ fun ρ s => ?_
    simp only [Matrix.of_apply, coeff_monomial_mul', one_mul]
    split_ifs
    · exact coeff_formsP_isHomogeneous k r e c d hc hd _ _
    · exact isHomogeneous_zero _ _ _
  · intro K _ φ y hy hzero
    refine CandidateEliminationDeterminant.map_det_eq_zero_of_common_zero φ
      (fun ρ => monomial (row ρ).1 (1 : P k) * formsP k r c d (row ρ).2) Subtype.val
      Subtype.val_injective ?_ y ?_ ?_
    · intro ρ μ hμ
      have hh : (monomial (row ρ).1 (1 : P k) * formsP k r c d (row ρ).2).IsHomogeneous genDegree := by
        have := (isHomogeneous_monomial (1 : P k) (rfl : (row ρ).1.degree = _)).mul
          (formsP_isHomogeneous k r c d (row ρ).2)
        rwa [hrow ρ] at this
      have hdeg : μ.degree = genDegree := by
        by_contra hne
        exact (mem_support_iff.mp hμ) (hh.coeff_eq_zero hne)
      exact ⟨⟨μ, (mem_cols_iff genDegree μ).mpr hdeg⟩, rfl⟩
    · intro ρ
      rw [eval₂_mul, hzero, mul_zero]
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
      refine ⟨⟨Finsupp.single j genDegree, (mem_cols_iff genDegree _).mpr (by simp)⟩, ?_⟩
      refine Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ ?_
      have : i = j := by
        by_contra hij
        simp [Ne.symm hij] at hi
      rw [this]; exact hj

#print axioms exists_generic_eliminant

end CandidateEliminantPolynomial
