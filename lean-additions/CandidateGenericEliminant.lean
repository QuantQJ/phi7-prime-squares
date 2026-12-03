import CandidateTwoHyperplanes
import CandidateEliminantNonvanishing
import CandidateUniformGeneration

/-! The eliminant of the generic curve and two hyperplanes is nonzero.

The curve `A_i * b_i ^ 2 = s + t * r_i` (`i = 0, …, 5`) is cut out by the four quadrics
`quadAt A r i`, `i = 0, …, 3`, obtained by eliminating `s, t` with `i = 4, 5`.

* `curve_of_quadrics`: a common zero of the four quadrics is a point of the curve.
* `generic_forms_no_common_zero`: over `F = k(A_0, …, A_5)`, the four quadrics and two
  linearly independent linear forms over `F` have no common zero other than the origin in
  any extension field.
* `generic_eliminant_ne_zero`: hence, for some degree `D`, a coefficient matrix whose rows
  are products `monomial * form` of degree `D` has nonzero determinant. -/
namespace CandidateGenericEliminant

open MvPolynomial Finset

section Forms

variable {L : Type*} [CommRing L]

/-- The quadric expressing that `(r j, A j * b j ^ 2)` lies on the line through the points
with indices 4 and 5. -/
noncomputable def quadAt (A r : Fin 6 → L) (j : Fin 6) : MvPolynomial (Fin 6) L :=
  C ((r 5 - r 4) * A j) * X j ^ 2 - C ((r 5 - r j) * A 4) * X 4 ^ 2 -
    C ((r j - r 4) * A 5) * X 5 ^ 2

/-- The linear form with coefficients `c`. -/
noncomputable def lin (c : Fin 6 → L) : MvPolynomial (Fin 6) L := ∑ j, C (c j) * X j

theorem quadAt_isHomogeneous (A r : Fin 6 → L) (j : Fin 6) : (quadAt A r j).IsHomogeneous 2 := by
  have h : ∀ (a : L) (i : Fin 6), (C a * X i ^ 2 : MvPolynomial (Fin 6) L).IsHomogeneous 2 :=
    fun a i => (isHomogeneous_C _ a).mul ((isHomogeneous_X _ i).pow 2)
  exact ((h _ _).sub (h _ _)).sub (h _ _)

theorem lin_isHomogeneous (c : Fin 6 → L) : (lin c).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_C _ (c j)).mul (isHomogeneous_X _ j)

theorem map_quadAt {L' : Type*} [CommRing L'] (f : L →+* L') (A r : Fin 6 → L) (j : Fin 6) :
    map f (quadAt A r j) = quadAt (fun i => f (A i)) (fun i => f (r i)) j := by
  simp [quadAt]

theorem map_lin {L' : Type*} [CommRing L'] (f : L →+* L') (c : Fin 6 → L) :
    map f (lin c) = lin (fun i => f (c i)) := by
  simp [lin]

end Forms

section Curve

variable {L : Type*} [Field L] {E : Type*} [Field E] [Algebra L E]

theorem aeval_lin (c : Fin 6 → L) (y : Fin 6 → E) :
    aeval y (lin c) = ∑ j, algebraMap L E (c j) * y j := by
  simp [lin]

theorem curve_of_quadrics (A r : Fin 6 → L) (h45 : r 4 ≠ r 5) (y : Fin 6 → E)
    (hq : ∀ i : Fin 4, aeval y (quadAt A r (i.castLE (by norm_num))) = 0) :
    ∃ s t : E, ∀ j, algebraMap L E (A j) * y j ^ 2 = s + t * algebraMap L E (r j) := by
  have hall : ∀ j : Fin 6, aeval y (quadAt A r j) = 0 := by
    intro j
    fin_cases j
    · exact hq 0
    · exact hq 1
    · exact hq 2
    · exact hq 3
    · simp [quadAt]
    · simp [quadAt]
  have hne : algebraMap L E (r 5) - algebraMap L E (r 4) ≠ 0 := by
    intro h0
    rw [← map_sub] at h0
    exact sub_ne_zero.mpr (Ne.symm h45) ((map_eq_zero (algebraMap L E)).mp h0)
  refine ⟨algebraMap L E (A 4) * y 4 ^ 2 -
      (algebraMap L E (A 5) * y 5 ^ 2 - algebraMap L E (A 4) * y 4 ^ 2) /
        (algebraMap L E (r 5) - algebraMap L E (r 4)) * algebraMap L E (r 4),
    (algebraMap L E (A 5) * y 5 ^ 2 - algebraMap L E (A 4) * y 4 ^ 2) /
        (algebraMap L E (r 5) - algebraMap L E (r 4)), fun j => ?_⟩
  have hj := hall j
  simp only [quadAt, map_sub, map_mul, map_pow, aeval_C, aeval_X] at hj
  field_simp
  linear_combination hj

end Curve

section Generic

open CandidateLexValuation

universe u

variable (k : Type u) [Field k]

/-- The six forms: four quadrics of the generic curve and two linear forms. -/
noncomputable def forms (r : Fin 6 → k) (c d : Fin 6 → RatField 6 k) :
    Fin 4 ⊕ Fin 2 → MvPolynomial (Fin 6) (RatField 6 k) :=
  Sum.elim (fun i => quadAt (gen 6 k) (fun j => const 6 k (r j)) (i.castLE (by norm_num)))
    (fun i => if i = 0 then lin c else lin d)

/-- Their degrees. -/
def formDeg : Fin 4 ⊕ Fin 2 → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)

theorem forms_isHomogeneous (r : Fin 6 → k) (c d : Fin 6 → RatField 6 k) (κ : Fin 4 ⊕ Fin 2) :
    (forms k r c d κ).IsHomogeneous (formDeg κ) := by
  rcases κ with i | i
  · simp only [forms, formDeg, Sum.elim_inl]
    exact quadAt_isHomogeneous _ _ _
  · simp only [forms, formDeg, Sum.elim_inr]
    split_ifs
    · exact lin_isHomogeneous c
    · exact lin_isHomogeneous d

theorem generic_forms_no_common_zero (r : Fin 6 → k) (hr : Function.Injective r)
    (c d : Fin 6 → RatField 6 k)
    (hcd : ∀ x y : RatField 6 k, x • c + y • d = 0 → x = 0 ∧ y = 0)
    (E : Type u) [Field E] [Algebra (RatField 6 k) E] (y : Fin 6 → E)
    (hy : ∀ κ, aeval y (forms k r c d κ) = 0) : y = 0 := by
  by_contra hy0
  have h45 : const 6 k (r 4) ≠ const 6 k (r 5) := by
    intro h
    have := val_const_sub 6 k (hr.ne (show (4 : Fin 6) ≠ 5 by decide))
    rw [h, sub_self, map_zero] at this
    exact zero_ne_one this
  obtain ⟨s, t, hst⟩ := curve_of_quadrics (gen 6 k) (fun j => const 6 k (r j)) h45 y
    (fun i => hy (Sum.inl i))
  have hc := hy (Sum.inr 0)
  have hd := hy (Sum.inr 1)
  simp only [forms, Sum.elim_inr, ite_true, aeval_lin] at hc
  simp only [forms, Sum.elim_inr, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false,
    aeval_lin] at hd
  exact CandidateTwoHyperplanes.generic_no_common_point k r hr y hy0 s t hst c d hcd hc hd

/-- A degree in which the six forms generate every monomial, for every admissible pair of
linear forms. -/
irreducible_def genDegree : ℕ := 559

/-- **Uniform generation.** Every monomial of degree `genDegree` lies in the ideal of the
six forms. -/
theorem generic_monomial_mem (r : Fin 6 → k) (hr : Function.Injective r)
    (c d : Fin 6 → RatField 6 k)
    (hcd : ∀ x y : RatField 6 k, x • c + y • d = 0 → x = 0 ∧ y = 0)
    (μ : Fin 6 →₀ ℕ) (hμ : μ.degree = genDegree) :
    monomial μ (1 : RatField 6 k) ∈ Ideal.span (Set.range (forms k r c d)) := by
  classical
  haveI : Infinite (RatField 6 k) := Infinite.of_injective
    (algebraMap (MvPolynomial (Fin 6) k) (RatField 6 k)) (IsFractionRing.injective _ _)
  let lam : Fin 17 → RatField 6 k := fun i => Infinite.natEmbedding (RatField 6 k) i
  have hlam : Function.Injective lam :=
    (Infinite.natEmbedding (RatField 6 k)).injective.comp Fin.val_injective
  let A : Fin 6 → RatField 6 k := gen 6 k
  let R : Fin 6 → RatField 6 k := fun j => const 6 k (r j)
  have h45 : R 5 - R 4 ≠ 0 := by
    intro h
    have := val_const_sub 6 k (hr.ne (show (5 : Fin 6) ≠ 4 by decide))
    rw [h, map_zero] at this
    exact zero_ne_one this
  let u : Fin 4 → RatField 6 k := fun i => (R 5 - R 4) * A (CandidateUniformGeneration.e4 i)
  have hu : ∀ i, u i ≠ 0 := fun i => mul_ne_zero h45 (gen_ne_zero 6 k _)
  let p : Fin 4 → RatField 6 k := fun i =>
    (u i)⁻¹ * ((R 5 - R (CandidateUniformGeneration.e4 i)) * A 4)
  let q : Fin 4 → RatField 6 k := fun i =>
    (u i)⁻¹ * ((R (CandidateUniformGeneration.e4 i) - R 4) * A 5)
  refine CandidateUniformGeneration.monomial_mem_of_degree _ p q c d lam hlam ?_ ?_ ?_ ?_ μ
    (le_of_eq (hμ.trans genDegree_def).symm)
  · intro z hz hc hd
    refine generic_forms_no_common_zero k r hr c d hcd _ z fun κ => ?_
    rcases κ with i | i
    · have hui : algebraMap (RatField 6 k) (AlgebraicClosure (RatField 6 k)) (u i) ≠ 0 :=
        (map_ne_zero _).mpr (hu i)
      have h := hz i
      have h' : algebraMap _ (AlgebraicClosure (RatField 6 k)) (u i) *
            z (CandidateUniformGeneration.e4 i) ^ 2 =
          algebraMap _ _ ((R 5 - R (CandidateUniformGeneration.e4 i)) * A 4) * z 4 ^ 2 +
          algebraMap _ _ ((R (CandidateUniformGeneration.e4 i) - R 4) * A 5) * z 5 ^ 2 := by
        rw [h]
        simp only [p, q, map_mul, map_inv₀]
        field_simp
      simp only [u, R, A, map_mul, map_sub] at h'
      simp only [forms, Sum.elim_inl, quadAt, map_sub, map_mul, map_pow, aeval_C, aeval_X]
      linear_combination h'
    · simp only [forms, Sum.elim_inr]
      split_ifs
      · rw [aeval_lin]; exact hc
      · rw [aeval_lin]; exact hd
  · intro i
    have e : X (CandidateUniformGeneration.e4 i) ^ 2 -
        (C (p i) * X 4 ^ 2 + C (q i) * X 5 ^ 2) =
        C (u i)⁻¹ * forms k r c d (Sum.inl i) := by
      have h1 : C (u i)⁻¹ * (C (const 6 k (r 5) - const 6 k (r 4)) *
          C (gen 6 k (CandidateUniformGeneration.e4 i))) =
          (1 : MvPolynomial (Fin 6) (RatField 6 k)) := by
        rw [← C_mul, ← C_mul]
        exact (congrArg C (inv_mul_cancel₀ (hu i))).trans C_1
      simp only [forms, Sum.elim_inl, quadAt, p, q, R, A, C_mul]
      linear_combination (-(X (CandidateUniformGeneration.e4 i) ^ 2 :
        MvPolynomial (Fin 6) (RatField 6 k))) * h1
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨Sum.inl i, rfl⟩)
  · exact Ideal.subset_span ⟨Sum.inr 0, by simp [forms, lin]⟩
  · exact Ideal.subset_span ⟨Sum.inr 1, by simp [forms, lin]⟩

/-- **Nonvanishing of the eliminant for the generic curve**, in the fixed degree
`genDegree`. -/
theorem generic_eliminant_ne_zero (r : Fin 6 → k) (hr : Function.Injective r)
    (c d : Fin 6 → RatField 6 k)
    (hcd : ∀ x y : RatField 6 k, x • c + y • d = 0 → x = 0 ∧ y = 0)
    (ι : Type) [Fintype ι] [DecidableEq ι] (col : ι → Fin 6 →₀ ℕ)
    (hcol : Function.Injective col) (hdeg : ∀ s, (col s).degree = genDegree) :
    ∃ row : ι → (Fin 6 →₀ ℕ) × (Fin 4 ⊕ Fin 2),
      (∀ ρ, (row ρ).1.degree + formDeg (row ρ).2 = genDegree) ∧
      Matrix.det (Matrix.of fun ρ s =>
        (monomial (row ρ).1 (1 : RatField 6 k) * forms k r c d (row ρ).2).coeff (col s)) ≠ 0 :=
  CandidateEliminantNonvanishing.eliminant_ne_zero_of_degree (forms k r c d) formDeg
    (forms_isHomogeneous k r c d) genDegree (generic_monomial_mem k r hr c d hcd) ι col hcol hdeg

end Generic

#print axioms generic_forms_no_common_zero
#print axioms generic_monomial_mem
#print axioms generic_eliminant_ne_zero

end CandidateGenericEliminant
