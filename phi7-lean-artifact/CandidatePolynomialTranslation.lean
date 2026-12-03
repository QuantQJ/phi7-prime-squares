import Mathlib

/-!
Actual polynomial translation with a universal polynomial center. Its coefficients
are polynomials in the center, and its finite outer support controls every
specialization. No continuity or finite-support hypothesis is assumed.
-/
namespace CandidatePolynomialTranslation
open MvPolynomial

variable {σ R : Type*} [CommSemiring R]

noncomputable def translate (Q : MvPolynomial σ R) (c : σ → R) :
    MvPolynomial σ R := bind₁ (fun i => X i + C (c i)) Q

/-- Both the displacement and center are polynomial variables, in separate layers. -/
noncomputable def universalTranslate (Q : MvPolynomial σ R) :
    MvPolynomial σ (MvPolynomial σ R) :=
  eval₂Hom (C.comp C) (fun i => X i + C (X i)) Q

theorem specialize_universalTranslate (Q : MvPolynomial σ R) (c : σ → R) :
    map (eval c) (universalTranslate Q) = translate Q c := by
  unfold universalTranslate translate
  rw [map_eval₂Hom]
  have h : (map (eval c)).comp (C.comp C) = (C : R →+* MvPolynomial σ R) := by
    ext r
    simp
  rw [h]
  simp only [map_add, map_X, map_C, eval_X, eval₂Hom_C_eq_bind₁]
  rfl

/-- Translation is the actual substitution `Xᵢ ↦ Xᵢ + cᵢ`. -/
theorem eval_translate (Q : MvPolynomial σ R) (c y : σ → R) :
    eval y (translate Q c) = eval (c + y) Q := by
  unfold translate
  rw [show eval y = eval₂Hom (RingHom.id R) y from rfl, eval₂Hom_bind₁]
  simp only [map_add, eval₂Hom_X', eval₂Hom_C, RingHom.id_apply]
  congr 2
  funext i
  exact add_comm _ _

/-- Every translated coefficient is itself a polynomial function of the center. -/
theorem coeff_translate (Q : MvPolynomial σ R) (c : σ → R) (m : σ →₀ ℕ) :
    (translate Q c).coeff m = eval c ((universalTranslate Q).coeff m) := by
  rw [← specialize_universalTranslate, coeff_map]

noncomputable def translationSupport (Q : MvPolynomial σ R) : Finset (σ →₀ ℕ) :=
  (universalTranslate Q).support

theorem support_translate_subset (Q : MvPolynomial σ R) (c : σ → R) :
    (translate Q c).support ⊆ translationSupport Q := by
  rw [← specialize_universalTranslate]
  exact support_map_subset _ _

theorem coeff_translate_eq_zero_of_not_mem (Q : MvPolynomial σ R) (c : σ → R)
    (m : σ →₀ ℕ) (hm : m ∉ translationSupport Q) : (translate Q c).coeff m = 0 := by
  classical
  exact notMem_support_iff.mp (fun h => hm (support_translate_subset Q c h))

/-- A fixed finite monomial pool for an entire finite family of translated
polynomials, independent of the center. -/
noncomputable def familyTranslationSupport {ι : Type*} [Fintype ι]
    (Q : ι → MvPolynomial σ R) : Finset (σ →₀ ℕ) := by
  classical
  exact Finset.univ.biUnion (fun j => translationSupport (Q j))

theorem support_translate_subset_family {ι : Type*} [Fintype ι]
    (Q : ι → MvPolynomial σ R) (j : ι) (c : σ → R) :
    (translate (Q j) c).support ⊆ familyTranslationSupport Q := by
  classical
  intro m hm
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, support_translate_subset _ _ hm⟩

theorem coeff_translate_eq_zero_of_not_mem_family {ι : Type*} [Fintype ι]
    (Q : ι → MvPolynomial σ R) (j : ι) (c : σ → R)
    (m : σ →₀ ℕ) (hm : m ∉ familyTranslationSupport Q) :
    (translate (Q j) c).coeff m = 0 := by
  classical
  exact notMem_support_iff.mp
    (fun h => hm (support_translate_subset_family Q j c h))

variable [TopologicalSpace R] [IsTopologicalSemiring R]

/-- Continuity follows from the polynomial formula, including at coefficients
whose support disappears under specialization. -/
theorem continuous_coeff_translate (Q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    Continuous (fun c : σ → R => (translate Q c).coeff m) := by
  simp_rw [coeff_translate]
  exact continuous_eval _

end CandidatePolynomialTranslation

#print axioms CandidatePolynomialTranslation.eval_translate
#print axioms CandidatePolynomialTranslation.continuous_coeff_translate
#print axioms CandidatePolynomialTranslation.support_translate_subset

#print axioms CandidatePolynomialTranslation.specialize_universalTranslate
#print axioms CandidatePolynomialTranslation.coeff_translate
#print axioms CandidatePolynomialTranslation.coeff_translate_eq_zero_of_not_mem
#print axioms CandidatePolynomialTranslation.support_translate_subset_family
#print axioms CandidatePolynomialTranslation.coeff_translate_eq_zero_of_not_mem_family
