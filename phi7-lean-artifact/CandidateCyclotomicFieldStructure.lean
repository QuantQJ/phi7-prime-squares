import CandidateCyclotomicPowerBasis

/-! Cyclotomic structure, signature, and field discriminant of the constructed
seventh cyclotomic field. These are consequences, not additional assumptions. -/
namespace CandidateCyclotomicFieldStructure
open CandidateCyclotomicPowerBasis Polynomial NumberField NumberField.InfinitePlace

instance seven_prime_fact : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem zeta_isPrimitiveRoot : IsPrimitiveRoot zeta 7 := by
  apply (isRoot_cyclotomic_iff_charZero (by norm_num : 0 < 7)).mp
  change (cyclotomic 7 K).eval zeta = 0
  rw [cyclotomic_prime K 7]
  simpa only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
    using zeta_sum_seven

theorem cyclotomicExtension : IsCyclotomicExtension {7} ℚ K := by
  apply (IsCyclotomicExtension.iff_singleton 7 ℚ K).mpr
  refine ⟨⟨zeta, zeta_isPrimitiveRoot⟩, ?_⟩
  have ht : Algebra.adjoin ℚ ({zeta} : Set K) = ⊤ := by
    simpa only [powerBasis_gen] using powerBasis.adjoin_gen_eq_top
  have hm : Algebra.adjoin ℚ ({zeta} : Set K) ≤
      Algebra.adjoin ℚ {b : K | b ^ 7 = 1} := by
    apply Algebra.adjoin_mono
    intro y hy
    have hy' : y = zeta := Set.mem_singleton_iff.mp hy
    subst y
    exact zeta_isPrimitiveRoot.pow_eq_one
  rw [ht] at hm
  intro x
  exact hm (Algebra.mem_top)

instance cyclotomicExtension_instance : IsCyclotomicExtension {7} ℚ K := cyclotomicExtension

theorem totallyComplex : IsTotallyComplex K :=
  IsCyclotomicExtension.Rat.isTotallyComplex (n := 7) K (by norm_num)

theorem real_places_zero : nrRealPlaces K = 0 :=
  IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 7) K (by norm_num)

theorem complex_places_three : nrComplexPlaces K = 3 := by
  rw [IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 7,
    Nat.totient_prime (by decide : Nat.Prime 7)]

theorem discriminant_eq : NumberField.discr K = -(7 : ℤ) ^ 5 := by
  rw [IsCyclotomicExtension.Rat.discr_prime 7 K]
  norm_num

theorem discriminant_natAbs : (NumberField.discr K).natAbs = 7 ^ 5 := by
  rw [discriminant_eq]
  norm_num

end CandidateCyclotomicFieldStructure

#print axioms CandidateCyclotomicFieldStructure.zeta_isPrimitiveRoot
#print axioms CandidateCyclotomicFieldStructure.cyclotomicExtension
#print axioms CandidateCyclotomicFieldStructure.totallyComplex
#print axioms CandidateCyclotomicFieldStructure.real_places_zero
#print axioms CandidateCyclotomicFieldStructure.complex_places_three
#print axioms CandidateCyclotomicFieldStructure.discriminant_eq
#print axioms CandidateCyclotomicFieldStructure.discriminant_natAbs
