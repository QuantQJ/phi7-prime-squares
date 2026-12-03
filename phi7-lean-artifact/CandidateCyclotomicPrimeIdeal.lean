import CandidateCyclotomicFieldStructure

/-! A root of Phi_7 modulo p constructs an actual norm-p prime ideal in the
ring of integers. The construction uses its integral power basis and a
surjective evaluation homomorphism, without a splitting or ideal hypothesis. -/
namespace CandidateCyclotomicPrimeIdeal
open CandidateCyclotomicPowerBasis CandidateCyclotomicFieldStructure
open Polynomial NumberField

noncomputable def zetaInteger : 𝓞 K := zeta_isPrimitiveRoot.toInteger
noncomputable def integerPowerBasis : PowerBasis ℤ (𝓞 K) :=
  zeta_isPrimitiveRoot.integralPowerBasis

theorem integerPowerBasis_gen : integerPowerBasis.gen = zetaInteger :=
  IsPrimitiveRoot.integralPowerBasis_gen _

theorem integerPowerBasis_minpoly :
    minpoly ℤ integerPowerBasis.gen = cyclotomic 7 ℤ := by
  rw [integerPowerBasis_gen]
  rw [← minpoly.algebraMap_eq (IsFractionRing.injective (𝓞 K) K)]
  exact (cyclotomic_eq_minpoly zeta_isPrimitiveRoot (by norm_num)).symm

variable (p : ℕ) [Fact (Nat.Prime p)] (x : ℤ)

def IsRootMod : Prop := Polynomial.aeval (x : ZMod p) (cyclotomic 7 ℤ) = 0

theorem isRootMod_of_dvd (hx : (p : ℤ) ∣ (cyclotomic 7 ℤ).eval x) :
    IsRootMod p x := by
  rw [IsRootMod, Polynomial.aeval_def, Polynomial.eval₂_at_intCast]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hx

noncomputable def residueMap (hx : IsRootMod p x) : 𝓞 K →+* ZMod p :=
  (integerPowerBasis.lift (x : ZMod p) (by rwa [integerPowerBasis_minpoly])).toRingHom

theorem residueMap_zeta (hx : IsRootMod p x) :
    residueMap p x hx zetaInteger = (x : ZMod p) := by
  rw [← integerPowerBasis_gen]
  exact integerPowerBasis.lift_gen _ _

theorem residueMap_surjective (hx : IsRootMod p x) :
    Function.Surjective (residueMap p x hx) := by
  intro y
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective y
  exact ⟨(n : 𝓞 K), map_intCast _ _⟩

noncomputable def primeIdeal (hx : IsRootMod p x) : Ideal (𝓞 K) :=
  RingHom.ker (residueMap p x hx)

theorem primeIdeal_isPrime (hx : IsRootMod p x) : (primeIdeal p x hx).IsPrime :=
  RingHom.ker_isPrime _

theorem primeIdeal_isMaximal (hx : IsRootMod p x) : (primeIdeal p x hx).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (residueMap_surjective p x hx)

theorem prime_mem_primeIdeal (hx : IsRootMod p x) : (p : 𝓞 K) ∈ primeIdeal p x hx := by
  change residueMap p x hx (p : 𝓞 K) = 0
  simp

theorem zeta_sub_int_mem_primeIdeal (hx : IsRootMod p x) :
    zetaInteger - (x : 𝓞 K) ∈ primeIdeal p x hx := by
  change residueMap p x hx (zetaInteger - (x : 𝓞 K)) = 0
  simp [residueMap_zeta]

noncomputable def residueEquiv (hx : IsRootMod p x) :
    (𝓞 K ⧸ primeIdeal p x hx) ≃+* ZMod p :=
  (residueMap p x hx).quotientKerEquivOfSurjective (residueMap_surjective p x hx)

theorem primeIdeal_absNorm (hx : IsRootMod p x) : (primeIdeal p x hx).absNorm = p := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (residueEquiv p x hx).toEquiv).trans (by simp)

theorem exists_primeIdeal (hx : IsRootMod p x) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P.absNorm = p ∧
      (p : 𝓞 K) ∈ P ∧ zetaInteger - (x : 𝓞 K) ∈ P :=
  ⟨primeIdeal p x hx, primeIdeal_isPrime p x hx, primeIdeal_absNorm p x hx,
    prime_mem_primeIdeal p x hx, zeta_sub_int_mem_primeIdeal p x hx⟩

theorem exists_primeIdeal_of_dvd (hx : (p : ℤ) ∣ (cyclotomic 7 ℤ).eval x) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P.absNorm = p ∧
      (p : 𝓞 K) ∈ P ∧ zetaInteger - (x : 𝓞 K) ∈ P :=
  exists_primeIdeal p x (isRootMod_of_dvd p x hx)

end CandidateCyclotomicPrimeIdeal

#print axioms CandidateCyclotomicPrimeIdeal.integerPowerBasis_gen
#print axioms CandidateCyclotomicPrimeIdeal.integerPowerBasis_minpoly
#print axioms CandidateCyclotomicPrimeIdeal.residueMap_zeta
#print axioms CandidateCyclotomicPrimeIdeal.residueMap_surjective
#print axioms CandidateCyclotomicPrimeIdeal.primeIdeal_isPrime
#print axioms CandidateCyclotomicPrimeIdeal.primeIdeal_isMaximal
#print axioms CandidateCyclotomicPrimeIdeal.prime_mem_primeIdeal
#print axioms CandidateCyclotomicPrimeIdeal.zeta_sub_int_mem_primeIdeal
#print axioms CandidateCyclotomicPrimeIdeal.primeIdeal_absNorm
#print axioms CandidateCyclotomicPrimeIdeal.exists_primeIdeal

#print axioms CandidateCyclotomicPrimeIdeal.isRootMod_of_dvd

#print axioms CandidateCyclotomicPrimeIdeal.exists_primeIdeal_of_dvd
