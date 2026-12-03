import Mathlib

/-! The rational seventh cyclotomic field as an actual polynomial quotient.
The six-element basis is constructed from monic polynomial division, rather
than supplied as a hypothesis. -/
namespace CandidateCyclotomicPowerBasis
open Polynomial Module

noncomputable def phi : ℚ[X] := cyclotomic 7 ℚ

theorem phi_monic : phi.Monic := cyclotomic.monic 7 ℚ

theorem phi_irreducible : Irreducible phi := cyclotomic.irreducible_rat (by norm_num)

instance phi_irreducible_fact : Fact (Irreducible phi) := ⟨phi_irreducible⟩

theorem natDegree_phi : phi.natDegree = 6 := by
  rw [phi, natDegree_cyclotomic]
  rw [Nat.totient_prime (by decide : Nat.Prime 7)]

abbrev K := AdjoinRoot phi

/-- The quotient is a number field by the proved irreducibility above. -/
theorem numberField_K : NumberField K := inferInstance

noncomputable def zeta : K := AdjoinRoot.root phi

noncomputable def powerBasis : PowerBasis ℚ K := AdjoinRoot.powerBasis' phi_monic

theorem powerBasis_dim : powerBasis.dim = 6 := natDegree_phi

theorem powerBasis_gen : powerBasis.gen = zeta := rfl

noncomputable def basis : Basis (Fin 6) ℚ K :=
  powerBasis.basis.reindex (finCongr powerBasis_dim)

theorem basis_eq_pow (i : Fin 6) : basis i = zeta ^ i.val := by
  simp [basis, Basis.reindex_apply, PowerBasis.basis_eq_pow, powerBasis_gen]

theorem phi_eq_sum : phi = ∑ i ∈ Finset.range 7, (X : ℚ[X]) ^ i := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact cyclotomic_prime ℚ 7

theorem zeta_sum_seven : ∑ i ∈ Finset.range 7, zeta ^ i = 0 := by
  have he := congrArg (fun p : ℚ[X] =>
    p.eval₂ (AdjoinRoot.of phi) (AdjoinRoot.root phi)) phi_eq_sum
  have hs := he.symm.trans (AdjoinRoot.eval₂_root phi)
  simpa only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, zeta] using hs

theorem zeta_pow_six : zeta ^ 6 = -∑ i : Fin 6, zeta ^ i.val := by
  have h := zeta_sum_seven
  rw [show 7 = 6 + 1 from rfl, Finset.sum_range_succ] at h
  rw [← Fin.sum_univ_eq_sum_range] at h
  exact eq_neg_of_add_eq_zero_right h

theorem finrank_K : Module.finrank ℚ K = 6 := by
  simpa using Module.finrank_eq_card_basis basis

end CandidateCyclotomicPowerBasis

#print axioms CandidateCyclotomicPowerBasis.phi_monic
#print axioms CandidateCyclotomicPowerBasis.phi_irreducible
#print axioms CandidateCyclotomicPowerBasis.natDegree_phi
#print axioms CandidateCyclotomicPowerBasis.powerBasis_dim
#print axioms CandidateCyclotomicPowerBasis.powerBasis_gen
#print axioms CandidateCyclotomicPowerBasis.basis_eq_pow
#print axioms CandidateCyclotomicPowerBasis.phi_eq_sum
#print axioms CandidateCyclotomicPowerBasis.zeta_sum_seven
#print axioms CandidateCyclotomicPowerBasis.zeta_pow_six
#print axioms CandidateCyclotomicPowerBasis.finrank_K

#print axioms CandidateCyclotomicPowerBasis.numberField_K
