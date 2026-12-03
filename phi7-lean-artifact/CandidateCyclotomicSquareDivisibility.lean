import Mathlib

/-! A square divisor of Phi_7(x) forces the root difference into the square
of an ideal containing p and zeta-x, provided p is prime and p is not seven.
The proof supplies the derivative Bezout relation and exact Taylor identity. -/
namespace CandidateCyclotomicSquareDivisibility

open Polynomial Ideal

def phi {R : Type*} [CommRing R] (x : R) : R :=
  x^6 + x^5 + x^4 + x^3 + x^2 + x + 1

def deriv {R : Type*} [CommRing R] (x : R) : R :=
  6*x^5 + 5*x^4 + 4*x^3 + 3*x^2 + 2*x + 1

def remainder {R : Type*} [CommRing R] (z x : R) : R :=
  z^4 + (2*x+1)*z^3 + (3*x^2+2*x+1)*z^2 +
    (4*x^3+3*x^2+2*x+1)*z + (5*x^4+4*x^3+3*x^2+2*x+1)

theorem cyclotomic_eval {R : Type*} [CommRing R] (x : R) :
    (cyclotomic 7 R).eval x = phi x := by
  let : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  simp [cyclotomic_prime, Finset.sum_range_succ, phi]
  ring

theorem taylor_identity {R : Type*} [CommRing R] (z x : R) :
    phi z - phi x - deriv x * (z-x) = (z-x)^2 * remainder z x := by
  unfold phi deriv remainder
  ring

theorem derivative_relation {R : Type*} [CommRing R] (x : R) :
    7*x^6 = phi x + (x-1)*deriv x := by
  unfold phi deriv
  ring

/-- At a root modulo p other than seven the explicit derivative is coprime to p. -/
theorem derivative_coprime (p : ℕ) (hp : Nat.Prime p) (hp7 : p ≠ 7)
    (x : ℤ) (hx : (p : ℤ) ∣ phi x) : IsCoprime (p : ℤ) (deriv x) := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  apply (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).irreducible.coprime_iff_not_dvd.mpr
  intro hd
  have hf : phi (x : ZMod p) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (phi x) p).mpr hx
    simpa [phi] using this
  have hD : deriv (x : ZMod p) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (deriv x) p).mpr hd
    simpa [deriv] using this
  have h7 : (7 : ZMod p) ≠ 0 := by
    intro hz
    have hz' : (p : ℤ) ∣ 7 := (ZMod.intCast_zmod_eq_zero_iff_dvd 7 p).mp (by simpa using hz)
    have hdiv : p ∣ 7 := by exact_mod_cast hz'
    exact hp7 (((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hdiv).resolve_left hp.ne_one)
  have hrel := derivative_relation (x : ZMod p)
  rw [hf, hD, mul_zero, add_zero] at hrel
  have hx0 : (x : ZMod p) = 0 := (pow_eq_zero_iff (by norm_num : 6 ≠ 0)).mp (mul_eq_zero.mp hrel |>.resolve_left h7)
  simp [hx0, phi] at hf

/-- The ideal-square implication requires no prime-ideal hypothesis. -/
theorem zeta_sub_int_mem_square
    {R : Type*} [CommRing R] (P : Ideal R) (ζ : R) (x : ℤ)
    (p : ℕ) (hp : Nat.Prime p) (hp7 : p ≠ 7)
    (hpP : (p : R) ∈ P) (ht : ζ - (x : R) ∈ P)
    (hroot : (cyclotomic 7 R).eval ζ = 0)
    (hdiv : (p : ℤ)^2 ∣ (cyclotomic 7 ℤ).eval x) :
    ζ - (x : R) ∈ P ^ 2 := by
  rw [cyclotomic_eval] at hdiv hroot
  have hpx : (p : ℤ) ∣ phi x := dvd_trans (dvd_pow_self _ (by norm_num : 2 ≠ 0)) hdiv
  obtain ⟨a, b, hab⟩ := derivative_coprime p hp hp7 x hpx
  have hpt : (p : R) * (ζ - (x : R)) ∈ P ^ 2 := by
    simpa [pow_two] using Ideal.mul_mem_mul hpP ht
  have htt : (ζ - (x : R))^2 ∈ P ^ 2 := by
    simpa [pow_two] using Ideal.mul_mem_mul ht ht
  have hphi : (phi x : R) ∈ P ^ 2 := by
    obtain ⟨u, hu⟩ := hdiv
    have huR : phi (x : R) = (p : R)^2 * (u : R) := by
      simpa [phi] using congrArg (Int.castRingHom R) hu
    rw [huR]
    apply Ideal.mul_mem_right
    simpa [pow_two] using Ideal.mul_mem_mul hpP hpP
  have hD : (deriv x : R) * (ζ - (x : R)) ∈ P ^ 2 := by
    have he := taylor_identity ζ (x : R)
    rw [hroot] at he
    have he' : (deriv x : R) * (ζ - (x : R)) =
        -(phi x : R) - (ζ - (x : R))^2 * remainder ζ (x : R) := by
      linear_combination -he
    rw [he']
    exact Ideal.sub_mem _ ((P^2).neg_mem hphi) (Ideal.mul_mem_right _ _ htt)
  have habR : (a : R)*(p : R) + (b : R)*(deriv x : R) = 1 := by
    simpa [deriv] using congrArg (Int.castRingHom R) hab
  have hmem := Ideal.add_mem (P^2) (Ideal.mul_mem_left _ (a : R) hpt)
    (Ideal.mul_mem_left _ (b : R) hD)
  have heq : (a : R) * ((p : R) * (ζ - (x : R))) +
      (b : R) * ((deriv x : R) * (ζ - (x : R))) = ζ - (x : R) := by
    rw [← mul_assoc, ← mul_assoc, ← add_mul, habR, one_mul]
  rwa [heq] at hmem

#print axioms cyclotomic_eval
#print axioms taylor_identity
#print axioms derivative_relation
#print axioms derivative_coprime
#print axioms zeta_sub_int_mem_square

end CandidateCyclotomicSquareDivisibility
