import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Tactic

/-! The ring of integers of the seventh cyclotomic field is a PID. The proof
uses the Minkowski bound below five and excludes primes above 2 and 3 by their
residue degrees, rather than assuming class number one. -/
namespace CandidateCyclotomicSevenPID

open NumberField Module InfinitePlace Real Ideal
open scoped BigOperators

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {7} ℚ K]

noncomputable def minkowskiBound : ℝ :=
  (4 / Real.pi) ^ nrComplexPlaces K *
    ((finrank ℚ K).factorial / (finrank ℚ K) ^ (finrank ℚ K) * Real.sqrt |discr K|)

/-- The order of 2 modulo 7 is three. -/
theorem orderOf_two_mod_seven : orderOf (2 : ZMod 7) = 3 := by
  apply (orderOf_eq_iff (by norm_num : 0 < 3)).mpr
  constructor
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

/-- The order of 3 modulo 7 is six. -/
theorem orderOf_three_mod_seven : orderOf (3 : ZMod 7) = 6 := by
  apply (orderOf_eq_iff (by norm_num : 0 < 6)).mpr
  constructor
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

/-- A rational upper estimate suffices for the degree-six Minkowski bound. -/
theorem minkowskiBound_lt_five : minkowskiBound K < 5 := by
  let : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  unfold minkowskiBound
  rw [IsCyclotomicExtension.Rat.discr_prime 7 K,
    IsCyclotomicExtension.finrank (n := 7) K (Polynomial.cyclotomic.irreducible_rat (by simp)),
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 7]
  norm_num [Nat.totient_prime (by norm_num : Nat.Prime 7)]
  have hs : Real.sqrt 16807 ≤ 130 := by
    have he := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 16807)
    have hn := Real.sqrt_nonneg (16807 : ℝ)
    nlinarith
  have hp : (4 : ℝ) / Real.pi ≤ 4 / 3 := by
    exact (div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_three).le
  calc
    _ ≤ ((4 : ℝ) / 3) ^ 3 * (5 / 324 * 130) := by gcongr
    _ < 5 := by norm_num

/-- Class number one for every seventh cyclotomic number field. -/
theorem seven_pid : IsPrincipalIdealRing (𝓞 K) := by
  have hfloor : ⌊minkowskiBound K⌋₊ ≤ 4 := by
    have := (Nat.floor_lt' (by norm_num : (5 : ℕ) ≠ 0)).mpr (minkowskiBound_lt_five K)
    omega
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
  intro p hpI hp P hP hpow
  change p ^ P.inertiaDeg ℤ ≤ ⌊minkowskiBound K⌋₊ at hpow
  have hp4 : p ≤ 4 := (Finset.mem_Icc.mp hpI).2.trans hfloor
  have hp23 : p = 2 ∨ p = 3 := by
    have hp2 := hp.two_le
    have hpne4 : p ≠ 4 := by
      intro he
      rw [he] at hp
      norm_num at hp
    omega
  obtain ⟨hprime, hlies⟩ := hP
  let : P.IsPrime := hprime
  rcases hp23 with rfl | rfl
  · let : P.LiesOver (Ideal.span {(2 : ℤ)}) := hlies
    have hf := IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd 2 K P
      (m := 7) (by norm_num)
    simp only [Nat.cast_ofNat] at hf
    rw [hf, orderOf_two_mod_seven] at hpow
    norm_num at hpow
    omega
  · let : P.LiesOver (Ideal.span {(3 : ℤ)}) := hlies
    have hf := IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd 3 K P
      (m := 7) (by norm_num)
    simp only [Nat.cast_ofNat] at hf
    rw [hf, orderOf_three_mod_seven] at hpow
    norm_num at hpow
    omega

#print axioms orderOf_two_mod_seven
#print axioms orderOf_three_mod_seven
#print axioms minkowskiBound_lt_five
#print axioms seven_pid

end CandidateCyclotomicSevenPID
