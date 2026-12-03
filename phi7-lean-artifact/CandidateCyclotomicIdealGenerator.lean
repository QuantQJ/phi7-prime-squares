import CandidateCyclotomicSevenPID
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! Principal generators of prescribed ideal norm and square factorizations
in the seventh cyclotomic field. Principality comes from the proved PID theorem;
existence of the input ideal and its containment remain explicit hypotheses. -/
namespace CandidateCyclotomicIdealGenerator

open NumberField Ideal

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {7} ℚ K]

/-- A nonzero ideal of norm p has a nonzero generator of absolute field norm p.
This holds for every natural p; in particular it applies to a supplied prime. -/
theorem exists_generator_of_absNorm
    (P : Ideal (𝓞 K)) (hP : P ≠ ⊥) (p : ℕ) (hnorm : Ideal.absNorm P = p) :
    ∃ β : 𝓞 K, P = Ideal.span {β} ∧ β ≠ 0 ∧
      |Algebra.norm ℚ (β : K)| = (p : ℚ) := by
  let : IsPrincipalIdealRing (𝓞 K) := CandidateCyclotomicSevenPID.seven_pid K
  obtain ⟨β, hβ⟩ := IsPrincipalIdealRing.principal P
  have hspan : P = Ideal.span {β} := hβ
  have hβ0 : β ≠ 0 := by
    intro hz
    apply hP
    simpa [hz] using hspan
  have hn : (Algebra.norm ℤ β).natAbs = p := by
    simpa [hspan] using hnorm
  refine ⟨β, hspan, hβ0, ?_⟩
  calc
    |Algebra.norm ℚ (β : K)| = ((Algebra.norm ℤ β).natAbs : ℚ) := by
      rw [← Algebra.coe_norm_int, ← Int.cast_abs, Int.abs_eq_natAbs]
      simp
    _ = (p : ℚ) := congrArg (fun n : ℕ => (n : ℚ)) hn

/-- Ideal square containment produces an actual integral square factorization,
with the generator's field norm fixed by the ideal norm. -/
theorem exists_square_factor_of_span_le
    (P : Ideal (𝓞 K)) (hP : P ≠ ⊥) (p : ℕ) (hnorm : Ideal.absNorm P = p)
    (a : 𝓞 K) (ha : Ideal.span {a} ≤ P ^ 2) :
    ∃ α β : 𝓞 K, P = Ideal.span {β} ∧ β ≠ 0 ∧
      |Algebra.norm ℚ (β : K)| = (p : ℚ) ∧ a = α * β ^ 2 := by
  obtain ⟨β, hβ, hβ0, hn⟩ := exists_generator_of_absNorm P hP p hnorm
  have hmem : a ∈ Ideal.span {β ^ 2} := by
    rw [← Ideal.span_singleton_pow, ← hβ]
    exact ha (Ideal.mem_span_singleton_self a)
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.mp hmem
  exact ⟨α, β, hβ, hβ0, hn, hα.symm⟩

/-- The supplied ideal conditions imply x-zeta=alpha*beta^2 in the number field.
Neither a generator nor the required element norm is assumed. -/
theorem exists_linear_square_factor
    (P : Ideal (𝓞 K)) (hP : P ≠ ⊥) (p : ℕ) (hnorm : Ideal.absNorm P = p)
    (x : ℤ) (ζ : 𝓞 K)
    (ha : Ideal.span {(x : 𝓞 K) - ζ} ≤ P ^ 2) :
    ∃ α β : 𝓞 K, P = Ideal.span {β} ∧ β ≠ 0 ∧
      |Algebra.norm ℚ (β : K)| = (p : ℚ) ∧
      (x : K) - (ζ : K) = (α : K) * (β : K) ^ 2 := by
  obtain ⟨α, β, hβ, hβ0, hn, he⟩ :=
    exists_square_factor_of_span_le P hP p hnorm ((x : 𝓞 K) - ζ) ha
  refine ⟨α, β, hβ, hβ0, hn, ?_⟩
  have he' := congrArg (fun a : 𝓞 K => (a : K)) he
  simpa using he'

#print axioms exists_generator_of_absNorm
#print axioms exists_square_factor_of_span_le
#print axioms exists_linear_square_factor

end CandidateCyclotomicIdealGenerator
