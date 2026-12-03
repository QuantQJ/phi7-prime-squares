import CandidateRationalEliminant

/-! From `α * β ^ 2 = x - ζ` to the six conjugate equations.

Let `ζ` be a primitive seventh root of unity in a field `K` of characteristic zero, and
`r i = ζ ^ (i + 1)` for `i < 6`.

* `conjugate_equations`: if `a`, `β` are rational coordinate vectors and `x` is rational
  with `(∑ a j * ζ ^ j) * (∑ β j * ζ ^ j) ^ 2 = x - ζ`, then
  `(∑ a j * r i ^ j) * (∑ β j * r i ^ j) ^ 2 = x - r i` for all six `i`.
* `exists_cyclotomic_eliminant`: the eliminant of `CandidateRationalEliminant`, with the
  curve hypothesis replaced by the single equation `α * β ^ 2 = x - ζ` in `K`. -/
namespace CandidateConjugateEquations

open Polynomial CandidateEliminantPolynomial CandidateGenericEliminant

variable {K : Type*} [Field K] [CharZero K]

/-- The six conjugates of `ζ`. -/
def conj (ζ : K) (i : Fin 6) : K := ζ ^ ((i : ℕ) + 1)

omit [CharZero K] in
theorem conj_injective {ζ : K} (hζ : IsPrimitiveRoot ζ 7) : Function.Injective (conj ζ) := by
  intro i j hij
  have := hζ.pow_inj (by omega : (i : ℕ) + 1 < 7) (by omega : (j : ℕ) + 1 < 7) hij
  exact Fin.ext (by omega)

theorem aeval_conj_eq_zero {ζ : K} (hζ : IsPrimitiveRoot ζ 7) (p : ℚ[X])
    (hp : aeval ζ p = 0) (i : Fin 6) : aeval (conj ζ i) p = 0 := by
  have hcop : Nat.Coprime ((i : ℕ) + 1) 7 := by
    rw [Nat.coprime_comm]
    refine (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr ?_
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hprim : IsPrimitiveRoot (conj ζ i) 7 := hζ.pow_of_coprime _ hcop
  have hmin : minpoly ℚ ζ ∣ p := minpoly.dvd ℚ ζ hp
  have h1 : minpoly ℚ ζ = cyclotomic 7 ℚ :=
    (cyclotomic_eq_minpoly_rat hζ (by norm_num)).symm
  have h2 : minpoly ℚ (conj ζ i) = cyclotomic 7 ℚ :=
    (cyclotomic_eq_minpoly_rat hprim (by norm_num)).symm
  obtain ⟨w, hw⟩ := hmin
  rw [hw, h1, ← h2, map_mul, minpoly.aeval, zero_mul]

theorem conjugate_equations {ζ : K} (hζ : IsPrimitiveRoot ζ 7) (a β : Fin 6 → ℚ) (x : ℚ)
    (h : (∑ j : Fin 6, algebraMap ℚ K (a j) * ζ ^ (j : ℕ)) *
      (∑ j : Fin 6, algebraMap ℚ K (β j) * ζ ^ (j : ℕ)) ^ 2 = algebraMap ℚ K x - ζ)
    (i : Fin 6) :
    (∑ j : Fin 6, algebraMap ℚ K (a j) * conj ζ i ^ (j : ℕ)) *
      (∑ j : Fin 6, algebraMap ℚ K (β j) * conj ζ i ^ (j : ℕ)) ^ 2 =
      algebraMap ℚ K x + (-1) * conj ζ i := by
  let p : ℚ[X] := (∑ j : Fin 6, C (a j) * X ^ (j : ℕ)) * (∑ j : Fin 6, C (β j) * X ^ (j : ℕ)) ^ 2 -
    (C x - X)
  have hev : ∀ z : K, aeval z p = (∑ j : Fin 6, algebraMap ℚ K (a j) * z ^ (j : ℕ)) *
      (∑ j : Fin 6, algebraMap ℚ K (β j) * z ^ (j : ℕ)) ^ 2 - (algebraMap ℚ K x - z) := by
    intro z
    simp [p]
  have h0 : aeval ζ p = 0 := by rw [hev, h, sub_self]
  have := aeval_conj_eq_zero hζ p h0 i
  rw [hev] at this
  linear_combination this

/-- **The eliminant for the cyclotomic equation.** -/
theorem exists_cyclotomic_eliminant {ζ : K} (hζ : IsPrimitiveRoot ζ 7) (e : ℕ)
    (c d : Fin 6 → MvPolynomial (Fin 6) ℚ)
    (hc : ∀ j, (c j).IsHomogeneous e) (hd : ∀ j, (d j).IsHomogeneous e)
    (m n : Fin 6) (hminor : c m * d n - c n * d m ≠ 0) :
    ∃ (N : ℕ) (R : MvPolynomial (Fin 6) ℚ),
      N ≤ max 1 e * Fintype.card (Cols genDegree) ∧ R ≠ 0 ∧ R.IsHomogeneous N ∧
      ∀ a β : Fin 6 → ℚ, β ≠ 0 →
        (∃ x : ℚ, (∑ j : Fin 6, algebraMap ℚ K (a j) * ζ ^ (j : ℕ)) *
          (∑ j : Fin 6, algebraMap ℚ K (β j) * ζ ^ (j : ℕ)) ^ 2 = algebraMap ℚ K x - ζ) →
        ∑ j, MvPolynomial.eval a (c j) * β j = 0 →
        ∑ j, MvPolynomial.eval a (d j) * β j = 0 → MvPolynomial.eval a R = 0 := by
  obtain ⟨N, R, hN, hR0, hRh, hR⟩ := CandidateRationalEliminant.exists_rational_eliminant K
    (conj ζ) (conj_injective hζ) e c d hc hd m n hminor
  refine ⟨N, R, hN, hR0, hRh, fun a β hβ ⟨x, hx⟩ hca hda => ?_⟩
  exact hR a β hβ ⟨algebraMap ℚ K x, -1, fun i => conjugate_equations hζ a β x hx i⟩ hca hda

#print axioms conjugate_equations
#print axioms exists_cyclotomic_eliminant

end CandidateConjugateEquations
