import Mathlib

/-! The lexicographic leading-exponent valuation on `k(A_0, …, A_{n-1})`.

`val n k` sends a nonzero polynomial to its lexicographic leading exponent in `ℤ^n`
(ordered lexicographically), and is extended to the fraction field. It is trivial on
nonzero constants, and the values of the variables are independent modulo squares:
`val_sq_eq_prod`. -/
namespace CandidateLexValuation

open MvPolynomial
open scoped Classical

/-- The value group with zero: `ℤ^5`, lexicographically ordered, written multiplicatively. -/
abbrev Γ (n : ℕ) := WithZero (Multiplicative (Lex (Fin n → ℤ)))

variable (n : ℕ) (k : Type*) [Field k]

/-- Lexicographic leading exponent, as an element of `ℤ^5`. -/
noncomputable def D (f : MvPolynomial (Fin n) k) : Lex (Fin n → ℤ) :=
  toLex fun i => ((MonomialOrder.lex.degree f) i : ℤ)

theorem cast_mono (a b : Fin n →₀ ℕ)
    (h : MonomialOrder.lex.toSyn a ≤ MonomialOrder.lex.toSyn b) :
    (toLex (fun i => ((a i : ℕ) : ℤ)) : Lex (Fin n → ℤ)) ≤ toLex fun i => ((b i : ℕ) : ℤ) := by
  rcases h.lt_or_eq with hlt | heq
  · obtain ⟨j, hj, hjlt⟩ := Finsupp.Lex.lt_iff.mp hlt
    refine le_of_lt ?_
    refine ⟨j, fun d hd => ?_, ?_⟩
    · have := hj d hd
      exact congrArg (fun n : ℕ => (n : ℤ)) this
    · exact Int.ofNat_lt.mpr hjlt
  · have : a = b := MonomialOrder.lex.toSyn.injective heq
    rw [this]

theorem D_mul {f g : MvPolynomial (Fin n) k} (hf : f ≠ 0) (hg : g ≠ 0) :
    D n k (f * g) = D n k f + D n k g := by
  unfold D
  rw [MonomialOrder.degree_mul hf hg]
  apply congrArg toLex
  funext i
  simp

theorem D_add_le {f g : MvPolynomial (Fin n) k} :
    D n k (f + g) ≤ max (D n k f) (D n k g) := by
  have h := MonomialOrder.degree_add_le (m := MonomialOrder.lex) (f := f) (g := g)
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (cast_mono n _ _ h)
  · exact le_max_of_le_right (cast_mono n _ _ h)

/-- The lexicographic leading-exponent valuation on the polynomial ring. -/
noncomputable def lexVal : Valuation (MvPolynomial (Fin n) k) (Γ n) where
  toFun f := if f = 0 then 0 else ((Multiplicative.ofAdd (D n k f) : Multiplicative _) : Γ n)
  map_zero' := by simp
  map_one' := by
    simp only [one_ne_zero, ite_false]
    have : D n k (1 : MvPolynomial (Fin n) k) = 0 := by
      unfold D; rw [MonomialOrder.degree_one]; rfl
    rw [this]; rfl
  map_mul' f g := by
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    simp only [hf, hg, mul_ne_zero hf hg, ite_false]
    rw [D_mul n k hf hg, ofAdd_add, WithZero.coe_mul]
  map_add_le_max' f g := by
    by_cases hfg : f + g = 0
    · simp [hfg]
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    simp only [hfg, hf, hg, ite_false]
    rcases le_max_iff.mp (D_add_le n k (f := f) (g := g)) with h | h
    · exact le_max_of_le_left (WithZero.coe_le_coe.mpr h)
    · exact le_max_of_le_right (WithZero.coe_le_coe.mpr h)

theorem lexVal_apply {f : MvPolynomial (Fin n) k} (hf : f ≠ 0) :
    lexVal n k f = ((Multiplicative.ofAdd (D n k f) : Multiplicative _) : Γ n) := by
  simp [lexVal, hf]

theorem lexVal_ne_zero {f : MvPolynomial (Fin n) k} (hf : f ≠ 0) : lexVal n k f ≠ 0 := by
  rw [lexVal_apply n k hf]; exact WithZero.coe_ne_zero

theorem lexVal_C {c : k} (hc : c ≠ 0) : lexVal n k (C c) = 1 := by
  have hC : (C c : MvPolynomial (Fin n) k) ≠ 0 := by simpa using hc
  rw [lexVal_apply n k hC]
  have : D n k (C c) = 0 := by unfold D; rw [MonomialOrder.degree_C]; rfl
  rw [this]; rfl

theorem lexVal_X (j : Fin n) :
    lexVal n k (X j) = ((Multiplicative.ofAdd (toLex (Pi.single j (1 : ℤ) : Fin n → ℤ)) :
      Multiplicative (Lex (Fin n → ℤ))) : Γ n) := by
  rw [lexVal_apply n k (X_ne_zero j)]
  congr 2
  unfold D
  rw [MonomialOrder.degree_X]
  apply congrArg toLex
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- The rational function field `k(A_0, …, A_{n-1})`. -/
abbrev RatField := FractionRing (MvPolynomial (Fin n) k)

theorem nonZeroDivisors_le_supp :
    nonZeroDivisors (MvPolynomial (Fin n) k) ≤ (lexVal n k).supp.primeCompl := by
  intro f hf
  show f ∉ (lexVal n k).supp
  rw [Valuation.mem_supp_iff]
  exact lexVal_ne_zero n k (nonZeroDivisors.ne_zero hf)

/-- The valuation on the rational function field. -/
noncomputable def val : Valuation (RatField n k) (Γ n) :=
  (lexVal n k).extendToLocalization (nonZeroDivisors_le_supp n k) (RatField n k)

theorem val_algebraMap (f : MvPolynomial (Fin n) k) :
    val n k (algebraMap _ (RatField n k) f) = lexVal n k f :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ f

/-- The variable `A_j` as an element of the field. -/
noncomputable def gen (j : Fin n) : RatField n k :=
  algebraMap (MvPolynomial (Fin n) k) (RatField n k) (X j)

/-- A constant as an element of the field. -/
noncomputable def const (c : k) : RatField n k :=
  algebraMap (MvPolynomial (Fin n) k) (RatField n k) (C c)

theorem gen_ne_zero (j : Fin n) : gen n k j ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero j)

theorem val_const_sub {c c' : k} (h : c ≠ c') : val n k (const n k c - const n k c') = 1 := by
  rw [const, const, ← map_sub, ← map_sub, val_algebraMap]
  exact lexVal_C n k (sub_ne_zero.mpr h)

/-- The values of the variables are independent modulo squares of the value group. -/
theorem val_sq_eq_prod (m : Fin n → ℤ) (c : RatField n k) (hc0 : c ≠ 0)
    (hsq : val n k c ^ 2 = ∏ i, val n k (gen n k i) ^ m i) : ∀ i, Even (m i) := by
  have hvc : val n k c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hvc
  simp only [gen, val_algebraMap, lexVal_X] at hsq
  rw [← hg] at hsq
  have hsq' : g ^ 2 = ∏ x : Fin n, (Multiplicative.ofAdd (toLex (Pi.single x (1 : ℤ) : Fin n → ℤ)) :
      Multiplicative (Lex (Fin n → ℤ))) ^ m x := by
    apply WithZero.coe_inj.mp
    rw [show ((∏ x : Fin n, (Multiplicative.ofAdd (toLex (Pi.single x (1 : ℤ) : Fin n → ℤ)) :
      Multiplicative (Lex (Fin n → ℤ))) ^ m x : Multiplicative (Lex (Fin n → ℤ))) : Γ n) =
      ∏ x : Fin n, (((Multiplicative.ofAdd (toLex (Pi.single x (1 : ℤ) : Fin n → ℤ)) :
      Multiplicative (Lex (Fin n → ℤ))) ^ m x : Multiplicative (Lex (Fin n → ℤ))) : Γ n)
      from map_prod WithZero.coeMonoidHom _ _]
    exact_mod_cast hsq
  intro j
  let ev : Lex (Fin n → ℤ) →+ ℤ :=
    { toFun := fun x => ofLex x j, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hev : ∀ x : Fin n, ev (toLex (Pi.single x (1 : ℤ) : Fin n → ℤ)) = if x = j then 1 else 0 := by
    intro x
    show (Pi.single x (1 : ℤ) : Fin n → ℤ) j = _
    by_cases hxj : x = j
    · subst hxj; simp
    · simp [hxj, Ne.symm hxj]
  have := congrArg (fun x : Multiplicative (Lex (Fin n → ℤ)) => ev (Multiplicative.toAdd x)) hsq'
  simp only [toAdd_pow, toAdd_prod, toAdd_zpow, toAdd_ofAdd, map_nsmul, map_sum, map_zsmul,
    hev, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at this
  exact ⟨ev (Multiplicative.toAdd g), by rw [← this, two_nsmul]⟩

#print axioms val_sq_eq_prod
#print axioms val_const_sub

end CandidateLexValuation
