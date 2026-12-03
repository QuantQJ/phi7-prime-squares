import CandidateIndexSixteenExtension

/-! The rank-five valuation on the generic alpha field.

`lexVal k` is the valuation on `k[A_0, …, A_4]` sending a nonzero polynomial to its
lexicographic leading exponent, with values in `ℤ^5` ordered lexicographically. It is
trivial on constants and sends `A_i` to the `i`-th basis vector. -/
namespace CandidateGenericValuation

open MvPolynomial
open scoped Classical

/-- The value group with zero: `ℤ^5`, lexicographically ordered, written multiplicatively. -/
abbrev Γ := WithZero (Multiplicative (Lex (Fin 5 → ℤ)))

variable (k : Type*) [Field k]

/-- Lexicographic leading exponent, as an element of `ℤ^5`. -/
noncomputable def D (f : MvPolynomial (Fin 5) k) : Lex (Fin 5 → ℤ) :=
  toLex fun i => ((MonomialOrder.lex.degree f) i : ℤ)

theorem cast_mono (a b : Fin 5 →₀ ℕ)
    (h : MonomialOrder.lex.toSyn a ≤ MonomialOrder.lex.toSyn b) :
    (toLex (fun i => ((a i : ℕ) : ℤ)) : Lex (Fin 5 → ℤ)) ≤ toLex fun i => ((b i : ℕ) : ℤ) := by
  rcases h.lt_or_eq with hlt | heq
  · obtain ⟨j, hj, hjlt⟩ := Finsupp.Lex.lt_iff.mp hlt
    refine le_of_lt ?_
    refine ⟨j, fun d hd => ?_, ?_⟩
    · have := hj d hd
      exact congrArg (fun n : ℕ => (n : ℤ)) this
    · exact Int.ofNat_lt.mpr hjlt
  · have : a = b := MonomialOrder.lex.toSyn.injective heq
    rw [this]

theorem D_mul {f g : MvPolynomial (Fin 5) k} (hf : f ≠ 0) (hg : g ≠ 0) :
    D k (f * g) = D k f + D k g := by
  unfold D
  rw [MonomialOrder.degree_mul hf hg]
  apply congrArg toLex
  funext i
  simp

theorem D_add_le {f g : MvPolynomial (Fin 5) k} :
    D k (f + g) ≤ max (D k f) (D k g) := by
  have h := MonomialOrder.degree_add_le (m := MonomialOrder.lex) (f := f) (g := g)
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (cast_mono _ _ h)
  · exact le_max_of_le_right (cast_mono _ _ h)

/-- The lexicographic leading-exponent valuation on the polynomial ring. -/
noncomputable def lexVal : Valuation (MvPolynomial (Fin 5) k) Γ where
  toFun f := if f = 0 then 0 else ((Multiplicative.ofAdd (D k f) : Multiplicative _) : Γ)
  map_zero' := by simp
  map_one' := by
    simp only [one_ne_zero, ite_false]
    have : D k (1 : MvPolynomial (Fin 5) k) = 0 := by
      unfold D; rw [MonomialOrder.degree_one]; rfl
    rw [this]; rfl
  map_mul' f g := by
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    simp only [hf, hg, mul_ne_zero hf hg, ite_false]
    rw [D_mul k hf hg, ofAdd_add, WithZero.coe_mul]
  map_add_le_max' f g := by
    by_cases hfg : f + g = 0
    · simp [hfg]
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    simp only [hfg, hf, hg, ite_false]
    rcases le_max_iff.mp (D_add_le k (f := f) (g := g)) with h | h
    · exact le_max_of_le_left (WithZero.coe_le_coe.mpr h)
    · exact le_max_of_le_right (WithZero.coe_le_coe.mpr h)

theorem lexVal_apply {f : MvPolynomial (Fin 5) k} (hf : f ≠ 0) :
    lexVal k f = ((Multiplicative.ofAdd (D k f) : Multiplicative _) : Γ) := by
  simp [lexVal, hf]

theorem lexVal_ne_zero {f : MvPolynomial (Fin 5) k} (hf : f ≠ 0) : lexVal k f ≠ 0 := by
  rw [lexVal_apply k hf]; exact WithZero.coe_ne_zero

theorem lexVal_C {c : k} (hc : c ≠ 0) : lexVal k (C c) = 1 := by
  have hC : (C c : MvPolynomial (Fin 5) k) ≠ 0 := by simpa using hc
  rw [lexVal_apply k hC]
  have : D k (C c) = 0 := by unfold D; rw [MonomialOrder.degree_C]; rfl
  rw [this]; rfl

theorem lexVal_X (j : Fin 5) :
    lexVal k (X j) = ((Multiplicative.ofAdd (toLex (Pi.single j (1 : ℤ) : Fin 5 → ℤ)) :
      Multiplicative (Lex (Fin 5 → ℤ))) : Γ) := by
  rw [lexVal_apply k (X_ne_zero j)]
  congr 2
  unfold D
  rw [MonomialOrder.degree_X]
  apply congrArg toLex
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- The generic alpha field `k(A_0, …, A_4)`. -/
abbrev GenericField := FractionRing (MvPolynomial (Fin 5) k)

theorem nonZeroDivisors_le_supp :
    nonZeroDivisors (MvPolynomial (Fin 5) k) ≤ (lexVal k).supp.primeCompl := by
  intro f hf
  show f ∉ (lexVal k).supp
  rw [Valuation.mem_supp_iff]
  exact lexVal_ne_zero k (nonZeroDivisors.ne_zero hf)

/-- The rank-five valuation on the generic alpha field. -/
noncomputable def genericVal : Valuation (GenericField k) Γ :=
  (lexVal k).extendToLocalization (nonZeroDivisors_le_supp k) (GenericField k)

theorem genericVal_algebraMap (f : MvPolynomial (Fin 5) k) :
    genericVal k (algebraMap _ (GenericField k) f) = lexVal k f :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ f

/-- The six generic coefficients `A_0, …, A_4, 1`. -/
noncomputable def Agen : Fin 6 → GenericField k :=
  Fin.snoc (fun j : Fin 5 => algebraMap (MvPolynomial (Fin 5) k) (GenericField k) (X j)) 1

theorem Agen_ne_zero (i : Fin 6) : Agen k i ≠ 0 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Agen, Fin.snoc_last]; exact one_ne_zero
  · simp only [Agen, Fin.snoc_castSucc]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero j)

/-- Affine independence modulo squares of the values of the generic coefficients. -/
theorem genericVal_independent (m : Fin 6 → ℤ) (hm : ∑ i, m i = 0)
    (hc : ∃ c : GenericField k, c ≠ 0 ∧
      genericVal k c ^ 2 = ∏ i, genericVal k (Agen k i) ^ m i) :
    ∀ i, Even (m i) := by
  obtain ⟨c, hc0, hsq⟩ := hc
  have hvc : genericVal k c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hvc
  rw [Fin.prod_univ_castSucc] at hsq
  simp only [Agen, Fin.snoc_castSucc, Fin.snoc_last, map_one, one_zpow, mul_one,
    genericVal_algebraMap, lexVal_X] at hsq
  rw [← hg] at hsq
  have hsq' : g ^ 2 = ∏ x : Fin 5, (Multiplicative.ofAdd (toLex (Pi.single x (1 : ℤ) : Fin 5 → ℤ)) :
      Multiplicative (Lex (Fin 5 → ℤ))) ^ m x.castSucc := by
    apply WithZero.coe_inj.mp
    rw [show ((∏ x : Fin 5, (Multiplicative.ofAdd (toLex (Pi.single x (1 : ℤ) : Fin 5 → ℤ)) :
      Multiplicative (Lex (Fin 5 → ℤ))) ^ m x.castSucc : Multiplicative (Lex (Fin 5 → ℤ))) : Γ) =
      ∏ x : Fin 5, (((Multiplicative.ofAdd (toLex (Pi.single x (1 : ℤ) : Fin 5 → ℤ)) :
      Multiplicative (Lex (Fin 5 → ℤ))) ^ m x.castSucc : Multiplicative (Lex (Fin 5 → ℤ))) : Γ)
      from map_prod WithZero.coeMonoidHom _ _]
    exact_mod_cast hsq
  have key : ∀ j : Fin 5, m j.castSucc = 2 * (ofLex (Multiplicative.toAdd g)) j := by
    intro j
    let ev : Lex (Fin 5 → ℤ) →+ ℤ :=
      { toFun := fun x => ofLex x j, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hev : ∀ x : Fin 5, ev (toLex (Pi.single x (1 : ℤ) : Fin 5 → ℤ)) = if x = j then 1 else 0 := by
      intro x
      show (Pi.single x (1 : ℤ) : Fin 5 → ℤ) j = _
      by_cases hxj : x = j
      · subst hxj; simp
      · simp [hxj, Ne.symm hxj]
    have := congrArg (fun x : Multiplicative (Lex (Fin 5 → ℤ)) => ev (Multiplicative.toAdd x)) hsq'
    simp only [toAdd_pow, toAdd_prod, toAdd_zpow, toAdd_ofAdd, map_nsmul, map_sum, map_zsmul,
      hev, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    have hev' : ev (Multiplicative.toAdd g) = (ofLex (Multiplicative.toAdd g)) j := rfl
    rw [← hev', ← this, two_nsmul]
    ring
  rw [Fin.sum_univ_castSucc] at hm
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · refine ⟨-∑ j : Fin 5, (ofLex (Multiplicative.toAdd g)) j, ?_⟩
    have : ∑ j : Fin 5, m j.castSucc = 2 * ∑ j : Fin 5, (ofLex (Multiplicative.toAdd g)) j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => key j
    linarith
  · exact ⟨(ofLex (Multiplicative.toAdd g)) j, by rw [key j]; ring⟩

/-- **Generic degree bound.** Every finite extension of the generic alpha field over which
the generic curve `A_i * b_i ^ 2 = s + t * r_i` has a point has degree at least 16. -/
theorem sixteen_le_finrank_generic (r : Fin 6 → k) (hr : Function.Injective r)
    {E : Type*} [Field E] [Algebra (GenericField k) E] [FiniteDimensional (GenericField k) E]
    (b : Fin 6 → E) (s t : E) (hst : s ≠ 0 ∨ t ≠ 0)
    (h : ∀ i, algebraMap (GenericField k) E (Agen k i) * b i ^ 2 =
      s + t * algebraMap (GenericField k) E
        (algebraMap (MvPolynomial (Fin 5) k) (GenericField k) (C (r i)))) :
    16 ≤ Module.finrank (GenericField k) E := by
  refine CandidateIndexSixteenExtension.sixteen_le_finrank_of_valuation (genericVal k)
    (fun i => algebraMap (MvPolynomial (Fin 5) k) (GenericField k) (C (r i))) (Agen k) b s t ?_ hst h (Agen_ne_zero k)
    (genericVal_independent k)
  intro i j hij
  rw [← map_sub, ← map_sub, genericVal_algebraMap]
  exact lexVal_C k (sub_ne_zero.mpr (hr.ne hij))

#print axioms genericVal_independent
#print axioms sixteen_le_finrank_generic

end CandidateGenericValuation
