import Mathlib

/-! Valuation core of the index-16 argument (Proposition "index" of the manuscript).

For six elements `A i` of a valued field and a point `A i * b i ^ 2 = s + t * r i`
of the generic curve, where the differences of the `r i` are valuation units:

* `exists_common_value`: all but at most one of the six products
  `v (A i) * v (b i) ^ 2` share one nonzero value;
* `sixteen_dvd_index`: if the values `u i` of the `A i` lie in a subgroup `S` of the
  value group and are affinely independent modulo squares of `S`, then `16 ∣ S.index`.

This is the lower-bound step `16 ∣ [Γ_E : Γ_L]`. The identification of the field degree
with the value-group index for iterated Laurent series, the passage to closed points and
the two-hyperplane corollary are not formalized here. -/
namespace CandidateIndexSixteenValuation

open Finset

section Valuation

variable {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)

/-- If the `r i` differ pairwise by valuation units, then for every `x` all but at most
one of the `r i - x` have one common nonzero valuation. -/
theorem exists_common_shift {ι : Type*} (r : ι → E)
    (hr : ∀ i j, i ≠ j → v (r i - r j) = 1) (x : E) (i₁ : ι) :
    ∃ i₀ : ι, ∃ c : Γ₀, c ≠ 0 ∧ ∀ i, i ≠ i₀ → v (r i - x) = c := by
  by_cases hall : ∀ i, v (r i - x) = 1
  · exact ⟨i₁, 1, one_ne_zero, fun i _ => hall i⟩
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    refine ⟨i₀, max (v (r i₀ - x)) 1, (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne', ?_⟩
    intro i hi
    have hsplit : r i - x = (r i₀ - x) + (r i - r i₀) := by ring
    have hne : v (r i₀ - x) ≠ v (r i - r i₀) := by rw [hr i i₀ hi]; exact hi₀
    rw [hsplit, Valuation.map_add_of_distinct_val v hne, hr i i₀ hi]

/-- At a point of the curve, all but at most one of the six values
`v (A i) * v (b i) ^ 2` coincide and are nonzero. -/
theorem exists_common_value {ι : Type*} (r A b : ι → E) (s t : E)
    (hr : ∀ i j, i ≠ j → v (r i - r j) = 1) (hst : s ≠ 0 ∨ t ≠ 0)
    (h : ∀ i, A i * b i ^ 2 = s + t * r i) (i₁ : ι) :
    ∃ i₀ : ι, ∃ c : Γ₀, c ≠ 0 ∧ ∀ i, i ≠ i₀ → v (A i) * v (b i) ^ 2 = c := by
  by_cases ht : t = 0
  · have hs : s ≠ 0 := by
      rcases hst with hs | ht'
      · exact hs
      · exact absurd ht ht'
    refine ⟨i₁, v s, (Valuation.ne_zero_iff v).mpr hs, fun i _ => ?_⟩
    rw [← map_pow, ← map_mul, h i, ht]; simp
  · obtain ⟨i₀, c, hc, hc'⟩ := exists_common_shift v r hr (-s / t) i₁
    refine ⟨i₀, v t * c, mul_ne_zero ((Valuation.ne_zero_iff v).mpr ht) hc, fun i hi => ?_⟩
    rw [← map_pow, ← map_mul, h i, ← hc' i hi, ← map_mul]
    congr 1
    field_simp
    ring

end Valuation

section Group

/-- In a finite commutative group, sixteen distinct elements of an exponent-two subgroup
force the order to be divisible by 16. -/
theorem sixteen_dvd_card {Q : Type*} [CommGroup Q] [Finite Q] (K : Subgroup Q)
    (hK : ∀ x ∈ K, x ^ 2 = 1) {α : Type*} [Finite α] (hα : Nat.card α = 16)
    (f : α → Q) (hf : Function.Injective f) (hfK : ∀ a, f a ∈ K) :
    16 ∣ Nat.card Q := by
  have hp : IsPGroup 2 K := by
    intro x
    refine ⟨1, ?_⟩
    have := hK x x.2
    ext
    simpa using this
  obtain ⟨n, hn⟩ := hp.exists_card_eq
  have hinj : Function.Injective (fun a => (⟨f a, hfK a⟩ : K)) := fun a a' haa =>
    hf (by simpa using congrArg Subtype.val haa)
  have hle : 16 ≤ Nat.card K := hα ▸ Nat.card_le_card_of_injective _ hinj
  have hn4 : 4 ≤ n := by
    by_contra hlt
    push Not at hlt
    have : 2 ^ n ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h16 : 16 ∣ Nat.card K := by
    rw [hn]
    exact (show 16 = 2 ^ 4 by norm_num) ▸ pow_dvd_pow 2 hn4
  exact h16.trans (Subgroup.card_subgroup_dvd_card K)

theorem card_admissible (i₀ j₀ : Fin 6) (h : j₀ ≠ i₀) :
    Nat.card {ε : Fin 6 → Fin 2 // ε i₀ = 0 ∧ ε j₀ = 0} = 16 := by
  rw [Nat.card_eq_fintype_card]
  revert i₀ j₀
  decide

theorem fin2_pow_mul {Q : Type*} [CommGroup Q] (q : Q) (hq : q ^ 2 = 1) (a b : Fin 2) :
    q ^ a.val * q ^ b.val = q ^ (a + b).val := by
  fin_cases a <;> fin_cases b <;> simp [← sq, hq]

/-- Lower bound for the value-group index. `u i` are the values of the six `A i`, `β i`
those of the `b i`, and all but one of the `u i * β i ^ 2` agree. If the `u i` lie in the
subgroup `S` and are affinely independent modulo squares of `S`, then `16 ∣ S.index`. -/
theorem sixteen_dvd_index {G : Type*} [CommGroup G] (S : Subgroup G) (u β : Fin 6 → G)
    (i₀ : Fin 6) (C : G) (hu : ∀ i, u i ∈ S) (hC : ∀ i, i ≠ i₀ → u i * β i ^ 2 = C)
    (hS : ∀ m : Fin 6 → ℤ, ∑ i, m i = 0 → (∃ a ∈ S, a ^ 2 = ∏ i, u i ^ m i) →
      ∀ i, Even (m i)) :
    16 ∣ S.index := by
  by_cases hfin : S.index = 0
  · simp [hfin]
  have : S.FiniteIndex := ⟨hfin⟩
  have : Finite (G ⧸ S) := Subgroup.finite_quotient_of_finiteIndex
  rw [Subgroup.index_eq_card]
  obtain ⟨j₀, hj⟩ := exists_ne i₀
  set g : Fin 6 → G := fun i => β i / β j₀ with hg
  have hgsq : ∀ i, i ≠ i₀ → g i ^ 2 = u j₀ / u i := by
    intro i hi
    have h1 := hC i hi
    have h2 := hC j₀ hj
    have h3 : u i * β i ^ 2 = u j₀ * β j₀ ^ 2 := h1.trans h2.symm
    simp only [hg, div_pow]
    rw [div_eq_div_iff_mul_eq_mul, mul_comm (β i ^ 2), h3]
  set q : Fin 6 → G ⧸ S := fun i => if i = i₀ then 1 else (QuotientGroup.mk (g i) : G ⧸ S) with hq
  have hqsq : ∀ i, q i ^ 2 = 1 := by
    intro i
    by_cases hi : i = i₀
    · simp [hq, hi]
    · simp only [hq, hi, ite_false]
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hgsq i hi]
      exact S.div_mem (hu _) (hu _)
  let K : Subgroup (G ⧸ S) := Subgroup.closure (Set.range q)
  have hK : ∀ x ∈ K, x ^ 2 = 1 := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hqsq i
    | one => simp
    | mul a b _ _ ha hb => rw [mul_pow, ha, hb, one_mul]
    | inv a _ ha => rw [inv_pow, ha, inv_one]
  let f : {ε : Fin 6 → Fin 2 // ε i₀ = 0 ∧ ε j₀ = 0} → G ⧸ S :=
    fun ε => ∏ i, q i ^ (ε.1 i).val
  have hfK : ∀ ε, f ε ∈ K := fun ε =>
    Subgroup.prod_mem _ fun i _ => Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _
  refine sixteen_dvd_card K hK (card_admissible i₀ j₀ hj) f ?_ hfK
  intro ε ε' hεε
  have hprod : ∏ i, q i ^ (ε.1 i + ε'.1 i).val = 1 := by
    have : f ε * f ε' = 1 := by rw [hεε, ← sq]; exact hK _ (hfK ε')
    rw [← this]
    simp only [f, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (fin2_pow_mul (q i) (hqsq i) _ _).symm
  set δ : Fin 6 → Fin 2 := fun i => ε.1 i + ε'.1 i with hδ
  have hδi₀ : δ i₀ = 0 := by simp [hδ, ε.2.1, ε'.2.1]
  have hδj₀ : δ j₀ = 0 := by simp [hδ, ε.2.2, ε'.2.2]
  have hmem : ∏ i, g i ^ (δ i).val ∈ S := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_prod, ← hprod]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = i₀
    · subst hi
      rw [show ε.1 i + ε'.1 i = 0 from hδi₀, hδi₀]
      simp
    · simp [hq, hi, hδ]
  let m : Fin 6 → ℤ := fun i => (if i = j₀ then ∑ k, ((δ k).val : ℤ) else 0) - ((δ i).val : ℤ)
  have hm0 : ∑ i, m i = 0 := by
    simp [m, Finset.sum_sub_distrib]
  have hsq : (∏ i, g i ^ (δ i).val) ^ 2 = ∏ i, u i ^ m i := by
    have h1 : (∏ i, g i ^ (δ i).val) ^ 2 = ∏ i, (u j₀ / u i) ^ (δ i).val := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = i₀
      · simp [hi, hδi₀]
      · rw [← pow_mul, mul_comm, pow_mul, hgsq i hi]
    have h2 : ∏ i, u i ^ m i =
        (∏ i, u i ^ (if i = j₀ then ∑ k, ((δ k).val : ℤ) else 0)) *
          (∏ i, (u i ^ (δ i).val)⁻¹) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [m, zpow_sub, zpow_natCast]
    have h3 : ∏ i, u i ^ (if i = j₀ then ∑ k, ((δ k).val : ℤ) else 0) =
        u j₀ ^ ∑ k, ((δ k).val : ℤ) := by
      rw [Finset.prod_eq_single j₀]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2, h3]
    simp only [div_eq_mul_inv, mul_pow, inv_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [← zpow_natCast]
    push_cast
    rfl
  have heven := hS m hm0 ⟨_, hmem, hsq⟩
  apply Subtype.ext
  funext i
  have hδzero : δ i = 0 := by
    by_cases hi : i = j₀
    · rw [hi]; exact hδj₀
    · have := heven i
      simp only [m, hi, ite_false, zero_sub, even_neg] at this
      have hlt := (δ i).isLt
      have : (δ i).val = 0 := by
        rcases this with ⟨r, hr⟩
        omega
      exact Fin.ext this
  have : ε.1 i + ε'.1 i = 0 := hδzero
  revert this
  generalize ε.1 i = a
  generalize ε'.1 i = b
  revert a b
  decide

#print axioms exists_common_shift
#print axioms exists_common_value
#print axioms sixteen_dvd_card
#print axioms sixteen_dvd_index

end Group

section Combined

variable {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)

/-- The lower bound in valuation form: a point `A i * b i ^ 2 = s + t * r i` over a valued
field whose value group contains a subgroup `S` in which the values of the `A i` are
affinely independent modulo squares forces `16 ∣ S.index`. -/
theorem sixteen_dvd_index_of_point (r A b : Fin 6 → E) (s t : E)
    (hr : ∀ i j, i ≠ j → v (r i - r j) = 1) (hst : s ≠ 0 ∨ t ≠ 0)
    (h : ∀ i, A i * b i ^ 2 = s + t * r i)
    (S : Subgroup Γ₀ˣ) (u : Fin 6 → Γ₀ˣ) (hu : ∀ i, (u i : Γ₀) = v (A i))
    (huS : ∀ i, u i ∈ S)
    (hS : ∀ m : Fin 6 → ℤ, ∑ i, m i = 0 → (∃ a ∈ S, a ^ 2 = ∏ i, u i ^ m i) →
      ∀ i, Even (m i)) :
    16 ∣ S.index := by
  obtain ⟨i₀, c, hc, hc'⟩ := exists_common_value v r A b s t hr hst h 0
  let β : Fin 6 → Γ₀ˣ := fun i => if hb : v (b i) = 0 then 1 else Units.mk0 _ hb
  refine sixteen_dvd_index S u β i₀ (Units.mk0 c hc) huS (fun i hi => ?_) hS
  have hval := hc' i hi
  have hb : v (b i) ≠ 0 := by
    intro hb
    rw [hb] at hval
    simp at hval
    exact hc hval.symm
  apply Units.ext
  simp [β, hb, hu, hval]

end Combined

section Model

/-- The hypothesis of `sixteen_dvd_index` holds in the value group `ℤ^5` of the iterated
Laurent series field, with the values `e_1, …, e_5, 0` of `A_1, …, A_5, A_6 = 1`. -/
theorem model_independent (m : Fin 6 → ℤ) (hm : ∑ i, m i = 0)
    (a : Multiplicative (Fin 5 → ℤ))
    (ha : a ^ 2 = ∏ i, (Fin.snoc (fun j : Fin 5 => Multiplicative.ofAdd (Pi.single j (1 : ℤ))) 1 :
      Fin 6 → Multiplicative (Fin 5 → ℤ)) i ^ m i) :
    ∀ i, Even (m i) := by
  rw [Fin.prod_univ_castSucc] at ha
  simp only [Fin.snoc_castSucc, Fin.snoc_last, one_zpow, mul_one] at ha
  have key : ∀ j : Fin 5, m j.castSucc = 2 * (Multiplicative.toAdd a) j := by
    intro j
    have := congrArg (fun x : Multiplicative (Fin 5 → ℤ) => (Multiplicative.toAdd x : Fin 5 → ℤ) j) ha
    simp [toAdd_prod, Finset.sum_apply, Pi.single_apply] at this
    linarith
  rw [Fin.sum_univ_castSucc] at hm
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · refine ⟨-∑ j : Fin 5, (Multiplicative.toAdd a) j, ?_⟩
    have : ∑ j : Fin 5, m j.castSucc = 2 * ∑ j : Fin 5, (Multiplicative.toAdd a) j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => key j
    linarith
  · exact ⟨(Multiplicative.toAdd a) j, by rw [key j]; ring⟩

end Model

#print axioms sixteen_dvd_index_of_point
#print axioms model_independent

end CandidateIndexSixteenValuation
