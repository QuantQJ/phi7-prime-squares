import CandidateIndexSixteenExtension
import CandidateLexValuation

/-! The two-hyperplane statement for the generic curve.

At a point `b` of the curve `A i * b i ^ 2 = s + t * r i`, the values of the `b i`,
`i ≠ i₀`, lie in distinct cosets of the values of the base field. Hence a linear relation
`∑ c i * b i = 0` over the base field must involve `b i₀`, and two linearly independent
relations cannot hold at the same point.

* `exists_index_no_relation`: the statement for a valuation on the extension field.
* `no_two_relations_of_valuation`: the same from a valuation on the base field.
* `generic_no_common_point`: over `k(A_0, …, A_5)`, no point of the generic curve in any
  extension field lies on two independent hyperplanes defined over `k(A_0, …, A_5)`. -/
namespace CandidateTwoHyperplanes

open Finset

variable {L E Γ₀ : Type*} [Field L] [Field E] [Algebra L E]
  [LinearOrderedCommGroupWithZero Γ₀]

theorem exists_index_no_relation (v : Valuation E Γ₀) (r A : Fin 6 → L) (b : Fin 6 → E)
    (s t : E)
    (hr : ∀ i j, i ≠ j → v (algebraMap L E (r i) - algebraMap L E (r j)) = 1)
    (hst : s ≠ 0 ∨ t ≠ 0)
    (h : ∀ i, algebraMap L E (A i) * b i ^ 2 = s + t * algebraMap L E (r i))
    (hA : ∀ i, A i ≠ 0)
    (hind : ∀ m : Fin 6 → ℤ, ∑ i, m i = 0 →
      (∃ c : L, c ≠ 0 ∧ v (algebraMap L E c) ^ 2 = ∏ i, v (algebraMap L E (A i)) ^ m i) →
      ∀ i, Even (m i)) :
    ∃ i₀ : Fin 6, ∀ c : Fin 6 → L, c i₀ = 0 →
      ∑ i, algebraMap L E (c i) * b i = 0 → c = 0 := by
  classical
  obtain ⟨i₀, C, hC, hC'⟩ := CandidateIndexSixteenValuation.exists_common_value v
    (fun i => algebraMap L E (r i)) (fun i => algebraMap L E (A i)) b s t hr hst h 0
  refine ⟨i₀, fun c hci₀ hsum => ?_⟩
  by_contra hc
  have hvA : ∀ i, v (algebraMap L E (A i)) ≠ 0 := fun i => by simpa using hA i
  have hb : ∀ i, i ≠ i₀ → b i ≠ 0 := by
    intro i hi hb
    have := hC' i hi
    rw [hb] at this
    simp at this
    exact hC this.symm
  set S := (univ : Finset (Fin 6)).filter fun i => c i ≠ 0 with hS
  have hsum' : ∑ i ∈ S, algebraMap L E (c i) * b i = 0 := by
    rw [← hsum, hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : c j = 0 <;> simp [hj]
  have hne : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hmem : ∀ i ∈ S, c i ≠ 0 ∧ i ≠ i₀ := by
    intro i hi
    have hci := (Finset.mem_filter.mp hi).2
    exact ⟨hci, fun hii => hci (hii ▸ hci₀)⟩
  obtain ⟨j, hj, hval⟩ := CandidateIndexSixteenDegree.exists_map_sum_eq v
    (fun i => algebraMap L E (c i) * b i) S hne (by
      intro i hi j hj hij hv
      obtain ⟨hci, hii⟩ := hmem i hi
      obtain ⟨hcj, hji⟩ := hmem j hj
      have hvci : v (algebraMap L E (c i)) ≠ 0 := by simpa using hci
      have hvcj : v (algebraMap L E (c j)) ≠ 0 := by simpa using hcj
      have h1 := hC' i hii
      have h2 := hC' j hji
      simp only [map_mul] at hv
      let m : Fin 6 → ℤ := fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)
      have hm : ∑ k, m k = 0 := by simp [m, Finset.sum_sub_distrib]
      have hprod : ∏ k, v (algebraMap L E (A k)) ^ m k =
          v (algebraMap L E (A i)) / v (algebraMap L E (A j)) := by
        have : ∀ k, v (algebraMap L E (A k)) ^ m k =
            (if k = i then v (algebraMap L E (A k)) else 1) /
              (if k = j then v (algebraMap L E (A k)) else 1) := by
          intro k
          simp only [m]
          rw [zpow_sub₀ (hvA k)]
          by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj]
        simp only [this, Finset.prod_div_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
      have hvbi : v (b i) ≠ 0 := by simpa using hb i hii
      have heven := hind m hm ⟨c i / c j, div_ne_zero hci hcj, by
        rw [hprod, map_div₀, map_div₀, div_pow, div_eq_div_iff (pow_ne_zero _ hvcj) (hvA j)]
        have e2 : v (algebraMap L E (A i)) * v (b i) ^ 2 =
            v (algebraMap L E (A j)) * v (b j) ^ 2 := h1.trans h2.symm
        apply mul_right_cancel₀ (pow_ne_zero 2 hvbi)
        calc v (algebraMap L E (c i)) ^ 2 * v (algebraMap L E (A j)) * v (b i) ^ 2
            = (v (algebraMap L E (c i)) * v (b i)) ^ 2 * v (algebraMap L E (A j)) := by
              rw [mul_pow]; ac_rfl
          _ = (v (algebraMap L E (c j)) * v (b j)) ^ 2 * v (algebraMap L E (A j)) := by rw [hv]
          _ = v (algebraMap L E (c j)) ^ 2 * (v (algebraMap L E (A j)) * v (b j) ^ 2) := by
              rw [mul_pow]; ac_rfl
          _ = v (algebraMap L E (c j)) ^ 2 * (v (algebraMap L E (A i)) * v (b i) ^ 2) := by
              rw [e2]
          _ = v (algebraMap L E (A i)) * v (algebraMap L E (c j)) ^ 2 * v (b i) ^ 2 := by
              ac_rfl⟩
      have := heven i
      simp [m, hij] at this)
  rw [hsum', map_zero] at hval
  obtain ⟨hcj, hji⟩ := hmem j hj
  have : algebraMap L E (c j) * b j ≠ 0 :=
    mul_ne_zero (by simpa using hcj) (hb j hji)
  exact this ((Valuation.zero_iff v).mp hval.symm)

/-- Two linearly independent relations cannot hold at one point (valuation on `E`). -/
theorem no_two_relations (v : Valuation E Γ₀) (r A : Fin 6 → L) (b : Fin 6 → E)
    (s t : E)
    (hr : ∀ i j, i ≠ j → v (algebraMap L E (r i) - algebraMap L E (r j)) = 1)
    (hst : s ≠ 0 ∨ t ≠ 0)
    (h : ∀ i, algebraMap L E (A i) * b i ^ 2 = s + t * algebraMap L E (r i))
    (hA : ∀ i, A i ≠ 0)
    (hind : ∀ m : Fin 6 → ℤ, ∑ i, m i = 0 →
      (∃ c : L, c ≠ 0 ∧ v (algebraMap L E c) ^ 2 = ∏ i, v (algebraMap L E (A i)) ^ m i) →
      ∀ i, Even (m i))
    (c d : Fin 6 → L) (hcd : ∀ x y : L, x • c + y • d = 0 → x = 0 ∧ y = 0)
    (hc : ∑ i, algebraMap L E (c i) * b i = 0)
    (hd : ∑ i, algebraMap L E (d i) * b i = 0) : False := by
  obtain ⟨i₀, hi₀⟩ := exists_index_no_relation v r A b s t hr hst h hA hind
  have he : d i₀ • c + (-c i₀) • d = 0 := by
    apply hi₀
    · simp [mul_comm]
    · have : ∑ i, algebraMap L E ((d i₀ • c + (-c i₀) • d) i) * b i =
          algebraMap L E (d i₀) * ∑ i, algebraMap L E (c i) * b i +
            algebraMap L E (-c i₀) * ∑ i, algebraMap L E (d i) * b i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
        ring
      rw [this, hc, hd]; simp
  obtain ⟨h1, h2⟩ := hcd _ _ he
  have hc0 : c = 0 := hi₀ c (by simpa using h2) hc
  have := hcd 1 0 (by simp [hc0])
  exact one_ne_zero this.1

/-- Two linearly independent relations cannot hold at one point (valuation on `L`). -/
theorem no_two_relations_of_valuation (vL : Valuation L Γ₀)
    (r A : Fin 6 → L) (b : Fin 6 → E) (s t : E)
    (hr : ∀ i j, i ≠ j → vL (r i - r j) = 1) (hst : s ≠ 0 ∨ t ≠ 0)
    (h : ∀ i, algebraMap L E (A i) * b i ^ 2 = s + t * algebraMap L E (r i))
    (hA : ∀ i, A i ≠ 0)
    (hind : ∀ m : Fin 6 → ℤ, ∑ i, m i = 0 →
      (∃ c : L, c ≠ 0 ∧ vL c ^ 2 = ∏ i, vL (A i) ^ m i) → ∀ i, Even (m i))
    (c d : Fin 6 → L) (hcd : ∀ x y : L, x • c + y • d = 0 → x = 0 ∧ y = 0)
    (hc : ∑ i, algebraMap L E (c i) * b i = 0)
    (hd : ∑ i, algebraMap L E (d i) * b i = 0) : False := by
  obtain ⟨B, hB⟩ := CandidateIndexSixteenExtension.exists_valuationSubring_extension (E := E) vL
  have key : ∀ x : L, x ≠ 0 → (B.valuation (algebraMap L E x) = 1 ↔ vL x = 1) := by
    intro x hx
    have h1 := hB x
    have h2 := hB x⁻¹
    rw [map_inv₀, map_inv₀, map_inv₀] at h2
    have hw0 : B.valuation (algebraMap L E x) ≠ 0 := by simpa using hx
    have hv0 : vL x ≠ 0 := by simpa using hx
    rw [inv_le_one₀ (zero_lt_iff.mpr hw0), inv_le_one₀ (zero_lt_iff.mpr hv0)] at h2
    constructor
    · intro hw; exact le_antisymm (h1.mp hw.le) (h2.mp hw.ge)
    · intro hv; exact le_antisymm (h1.mpr hv.le) (h2.mpr hv.ge)
  refine no_two_relations B.valuation r A b s t ?_ hst h hA ?_ c d hcd hc hd
  · intro i j hij
    have hne : r i - r j ≠ 0 := by
      intro h0
      have := hr i j hij
      rw [h0] at this
      simp at this
    rw [← map_sub]
    exact (key _ hne).mpr (hr i j hij)
  · rintro m hm ⟨c, hc, hw⟩
    refine hind m hm ⟨c, hc, ?_⟩
    have hP : ∏ i, A i ^ m i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hA i)
    have hz : c ^ 2 / ∏ i, A i ^ m i ≠ 0 := div_ne_zero (pow_ne_zero _ hc) hP
    have hwz : B.valuation (algebraMap L E (c ^ 2 / ∏ i, A i ^ m i)) = 1 := by
      rw [map_div₀, map_div₀, map_pow, map_pow, hw, map_prod, map_prod]
      simp only [map_zpow₀]
      refine div_self ?_
      refine Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ ?_
      simpa using hA i
    have hvz := (key _ hz).mp hwz
    rw [map_div₀, map_pow, map_prod] at hvz
    simp only [map_zpow₀] at hvz
    have hP' : ∏ i, vL (A i) ^ m i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (by simpa using hA i)
    exact (div_eq_one_iff_eq hP').mp hvz

section Generic

open CandidateLexValuation

variable (k : Type*) [Field k]

/-- **Two-hyperplane statement.** Let `F = k(A_0, …, A_5)` and let `r_0, …, r_5 ∈ k` be
distinct. In any extension field of `F`, a nonzero solution `b` of
`A_i * b_i ^ 2 = s + t * r_i` satisfies no two linearly independent linear relations with
coefficients in `F`. -/
theorem generic_no_common_point (r : Fin 6 → k) (hr : Function.Injective r)
    {E : Type*} [Field E] [Algebra (RatField 6 k) E]
    (b : Fin 6 → E) (hb : b ≠ 0) (s t : E)
    (h : ∀ i, algebraMap (RatField 6 k) E (gen 6 k i) * b i ^ 2 =
      s + t * algebraMap (RatField 6 k) E (const 6 k (r i)))
    (c d : Fin 6 → RatField 6 k)
    (hcd : ∀ x y : RatField 6 k, x • c + y • d = 0 → x = 0 ∧ y = 0)
    (hc : ∑ i, algebraMap (RatField 6 k) E (c i) * b i = 0)
    (hd : ∑ i, algebraMap (RatField 6 k) E (d i) * b i = 0) : False := by
  have hst : s ≠ 0 ∨ t ≠ 0 := by
    by_contra hst
    push Not at hst
    apply hb
    funext i
    have := h i
    rw [hst.1, hst.2] at this
    simp only [zero_mul, add_zero, mul_eq_zero, pow_eq_zero_iff (two_ne_zero)] at this
    rcases this with h0 | h0
    · exact absurd h0 (by simpa using gen_ne_zero 6 k i)
    · exact h0
  exact no_two_relations_of_valuation (val 6 k) (fun i => const 6 k (r i)) (gen 6 k) b s t
    (fun i j hij => val_const_sub 6 k (hr.ne hij)) hst h (gen_ne_zero 6 k)
    (fun m _ ⟨c, hc0, hsq⟩ => val_sq_eq_prod 6 k m c hc0 hsq) c d hcd hc hd

end Generic

#print axioms exists_index_no_relation
#print axioms generic_no_common_point

end CandidateTwoHyperplanes
