import CandidateIndexSixteenDegree

/-! Extending the valuation, and the degree bound in terms of a valuation on the base field.

* `exists_valuationSubring_extension`: a valuation on a field extends to any extension
  field (Chevalley), in the form of a valuation subring with the same integers below.
* `sixteen_le_finrank_of_valuation`: if the base field `L` carries a valuation for which
  the `r i - r j` are units and the values of the `A i` are affinely independent modulo
  squares, then every finite extension of `L` containing a point
  `A i * b i ^ 2 = s + t * r i` has degree at least 16. -/
namespace CandidateIndexSixteenExtension

variable {L E Γ : Type*} [Field L] [Field E] [Algebra L E] [LinearOrderedCommGroupWithZero Γ]

theorem exists_valuationSubring_extension (vL : Valuation L Γ) :
    ∃ B : ValuationSubring E, ∀ x : L, B.valuation (algebraMap L E x) ≤ 1 ↔ vL x ≤ 1 := by
  let O := vL.valuationSubring
  let f : O →+* E := (algebraMap L E).comp O.subtype
  let A : LocalSubring E := LocalSubring.range f
  obtain ⟨B, hle, hloc⟩ := A.exists_le_valuationSubring
  refine ⟨B, fun x => ?_⟩
  rw [ValuationSubring.valuation_le_one_iff]
  constructor
  · intro hxB
    by_contra hx
    have hx1 : 1 < vL x := not_le.mp hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx1
    have hinv : x⁻¹ ∈ O := by
      rw [Valuation.mem_valuationSubring_iff, map_inv₀]
      exact inv_le_one_of_one_le₀ hx1.le
    let y : A.toSubring := ⟨f ⟨x⁻¹, hinv⟩, ⟨_, rfl⟩⟩
    have hyunit : IsUnit (Subring.inclusion hle y) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap L E x, hxB⟩, ?_⟩
      apply Subtype.ext
      simp [y, f, hx0]
    have hy : IsUnit y := hloc.map_nonunit y hyunit
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp hy
    obtain ⟨o, ho⟩ : ∃ o : O, f o = z := z.2
    have h1 : algebraMap L E (x⁻¹ * o) = 1 := by
      have := congrArg Subtype.val hz
      simpa [y, f, ← ho] using this
    have h2 : x⁻¹ * (o : L) = 1 := (algebraMap L E).injective (by simpa using h1)
    have hxo : x = o := by
      field_simp at h2
      exact h2.symm
    exact hx (hxo ▸ o.2)
  · intro hx
    exact hle ⟨⟨x, hx⟩, rfl⟩

/-- Degree bound from a valuation on the base field. -/
theorem sixteen_le_finrank_of_valuation [FiniteDimensional L E] (vL : Valuation L Γ)
    (r A : Fin 6 → L) (b : Fin 6 → E) (s t : E)
    (hr : ∀ i j, i ≠ j → vL (r i - r j) = 1) (hst : s ≠ 0 ∨ t ≠ 0)
    (h : ∀ i, algebraMap L E (A i) * b i ^ 2 = s + t * algebraMap L E (r i))
    (hA : ∀ i, A i ≠ 0)
    (hind : ∀ m : Fin 6 → ℤ, ∑ i, m i = 0 →
      (∃ c : L, c ≠ 0 ∧ vL c ^ 2 = ∏ i, vL (A i) ^ m i) → ∀ i, Even (m i)) :
    16 ≤ Module.finrank L E := by
  obtain ⟨B, hB⟩ := exists_valuationSubring_extension (E := E) vL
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
  refine CandidateIndexSixteenDegree.sixteen_le_finrank B.valuation r A b s t ?_ hst h hA ?_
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

#print axioms exists_valuationSubring_extension
#print axioms sixteen_le_finrank_of_valuation

end CandidateIndexSixteenExtension
