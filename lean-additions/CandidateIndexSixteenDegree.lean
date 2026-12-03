import CandidateIndexSixteenValuation

/-! From the value-group index to the field degree.

* `linearIndependent_of_distinct_cosets`: elements of a valued extension field whose
  values lie in distinct cosets of the values of the base field are linearly independent.
* `sixteen_le_finrank`: a finite extension `E / L` carrying a valuation for which the
  values of `A 1, …, A 6 ∈ L` are affinely independent modulo squares of values of `L`,
  and containing a point `A i * b i ^ 2 = s + t * r i`, has degree at least 16.

No completeness or defect hypothesis is used: only `[Γ_E : Γ_L] ≤ [E : L]` is needed. -/
namespace CandidateIndexSixteenDegree

open Finset

variable {L E Γ₀ : Type*} [Field L] [Field E] [Algebra L E]
  [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)

/-- A nonempty finite sum of nonzero terms with pairwise distinct values has the value of
one of its terms. -/
theorem exists_map_sum_eq {ι : Type*} [DecidableEq ι] (f : ι → E) (s : Finset ι)
    (hs : s.Nonempty) (hinj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v (f i) ≠ v (f j)) :
    ∃ i ∈ s, v (∑ j ∈ s, f j) = v (f i) := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs (by simp)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    by_cases hse : s.Nonempty
    · obtain ⟨i, hi, hval⟩ := ih hse fun i hi j hj hij =>
        hinj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
      have hne : v (f a) ≠ v (∑ j ∈ s, f j) := by
        rw [hval]
        exact hinj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h => ha (h ▸ hi))
      rw [Valuation.map_add_of_distinct_val v hne]
      rcases max_choice (v (f a)) (v (∑ j ∈ s, f j)) with h | h
      · exact ⟨a, Finset.mem_insert_self a s, h⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, h.trans hval⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hse]
      exact ⟨a, by simp, by simp⟩

/-- Elements whose values lie in distinct cosets of the values of the base field are
linearly independent over the base field. -/
theorem linearIndependent_of_distinct_cosets {ι : Type*} (x : ι → E)
    (hx : ∀ i j, i ≠ j → ∀ c c' : L, c ≠ 0 → c' ≠ 0 → v (c • x i) ≠ v (c' • x j))
    (hx0 : ∀ i, x i ≠ 0) : LinearIndependent L x := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  set s' := s.filter fun j => g j ≠ 0 with hs'
  have hsum' : ∑ j ∈ s', g j • x j = 0 := by
    rw [← hsum, hs', Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : g j = 0 <;> simp [hj]
  have hne : s'.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  obtain ⟨j, hj, hval⟩ := exists_map_sum_eq v (fun j => g j • x j) s' hne
    (fun a ha b hb hab => hx a b hab _ _ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
  rw [hsum', map_zero] at hval
  have : g j • x j ≠ 0 := smul_ne_zero (Finset.mem_filter.mp hj).2 (hx0 j)
  exact this ((Valuation.zero_iff v).mp hval.symm)

/-- A finite extension containing a point of the curve has degree at least 16. -/
theorem sixteen_le_finrank [FiniteDimensional L E] (r A : Fin 6 → L) (b : Fin 6 → E)
    (s t : E)
    (hr : ∀ i j, i ≠ j → v (algebraMap L E (r i) - algebraMap L E (r j)) = 1)
    (hst : s ≠ 0 ∨ t ≠ 0)
    (h : ∀ i, algebraMap L E (A i) * b i ^ 2 = s + t * algebraMap L E (r i))
    (hA : ∀ i, A i ≠ 0)
    (hind : ∀ m : Fin 6 → ℤ, ∑ i, m i = 0 →
      (∃ c : L, c ≠ 0 ∧ v (algebraMap L E c) ^ 2 = ∏ i, v (algebraMap L E (A i)) ^ m i) →
      ∀ i, Even (m i)) :
    16 ≤ Module.finrank L E := by
  classical
  let vE : Eˣ →* Γ₀ˣ := Units.map (v : E →* Γ₀)
  let ρ : Eˣ →* vE.range := vE.rangeRestrict
  let ιL : Lˣ →* Eˣ := Units.map (algebraMap L E : L →* E)
  let w : vE.range →* Γ₀ := (Units.coeHom Γ₀).comp vE.range.subtype
  have hw : ∀ e : Eˣ, w (ρ e) = v (e : E) := fun e => rfl
  have hρ : ∀ x y : Eˣ, v (x : E) = v (y : E) → ρ x = ρ y := fun x y hxy =>
    Subtype.ext (Units.ext hxy)
  let S' : Subgroup vE.range := (ρ.comp ιL).range
  let u' : Fin 6 → vE.range := fun i => ρ (ιL (Units.mk0 (A i) (hA i)))
  let bU : Fin 6 → Eˣ := fun i => if hb : b i = 0 then 1 else Units.mk0 (b i) hb
  let β' : Fin 6 → vE.range := fun i => ρ (bU i)
  obtain ⟨i₀, c, hc, hc'⟩ := CandidateIndexSixteenValuation.exists_common_value v
    (fun i => algebraMap L E (r i)) (fun i => algebraMap L E (A i)) b s t hr hst h 0
  obtain ⟨j₀, hj⟩ := exists_ne i₀
  have hbU : ∀ i, i ≠ i₀ → ((bU i : Eˣ) : E) = b i := by
    intro i hi
    have hb : b i ≠ 0 := by
      intro hb
      have := hc' i hi
      rw [hb] at this
      simp at this
      exact hc this.symm
    simp [bU, hb]
  have hC : ∀ i, i ≠ i₀ → u' i * β' i ^ 2 = u' j₀ * β' j₀ ^ 2 := by
    intro i hi
    have : ρ (ιL (Units.mk0 (A i) (hA i)) * bU i ^ 2) =
        ρ (ιL (Units.mk0 (A j₀) (hA j₀)) * bU j₀ ^ 2) := by
      apply hρ
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hbU i hi, hbU j₀ hj]
      exact (hc' i hi).trans (hc' j₀ hj).symm
    simpa [u', β', map_mul, map_pow] using this
  have hS' : ∀ m : Fin 6 → ℤ, ∑ i, m i = 0 → (∃ a ∈ S', a ^ 2 = ∏ i, u' i ^ m i) →
      ∀ i, Even (m i) := by
    rintro m hm ⟨_, ⟨cU, rfl⟩, ha⟩
    refine hind m hm ⟨(cU : L), cU.ne_zero, ?_⟩
    have := congrArg w ha
    simpa [map_pow, map_prod, map_zpow₀, u', hw, ιL] using this
  have h16 : 16 ∣ S'.index :=
    CandidateIndexSixteenValuation.sixteen_dvd_index S' u' β' i₀ (u' j₀ * β' j₀ ^ 2)
      (fun i => ⟨_, rfl⟩) hC hS'
  have hsurj : Function.Surjective ρ := vE.rangeRestrict_surjective
  choose e he using fun q : vE.range ⧸ S' => hsurj q.out
  have hli : LinearIndependent L (fun q : vE.range ⧸ S' => ((e q : Eˣ) : E)) := by
    refine linearIndependent_of_distinct_cosets v _ ?_ (fun q => (e q).ne_zero)
    intro q q' hqq c₁ c₂ hc₁ hc₂ hval
    apply hqq
    have h1 : ρ (ιL (Units.mk0 c₁ hc₁) * e q) = ρ (ιL (Units.mk0 c₂ hc₂) * e q') := by
      apply hρ
      simpa [Algebra.smul_def, ιL] using hval
    rw [map_mul, map_mul, he, he] at h1
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    have h2 : q.out⁻¹ * q'.out =
        ρ (ιL (Units.mk0 c₁ hc₁)) * (ρ (ιL (Units.mk0 c₂ hc₂)))⁻¹ := by
      have h3 : q'.out = (ρ (ιL (Units.mk0 c₂ hc₂)))⁻¹ * (ρ (ιL (Units.mk0 c₁ hc₁)) * q.out) := by
        rw [h1, inv_mul_cancel_left]
      rw [h3]
      calc q.out⁻¹ * ((ρ (ιL (Units.mk0 c₂ hc₂)))⁻¹ * (ρ (ιL (Units.mk0 c₁ hc₁)) * q.out))
          = ρ (ιL (Units.mk0 c₁ hc₁)) * (ρ (ιL (Units.mk0 c₂ hc₂)))⁻¹ * (q.out⁻¹ * q.out) := by
            ac_rfl
        _ = _ := by simp
    rw [h2]
    exact S'.mul_mem ⟨_, rfl⟩ (S'.inv_mem ⟨_, rfl⟩)
  have hfin : Finite (vE.range ⧸ S') := hli.finite
  have := Fintype.ofFinite (vE.range ⧸ S')
  have hcard : Nat.card (vE.range ⧸ S') ≤ Module.finrank L E := by
    rw [Nat.card_eq_fintype_card]
    exact hli.fintype_card_le_finrank
  have hpos : 0 < S'.index := by
    rw [Subgroup.index_eq_card]; exact Nat.card_pos
  exact (Nat.le_of_dvd hpos h16).trans (by rw [Subgroup.index_eq_card]; exact hcard)

#print axioms sixteen_le_finrank
#print axioms exists_map_sum_eq
#print axioms linearIndependent_of_distinct_cosets

end CandidateIndexSixteenDegree
