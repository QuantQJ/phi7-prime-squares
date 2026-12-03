import Mathlib

/-! A genuine finite-grid zero bound used in §7 of CANDIDATE_POWER_PROOF.md.
This does not certify construction or nonvanishing of the resultant. -/
namespace CandidateGrid
open Finset MvPolynomial

/-- Pad a finite set to any larger prescribed size in an infinite type. -/
theorem pad_card {R : Type*} [Infinite R] [DecidableEq R]
    (S : Finset R) (L : ℕ) (h : S.card ≤ L) :
    ∃ T : Finset R, S ⊆ T ∧ T.card = L := by
  obtain ⟨U, hU⟩ := Finset.exists_card_eq (α := R) L
  obtain ⟨T, hST, _, hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_union_left) h
    (hU ▸ Finset.card_le_card (Finset.subset_union_right : U ⊆ S ∪ U))
  exact ⟨T, hST, hT⟩

/-- For five equally sized coordinate sets, the total-degree grid bound. -/
theorem zeros_card_equal {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    (p : MvPolynomial (Fin 5) R) (hp : p ≠ 0)
    (S : Fin 5 → Finset R) (L : ℕ) (hL : 0 < L) (hS : ∀ i, (S i).card = L) :
    ((Fintype.piFinset S).filter fun x => MvPolynomial.eval x p = 0).card ≤
      p.totalDegree * L ^ 4 := by
  have h := MvPolynomial.schwartz_zippel_sup_sum hp S
  have heq : (p.support.sup fun s => ∑ i : Fin 5, (s i / L : ℚ≥0)) =
      (p.totalDegree : ℚ≥0) / L := by
    simp_rw [MvPolynomial.totalDegree, Nat.cast_finsetSup]
    rw [Finset.sup_div₀ (by positivity)]
    simp [← Finset.sum_div, Finsupp.sum_fintype]
  simp_rw [hS] at h
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [heq] at h
  have hpos : (0 : ℚ≥0) < L := by exact_mod_cast hL
  have h' := (div_le_iff₀ (pow_pos hpos 5)).mp h
  have he : (p.totalDegree : ℚ≥0) / L * (L : ℚ≥0)^5 =
      (p.totalDegree : ℚ≥0) * (L : ℚ≥0)^4 := by
    rw [pow_succ]
    field_simp
  rw [he] at h'
  exact_mod_cast h'

/-- The actual five-variable zero count, allowing different coordinate sets and
arbitrary centers. The coefficient ring may be ℤ or ℚ. No coefficient-height
bound occurs. -/
theorem zeros_card_le {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] [Infinite R]
    (p : MvPolynomial (Fin 5) R) (hp : p ≠ 0)
    (S : Fin 5 → Finset R) (L : ℕ) (hS : ∀ i, (S i).card ≤ L) :
    ((Fintype.piFinset S).filter fun x => MvPolynomial.eval x p = 0).card ≤
      p.totalDegree * L ^ 4 := by
  by_cases hL : L = 0
  · have hzero : S 0 = ∅ := Finset.card_eq_zero.mp (by simpa [hL] using hS 0)
    have hempty : Fintype.piFinset S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have := (Fintype.mem_piFinset.mp hx) 0
      simp [hzero] at this
    simp [hempty]
  · choose T hsub hcard using fun i => pad_card (S i) L (hS i)
    calc
      _ ≤ ((Fintype.piFinset T).filter fun x => MvPolynomial.eval x p = 0).card := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Fintype.mem_piFinset.mpr (fun i => hsub i ((Fintype.mem_piFinset.mp hx.1) i)), hx.2⟩
      _ ≤ _ := zeros_card_equal p hp T L (Nat.pos_of_ne_zero hL) hcard

/-- Degree-bounded version, in particular applicable at resultant degree 640. -/
theorem zeros_card_le_degree_bound {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] [Infinite R]
    (p : MvPolynomial (Fin 5) R) (hp : p ≠ 0)
    (D : ℕ) (hD : p.totalDegree ≤ D)
    (S : Fin 5 → Finset R) (L : ℕ) (hS : ∀ i, (S i).card ≤ L) :
    ((Fintype.piFinset S).filter fun x => MvPolynomial.eval x p = 0).card ≤
      D * L ^ 4 :=
  (zeros_card_le p hp S L hS).trans (Nat.mul_le_mul_right _ hD)

/-- Sum of the actual zero counts on finitely many slices. Nonvanishing of each
slice is an explicit polynomial hypothesis; this theorem does not prove the
homogeneous-specialization lemma needed to discharge that hypothesis. -/
theorem sum_slice_zeros_le {R ι : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] [Infinite R]
    (T : Finset ι) (p : ι → MvPolynomial (Fin 5) R)
    (D L : ℕ) (S : ι → Fin 5 → Finset R)
    (hp : ∀ t ∈ T, p t ≠ 0) (hD : ∀ t ∈ T, (p t).totalDegree ≤ D)
    (hS : ∀ t ∈ T, ∀ i, (S t i).card ≤ L) :
    (∑ t ∈ T, ((Fintype.piFinset (S t)).filter fun x =>
      MvPolynomial.eval x (p t) = 0).card) ≤ T.card * D * L ^ 4 := by
  calc
    _ ≤ ∑ _t ∈ T, D * L ^ 4 := Finset.sum_le_sum fun t ht =>
      zeros_card_le_degree_bound (p t) (hp t ht) D (hD t ht) (S t) L (hS t ht)
    _ = _ := by simp [Nat.mul_assoc]

#print axioms zeros_card_le_degree_bound
#print axioms sum_slice_zeros_le
#print axioms pad_card
#print axioms zeros_card_equal
#print axioms zeros_card_le
end CandidateGrid
