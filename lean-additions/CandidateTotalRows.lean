import Mathlib
namespace CandidateTotalRows
open MvPolynomial

theorem default_rows (e : ℕ) : ∃ c d : Fin 6 → MvPolynomial (Fin 6) ℚ,
    (∀ i, (c i).IsHomogeneous e) ∧ (∀ i, (d i).IsHomogeneous e) ∧
    (∃ i j, c i * d j - c j * d i ≠ 0) := by
  classical
  let P : MvPolynomial (Fin 6) ℚ := X 0 ^ e
  let c : Fin 6 → MvPolynomial (Fin 6) ℚ := fun i => if i = 0 then P else 0
  let d : Fin 6 → MvPolynomial (Fin 6) ℚ := fun i => if i = 1 then P else 0
  have hP : P.IsHomogeneous e := isHomogeneous_X_pow _ _
  have hp : P ≠ 0 := pow_ne_zero _ (X_ne_zero (0 : Fin 6))
  refine ⟨c, d, ?_, ?_, 0, 1, ?_⟩
  · intro i; dsimp [c]; split_ifs <;> simp_all only [isHomogeneous_zero]
  · intro i; dsimp [d]; split_ifs <;> simp_all only [isHomogeneous_zero]
  · simpa [c, d] using mul_ne_zero hp hp

/-- Extend rows on occupied labels without adding vanishing assumptions on empty ones. -/
theorem extend_rows {κ : Type} (e : ℕ) (B : Set κ)
    (Good : κ → (Fin 6 → MvPolynomial (Fin 6) ℚ) →
      (Fin 6 → MvPolynomial (Fin 6) ℚ) → Prop)
    (h : ∀ q ∈ B, ∃ c d : Fin 6 → MvPolynomial (Fin 6) ℚ,
      (∀ i, (c i).IsHomogeneous e) ∧ (∀ i, (d i).IsHomogeneous e) ∧
      (∃ i j, c i * d j - c j * d i ≠ 0) ∧ Good q c d) :
    ∃ c d : κ → Fin 6 → MvPolynomial (Fin 6) ℚ,
      (∀ q i, (c q i).IsHomogeneous e) ∧ (∀ q i, (d q i).IsHomogeneous e) ∧
      (∀ q, ∃ i j, c q i * d q j - c q j * d q i ≠ 0) ∧
      (∀ q ∈ B, Good q (c q) (d q)) := by
  classical
  have hh : ∀ q, ∃ c d : Fin 6 → MvPolynomial (Fin 6) ℚ,
      (∀ i, (c i).IsHomogeneous e) ∧ (∀ i, (d i).IsHomogeneous e) ∧
      (∃ i j, c i * d j - c j * d i ≠ 0) ∧ (q ∈ B → Good q c d) := by
    intro q
    by_cases hq : q ∈ B
    · obtain ⟨c,d,hc,hd,hi,hg⟩ := h q hq
      exact ⟨c,d,hc,hd,hi,fun _ => hg⟩
    · obtain ⟨c,d,hc,hd,hi⟩ := default_rows e
      exact ⟨c,d,hc,hd,hi,fun hbad => (hq hbad).elim⟩
  choose c d hc hd hi hg using hh
  exact ⟨c,d,hc,hd,hi,hg⟩
#print axioms default_rows
#print axioms extend_rows
end CandidateTotalRows
