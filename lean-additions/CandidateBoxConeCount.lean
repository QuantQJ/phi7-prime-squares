import CandidateBoxAssignment
import CandidatePermutedConeCount

/-! Sum integer-cone counts over explicitly assigned normalized-direction boxes. -/
namespace CandidateBoxConeCount
open CandidateBoxAssignment

/-- Different boxes may use different polynomials, coordinate charts and centers.
Only their degree bound D, radial bound N and cone radius R must be uniform. -/
theorem box_cone_count
    (A : Finset (Fin 6 → ℤ)) (M N D : ℕ) (R : ℝ)
    (direction : (Fin 6 → ℤ) → Fin 5 → ℝ)
    (hDir : ∀ x ∈ A, ∀ i, |direction x i| ≤ 1)
    (p : (Fin 5 → ℤ) → MvPolynomial (Fin 6) ℚ)
    (d : (Fin 5 → ℤ) → ℕ)
    (e : (Fin 5 → ℤ) → (Fin 6 ≃ Fin 6))
    (c : (Fin 5 → ℤ) → ℤ → Fin 5 → ℝ)
    (hp : ∀ b ∈ boxLabels M, (p b).IsHomogeneous (d b))
    (hp0 : ∀ b ∈ boxLabels M, p b ≠ 0)
    (hd : ∀ b ∈ boxLabels M, d b ≤ D)
    (hRad : ∀ x ∈ A, let b := boxIndex M (direction x)
      x (e b 0) ≠ 0 ∧ |x (e b 0)| ≤ (N : ℤ))
    (hCone : ∀ x ∈ A, let b := boxIndex M (direction x)
      ∀ i : Fin 5, |(x (e b i.succ) : ℝ) - c b (x (e b 0)) i| ≤ R)
    (hZero : ∀ x ∈ A, MvPolynomial.eval (fun i => (x i : ℚ))
      (p (boxIndex M (direction x))) = 0) :
    A.card ≤ (2 * M + 1)^5 * (2 * N + 1) * D * (⌈2 * R⌉₊ + 2)^4 := by
  classical
  let label := fun x => boxIndex M (direction x)
  let F := (2 * N + 1) * D * (⌈2 * R⌉₊ + 2)^4
  have hmaps : ∀ x ∈ A, label x ∈ boxLabels M := fun x hx => boxIndex_mem M _ (hDir x hx)
  have hfib : ∀ b ∈ boxLabels M, (A.filter fun x => label x = b).card ≤ F := by
    intro b hb
    have hr : ∀ x ∈ A.filter (fun x => label x = b),
        x (e b 0) ≠ 0 ∧ |x (e b 0)| ≤ (N : ℤ) := by
      intro x hx
      obtain ⟨hx, heq⟩ := Finset.mem_filter.mp hx
      simpa only [← heq] using hRad x hx
    have hc : ∀ x ∈ A.filter (fun x => label x = b), ∀ i : Fin 5,
        |(x (e b i.succ) : ℝ) - c b (x (e b 0)) i| ≤ R := by
      intro x hx
      obtain ⟨hx, heq⟩ := Finset.mem_filter.mp hx
      simpa only [← heq] using hCone x hx
    have hz : ∀ x ∈ A.filter (fun x => label x = b),
        MvPolynomial.eval (fun i => (x i : ℚ)) (p b) = 0 := by
      intro x hx
      obtain ⟨hx, heq⟩ := Finset.mem_filter.mp hx
      simpa only [← heq] using hZero x hx
    have h := CandidatePermutedConeCount.permuted_cone_count (e b) (p b) (d b)
      (hp b hb) (hp0 b hb) (A.filter fun x => label x = b) N R (c b) hr hc hz
    exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hd b hb)))
  have h := Finset.card_le_mul_card_image_of_maps_to hmaps F hfib
  rw [card_boxLabels] at h
  dsimp [F] at h
  calc
    A.card ≤ (2 * N + 1) * D * (⌈2 * R⌉₊ + 2)^4 * (2 * M + 1)^5 := h
    _ = _ := by ring

#print axioms box_cone_count
end CandidateBoxConeCount
