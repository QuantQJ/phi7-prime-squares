import CandidateIntegerConeCount

/-! The integer-cone count in any ordering of the six alpha coordinates. -/
namespace CandidatePermutedConeCount

/-- Reindex both the polynomial and the integer vectors; any chosen coordinate can
become the radial coordinate without changing degree or cardinality. -/
theorem permuted_cone_count
    (e : Fin 6 ≃ Fin 6)
    (p : MvPolynomial (Fin 6) ℚ) (d : ℕ) (hp : p.IsHomogeneous d) (hp0 : p ≠ 0)
    (A : Finset (Fin 6 → ℤ)) (N : ℕ) (R : ℝ) (c : ℤ → Fin 5 → ℝ)
    (hRad : ∀ x ∈ A, x (e 0) ≠ 0 ∧ |x (e 0)| ≤ (N : ℤ))
    (hCone : ∀ x ∈ A, ∀ i : Fin 5,
      |(x (e i.succ) : ℝ) - c (x (e 0)) i| ≤ R)
    (hZero : ∀ x ∈ A, MvPolynomial.eval (fun i => (x i : ℚ)) p = 0) :
    A.card ≤ (2 * N + 1) * d * (⌈2 * R⌉₊ + 2) ^ 4 := by
  classical
  let f : (Fin 6 → ℤ) → (Fin 6 → ℤ) := fun x i => x (e i)
  let q := MvPolynomial.rename e.symm p
  have hq : q.IsHomogeneous d := hp.rename_isHomogeneous
  have hq0 : q ≠ 0 := by
    intro h
    apply hp0
    exact (MvPolynomial.rename_eq_zero_iff_of_injective p e.symm.injective).mp h
  have hf : Function.Injective f := by
    intro x y h
    funext i
    have hh := congrFun h (e.symm i)
    simpa [f] using hh
  have hRad' : ∀ x ∈ A.image f, x 0 ≠ 0 ∧ |x 0| ≤ (N : ℤ) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hRad x hx
  have hCone' : ∀ x ∈ A.image f, ∀ i : Fin 5, |(x i.succ : ℝ) - c (x 0) i| ≤ R := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hCone x hx
  have hZero' : ∀ x ∈ A.image f, MvPolynomial.eval (fun i => (x i : ℚ)) q = 0 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simpa [q, f, MvPolynomial.eval_rename, Function.comp_def] using hZero x hx
  have h := CandidateIntegerConeCount.real_cone_count q d hq hq0
    (A.image f) N R c hRad' hCone' hZero'
  rwa [Finset.card_image_of_injective A hf] at h

#print axioms permuted_cone_count
end CandidatePermutedConeCount
