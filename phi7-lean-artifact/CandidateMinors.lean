import Mathlib

namespace CandidateMinors

open Module Matrix

/-- A matrix has as many independent selected rows as its rank. -/
theorem exists_independent_rows
    {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℚ) {r : ℕ} (hr : r ≤ A.rank) :
    ∃ a : Fin r → m, Function.Injective a ∧ LinearIndependent ℚ (A.row ∘ a) := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℚ A.row
  let : Fintype κ := Fintype.ofInjective a ha
  have hcard : Fintype.card κ = A.rank := by
    rw [A.rank_eq_finrank_span_row, ← hspan]
    exact (linearIndependent_iff_card_eq_finrank_span.mp hli)
  have hle : Fintype.card (Fin r) ≤ Fintype.card κ := by simpa [hcard] using hr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  exact ⟨a ∘ e, ha.comp e.injective, hli.comp e e.injective⟩

/-- Independent rows of a rectangular matrix admit a square nonsingular selection
of columns. -/
theorem exists_nonsingular_columns
    {n : Type*} [Fintype n] {r : ℕ}
    (B : Matrix (Fin r) n ℚ) (hB : LinearIndependent ℚ B.row) :
    ∃ b : Fin r → n, Function.Injective b ∧ (B.submatrix id b).det ≠ 0 := by
  classical
  have hr : r ≤ Bᵀ.rank := by rw [Matrix.rank_transpose, hB.rank_matrix]; simp
  obtain ⟨b, hb, hli⟩ := exists_independent_rows Bᵀ hr
  have hrows : LinearIndependent ℚ (B.submatrix id b)ᵀ.row := hli
  have hu : IsUnit (B.submatrix id b)ᵀ := Matrix.linearIndependent_row_iff_isUnit.mp hrows
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  refine ⟨b, hb, ?_⟩
  simpa only [Matrix.det_transpose] using hd.ne_zero

/-- Rank at least r produces an actual nonvanishing r-by-r minor. -/
theorem exists_nonzero_minor_of_le_rank
    {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℚ) {r : ℕ} (hr : r ≤ A.rank) :
    ∃ (a : Fin r → m) (b : Fin r → n),
      Function.Injective a ∧ Function.Injective b ∧ (A.submatrix a b).det ≠ 0 := by
  obtain ⟨a, ha, hli⟩ := exists_independent_rows A hr
  obtain ⟨b, hb, hd⟩ := exists_nonsingular_columns (A.submatrix a id) hli
  exact ⟨a, b, ha, hb, hd⟩

/-- Vanishing of all r-by-r minors forces rank strictly below r, including
matrices with fewer than r rows or columns. -/
theorem rank_lt_of_minors_vanish
    {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℚ) (r : ℕ)
    (h : ∀ (a : Fin r → m) (b : Fin r → n),
      Function.Injective a → Function.Injective b → (A.submatrix a b).det = 0) :
    A.rank < r := by
  by_contra hn
  obtain ⟨a, b, ha, hb, hd⟩ := exists_nonzero_minor_of_le_rank A (Nat.le_of_not_gt hn)
  exact hd (h a b ha hb)

/-- The minor criterion in exactly the candidate's column and rank dimensions. -/
theorem candidate_rank_bound
    {m : Type*} [Fintype m]
    (A : Matrix m (Fin 255024) ℚ)
    (h : ∀ (a : Fin 212520 → m) (b : Fin 212520 → Fin 255024),
      Function.Injective a → Function.Injective b → (A.submatrix a b).det = 0) :
    finrank ℚ A.mulVecLin.range < 212520 :=
  rank_lt_of_minors_vanish A 212520 h

/-- A short evaluation set automatically gives the required rank bound. -/
theorem rank_lt_of_fewer_rows
    {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℚ) {r : ℕ} (h : Fintype.card m < r) :
    finrank ℚ A.mulVecLin.range < r := by
  exact lt_of_le_of_lt (Submodule.finrank_le _) (by simpa using h)

open Filter Topology in
/-- A strict gap between an analytic decay exponent and an arithmetic nonzero
lower-bound exponent forces eventual exact vanishing. Both bounds are explicit
hypotheses; no determinant estimate is assumed to have been proved here. -/
theorem eventually_zero_of_power_bounds
    (f : ℝ → ℝ) (C c D W : ℝ) (hc : 0 < c) (hgap : D < W)
    (hupper : ∀ᶠ H in atTop, |f H| ≤ C * H ^ (-W))
    (hlower : ∀ᶠ H in atTop, f H ≠ 0 → c * H ^ (-D) ≤ |f H|) :
    ∀ᶠ H in atTop, f H = 0 := by
  have ht : Tendsto (fun H : ℝ => C * H ^ (-(W-D))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hgap)).const_mul C
  have hsmall : ∀ᶠ H : ℝ in atTop, C * H ^ (-(W-D)) < c :=
    ht.eventually (gt_mem_nhds hc)
  filter_upwards [hupper, hlower, hsmall, eventually_gt_atTop (0 : ℝ)] with H hu hl hs hH
  by_contra hf
  have hb := mul_le_mul_of_nonneg_right ((hl hf).trans hu) (Real.rpow_nonneg hH.le D)
  have he1 : H ^ (-D) * H ^ D = (1 : ℝ) := by
    rw [← Real.rpow_add hH, neg_add_cancel, Real.rpow_zero]
  have he2 : H ^ (-W) * H ^ D = H ^ (-(W-D)) := by
    rw [← Real.rpow_add hH]
    congr 1
    ring
  rw [mul_assoc, mul_assoc, he1, he2, mul_one] at hb
  exact (not_le_of_gt hs) hb

#print axioms candidate_rank_bound
#print axioms rank_lt_of_fewer_rows
#print axioms eventually_zero_of_power_bounds
#print axioms exists_independent_rows
#print axioms exists_nonsingular_columns
#print axioms exists_nonzero_minor_of_le_rank
#print axioms rank_lt_of_minors_vanish
end CandidateMinors
