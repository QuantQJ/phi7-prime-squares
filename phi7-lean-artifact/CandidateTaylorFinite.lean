import Mathlib

/-!
Finite algebra behind a Taylor determinant argument. These results concern
finite jet expansions only; no analytic remainder or convergence estimate is
asserted.
-/
namespace CandidateTaylorFinite

open Matrix Finset

/-- Expanding a finite jet evaluation determinant by multilinearity in its rows. -/
theorem det_finite_jet_expansion
    {n κ K : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] [CommRing K]
    (P : Matrix n κ K) (C : Matrix κ n K) :
    (P * C).det = ∑ f : n → κ, (∏ i, P i (f i)) * (C.submatrix f id).det := by
  classical
  have heq : P * C = fun i => ∑ k, P i k • C k := by
    ext i j
    simp [Matrix.mul_apply]
  rw [heq]
  change Matrix.detRowAlternating.toMultilinearMap (fun i => ∑ k, P i k • C k) = _
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro f _
  exact Matrix.detRowAlternating.map_smul_univ (fun i => P i (f i)) (fun i => C (f i))

/-- Repeated jet indices produce equal coefficient rows and vanish exactly. -/
theorem repeated_jet_det_zero
    {n κ K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    (C : Matrix κ n K) (f : n → κ) (hf : ¬ Function.Injective f) :
    (C.submatrix f id).det = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
    unfold Function.Injective at hf
    push Not at hf
    exact hf
  apply Matrix.det_zero_of_row_eq hne
  change C (f i) = C (f j)
  rw [hij]

/-- Only distinct jets survive in the finite determinant expansion. -/
theorem det_finite_jet_expansion_injective
    {n κ K : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] [CommRing K]
    (P : Matrix n κ K) (C : Matrix κ n K) :
    (P * C).det = ∑ f : n → κ with Function.Injective f,
      (∏ i, P i (f i)) * (C.submatrix f id).det := by
  classical
  rw [det_finite_jet_expansion]
  apply (Finset.sum_subset (Finset.filter_subset _ _) _).symm
  intro f _ hf
  have hn : ¬ Function.Injective f := by simpa using hf
  simp [repeated_jet_det_zero C f hn]

/-- A truncation containing fewer jets than the determinant size vanishes,
over any commutative ring. -/
theorem det_zero_of_fewer_jets
    {n κ K : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] [CommRing K]
    (P : Matrix n κ K) (C : Matrix κ n K)
    (hcard : Fintype.card κ < Fintype.card n) :
    (P * C).det = 0 := by
  classical
  rw [det_finite_jet_expansion_injective]
  apply Finset.sum_eq_zero
  intro f hf
  have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
  exact False.elim ((not_le_of_gt hcard) (Fintype.card_le_of_injective f hinj))

/-- A finite weighted determinant bound. The constant is the explicit sum of
absolute coefficient minors; obtaining a truncation-independent bound for this
sum is a separate analytic obligation. Distinct jets force the weight W. -/
theorem weighted_finite_det_bound
    {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (P : Matrix n κ ℝ) (C : Matrix κ n ℝ) (w : κ → ℝ) (H W : ℝ)
    (hH : 1 ≤ H)
    (hP : ∀ i k, |P i k| ≤ H ^ (-w k))
    (hweight : ∀ f : n → κ, Function.Injective f → W ≤ ∑ i, w (f i)) :
    |(P * C).det| ≤
      (∑ f : n → κ with Function.Injective f, |(C.submatrix f id).det|) * H ^ (-W) := by
  classical
  have hpos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  rw [det_finite_jet_expansion_injective]
  calc
    _ ≤ ∑ f : n → κ with Function.Injective f,
        |(∏ i, P i (f i)) * (C.submatrix f id).det| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ f : n → κ with Function.Injective f,
        |(C.submatrix f id).det| * H ^ (-W) := by
      apply Finset.sum_le_sum
      intro f hf
      have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
      have hp : |∏ i, P i (f i)| ≤ H ^ (-W) := by
        rw [Finset.abs_prod]
        calc
          _ ≤ ∏ i, H ^ (-w (f i)) :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hP i (f i))
          _ = H ^ (-(∑ i, w (f i))) := by
            rw [← Real.rpow_sum_of_pos hpos, Finset.sum_neg_distrib]
          _ ≤ H ^ (-W) := Real.rpow_le_rpow_of_exponent_le hH (neg_le_neg (hweight f hinj))
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

#print axioms weighted_finite_det_bound
#print axioms det_finite_jet_expansion
#print axioms repeated_jet_det_zero
#print axioms det_finite_jet_expansion_injective
#print axioms det_zero_of_fewer_jets
end CandidateTaylorFinite
