import CandidateTarget
import CandidateCone

/-! Final counting assembly (obligation 6 of CANDIDATE_LEAN_SCOPE.md).

If, for every large height `H`, the prime pairs `(x, p)` counted by
`CandidateTarget.largePrimeCount H` map into a finite set `T` of labels
(in the manuscript: prime block together with the value of alpha) with
`#T ≤ C * H^(9999/10000) * log H` and every fibre of size at most
`C * H^(1/40000)`, then `CandidateTarget.CandidatePowerSaving` holds.

The two hypotheses are exactly what the determinant/resultant argument and the
Evertse–Silverman multiplicity bound are meant to supply. They are hypotheses of
this theorem, not axioms, and are not proved here. -/
namespace CandidateFinalAssembly

open CandidateTarget

/-- The counted prime pairs as one finite set. -/
noncomputable def pairs (H : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Ioc H (2 * H)).sigma fun x => largePrimes H x

theorem card_pairs (H : ℕ) : (pairs H).card = largePrimeCount H := by
  simp [pairs, largePrimeCount, Finset.card_sigma]

theorem mem_pairs (H : ℕ) (a : Σ _ : ℕ, ℕ) :
    a ∈ pairs H ↔ (H < a.1 ∧ a.1 ≤ 2 * H) ∧
      Nat.Prime a.2 ∧ (H : ℝ) ^ (5 / 2 - 1 / 100000 : ℝ) < (a.2 : ℝ) ∧
        a.2 ^ 2 ∣ phiSeven a.1 := by
  simp [pairs, mem_largePrimes]

/-- A label set with bounded fibres bounds the count. -/
theorem count_le_of_labels (H : ℕ) {β : Type} [DecidableEq β]
    (T : Finset β) (f : (Σ _ : ℕ, ℕ) → β) (F : ℕ)
    (hmaps : ∀ a ∈ pairs H, f a ∈ T)
    (hfib : ∀ b ∈ T, ((pairs H).filter fun a => f a = b).card ≤ F) :
    largePrimeCount H ≤ F * T.card := by
  rw [← card_pairs]
  exact Finset.card_le_mul_card_image_of_maps_to hmaps F hfib

/-- Obligation 6: label count `≪ H^(9999/10000) log H` and fibre size
`≪ H^(1/40000)` give the target power saving. -/
theorem powerSaving_of_labels
    (h : ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      ∃ (β : Type) (_ : DecidableEq β) (T : Finset β)
        (f : (Σ _ : ℕ, ℕ) → β) (F : ℕ),
        (∀ a ∈ pairs H, f a ∈ T) ∧
        (∀ b ∈ T, ((pairs H).filter fun a => f a = b).card ≤ F) ∧
        (T.card : ℝ) ≤ C * (H : ℝ) ^ (9999 / 10000 : ℝ) * Real.log H ∧
        (F : ℝ) ≤ C * (H : ℝ) ^ (1 / 40000 : ℝ)) :
    CandidatePowerSaving := by
  obtain ⟨C, hC, H₀, hH₀⟩ := h
  refine ⟨C * C * 40000, by positivity, max H₀ 1, ?_⟩
  intro H hH
  have hH1 : 1 ≤ H := le_trans (le_max_right _ _) hH
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
  obtain ⟨β, _, T, f, F, hmaps, hfib, hT, hF⟩ := hH₀ H (le_trans (le_max_left _ _) hH)
  have hcount : (largePrimeCount H : ℝ) ≤ (F : ℝ) * (T.card : ℝ) := by
    exact_mod_cast count_le_of_labels H T f F hmaps hfib
  have hTnn : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
  have hFb : (0 : ℝ) ≤ C * (H : ℝ) ^ (1 / 40000 : ℝ) := by positivity
  calc
    (largePrimeCount H : ℝ) ≤ (F : ℝ) * (T.card : ℝ) := hcount
    _ ≤ (C * (H : ℝ) ^ (1 / 40000 : ℝ)) *
          (C * (H : ℝ) ^ (9999 / 10000 : ℝ) * Real.log H) :=
        mul_le_mul hF hT hTnn hFb
    _ = C * C * ((H : ℝ) ^ (9999 / 10000 + 1 / 40000 : ℝ) * Real.log H) := by
        rw [Real.rpow_add hHpos]; ring
    _ ≤ C * C * (40000 * (H : ℝ) ^ (1 - 1 / 20000 : ℝ)) :=
        mul_le_mul_of_nonneg_left (CandidateCone.candidate_log_absorption _ hHpos)
          (by positivity)
    _ = C * C * 40000 * (H : ℝ) ^ (1 - 1 / 20000 : ℝ) := by ring

#print axioms card_pairs
#print axioms mem_pairs
#print axioms count_le_of_labels
#print axioms powerSaving_of_labels

end CandidateFinalAssembly
