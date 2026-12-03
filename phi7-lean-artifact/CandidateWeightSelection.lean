import Mathlib

/-! A threshold argument for the minimum sum over any selection of distinct
weights. The generic numerical corollary has explicit inventory inputs. The subsequent
jet construction verifies those inputs for all monomials in five tangential
variables and one transverse variable, encoded by symmetric powers. -/
namespace CandidateWeightSelection
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open scoped BigOperators

/-- Replacing weights below the threshold by weights above it cannot decrease
this affine lower bound, even when the selection omits some cheap weights. -/
theorem threshold_sum_lower_bound {κ : Type*} [DecidableEq κ]
    (S T : Finset κ) (w : κ → ℝ) (c : ℝ)
    (hT : ∀ t ∈ T, w t ≤ c)
    (hS : ∀ s ∈ S \ T, c ≤ w s) :
    (∑ t ∈ T, w t) + ((S.card : ℝ) - T.card) * c ≤ ∑ s ∈ S, w s := by
  have hlow : ((S \ T).card : ℝ) * c ≤ ∑ s ∈ S \ T, w s := by
    simpa using Finset.sum_le_sum hS
  have hhigh : (∑ t ∈ T \ S, w t) ≤ ((T \ S).card : ℝ) * c := by
    simpa using Finset.sum_le_sum (fun t ht => hT t (Finset.mem_sdiff.mp ht).1)
  have hsumS : (∑ s ∈ S \ T, w s) + ∑ s ∈ S ∩ T, w s = ∑ s ∈ S, w s := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  have hsumT : (∑ t ∈ T \ S, w t) + ∑ t ∈ S ∩ T, w t = ∑ t ∈ T, w t := by
    rw [Finset.inter_comm S T, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  have hcardS : ((S \ T).card : ℝ) + (S ∩ T).card = S.card := by
    exact_mod_cast Finset.card_sdiff_add_card_inter S T
  have hcardT : ((T \ S).card : ℝ) + (S ∩ T).card = T.card := by
    exact_mod_cast (by simpa [Finset.inter_comm] using Finset.card_sdiff_add_card_inter T S)
  rw [← hcardS, ← hcardT]
  nlinarith

/-- Exact scaled minimum-weight bound from the cheap-weight inventory. -/
theorem candidate_selection_weight {κ : Type*} [DecidableEq κ]
    (S T : Finset κ) (w : κ → ℝ)
    (hSCard : S.card = 212520) (hTCard : T.card = 194376)
    (hTSum : (∑ t ∈ T, w t) = 13696408300)
    (hT : ∀ t ∈ T, w t ≤ 86606)
    (hS : ∀ s ∈ S \ T, 86606 ≤ w s) :
    (15267787564 : ℝ) ≤ ∑ s ∈ S, w s := by
  have h := threshold_sum_lower_bound S T w 86606 hT hS
  rw [hSCard, hTCard, hTSum] at h
  norm_num at h ⊢
  exact h

/-- A jet is a transverse exponent k and an s-monomial of total degree j,
encoded by its multiset of j variable indices. -/
abbrev Jet := Σ _k : ℕ, Σ j : ℕ, Sym (Fin 5) j

def jetWeight (a : Jet) : ℕ := 3331 * a.2.1 + 20000 * a.1

noncomputable def cheapJets : Finset Jet := by
  classical
  exact (Finset.range 5).sigma fun k =>
    ((Finset.range 27).filter fun j => 3331*j + 20000*k < 86606).sigma
      fun j => Finset.univ

theorem mem_cheapJets (a : Jet) : a ∈ cheapJets ↔ jetWeight a < 86606 := by
  classical
  rcases a with ⟨k,j,s⟩
  simp only [cheapJets, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
    Finset.mem_univ, and_true, jetWeight]
  omega

theorem cheapJets_card : cheapJets.card = 194376 := by
  classical
  unfold cheapJets
  simp only [Finset.card_sigma, Finset.card_univ, Sym.card_sym_eq_choose,
    Fintype.card_fin]
  have hc : ∀ j : ℕ, (5+j-1).choose j = (j+4).choose 4 := by
    intro j
    have he : 5+j-1=j+4 := by omega
    rw [he]
    exact Nat.choose_symm_of_eq_add (by omega)
  simp_rw [hc, Finset.sum_filter]
  decide

theorem cheapJets_weight_sum : (∑ a ∈ cheapJets, jetWeight a) = 13696408300 := by
  classical
  unfold cheapJets
  simp only [Finset.sum_sigma, jetWeight, Finset.sum_const, Finset.card_univ,
    Sym.card_sym_eq_choose, Fintype.card_fin, smul_eq_mul]
  have hc : ∀ j : ℕ, (5+j-1).choose j = (j+4).choose 4 := by
    intro j
    have he : 5+j-1=j+4 := by omega
    rw [he]
    exact Nat.choose_symm_of_eq_add (by omega)
  simp_rw [hc, Finset.sum_filter]
  decide

theorem any_jet_selection_weight (S : Finset Jet) (hcard : S.card = 212520) :
    (15267787564 : ℝ) ≤ ∑ a ∈ S, (jetWeight a : ℝ) := by
  classical
  apply candidate_selection_weight S cheapJets (fun a => jetWeight a) hcard cheapJets_card
  · exact_mod_cast cheapJets_weight_sum
  · intro a ha
    exact_mod_cast (Nat.le_of_lt ((mem_cheapJets a).mp ha))
  · intro a ha
    have hn := (Finset.mem_sdiff.mp ha).2
    have hh : 86606 ≤ jetWeight a := by
      have := (mem_cheapJets a).not.mp hn
      omega
    exact_mod_cast hh

/-- The corresponding weights j*(3331/20000)+k in the determinant estimate. -/
theorem any_jet_selection_weight_unscaled (S : Finset Jet) (hcard : S.card = 212520) :
    (3816946891 / 5000 : ℝ) ≤
      ∑ a ∈ S, ((3331 / 20000 : ℝ) * a.2.1 + a.1) := by
  have h := any_jet_selection_weight S hcard
  have he : (∑ a ∈ S, (jetWeight a : ℝ)) =
      20000 * ∑ a ∈ S, ((3331 / 20000 : ℝ) * a.2.1 + a.1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    simp only [jetWeight, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [he] at h
  linarith

/-- Coordinate zero is the transverse variable; the remaining five are
 tangential variables. This encodes every actual Taylor exponent vector. -/
noncomputable def exponentToJet (e : Fin 6 →₀ ℕ) : Jet :=
  ⟨e 0, e.tail.sum (fun _ => id),
    (Sym.equivNatSum (Fin 5) (e.tail.sum (fun _ => id))).symm ⟨e.tail, rfl⟩⟩

noncomputable def jetToExponent (a : Jet) : Fin 6 →₀ ℕ :=
  Finsupp.cons a.1 ((Sym.equivNatSum (Fin 5) a.2.1) a.2.2).val

theorem jetToExponent_exponentToJet (e : Fin 6 →₀ ℕ) :
    jetToExponent (exponentToJet e) = e := by
  unfold jetToExponent exponentToJet
  dsimp only
  rw [Equiv.apply_symm_apply]
  exact Finsupp.cons_tail e

theorem exponentToJet_injective : Function.Injective exponentToJet :=
  Function.LeftInverse.injective jetToExponent_exponentToJet

theorem exponentToJet_weight (e : Fin 6 →₀ ℕ) :
    (jetWeight (exponentToJet e) : ℝ) =
      ∑ i : Fin 6, (if i = 0 then (20000 : ℝ) else 3331) * e i := by
  change ((3331 * e.tail.degree + 20000 * e 0 : ℕ) : ℝ) = _
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Finsupp.degree_eq_sum, Fin.sum_univ_succ, Fin.succ_ne_zero,
    ite_true, ite_false, Finsupp.tail_apply, Fin.sum_univ_zero]
  ring

/-- Every selection of 212520 distinct actual six-variable Taylor monomials
has at least the claimed total scaled weight. -/
theorem any_exponent_selection_weight (S : Finset (Fin 6 →₀ ℕ))
    (hcard : S.card = 212520) :
    (15267787564 : ℝ) ≤
      ∑ e ∈ S, ∑ i : Fin 6, (if i = 0 then (20000 : ℝ) else 3331) * e i := by
  classical
  have h := any_jet_selection_weight (S.image exponentToJet)
    (by simpa [Finset.card_image_of_injective _ exponentToJet_injective] using hcard)
  rw [Finset.sum_image (fun a _ b _ hab => exponentToJet_injective hab)] at h
  simpa only [exponentToJet_weight] using h

theorem any_exponent_selection_weight_unscaled (S : Finset (Fin 6 →₀ ℕ))
    (hcard : S.card = 212520) :
    (3816946891 / 5000 : ℝ) ≤
      ∑ e ∈ S, ∑ i : Fin 6,
        (if i = 0 then (1 : ℝ) else 3331 / 20000) * e i := by
  have h := any_exponent_selection_weight S hcard
  have he : (∑ e ∈ S, ∑ i : Fin 6,
      (if i = 0 then (20000 : ℝ) else 3331) * e i) =
      20000 * ∑ e ∈ S, ∑ i : Fin 6,
        (if i = 0 then (1 : ℝ) else 3331 / 20000) * e i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [he] at h
  linarith

#print axioms any_exponent_selection_weight_unscaled
#print axioms jetToExponent_exponentToJet
#print axioms exponentToJet_injective
#print axioms exponentToJet_weight
#print axioms any_exponent_selection_weight
#print axioms any_jet_selection_weight_unscaled
#print axioms mem_cheapJets
#print axioms cheapJets_card
#print axioms cheapJets_weight_sum
#print axioms any_jet_selection_weight
#print axioms threshold_sum_lower_bound
#print axioms candidate_selection_weight
end CandidateWeightSelection
