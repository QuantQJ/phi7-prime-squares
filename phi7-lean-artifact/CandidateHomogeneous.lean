import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace CandidateHomogeneous

noncomputable def homogeneousEquiv (n d : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin n) ℚ d ≃ₗ[ℚ]
      (Sym (Fin n) d →₀ ℚ) := by
  classical
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  exact (AddMonoidAlgebra.supportedEquivFinsupp _).trans
    (Finsupp.domLCongr (Sym.equivNatSum (Fin n) d).symm)

instance homogeneousFiniteDimensional (n d : ℕ) :
    FiniteDimensional ℚ (MvPolynomial.homogeneousSubmodule (Fin n) ℚ d) :=
  (homogeneousEquiv n d).symm.finiteDimensional

theorem homogeneous_finrank (n d : ℕ) :
    Module.finrank ℚ (MvPolynomial.homogeneousSubmodule (Fin n) ℚ d) =
      (n + d - 1).choose d := by
  rw [(homogeneousEquiv n d).finrank_eq, Module.finrank_finsupp_self,
    Sym.card_sym_eq_choose, Fintype.card_fin]

theorem degree_card (n d : ℕ) :
    Nat.card {p : Fin n →₀ ℕ // p.degree = d} = (n + d - 1).choose d := by
  classical
  change Nat.card {p : Fin n →₀ ℕ // p.sum (fun _ ↦ id) = d} = _
  rw [← Nat.card_congr (Sym.equivNatSum (Fin n) d), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_fin]

theorem jet_multiplicity (j : ℕ) :
    Nat.card {p : Fin 5 →₀ ℕ // p.degree = j} = (j + 4).choose 4 := by
  rw [degree_card]
  have h : 5 + j - 1 = j + 4 := by omega
  rw [h]
  exact Nat.choose_symm_of_eq_add (by omega)

abbrev W := MvPolynomial.homogeneousSubmodule (Fin 6) ℚ 19

theorem finrank_W : Module.finrank ℚ W = 42504 := by
  rw [homogeneous_finrank]
  norm_num [Nat.choose]

theorem finrank_six_rows : Module.finrank ℚ (Fin 6 → W) = 255024 := by
  simp [Module.finrank_pi_fintype, finrank_W]

/-- Fix the first coordinate and retain all remaining variables. -/
noncomputable def specializeFirst (n : ℕ) (t : ℚ) :
    MvPolynomial (Fin (n + 1)) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
  ((Polynomial.aeval (R := MvPolynomial (Fin n) ℚ) (MvPolynomial.C t)).restrictScalars ℚ).comp (MvPolynomial.finSuccEquiv ℚ n).toAlgHom

set_option backward.isDefEq.respectTransparency false in
theorem specializeFirst_eq_zero_iff {n d : ℕ}
    {p : MvPolynomial (Fin (n + 1)) ℚ} (hp : p.IsHomogeneous d)
    {t : ℚ} (ht : t ≠ 0) : specializeFirst n t p = 0 ↔ p = 0 := by
  classical
  constructor
  · intro hz
    apply (MvPolynomial.finSuccEquiv ℚ n).injective
    apply Polynomial.ext
    intro i
    simp only [map_zero, Polynomial.coeff_zero]
    by_cases hi : i ≤ d
    · have hdeg : (MvPolynomial.finSuccEquiv ℚ n p).natDegree < d + 1 := by
        have hle := MvPolynomial.natDegree_finSuccEquiv p
        have hle' := MvPolynomial.degreeOf_le_totalDegree p 0
        have htd := hp.totalDegree_le
        omega
      have heval : specializeFirst n t p =
          ∑ k ∈ Finset.range (d + 1),
            MvPolynomial.C (t ^ k) * (MvPolynomial.finSuccEquiv ℚ n p).coeff k := by
        change Polynomial.eval (MvPolynomial.C t) (MvPolynomial.finSuccEquiv ℚ n p) = _
        simpa only [map_pow, mul_comm, AlgEquiv.coe_toAlgHom] using
          (Polynomial.eval_eq_sum_range' hdeg (x := MvPolynomial.C t))
      have hc := congrArg (MvPolynomial.homogeneousComponent (d - i)) hz
      rw [heval, map_sum] at hc
      simp only [MvPolynomial.homogeneousComponent_C_mul] at hc
      have hterm (k : ℕ) (hk : k ∈ Finset.range (d + 1)) :
          MvPolynomial.homogeneousComponent (d - i)
              ((MvPolynomial.finSuccEquiv ℚ n p).coeff k) =
            if k = i then (MvPolynomial.finSuccEquiv ℚ n p).coeff k else 0 := by
        rw [MvPolynomial.homogeneousComponent_of_mem
          (hp.finSuccEquiv_coeff_isHomogeneous k (d-k) (by have := Finset.mem_range.mp hk; omega))]
        have hiff : d - i = d - k ↔ k = i := by
          have := Finset.mem_range.mp hk
          omega
        simp only [hiff]
      have hs : (∑ k ∈ Finset.range (d + 1), MvPolynomial.C (t ^ k) *
          MvPolynomial.homogeneousComponent (d-i)
            ((MvPolynomial.finSuccEquiv ℚ n p).coeff k)) =
          MvPolynomial.C (t ^ i) * (MvPolynomial.finSuccEquiv ℚ n p).coeff i := by
        trans ∑ k ∈ Finset.range (d + 1), MvPolynomial.C (t ^ k) *
          (if k = i then (MvPolynomial.finSuccEquiv ℚ n p).coeff k else 0)
        · apply Finset.sum_congr rfl
          intro k hk
          rw [hterm k hk]
        · simp [Finset.mem_range, Nat.lt_succ_of_le hi]
      rw [hs] at hc
      simpa [ht] using hc
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by
        have hle := MvPolynomial.natDegree_finSuccEquiv p
        have hle' := MvPolynomial.degreeOf_le_totalDegree p 0
        have htd := hp.totalDegree_le
        omega)
  · rintro rfl
    exact map_zero _

theorem specializeFirst_ne_zero {n d : ℕ}
    {p : MvPolynomial (Fin (n + 1)) ℚ} (hp : p.IsHomogeneous d)
    {t : ℚ} (ht : t ≠ 0) (hp0 : p ≠ 0) : specializeFirst n t p ≠ 0 :=
  fun hz => hp0 ((specializeFirst_eq_zero_iff hp ht).mp hz)

theorem specializeFirst_injective (n d : ℕ) {t : ℚ} (ht : t ≠ 0) :
    Function.Injective (fun p : MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℚ d =>
      specializeFirst n t p.val) := by
  intro p q hpq
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply (specializeFirst_eq_zero_iff (p.property.sub q.property) ht).mp
  simpa only [map_sub, sub_eq_zero] using hpq

theorem specializeFirst_eq_aeval (n : ℕ) (t : ℚ) :
    specializeFirst n t =
      MvPolynomial.aeval (Fin.cons (MvPolynomial.C t) MvPolynomial.X) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [specializeFirst, MvPolynomial.finSuccEquiv_X_zero]
  · simp [specializeFirst, MvPolynomial.finSuccEquiv_X_succ]

theorem specializeFirst_totalDegree_le {n d : ℕ}
    {p : MvPolynomial (Fin (n + 1)) ℚ} (hp : p.IsHomogeneous d) (t : ℚ) :
    (specializeFirst n t p).totalDegree ≤ d := by
  classical
  have hdeg : (MvPolynomial.finSuccEquiv ℚ n p).natDegree < d + 1 := by
    have hle := MvPolynomial.natDegree_finSuccEquiv p
    have hle' := MvPolynomial.degreeOf_le_totalDegree p 0
    have htd := hp.totalDegree_le
    omega
  have heval : specializeFirst n t p =
      ∑ k ∈ Finset.range (d + 1),
        MvPolynomial.C (t ^ k) * (MvPolynomial.finSuccEquiv ℚ n p).coeff k := by
    change Polynomial.eval (MvPolynomial.C t) (MvPolynomial.finSuccEquiv ℚ n p) = _
    simpa only [map_pow, mul_comm] using
      (Polynomial.eval_eq_sum_range' hdeg (x := MvPolynomial.C t))
  rw [heval]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k hk
  have hk' : k ≤ d := by simpa using hk
  have hcoeff := (hp.finSuccEquiv_coeff_isHomogeneous k (d-k) (Nat.add_sub_of_le hk')).totalDegree_le
  have hmul := MvPolynomial.totalDegree_mul (MvPolynomial.C (t ^ k))
    ((MvPolynomial.finSuccEquiv ℚ n p).coeff k)
  simp only [MvPolynomial.totalDegree_C, zero_add] at hmul
  omega

theorem eval_specializeFirst {n : ℕ} (t : ℚ) (x : Fin n → ℚ)
    (p : MvPolynomial (Fin (n+1)) ℚ) :
    MvPolynomial.eval x (specializeFirst n t p) =
      MvPolynomial.eval (Fin.cons t x) p := by
  rw [specializeFirst_eq_aeval]
  change MvPolynomial.aeval x (MvPolynomial.aeval _ p) = MvPolynomial.aeval _ p
  rw [MvPolynomial.comp_aeval_apply]
  congr 1
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

#print axioms specializeFirst_totalDegree_le
#print axioms eval_specializeFirst
#print axioms specializeFirst_ne_zero
#print axioms specializeFirst_injective
#print axioms specializeFirst_eq_aeval
#print axioms specializeFirst
#print axioms specializeFirst_eq_zero_iff
#print axioms degree_card
#print axioms jet_multiplicity
#print axioms homogeneousEquiv
#print axioms homogeneousFiniteDimensional
#print axioms homogeneous_finrank
#print axioms finrank_W
#print axioms finrank_six_rows
end CandidateHomogeneous
