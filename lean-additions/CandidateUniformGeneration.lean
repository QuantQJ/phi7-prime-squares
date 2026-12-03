import CandidateNormBezout

/-! An explicit generation degree for four quadrics and two linear forms.

Six variables `X 0, …, X 5` over a field `F`. Let `I` be an ideal containing
`X i ^ 2 - (p i * X 4 ^ 2 + q i * X 5 ^ 2)` for `i < 4` and two linear forms with
coefficient vectors `c`, `d`. Assume these equations have no common zero other than the
origin in the algebraic closure of `F`, and that `F` has 17 distinct elements. Then

* `pow_eq_zero_all`: `X j ^ 94` lies in `I` for every `j` (`X 4 ^ 47` and `X 5 ^ 47` do);
* `monomial_mem_of_degree`: every monomial of degree at least 559 lies in `I`.

The number 559 does not depend on `p`, `q`, `c`, `d`. -/
namespace CandidateUniformGeneration

open CandidateNormMatrix CandidateNormBezout Finset
open scoped Polynomial

section Roots

variable {F : Type*} [Field F]

theorem aeval_nu {E : Type*} [Field E] [Algebra F E] (G p q : Fin 4 → F) (a a' : F) (t0 : E)
    (β : Fin 4 → E)
    (hβ : ∀ i, β i ^ 2 = algebraMap F E (p i) * t0 ^ 2 + algebraMap F E (q i)) :
    Polynomial.aeval t0 (nu G p q a a') =
      (mulMat4 (fun i => algebraMap F E (G i)) (fun i => β i ^ 2)
        (algebraMap F E a * t0 + algebraMap F E a')).det := by
  have h := map_det_mulMat4 ((Polynomial.aeval t0 : F[X] →ₐ[F] E) : F[X] →+* E)
    (fun i => Polynomial.C (G i))
    (fun i => Polynomial.C (p i) * Polynomial.X ^ 2 + Polynomial.C (q i))
    (Polynomial.C a * Polynomial.X + Polynomial.C a')
  rw [RingHom.coe_coe] at h
  rw [nu_def, h]
  have e1 : (fun i => (Polynomial.aeval t0) (Polynomial.C (G i))) =
      fun i => algebraMap F E (G i) := by funext i; simp
  have e2 : (fun i => (Polynomial.aeval t0)
      (Polynomial.C (p i) * Polynomial.X ^ 2 + Polynomial.C (q i))) = fun i => β i ^ 2 := by
    funext i; simp [hβ i]
  have e3 : (Polynomial.aeval t0) (Polynomial.C a * Polynomial.X + Polynomial.C a') =
      algebraMap F E a * t0 + algebraMap F E a' := by simp
  rw [e1, e2, e3]

/-- If no point `(s, t0)` with `s i ^ 2 = p i * t0 ^ 2 + q i` satisfies both affine
relations, the norms of the pencil at 17 distinct parameters have no common root. -/
theorem no_common_root (G0 G1 p q : Fin 4 → F) (a0 a1 a0' a1' : F) (lam : Fin 17 → F)
    (hlam : Function.Injective lam)
    (hpt : ∀ (s : Fin 4 → AlgebraicClosure F) (t0 : AlgebraicClosure F),
      (∀ i, s i ^ 2 = algebraMap F _ (p i) * t0 ^ 2 + algebraMap F _ (q i)) →
      algebraMap F _ a0 * t0 + algebraMap F _ a0' + ∑ i, algebraMap F _ (G0 i) * s i = 0 →
      algebraMap F _ a1 * t0 + algebraMap F _ a1' + ∑ i, algebraMap F _ (G1 i) * s i = 0 →
      False)
    (t0 : AlgebraicClosure F) :
    ∃ l, Polynomial.aeval t0 (nu (fun i => G0 i + lam l * G1 i) p q (a0 + lam l * a1)
      (a0' + lam l * a1')) ≠ 0 := by
  by_contra hall
  push Not at hall
  choose β hβ using fun i : Fin 4 => IsAlgClosed.exists_pow_nat_eq
    (algebraMap F (AlgebraicClosure F) (p i) * t0 ^ 2 + algebraMap F _ (q i)) (n := 2)
    (by norm_num)
  have hsign : ∀ l, ∃ e : Fin 4 → Bool,
      algebraMap F (AlgebraicClosure F) (a0 + lam l * a1) * t0 +
        algebraMap F _ (a0' + lam l * a1') +
        ∑ i, sgn (e i) * (algebraMap F _ (G0 i + lam l * G1 i) * β i) = 0 := by
    intro l
    have h := hall l
    rw [aeval_nu _ p q _ _ t0 β hβ] at h
    exact exists_sign_of_det_eq_zero _ β _ h
  choose e he using hsign
  obtain ⟨l, l', hne, hee⟩ := Fintype.exists_ne_map_eq_of_card_lt e (by simp)
  have h1 := he l
  have h2 := he l'
  rw [← hee] at h2
  set s : Fin 4 → AlgebraicClosure F := fun i => sgn (e l i) * β i with hs
  have hs2 : ∀ i, s i ^ 2 = algebraMap F _ (p i) * t0 ^ 2 + algebraMap F _ (q i) := by
    intro i
    rw [← hβ i, hs]
    simp only [mul_pow]
    unfold sgn
    split_ifs <;> ring
  set H0 := algebraMap F (AlgebraicClosure F) a0 * t0 + algebraMap F _ a0' +
    ∑ i, algebraMap F _ (G0 i) * s i with hH0
  set H1 := algebraMap F (AlgebraicClosure F) a1 * t0 + algebraMap F _ a1' +
    ∑ i, algebraMap F _ (G1 i) * s i with hH1
  have expand : ∀ m : Fin 17, algebraMap F (AlgebraicClosure F) (a0 + lam m * a1) * t0 +
        algebraMap F _ (a0' + lam m * a1') +
        ∑ i, sgn (e l i) * (algebraMap F _ (G0 i + lam m * G1 i) * β i) =
      H0 + algebraMap F _ (lam m) * H1 := by
    intro m
    have hsum : ∑ i, sgn (e l i) * (algebraMap F (AlgebraicClosure F) (G0 i + lam m * G1 i) * β i) =
        ∑ i, algebraMap F _ (G0 i) * s i +
          algebraMap F _ (lam m) * ∑ i, algebraMap F _ (G1 i) * s i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hs, map_add, map_mul]; ring
    rw [hsum, hH0, hH1, map_add, map_add, map_mul, map_mul]
    ring
  rw [expand] at h1 h2
  have hdiff : (algebraMap F (AlgebraicClosure F) (lam l) - algebraMap F _ (lam l')) * H1 = 0 := by
    linear_combination h1 - h2
  have hl : algebraMap F (AlgebraicClosure F) (lam l) - algebraMap F _ (lam l') ≠ 0 := by
    rw [← map_sub]
    exact (map_ne_zero _).mpr (sub_ne_zero.mpr (hlam.ne hne))
  have hH1z : H1 = 0 := (mul_eq_zero.mp hdiff).resolve_left hl
  have hH0z : H0 = 0 := by rw [hH1z, mul_zero, add_zero] at h1; exact h1
  exact hpt s t0 hs2 hH0z hH1z

end Roots

section Core

variable {F : Type*} [Field F] {T : Type*} [CommRing T] [Algebra F T]

local notation "aT" => algebraMap F T
local notation "aC" => algebraMap F (AlgebraicClosure F)

theorem core (p q cb db : Fin 4 → F) (cx dx cy dy : F) (lam : Fin 17 → F)
    (hlam : Function.Injective lam)
    (hzero : ∀ (s : Fin 4 → AlgebraicClosure F) (t0 : AlgebraicClosure F),
      (∀ i, s i ^ 2 = aC (p i) * t0 ^ 2 + aC (q i)) →
      aC cx * t0 + aC cy + ∑ i, aC (cb i) * s i = 0 →
      aC dx * t0 + aC dy + ∑ i, aC (db i) * s i = 0 → False)
    (b : Fin 4 → T) (x y : T)
    (hb : ∀ i, b i ^ 2 = aT (p i) * x ^ 2 + aT (q i) * y ^ 2)
    (hc : aT cx * x + aT cy * y + ∑ i, aT (cb i) * b i = 0)
    (hd : aT dx * x + aT dy * y + ∑ i, aT (db i) * b i = 0) : y ^ 47 = 0 := by
  refine pow_eq_zero_of_norms (fun l i => cb i + lam l * db i) (fun l => cx + lam l * dx)
    (fun l => cy + lam l * dy) p q b x y hb (fun l => ?_)
    (no_common_root cb db p q cx dx cy dy lam hlam hzero)
  simp only [map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  linear_combination hc + aT (lam l) * hd

/-- The first four of the six indices. -/
abbrev e4 (i : Fin 4) : Fin 6 := i.castLE (by norm_num)

theorem e4_0 : e4 0 = 0 := rfl
theorem e4_1 : e4 1 = 1 := rfl
theorem e4_2 : e4 2 = 2 := rfl
theorem e4_3 : e4 3 = 3 := rfl

theorem pow_eq_zero_all (p q : Fin 4 → F) (c d : Fin 6 → F) (lam : Fin 17 → F)
    (hlam : Function.Injective lam)
    (hzero : ∀ z : Fin 6 → AlgebraicClosure F,
      (∀ i, z (e4 i) ^ 2 = aC (p i) * z 4 ^ 2 + aC (q i) * z 5 ^ 2) →
      ∑ j, aC (c j) * z j = 0 → ∑ j, aC (d j) * z j = 0 → z = 0)
    (β : Fin 6 → T)
    (hβ : ∀ i, β (e4 i) ^ 2 = aT (p i) * β 4 ^ 2 + aT (q i) * β 5 ^ 2)
    (hc : ∑ j, aT (c j) * β j = 0) (hd : ∑ j, aT (d j) * β j = 0) (j : Fin 6) :
    β j ^ 94 = 0 := by
  rw [Fin.sum_univ_six] at hc hd
  have h5 : β 5 ^ 47 = 0 := by
    refine core p q (fun i => c (e4 i)) (fun i => d (e4 i)) (c 4) (d 4) (c 5) (d 5) lam hlam
      ?_ (fun i => β (e4 i)) (β 4) (β 5) hβ ?_ ?_
    · intro s t0 hs h1 h2
      rw [Fin.sum_univ_four] at h1 h2
      have hz := hzero ![s 0, s 1, s 2, s 3, t0, 1] ?_ ?_ ?_
      · have := congrFun hz 5
        simp at this
      · intro i
        fin_cases i
        · change (![s 0, s 1, s 2, s 3, t0, 1] : Fin 6 → AlgebraicClosure F) 0 ^ 2 = _
          simpa using hs 0
        · change (![s 0, s 1, s 2, s 3, t0, 1] : Fin 6 → AlgebraicClosure F) 1 ^ 2 = _
          simpa using hs 1
        · change (![s 0, s 1, s 2, s 3, t0, 1] : Fin 6 → AlgebraicClosure F) 2 ^ 2 = _
          simpa using hs 2
        · change (![s 0, s 1, s 2, s 3, t0, 1] : Fin 6 → AlgebraicClosure F) 3 ^ 2 = _
          simpa using hs 3
      · rw [Fin.sum_univ_six]
        simp only [e4_0, e4_1, e4_2, e4_3] at h1
        simp
        linear_combination h1
      · rw [Fin.sum_univ_six]
        simp only [e4_0, e4_1, e4_2, e4_3] at h2
        simp
        linear_combination h2
    · rw [Fin.sum_univ_four]; simp only [e4_0, e4_1, e4_2, e4_3]; linear_combination hc
    · rw [Fin.sum_univ_four]; simp only [e4_0, e4_1, e4_2, e4_3]; linear_combination hd
  have h4 : β 4 ^ 47 = 0 := by
    refine core q p (fun i => c (e4 i)) (fun i => d (e4 i)) (c 5) (d 5) (c 4) (d 4) lam hlam
      ?_ (fun i => β (e4 i)) (β 5) (β 4) (fun i => by rw [hβ i]; ring) ?_ ?_
    · intro s t0 hs h1 h2
      rw [Fin.sum_univ_four] at h1 h2
      have hz := hzero ![s 0, s 1, s 2, s 3, 1, t0] ?_ ?_ ?_
      · have := congrFun hz 4
        simp at this
      · intro i
        fin_cases i
        · change (![s 0, s 1, s 2, s 3, 1, t0] : Fin 6 → AlgebraicClosure F) 0 ^ 2 = _
          simpa [add_comm] using hs 0
        · change (![s 0, s 1, s 2, s 3, 1, t0] : Fin 6 → AlgebraicClosure F) 1 ^ 2 = _
          simpa [add_comm] using hs 1
        · change (![s 0, s 1, s 2, s 3, 1, t0] : Fin 6 → AlgebraicClosure F) 2 ^ 2 = _
          simpa [add_comm] using hs 2
        · change (![s 0, s 1, s 2, s 3, 1, t0] : Fin 6 → AlgebraicClosure F) 3 ^ 2 = _
          simpa [add_comm] using hs 3
      · rw [Fin.sum_univ_six]
        simp only [e4_0, e4_1, e4_2, e4_3] at h1
        simp
        linear_combination h1
      · rw [Fin.sum_univ_six]
        simp only [e4_0, e4_1, e4_2, e4_3] at h2
        simp
        linear_combination h2
    · rw [Fin.sum_univ_four]; simp only [e4_0, e4_1, e4_2, e4_3]; linear_combination hc
    · rw [Fin.sum_univ_four]; simp only [e4_0, e4_1, e4_2, e4_3]; linear_combination hd
  have hq : ∀ i, β (e4 i) ^ 94 = 0 := by
    intro i
    have e : β (e4 i) ^ 94 = (β (e4 i) ^ 2) ^ 47 := by rw [← pow_mul]
    rw [e, hβ i]
    have ha : (aT (p i) * β 4 ^ 2) ^ 24 ∈ (⊥ : Ideal T) := by
      have : (aT (p i) * β 4 ^ 2) ^ 24 = aT (p i) ^ 24 * β 4 * β 4 ^ 47 := by ring
      rw [this, h4, mul_zero]; exact Ideal.zero_mem _
    have hb : (aT (q i) * β 5 ^ 2) ^ 24 ∈ (⊥ : Ideal T) := by
      have : (aT (q i) * β 5 ^ 2) ^ 24 = aT (q i) ^ 24 * β 5 * β 5 ^ 47 := by ring
      rw [this, h5, mul_zero]; exact Ideal.zero_mem _
    exact Ideal.mem_bot.mp ((⊥ : Ideal T).add_pow_mem_of_pow_mem_of_le ha hb (by norm_num))
  have h47 : ∀ t : T, t ^ 47 = 0 → t ^ 94 = 0 := fun t ht => by
    rw [show 94 = 47 + 47 from rfl, pow_add, ht, mul_zero]
  fin_cases j
  · exact hq 0
  · exact hq 1
  · exact hq 2
  · exact hq 3
  · exact h47 _ h4
  · exact h47 _ h5

end Core

section Monomials

open MvPolynomial

variable {F : Type*} [Field F]

/-- **Uniform generation degree.** -/
theorem monomial_mem_of_degree (I : Ideal (MvPolynomial (Fin 6) F)) (p q : Fin 4 → F)
    (c d : Fin 6 → F) (lam : Fin 17 → F) (hlam : Function.Injective lam)
    (hzero : ∀ z : Fin 6 → AlgebraicClosure F,
      (∀ i, z (e4 i) ^ 2 = algebraMap F _ (p i) * z 4 ^ 2 + algebraMap F _ (q i) * z 5 ^ 2) →
      ∑ j, algebraMap F _ (c j) * z j = 0 → ∑ j, algebraMap F _ (d j) * z j = 0 → z = 0)
    (hq : ∀ i, X (e4 i) ^ 2 - (C (p i) * X 4 ^ 2 + C (q i) * X 5 ^ 2) ∈ I)
    (hc : ∑ j, C (c j) * X j ∈ I) (hd : ∑ j, C (d j) * X j ∈ I)
    (μ : Fin 6 →₀ ℕ) (hμ : 559 ≤ μ.degree) : monomial μ (1 : F) ∈ I := by
  classical
  let mk : MvPolynomial (Fin 6) F →+* MvPolynomial (Fin 6) F ⧸ I := Ideal.Quotient.mk I
  have halg : ∀ a : F, algebraMap F (MvPolynomial (Fin 6) F ⧸ I) a = mk (C a) := fun a => rfl
  have hpow : ∀ j, (X j : MvPolynomial (Fin 6) F) ^ 94 ∈ I := by
    intro j
    have := pow_eq_zero_all (T := MvPolynomial (Fin 6) F ⧸ I) p q c d lam hlam hzero
      (fun j => mk (X j)) ?_ ?_ ?_ j
    · rw [← map_pow] at this
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    · intro i
      have := Ideal.Quotient.eq_zero_iff_mem.mpr (hq i)
      simp only [halg, ← map_pow, ← map_mul, ← map_add]
      rw [← sub_eq_zero, ← map_sub]
      exact this
    · simp only [halg, ← map_mul, ← map_sum]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hc
    · simp only [halg, ← map_mul, ← map_sum]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hd
  have hex : ∃ j, 94 ≤ μ j := by
    by_contra hcon
    push Not at hcon
    have hle : μ.degree ≤ 558 := by
      rw [Finsupp.degree_eq_sum]
      calc ∑ j, μ j ≤ ∑ _j : Fin 6, 93 := Finset.sum_le_sum fun j _ => by
            have := hcon j; omega
        _ = 558 := by simp
    omega
  obtain ⟨j, hj⟩ := hex
  have hsplit : μ = (μ - Finsupp.single j 94) + Finsupp.single j 94 := by
    ext i
    by_cases hi : i = j
    · subst hi; simp [Nat.sub_add_cancel hj]
    · simp [Ne.symm hi]
  have : monomial μ (1 : F) = monomial (μ - Finsupp.single j 94) 1 * X j ^ 94 := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, ← hsplit]
  rw [this]
  exact I.mul_mem_left _ (hpow j)

end Monomials

#print axioms no_common_root
#print axioms pow_eq_zero_all
#print axioms monomial_mem_of_degree

end CandidateUniformGeneration
