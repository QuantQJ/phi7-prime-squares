import CandidateEliminantPolynomial

/-! The eliminant in the rational alpha coordinates.

The manuscript's auxiliary forms are `G(α, β) = ∑ j, c j (α) * β j` with `c j` rational
polynomials, homogeneous of degree `e`, in the six power-basis coordinates of `α`; the
curve equations become `A i * b i ^ 2 = s + t * r i` after passing to the conjugates
`A i = ∑ j, α j * r i ^ j`, `b i = ∑ j, β j * r i ^ j` in a field `k` containing six
distinct `r i`.

`exists_rational_eliminant`: if some `2 × 2` minor of the coefficient rows `c`, `d` is a
nonzero polynomial, there is a nonzero homogeneous polynomial `R` with rational
coefficients in the alpha coordinates that vanishes at every rational `α` for which some
rational `β ≠ 0` satisfies the curve equations and both auxiliary relations. -/
namespace CandidateRationalEliminant

open MvPolynomial Finset CandidateGenericEliminant CandidateLexValuation
  CandidateEliminantPolynomial

section Substitution

variable {k : Type*} [Field k]

/-- The linear substitution `X i ↦ ∑ j, M i j * X j`. -/
noncomputable def sub (M : Matrix (Fin 6) (Fin 6) k) :
    MvPolynomial (Fin 6) k →ₐ[k] MvPolynomial (Fin 6) k :=
  aeval (fun i => ∑ j, C (M i j) * X j)

theorem sub_comp (M N : Matrix (Fin 6) (Fin 6) k) (p : MvPolynomial (Fin 6) k) :
    sub M (sub N p) = sub (N * M) p := by
  have h : (sub M).comp (sub N) = sub (N * M) := by
    apply algHom_ext
    intro i
    simp only [sub, AlgHom.comp_apply, aeval_X, map_sum, map_mul, aeval_C, algebraMap_eq,
      Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
  exact AlgHom.congr_fun h p

theorem sub_one (p : MvPolynomial (Fin 6) k) : sub (1 : Matrix (Fin 6) (Fin 6) k) p = p := by
  have h : sub (1 : Matrix (Fin 6) (Fin 6) k) = AlgHom.id k _ := by
    apply algHom_ext
    intro i
    simp [sub, Matrix.one_apply, apply_ite (C : k → MvPolynomial (Fin 6) k)]
  rw [h]; rfl

theorem eval_sub (M : Matrix (Fin 6) (Fin 6) k) (x : Fin 6 → k) (p : MvPolynomial (Fin 6) k) :
    eval x (sub M p) = eval (M.mulVec x) p := by
  have h : (eval x : MvPolynomial (Fin 6) k →+* k).comp (sub M).toRingHom =
      eval (M.mulVec x) := by
    apply ringHom_ext
    · intro a; simp [sub]
    · intro i; simp [sub, Matrix.mulVec, dotProduct]
  exact RingHom.congr_fun h p

theorem sub_isHomogeneous (M : Matrix (Fin 6) (Fin 6) k) {p : MvPolynomial (Fin 6) k} {n : ℕ}
    (h : p.IsHomogeneous n) : (sub M p).IsHomogeneous n := by
  have := h.aeval (fun i => ∑ j, C (M i j) * X j) (n := 1)
    (fun i => IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_C _ _).mul (isHomogeneous_X _ j))
  simpa [sub] using this

end Substitution

section Descent

variable {k : Type*} [Field k] [Algebra ℚ k] {σ : Type*}

/-- A nonzero form over `k` has a nonzero rational form of the same degree vanishing at
every rational point where it vanishes. -/
theorem descend (R1 : MvPolynomial σ k) (hne : R1 ≠ 0) (N : ℕ) (hh : R1.IsHomogeneous N) :
    ∃ R : MvPolynomial σ ℚ, R ≠ 0 ∧ R.IsHomogeneous N ∧
      ∀ a : σ → ℚ, eval (fun i => algebraMap ℚ k (a i)) R1 = 0 → eval a R = 0 := by
  classical
  obtain ⟨m, hm⟩ := ne_zero_iff.mp hne
  obtain ⟨lam, hlam⟩ : ∃ lam : Module.Dual ℚ k, lam (R1.coeff m) ≠ 0 := by
    by_contra h
    push Not at h
    exact hm ((Module.forall_dual_apply_eq_zero_iff ℚ _).mp h)
  let R : MvPolynomial σ ℚ := ∑ d ∈ R1.support, monomial d (lam (R1.coeff d))
  have hcoeff : ∀ d, R.coeff d = lam (R1.coeff d) := by
    intro d
    simp only [R, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.mp h, map_zero]
  refine ⟨R, ?_, ?_, ?_⟩
  · intro h0
    apply hlam
    rw [← hcoeff, h0]; simp
  · intro d hd
    apply hh
    intro h0
    apply hd
    rw [hcoeff, h0, map_zero]
  · intro a ha
    have : eval a R = lam (eval (fun i => algebraMap ℚ k (a i)) R1) := by
      have e1 : eval a R = ∑ d ∈ R1.support, lam (R1.coeff d) * ∏ i ∈ d.support, a i ^ d i := by
        simp only [R, map_sum, eval_monomial]; rfl
      rw [e1, eval_eq, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      have : R1.coeff d * ∏ i ∈ d.support, algebraMap ℚ k (a i) ^ d i =
          (∏ i ∈ d.support, a i ^ d i) • R1.coeff d := by
        rw [Algebra.smul_def, map_prod, mul_comm]; simp
      rw [this, map_smul, smul_eq_mul, mul_comm]
    rw [this, ha, map_zero]

end Descent

section Minor

/-- Rows that are linearly independent over the fraction field have a nonzero `2 × 2`
minor. -/
theorem exists_minor_ne_zero {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] (c d : Fin 6 → A)
    (h : LinearIndependent K ![fun j => algebraMap A K (c j), fun j => algebraMap A K (d j)]) :
    ∃ m n, c m * d n - c n * d m ≠ 0 := by
  by_contra hall
  push Not at hall
  rw [LinearIndependent.pair_iff] at h
  by_cases hc : ∃ n, c n ≠ 0
  · obtain ⟨n, hn⟩ := hc
    have := (h (algebraMap A K (d n)) (-algebraMap A K (c n)) (by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have := congrArg (algebraMap A K) (hall j n)
      simp only [map_sub, map_mul, map_zero] at this
      linear_combination this)).2
    exact hn ((IsFractionRing.injective A K) (by simpa using this))
  · push Not at hc
    have := (h 1 0 (by funext j; simp [hc j])).1
    exact one_ne_zero this

end Minor

section Main

universe u

variable (k : Type u) [Field k] [Algebra ℚ k]

/-- **The eliminant in rational coordinates.** -/
theorem exists_rational_eliminant (r : Fin 6 → k) (hr : Function.Injective r) (e : ℕ)
    (c d : Fin 6 → MvPolynomial (Fin 6) ℚ)
    (hc : ∀ j, (c j).IsHomogeneous e) (hd : ∀ j, (d j).IsHomogeneous e)
    (m n : Fin 6) (hminor : c m * d n - c n * d m ≠ 0) :
    ∃ (N : ℕ) (R : MvPolynomial (Fin 6) ℚ),
      N ≤ max 1 e * Fintype.card (Cols genDegree) ∧ R ≠ 0 ∧ R.IsHomogeneous N ∧
      ∀ a β : Fin 6 → ℚ, β ≠ 0 →
        (∃ s t : k, ∀ i, (∑ j, algebraMap ℚ k (a j) * r i ^ (j : ℕ)) *
          (∑ j, algebraMap ℚ k (β j) * r i ^ (j : ℕ)) ^ 2 = s + t * r i) →
        ∑ j, eval a (c j) * β j = 0 → ∑ j, eval a (d j) * β j = 0 → eval a R = 0 := by
  classical
  let V : Matrix (Fin 6) (Fin 6) k := Matrix.vandermonde r
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hr)
  let W : Matrix (Fin 6) (Fin 6) k := V⁻¹
  have hVW : V * W = 1 := Matrix.mul_nonsing_inv V hdet
  have hWV : W * V = 1 := Matrix.nonsing_inv_mul V hdet
  let ι : ℚ →+* k := algebraMap ℚ k
  let hat : MvPolynomial (Fin 6) ℚ →+* P k := (sub W).toRingHom.comp (map ι)
  have hat_apply : ∀ p, hat p = sub W (map ι p) := fun _ => rfl
  have hat_hom : ∀ p : MvPolynomial (Fin 6) ℚ, p.IsHomogeneous e → (hat p).IsHomogeneous e :=
    fun p hp => sub_isHomogeneous W (hp.map ι)
  have hat_inj : ∀ p, hat p = 0 → p = 0 := by
    intro p hp
    have h1 := congrArg (sub V) hp
    rw [hat_apply, sub_comp, hWV, sub_one, map_zero] at h1
    exact map_injective ι ι.injective (by simpa using h1)
  let tr : (Fin 6 → MvPolynomial (Fin 6) ℚ) → Fin 6 → P k :=
    fun g i => ∑ j, C (W j i) * hat (g j)
  have tr_hom : ∀ g : Fin 6 → MvPolynomial (Fin 6) ℚ, (∀ j, (g j).IsHomogeneous e) →
      ∀ i, (tr g i).IsHomogeneous e := by
    intro g hg i
    refine IsHomogeneous.sum _ _ _ fun j _ => ?_
    simpa using (isHomogeneous_C _ (W j i)).mul (hat_hom _ (hg j))
  have recover : ∀ (g : Fin 6 → MvPolynomial (Fin 6) ℚ) (mm : Fin 6),
      ∑ i, C (V i mm) * tr g i = hat (g mm) := by
    intro g mm
    simp only [tr, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ j, ∑ i, C (V i mm) * (C (W j i) * hat (g j)) =
        C ((W * V) j mm) * hat (g j) := by
      intro j
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul]; ring
    simp only [h1, hWV, Matrix.one_apply]
    simp [apply_ite (C : k → P k)]
  let al : P k →+* RatField 6 k := algebraMap (P k) (RatField 6 k)
  have hcd : ∀ x y : RatField 6 k,
      (x • fun j => algebraMap (P k) (RatField 6 k) (tr c j)) +
        (y • fun j => algebraMap (P k) (RatField 6 k) (tr d j)) = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    have h1 : ∀ i, x * al (tr c i) + y * al (tr d i) = 0 := fun i => by
      simpa using congrFun hxy i
    have hx : ∀ mm, x * al (hat (c mm)) + y * al (hat (d mm)) = 0 := by
      intro mm
      rw [← recover c mm, ← recover d mm]
      simp only [map_sum, map_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      linear_combination al (C (V i mm)) * h1 i
    have hmin : al (hat (c m)) * al (hat (d n)) - al (hat (c n)) * al (hat (d m)) ≠ 0 := by
      have e : al (hat (c m)) * al (hat (d n)) - al (hat (c n)) * al (hat (d m)) =
          al (hat (c m * d n - c n * d m)) := by simp only [map_sub, map_mul]
      rw [e]
      intro h0
      exact hminor (hat_inj _ (IsFractionRing.injective (P k) (RatField 6 k)
        (h0.trans (map_zero _).symm)))
    constructor
    · have : x * (al (hat (c m)) * al (hat (d n)) - al (hat (c n)) * al (hat (d m))) = 0 := by
        linear_combination al (hat (d n)) * hx m - al (hat (d m)) * hx n
      exact (mul_eq_zero.mp this).resolve_right hmin
    · have : y * (al (hat (c m)) * al (hat (d n)) - al (hat (c n)) * al (hat (d m))) = 0 := by
        linear_combination al (hat (c m)) * hx n - al (hat (c n)) * hx m
      exact (mul_eq_zero.mp this).resolve_right hmin
  obtain ⟨row, -, h⟩ := exists_generic_eliminant k r hr e (tr c) (tr d)
    (tr_hom c hc) (tr_hom d hd) hcd
  generalize Matrix.det (Matrix.of fun ρ (s : Cols genDegree) =>
    (monomial (row ρ).1 (1 : P k) * formsP k r (tr c) (tr d) (row ρ).2).coeff s.1) = R0 at h
  obtain ⟨hne, hhom, hvan⟩ := h
  have hR1 : sub V R0 ≠ 0 := by
    intro h0
    have := congrArg (sub W) h0
    rw [sub_comp, hVW, sub_one, map_zero] at this
    exact hne this
  obtain ⟨R, hRne, hRhom, hR⟩ := descend (sub V R0) hR1 _ (sub_isHomogeneous V hhom)
  refine ⟨_, R, sum_rowDeg_le e row, hRne, hRhom, ?_⟩
  intro a β hβ ⟨s, t, hst⟩ hca hda
  apply hR
  rw [eval_sub]
  have hmv : ∀ (x : Fin 6 → ℚ) (i : Fin 6), V.mulVec (fun j => ι (x j)) i =
      ∑ j, algebraMap ℚ k (x j) * r i ^ (j : ℕ) := by
    intro x i
    simp only [V, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hback : ∀ x : Fin 6 → k, W.mulVec (V.mulVec x) = x := by
    intro x; rw [Matrix.mulVec_mulVec, hWV, Matrix.one_mulVec]
  have hev : ∀ p : MvPolynomial (Fin 6) ℚ,
      eval (V.mulVec fun j => ι (a j)) (hat p) = ι (eval a p) := by
    intro p
    rw [hat_apply, eval_sub, hback, eval_map]
    have := eval₂_comp_left ι (RingHom.id ℚ) a p
    rw [RingHom.comp_id] at this
    exact this.symm
  have hl : ∀ g : Fin 6 → MvPolynomial (Fin 6) ℚ, ∑ j, eval a (g j) * β j = 0 →
      eval₂ (eval (V.mulVec fun j => ι (a j))) (V.mulVec fun j => ι (β j)) (lin (tr g)) = 0 := by
    intro g hg
    simp only [lin, tr, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, map_sum, map_mul, eval_C, hev,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    have h2 : ∀ j, ∑ i, W j i * ι (eval a (g j)) * V.mulVec (fun j => ι (β j)) i =
        ι (eval a (g j)) * ι (β j) := by
      intro j
      have := congrFun (hback fun j => ι (β j)) j
      simp only [Matrix.mulVec, dotProduct] at this ⊢
      rw [← this, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp only [h2]
    rw [← map_zero ι, ← hg, map_sum]
    simp only [map_mul]
  refine hvan k (eval (V.mulVec fun j => ι (a j))) (V.mulVec fun j => ι (β j)) ?_ ?_
  · intro h0
    apply hβ
    have := hback fun j => ι (β j)
    rw [h0, Matrix.mulVec_zero] at this
    funext j
    exact ι.injective ((congrFun this j).symm.trans (map_zero ι).symm)
  · intro κ
    rcases κ with i | i
    · simp only [formsP, Sum.elim_inl, quadAt, eval₂_sub, eval₂_mul, eval₂_C, eval₂_pow,
        eval₂_X, map_mul, map_sub, eval_C, eval_X]
      have h1 := hst (i.castLE (by norm_num))
      have h4 := hst 4
      have h5 := hst 5
      rw [← hmv a, ← hmv β] at h1 h4 h5
      linear_combination (r 5 - r 4) * h1 - (r 5 - r (i.castLE (by norm_num))) * h4 -
        (r (i.castLE (by norm_num)) - r 4) * h5
    · simp only [formsP, Sum.elim_inr]
      split_ifs
      · exact hl c hca
      · exact hl d hda

end Main

#print axioms exists_rational_eliminant
#print axioms exists_minor_ne_zero

end CandidateRationalEliminant
