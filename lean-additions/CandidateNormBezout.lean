import CandidateNormMatrix

/-! From norms without a common root to an explicit nilpotency exponent.

`nu G p q a a'` is the determinant of the multiplication matrix of the affine linear form
`a * t + a' + ∑ G i * b i` on `F[t][b] / (b i ^ 2 = p i * t ^ 2 + q i)`; it has degree at
most 32. `nB` is its two-variable version.

`pow_eq_zero_of_norms`: let `T` be an `F`-algebra with elements `b i`, `x`, `y` such that
`b i ^ 2 = p i * x ^ 2 + q i * y ^ 2` and `a l * x + a' l * y + ∑ G l i * b i = 0` for all
`l` in a finite index set. If the polynomials `nu (G l) p q (a l) (a' l)` have no common
root in the algebraic closure of `F`, then `y ^ 47 = 0`. -/
namespace CandidateNormBezout

open CandidateNormMatrix Finset
open scoped Polynomial

section Bezout

variable {F : Type*} [Field F] {Λ : Type*} [Fintype Λ]

theorem span_eq_top_of_no_common_root (nu : Λ → F[X])
    (hroot : ∀ t0 : AlgebraicClosure F, ∃ l, Polynomial.aeval t0 (nu l) ≠ 0) :
    Ideal.span (Set.range nu) = ⊤ := by
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (Ideal.span (Set.range nu))).principal
  have hdvd : ∀ l, g ∣ nu l := by
    intro l
    have : nu l ∈ Ideal.span (Set.range nu) := Ideal.subset_span ⟨l, rfl⟩
    rw [hg] at this
    exact Ideal.mem_span_singleton.mp this
  have hdeg : g.degree = 0 := by
    by_contra h
    obtain ⟨t0, ht0⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure F) g h
    obtain ⟨l, hl⟩ := hroot t0
    obtain ⟨w, hw⟩ := hdvd l
    apply hl
    rw [hw, map_mul, ht0, zero_mul]
  rw [hg]
  exact Ideal.span_singleton_eq_top.mpr (Polynomial.isUnit_iff_degree_eq_zero.mpr hdeg)

theorem bounded_bezout (nu : Λ → F[X]) (hdeg : ∀ l, (nu l).natDegree ≤ 32)
    (htop : Ideal.span (Set.range nu) = ⊤) :
    ∃ q : Λ → F[X], (∀ l, (q l).natDegree ≤ 31) ∧ ∑ l, q l * nu l = 1 := by
  classical
  have h1 : (1 : F[X]) ∈ Ideal.span (Set.range nu) := by rw [htop]; exact Submodule.mem_top
  obtain ⟨f, hf⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  have hex : ∃ l0, nu l0 ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hf
  obtain ⟨l0, hl0⟩ := hex
  by_cases hp0 : (nu l0).natDegree = 0
  · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hp0
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hl0
      rw [← hc]; simp
    refine ⟨fun l => if l = l0 then Polynomial.C c⁻¹ else 0, ?_, ?_⟩
    · intro l; dsimp only; split_ifs <;> simp
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [← hc, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1]
  · set p := nu l0 with hp
    let w := ∑ l, (f l / p) * nu l
    have hsum : ∑ l, (f l % p) * nu l + w * p = 1 := by
      rw [← hf]
      simp only [w, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have := EuclideanDomain.div_add_mod (f l) p
      linear_combination (nu l) * this
    have hmod : ∀ l, (f l % p).natDegree ≤ p.natDegree - 1 := fun l =>
      Nat.le_sub_one_of_lt (Polynomial.natDegree_mod_lt _ hp0)
    have hp32 : p.natDegree ≤ 32 := hdeg l0
    have hw : w.natDegree ≤ 31 := by
      by_cases hw0 : w = 0
      · simp [hw0]
      have e1 : (w * p).natDegree = w.natDegree + p.natDegree := Polynomial.natDegree_mul hw0 hl0
      have e2 : w * p = 1 - ∑ l, (f l % p) * nu l := by linear_combination hsum
      have e3 : (1 - ∑ l, (f l % p) * nu l).natDegree ≤ p.natDegree - 1 + 32 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
        exact Polynomial.natDegree_mul_le.trans (add_le_add (hmod l) (hdeg l))
      rw [e2] at e1
      omega
    refine ⟨fun l => f l % p + (if l = l0 then w else 0), ?_, ?_⟩
    · intro l
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ((hmod l).trans (by omega)) ?_)
      split_ifs
      · exact hw
      · simp
    · rw [← hsum]
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rfl

end Bezout

section Norms

variable {F : Type*} [Field F]

/-- The norm in the affine chart, as a polynomial in one variable. -/
noncomputable irreducible_def nu (G p q : Fin 4 → F) (a a' : F) : F[X] :=
  (mulMat4 (fun i => Polynomial.C (G i))
    (fun i => Polynomial.C (p i) * Polynomial.X ^ 2 + Polynomial.C (q i))
    (Polynomial.C a * Polynomial.X + Polynomial.C a')).det

/-- The norm as a polynomial in two variables. -/
noncomputable irreducible_def nB (G p q : Fin 4 → F) (a a' : F) : MvPolynomial (Fin 2) F :=
  (mulMat4 (fun i => MvPolynomial.C (G i))
    (fun i => MvPolynomial.C (p i) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (q i) * MvPolynomial.X 1 ^ 2)
    (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C a' * MvPolynomial.X 1)).det

theorem nu_natDegree_le (G p q : Fin 4 → F) (a a' : F) : (nu G p q a a').natDegree ≤ 32 := by
  rw [nu_def]
  refine natDegree_det_mulMat4_le _ _ _ (fun i => by simp) (fun i => ?_) ?_
  · exact (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_C_mul_X_pow_le _ _)
        (by simp))
  · exact (Polynomial.natDegree_linear_le).trans one_le_two

abbrev KB (F : Type*) [Field F] := FractionRing (MvPolynomial (Fin 2) F)

/-- `x` in the fraction field. -/
noncomputable def xK : KB F := algebraMap (MvPolynomial (Fin 2) F) (KB F) (MvPolynomial.X 0)

/-- `y` in the fraction field. -/
noncomputable def yK : KB F := algebraMap (MvPolynomial (Fin 2) F) (KB F) (MvPolynomial.X 1)

theorem yK_ne_zero : (yK : KB F) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero 1)

theorem algebraMap_C (c : F) :
    algebraMap (MvPolynomial (Fin 2) F) (KB F) (MvPolynomial.C c) = algebraMap F (KB F) c := by
  rw [IsScalarTower.algebraMap_apply F (MvPolynomial (Fin 2) F) (KB F)]; rfl

theorem exists_hom (f : F[X]) (m : ℕ) (hf : f.natDegree ≤ m) :
    ∃ Q : MvPolynomial (Fin 2) F, algebraMap _ (KB F) Q =
      yK ^ m * Polynomial.aeval (xK / yK : KB F) f := by
  refine ⟨∑ i ∈ range (m + 1), MvPolynomial.C (f.coeff i) * MvPolynomial.X 0 ^ i *
    MvPolynomial.X 1 ^ (m - i), ?_⟩
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hf), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hy : (yK : KB F) ≠ 0 := yK_ne_zero
  have hpow : (yK : KB F) ^ m = yK ^ (m - i) * yK ^ i := by
    rw [← pow_add, Nat.sub_add_cancel him]
  simp only [map_mul, map_pow, Algebra.smul_def, algebraMap_C]
  rw [hpow, div_pow]
  change _ * xK ^ i * yK ^ (m - i) = _
  field_simp

theorem algebraMap_nB (G p q : Fin 4 → F) (a a' : F) :
    algebraMap _ (KB F) (nB G p q a a') =
      yK ^ 16 * Polynomial.aeval (xK / yK : KB F) (nu G p q a a') := by
  have hy : (yK : KB F) ≠ 0 := yK_ne_zero
  have h1 := map_det_mulMat4 (algebraMap (MvPolynomial (Fin 2) F) (KB F))
    (fun i => MvPolynomial.C (G i))
    (fun i => MvPolynomial.C (p i) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (q i) * MvPolynomial.X 1 ^ 2)
    (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C a' * MvPolynomial.X 1)
  have h2 := map_det_mulMat4
    ((Polynomial.aeval (xK / yK : KB F) : F[X] →ₐ[F] KB F) : F[X] →+* KB F)
    (fun i => Polynomial.C (G i))
    (fun i => Polynomial.C (p i) * Polynomial.X ^ 2 + Polynomial.C (q i))
    (Polynomial.C a * Polynomial.X + Polynomial.C a')
  rw [nB_def, h1, nu_def]
  rw [RingHom.coe_coe] at h2
  rw [h2, ← det_mulMat4_scale _ _ _ yK hy]
  have hx' : algebraMap (MvPolynomial (Fin 2) F) (KB F) (MvPolynomial.X 0) = xK := rfl
  have hy' : algebraMap (MvPolynomial (Fin 2) F) (KB F) (MvPolynomial.X 1) = yK := rfl
  congr 2
  · funext i
    simp [algebraMap_C]
  · funext i
    simp only [RingHom.coe_coe, map_add, map_mul, map_pow, algebraMap_C, Polynomial.aeval_C,
      Polynomial.aeval_X, hx', hy']
    field_simp
  · simp only [RingHom.coe_coe, map_add, map_mul, algebraMap_C, Polynomial.aeval_C,
      Polynomial.aeval_X, hx', hy']
    field_simp

end Norms

section Core

variable {F : Type*} [Field F] {Λ : Type*} [Fintype Λ] {T : Type*} [CommRing T] [Algebra F T]

omit [Fintype Λ] in
theorem aeval_nB_eq_zero (G p q : Fin 4 → F) (a a' : F) (b : Fin 4 → T) (x y : T)
    (hb : ∀ i, b i ^ 2 = algebraMap F T (p i) * x ^ 2 + algebraMap F T (q i) * y ^ 2)
    (hrel : algebraMap F T a * x + algebraMap F T a' * y +
      ∑ i, algebraMap F T (G i) * b i = 0) :
    MvPolynomial.aeval ![x, y] (nB G p q a a') = 0 := by
  have h := map_det_mulMat4
    ((MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) F →ₐ[F] T) :
      MvPolynomial (Fin 2) F →+* T)
    (fun i => MvPolynomial.C (G i))
    (fun i => MvPolynomial.C (p i) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (q i) * MvPolynomial.X 1 ^ 2)
    (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C a' * MvPolynomial.X 1)
  rw [RingHom.coe_coe] at h
  rw [nB_def, h]
  refine det_mulMat4_eq_zero_of_relation _ _ b _ (fun i => ?_) ?_
  · simp [hb i]
  · simpa using hrel

theorem X_pow_eq_sum (G : Λ → Fin 4 → F) (a a' : Λ → F) (p q : Fin 4 → F)
    (Q : Λ → F[X]) (Qh : Λ → MvPolynomial (Fin 2) F)
    (hQ : ∑ l, Q l * nu (G l) p q (a l) (a' l) = 1)
    (hQh : ∀ l, algebraMap _ (KB F) (Qh l) =
      yK ^ 31 * Polynomial.aeval (xK / yK : KB F) (Q l)) :
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ^ 47 =
      ∑ l, Qh l * nB (G l) p q (a l) (a' l) := by
  apply IsFractionRing.injective (MvPolynomial (Fin 2) F) (KB F)
  rw [map_sum, map_pow]
  have h1 := congrArg (Polynomial.aeval (xK / yK : KB F)) hQ
  simp only [map_sum, map_mul, map_one] at h1
  have e : ∀ l, algebraMap _ (KB F) (Qh l * nB (G l) p q (a l) (a' l)) =
      yK ^ 31 * yK ^ 16 * (Polynomial.aeval (xK / yK : KB F) (Q l) *
        Polynomial.aeval (xK / yK : KB F) (nu (G l) p q (a l) (a' l))) := fun l => by
    rw [map_mul, hQh, algebraMap_nB]; ring
  simp only [e]
  rw [← Finset.mul_sum, h1, mul_one, ← pow_add]
  rfl

theorem pow_eq_zero_of_norms (G : Λ → Fin 4 → F) (a a' : Λ → F) (p q : Fin 4 → F)
    (b : Fin 4 → T) (x y : T)
    (hb : ∀ i, b i ^ 2 = algebraMap F T (p i) * x ^ 2 + algebraMap F T (q i) * y ^ 2)
    (hrel : ∀ l, algebraMap F T (a l) * x + algebraMap F T (a' l) * y +
      ∑ i, algebraMap F T (G l i) * b i = 0)
    (hroot : ∀ t0 : AlgebraicClosure F,
      ∃ l, Polynomial.aeval t0 (nu (G l) p q (a l) (a' l)) ≠ 0) :
    y ^ 47 = 0 := by
  obtain ⟨Q, hQdeg, hQ⟩ := bounded_bezout (fun l => nu (G l) p q (a l) (a' l))
    (fun l => nu_natDegree_le _ _ _ _ _) (span_eq_top_of_no_common_root _ hroot)
  choose Qh hQh using fun l => exists_hom (Q l) 31 (hQdeg l)
  have hid := X_pow_eq_sum G a a' p q Q Qh hQ hQh
  have hφ : ∀ l, MvPolynomial.aeval ![x, y] (nB (G l) p q (a l) (a' l)) = 0 := fun l =>
    aeval_nB_eq_zero (G l) p q (a l) (a' l) b x y hb (hrel l)
  have := congrArg (MvPolynomial.aeval (R := F) ![x, y]) hid
  rw [map_sum] at this
  simp only [map_mul, hφ, mul_zero, Finset.sum_const_zero] at this
  rw [map_pow, MvPolynomial.aeval_X] at this
  exact this

end Core

#print axioms X_pow_eq_sum
#print axioms pow_eq_zero_of_norms

end CandidateNormBezout
