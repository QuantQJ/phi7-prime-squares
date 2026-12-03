import CandidateEliminationDeterminant

/-! Nonvanishing of the determinant eliminant from the absence of common zeros.

Let `g k` be homogeneous forms over a field `F` with no common zero other than the origin
in any extension field of `F`. Then

* `exists_pow_mem_of_no_zero`: a power of every variable lies in the ideal of the `g k`;
* `exists_degree_monomial_mem`: every monomial of a suitable degree `D` lies in that ideal;
* `mem_span_slice`: a form of degree `D` in the ideal is an `F`-combination of the
  products `monomial * g k` of degree `D`;
* `exists_eliminant_ne_zero`: for that `D`, some choice of rows `monomial * g k` of degree
  `D` gives a coefficient matrix with nonzero determinant. -/
namespace CandidateEliminantNonvanishing

open MvPolynomial Finset

universe u v

section Nullstellensatz

variable {F : Type u} [Field F] {σ : Type v}

theorem exists_pow_mem_of_no_zero (I : Ideal (MvPolynomial σ F))
    (h : ∀ (E : Type (max u v)) [Field E] [Algebra F E] (y : σ → E),
      (∀ p ∈ I, aeval y p = 0) → y = 0) (j : σ) :
    ∃ N : ℕ, (X j : MvPolynomial σ F) ^ N ∈ I := by
  by_contra hne
  have hrad : (X j : MvPolynomial σ F) ∉ I.radical := hne
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf] at hrad
  push Not at hrad
  obtain ⟨J, ⟨hIJ, hJ⟩, hXJ⟩ := hrad
  let Q := MvPolynomial σ F ⧸ J
  let E := FractionRing Q
  let φ : MvPolynomial σ F →ₐ[F] E :=
    (IsScalarTower.toAlgHom F Q E).comp (Ideal.Quotient.mkₐ F J)
  have hφ : ∀ p, aeval (fun i => φ (X i)) p = φ p := by
    intro p
    have : aeval (fun i => φ (X i)) = φ := by
      apply MvPolynomial.algHom_ext
      intro i; simp
    rw [this]
  have hy := h E (fun i => φ (X i)) (fun p hp => by
    rw [hφ]
    have : Ideal.Quotient.mk J p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ hp)
    show algebraMap Q E (Ideal.Quotient.mk J p) = 0
    rw [this, map_zero])
  have hj : φ (X j) = 0 := congrFun hy j
  have hj' : algebraMap Q E (Ideal.Quotient.mk J (X j)) = 0 := hj
  have := (IsFractionRing.injective Q E) (hj'.trans (map_zero _).symm)
  exact hXJ (Ideal.Quotient.eq_zero_iff_mem.mp this)

theorem exists_degree_monomial_mem [Fintype σ] (I : Ideal (MvPolynomial σ F))
    (h : ∀ (E : Type (max u v)) [Field E] [Algebra F E] (y : σ → E),
      (∀ p ∈ I, aeval y p = 0) → y = 0) :
    ∃ D : ℕ, ∀ μ : σ →₀ ℕ, μ.degree = D → monomial μ (1 : F) ∈ I := by
  classical
  choose N hN using exists_pow_mem_of_no_zero I h
  let M := ∑ j, N j
  refine ⟨Fintype.card σ * M + 1, fun μ hμ => ?_⟩
  have hex : ∃ j, N j ≤ μ j := by
    by_contra hcon
    push Not at hcon
    have hle : μ.degree ≤ Fintype.card σ * M := by
      rw [Finsupp.degree_eq_sum]
      calc ∑ j, μ j ≤ ∑ _j : σ, M := Finset.sum_le_sum fun j _ =>
            (hcon j).le.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
        _ = Fintype.card σ * M := by simp
    omega
  obtain ⟨j, hj⟩ := hex
  have hsplit : μ = (μ - Finsupp.single j (N j)) + Finsupp.single j (N j) := by
    ext i
    by_cases hi : i = j
    · subst hi; simp [Nat.sub_add_cancel hj]
    · simp [Ne.symm hi]
  have : monomial μ (1 : F) = monomial (μ - Finsupp.single j (N j)) 1 * X j ^ N j := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, ← hsplit]
  rw [this]
  exact I.mul_mem_left _ (hN j)

end Nullstellensatz

section Slice

variable {F : Type u} [Field F] {σ : Type v} {κ : Type*} [Fintype κ]

theorem mem_span_slice (g : κ → MvPolynomial σ F) (dg : κ → ℕ)
    (hg : ∀ k, (g k).IsHomogeneous (dg k)) (D : ℕ) (p : MvPolynomial σ F)
    (hp : p.IsHomogeneous D) (hmem : p ∈ Ideal.span (Set.range g)) :
    p ∈ Submodule.span F {q | ∃ (m : σ →₀ ℕ) (k : κ), m.degree + dg k = D ∧
      q = monomial m 1 * g k} := by
  classical
  obtain ⟨q, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hmem
  have hcomp := homogeneousComponent_of_mem (m := D) hp
  simp only [↓reduceIte] at hcomp
  rw [← hcomp, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  have hq : q k * g k = ∑ m ∈ (q k).support, (q k).coeff m • (monomial m 1 * g k) := by
    conv_lhs => rw [(q k).as_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  rw [hq, map_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hh : (monomial m (1 : F) * g k) ∈ homogeneousSubmodule σ F (m.degree + dg k) :=
    (isHomogeneous_monomial 1 rfl).mul (hg k)
  rw [homogeneousComponent_of_mem hh]
  split_ifs with hD
  · exact Submodule.subset_span ⟨m, k, hD.symm, rfl⟩
  · exact Submodule.zero_mem _

end Slice

section Determinant

variable {F : Type u} [Field F] {σ : Type v} [Fintype σ] {κ : Type*} [Fintype κ]

omit [Fintype σ] in
/-- Nonvanishing of the eliminant in a degree `D` in which the forms generate every
monomial. -/
theorem eliminant_ne_zero_of_degree (g : κ → MvPolynomial σ F) (dg : κ → ℕ)
    (hg : ∀ k, (g k).IsHomogeneous (dg k)) (D : ℕ)
    (hD : ∀ μ : σ →₀ ℕ, μ.degree = D → monomial μ (1 : F) ∈ Ideal.span (Set.range g))
    (ι : Type) [Fintype ι] [DecidableEq ι] (c : ι → σ →₀ ℕ)
    (hcinj : Function.Injective c) (hc : ∀ s, (c s).degree = D) :
    ∃ row : ι → (σ →₀ ℕ) × κ, (∀ r, (row r).1.degree + dg (row r).2 = D) ∧
      Matrix.det (Matrix.of fun r s =>
        (monomial (row r).1 (1 : F) * g (row r).2).coeff (c s)) ≠ 0 := by
  classical
  let R := {x : (σ →₀ ℕ) × κ // x.1.degree + dg x.2 = D}
  let T : MvPolynomial σ F →ₗ[F] (ι → F) :=
    { toFun := fun p s => p.coeff (c s)
      map_add' := fun p q => by funext s; simp
      map_smul' := fun a p => by funext s; simp }
  let w : R → ι → F := fun x => T (monomial x.1.1 1 * g x.1.2)
  have hspan : Submodule.span F (Set.range w) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf : f = ∑ s, f s • T (monomial (c s) 1) := by
      funext s'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, T, LinearMap.coe_mk,
        AddHom.coe_mk, coeff_monomial, hcinj.eq_iff, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hf]
    refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
    have hmem := mem_span_slice g dg hg D (monomial (c s) 1)
      (isHomogeneous_monomial 1 (hc s)) (hD _ (hc s))
    have himg : T (monomial (c s) 1) ∈ Submodule.map T (Submodule.span F
        {q | ∃ (m : σ →₀ ℕ) (k : κ), m.degree + dg k = D ∧ q = monomial m 1 * g k}) :=
      Submodule.mem_map_of_mem hmem
    rw [Submodule.map_span] at himg
    refine Submodule.span_mono ?_ himg
    rintro _ ⟨q, ⟨m, k, hmk, rfl⟩, rfl⟩
    exact ⟨⟨(m, k), hmk⟩, rfl⟩
  obtain ⟨sel, hsel⟩ := CandidateEliminationDeterminant.exists_det_ne_zero_of_span w hspan
  exact ⟨fun r => (sel r).1, fun r => (sel r).2, hsel⟩

/-- **Nonvanishing of the eliminant.** -/
theorem exists_eliminant_ne_zero (g : κ → MvPolynomial σ F) (dg : κ → ℕ)
    (hg : ∀ k, (g k).IsHomogeneous (dg k))
    (hzero : ∀ (E : Type (max u v)) [Field E] [Algebra F E] (y : σ → E),
      (∀ k, aeval y (g k) = 0) → y = 0) :
    ∃ D : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (c : ι → σ →₀ ℕ),
      Function.Injective c → (∀ s, (c s).degree = D) →
      ∃ row : ι → (σ →₀ ℕ) × κ, (∀ r, (row r).1.degree + dg (row r).2 = D) ∧
        Matrix.det (Matrix.of fun r s =>
          (monomial (row r).1 (1 : F) * g (row r).2).coeff (c s)) ≠ 0 := by
  classical
  have hI : ∀ (E : Type (max u v)) [Field E] [Algebra F E] (y : σ → E),
      (∀ p ∈ Ideal.span (Set.range g), aeval y p = 0) → y = 0 := by
    intro E _ _ y hy
    exact hzero E y fun k => hy _ (Ideal.subset_span ⟨k, rfl⟩)
  obtain ⟨D, hD⟩ := exists_degree_monomial_mem _ hI
  exact ⟨D, fun ι _ _ c hcinj hc => eliminant_ne_zero_of_degree g dg hg D hD ι c hcinj hc⟩

end Determinant

#print axioms eliminant_ne_zero_of_degree
#print axioms exists_eliminant_ne_zero

end CandidateEliminantNonvanishing
