import CandidateActualPairData
import CandidateCyclotomicFieldStructure

/-! Fixed-alpha uniqueness in the seventh cyclotomic field, and the resulting
proof of `CandidateActualPairData.FixedAlphaMultiplicity` (with `F = 1`, `CF = 1`).

If `x₁ - ζ = α β₁²` and `x₂ - ζ = α β₂²` with `α, β₁, β₂` integral and
`(x₁ - x₂)^6 < (x₁ - 1)^3 (x₂ - 1)^3`, then `x₁ = x₂`. -/
namespace CandidateFixedAlphaUniqueness
open CandidateActualPairData CandidateFinalAssembly CandidateTarget
open CandidateCyclotomicPowerBasis CandidateCyclotomicFieldStructure
open NumberField
open scoped BigOperators ComplexConjugate

instance isCMField_K : IsCMField K :=
  IsCyclotomicExtension.Rat.isCMField K (S := {7}) ⟨7, rfl, by norm_num⟩

/-- Complex conjugation on `K` (as a ring automorphism). -/
noncomputable def cc : K ≃+* K := (IsCMField.complexConj K).toRingEquiv

theorem embedding_cc (φ : K →+* ℂ) (x : K) : φ (cc x) = conj (φ x) :=
  IsCMField.complexEmbedding_complexConj K φ x

/-- The one-embedding inequality, stated purely over `ℂ`. -/
theorem complex_key (x1 x2 : ℝ) (hx : 0 ≤ x1 + x2) (ζ a p q : ℂ)
    (hζ : Complex.normSq ζ = 1)
    (h1 : (x1 : ℂ) - ζ = a * p ^ 2) (h2 : (x2 : ℂ) - ζ = a * q ^ 2) :
    Complex.normSq (p * conj q - conj p * q) * Complex.normSq a * ((x1 - 1) * (x2 - 1))
      ≤ (x1 - x2) ^ 2 := by
  set z : ℂ := p * conj q with hz
  have hw : p * conj q - conj p * q = z - conj z := by
    simp [hz, mul_comm]
  have hA : ((Complex.normSq a : ℝ) : ℂ) * z ^ 2 = ((x1 : ℂ) - ζ) * ((x2 : ℂ) - conj ζ) := by
    have h2' : (x2 : ℂ) - conj ζ = conj a * (conj q) ^ 2 := by
      have := congrArg (starRingEnd ℂ) h2
      simpa using this
    rw [h1, h2', Complex.normSq_eq_conj_mul_self, hz]
    ring
  have hre := congrArg Complex.re hA
  have him := congrArg Complex.im hA
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im] at hre him
  have hcs : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    simpa [Complex.normSq_apply] using hζ
  set A : ℝ := Complex.normSq a with hAdef
  have hA0 : 0 ≤ A := Complex.normSq_nonneg a
  have hnw : Complex.normSq (z - conj z) = 4 * z.im ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  have hE1 : A * z.re ^ 2 = (x1 - ζ.re) * (x2 - ζ.re) + ζ.im ^ 2 + A * z.im ^ 2 := by
    linear_combination hre
  have hE2 : 2 * A * z.re * z.im = (x1 - x2) * ζ.im := by
    linear_combination him
  have hc1 : ζ.re ≤ 1 := by nlinarith [sq_nonneg ζ.im, sq_nonneg (ζ.re - 1)]
  have hP : (x1 - 1) * (x2 - 1) ≤ A * z.re ^ 2 := by
    have h3 : 0 ≤ (x1 + x2) * (1 - ζ.re) := mul_nonneg hx (by linarith)
    have h4 : 0 ≤ A * z.im ^ 2 := by positivity
    nlinarith
  rw [hw, hnw]
  calc 4 * z.im ^ 2 * A * ((x1 - 1) * (x2 - 1))
      ≤ 4 * z.im ^ 2 * A * (A * z.re ^ 2) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
    _ = (2 * A * z.re * z.im) ^ 2 := by ring
    _ = ((x1 - x2) * ζ.im) ^ 2 := by rw [hE2]
    _ ≤ (x1 - x2) ^ 2 := by
        have : 0 ≤ (x1 - x2) ^ 2 * ζ.re ^ 2 := by positivity
        nlinarith

theorem cc_zeta_ne : cc zeta ≠ zeta := by
  intro h
  let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  have h1 : conj (φ zeta) = φ zeta := by rw [← embedding_cc, h]
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp h1
  have h7 : (φ zeta) ^ 7 = 1 := by
    rw [← map_pow, zeta_isPrimitiveRoot.pow_eq_one, map_one]
  rw [hr] at h7
  have hr7 : r ^ 7 = 1 ^ 7 := by
    rw [one_pow]
    exact_mod_cast h7
  have hr1 : r = 1 := (Odd.strictMono_pow (by decide : Odd 7)).injective hr7
  have hz1 : φ zeta = φ 1 := by rw [hr, hr1, map_one]; norm_num
  exact zeta_isPrimitiveRoot.ne_one (by norm_num) (φ.injective hz1)

theorem normSq_embedding_zeta (σ : K →ₐ[ℚ] ℂ) : Complex.normSq (σ zeta) = 1 := by
  have h7 : (σ zeta) ^ 7 = 1 := by
    rw [← map_pow, zeta_isPrimitiveRoot.pow_eq_one, map_one]
  rw [Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one h7 (by norm_num)]
  norm_num

/-- Square of the rational norm as a product of squared absolute values over the
six complex embeddings. -/
theorem norm_sq_eq_prod (y : K) :
    ((Algebra.norm ℚ y : ℚ) : ℝ) ^ 2 = ∏ σ : K →ₐ[ℚ] ℂ, Complex.normSq (σ y) := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ y
  have h' := congrArg Complex.normSq h
  rw [map_prod] at h'
  rw [← h']
  have : algebraMap ℚ ℂ (Algebra.norm ℚ y) = (((Algebra.norm ℚ y : ℚ) : ℝ) : ℂ) := by
    simp
  rw [this, Complex.normSq_ofReal]
  ring

theorem card_embeddings : Fintype.card (K →ₐ[ℚ] ℂ) = 6 := by
  rw [AlgHom.card, finrank_K]

theorem exists_int_norm {y : K} (hy : IsIntegral ℤ y) :
    ∃ n : ℤ, (n : ℚ) = Algebra.norm ℚ y := by
  have h : IsIntegral ℤ (Algebra.norm ℚ y) := Algebra.isIntegral_norm ℚ hy
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact ⟨n, by simpa using hn⟩

theorem isIntegral_cc {y : K} (hy : IsIntegral ℤ y) : IsIntegral ℤ (cc y) :=
  hy.map (cc : K →+* K).toIntAlgHom

/-- **Fixed-alpha uniqueness.** -/
theorem fixed_alpha_unique (x1 x2 : ℕ) (hx1 : 2 ≤ x1) (hx2 : 2 ≤ x2)
    (hclose : ((x1 : ℝ) - x2) ^ 6 < ((x1 : ℝ) - 1) ^ 3 * ((x2 : ℝ) - 1) ^ 3)
    (α β1 β2 : K) (hα : IsIntegral ℤ α) (hβ1 : IsIntegral ℤ β1) (hβ2 : IsIntegral ℤ β2)
    (e1 : (x1 : K) - zeta = α * β1 ^ 2) (e2 : (x2 : K) - zeta = α * β2 ^ 2) :
    x1 = x2 := by
  have hx1R : (2 : ℝ) ≤ x1 := by exact_mod_cast hx1
  have hx2R : (2 : ℝ) ≤ x2 := by exact_mod_cast hx2
  -- alpha is nonzero
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_mul, sub_eq_zero] at e1
    exact cc_zeta_ne (by rw [← e1, map_natCast])
  set w : K := β1 * cc β2 - cc β1 * β2 with hw
  have hwint : IsIntegral ℤ w :=
    (hβ1.mul (isIntegral_cc hβ2)).sub ((isIntegral_cc hβ1).mul hβ2)
  obtain ⟨n, hn⟩ := exists_int_norm hwint
  obtain ⟨m, hm⟩ := exists_int_norm hα
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hm
    exact hα0 (Algebra.norm_eq_zero_iff.mp hm.symm)
  set P : ℝ := ((x1 : ℝ) - 1) * ((x2 : ℝ) - 1) with hP
  set D : ℝ := (x1 : ℝ) - x2 with hD
  have hP0 : 0 < P := mul_pos (by linarith) (by linarith)
  -- embedding-by-embedding bound
  have hloc : ∀ σ : K →ₐ[ℚ] ℂ,
      Complex.normSq (σ w) * Complex.normSq (σ α) * P ≤ D ^ 2 := by
    intro σ
    have hσw : σ w = σ β1 * conj (σ β2) - conj (σ β1) * σ β2 := by
      have c1 : σ (cc β1) = conj (σ β1) := embedding_cc (σ : K →+* ℂ) β1
      have c2 : σ (cc β2) = conj (σ β2) := embedding_cc (σ : K →+* ℂ) β2
      rw [hw, map_sub, map_mul, map_mul, c1, c2]
    rw [hσw]
    refine complex_key x1 x2 (by linarith) (σ zeta) (σ α) (σ β1) (σ β2)
      (normSq_embedding_zeta σ) ?_ ?_
    · have := congrArg σ e1
      simpa using this
    · have := congrArg σ e2
      simpa using this
  -- multiply over the six embeddings
  have hprod : ((n : ℝ)) ^ 2 * ((m : ℝ)) ^ 2 * P ^ 6 ≤ (D ^ 2) ^ 6 := by
    have hnR : (n : ℝ) = ((Algebra.norm ℚ w : ℚ) : ℝ) := by rw [← hn]; norm_cast
    have hmR : (m : ℝ) = ((Algebra.norm ℚ α : ℚ) : ℝ) := by rw [← hm]; norm_cast
    rw [hnR, hmR, norm_sq_eq_prod, norm_sq_eq_prod]
    have h6 : (∏ _σ : K →ₐ[ℚ] ℂ, P) = P ^ 6 := by
      rw [Finset.prod_const, Finset.card_univ, card_embeddings]
    have h6' : (∏ _σ : K →ₐ[ℚ] ℂ, D ^ 2) = (D ^ 2) ^ 6 := by
      rw [Finset.prod_const, Finset.card_univ, card_embeddings]
    rw [← h6, ← h6', ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro σ _
      exact mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) hP0.le
    · intro σ _
      exact hloc σ
  have hD6 : (D ^ 2) ^ 6 < P ^ 6 := by
    have h0 : 0 ≤ D ^ 6 := by
      have : D ^ 6 = (D ^ 3) ^ 2 := by ring
      rw [this]; positivity
    have h1 : D ^ 6 < P ^ 3 := by
      rw [hP, mul_pow]; exact hclose
    calc (D ^ 2) ^ 6 = (D ^ 6) ^ 2 := by ring
      _ < (P ^ 3) ^ 2 := pow_lt_pow_left₀ h1 h0 (by norm_num)
      _ = P ^ 6 := by ring
  have hnm : ((n * m : ℤ) : ℝ) ^ 2 < 1 := by
    have hP6 : 0 < P ^ 6 := by positivity
    have : ((n : ℝ)) ^ 2 * ((m : ℝ)) ^ 2 * P ^ 6 < 1 * P ^ 6 := by linarith
    have := lt_of_mul_lt_mul_right this hP6.le
    push_cast
    nlinarith
  have hnmZ : (n * m) ^ 2 < 1 := by exact_mod_cast hnm
  have hnm0 : n * m = 0 := by
    have := sq_lt_one_iff_abs_lt_one (n * m) |>.mp hnmZ
    exact Int.abs_lt_one_iff.mp this
  have hn0 : n = 0 := (mul_eq_zero.mp hnm0).resolve_right hm0
  have hw0 : w = 0 := by
    rw [hn0, Int.cast_zero] at hn
    exact Algebra.norm_eq_zero_iff.mp hn.symm
  have hsym : β1 * cc β2 = cc β1 * β2 := sub_eq_zero.mp (hw ▸ hw0)
  -- (x1 - ζ) c(x2 - ζ) = c(x1 - ζ) (x2 - ζ)
  have hcross : ((x1 : K) - zeta) * cc ((x2 : K) - zeta) =
      cc ((x1 : K) - zeta) * ((x2 : K) - zeta) := by
    rw [e1, e2, map_mul, map_mul, map_pow, map_pow]
    linear_combination (α * cc α * (β1 * cc β2 + cc β1 * β2)) * hsym
  rw [map_sub, map_sub, map_natCast, map_natCast] at hcross
  have hfin : ((x1 : K) - (x2 : K)) * (zeta - cc zeta) = 0 := by
    linear_combination hcross
  rcases mul_eq_zero.mp hfin with h | h
  · exact Nat.cast_injective (sub_eq_zero.mp h)
  · exact absurd (sub_eq_zero.mp h).symm cc_zeta_ne

theorem isIntegral_combination (a : Fin 6 → ℤ) :
    IsIntegral ℤ (∑ i : Fin 6, (a i : K) * zeta ^ (i : ℕ)) := by
  apply IsIntegral.sum
  intro i _
  have h1 : IsIntegral ℤ ((a i : ℤ) : K) := by
    have := isIntegral_algebraMap (R := ℤ) (A := K) (x := a i)
    simpa using this
  exact h1.mul ((zeta_isPrimitiveRoot.isIntegral (by norm_num)).pow _)

/-- For a fixed `a`, at most one pair in `pairs H` is represented. -/
theorem represents_unique (H : ℕ) (hH : 8 ≤ H) (a : Fin 6 → ℤ)
    (q1 q2 : Σ _ : ℕ, ℕ) (hq1 : q1 ∈ pairs H) (hq2 : q2 ∈ pairs H)
    (r1 : Represents a q1) (r2 : Represents a q2) : q1 = q2 := by
  obtain ⟨⟨hl1, hu1⟩, -⟩ := (mem_pairs H q1).mp hq1
  obtain ⟨⟨hl2, hu2⟩, -⟩ := (mem_pairs H q2).mp hq2
  obtain ⟨b1, e1, n1⟩ := r1
  obtain ⟨b2, e2, n2⟩ := r2
  have hHR : (8 : ℝ) ≤ H := by exact_mod_cast hH
  have hl1R : (H : ℝ) + 1 ≤ q1.1 := by exact_mod_cast hl1
  have hl2R : (H : ℝ) + 1 ≤ q2.1 := by exact_mod_cast hl2
  have hu1R : (q1.1 : ℝ) ≤ 2 * H := by exact_mod_cast hu1
  have hu2R : (q2.1 : ℝ) ≤ 2 * H := by exact_mod_cast hu2
  have hclose : ((q1.1 : ℝ) - q2.1) ^ 6 < ((q1.1 : ℝ) - 1) ^ 3 * ((q2.1 : ℝ) - 1) ^ 3 := by
    have hD2 : ((q1.1 : ℝ) - q2.1) ^ 2 < (H : ℝ) ^ 2 := by
      apply sq_lt_sq' <;> linarith
    have h3 : (((q1.1 : ℝ) - q2.1) ^ 2) ^ 3 < ((H : ℝ) ^ 2) ^ 3 :=
      pow_lt_pow_left₀ hD2 (sq_nonneg _) (by norm_num)
    have hH0 : (0 : ℝ) ≤ H := by linarith
    have hH3 : (0 : ℝ) ≤ (H : ℝ) ^ 3 := by positivity
    have hA : (H : ℝ) ^ 3 ≤ ((q1.1 : ℝ) - 1) ^ 3 := pow_le_pow_left₀ hH0 (by linarith) 3
    have hB : (H : ℝ) ^ 3 ≤ ((q2.1 : ℝ) - 1) ^ 3 := pow_le_pow_left₀ hH0 (by linarith) 3
    calc ((q1.1 : ℝ) - q2.1) ^ 6 = (((q1.1 : ℝ) - q2.1) ^ 2) ^ 3 := by ring
      _ < ((H : ℝ) ^ 2) ^ 3 := h3
      _ = (H : ℝ) ^ 3 * (H : ℝ) ^ 3 := by ring
      _ ≤ ((q1.1 : ℝ) - 1) ^ 3 * ((q2.1 : ℝ) - 1) ^ 3 :=
          mul_le_mul hA hB hH3 (hH3.trans hA)
  have hfst : q1.1 = q2.1 :=
    fixed_alpha_unique q1.1 q2.1 (by omega) (by omega) hclose _ _ _
      (isIntegral_combination a) (isIntegral_combination b1) (isIntegral_combination b2) e1 e2
  -- second components
  set α : K := ∑ i : Fin 6, (a i : K) * zeta ^ (i : ℕ) with hα
  set β1 : K := ∑ i : Fin 6, (b1 i : K) * zeta ^ (i : ℕ) with hβ1
  set β2 : K := ∑ i : Fin 6, (b2 i : K) * zeta ^ (i : ℕ) with hβ2
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_mul, sub_eq_zero] at e1
    exact cc_zeta_ne (by rw [← e1, map_natCast])
  have hsq : β1 ^ 2 = β2 ^ 2 := by
    apply mul_left_cancel₀ hα0
    rw [← e1, ← e2, hfst]
  have hnsq : (Algebra.norm ℚ β1) ^ 2 = (Algebra.norm ℚ β2) ^ 2 := by
    rw [← map_pow, ← map_pow, hsq]
  have habs : |(Algebra.norm ℚ β1 : ℝ)| = |(Algebra.norm ℚ β2 : ℝ)| := by
    apply (sq_eq_sq_iff_abs_eq_abs _ _).mp
    exact_mod_cast hnsq
  have hsnd : q1.2 = q2.2 := by
    have : (q1.2 : ℝ) = (q2.2 : ℝ) := by rw [← n1, ← n2, habs]
    exact_mod_cast this
  rcases q1 with ⟨x1, p1⟩
  rcases q2 with ⟨x2, p2⟩
  simp only at hfst hsnd
  subst hfst hsnd
  rfl

/-- The fixed-alpha multiplicity hypothesis holds, with `F = 1` and `CF = 1`. -/
theorem fixedAlphaMultiplicity : CandidateActualPairData.FixedAlphaMultiplicity := by
  classical
  unfold CandidateActualPairData.FixedAlphaMultiplicity
  intro T _hT
  refine ⟨1, one_pos, ?_⟩
  intro H hH
  refine ⟨1, ?_, ?_⟩
  · have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
    have := Real.one_le_rpow hH1 (by norm_num : (0 : ℝ) ≤ 1 / 40000)
    simpa using this
  · intro a _ha
    apply Finset.card_le_one.mpr
    intro q1 hq1 q2 hq2
    obtain ⟨hq1p, r1⟩ := Finset.mem_filter.mp hq1
    obtain ⟨hq2p, r2⟩ := Finset.mem_filter.mp hq2
    exact represents_unique H hH a q1 q2 hq1p hq2p r1 r2

end CandidateFixedAlphaUniqueness

#print axioms CandidateFixedAlphaUniqueness.fixed_alpha_unique
#print axioms CandidateFixedAlphaUniqueness.fixedAlphaMultiplicity
