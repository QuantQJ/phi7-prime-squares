import Mathlib

/-! The multiplication matrix of a linear form on a multiquadratic algebra.

For `b i ^ 2 = c i` (`i < 4`), the element `γ + ∑ g i * b i` acts on the sixteen monomials
`∏ b i ^ e i` (`e i ∈ {0, 1}`) by the matrix `mulMat4 g c γ`, built by four doubling steps.

* `mulMat4_mulVec`: the vector of monomials is an eigenvector.
* `det_mulMat4_eq_zero_of_relation`: if `γ + ∑ g i * b i = 0` then `det (mulMat4 g c γ) = 0`.
* `exists_sign_of_det_eq_zero`: over a field, if `c i = β i ^ 2` and the determinant
  vanishes, then `γ + ∑ ± g i * β i = 0` for some choice of signs.
* `det_mulMat4_scale`: `det (mulMat4 g (s ^ 2 * c) (s * γ)) = s ^ 16 * det (mulMat4 g c γ)`
  for `s ≠ 0` in a field.
* `natDegree_det_mulMat4_le`: degree bound for polynomial entries. -/
namespace CandidateNormMatrix

open Matrix

section Step

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One doubling step. -/
def step (A : Matrix ι ι R) (g c : R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks A (g • 1) ((g * c) • 1) A

/-- The monomial vector after one more variable. -/
def stepVec (v : ι → R) (b : R) : ι ⊕ ι → R := Sum.elim v (b • v)

theorem step_mulVec (A : Matrix ι ι R) (g c b μ : R) (v : ι → R)
    (hA : A *ᵥ v = μ • v) (hb : b ^ 2 = c) :
    step A g c *ᵥ stepVec v b = (μ + g * b) • stepVec v b := by
  rw [step, stepVec, fromBlocks_mulVec]
  ext (i | i)
  · simp [smul_mulVec, mulVec_smul, hA]; ring
  · simp [smul_mulVec, mulVec_smul, hA, ← hb]; ring

omit [Fintype ι] in
theorem step_add_smul (A : Matrix ι ι R) (g c δ : R) :
    step (A + δ • 1) g c = step A g c + δ • 1 := by
  rw [step, step, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
  simp

theorem det_step (A : Matrix ι ι R) (g β : R) :
    (step A g (β ^ 2)).det = (A + (g * β) • 1).det * (A + (-(g * β)) • 1).det := by
  have key : fromBlocks (1 : Matrix ι ι R) 0 ((-β) • 1) 1 * step A g (β ^ 2) *
      fromBlocks (1 : Matrix ι ι R) 0 (β • 1) 1 =
      fromBlocks (A + (g * β) • 1) (g • 1) 0 (A + (-(g * β)) • 1) := by
    simp only [step, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul]
    congr 1 <;> module
  have hdet := congrArg Matrix.det key
  rw [det_mul, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁]
    at hdet
  simpa using hdet

omit [Fintype ι] in
theorem step_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix ι ι R) (g c : R) :
    (step A g c).map f = step (A.map f) (f g) (f c) := by
  ext (i | i) (j | j) <;> simp [step, Matrix.one_apply, apply_ite f]

theorem step_scale (As A D : Matrix ι ι R) (g c s : R) (h : As * D = s • (D * A)) :
    step As g (s ^ 2 * c) * fromBlocks D 0 0 (s • D) =
      s • (fromBlocks D 0 0 (s • D) * step A g c) := by
  simp only [step, fromBlocks_multiply, fromBlocks_smul, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, h,
    smul_smul]
  congr 1 <;> module

theorem det_scaleBlock (D : Matrix ι ι R) (s : R) :
    (fromBlocks D 0 0 (s • D)).det = s ^ Fintype.card ι * D.det ^ 2 := by
  rw [det_fromBlocks_zero₁₂, det_smul]; ring

end Step

section Four

variable {R : Type*} [CommRing R]

abbrev I1 := Unit ⊕ Unit
abbrev I2 := I1 ⊕ I1
abbrev I3 := I2 ⊕ I2
abbrev I4 := I3 ⊕ I3

/-- The `1 × 1` matrix. -/
def M0 (γ : R) : Matrix Unit Unit R := γ • 1

/-- The multiplication matrix. -/
def mulMat4 (g c : Fin 4 → R) (γ : R) : Matrix I4 I4 R :=
  step (step (step (step (M0 γ) (g 0) (c 0)) (g 1) (c 1)) (g 2) (c 2)) (g 3) (c 3)

/-- The vector of the sixteen monomials. -/
def vec4 (b : Fin 4 → R) : I4 → R :=
  stepVec (stepVec (stepVec (stepVec (fun _ : Unit => (1 : R)) (b 0)) (b 1)) (b 2)) (b 3)

theorem vec4_one (b : Fin 4 → R) : vec4 b (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))) = 1 := rfl

theorem mulMat4_mulVec (g c b : Fin 4 → R) (γ : R) (hb : ∀ i, b i ^ 2 = c i) :
    mulMat4 g c γ *ᵥ vec4 b = (γ + ∑ i, g i * b i) • vec4 b := by
  have h0 : M0 γ *ᵥ (fun _ : Unit => (1 : R)) = γ • (fun _ : Unit => (1 : R)) := by
    ext; simp [M0, smul_mulVec]
  have := step_mulVec _ (g 3) (c 3) (b 3) _ _ (step_mulVec _ (g 2) (c 2) (b 2) _ _
    (step_mulVec _ (g 1) (c 1) (b 1) _ _ (step_mulVec _ (g 0) (c 0) (b 0) _ _ h0 (hb 0))
      (hb 1)) (hb 2)) (hb 3)
  rw [mulMat4, vec4, this, Fin.sum_univ_four]
  congr 1; ring

theorem det_mulMat4_eq_zero_of_relation (g c b : Fin 4 → R) (γ : R) (hb : ∀ i, b i ^ 2 = c i)
    (hrel : γ + ∑ i, g i * b i = 0) : (mulMat4 g c γ).det = 0 := by
  have h := mulMat4_mulVec g c b γ hb
  rw [hrel, zero_smul] at h
  have h2 : (mulMat4 g c γ).det • vec4 b = 0 := by
    rw [← one_mulVec (vec4 b), ← smul_mulVec, ← adjugate_mul, ← mulVec_mulVec, h, mulVec_zero]
  have := congrFun h2 (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))
  simpa [vec4_one] using this

theorem mulMat4_map {S : Type*} [CommRing S] (f : R →+* S) (g c : Fin 4 → R) (γ : R) :
    (mulMat4 g c γ).map f = mulMat4 (fun i => f (g i)) (fun i => f (c i)) (f γ) := by
  simp only [mulMat4, step_map]
  congr 4
  ext i j; simp [M0]

theorem map_det_mulMat4 {S : Type*} [CommRing S] (f : R →+* S) (g c : Fin 4 → R) (γ : R) :
    f (mulMat4 g c γ).det = (mulMat4 (fun i => f (g i)) (fun i => f (c i)) (f γ)).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, mulMat4_map]

end Four

section Field

variable {K : Type*} [Field K]

/-- Sign attached to a boolean. -/
def sgn (e : Bool) : K := if e then 1 else -1

theorem det_step_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K) (g β : K)
    (h : (step A g (β ^ 2)).det = 0) : ∃ e : Bool, (A + (sgn e * (g * β)) • 1).det = 0 := by
  rw [det_step] at h
  rcases mul_eq_zero.mp h with h | h
  · exact ⟨true, by simpa [sgn] using h⟩
  · exact ⟨false, by simpa [sgn] using h⟩

theorem exists_sign_of_det_eq_zero (g β : Fin 4 → K) (γ : K)
    (h : (mulMat4 g (fun i => β i ^ 2) γ).det = 0) :
    ∃ e : Fin 4 → Bool, γ + ∑ i, sgn (e i) * (g i * β i) = 0 := by
  rw [mulMat4] at h
  obtain ⟨e3, h3⟩ := det_step_eq_zero _ _ _ h
  rw [← step_add_smul] at h3
  obtain ⟨e2, h2⟩ := det_step_eq_zero _ _ _ h3
  rw [← step_add_smul, ← step_add_smul] at h2
  obtain ⟨e1, h1⟩ := det_step_eq_zero _ _ _ h2
  rw [← step_add_smul, ← step_add_smul, ← step_add_smul] at h1
  obtain ⟨e0, h0⟩ := det_step_eq_zero _ _ _ h1
  refine ⟨![e0, e1, e2, e3], ?_⟩
  have : (M0 γ + (sgn e3 * (g 3 * β 3)) • 1 + (sgn e2 * (g 2 * β 2)) • 1 +
      (sgn e1 * (g 1 * β 1)) • 1 + (sgn e0 * (g 0 * β 0)) • 1 : Matrix Unit Unit K).det =
      γ + sgn e3 * (g 3 * β 3) + sgn e2 * (g 2 * β 2) + sgn e1 * (g 1 * β 1) +
        sgn e0 * (g 0 * β 0) := by
    simp [M0, det_unique]
  rw [this] at h0
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination h0

/-- The diagonal scaling matrix. -/
def scale4 (s : K) : Matrix I4 I4 K :=
  fromBlocks (fromBlocks (fromBlocks (fromBlocks (1 : Matrix Unit Unit K) 0 0 (s • 1)) 0 0
    (s • fromBlocks (1 : Matrix Unit Unit K) 0 0 (s • 1))) 0 0
    (s • fromBlocks (fromBlocks (1 : Matrix Unit Unit K) 0 0 (s • 1)) 0 0
      (s • fromBlocks (1 : Matrix Unit Unit K) 0 0 (s • 1)))) 0 0
    (s • fromBlocks (fromBlocks (fromBlocks (1 : Matrix Unit Unit K) 0 0 (s • 1)) 0 0
      (s • fromBlocks (1 : Matrix Unit Unit K) 0 0 (s • 1))) 0 0
      (s • fromBlocks (fromBlocks (1 : Matrix Unit Unit K) 0 0 (s • 1)) 0 0
        (s • fromBlocks (1 : Matrix Unit Unit K) 0 0 (s • 1))))

theorem det_mulMat4_scale (g c : Fin 4 → K) (γ s : K) (hs : s ≠ 0) :
    (mulMat4 g (fun i => s ^ 2 * c i) (s * γ)).det = s ^ 16 * (mulMat4 g c γ).det := by
  have h0 : M0 (s * γ) * (1 : Matrix Unit Unit K) = s • ((1 : Matrix Unit Unit K) * M0 γ) := by
    simp [M0, smul_smul]
  have h4 := step_scale _ _ _ (g 3) (c 3) s (step_scale _ _ _ (g 2) (c 2) s
    (step_scale _ _ _ (g 1) (c 1) s (step_scale _ _ _ (g 0) (c 0) s h0)))
  have hdet := congrArg Matrix.det h4
  rw [det_mul, det_smul, det_mul] at hdet
  have hD : (scale4 s).det ≠ 0 := by
    simp only [scale4, det_scaleBlock]
    simp [hs]
  have hD' : (scale4 s).det = (fromBlocks (fromBlocks (fromBlocks (fromBlocks
      (1 : Matrix Unit Unit K) 0 0 (s • 1)) 0 0
    (s • fromBlocks (1 : Matrix Unit Unit K) 0 0 (s • 1))) 0 0
    (s • fromBlocks (fromBlocks (1 : Matrix Unit Unit K) 0 0 (s • 1)) 0 0
      (s • fromBlocks (1 : Matrix Unit Unit K) 0 0 (s • 1)))) 0 0
    (s • fromBlocks (fromBlocks (fromBlocks (1 : Matrix Unit Unit K) 0 0 (s • 1)) 0 0
      (s • fromBlocks (1 : Matrix Unit Unit K) 0 0 (s • 1))) 0 0
      (s • fromBlocks (fromBlocks (1 : Matrix Unit Unit K) 0 0 (s • 1)) 0 0
        (s • fromBlocks (1 : Matrix Unit Unit K) 0 0 (s • 1))))).det := rfl
  rw [← hD'] at hdet
  have hcard : Fintype.card I4 = 16 := by simp
  rw [hcard] at hdet
  apply mul_right_cancel₀ hD
  rw [mulMat4, mulMat4]
  linear_combination hdet

end Field

section Degree

open Polynomial

variable {F : Type*} [Field F]

theorem natDegree_det_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F[X]) (d : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ d) : M.det.natDegree ≤ Fintype.card ι * d := by
  rw [det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun π _ => ?_
  have hp : (∏ i, M (π i) i).natDegree ≤ Fintype.card ι * d := by
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ i, (M (π i) i).natDegree ≤ ∑ _i : ι, d := Finset.sum_le_sum fun i _ => h _ _
      _ = Fintype.card ι * d := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
  · simpa [hs] using hp
  · simpa [hs] using hp

theorem step_natDegree_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F[X])
    (g c : F[X]) (d : ℕ) (hA : ∀ i j, (A i j).natDegree ≤ d) (hg : g.natDegree ≤ d)
    (hgc : (g * c).natDegree ≤ d) : ∀ i j, (step A g c i j).natDegree ≤ d := by
  rintro (i | i) (j | j) <;> simp only [step, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  · exact hA i j
  · split_ifs <;> simp [hg]
  · split_ifs <;> simp [hgc]
  · exact hA i j

theorem natDegree_det_mulMat4_le (g c : Fin 4 → F[X]) (γ : F[X])
    (hg : ∀ i, (g i).natDegree ≤ 2) (hgc : ∀ i, (g i * c i).natDegree ≤ 2)
    (hγ : γ.natDegree ≤ 2) : (mulMat4 g c γ).det.natDegree ≤ 32 := by
  have h0 : ∀ i j, (M0 γ i j).natDegree ≤ 2 := by
    intro i j; simp [M0, hγ]
  have := natDegree_det_le (mulMat4 g c γ) 2
    (step_natDegree_le _ _ _ 2 (step_natDegree_le _ _ _ 2 (step_natDegree_le _ _ _ 2
      (step_natDegree_le _ _ _ 2 h0 (hg 0) (hgc 0)) (hg 1) (hgc 1)) (hg 2) (hgc 2))
      (hg 3) (hgc 3))
  simpa using this

end Degree

#print axioms det_mulMat4_eq_zero_of_relation
#print axioms exists_sign_of_det_eq_zero
#print axioms det_mulMat4_scale
#print axioms natDegree_det_mulMat4_le

end CandidateNormMatrix
