import Mathlib

/-!
Finite-dimensional part of the Phi_7 candidate. This file does not assert the
analytic rank bound, the generic index lemma, or the final counting theorem.
The coefficient space W must actually be embedded in K by an injective map.
-/
namespace CandidateDimension

open Module

/-- If all coefficient rows have vanishing two-by-two minors, one nonzero
coordinate gives an injection into the coefficient space. -/
theorem coordinate_injective
    {W K ι : Type*} [AddCommGroup W] [Module ℚ W]
    [Field K] [Algebra ℚ K]
    (e : W →ₗ[ℚ] K) (he : Function.Injective e)
    (S : Submodule ℚ (ι → W)) (u : S) (i : ι) (hui : e (u.val i) ≠ 0)
    (hcross : ∀ v : S, ∀ j : ι,
      e (u.val i) * e (v.val j) = e (u.val j) * e (v.val i)) :
    Function.Injective ((LinearMap.proj i).comp S.subtype) := by
  intro v z hvz
  have hi : v.val i = z.val i := hvz
  apply Subtype.ext
  funext j
  apply he
  apply mul_left_cancel₀ hui
  rw [hcross v j, hcross z j, hi]

/-- A space larger than one coefficient space has two rows with a nonzero
two-by-two minor after embedding coefficients in K. -/
theorem exists_nonzero_minor
    {W K ι : Type*} [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ W] [Fintype ι]
    [Field K] [Algebra ℚ K]
    (e : W →ₗ[ℚ] K) (he : Function.Injective e)
    (S : Submodule ℚ (ι → W))
    (hdim : finrank ℚ W < finrank ℚ S) :
    ∃ u v : S, ∃ i j : ι,
      e (u.val i) * e (v.val j) ≠ e (u.val j) * e (v.val i) := by
  classical
  by_contra h
  push Not at h
  have hS : S ≠ ⊥ := by
    intro hz
    subst S
    simp at hdim
  obtain ⟨u, hu, hune⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  have hex : ∃ i, u i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hune (funext hn)
  obtain ⟨i, hi⟩ := hex
  have hei : e (u i) ≠ 0 := by
    intro hz
    exact hi (he (by simpa using hz))
  have hinj := coordinate_injective e he S ⟨u, hu⟩ i hei (fun v j => h ⟨u, hu⟩ v i j)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  exact (not_le_of_gt hdim) hle

/-- Rank-nullity with the exact candidate dimensions. The rank estimate is
an explicit obligation: it is NOT established by this theorem. -/
theorem candidate_nullity
    {V Z : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] [AddCommGroup Z] [Module ℚ Z]
    (L : V →ₗ[ℚ] Z) (hV : finrank ℚ V = 255024)
    (hRank : finrank ℚ L.range < 212520) :
    42505 ≤ finrank ℚ L.ker := by
  have h := L.finrank_range_add_finrank_ker
  omega

/-- The composed dimension step of the candidate: an analytic rank estimate
would force two relations with a nonzero minor over the coefficient field.
W has not yet been instantiated as homogeneous polynomials in this file. -/
theorem candidate_auxiliaries
    {W K Z : Type*} [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ W] [Field K] [Algebra ℚ K]
    [AddCommGroup Z] [Module ℚ Z]
    (e : W →ₗ[ℚ] K) (he : Function.Injective e)
    (L : (Fin 6 → W) →ₗ[ℚ] Z)
    (hW : finrank ℚ W = 42504)
    (hRank : finrank ℚ L.range < 212520) :
    ∃ u v : L.ker, ∃ i j : Fin 6,
      e (u.val i) * e (v.val j) ≠ e (u.val j) * e (v.val i) := by
  have hV : finrank ℚ (Fin 6 → W) = 255024 := by
    simp [Module.finrank_pi_fintype, hW]
  have hn := candidate_nullity L hV hRank
  apply exists_nonzero_minor e he L.ker
  omega

/-- A nonzero minor really excludes proportionality over K, rather than
merely excluding proportionality over the smaller ground field. -/
theorem nonzero_minor_not_proportional
    {K ι : Type*} [Field K] (u v : ι → K) (i j : ι)
    (h : u i * v j ≠ u j * v i) :
    ¬ ∃ c : K, ∀ k, v k = c * u k := by
  rintro ⟨c, hc⟩
  apply h
  rw [hc i, hc j]
  ring

/-- The two rows are linearly independent over the full coefficient field. -/
theorem nonzero_minor_independent
    {K ι : Type*} [Field K] (u v : ι → K) (i j : ι)
    (h : u i * v j ≠ u j * v i) :
    LinearIndependent K ![u, v] := by
  apply linearIndependent_fin2.mpr
  constructor
  · intro hz
    have hv : v = 0 := by simpa using hz
    apply h
    simp [hv]
  · intro c hc
    have hc' : c • v = u := by simpa using hc
    have hi : c * v i = u i := congrFun hc' i
    have hj : c * v j = u j := congrFun hc' j
    apply h
    rw [← hi, ← hj]
    ring

/-- Composed conclusion: two kernel relations independent over K. The
analytic rank bound and concrete polynomial realization remain hypotheses. -/
theorem candidate_independent_auxiliaries
    {W K Z : Type*} [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ W] [Field K] [Algebra ℚ K]
    [AddCommGroup Z] [Module ℚ Z]
    (e : W →ₗ[ℚ] K) (he : Function.Injective e)
    (L : (Fin 6 → W) →ₗ[ℚ] Z)
    (hW : finrank ℚ W = 42504)
    (hRank : finrank ℚ L.range < 212520) :
    ∃ u v : L.ker,
      LinearIndependent K ![(fun i => e (u.val i)), (fun i => e (v.val i))] := by
  obtain ⟨u, v, i, j, h⟩ := candidate_auxiliaries e he L hW hRank
  exact ⟨u, v, nonzero_minor_independent _ _ i j h⟩

#print axioms coordinate_injective
#print axioms exists_nonzero_minor
#print axioms candidate_nullity
#print axioms candidate_auxiliaries
#print axioms nonzero_minor_not_proportional
#print axioms nonzero_minor_independent
#print axioms candidate_independent_auxiliaries

end CandidateDimension
