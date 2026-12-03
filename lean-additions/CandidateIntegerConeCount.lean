import CandidateHomogeneousGrid

/-! Count actual integer vectors in bounded radial slices of a homogeneous zero set.
The coordinate intervals may depend on the radial coordinate and have arbitrary centers. -/
namespace CandidateIntegerConeCount
open scoped BigOperators

/-- Integer intervals of prescribed length have exactly that many elements, including length zero. -/
theorem interval_card (a : ℤ) (L : ℕ) :
    (Finset.Icc a (a + (L : ℤ) - 1)).card = L := by
  rw [Int.card_Icc]
  have h : a + (L : ℤ) - 1 + 1 - a = (L : ℤ) := by ring
  rw [h, Int.toNat_natCast]

/-- A nonzero homogeneous polynomial has at most d L^4 integer zeros on a nonzero
radial slice with L permitted values per remaining coordinate. -/
theorem integer_slice_count
    (p : MvPolynomial (Fin 6) ℚ) (d : ℕ) (hp : p.IsHomogeneous d) (hp0 : p ≠ 0)
    (t : ℤ) (ht : t ≠ 0) (a : Fin 5 → ℤ) (L : ℕ) :
    ((Fintype.piFinset fun i => Finset.Icc (a i) (a i + (L : ℤ) - 1)).filter
      fun x => MvPolynomial.eval (Fin.cons (t : ℚ) (fun i => (x i : ℚ))) p = 0).card
      ≤ d * L ^ 4 := by
  classical
  let S : Fin 5 → Finset ℤ := fun i => Finset.Icc (a i) (a i + (L : ℤ) - 1)
  let Q : Fin 5 → Finset ℚ := fun i => (S i).image fun z : ℤ => (z : ℚ)
  let q := CandidateHomogeneous.specializeFirst 5 (t : ℚ) p
  have hq : q ≠ 0 := CandidateHomogeneous.specializeFirst_ne_zero hp (by exact_mod_cast ht) hp0
  have hQ : ∀ i, (Q i).card ≤ L := by
    intro i
    calc
      (Q i).card ≤ (S i).card := Finset.card_image_le
      _ = L := interval_card (a i) L
  have bound := CandidateGrid.zeros_card_le_degree_bound q hq d
    (CandidateHomogeneous.specializeFirst_totalDegree_le hp (t : ℚ)) Q L hQ
  apply le_trans (b := ((Fintype.piFinset Q).filter fun x => MvPolynomial.eval x q = 0).card) ?_ bound
  apply Finset.card_le_card_of_injOn (fun x : Fin 5 → ℤ => fun i => (x i : ℚ))
  · intro x hx
    obtain ⟨hxS, hx0⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    constructor
    · apply Fintype.mem_piFinset.mpr
      intro i
      change (x i : ℚ) ∈ (S i).image (fun z : ℤ => (z : ℚ))
      exact Finset.mem_image.mpr ⟨x i, Fintype.mem_piFinset.mp hxS i, rfl⟩
    · simpa only [q, CandidateHomogeneous.eval_specializeFirst] using hx0
  · intro x _ y _ h
    funext i
    have hh : (x i : ℚ) = (y i : ℚ) := congrFun h i
    exact_mod_cast hh

/-- Count a finite collection of integer alpha vectors from its actual radial and interval
constraints. No assumed injection or assumed grid cardinality is needed. -/
theorem integer_cone_count
    (p : MvPolynomial (Fin 6) ℚ) (d : ℕ) (hp : p.IsHomogeneous d) (hp0 : p ≠ 0)
    (A : Finset (Fin 6 → ℤ)) (T : Finset ℤ) (hT : ∀ t ∈ T, t ≠ 0)
    (a : ℤ → Fin 5 → ℤ) (L : ℕ)
    (hRad : ∀ x ∈ A, x 0 ∈ T)
    (hBox : ∀ x ∈ A, ∀ i : Fin 5,
      a (x 0) i ≤ x i.succ ∧ x i.succ ≤ a (x 0) i + (L : ℤ) - 1)
    (hZero : ∀ x ∈ A, MvPolynomial.eval (fun i => (x i : ℚ)) p = 0) :
    A.card ≤ T.card * d * L ^ 4 := by
  classical
  let Z (t : ℤ) := (Fintype.piFinset fun i =>
    Finset.Icc (a t i) (a t i + (L : ℤ) - 1)).filter
      fun x => MvPolynomial.eval (Fin.cons (t : ℚ) (fun i => (x i : ℚ))) p = 0
  have hcard : A.card ≤ (T.sigma Z).card := by
    apply Finset.card_le_card_of_injOn (fun x : Fin 6 → ℤ =>
      (⟨x 0, fun i : Fin 5 => x i.succ⟩ : Σ _ : ℤ, Fin 5 → ℤ))
    · intro x hx
      apply Finset.mem_sigma.mpr
      refine ⟨hRad x hx, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (hBox x hx i)
      · have heq : Fin.cons (x 0 : ℚ) (fun i : Fin 5 => (x i.succ : ℚ)) =
            (fun i => (x i : ℚ)) := by
          funext i
          exact Fin.cases rfl (fun _ => rfl) i
        rw [heq]
        exact hZero x hx
    · intro x _ y _ h
      have h0 : x 0 = y 0 := congrArg Sigma.fst h
      have htail : (fun i : Fin 5 => x i.succ) = (fun i : Fin 5 => y i.succ) := by
        exact congrArg (fun z : Σ _ : ℤ, Fin 5 → ℤ => z.2) h
      funext i
      exact Fin.cases h0 (fun j => congrFun htail j) i
  calc
    A.card ≤ (T.sigma Z).card := hcard
    _ = ∑ t ∈ T, (Z t).card := Finset.card_sigma _ _
    _ ≤ ∑ _t ∈ T, d * L ^ 4 := Finset.sum_le_sum fun t ht =>
      integer_slice_count p d hp hp0 t (hT t ht) (a t) L
    _ = T.card * d * L ^ 4 := by simp [Nat.mul_assoc]

/-- Convert a real interval about any center into an explicit integer interval.
The containing interval length depends only on the radius, not the center. -/
theorem real_interval_to_integer (z : ℤ) (c R : ℝ) (hz : |(z : ℝ) - c| ≤ R) :
    ⌊c - R⌋ ≤ z ∧ z ≤ ⌊c - R⌋ + ((⌈2 * R⌉₊ + 2 : ℕ) : ℤ) - 1 := by
  have hab := abs_le.mp hz
  have hlo := Int.floor_le (c - R)
  have hhi := Int.lt_floor_add_one (c - R)
  have hceil := Nat.le_ceil (2 * R)
  constructor
  · exact_mod_cast (show (⌊c - R⌋ : ℝ) ≤ (z : ℝ) by linarith)
  · have hh : (z : ℝ) ≤ (⌊c - R⌋ : ℝ) + (⌈2 * R⌉₊ : ℝ) + 1 := by linarith
    have hi : z ≤ ⌊c - R⌋ + (⌈2 * R⌉₊ : ℤ) + 1 := by exact_mod_cast hh
    push_cast
    omega

/-- An actual finite set of integer zeros in a cone with arbitrary radial-dependent
centers. The radial coordinate is bounded by N and is nonzero; the other five
coordinates lie within R of their centers. This constructs the grids and their bounds. -/
theorem real_cone_count
    (p : MvPolynomial (Fin 6) ℚ) (d : ℕ) (hp : p.IsHomogeneous d) (hp0 : p ≠ 0)
    (A : Finset (Fin 6 → ℤ)) (N : ℕ) (R : ℝ) (c : ℤ → Fin 5 → ℝ)
    (hRad : ∀ x ∈ A, x 0 ≠ 0 ∧ |x 0| ≤ (N : ℤ))
    (hCone : ∀ x ∈ A, ∀ i : Fin 5, |(x i.succ : ℝ) - c (x 0) i| ≤ R)
    (hZero : ∀ x ∈ A, MvPolynomial.eval (fun i => (x i : ℚ)) p = 0) :
    A.card ≤ (2 * N + 1) * d * (⌈2 * R⌉₊ + 2) ^ 4 := by
  classical
  let T := (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0
  have hT : ∀ t ∈ T, t ≠ 0 := fun t ht => (Finset.mem_erase.mp ht).1
  have hmem : ∀ x ∈ A, x 0 ∈ T := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨(hRad x hx).1, Finset.mem_Icc.mpr (abs_le.mp (hRad x hx).2)⟩
  have hcount := integer_cone_count p d hp hp0 A T hT
    (fun t i => ⌊c t i - R⌋) (⌈2 * R⌉₊ + 2) hmem
    (fun x hx i => real_interval_to_integer (x i.succ) (c (x 0) i) R (hCone x hx i)) hZero
  have hcard : T.card ≤ 2 * N + 1 := by
    apply le_trans (Finset.card_erase_le) (le_of_eq ?_)
    rw [Int.card_Icc]
    have he : (N : ℤ) + 1 - -(N : ℤ) = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [he, Int.toNat_natCast]
  exact hcount.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right d hcard))

#print axioms interval_card
#print axioms integer_slice_count
#print axioms integer_cone_count
#print axioms real_interval_to_integer
#print axioms real_cone_count
end CandidateIntegerConeCount
