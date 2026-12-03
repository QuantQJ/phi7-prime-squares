import Mathlib

/-! Explicit finite boxes for normalized five-dimensional directions. -/
namespace CandidateBoxAssignment

noncomputable def boxIndex (M : ℕ) (x : Fin 5 → ℝ) : Fin 5 → ℤ :=
  fun i => ⌊(M : ℝ) * x i⌋

def boxLabels (M : ℕ) : Finset (Fin 5 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) (M : ℤ)

/-- Every normalized direction receives one of the explicitly bounded labels. -/
theorem boxIndex_mem (M : ℕ) (x : Fin 5 → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    boxIndex M x ∈ boxLabels M := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have h := abs_le.mp (hx i)
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hlo : (-(M : ℤ) : ℝ) ≤ (M : ℝ) * x i := by push_cast; nlinarith
  have hhi : (M : ℝ) * x i ≤ (M : ℤ) := by push_cast; nlinarith
  apply Finset.mem_Icc.mpr
  constructor
  · exact Int.le_floor.mpr (by simpa using hlo)
  · exact_mod_cast (Int.floor_le ((M : ℝ) * x i)).trans hhi

/-- The closed cube uses at most (2M+1)^5 labels, including its boundary faces. -/
theorem card_boxLabels (M : ℕ) : (boxLabels M).card = (2 * M + 1) ^ 5 := by
  unfold boxLabels
  rw [Fintype.card_piFinset]
  have h : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
    rw [Int.card_Icc]
    have he : (M : ℤ) + 1 - -(M : ℤ) = ((2 * M + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [he, Int.toNat_natCast]
  simp [h]

/-- Each assigned direction is within 1/M of its lower-corner center. -/
theorem distance_to_center (M : ℕ) (hM : 0 < M) (x : Fin 5 → ℝ) (i : Fin 5) :
    |x i - (boxIndex M x i : ℝ) / M| < 1 / (M : ℝ) := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hlo := Int.floor_le ((M : ℝ) * x i)
  have hhi := Int.lt_floor_add_one ((M : ℝ) * x i)
  change |x i - (⌊(M : ℝ) * x i⌋ : ℝ) / M| < 1 / (M : ℝ)
  rw [abs_of_nonneg (by apply sub_nonneg.mpr; exact (div_le_iff₀ hMp).mpr (by nlinarith))]
  apply (lt_div_iff₀ hMp).mpr
  have he : (x i - (⌊(M : ℝ) * x i⌋ : ℝ) / M) * M =
      (M : ℝ) * x i - (⌊(M : ℝ) * x i⌋ : ℝ) := by field_simp
  rw [he]
  linarith

/-- Two directions with the same label differ by less than one box width. -/
theorem same_box_distance (M : ℕ) (hM : 0 < M) (x y : Fin 5 → ℝ)
    (hbox : boxIndex M x = boxIndex M y) (i : Fin 5) :
    |x i - y i| < 1 / (M : ℝ) := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hxlo := Int.floor_le ((M : ℝ) * x i)
  have hxhi := Int.lt_floor_add_one ((M : ℝ) * x i)
  have hylo := Int.floor_le ((M : ℝ) * y i)
  have hyhi := Int.lt_floor_add_one ((M : ℝ) * y i)
  have he : ⌊(M : ℝ) * x i⌋ = ⌊(M : ℝ) * y i⌋ := congrFun hbox i
  rw [← he] at hylo hyhi
  apply abs_lt.mpr
  constructor
  · have : -(1 : ℝ) < (x i - y i) * M := by nlinarith
    have hh := (div_lt_iff₀ hMp).mpr this
    simpa only [neg_div] using hh
  · apply (lt_div_iff₀ hMp).mpr
    nlinarith

#print axioms boxIndex_mem
#print axioms card_boxLabels
#print axioms distance_to_center
#print axioms same_box_distance
end CandidateBoxAssignment
